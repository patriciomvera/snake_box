import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009387) (lf 14027432139) (lf 69826572574799)) (node (node (lf 1319057) (lf 14630469639) (lf 1319057) (lf 1319057)) (lf 35737953558581) (lf 53332287348821) (lf 17249018089)) (node (node (lf 102814874558611) (lf 98967321215016) (lf 102814874558611) (lf 102814874558611)) (lf 106115557138589) (lf 123709890977949) (lf 141304224555201)) (node (node (lf 1335331) (lf 139650862661696) (lf 1335331) (lf 1335331)) (lf 5033746499) (lf 16040911015) (lf 3309885))) (node (node (node (lf 1122437) (lf 12080021509) (lf 1122437) (lf 1122437)) (lf 4228243495) (lf 7449862223) (lf 70926084202605)) (node (node (lf 117110136316053) (lf 10200743953) (lf 117110136316053) (lf 117110136316053)) (lf 106115288719541) (lf 66526963769369) (lf 140754468831452)) (node (node (lf 10805813403) (lf 102266661453876) (lf 10805813403) (lf 10805813403)) (lf 69823350956079) (lf 9298167940976811278492) (lf 3482023)) (node (node (lf 56627600613411) (lf 136353669906516) (lf 56627600613411) (lf 56627600613411)) (lf 954875284410613892) (lf 62129454227497) (lf 3162443))) (node (node (node (lf 79791760605864921497911300) (lf 15033475168) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446957) (lf 62128917192781) (lf 141303419117745)) (node (node (lf 100615582834835) (lf 14630469649) (lf 100615582834835) (lf 100615582834835)) (lf 9150449853405433495704) (lf 136904298930329) (lf 140203773386943)) (node (node (lf 86441664369572614550798358) (lf 116560447045686) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9371810785588751548574) (lf 140202699612367) (lf 3260687)) (node (node (lf 22542605918217) (lf 138553095848026) (lf 22542605918217) (lf 22542605918217)) (lf 8486466157489704943750) (lf 136904835670185) (lf 3318163))) (node (node (node (lf 647185) (lf 10201653272) (lf 647185) (lf 647185)) (lf 103366442524836) (lf 119311307415701) (lf 696373)) (node (node (lf 101715631349909) (lf 92369177608216) (lf 101715631349909) (lf 101715631349909)) (lf 35738222026797) (lf 122060556427466) (lf 70926889525313)) (node (node (lf 35736342732825) (lf 12483067962) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744825) (lf 141302345490649) (lf 3424553)) (node (node (lf 8560118009301034107016) (lf 139653412798566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8560262142083443753096) (lf 68727060930661) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 14027432133) (lf 13503521126143398363182)) (node (node (lf 1812127763) (lf 819207) (lf 1812127763) (lf 1812127763)) (lf 35737953558553) (lf 53332287348809) (lf 16712016057)) (node (node (lf 120407194820755) (lf 109962437656616) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971885) (lf 139103053766861) (lf 141303419248833)) (node (node (lf 11476983971) (lf 13422592072) (lf 11476983971) (lf 11476983971)) (lf 111063963566275) (lf 62129454243941) (lf 3440961))) (node (node (node (lf 73735) (lf 12482723845) (lf 73735) (lf 73735)) (lf 11879702695) (lf 13893198023) (lf 111225898279995991999184976)) (node (node (lf 7822230220957683957892) (lf 12080783412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288719529) (lf 136903762043093) (lf 1153060608667254972)) (node (node (lf 10805813397) (lf 117659824472116) (lf 10805813397) (lf 10805813397)) (lf 69823216705567) (lf 69825498701915) (lf 3178761)) (node (node (lf 56628003266595) (lf 123159664394326) (lf 56628003266595) (lf 56628003266595)) (lf 47834058006599) (lf 66528037642313) (lf 3211601))) (node (node (node (lf 7379454313395251101828) (lf 15436128358) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751783081) (lf 114912858317001) (lf 9445818464107209818288)) (node (node (lf 7896026202252887867526) (lf 819217) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11584834534455803985946) (lf 1794139) (lf 70927023841393)) (node (node (lf 14966595743) (lf 12214632502) (lf 14966595743) (lf 14966595743)) (lf 1581121) (lf 9371954918371161194654) (lf 3375385)) (node (node (lf 89464347826477860678582280) (lf 131956428636256) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 99135754527527676485861384) (lf 1117020816129196200) (lf 3473761))) (node (node (node (lf 1302663) (lf 12214255623) (lf 1302663) (lf 1302663)) (lf 846777897163456660) (lf 118761551593620) (lf 2039991)) (node (node (lf 7969714099905612644488) (lf 105563317338136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 95509714816837451367415836) (lf 122060489179290) (lf 70926620958785)) (node (node (lf 87045020344130017658339344) (lf 138550948364346) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557105825) (lf 9445746397716005191840) (lf 3178801)) (node (node (lf 102816082665643) (lf 138555109113976) (lf 102816082665643) (lf 102816082665643)) (lf 13758980291) (lf 16980517101) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 1105925) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 15906480325) (lf 16175194319)) (node (node (lf 84672462880915) (lf 16107044871) (lf 84672462880915) (lf 84672462880915)) (lf 66524279136281) (lf 48934106505241) (lf 141303956054201)) (node (node (lf 981871590655615122) (lf 123156577386536) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808193998979228) (lf 123709890928797) (lf 3187075)) (node (node (lf 95119098552483) (lf 138551887888456) (lf 95119098552483) (lf 95119098552483)) (lf 97926090784102505085681668) (lf 66528037642343) (lf 3547567))) (node (node (node (lf 1122439) (lf 13422362629) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 16040714439) (lf 111225898279994892218925104)) (node (node (lf 30238650343447) (lf 12885426193) (lf 30238650343447) (lf 30238650343447)) (lf 101716973658265) (lf 123709622493385) (lf 1720445434923434046)) (node (node (lf 14832345237) (lf 126455917625396) (lf 14832345237) (lf 14832345237)) (lf 106115691405471) (lf 69825364451415) (lf 3195149)) (node (node (lf 100616656707747) (lf 136353804124246) (lf 100616656707747) (lf 100616656707747)) (lf 56630687948871) (lf 132506789404873) (lf 3408215))) (node (node (node (lf 9887797121271134814212) (lf 16644087928) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132504104607913) (lf 132506252353741) (lf 991333)) (node (node (lf 31338296188951) (lf 16107044881) (lf 31338296188951) (lf 31338296188951)) (lf 103916399583387) (lf 1558297154291458122) (lf 70927023808609)) (node (node (lf 12819095703) (lf 138550679928886) (lf 12819095703) (lf 12819095703)) (lf 35737953509409) (lf 1843297) (lf 3195163)) (node (node (lf 92919941079177) (lf 15435874404) (lf 92919941079177) (lf 92919941079177)) (lf 119311039013061) (lf 15906463915) (lf 3424613))) (node (node (node (lf 1695903) (lf 12885426183) (lf 1695903) (lf 1695903)) (lf 1396149973103861782) (lf 1540282755513507910) (lf 1892567)) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (lf 106115557187741) (lf 68725987057755) (lf 141304359002337)) (node (node (lf 106113677893785) (lf 117660629778496) (lf 106113677893785) (lf 106113677893785)) (lf 7121298999747529801888) (lf 59930162274341) (lf 3506487)) (node (lf 12550774955) (lf 14698537163) (lf 16980484269) (lf 3408249)))) (node (node (node (node (lf 73733) (lf 10200743941) (lf 73733) (lf 73733)) (lf 15906349229) (lf 5436465223) (lf 17114718415)) (node (node (lf 99516339626131) (lf 16912449543) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023593) (lf 53332287332377) (lf 141304224653533)) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (lf 35738356244511) (lf 139103053717661) (lf 3285391)) (node (node (lf 774711505958748292) (lf 123159530176596) (lf 774711505958748292) (lf 774711505958748292)) (lf 117111747322053) (lf 66527500754985) (lf 3408201))) (node (node (node (lf 1122313) (lf 14362001413) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 53331750412361) (lf 132507192074449)) (node (node (lf 47832446984211) (lf 14227767313) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184553) (lf 119311307448473) (lf 1720444884026638398)) (node (node (lf 2214846491) (lf 139650057355316) (lf 2214846491) (lf 2214846491)) (lf 105015911309471) (lf 123710025195727) (lf 3326221)) (node (node (lf 127005338427555) (lf 14630551642) (lf 127005338427555) (lf 127005338427555)) (lf 127007083520195) (lf 128108608430249) (lf 3539287))) (node (node (node (lf 1679533) (lf 17046741118) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 1744981) (lf 1024085)) (node (node (lf 84628054252200188107210760) (lf 16912449553) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103366643761306) (lf 122610379350219) (lf 70927023611969)) (node (node (lf 1318945) (lf 116560715481146) (lf 1318945) (lf 1318945)) (lf 96718788228421268019740704) (lf 106390194929471084095471648) (lf 3277089)) (node (node (lf 8560118009301034123428) (lf 17046683748) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7969930299079227113608) (lf 130857723052202) (lf 3506535))) (node (node (node (lf 270353) (lf 14227767303) (lf 270353) (lf 270353)) (lf 105015642742935) (lf 1540282755446259734) (lf 2039929)) (node (node (lf 10404224882845128286226) (lf 131951596797976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021045) (lf 53332555767837) (lf 141304224751841)) (node (node (lf 8264866511433774596240) (lf 126456722931776) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9445602264933327044768) (lf 1612349146718330950) (lf 3440955)) (node (lf 12550758563) (lf 5436448843) (lf 1957999) (lf 3506553))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 13758980293) (lf 69826572574767)) (node (node (lf 1450129) (lf 14630838362) (lf 1450129) (lf 1450129)) (lf 31339772813353) (lf 48934106603593) (lf 17249018073)) (node (node (lf 120407060603027) (lf 100066832859176) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472885) (lf 121510733455565) (lf 141303956250849)) (node (node (lf 2886000675) (lf 116561655005256) (lf 2886000675) (lf 2886000675)) (lf 13356277955) (lf 15503777959) (lf 3350935))) (node (node (node (lf 1220741) (lf 12080685108) (lf 1220741) (lf 1220741)) (lf 7449468967) (lf 14027448523) (lf 62129856946225)) (node (node (lf 117110136348821) (lf 10201735192) (lf 117110136348821) (lf 117110136348821)) (lf 101717107974313) (lf 66526426767385) (lf 140754468831420)) (node (node (lf 10537361557) (lf 105565196386356) (lf 10537361557) (lf 10537361557)) (lf 69823350956063) (lf 9298167940976408625308) (lf 3514795)) (node (node (lf 30239724216359) (lf 138552693194836) (lf 30239724216359) (lf 30239724216359)) (lf 954875284611965060) (lf 66527500738633) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 819205) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 62128917192777) (lf 9445818464107210014928)) (node (node (lf 118207768879251) (lf 14630920282) (lf 118207768879251) (lf 118207768879251)) (lf 1531963) (lf 136903761928345) (lf 1153061708313116862)) (node (node (lf 10805829787) (lf 117659958689846) (lf 10805829787) (lf 10805829787)) (lf 9371810785588751483038) (lf 140202699612319) (lf 3293455)) (node (node (lf 57727112241161) (lf 139652607492186) (lf 57727112241161) (lf 57727112241161)) (lf 1646665) (lf 1117024664621465800) (lf 3375457))) (node (node (node (lf 9961593105864873607174) (lf 11275395112) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103366442524820) (lf 121510330671253) (lf 2089209)) (node (node (lf 101715094446217) (lf 98966247473176) (lf 101715094446217) (lf 101715094446217)) (lf 35738222026781) (lf 122060556427418) (lf 70926889394241)) (node (node (lf 53328528777241) (lf 126456320278586) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744801) (lf 141302345441441) (lf 3457321)) (node (node (lf 1400875) (lf 136355548954736) (lf 1400875) (lf 1400875)) (lf 1663051) (lf 62129722662989) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 14832771277) (lf 13503584176538181550126)) (node (node (lf 10134659219) (lf 1106020) (lf 10134659219) (lf 10134659219)) (lf 66524816023607) (lf 66526963769431) (lf 16711884985)) (node (node (lf 120409073901723) (lf 116559507521576) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971869) (lf 139103053766813) (lf 9482770506747171700960)) (node (node (lf 93469629776035) (lf 126457259802696) (lf 93469629776035) (lf 93469629776035)) (lf 1613893) (lf 66527500755045) (lf 3473729))) (node (node (node (lf 188423) (lf 12483338298) (lf 188423) (lf 188423)) (lf 16040468655) (lf 14966972619) (lf 111225898279995991999184944)) (node (node (lf 1237015) (lf 12214255633) (lf 1237015) (lf 1237015)) (lf 106115288703145) (lf 119311441764505) (lf 2089087)) (node (node (lf 12684894365) (lf 119858847760436) (lf 12684894365) (lf 12684894365)) (lf 69823216672799) (lf 69825498701911) (lf 3211529)) (node (node (lf 56628540137507) (lf 14362116182) (lf 56628540137507) (lf 56628540137507)) (lf 56630151028807) (lf 66528037642281) (lf 3375445))) (node (node (node (lf 237585) (lf 16107044869) (lf 237585) (lf 237585)) (lf 106114751766697) (lf 123709085573321) (lf 9445818464106941382832)) (node (node (lf 7896026205551489900678) (lf 1187940) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1414164371814563866) (lf 52233044189259) (lf 70927023841377)) (node (node (lf 10671579287) (lf 126456051843126) (lf 10671579287) (lf 10671579287)) (lf 35738356162593) (lf 9371954918371161129118) (lf 3424537)) (node (node (lf 89464347826477860678565896) (lf 136354475212896) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 119310502125765) (lf 1117024664621220008) (lf 3490145))) (node (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (lf 1499191) (lf 120960574849172) (lf 2089191)) (node (node (lf 7969822186296669536392) (lf 109961363914776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 95509714830349899516968988) (lf 1810525) (lf 70926084087873)) (node (node (lf 106113677910169) (lf 139650460008506) (lf 106113677910169) (lf 106113677910169)) (lf 141300197728433) (lf 9445746397715736690848) (lf 3359031)) (node (node (lf 11745468587) (lf 139654620758136) (lf 11745468587) (lf 11745468587)) (lf 14698520779) (lf 16175177933) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 1187845) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 15906611405) (lf 16175194287)) (node (node (lf 1220629) (lf 16107233392) (lf 1220629) (lf 1220629)) (lf 35737953542185) (lf 66526426882073) (lf 1153058409375531192)) (node (node (lf 981886983952629915) (lf 11275108392) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 139103322218701) (lf 3195139)) (node (node (lf 99517145063587) (lf 139651399532616) (lf 99517145063587) (lf 99517145063587)) (lf 112713432342723) (lf 62129454243913) (lf 3178821))) (node (node (node (lf 1237127) (lf 13422862408) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 16040845519) (lf 141303419363565)) (node (node (lf 47830836387863) (lf 12886089792) (lf 47830836387863) (lf 47830836387863)) (lf 136901614280873) (lf 136904298930389) (lf 1720445434923302974)) (node (node (lf 14832607389) (lf 131953475846196) (lf 14832607389) (lf 14832607389)) (lf 140200686117051) (lf 52232909938719) (lf 3244301)) (node (node (lf 127004935774371) (lf 138552827412566) (lf 127004935774371) (lf 127004935774371)) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3424599))) (node (node (node (lf 1286277) (lf 16912449541) (lf 1286277) (lf 1286277)) (lf 7084346957107568115856) (lf 132506252353737) (lf 991317)) (node (node (lf 48932092846103) (lf 16107315312) (lf 48932092846103) (lf 48932092846103)) (lf 105015911211163) (lf 1558297154291458074) (lf 70927023808577)) (node (node (lf 14966579351) (lf 139650191573046) (lf 14966579351) (lf 14966579351)) (lf 96718788228421268288241712) (lf 53332555735073) (lf 3244315)) (node (node (lf 128104447402149) (lf 16107044964) (lf 128104447402149) (lf 128104447402149)) (lf 128107132035269) (lf 16040681643) (lf 3359079))) (node (node (node (lf 1695919) (lf 12886007872) (lf 1695919) (lf 1695919)) (lf 1396146674501730326) (lf 1540282755513507862) (lf 1892535)) (node (node (lf 50031738724379) (lf 123155503644696) (lf 50031738724379) (lf 50031738724379)) (lf 139101174472891) (lf 53332555816989) (lf 141304359002305)) (node (node (lf 123705863938201) (lf 119859653066816) (lf 123705863938201) (lf 123705863938201)) (lf 9445602264933595545776) (lf 13134568226422339960868) (lf 3522871)) (node (lf 102816082649251) (lf 14698504387) (lf 139104396091597) (lf 3424633)))) (node (node (node (node (lf 172037) (lf 10201636888) (lf 172037) (lf 172037)) (lf 8707709976289488486564) (lf 5302214727) (lf 17114718383)) (node (node (lf 117110136283283) (lf 16912539772) (lf 117110136283283) (lf 117110136283283)) (lf 66524816023577) (lf 66526426865689) (lf 141304224653501)) (node (node (lf 4093878299) (lf 138549740404776) (lf 4093878299) (lf 4093878299)) (lf 69823350956091) (lf 9298167940976811344076) (lf 3350935)) (node (node (lf 810742502000967812) (lf 14227898452) (lf 810742502000967812) (lf 810742502000967812)) (lf 7822338331541218279556) (lf 57731273269289) (lf 3424585))) (node (node (node (lf 40134926082057) (lf 14362386518) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688749) (lf 62128917192783) (lf 132507192074417)) (node (node (lf 47832447049751) (lf 14228267092) (lf 47832447049751) (lf 47832447049751)) (lf 136902151184537) (lf 136903762026649) (lf 17249067247)) (node (node (lf 2214846487) (lf 102266795671606) (lf 2214846487) (lf 2214846487)) (lf 140200551866543) (lf 140202833862875) (lf 3162383)) (node (node (lf 8486322024707362447494) (lf 126458467762266) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 118211393167559) (lf 136905372803273) (lf 3359067))) (node (node (node (lf 918828892453732484) (lf 1105937) (lf 918828892453732484) (lf 918828892453732484)) (lf 103916265447573) (lf 12544200349672429617172) (lf 1024053)) (node (node (lf 84628054252200188107194376) (lf 16912621692) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 104466155389082) (lf 122610379350171) (lf 70926889590881)) (node (node (lf 35736342749209) (lf 117660227125306) (lf 35736342749209) (lf 35736342749209)) (lf 96718788228420168508112928) (lf 106390194929471083827036192) (lf 3227941)) (node (node (lf 8560081976655523119240) (lf 131956831289446) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8560226109437932765320) (lf 15839346858) (lf 3539303))) (node (node (node (lf 401425) (lf 14228185172) (lf 401425) (lf 401425)) (lf 12282290327) (lf 14430036119) (lf 8121032793)) (node (node (lf 10404368998033204142098) (lf 136349643374616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021037) (lf 123709890978005) (lf 141304224751809)) (node (node (lf 8265006124671624773776) (lf 131954281152576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9445602263833815416992) (lf 1612349146718330918) (lf 3506491)) (node (lf 837765199746654370) (lf 5167996997) (lf 69826572574823) (lf 3539321))))) (node (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 14832738507) (lf 69826438291535)) (node (node (lf 1712273) (lf 15033171975) (lf 1712273) (lf 1712273)) (lf 31339772813337) (lf 66526426882133) (lf 17249018041)) (node (node (lf 120409073885339) (lf 102265856147496) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472877) (lf 139103053766869) (lf 141303956250817)) (node (node (lf 11208532131) (lf 117661166649416) (lf 11208532131) (lf 11208532131)) (lf 13624713411) (lf 1071984270166769830) (lf 3375425))) (node (node (node (lf 1351813) (lf 12214255621) (lf 1351813) (lf 1351813)) (lf 7449600047) (lf 14966989007) (lf 62129856716849)) (node (node (lf 6641530511650192507012) (lf 11274616849) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107974297) (lf 123709622509781) (lf 140754468700348)) (node (node (lf 12684861595) (lf 109963242962996) (lf 12684861595) (lf 12684861595)) (lf 69823216705591) (lf 1826911) (lf 3547567)) (node (node (lf 56628003282983) (lf 139652204838996) (lf 56628003282983) (lf 56628003282983)) (lf 1630279) (lf 66527500738601) (lf 3342667))) (node (node (node (lf 6198790635083801870468) (lf 1089636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91882494582086001678942224) (lf 101553310987325458780586000) (lf 9445818464107210014896)) (node (node (lf 100615985504407) (lf 15033171985) (lf 100615985504407) (lf 100615985504407)) (lf 1414164371881812010) (lf 8265118743802991411352) (lf 2105473)) (node (node (lf 10805829783) (lf 119858981978166) (lf 10805829783) (lf 10805829783)) (lf 9371810785588483047582) (lf 9371954918371161194702) (lf 3326223)) (node (node (lf 89464347826477860678582308) (lf 15033204832) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 99135754527527676485877828) (lf 1117024664621465768) (lf 3408225))) (node (node (node (lf 1302673) (lf 12080021511) (lf 1302673) (lf 1302673)) (lf 101167217803412) (lf 120960776315076) (lf 2040039)) (node (node (lf 101715631349897) (lf 100065759117336) (lf 101715631349897) (lf 101715631349897)) (lf 68723839311931) (lf 999920078253801626) (lf 70926621089889)) (node (node (lf 53330676293661) (lf 131953878499386) (lf 53330676293661) (lf 53330676293661)) (lf 106115557171361) (lf 9445746397716005191888) (lf 3522857)) (node (node (lf 32438613270563) (lf 138554572243056) (lf 32438613270563) (lf 32438613270563)) (lf 1486230763086635074) (lf 62129722662957) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 15906513101) (lf 16175194343)) (node (node (lf 10403094675) (lf 15435874311) (lf 10403094675) (lf 10403094675)) (lf 31339772715033) (lf 53332287348761) (lf 141303956185305)) (node (node (lf 120409073868947) (lf 117659019165736) (lf 120409073868947) (lf 120409073868947)) (lf 7084401006900703232156) (lf 123709890928845) (lf 9482770504547611443392)) (node (node (lf 1351717) (lf 131954818023496) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 57731273498697) (lf 3506497))) (node (node (node (lf 319495) (lf 12885426181) (lf 319495) (lf 319495)) (lf 11745452199) (lf 16040714443) (lf 111225898279995991998988336)) (node (node (lf 30238247673875) (lf 12215001142) (lf 30238247673875) (lf 30238247673875)) (lf 106115288703129) (lf 136903762043081) (lf 69826438225983)) (node (node (lf 14832378013) (lf 123157382692916) (lf 14832378013) (lf 14832378013)) (lf 106115691405495) (lf 53332690001951) (lf 3227913)) (node (node (lf 56628540203047) (lf 126458199326806) (lf 56628540203047) (lf 56628540203047)) (lf 56630687899719) (lf 66527500509225) (lf 3391829))) (node (node (node (lf 368657) (lf 16107217008) (lf 368657) (lf 368657)) (lf 132503030833321) (lf 123709085556937) (lf 9445818463007429755056)) (node (node (lf 7896026205551422750854) (lf 15435874321) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105016045559979) (lf 51133398212635) (lf 70927023841345)) (node (node (lf 12819095707) (lf 131953610063926) (lf 12819095707) (lf 12819095707)) (lf 35738222010417) (lf 9371954918370892693662) (lf 3490073)) (node (node (lf 97318121824421) (lf 138553498501216) (lf 97318121824421) (lf 97318121824421)) (lf 128106595147973) (lf 16040960203) (lf 3514795))) (node (node (node (lf 1695879) (lf 12482723847) (lf 1695879) (lf 1695879)) (lf 34638441930775) (lf 990910679573102740) (lf 2089175)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557187765) (lf 53332555817045) (lf 141304359002361)) (node (node (lf 123705863954585) (lf 109964048269376) (lf 123705863954585) (lf 123705863954585)) (lf 141300197728417) (lf 9445746396616225063072) (lf 3424567)) (node (node (lf 102815948431523) (lf 139654889193596) (lf 102815948431523) (lf 102815948431523)) (lf 120410416439491) (lf 16175177901) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 1089553) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 8707854109071898132676) (lf 17114718439)) (node (node (lf 99516071190675) (lf 16643981319) (lf 99516071190675) (lf 99516071190675)) (lf 35737953542169) (lf 53332287332425) (lf 2072701)) (node (node (lf 981886983818403986) (lf 126455112319016) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738356244535) (lf 139103322218653) (lf 3219847)) (node (node (lf 99517413499043) (lf 117661971955796) (lf 99517413499043) (lf 99517413499043)) (lf 117111478853827) (lf 62129454243881) (lf 3227975))) (node (node (node (lf 1368199) (lf 14227767301) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 8781650092566125297862) (lf 132507192107185)) (node (node (lf 47832447000599) (lf 13422362641) (lf 47832447000599) (lf 47832447000599)) (lf 136901614280857) (lf 123709622493337) (lf 14093889002892771967038)) (node (node (lf 8117414157133615939732) (lf 136351522422836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691372719) (lf 69825364418639) (lf 3260685)) (node (node (lf 100617059377319) (lf 139652339056726) (lf 100617059377319) (lf 100617059377319)) (lf 113812943986883) (lf 136904835915977) (lf 3473751))) (node (node (node (lf 1417373) (lf 16912523388) (lf 1417373) (lf 1417373)) (lf 8855234388183685070992) (lf 8265082710607389065360) (lf 991285)) (node (node (lf 84628054252200188107210772) (lf 16643981329) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 104466222637226) (lf 12765570287955624935450) (lf 70927023743073)) (node (node (lf 14966841503) (lf 105565599039546) (lf 14966841503) (lf 14966841503)) (lf 96718788228421268288241696) (lf 106390194929471084095537232) (lf 3277083)) (node (node (lf 128105521160357) (lf 16643981412) (lf 128105521160357) (lf 128105521160357)) (lf 128107668906181) (lf 15973843146) (lf 3424615))) (node (node (node (lf 927837191354318982) (lf 13422362631) (lf 927837191354318982) (lf 927837191354318982)) (lf 11437260579666835849238) (lf 1540279456911376406) (lf 1761463)) (node (node (lf 50031738740763) (lf 10201366552) (lf 50031738740763) (lf 50031738740763)) (lf 103916399665325) (lf 53332555767885) (lf 141304358969537)) (node (node (lf 123708011454617) (lf 123158187999296) (lf 123708011454617) (lf 123708011454617)) (lf 9445602264933595545760) (lf 1892455) (lf 3178809)) (node (lf 11745452195) (lf 981897982156300482) (lf 139104396091565) (lf 3449251)))) (node (node (node (node (lf 303109) (lf 11274616837) (lf 303109) (lf 303109)) (lf 3288719403) (lf 7449731147) (lf 9372026984762097385646)) (node (node (lf 99516339658901) (lf 17046683655) (lf 99516339658901) (lf 99516339658901)) (lf 66524279021593) (lf 66526963769417) (lf 141304224522429)) (node (node (lf 6241361947) (lf 139649252048936) (lf 6241361947) (lf 6241361947)) (lf 35738356211743) (lf 8265136760400524181660) (lf 3416479)) (node (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (lf 918844288368394372) (lf 66528037642341) (lf 3457353))) (node (node (node (lf 79790579942186610048679940) (lf 14630821978) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737416622121) (lf 53331750395977) (lf 141303419347177)) (node (node (lf 84022336846697872777953286) (lf 14362001425) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614182553) (lf 136904298930377) (lf 17249067231)) (node (node (lf 4228128799) (lf 105565330604086) (lf 4228128799) (lf 4228128799)) (lf 140200551866527) (lf 123710025195679) (lf 3211535)) (node (node (lf 8486322024707295297670) (lf 131956025983066) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127007486189767) (lf 136905372803241) (lf 3391835))) (node (node (node (lf 253969) (lf 1187975) (lf 253969) (lf 253969)) (lf 101716973625493) (lf 121510599237829) (lf 827477)) (node (node (lf 88520954929301) (lf 17046683665) (lf 88520954929301) (lf 88520954929301)) (lf 1548349) (lf 121510733373595) (lf 70926889590849)) (node (node (lf 53328528793625) (lf 119859250413626) (lf 53328528793625) (lf 53328528793625)) (lf 106115691421857) (lf 106390194929469984315408416) (lf 3375401)) (node (node (lf 8560118005452542083208) (lf 136354877866086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560262138234951729288) (lf 15973564586) (lf 3342701))) (node (node (node (lf 663569) (lf 14362001415) (lf 663569) (lf 663569)) (lf 855785096552431766) (lf 999917878962077846) (lf 8120901689)) (node (node (lf 102815008792731) (lf 138548666662936) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 123709890977997) (lf 141304224686305)) (node (node (lf 8265006124671624741008) (lf 136352327729216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1597507) (lf 1612345848116068390) (lf 3522875)) (node (lf 1417261) (lf 6241755211) (lf 62129856897103) (lf 3187075))))) (node (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 11879686315) (lf 15906480331) (lf 69826438291503)) (node (node (lf 1204243) (lf 15033491552) (lf 1204243) (lf 1204243)) (lf 35737953558569) (lf 48934106603545) (lf 16712016089)) (node (node (lf 102815008776339) (lf 105564391079976) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472861) (lf 121510733455517) (lf 141303956119745)) (node (node (lf 11476967587) (lf 123158724870216) (lf 11476967587) (lf 11476967587)) (lf 13624729795) (lf 1908841) (lf 3408193))) (node (node (node (lf 1613957) (lf 12214902838) (lf 1613957) (lf 1613957)) (lf 11879702699) (lf 16040730831) (lf 62129454063665)) (node (node (lf 7822122132367603810436) (lf 11275477032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614297269) (lf 119311441764553) (lf 139104060407996)) (node (node (lf 14832345243) (lf 116560312827956) (lf 14832345243) (lf 14832345243)) (lf 69823216705583) (lf 53332690034775) (lf 3383707)) (node (node (lf 56628540153895) (lf 119861129461846) (lf 56628540153895) (lf 56628540153895)) (lf 47833655337027) (lf 57731139051561) (lf 3178833))) (node (node (node (lf 7379382255801213173892) (lf 15435874309) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783085) (lf 101553901283135817486237712) (lf 8892402629997261095088)) (node (node (lf 118208171548823) (lf 15033573472) (lf 118208171548823) (lf 118208171548823)) (lf 1414164371881811994) (lf 9150593986187843141784) (lf 70927023841401)) (node (node (lf 12819112095) (lf 123157516910646) (lf 12819112095) (lf 12819112095)) (lf 9371806279240076607646) (lf 8265145767599913156766) (lf 3162391)) (node (node (lf 89464347826474012186542088) (lf 126458870415456) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 99135754527527676485877768) (lf 1080992019110232232) (lf 3440993))) (node (node (node (lf 1695889) (lf 12080701492) (lf 1695889) (lf 1695889)) (lf 103366241058964) (lf 120960776315028) (lf 2040023)) (node (node (lf 6789122479188201341064) (lf 102264782405656) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311925) (lf 120960977551514) (lf 70926621089857)) (node (node (lf 53330676293657) (lf 136351925076026) (lf 53330676293657) (lf 53330676293657)) (lf 141300197728441) (lf 8302034753247350751392) (lf 3260715)) (node (node (lf 1342097980676988962) (lf 139654083887216) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13893214411) (lf 13429788191944442740780) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 14832738501) (lf 17114734831)) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (lf 66524279136297) (lf 66526426882121) (lf 141303956185273)) (node (node (lf 837756402579759250) (lf 119858042454056) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298023808194401632412) (lf 139103322218709) (lf 3162371)) (node (node (lf 88253503491431971867082756) (lf 136352864600136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55531042054213) (lf 57731273498665) (lf 3522881))) (node (node (node (lf 581639) (lf 12885991488) (lf 581639) (lf 581639)) (lf 12819226795) (lf 14966972615) (lf 111225898279995991730552880)) (node (node (lf 47830433718291) (lf 12482723857) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184565) (lf 119311441666201) (lf 1720445434923434078)) (node (node (lf 12684861589) (lf 12080414772) (lf 12684861589) (lf 12684861589)) (lf 106115691405487) (lf 69825498701903) (lf 3178765)) (node (node (lf 96218610196643) (lf 131955757547606) (lf 96218610196643) (lf 96218610196643)) (lf 56630687883331) (lf 136905372803303) (lf 3359063))) (node (node (node (lf 630801) (lf 16643981317) (lf 630801) (lf 630801)) (lf 132504104607917) (lf 132505178579145) (lf 1024121)) (node (node (lf 1253401) (lf 15436226662) (lf 1253401) (lf 1253401)) (lf 105016045559963) (lf 52232909840411) (lf 70927023808625)) (node (node (lf 14966579355) (lf 136351656640566) (lf 14966579355) (lf 14966579355)) (lf 35738222010401) (lf 9371950412022486253726) (lf 3522841)) (node (node (lf 101716168335525) (lf 139653010145376) (lf 101716168335525) (lf 101716168335525)) (lf 110514274869385) (lf 16040960171) (lf 3391845))) (node (node (node (lf 1433759) (lf 12483354682) (lf 1433759) (lf 1433759)) (lf 1396149973103861798) (lf 1761367) (lf 2089143)) (node (node (lf 7969822190145161560200) (lf 117657945423896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557187757) (lf 53332555817037) (lf 141304359002353)) (node (node (lf 123708011454623) (lf 116561118134336) (lf 123708011454623) (lf 123708011454623)) (lf 141300197630113) (lf 7315693605) (lf 3473719)) (node (lf 11611234467) (lf 13893198019) (lf 16980484301) (lf 3375481)))) (node (node (node (node (lf 1089541) (lf 1187973) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 5436465227) (lf 16040911055)) (node (node (lf 117108257235091) (lf 16644104312) (lf 117108257235091) (lf 117108257235091)) (lf 35737953443865) (lf 66526963769429) (lf 8389501021)) (node (node (lf 981886983952621714) (lf 131952670539816) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356244527) (lf 139103053717709) (lf 3227907)) (node (node (lf 99517413531813) (lf 119860995244116) (lf 99517413531813) (lf 99517413531813)) (lf 117111747289283) (lf 66527500755017) (lf 3375433))) (node (node (node (lf 1630343) (lf 14228168788) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 1712209) (lf 141303419363561)) (node (node (lf 47830836371475) (lf 13422960712) (lf 47830836371475) (lf 47830836371475)) (lf 106115288604825) (lf 136903762026697) (lf 14093889002892771967038)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 105015911309487) (lf 69825364418591) (lf 3293453)) (node (node (lf 127005338443943) (lf 123159932829786) (lf 127005338443943) (lf 127005338443943)) (lf 118210990497987) (lf 136904835915945) (lf 3490135))) (node (node (node (lf 1679517) (lf 17046683653) (lf 1679517) (lf 1679517)) (lf 8855301943827497320592) (lf 8855446076609906966672) (lf 1024101)) (node (node (lf 84628054252196339615170568) (lf 16644186232) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104466222637210) (lf 1558297154224209946) (lf 70927023743041)) (node (node (lf 8191210140627843104918) (lf 109963645616186) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 96718788228421268288176160) (lf 106390194929471084095537184) (lf 3522847)) (node (node (lf 6789194545579406164104) (lf 16912449636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8560262142083443769540) (lf 15973843114) (lf 3457383))) (node (node (node (lf 139273) (lf 13422878792) (lf 139273) (lf 139273)) (lf 1396149973036613654) (lf 12617996333166656798742) (lf 1144050660230742198)) (node (node (lf 50031738707987) (lf 126454038577176) (lf 50031738707987) (lf 50031738707987)) (lf 103916399665309) (lf 68725987057749) (lf 141304224751857)) (node (node (lf 7084274890716363292816) (lf 12885721152) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9445602264933595480224) (lf 61029942616103) (lf 3391803)) (node (lf 12550791339) (lf 1679437) (lf 1135039063399170220) (lf 3473785)))) (node (node (node (node (lf 565253) (lf 11275378728) (lf 565253) (lf 565253)) (lf 3288719399) (lf 7449731143) (lf 1974385)) (node (node (lf 117108525703317) (lf 17046757502) (lf 117108525703317) (lf 117108525703317)) (lf 94300641405253634983526424) (lf 53332287234073) (lf 139104127525053)) (node (node (lf 6241624093) (lf 100067638165556) (lf 6241624093) (lf 6241624093)) (lf 69823350956087) (lf 9298167940976811344028) (lf 3449251)) (node (node (lf 30239321546787) (lf 131955623329876) (lf 30239321546787) (lf 30239321546787)) (lf 954873085387358340) (lf 62129454227529) (lf 3490121))) (node (node (node (lf 79791760533807327459983364) (lf 15033171973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446959) (lf 62127843418185) (lf 141303419314385)) (node (node (lf 87421443301523) (lf 14362484822) (lf 87421443301523) (lf 87421443301523)) (lf 9150449853405433594024) (lf 123709622395033) (lf 141304358756543)) (node (node (lf 4228112411) (lf 109963377180726) (lf 4228112411) (lf 4228112411)) (lf 9371810785588751548590) (lf 140202699612375) (lf 3244303)) (node (node (lf 1384489) (lf 136354072559706) (lf 1384489) (lf 1384489)) (lf 8486466157489772093574) (lf 132506789159081) (lf 3440987))) (node (node (node (lf 385041) (lf 10200743943) (lf 385041) (lf 385041)) (lf 103915996881045) (lf 121510599237781) (lf 827445)) (node (node (lf 119307817394327) (lf 17046839422) (lf 119307817394327) (lf 119307817394327)) (lf 35738222026805) (lf 122610245001371) (lf 70926889525345)) (node (node (lf 53330676293663) (lf 123157785346106) (lf 53330676293663) (lf 53330676293663)) (lf 141300197744829) (lf 141302345490653) (lf 3408169)) (node (node (lf 8560118009301034123400) (lf 138553901154406) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8560262142083443769480) (lf 1941613) (lf 3285391))) (node (node (node (lf 1187977) (lf 14362402902) (lf 1187977) (lf 1187977)) (lf 1515577) (lf 1777753) (lf 13872528070709319761976)) (node (node (lf 120407194837147) (lf 139648178307096) (lf 120407194837147) (lf 120407194837147)) (lf 106115557138605) (lf 139103322218715) (lf 141304224686273)) (node (node (lf 8265006124671490523280) (lf 138551351017536) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 5033730115) (lf 1612349146650951718) (lf 3277117)) (node (lf 3288703019) (lf 6241787981) (lf 62129856897071) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fac3f44aef8b261224576c3ad08860f12575c6650c392ba65628aa308e12b9e18d86b091bf198c46f4ae58bf60eb4571ca3d0d5d2b8605a8289154a0c7c3f982708e33020c04082af0e311cfe39f8062954317e45504adf875a2b7623887b50faf1fac3eb857895b70e041f24ad994f2155a56bc3250d662ad41384ad582ce1ba42ab8ad38e3e19fa568c65111951f2e3e687ca959707e416d4ac9810201fc15a84bb15952b1e0b38aa51573155c551c75f0f85019603288db1592198c563406595722a8c03380650a0a143c2a34ac795722a8c03380650a9a13ec2a74ab9958e2ae2567c6290fcb200c40287e4959b18742ea4ac78cda2b1c32788da959702840774ac98c9e235a563caa300ce0194282850f0a952b163728443093a1552561c09b04cd0afe15f80a105812b0604280830dee16bc3254abf8bf61aba55ec1670aad2aee0d3857a955b110c2aa4aa395462ab455cc66711ad2ade36b831f14e61e6255ac80915671fd43b64ab190122abe3fa87d4955b194c45d4aab8bf21752551c8bb00ce019455588bb0cc62a8a3f9c7b70f9a1dc238fc71f0fe52aae2a6854f09fe196446d4aa98cba232a553c75f0fdd2a9605a84729547194c46b4aa18bd2192254fc2430c551eae36c87aa953b14142704a538636294a3c7c6ef0d411c96392878e953714ac3574a99888618a254bc6eb088618c250ac29d0cfd1f8605a831504e11dae06c87498ed620143a447318e62018a3a1c80514291cbe16f83548e231cbc028470f8e221c3a304c0630c121d0c3e087e08f431ff43d04a93870a100c1d04a578dfe2a2c52285f314ad2a2e35286a30a322a22522c30714890e6e207839a94eb103c1d04a4d935616244d64a2390ae17d42f9883f00b60c1c35248578d421a8c182883e90a726d425489a4907f142c5114839856e05d407648318606098a410c12d082629d23d6c1af03b91e763f5879c8e3b0c9453e44f78d4a1a8c13181311425116e4278a4110321c7413f885308b61eb4545445b8cc6215c33288470cce20e400f801b08fe12ec26184c1106a20c441f866115260eb42958821105a11c427b87b1149a116a429c71d109e19a44128a971042196c14088530df620b254bc68304fe29043d688188e3b213c38e8a8b9042197c42148138bbe18b23d5c52b0f330c7c359471d9482206454587990f56204c26184c10e3a20c441f882d152719a43328663104a211c42b831f075a1b64543c52b14fa28f63ca84708f671fd43d947ab856a11fc3d647998d061eac52087991031204e15a87ad90261eae54988348f330ad4409471d9482206415a87ab0976130c2608835106220fc38e87988f571a4c33286630976130c260884710ae20d4418883f075a1e6429587ab08e11d7e40287ae8e3b1eb438e875f150d204e4098017014228f41318a95842a0992549c65d10852a462f486a0951f17d418486a294bf0c2c1848a5e94ef0eb42bc4a5f8be6016a3a2c2ed04c11c6e031871b0e89212e221855a903b149c26944f789d613dc52e88528f33007c00d845b09d613dc42986a5060629da3afc7990ebe007c00e80190b0e212c0e383c9103a110c52f4a8d8c0a1aba3b2c7250ec92a2e33388388aff17ec2bf47618fea1d82544c5f314e92a1e3348824950b17ec2bc4a83875a15f2540c5fb0b1215ea53fc3ad08e129f629586b294f71abc53cca470f85299611980748e3f1c7c3e3484b803e00642c38a650792110c4254a778cc220823e7c8010f9d29d62fa805a8e9b1f343a64a7390121c7c3b6826e94e31434537c39908c929b63b58a6b900a1e12534c71f0fe5299e3f987f50f1129962d785bd108e069c40e4a6382aa0d12210c6b308421ac2530c31f04dd1d463ff875094bf16f44254a5d86061a9252dc471083e1aba393c72710061aca3b1c2f905ad1c86390876294b30e5c2324a578a2e1a8252ac6d114a714a43594a518606290e15582609483290c5204a4f89f6138a522c30500b5290641c8a411489293640087ac94971b3c2fd867f0d6229263f78a47900a200a0f3c1e701f52916333884e948702d4521479f8de61a82391c7230f3d290e4128669109e290632888428f2b1ecc3fa88088ecf1fb43ca471986060dea0f3c7550e321d9c0f34a3f86061a8a3e9c8050fa528f6233846904c604cc207805a94770bfc02d4a31880a28c251cc1f90bb928de30685dc946b101c2734a33838a1f4c402875c9463101c3504a2f817602e45044a2d8fd61f5a515c2d702aa138a514c10d09c5289e05a8270944b069c13747ab8f5e1c9c3d54a238a12016a510c2fd1425287e2eb85dd0432101c02d473d8466062a398c73d0e2b014438a87308e1f1c3c0004a1d87e6176a50dc00100a21c3c3fe872e943309bc3f78a17900a1daa50ac7d30af1284e2f885ef00b528461f8854109c1283e17682d6941b0c943584a0b87da0e22504c1ab035a1c4e00080630e261ffc39e4a078e7a018a502c3850ba9280e04d84689403064c13249ff814211a24fec65112ed27ee1458651129127e649e89f78532240a4fac99d0b22267a4f9c9f3135212744c249f38916123c4c349f193e227544ee858913c527c64f889d10b22274a4f8c58b0b3a276a24bc9ab09162712242c9f1090a26542458998890b125c24289a893e326844d88481139527be32886531335) (q (ReplayFast.packedGroup 6 0x1fb23dec8490fbd1eee42287cc8f6f207c3de47a390561eea3c8c83d0f6d1e0e40b87a28bc320543c84031804200c200bc0170f0501d611385e080930084024404580420112023c021008d00fe03b803e807b01dc01e404180ee010201fc029007d00f6014803c808300a4020400d801a01d2005c00b00e900260048074802b224c00a486790fe0052431c87b00292186439801490bb21ac00a485b91360052408c8870029201644b80149003227c00a47ff90ee00523fec86700291fb643080148fbf223c00a47cd911600523dec86300291eee43780148f6f220c00a47a390ba00523c8c85b002901ae035801480d301a400a4037806e005201ac035002900c601880148f07204400a406d80da0052019c033002901463c1805080c71f7c03147178fbe1c5a000c7ed00011d6e3f6875a8e5b1fb4396477d8ffe1e8a3a3c7fd0e8d1dde40087bc8eaf20043bb474f900a1eea0a0c79102811d063c8877c8e731e443a747358f9a1eda0a0c7570281018e3a0806280a31ce402847338e66014238bc73500a1000638b8000945f00ac5174a09805a2822511c6ff1445019e25b806687670af45ab4245857a2d2a0c7c07b048905a603c8168803b00740c740bd805602f21c8c02f0765007e00f8390888b01f4222403f803200fa01ec0190079111e03e8446808300640204a758df62d62410c2af0e89178604185e08feb021458a439b804e0e6a363c02714e90f0601b83c0877f00dc1df439f804e0e7a024c03100911156042845488af021422b40a580460292053c023014d02a601180a884ab020c12a42538106094a0bbc08102ed05f6040817c808b00c4022417f810205fa023c031008d05e60408178819700cc06540c9806603220ddc0350375033601980cc84af020c12b417b810205ea0dec03503790e8601383a0873b009c1ce43a3804e0e8a0cdc0250335066601281988d2f009c54945e1840e095a14ac167052a0d5227bc8bb106e1784196832f0666269427b86c50fea094434b89a305e61a94351882115120ae428a89a10da2266234bc2510d8a21ec45d88370d8e1b2c4d08999057219942de86970d251fd627b86c50bc20ccc4d288bb106e267c36486d5134626641798b590fea1a92401c04301d913de27b8b2c8feb17c458c476d87e2176a27bc8bb106e0ae427b82510e0a20843f44697898212f402381df03c206140de44f7857222ec41b876d13321c1c34b89a309ee2c34493476d8fd2267c5a085e1065a250419989a5062619944ce85fb0cce265429586b7100620143e188090fea1db415c88bb106e0bcc27b86a5124e13ac556898316ae2cda27bc2f309ed2086179882106f52d1632284270c99185e1f886170ba910d61f88434966f23b4597c285144d27d602180ee8bc317844fa8983165e267433289a10b46266a597c5e10b1a266a4facb45168217845978251133e2d6c2f08587117627d44d082b916ae1a4c25e8b36965f2d045974b5f933a16244cd4b5d8ba2139a090c12106e92cbe5978372968b0bb41798b45124d2d6e33289a10b3a266a5a9c14f05ad208635188210d492d362f585ed00b52cfe50986a2966307c416a473b8e76018a3e0c64f1345088e112822304dd17862f08b2c8e6f01443e087368fd714c423845e1917620dc15c85e116621fa634b89a28deb1914206864a8d2f195c4cd45e18cce26542f089830d8a1bd438286fb0e0e26944cf89a313321224221852b167e2a6c40588030fd620143f487c30c521a5c2aa4b3f8dea2694382899f167717ec332899c966702d414282730fe611da598c2f30d461a941b983750426104c096805a8bc31784597c2b905562cc44d045e1965a2d6c4cd8b41165e2cec43d88bb106e199433185c10d2626744d284bd13322ccc11c8251133e178436a85fb16992cde59f837496670dcc1bc82ed05e20bbc599817905b601bc5a98b3703b12d6e5a08b57165917862ef85e113462d6617986a296af17045aac4c30d252d4e0c3819a96a3010c0734b4f886e0e941ef4b4d95361f943154b4b8086130c0764b49816a23b25a3c79515492d1632d89a296832d044cd4b4384120b525a0c6510cae268437d89a2835706ac2bd4b3f96660b5a59ec1f905a92cee59a8b2c96730bb41ba4b37831206f259ac66713292cce0a1812102f12cc632a8926965f19a4596cb2d13411f5640485fb0b121f52596c65113352cae16d82d5024a287a3eac7f50faa15ea594c5a1153d2c9e19282c6964b28343588b23863624f2535c5050d4a0d0627184e104320494518805a867f0d04037833e8f5f0a240b38aa506aa29ac3d74b218a6e1aca567cacf14192c7e05a849108e92c763eb86b09637146428b805a9633144c28a805a962f015c02c830c962b103422a4b13850e2c4618a826e94cb00d45324b0f8046009c2344b0d8cc2197c4cd4b0b912e01d2584c6630cda26c2583c12509cd1cee3fe873a94bf211452f892e960b008c013846a8e331bec38c88a880cf16ec0334b03848618c23e8c7f50fa11d2e3fa874a8faf1f5c405479b8fea1e6a3b9c7910ee52c062fc85d695ff197445d4afd8ca2235a57dca2d0f69019e042807f10ba019c1ef83e1072a0f02550c08501062a8257cc589150a2ac43594aad89122ab257bc8cb15eb195c46d4ac9959222a2579c4a30cfd2a9e553867e95e3) (ReplayFast.packedGroup 6 0xc0038005102e12d4040482b800600140038c27100a306442c882718561f7c61c884118760a144158c3d903e198440b84a9161d30ee0018005000e309c4028c2b0fbe206c61d8c058976302a415c82b064a14ac6024c3b8046008400182bb0cce03bc075816b019930e60028003000e30ac3ef8c378cc2001c0028003102e12cc0404c27800e00140018c31000e00140018c270c9e1ffa61ac77304e530ce60987de983b30743ff4c05891a301260ec0050006001c6158c1c9863196c3ef4c19985e208c00380050006198c3ff8007000a000c6158c18985f001c00280030cc6308a616c3ad163d309e0118025184d30ae011802518530c0c1334c27855e0992612c5271559308e32a87fe8c0314d43004c218a4e2ffa60fc7010d490cd60da833504f9307632a87de983719443ff4c198c9e201260bc6530ffd305612181c497ab2f5406b485b8486216a609c65b1009304607780eb028a05ea607c5e90ba9303632f87de9817198441b4c0982b2155a603c42b09cd301605a82710ee21cd45524c038cba2112600c6d90a56227a5ffc6eb15592ff6252846697f70ad457dc0a104c511d623a834b95f615f213ac1a7016a0eb42cd803b163e1ed43dc87210e721dcc0e480d9069609d25fcc5bb07c12fde184830b00b52fd633089a497e729ac28286a50d420bec17e841100b52fc608284e697df114c1ef4bed87060f025f5c4530ad92fa632f89d897cf196c4f6431185ae0b6c105831097cb0b5c10582da85cb0b94424431d8286159a110c27104420c7439d43fb97a613ec05284e310ba139a1b2c50f0d421a9410c83fb00b610342b2856d06ca2f8e0a4817687f704bc5e7401f87f6007a5f0c8c700160024400422184e208841394a3b96b628ea5efc39917792f76005800d00652f6e251849113612f6629889aa88a311442b64ae38dfa1a92300c60107522b8a5ebc59d12252f5639c87b8879b0f341c1839c97a713ec2334bd1955e29da182c3070a2a0c125e6c07d00f618ba032c065179902060118027106e143c236406581020214032856c979f143c2334305860e2cfc1828b18979b0204042856a97630a5c5d84bcb852e059c1ac4bc98bca18aa0d0c1a10af52f1e1c28bc588060e725e1c0a508d52eae18d8baa97831cb43994bbf97720f121d3c3a708e12ef62538464977712ac2334a8d8a0a119a3ebc40309cd0eae30283ab0fae2a325b0c07d16c12ee63af8796976f1994334894a96f71d3c3e142df85be2dea5dac31b0d6505a60b484e096e713cc5b9429586360b7c14a4b7381e6134a3acc4d307fa135a0b4c14f09cd018e0b480630eb10ffe2ad83ff0aad0296091808d014900a6017802916e621d25d9c03d078d0ca61948327140d10e621c83a9078d2ec618d8bac975f100422a4bad85ca2eae0b38354915322a4004800d00161f7a5d4c12d01dd2e9e00587b6974b002c3ff4ba3849e0de25d0c4390ab5006e00d80191482035a044c08908e5296e29a8a5a973f14d451e8a8c973b24cc2fd8930973714ac2394b99831207ea5cbc981062a254a5caca690ef12e4e2fd8978972307bc2eb4b8f801a002401a4b6d80760f222f1c5e3088218a21a0c6a506821a82583c3070a12142c5b64b058e820b1a535c5050d4a1a8410c8b0514d62c1c097805b1462139c0468a4a960f08642828b0508ce11ac25b8411073a016c1c28b068e831d044074b8d938e17ec4e44b8b8886127c2aa4b89919a223439845ad8b5a26225c3c1a503421c4a21ec4ef087a15525c2c24306a52e0e3e5855497032e044cc8483130d2e06240848913052dfe3ca86ae96fb1c944074b7b84860a4c1a94b7985761a4a5bbc32504e12dd642888d716dd286e07b8a1a96e7110c1e34b7180fa01e42ad4b6f860e146428b8b6d942629143514b6b938a26ac29389b89187230c006800900161e42424c24310911d463a880f8860f1a84352830714252da60b487170eb11d463a88a06934f2da44d389b70a6226a24d3c5290a56269a5b4c9cf136a149c4e14b6783d617625b2c425085e0f7a5b1c1f916552d86220843b0e610f461e883d50c8d2d6e051830104c52d6605a847696af2d5c481829d11c92d5e148828f11c12d2e118823503152d065a685d4966f01cc21585dd109a07ea56ac5a515a92c8e217842b07112c560b38558913f2a1444f4a9386360c9449e4a858d66226c5914a4b829e043a44fc9550f3224ea44dc3250d65225e219861d112701bc2a64549804a008c13245458a9201c42a2488f80da01a42a6488b8c6e18f42ea487b90f6222c24e84a311e5222e4c384a111d521ee4e588fb093e263a439c87b10e5221e2d085ab13a9012603f80489107220c481828911c1220e14b828711c921fe4e284a111e921ee43d89a9092623ca433c0650a06219a43dc48b094223ba43bc385072e21aa431c00f10c521ce4e589b1091a23ea437c057021d21ae2ea884d0bed219e26c8507109a016a431c09b10c309941318215033121761f983eb09b20e74232485b862a0a1c1a9485587e60e22426c5d5041a1772424c315050e069c1378a6d06a516462c88a4a907b1b2c54d48338b122a1200ac84d0029207e41d8866902f20dc4314815905e2182408c82710b9201642a885a9003210440847ff90a220123fec85910011fb641987fe8fbf208c3fe47cd9036))) (q (ReplayFast.packedGroup 6 0x19a446b408389022e6a033c185033101964568067114e019462c807f850e163c0d3857b0fb61dcc530406595ea22b403388a7063e019446386d90bf201fc40787250ca2235c04188cf1582234c1218bcb1146197432f8ac91175020e2fd88d30dee2a8203fc07f119e22b403288c70f5619c445f407f95ea17ec4698aa10dee2bf2033c0850106316c46980670bf2194446b85bd00fe192a45bc6d90a521e62033cafd115a0c7c03288c70db21ac462d88d300ce202203fc6f715e9019e2de86670cca233c03f858d116e019c57f407f8cca233c33388bf155e0214041807f14ee15e42bd88b7074a067462e4c5b915a0c7c03288c70db20214041807f18b6194446b86670cca22fc467852b0b121adc4048aaf14ee20cc54088b7074a06742e08c5d87be1a2c0ef4c5b8bf63166467866515f91c9e0b387270f86156a57bc52b091a289c3f98b5880cb019457b4bd197a2202262bca17144d31562988a7e978308fc5e04ad18cd20d1229bc0b30a6e11ca52dc75f148e296a032c0650df22b4446b4c5387e61382032c8cb00ca2bf2554c6611151019603284b3155222ea628c31f144d0d461a88a96989f1bc435246238bbe188c35382dd06a5313608682d895b3059c56c4c4b821a139a624c65f1151311e32d88a8988b03bc076808b0199310e18986b298831d7c53f4c3f8142119a1f0c3df17da0f8261ec32d187a048c5074c3d8542098a61cc2f905a930de36786ae978b28145e2439b82620e6c00880a6986307e42ed47e384ca098409787e2985f0984611c2f505ee016a3f1c21900b51cf638d87e28b9b173410b873d161d307615982b50089306e2488ade9833104c099805a8ea3304c28a8b1914ce0bec351413f89ae134409f811d0ea1304e35286a105fa299a606ca1306161a92605c8ad001600240068810980f026c0518110980b301c27147cd9146002c00680090f992fde140826e97e7059427c855697bb28944d64bc184821cc2001c00317e528ee0018a3a971f000c5fb4b6f80062f7259fc003167d2d8e0018b6e86cb000c1b2434180060d02583c003160d215e0018856969b000c5c7430780060c1a5a0c00316c501ae001806a911f000c4474b2b80062d02433c00310cd01a600180688067000c019406d800601b201ac003006900de00180369637000c58d4b1980062c62587c00316552a2e0018b4c9513000c5454a6780062a2252bc00314ad29160018a449447000c511483f800620fa02dc00300b5287e0018a1e9427000c5094a218006288242cc4110739211629886ae908312e407448378422095a417c20b0bb5208e10481fa8f17208c37d878a90470c0c3c186a2900304b40bc47ff824e04423c1c7830f17208c3ff478380061e0c509830b0f761e2c37686a50a3220da3dbc26304ce0acc0cc478b800600d433488110f06284c18585e9002a17bc2f885df00d201ac01887fd105e0d1440a82570dae0c7c3c5826304c204c409181990d4a1d8c0ef86f90f46161c2db85c110021ef43f685fb08862b3a3c5c003061600543dd8037006201b415a82b30f9a1edc0cc82430b42099c051813107421a9437c86911002115c1ec8bcb0fda1e2c5788a96907714ac2408ae0906f197440b482f8616208c3ff82af0df61a94413c13104c5208e32887ba81ab000c06a45338a561552182c6f10d410506226841481ab1c041824081816a0352010c5bd0d2500160598004800f03d418c8140800b14cc23940038006001c0028845181a000c00380050102211401082a71835206e29884728a9314c4359432b8a4e11ca040c845000a000c00385491819009e32b8804804b1384011c4330ba900864228007000a000c60d80270042208c01180250d160992029c2f904cd009e58788368043009c41788270102210461788590db20c7c19580531036203c39280209037209c5e0883b004e20bc617885901021eac4204053978220ec0408841185e2164013882f00a6209a195c007000a000c611832b180a206a029cab310121eaa010c82701020cac40d8027105e0a040298023004209c405580e902b205ec0a38143004e20bc4138281000e001400183550e5e0b745334c03895611a25e0c32b1036001c00280030cc2300c40b403d978200f2601c4ab161d299e16b87a290a308dc1a242db83ee0cec16d482b94ce0d5229ac535075211c2040c08118151cbe14083150e5d0206195881b000e001400184590102304a0a2c14501990cae00380050006308c0018005000e304c0038005000630f4013882f065621044138007000a000c2468661102e30e43c8852715c2198c42c432b800600140038c371825009e003800500060094415832b10a220843ef8c31100a30dc4158003000a001c61888050656214401288210fbe306442c8827004e008c60184691815300e42080050006001c01288210fbe300c40f84a91815300e23f82f30df61a9427580050006001c01288210fbe307440d84bb106f300c41b4c1d8a56001c0028003050a02d4330881718721e4423987b10f721dcc1388777183930c60028003000e0094415832b10a220846184c3b8e0a16ec349432b9056008c012865510460bb413340b1865602c41384c39804e008c615c50508d5309e29486b3183b134c18980f105ad1dfe38b877e9057001c0028003184e20144158c1c8103) (q (ReplayFast.packedGroup 6 0x279c366897a99ff26c429589ca99fb125c4ea4cfb8d4e1a84179870c99f314ac4e24cf784c2099c15880a699eb195c32c899a99e733cc67a88ed091a266267ac481090e23ca679c9a9132a12644774cf185fa016a677c105025e0b62676cb870cae1eea675c4130ba933a602d83eb1655339e2eb85eb151631466118c5099cb052c04780cc8ffb196c49c470980161ff2228c70908a1338e5958a8b178910061c983db08020e223a7c1930e9d33862078cb899bf149c245847099bb12ac61f4cdb8956286c0508467081e2c6c5c78c03832e09a201ec16502ce00f250dc0a1180503ce0798a1a970b1b9c14c8b8499b31bbc6574cd78cbe1eea66aca6915e5157e2b0855f08c9334e12481d685cf0b9c1aa4cd182ce273a667cccd199d32963e5855a95c71a846528ae2999f055421982370ffb002400687fc999b10cc0aa82370015190e4c086e713cd094e32586430426094a3adc75b0e65207e00680090016207a665c9710dd226a2664c2e316c1331e394804084af077c0ee820f04ad331642c846a84ab083c12a4cc3896a31d42334cc1877611f265fca7b0ab132f610682d499770ae41b98375049604b402d469f8d3e098c04e8a6699730c0417f805a996f104402d4cb589c6138408283eb00b532ce17d8b30989f143c6274cb1996223a414588e499630a6c148893c8f5f26c447d89bf13c625f44b3894f13960c5429386eb0f5d2f8e2b68be30ac932be5448ca5195b1a8c3508517171d32ae3758caa98e331c43574cab84862f2a654c19304c1329e35286a1194b17cc5c74ca38cbe26aa650c6fb16c507d60fa800a993f143c1824c9d8de62d8a64dc63f0ad1326616c814d0221325e2788c2685e30bc4177805a992b0bf4649c2fb00b50afe13082bf04cd1d4637e87508fbf12e4232839908ce147c3e483950fbe24bc04f8115021e292c1a0807100de284c0f785d70ca224d437b86ed15d53246088805b029a0bec0f682d4991f19444974c8d94261a9a645c6570cb624ba60cc6110c2600223e4c0970f91166660c89130b32274260cc58b0b4a2452032c065183130760328c1c8fc701943f14c2f80ca30ba606c06518191d4603287509827019460940d580ca0352001c06500052e3e0328b8e967f019459f4b6380ca2d8a1b2c06506c90d06032834094d70194535485780ca215a183c065060d2d060328b4096570194595400b80ca002a004c06500110036032800c9637019458d4b1980ca2c62587c065161d2a2e0328a8a94bf019452f4a8980ca2a22533c06514cd295e0328a56948b01945224a2380ca288a41fc065107d01160328044808f0194023405b80ca016a50fc065143d284e0328a129443019451047ff85b20b540a687fe991317a42ec4c8780ca141c281805a990b149c53f4c838536124c33f4a3b814228ea640c065171e1a8c63fc21704cd2e96032800d17492c2e03285410a862c2a63ec9e7063e25ea58ec5fb0b262c72611c065184528ee0328afb04ca28ec10a8133061d31ee10c821704d131e60328a130bad2e9e032800d174d2d4e0aa8b5298ef119c23584b1073931d6032850d0a22016a4d1c65d134531ce35b8c71956215ea395c5fb0e562a02637c50309cd31b636b831f0d6d31ae0328009001a1e0a634c5db0baa08c40fd4c6780ca14242858b8f167d31960328c0d0d41318e4aa86d312cd2c1e03286fb160d318615c86651262199c4948c61124a170434986fb180131863318939004224cc1d685fb0b2615e40328663127224bc32b893718be03544964c5f8fb21cd4244852b14fd31760d3859b0af9008615c870500412eae0a58baa98b70b4c2ed4c59846e08bc2eb4c51820a0b6261ac5bf15fd30064978657126d10fe53c8a7c871b10fc1c683c4975f0af44fa442388462eba13bc32504ed2fde1d28adc8e9f06cc0ee45cd80ca0fcc1f58105021a016c2e6806a8c13291c3a786b30d5e1344112841d0c112efe24085270aa92ec632f8960975b0a0414989029757023c0874aa185120c545504ba18b1a16244c64b6f80ca00245b74b9b8846100422b4b998d2e13a42708127081e148a5c4c15904890e3e2408589075a0e3c2218bbf14fd2e1e032800b001a00244024b6d87822d361ee83df08120e8259bc04303c12bfe02181de95fb08d4469c06511a509d6248827495ab0d2460044a185321282311c28918a1147e032812300b5146e28d80570a3d188631086228f5f12343d74275850e09d2250c4a115a92bd60168b8695931b645d84ac18db22eaa550c6e31759018e03c8062908f211c5c442958db20a5221cc489087129962198b36866b0aa419a437f894a2f3a00fc37f003d237e3318be891b708b45cc4823830e208a3dec0650016002400687bc902b01940058009001a205246bc06514c9234e0058b4c919f29e429948cb891229fa463c52b08ee1e5453e48bf81420ac413248bb863e2fda459cc350fb5019603288ca915b1c145bc48a789160caa451c18703311dfe17c86a685d31dfc17447c98972119a3cdc0a104cd1cf615884b9014227d2032c65111ae019446f47198de62972305c73d0c15019657e80651166195c32f871911b51cae55886b68ae3169c01d829702ce090c221855b0f8e1f243b0879b15e2072c5b68571152d14be2978ba0807f1cac01f40858a521aba032c0650ca2) (ReplayFast.packedGroup 6 0xf341cf8d810d4e1a846a6856117a635e41f58d8a9b07344c328876c9b0313941e683a10d2e015c02c84e71b02043a1cfc4e5079a023c1cf85c31b061a9c1cc8d8b971e3522045c08b0065360e1e686971b06138230bc31512dd0e7e27283cd0c2e0e7c6a686710cd61532430c2c110c108c62ea82310bb536264b08a0d1291361e6c285fb129a226c4b24d8592c6226c4a54d7783d635dc0354d838d8e0e8434b805700b2139c5258d81801e31a26bec5d900e607ea5b3c61b16cd35de0d7818a9a9f06440c54c19908203ac15b817a962f13841f884671a9a35dc31bc06f0c39042608480688b932e4402d439f8c2e1b1c1d0869700b2176c0b481f518d10b260cb826083a7195c4a4408f824e13941e6878f0b92353c2df805708060e7c21a84e71af205a43538a570a4a03c4525808f15220b7458b8c1903a61b142ec81e31a2a0b244b3865112c10b265498a850e820b222e4c5c907aa13941e68a9114461a9c31b8d7d07322a345c7812f061a082c63c4d7f92aa0c7c49d4d7d8d2e17526bdc1ef0bb535d607f81091aea016a54dc98112e22a6c4ba4d7989c2218c27345c9978e172430685d49aef138c6a6851f011a35d65c880689ae726cc4ef8a7f132135c619289409aa32df45604863829e34920e9c6730b920a8c6a881d304f91f5e55886b8891f23bc24788ea828b25a4192895081df03bc431814501d51db64b0831b12ed10d65e3839d081e13821e6c5050d8d08de27d86c682ab0c544bb4127824e055411b42d3855e098a11bc237081e0b4c36e8127079a0e841ce8505190e0f4c2da8d6b06760cf421a876c8dbb16ec1ce42d3824e1b740aac3850bb6316450282d309d205543eb4d6f83e2176a6a7c5bf07391db63b68d4e8db71b6c4e689e90dd225fa6b6c9b3126e254459788fc8dbb08dc69f8d6c886b150430c84348db71b6c4be86e313951b6e36d86dd12e935b636382369ad731640f885d70bb635a61f8861c9acf01b430e4d59927224cc49889251ab224a26b2c4d90baa10cc30e4d63907a256a6aac0091aa935866b08d6313921b5c4ba4d638daa1b644bd4d61939e279c37589809abf26946aec6611271356e4f186d5139534c636986cf12f51406280805a8dc31b846984d59875a2c726abc1310266099a6a8c2a304c934ae4ad80b511cd33d60c5806a999b272c4f186eb12f930164cf89990dd625ba1afc2a504c9049e11b812702aa136467a835f140a1f5e219800c86bf08dc09384d919ea05541af8c870eda141427d87d7081e30142a68343111e10cc2ec88231a56322a602c50502aa15046a7435f8d8e004c532800c824f08dc1af812708c6141464383951aa2355c69f8c0500e201bc0a8814d0d7e2e446664d578cd213923b6c1ef0eda002a6a9c151029a33326a8c23718b6049a6a1c00b1a9d34fe28284e4999b024403441278d2e1b1c008812698b7141460bc66309c90d7e20783a3178e0e7428384e900220d7a3ebc66d046e1f5c0aa84d919ea19d41a347d7846e103c1e687d707aa19d423e8151180b31641a347d7881e0e8c5e3850708ba1f5a5e2ccb904c521be43789cd0db225fa437c6cd0d9625d23ebc47d175613a2272cd191a85049e274812706bf053408742cf9846099a11bc35f046e1a9c17d82fd059e1f5c02d4237846e34a41af84e518b234fc666886f072a009e01387ba90df2f1c62d84e689cb34a41af8ccd18a628a4271806b0f7601b416786a70cae2e1a11bc35f199a1a5c2728c4b09c208dc2ea86c1086600341cf806d182e1afe2dd85b50c3908de11b8a0500d50d7e666886f1a5231645e286a70d4235341af86bf06852f1662c8ccd10de34a46a68d51001230142198d251a962f126a8cc59199a21bc6948d51068e354c1ca806d0cd2355668c8ba49aa72f1c273810f00aa31a26a8cc59199a34a4508800d1a9f00246764bc5978a17526a6c4e109c62f1c6928d4b87aa119a6a4cc8f1a8f27546a2c65f1269323e32a8c8e9a87275432b89e890df1a5c2728cf510de2994270486f8d2e21bc2734d4180b231a269fc0090856312a695ccb9158534064b185fb12c92f764a18bdd1219206665c82668dc3340469586e113011f0632987c08037006c40c4c17982e205a564c96112ee276448989c511ea2b245da4d3d8562098a69dc009002934e624a89a89a6f1b444e44d3593ce273c37289ea90df0034004886f074134ce32e865313a934960468d248dbf1b7c4f689e50daa2732698c9ed13ca1b5c4bf4d2f9a5e193c32d89349a5f27a432a89369a5305546944d2d848625da564cb7d159108ce11981f383e6062a695c6c91a0133366668c590016055462c800b1a5305342714d058d661ac468285fb1a15349e33089589a37193c68d4cf5846e17524d1ccf51346275a272c155029a1392666c3f10baa33342704c8b9916343a68fcd1f0146065402d4d258246043a011c42b004527ce4f9898f136212244e54d23831619bc0dd4d21922a258c4bc82df126102a607580ed025202a268fccb91a3b0a841304d1b8cb2268268cc64f0ca2275a68bc2ad15f534564f58d138ca22762688c2b31951343e4eb865f126d34364f689b30a56273267cccf91355342e4e3852b135934264ec8d078cbe24e2682c9e7135e14ac4e44d0393b60eb44c646df8dbe279c36589c88dbf1b2436f89ce9a03)))) (q (q (ReplayFast.packedGroup 6 0xe8a0facc4b0cc607d226cc661125907d662581f50372103c12784d914961b7c2b88d6089b316ec1d1424f9896199c6258663037213ec2828c8703ea1b1426c812710de1b7c12782830a9a0524417837683eb07d43338c4a846f36644f241f5846e150c2a081b909b2103c26d81f50741136e11b81b9190e150c2a0812709b613645f28da116ce003211bcd37189606e4207823709fe141444985b690af2c34493865d125d15c637d8856846f34dc62581b9081e08dc44985710b6f0e8c2da8d648ae308dc0dc8c871b520e5462589f90b6e0124231845d1a6e14942758127140a287401185f903e2082c103854d02a605240748dbd1536279c4e789b513b2264c4c0891d11fe12242b84a9b953620343e58903139a26444d98aad13c936f61bb868f06e127e611b81b9190e34dc44b89f89b5306e426d81271b5127e60dc84d9140a17640f8808e846f06e426c8237046227e26d4cbe5011d292e26c8a4a9a6f06e4625840f0b760e8c2828c8708c61b7450e82091b52322a698c9ed0cae2762598ca9b101220345598aaf0f9627a46988b311a67273432b89c49a63255c484898b127e2c4c4b64b31891229dc2ab8b3112f1326e3678d3699271b944bd4c4b98662cb66998b2c9117222c3514c339a7e06e259ec4bb187d1b4e25986d293f314e429e800c911f0bb4157822785aa089c1b9486f90de27b44e786e313011b4e64d8566837306e41c2802482ab05544b046438c8627ac4f186d712f9190e69886428d8f1b1c4f5897d0db2272a363c6c70da61b444ba46c7939e1ba44c046bf8d4e0e5c64944df929e0c7c4be42d193f20a2c1478906850710942198648804b05a401281f5846200320dcc283011e2cf426f8a2909c2138c65a810b05a2085433184030dba0fc404786bf037207d235fc3f100d61afc2eb44df8506223c59e8127011e36fc6258127011e1b1c20184df0d2e2f1c17883d508ce04bc1884b3d811e1b1c0938b3d0d4e36f45148c328d7f1afc5e34dbd824e023c59e8dbd1897312c0134dbd89be0b5a141cdbd011e1b1c1414dbf9862137c5654dbd8d8e1a9c69742838506100c6de42838506139a6decc951a5d36ee17d86a69b7322a40f9c65b170d06e60f981b9001536de0f6818a9b6b278448e8993136a254c4c0827511fd36c64ed86c913c131f663e894c9afb25e418f894a9663059c47b46c7811e049c3638b31081e118c6438b4398462d0c1674b319b621a1c3638467011e049c5988bc708ce026c6be4b3181462cc26d9c2ed1a2d36c6047877f09c92cc61cc8c231662016a363c6c71b6135f63bf8d7c9b63023c34b877f189635f6618802683e707cc0054a4b8a720f362ea82310c390a0e16885da811f023c14183cd111f1a043504283811e1994141808f1346368444785bb0dba2f1c02b8059081e36bc25484e109ce05a4525854d001e01cc3088db0912701cc449488f8506023c4d18da1111e2f1c1ce805700b2103c6d784a909c2139c0b48897149615340078d7c9b6307ec2ec4daf9af2119a447cc8b011e268c44784631b5b2b246434dab93be275c4f2891b12fe254458bc5fb00fd2b263448da9042a098a481c6571591223e4d18399011e0f5423380a300b6026c1418da1162e199c447889717210b9617289ec8507023c4d1823709662f4c14185b512050a0e04789a309662f4c11b82830b76240a141c08f134612cc5e982370506240e5e38d788507023c4d184b3046e36841e985c11b560a0c38386690ada05d468489031b4f30046d3865f13ad369e3648bb18cbe274a141cda1011e17046d58d090dc2268c1cc84b3046e2c5c2928669113e0a0c4048ab31b4e2ec26d5c9a30732023c2598bd3024e028c02d8dab055e32e43838373041e09826d5c08f134612cc5e980a3046e30fc1e9868117c5240e1418dab17610b7e4a6890305be24f249bc96b13c2279c48e89811092254a141c96913be279448d893712a205140d385fb141a0a0c5394dab8cb624cc498890111c6247c0d385fb051a0c945398a0c9b531a241324da78cb624c46d2c90112462c4c48f4da3864a2bde1468af6959b08c40128acc85cb25ac4f089e7123a260417289529b43198c0474d9f855e322a5d8cbb1124136764e8865f1261366e32b89d09b33195c4e94d978cae258269cc9690cb624825c0cb81130a34e44ca4d9584ce098415a80a6887f272c4f989b1087e14ca6c9c9cb131e27ac4f989b119fe29f43ca8a7e9b2317ec5734bdd96262f743b74b13834e2c4a576c9df136627944e68aed1321363e5da8b930d5d123e2478bdb092626126c6c4b5187d290e65c8a42972f2e5c4b54d87863e255267fccff13d5358e6c386ae99eb193c4ef4a9b95362b9c4b48d6312bd00961f88024848f07ac123821a83eb07d467a4b93972625ea6c5c2a304c1360644b84e09a5b0fc429c84e099eb175c57e8cf50c39349e4d68aa511ed081631782050c51346e07f805a824304940904bdd945a31724f4c95b128625c418a8bdc8fbf26744ca89991196260a3e0cd1b0f8227a23adcd27124100763ad801c8c2f25ec18a894c873f185c4a0431d9a5a244a047c4e5079a023c1cf816907d62f1c3538a4507aa0f4c35087df0e1a14f418e84e28fbf13941e6839f02d21a5c5e383d5151a0fac3538b8f0a86138c05287df0caa197c4ea439f89ca) (q (ReplayFast.packedGroup 6 0x161c5498de1121619744894de1956e19744d28b171281377e4e289cf1222251c58b8974956f276467c8949034e0a1c55b4a93930225c449e890717262a4c2958ddd834e31ca6edc99f1b8719744e94d778dee2a3c41f8ca69ad32dbc00480a8824f049c6454c6b93ca17ec4f646d393a617ec4ec463780e218da1f6c4130bed049e6e18c6b1346079c15985c10da6049c5e38435074213841cb85f708c631ea093c1e70b82199c15986d309fa0fb409380270326344434384650a06321c65c87e31aee35ec6b4830e824f222c04d8127190d0fb642a83ed077d31ae0f3866318d6268a6c4cd8913b131ae36985c703ce31ac1d083990bee085c34487e298d71b4c6d681e70b8e12dc6eb882f08ca11a40228503190e026c3448ddb04c21f8c1058c6b0a46176c1ec83f10781376e10b81950a46009a6ecc66903cd375e27d84b308c934ee0058d3a9b87198c0f340cb819602426decaaf14ee26526d6c66703cd368e0048dbc8da71b4c57bc9d10cae277a369c1e70cc61b4c6984a878cae27b2369c1e70b7a16ec6d1899113461b4c33389cd13660eb4645891b0cd22a1c4a8814515ee23f2077c0a1056a12ec0774da383ce16ec4d186670da616f432b898912c2244c4e289ab075a322c3348a871292368c47a4a87814212ec6d68c3e806b061401a4a4f875a2a1a369c4fb149e12cc3698dc308cd35c66b889589a9b14141a04c938dce1ba44e4421d992625d20f3c4e51a9a06e40f3821c8213314c08484e2843b08746a34d4d89ca35345964dd592ca241454f89549ba719844914dd18a0a36fa1f6c07100220fb408784e8843b13940dc8b2d191e35340f3c6bb18cd04e61a98355043a04e40f34dcf92823736330891e9b17065c6c54d4d8a0a138c6a68c5309c203fc1f58a131ae921ae1f8886a9b970ebc517430f943e082c1874dc9828e05440764bc585562f12675c3eb19d5371e12583709a9b35346df48cd919a27726e2c33d080a01a26e1c1431a4937061d1826f128136fe2718d2508d5334e1f88cd28ae32a2c2b848cd9626253a03bc8cd00ee22d26dec00b001a1eea2e2c977138a26ac4a485c511e936d64e88a7f135536a64b1895b14fe255a514c99d132a29dc4c145c582ce020229ec33b168201aa012c3f3004913f602a84fc845f027469e40c3818600ca0dccd1509ca06e42e18b2d0a7a27546478a290a7a06e42e184e513aa323c4e889d3045e171229ec4e5165a06e42e186510cbe24d429e8a289b43141435286a105f22e3c2088407174b35e42354a298a0a319438683030d4e284c2f88ba48a7b194459681b90b86139432f853d1269126e4048ab30c4508be51480d500aa36841178977174a23d43b6829b0936266a285ca130a1628843524c6b9736115c21385d4989b07c46264189845a06240de4b5d8972119254dc42d0c391ea60828b5d0f5114f62588bd3014628a2117c4ff00ae292c02a8a9b0f5232d411781f90a7214f46354a2989fe284c1d08a290d4d368625f82b1013a05cc4fa4a2989fe31945c7869b089a28a2633cc6718c936460cb805a99a721345d3408f99e20284417808f190d30de50d8cf119c2345a0d7c1af19a529265248c369a9727944bf8d9112d1126e24d85909a6f195c4d94cf1897230fa047cc7b011d32f62f58c3298fb06640c38bb298a31a9431e86a697c308bc16b41e983d20b525d5c505152118fe0068be08c0f0aac0cb81d6837313940dc89d50c0e35142f483a11496319431f8a288c0f141432e89a0837313942f483a103721a8431f8a29175501de03e8077117a0eb41e342f185e2181a10dc5ed0435312e17a82c898670fac6184be58262016a5d9c7a907d6176a3d4cc5100b5086e17a824d03e2065c10d4605971e1a92223c7a9088d156630283b10af1111e503844702be15625d5ca4b191d2e9e6438cb4974b321c27e80a31a952d9e6118606966300245d34ae3883215e2227c44f08292a6e3038cb319e1292e5c786a68c0f0b5c16a8105149506960d286070af5292e0f8805a94530fac20a48a38412228a502c4ff0dfa2b8a354c6fd0d5127fe252846493f30edc01b490385320a6c470488b813611aa417c4b913fd030606080328e5b1cb45d944fd814613f236ec4fb1b1918ee35986af18fa17ec6be42ef85de32f226fc4df13d516de64384e28b6b0bec41f452387e60e242ea8431079913f6643846a880b04345148be505ae13a464384fd02661014291450180122e9227ec4fd0a0115c61f886110ba91376232846b0142131a26dc215190d0e860478665189507d6006810b09d106e62828b2c811f023c33181b8811f023c59641b9811e1a5c0dc840f074207d426d84e90a16004426e810f00e20f3404786970372103c1d084db107e2874105888a89bb023c34b81b909b635bc41f44db811e268a22eca93172d0e8e48581a71281023e04786631865049e0cb8264811f07d40dc845d0a0e049c0478011070a13a408780710799049e0dc81270745117661985bb178e07d427481b9081e199c2de80490dba13ec2828c8708c6141c22e84eb024e161c5028a1d046235bc2fc86110c76082c104800d1756050c6de80e910de322c334826904fe136c481865719f236d226dc86f139a26cc4f6852b16610e8e6438d6f09ba2f92127c037006611f20fac1b9081e312c12781f50b6a) (ReplayFast.packedGroup 6 0x20c42b8023134607e400782f91872344416c8105142636546b58c7c804719e404188570cd220fc166802304c2099c15a882705b20b5c0f881f7068a08c403880691a52187404c8ceb00b5008e61182f507d608c4013810d07da13a401183cc859b19e404182cd0332228c10b82151ad60b52166c67901060acc0cb8231004e04341f68bb3059a008c2a683cd16a60fac61143ed8bee0fb451a42cd821a32d420284e9059a0fac5f2826284630fcc11885f707da1044629816916461532118c3f3159a148c1188d65173120fe17c8c67107e1a14130483f907e066410b8d6b196520fe0cb87a9907e1dfc2f787a895970eb462e4813856a2d5239fc6611251154e275835306b20b742a988130d4d1cb63ce872d0e7d2ade2218bc10c5d0ebe1d78578949b06742dac06f04ad14f666380d8816f02dc000416382c6155a285c50b0a79150e017802b005a11d229ec6a10b6a1a8a0facb87067a07d216dc53d021a0b6a0fac10b159601bc2a18dc507e607d229ec61b03ee14f41f985dc94531acc35783130bf22d02490cd3713551d260e989508e57130462246b7850e298232ccd9712d1116e42b8de313450ec632b8976829307840ee82290379020e0418b2c8103059c14484290e920202041c083024f2c1c4d140839bce2c3422d89210cd2256c4ac895f090225544578829024e149449d865912ca1bac331896b0bf60c7c35b88090f662abc0418aa51b5211c447383b1075e052451789050b2a15ea32cc9591aee321222dc669161a1cac32c86631ac2049c29289a308b624a44da8971135e250c31d880915662c4c4868a4d16e205246f2445b88b61cac32c86630cba2ada3adc65d1389116e58681270e561964331875b134635846e1845b1bca164c514899288b7052422d8e008eb711746b08525127224b44918b9d1266247c527848115c2249447181490eb52a1647a89490fd32a943f984288cb3049c3318dfd0cd221bc29287e919b6052432c89ed12fe254448d8a85156a2c4a66dc45d10de19644d989cd13da293c4c847e999e619644d989ed12fe254457088fc8e57049c58689270cc61fa46bb899b0cd225bc4d2831b133e14946ec872b176a20246de898316e205241d14ccf857217043494103820604d2649c5bd1be52fae25e8bea992301141f047f58fe62cba325c64b0fea1912642c65912d1320615d84c318750916004800d1901052626180430b822d942a68153029209123f6c009001a002c3f64c818016205a636c40d08ad00663758018975b010c5d64ba18d5634121b2c00f174101e637c8364807b01e401e4c3d8be235ba60cc58d14ed2efe1588cda85ef0bdc61e4a8f8dfa2a3c58c8ca6803300646f847a98f52016a5d6c4b91831293e2448a4e9743324408a436589660d925cfc3b1173d089e1978226973700346a1403d803200f22e6c5d10b992d0e02c8c80911f0cbc44741a58b1e069259bc05916850e362cf838c95ab13b45df4a1d85862b52388c48314fd14f630d853c8c0f092c303470f8912321222ec2c308b91b062828464843b324c10e42a1854220c2247c679091d0e6e231839a8a5b1b046674065843201920d4c7150e22281c0d4870e87af0adc59b43418a5a057c2ab41a98bfe06a42bd412793460d04333812686831be427f8340824f379c6ff89a30cc637bc09388570cd22c1c6b083d7143a28a42c98de4945326245d08a28943b25644af895b12ae37844b043d797022e6c4ed41279bfe198c4d1812710ae319c5d682b507ae20fc34e869904c6098404a8209032a28742eb806b1acd2eb64d18def0cc62c1c6ff867919e6376c3348b7112c6257c4ad895511ce24ec2fd852b168e31b25b8ccf31ac2117422d8d051a16252c40487b31a4d116e2fd8cf3164a20245598da508b619744d5445b8bf62c9440687cb10121ecc559845b11d2370449e445b956634843d98aaf156617ec295808316e211c422d83b1175a10a43464def8cc6372e70089a4973727244b289af12f6263418d8a4e87af130c2708b9b07ad370621480b5010625d26d2c99512de23b421489409a4337bc4a34bad91ee239447a85891b9615ea3adc75b08ba2c94404880f15661c946908bad0cc236925d6c96f124e2eb46e04e018cba276255bc97712262adc4e94dff934637f66bb8856968b19345a2845496932d244ca4dfb93321b2c4d24df992a22c4c48d4dbd8bf6164c6de4baf89862eba6fbc4c11be537d626082b50d2537ce15e86929be32c0c120803c904708c44114def885223ca5bcca6d08511f8638384c116f110a614487e085cb1b8417243d78d2e0f5c1c3842907812a4e2f6864c904f023409180a69047208c2ed468d8cba25220f3c301104d049e0f38127152629ac282868d08ce138c232812314260e82549c8571526049c0f38ded8dda319a6f5c661133537a6330893095272a4c42b4dd9934a266436c896e9b5b197c32e89269527049c0f385871bb22a4c2e08dad1bca379a549ca931bcf267432e89d09bcb37946338b070d8a1be45c08de71312276467c8ae51355379e6ef85fb1452256c4ab8c5f12bd28a62fd8a29164937966bb8dda9bc71be46334de18a560e3a6efc65d134928a64048aaf0cba28a262fcc5f14ed2a4e0f381271aee36b46338b070d8a1be46ed8669152625ac4b0890512762c5c4aa4a939bbe))) (q (q (ReplayFast.packedGroup 6 0x77201ac043056e098c01a81df10620dac1d984e4806b0adc132819304c60bb45e288310086073406f8baf01ce27d413d84bf036a19ac0db85810b06100401a8bcb068e234c1bc84490e160f6c20883d0836b0adc1328193182d037e15b8265039a064c131830105fe0bb45e2804302ea05ac1ae836d0766037c0758bad095e0f0423d8073036a08d433b80810a8e1b0a23dc8db11a6112423d83db0862287a23dc69716a10f0615b826306020bfc17688db0b02287a06fc04301be0f040db858311a611241ef43c184f606f403982350dea29cc23d83c10022033260bc2b704c60bfc17688db0602010c073827b037a08d450f4b51882231a201ac2b7008600cc01a8b5106d2077a5e5c0bf02d62d4211ec23d062e2f2a5ebc427086615aa001c4fd0146015c0018b8f0d22098a5e1c2af16b528ce14381a714662aea5dec3030df61a8a5aec6f90d461a84289c513171d2c8e1318c2f0146085c02d4b0b8aa211bc4e189a709e22b1a319ca890c661a9a09ecc9b1a6904ee09e813b04e12bb667888f4879300e41e44ae9851223ea541c65d0f75290e32889d29423003469d49f7920e0a74474498d9aae3652445cb23138d15e62bc899c830b06140de4803835a15ea0aac15512911f260b388ea8a7f1af44f1853f13a51af64438bd7123116762ce89e313a6168c4c6459d8b3a378c4c7461b92be251c18a89748b3b16746f245b7851627da29dc2e10e2902063318081165914066f6898b0b4627421bbc44307522a5c666855a821337144af4103938e26644c38711135103fe1bb80e106e50206040853b0c35020607f866301020e6428085b70d7a139400785050212040a35ec66301fe02042db850107320e5427280ff0cc614146f38a4b171e33c45098783014619bc133826303260b02081c09b01fe141464e8a4b171e1f240be8103142516de280866309ca1af463345a5946a274229fc5a5122d142e68d85b686cf0d9c497410f80b6150408745018cc6352219dc06518fd020662d808085b7368c32885008103142c07f86631422314c27084e307d60cec67884fd111611945de846b00b611fc04982db0a7e36fc034866b032a07bc3378d231486200c32880808a7f198c08585411aa90b6e03782db021d0cee285833b01fd142e60b853f01fe198c28286c1185611fc25c850b1af20fac54184fd1426292a541c093193a19bc64780819396259c4be894f1362020447d450b8d7a142a401cd4312ed0f1615b880286772d741e241e9867607a20aec15d16c11aee1dc838886cf25240aa8d26824b0d9c1b68c4481ff198c07f81251bc2139207fc6631a7e198c07f89d5024a314c336843509ba351207fc0ff024a186e6f08c168c33264454189b28b2f255c4b08c1912b507d66908ba681ff19b407f81250cc6165c68c40ff8c9e07d433180ff1a5d07d60928ba705b618642a081f48b2f1414629843509b90f165e184e281ff04942828d4d09c6314c27083c507d603fc50986bb1ae9150628285f11b750f162828dd118a610d2092c663024a377427241258cc614fc29d89f30cd615041df8525024a263c58589cb13ba26c44f182db0c360eb42c984430b920f141c585971a5e219c26e45c998821e5a2cbc50518561b0442a8d79098e0fac04b809f00d6284c2e441258cc614fc29d89f30a4a19ac092859709d6193c57445978cd6198c29f853b13e604946f98cf51be2165c29284dd0716193c6b98bb915d937ce33181251a5d37c63278990824b141435e86a10d4a284c092812f09ce2f1c6154def849a065c0f04ded8b16165c4c44de78de63532666c15f178109a6050826895d3277c4d98991075a2ba210ec21d199937962d489889bc7167c4ea4de18de235326eec6ef175537164a38b1112e92ba64f289cd13662ba44c84dc381360bd26e0c5a30b4a242217ac2cf05ea082416c4dbd82ce23d26d4cda51889334e5f68a728c33150430c8cd29b4b05ec094812d08cd361e32f892c9ad7249432f898896f3025c23443b1876225fa550cb791541359e27e8c8a8bbb2f1c2ee4d658566312a173c27114da0b9a6a1c9c511ea25244b08081135534de00186c081af024c06b48b3875a069c14680b511663172694c92f1a4f26ac4a48b2f11e934860f885ed0bad07b60f682d89a170c7c0934d058cca2f9257fc5c1057a2bfa675c7030b7a37da648c707097a333c3f08c9099cf2e6447e4cdb85f21a92663c595153d32f649e86d7129932162268be298fb069c2fd8126959726ac4c489d112922b2c4894c4d91be24e25f2c45b00452f8632b89688e570aec0ba872a97671be42854b998cae23d213ac9b313be264447e891b04ea25425b8c9df13da246c4a88c6b028a3772398c843111223243984b55837a077a5a9c1b503bd2c8e4af8975128e2c4c4884b0d92d237e44bf4ad997c20b62568cad90d65066e0cd814894e70f7c1ee840908ad28d64bb89491626244a03fc955120a258403f893a907f09c45bb8d868f53197447a44e992de101632e897687db234c12b428185020a1c48040238cce008a093ca730d61008e0938022848b198412242cd83f20b3467386110016042c16c8cbd1845008e42b80231aee268a166c61303ee339a118c98102ce23fa011c857004637b44d140998566170412b408385f21ea46268cb300d601a456840238cf2) (ReplayFast.packedGroup 6 0x2c0068009006e00c404c8b6f0ce212b45f2847d0cc6152a206c83b0cc61c22205c00b001a002401b803107ae1fb404c863f0b76038440a8669181601e425b86630cce0f7c384881f086e0c7c36c852b07b61c9c3e643db8b7619941e243d79b46199c40f866918160f5c3e680eb166222cc33287bc81d7198c38480eb01c220543348c0b00f200340058009016a0f6c40286f71756230c298881b0fd21ecc3d188090ea222dc31f43db8b7a198c38480eb01c220543348c0b056e18fc38184b30d260acc62343d781d60384334800d0016002401884bb0cce0f5c37b8703170e0f6c15e8da887b70024005800d01d6199c334803101de311a1ebc0090016003407584bb0cce19a40188c93048b03bc62440eb801a002c0048a83102d0386006800b00120384454878b19d903861228a5703e5026625e83da80f30b6c334809907ae1f3403c8a110012002c00682db0cce207c0188c810e561fb4244863e81330024005800d05b60f5c3e68099056a335c454409987ae1f3403c8a11013211fc006800b001200c45b780ed01d60384094880502f60fb637e83d98a1e2a421ebc07914220024005800d08fe0b6c333881f006e00c4248848d0fda0f6c31f40e1813211fc006800b001200c45b780eb0142311a03cc0790fda0b6c006800b001200c433486650cc6199c60587bd0e12207c1d68489092218fc3e6872b102a1b5c18f8b1c80f3187c1eb809905b611fc005800d001200dc01886890cc6199c3428a73173634dc2878bcf00f2153c070856887af0b6c04c83d7102a32845cd43d7801a002c00482db0f7619943de861f06920f6459886690cc60f5c60543d9801a002c00480310b820fb21ebcb170e11026616d847f00160034004803700622dbc469881707b2207c2408483090e18fc3f687cd07b600541eb80ed1ad205640ba86690132199440a8c0b17ca198c598824311861c2414385310dae0c7c3cc8b7d06b10f5e0058009001a0b6c40b83d9103e121c1eb43db8b762fba1ecc66705b50f5e3e682b5155105ce04f817301d10c16627850f04320c121e8c8150c7e035440243c58976010c1d982bd1b5201c403783e10c8230d40c2c18503c109ee4d9886f04f50f06517857c877b1e1452386b31a290eee1898b388773338423443b78cae27021c9c40f04ce355c231851c870f0f840388b650aca15ac096817686f3230404088dc86df14ac2938953010225121b6cb831019021636a85fb01090dae2088a4486c7103c290435d89662f4a1a3c2e30a7509ee13d88fc866b25d44a388f30852257a13dc97f12a227b4686827a8603256c15bc49b0f550a563d58ab5085109ee24d879884f319744b7424f935619744ca424b89da2b1a124c2d905aa05344284235972e11746bf422d92aa1b344b441cd91de26a455e8970837314e42258564825704ac0a1817a836f25944b0883312c506be0d78946836b2c946bf86b0835f247c472893d052a24ea0b8c2c900b5058e05a848d0655054625d8b7882971a8c35281498be22c6a092c7b3185903fe3cb875f0e1d037e3f4895281bb13cc0b140cd9392271c55f89ce818b266c4dc84ed138902fe57d8c3f01170194656403597f6028434e8b8f00670e642364027839a00cc15b804301d620e406283c5014202540b58035004e022c06e80cd01be02fc06f808b00660f140b58043056e03ac05085b9036e00345a640bf817e0f841ee8a73081237bc02d40df8066010c15b80eb006a028405f8033078a010c15b80eb012a0314013808b02d60374066803707720e1c006833504920f840a481df032e2bf4116805b081a1762066c47d076e093a045c0270066330404580c5008616e41de83df0892016c0cb824b07ad022e0398033078a05ac15b80430116170433483b3024a0dbc6888b54811700d40198043056e03ac05087c0804f00cc02182b701d60284013808b16c9009e01983c502d6010c15b80eb012a20e406380dd13f2010c15b8033078a05ac06e8839018a033401340dd832606bc0054027806a010c15b803301d6025401340cd818e004c00683350ce219b4333854b037205242008d90818f151c040854c806b031c01980c5078a0c0c01a8363167d00d601983c500860adc07580950142031401a878b02d60ed4006833504920edc1dc830301fe1bcc37d8676818f010c15b803301d6025405080c5006a1e2c1818839018e016c0cb8cf6818f0e4c1ee83d90b7e1124636840b0d4d031615b809d02e227d205fc5c10f8100ce0e68033014211a4678840f178900ce019808b8b822cb201ac193060633da019c0bf039a010c0198071018e05ac39e803500262db201ac1cd056e00cc0b589f5013a031c05f80c5008601c41f0814b02a2022c06f814907ba065c12f838700b6103416b8822806700d405f81cd056e010c0508095013a0374019808b01be0f741da83b716de03341248b528067004c0c987ad001600cc1dd8b4c81bf022c1c98cb900b6092c0da40bf839a0adc02185b9036e02fc5b783bd01be02543398671019902fe2dc82b700861d3c0e680bf02a205ac03489f5077202741ef83dd081232e46e3805a836f06dc12481de839b12e42618b2c836b06d40ef837104f206f20dac07300de09240ef88d706e1037e15b804313ea0f7c1ee8171081232e4601805a806700cc06681930362)) (q (ReplayFast.packedGroup 6 0x145610b819889db27644e28529137113a619882d4897f0cc400644af93d626c41ef89be82e301ac3328b2c80d701b42f7817080d301a403541718cca1392036c2ab16b632e40b8406b80da01ac006449b93d623ec4df894f12ce26c42988b471135077e051846a830b16f425d8669008e06140ef4487812a23d424389aa88f7258c4bc894b085223da22bc5a11235112e051805a8893028425a8bce883315243ca881a881b14c451e85488817321c67843e1930202044b943d7990e2e921e8c6af044a1aca1dac48b0aad092e15787070d2504fe6fa8d8d01422b2463a40f98d4a145459f40a78cbe26e204ac9ab12ee2a144b04009801215d404a80a301f201645fd8457014e09841648217008a1a8c34083e0814f15d404a80a301f2016422b8c1d0d120f82004c575012a028c07c809b014e00240ca82610be21a1435140f99636016c35380cb88221192053c575012a028c5fd8395076a119458d80a704c20b2410b80450d461a041ee40a7872a30741ee868f167d02565fd800304c6099c546846708d2307458d8519072a2d0c0ca868f0012334c03881130195000e17c813f0df21bec37686f7014e003c00880f90aea0f44001809b0cce098c3db82a7183a1a3c348805908d2370c1ce810719a6020e0398344800704fc00180f90aea020c37b86ed0df21b1404a8669049503e633380f90cca26b207cc13f0df21bb404189a7014e1bdc37d809505f2000c1e8831301f2273c47f89d91bbe1234362809b04c60a9c348895308ce13ac5634083814e0044007813f0dda1bec04143d1814e003c17c8763011a2cdc3db40f9934e021c36282c307a219a467980f9136e23cc4a38b470a9103e607c88f1132e20ec4a243d18022003c04d8ac304c61edc1538059042e082417a8249020e0d1403983f50bb10e462468ac681f315244048807101a1ecc3bb87cb08e211cc07c8b49133a19cc4a040f997e613b456a834109a613442ab841901f20e040b3875311f21d9c6108390814f04fc37b86ed0df2025405380030cd2341436286650497199c12783d1134e33cc20683d712a626944e1824b11fd0f5e1eb840a881b23cc4a38b470199102e4cb899f12822d242fd83de87af1a3441d87a887a323dc4f089ad133a252c41d89c685b7284c093c0a308cd029e09f80a70efe0be4342812683e7119423384110a3d029e09f809505f209e43ff80a7030f07c458d40a7931a061c10480a702621a1413140a7814e1eda09fc2f90d4a07cc09f82798a0a34120f9c2f90d4a003c59f805502621eda09fc2f90d461a9420987ff041a2c6c02d898d0262061c3db409585f20ad457d826104c6341404e809501c2082402d813f0d46104c352413f85f20ad4131809d15f6341404a80e104c2061c10486fb0dda19a409f806f1426002402d80710dee0fa457585d4827f044456c834505ad0026036806b00d20022070c2f9027d000e37d82f912ee000c15a8afb04f1000e37d800301c225ca09fcc991871049e2f78b2280071bec27485050efe049c0018a12824f14143bf810f951a03ae0518a1281c31bec37c89750dda2604474852901d60384333897081d71bec37689810dee1b1435786651725038640487b302c619a449e40a98f8a1f0c3bb8a47184d00c60b3849f0ab9005e298813f15b611c200ac20703b5003600482da80171b944254009801a002c00480e1002a005c33187090daa1b5c36483d0802f002c004800d002e18fc01888a9015220143c18b5c81531a545cd4031802e18fc01886f903e500c60058009001a043c1eb881500622cc414986630e120f5c40a831f1662002c004800d01c200543328c7d0f7901e60d381268063096433187090cce207c0058009001a038400a807900622dbc3348c0b0cca1ef407585fb08161f341d982bd0fda02a401b8b9b1a6e1e42205c6630e120f5c40a831f0cce207c00b863f00f200340058009016a2cbc32d87711566201439a8809103628343c88bb30f450f7e40d853116fd0f5e00b863f01aa2e6a075c667103e002c0068009002e18fc25984bd0fda038400a80790f7a2f9446180378a622b9200bc6630016002400680e1002a1c2433287bd0bf6199c2a887090012002c00680e101d61fb433287bd103e14ac03c80370062005c3578587101229cc3d984c30cd21f345528c0a802f199c40f87090a561abc4048aaf002d091628285411969005e333881f075e14ac0058009001a01e42f080170d5e2e7c40487b308e615ec517810f8cd22042075c667103e002c004800d01c2005433287bd0b26198c38485fb18bd0386333800b001a002401b803107ae1fb404c863f0b76038440a86691816207c06383df096e198c1ee8709068a0e6407587911b4a043c006800b001200c45b7846310820adc3e6410f8012138c23381231a4a043c5b38db881d70034005800907be0f5c3f68031006e1eec04c863f01c220543318709103e03ac3348c0b116e20243d98163048a1f321efc6691816207c005800d001200dc01883d70fda026407088150c7e205c1ef84c3081a1f321efc00b001a002440b803700620f5c3f680990c7e16ec07088150cd2302c03c83df0cca10dc5f2866311861c2427686d9119e22da075c3d70fda16ec005800d001200dc01888d30816112440f80eb0f9a130c1d98aff0c820f7a224c3d70fda) (ReplayFast.packedGroup 6 0x210c4e28cf9088629f41968809100e202c406880f09ea13e43d9875715e21f2c39283a70ab6057c5e0800105c20d3c39886030aa5000616382c5011203ec3a987550002079438b436d839219740f38667049e120c1b6439f8392199c12784830cba268c0f38b0713720db601b866513a10cce37c80f8865b0db45da40f996ba14e410c80f885c702d41468aa50fe62dda04ec09d17510a9e3e4896c845f1bac56341e7839219744e981c90cba194c4ea89a310ae35dc37b81e7045e16ec3338b6b054e204c47a42a78cba194c4ea86690006033c24385e917790a564bb876d0db22b42117c22f039219744c481e7138a268c42b865313aa000c4b086f70cc6199c33286690d16329c4ec824f098a27444a4869f064a293c5de86d912ed08be0e4865d03ce27144c484951346215c32989d5000625846bb86690cca25244e886630cce2764276824f064a36d452787b50db228b44bb80211595079e4d18a8f10ad07264f78006835317e463c4007800e2682054c433018d00fe01881670996156a003c9a3000e00fc42b8b8f0d4617a46338c65167e03e4098885701ee301405440f7855e079a054c96f0cce2664275899710ae26542938263054e0ad44a0833311d9001e37686f7134a267c59d80a90df2266437d896f0dee267c37689a50d8a20d445c887901ee177c50981191336215c001895915ce2024405880f155e2bc43328b2917ca2674485899715021624289832d033a18ac2f1866704722f044ca8aff02be001c05988ec81ef03dc37b899f0cca2d7a07bc6f913321bec4b786f7133e1bb44d286c5007e20d445c8879039210ec22088570006292c4ac84eb15ce2024403880b155e1ddc578899b0cca2f944ce8579132e0cb45b984d3045e03dc07a838117822f240d4422f865a13420e4c6fb12de1bdc4cf86ed134a1be4362803f10ae26640018b8f149625642758ae71016203457887cb0c5e090c4858667132a14cc6798665045e2f9428e40a98cca1bdc4c1899f0dda26943628be5133a265c2fd85930ad22cd201fc66517ca26744cb89a3007e260c3318667134a265405486c50dee1be44cf8b81006d02a60e48663134a19945f289970cce26542988669007e268c2f780590d4228c43518b190152176c16e87df12b235c40f187b10eae0b120e4c03f0cca160c42b403f934617bc332899d17ca266c42b8003177a2d744ac896f133200fc33186670cd226946ec824f134e25041cf889f052a20244768ab309860ad4589869312161bdc021899f15f20e942008b4c807f17bc5ae8999000625645de83c3133a0fdc2c385c10b76267c602866912de242c1218835117225041d1839f16260a1c424876f15660b8417187210f121c540e48cab007d160e024898312162f944cb899d0cc6199c33489a5132a25041d183ad0a6222cc62e88ed0fb21f6c15a87350ee6315423c87df08fe02ac07681750d6e25ba2c0c70f133115a653b8ab110891576371848d1615146e30886130019144e2c485fd15c618a2041c071010513de207846889b3027c0998466838b090c2d081c48827325437b851718250d0e038807306850d1662685c105660d1434984b71b950d1633386f90dee38044d286650cd212dc4f080090d3a29bc5c7432d8df21bb44cc85291349066e632851301f104b64c88657131102a6682851b065a1a7437686c5025a000c27589a7033633cc6af83450cc225bc4cc8997015223b21a2ccf311c624b449589230153059c05485568337341428d832d0dda269c37b86c5025a000c275819b124e24cc496892b124624a449c8481068a22dc422891f0ce62e721a2c809101a1ecc3e5847317fe155c0558b891249053616c82d5029a0d120cdc669033510162fd884483370af4682851b065a1bb44d386990dee04b400184eb0cc225bc4cc8997133e25044ca89a5116e201c40687770f9613445ff83e3130630c461e86650b82010c0cd432d9a0a146c001841309b2104c682851b000604b43338669065a3734682851b0006374c39f8d050a36000c33088e31076198c49c432d8826341428d8003025a0cb433386690766199433184050d1a380427b865d137113de45b88090f6619842ae89308827341428d8003025a0cb43338669124e25bc4cc89971282104c1d986650cc61f7c4d287b3095b202445b4413932a33cc4768ae111bd0cce6798ac6865b341433c832d1332265c294852716122692196c663065900c63758030865b341428d8003065a3572018c44300610cb6682851b00060cb429484d8825b341428d800309ee04b4196c661125504b6682851b000613dc26c8d050a36000c27b86fb14ea104c1798cbb066604b42948d5c825b13dc2b48d0509d6146c00186fb0cca29d420982f319760c4c199832d05721474096837b04a237a425688091aba36b42c044ad89321ecc3308dcf154a24e44998b9d18c224a436a86b5095a203449287cb171515a627b8d050a36000c2b4866111c515a627b8d050a36000c37d866514ea104c1798cbb06260ccc15c851d025a0dec1288de90766199c4d38569101219744ec85818da61ae22b4c0030f6619842aec9250e2224a22a6c2f305a9152e4f0898112a62474589896a8a8f251c44d895e802b064400a8d4e8a770e745018068891f123c4d888fb0922263a288c0a30a22119a29ccb1918c9))))) (q (q (q (ReplayFast.packedGroup 6 0x24ec03f895b074a058c473432b84ae06d628786f9179e119435286a1025e086465b40b792d6258c6cb896912ca17ec05b895f01aa255411681b50cd2199c49d895b1a560f7a0dac9630cd206d403f41b78df2143c25984650d4a0dac35040b79b2e25a412b8ca112d614a44b189650bf61b5435788091566255405b88e70cce256c3118669127502de4b0896512c6365c4b4896b0a5217ec36a86af10122abc4058af1101a1f2c1ee84f312aa16242f187b3105222bc43681b7120a01fc6ea8243034a068433a85e50c5e256c5b0873306560ebc05b43dd92aa258c4b585fb0b121b542f18829115e21b42ab855502ce05940af843b11ce2f040db862b120a17940d28b608767008c5f043a58cb2198c0db4257880225620dbc96312aa25ac11685af12ba06d44af80230a3a202455789650bf625840db8a81074a067433381b5057a258c2cb8043098617041ee8cd300e6095a0dac95512c633ac4b2866312d608b42fd8d9712d219a437c81b50cce0ecc4048aaf0b2d16be5f282930b5e34e4186c4bb07b60af424385050d822a346d78a1307b20c341d0821103c2010c5e345af960e1962149c41317c901e614980788a3b14a428e44458c5618b42d484448b430c8c590422d869208b463186d7004625922c1c4890b910f163758ab6858732041e24133858604ca2c0c6ab0c750e8e24683a2873f1b5c1cf432d8db20cb2291c0810a4515e60408acc8abb0adc2ae413d8db2294a005c49d0015045630a85d4813719e409e4069813601a2080c10100d1041e0838068812f025c034410d821a01a2046c08d00d1021e04380688023004408a41118022044208bc011022d032600880c8801f003c08a4553852e305229dc75f163d14ce4de89c10d92270a01bc491006d14763578d8f1a01144e4ef89c118d626442b489b282a3054447c427584ea25fa07cc48d01f1141e44188e9120e0a3449e44f9896e022227ac5951605136e5e18088852b14a44dd414593be2c3455a8294826305146b640e182622c6c282809b0412038224cc30302e21a8a24ac0a10e320ab46568c7b163505460a8808887b7027c283846682a3126425d80a108d2125433484c502a2028415a84bb117e2bec1ed819700d20e5c26c805a82a312ec007801102a230fc207853a898b012433380ee86bf02841af437b978e21dc42c85d484ab0bb43a2888f04aa0dea24acd990929023e0478be4892b279424a8499976224ca24ac4c3092a00d46ed4495856a130c05f8dda85f7052c17d8a2116361a82243c4bb0a0a2a3404f8c8c8907028460844818b7a0ae4010870504a212dc0c280730c95116e0b2855a88270acc25d80a1187e34f426d826486e7248c18f893886df251c1b78942828f0dec1b9814710010f6e1598a0087b304bc10a825f06190e8e2ad8aa315490e7e2fd8d0a86db15d4491890112722e7403cc31f00f10d9e6d889de852b352c4ef40238cd2008a053c3ad069629fa011c3a3052a008c2de85bb00920e7c33380ef06ce0db437b83d90cc6342429880a6852b0e8c14a840106da008c2dd85bd1306265c485894112de2cd41d68c5d17ba1f644ac87350ea216021d1c29508020db401185bb0b7a199c52b8983132e242c4a08995075a31743ec87350e1e03544cc42958802008c2d7899d14ae008c2d7866707b6100401185af133a0e7c1b685bb0b7a0124077829506cd0e7e1cf86f7195e02221cfc36d004616bc1cf89310cce0e8c14a83db8cc627821cfc413069e008c20985bd07b6008c2dd8413073e199c22d88e3116624a222dc65f0827008c2dd85af0b7a244c4c489d1129223d433388b31355100622c808887b326ac32f8caf12510e8e32f8367125e1bdc5b18dea86cf199c01185bb1ad602241b3836d004616bc2de86f7074625844d589b913a228d43b887350e1e2a4428789c487470e8c01185af1b3a0d3c37b80230b7a16bc044836707b20eb462e83db8cbe2402053c0a712550f663ed87730fb21cd446583d911150e8e32f8928873f197c492436d804616bc37b8bab17c90d9e37b841315110d3e32f891e81bf25ac47f80df13010c1e651892885c30c9451340238bd2008a048c09100d106be0d7895282670d9c32f8929124610a447140238dee1a8401185170111008e37b86a10d4604cc02d8b8f148a325410880230a1e022214ac9ad0a6226ea127cbd91371008e37b86450bf219a433182350cce19945a280230a3a269c25b869304fe313435c8809101e2acc392824f07b60d9c0d7865f11c6248c3118928849f36741178a251202197c489422f923e079e32f89488047199437b8bab0045079617c805305b2023409180e0839314c45da415d8a1e1aa207dc31706320b8466440f98a4e08ba062c55702ba1552044cb2d1346215c19981c90cba03e44bb80891312215c4d1800312c2079c4e286eb0cca27445f289b9018a198c4ec84ed14a620244068ab30f661f2c07d88f5098619a451a85c10cce010c12784810fd62d3c56a40fb8cba126414a40f990ae268c07bc6fb06060c1c07b8b3e8113072432e89a303ce022407c89770cc6276436a80d5138903e604486c510ae268c0f381c90cba1bac07c89c48113072432e80890cc62762044c1c90cba0db44dc845b1346072432e836d10ae000c1cf876d12ee079c333824f090618044b088c91112) (q (ReplayFast.packedGroup 6 0x2221c3c0a1117e065c66143638606347217dca570111083632888c880ef232403b82fa81ff035446240778112103c46c8077118a035420788d900ee231437c834509660514460805d00be0134030804b009e211c01188d10cc623742fd859500f601f445884a9041a0e1a03bc40f11b2008c4688077097a0de203bc363116a10041b188b500ba017c02680610096013c1a28847081e236401188d10b2a199c45e80ff00ed14ee64e808886c70b0c1b188c5081e236401188d1097b1b5402e805f009a0184025804f068a211c20788d9004623442fd8595179a1f9c5578abb0a410d8e25e83870cc6237420788d90df20d140a288c100ba017c02680610096013c423802311a217ec2ca807b00fa083436b83628a5b17ec106440f809a013c02e805f00c2012c20745218cd222aa27ac39508c9136636682c289531b5c161440f8cae1cc2205c60d0bad0d161a288c8880312241c3c66711790d8e06a88b0868b199417dc65111a906460608090824b12c453840f780b631d453740b7820a042a052c08913b2341c05280b716ba34c205bc0a517d224e469886f90a1e3032052c66513b2199c4f08089014a279c05b80f7037e162454383451942264c09281910d822f1c27084e71b5e225c0828a3909ea0432092c9b5075a279c4e784430912260444e88dd1386269c092870f15ba057c0b387b50bfe17f439640a5814a022206fc46909b20d8a052c0a501be029417d802301ee02dc4f682bd08ce11a4207852109b2196c131893885f7008c4f680df01421ff206fc02313da1ff407b80b70042199c33480de814b03dc05b819108ce0bec6d783eb070e24e4051805b0cca0acc33480a508250bee0c880b708ce03dc01189ed0cb624e40518d65059a2e9c2968ce8816f199405b424585f629aa05bc0b70112328469840b7811212ec05b89390cd20912092c9cf1386269c3878aa3080102de04480b70d06022a05bc9cf011212ec47f898102ce10c44f084b713261164429847f01ee27b405b89c30322102c3348953154204944b587c71aca32d42928400881727b433480f70b7a022425b84bb008e0acc6f789cf08fe11644298993086223fc4c0816713c202dc4e181910952254c550896b196a0b344498a62848b278447f895308fe273c22c84a9096e214c4c9853b0f861e1420589810862059c32d872f13da25ac01184010a4a09144d3440b97ea196c205453b875a14ea188c895109e1c4a142c28515ad0b9e36482c38cc62372126c70116c50646040863501110296040802301ee12dc010886f1302273c12689ed0b7a254c33389b5058623fc24680b505122a840b3896b1aca24e41738313062202942348395021a06446db81e1033a00e43b58272882716f420980471bdd18d64ec8505150d148e1f986bb0a4518be1818c8c8c2b05a406384e0866f004c19b46018a0a1a9a2f5c6130bae07ac67443b79242093c29883b68bcb12f412545e3937a14a44e4455d91f225ec4a68429135d0f3e1e780e881ef276407b8d06881732844f640f78cca199c69880f701110ce60508afb08d20e64611419b856a2f9420580a1152a2bea07bc339096e19a407b89e10336008c0018d6100120b7449b40df91fe26d44a98981139e269c2ae80df000627b207bc0f71a610ce62f188ff1326199c48e866513c2166c33483388bc719a404484c51a1117362338465013e13d650986be886321bc0118d608803273c4f38d6110950e1e0118be6867326d424889b512a602d41d681a708e9066e0cd86f91a61066e5f48939033634c212ac4bd055e208444782ed04aa228c16982d909d205d44138c07001a13ec0dc43378bae176c21683f485cb2e44129cb4b0c3908ce32b8912841b100431741459a6e2f92072c5df0bee248402a8217041a086413380e505aa09240a682d904662134037808d0b9a0442072cce70e921b8403f82e5028a0b841d8876f0cae2bc411b89d109ea244a071c2d506720cdc006407381120e1c25e85bb0e061a4c229807308d2038c5fc40738e0616ec3338665070e12f434984530cc60e541cc84310132038c072835d198615ac129807300de153a129c25317ae0fd45498635040e176a218cbed00e610c4129438788a61c0c2dd84bd008a199433383868bc310445c745d9816602bc38940df91fe123406f43918a4e0e422d0c0ab01e2024229bc5a10f2a14da2e4c151137a27244d78933129a1fd40b140659636019410981468b5f32943c64597816a138e2488418885731ac4ef410b82162b6427184e708560032085c10b14550f86293852b07c115963ea84048a3b0eb42488b58859b2d9c16683eb0bd6140c273802502190a0649186ab12661b5c140436d93ae1b244e94281924624c448f828106d9102602d8c750aca102423244838046322a21dca9f08031f9442243dd8e0612cc34943b38562120a152c2a515f50e961d08dd686d719a411685bd09890cae55a871c860317e41ef4257832a099a03fc66500fd01e62fd86d700f108b625d88ac816f13c405b407f8cc601fa05bc52715721c3a045c14b0116319203fc961076625ac4b189651b2e17ec4b480b712ba19a412b8a6b0df2257c583895512c624ec03f85af0cce0c0447340b79b2e25a412b8ca112d6365c4b480b708fe0cac4af8955045a258c28e88090f6625942fd86690cce) (ReplayFast.packedGroup 6 0x199c3328be51bae05346968bed0966011404c83fb178e14440b4810b8a362caa027c0fd0cca199c33180a517ca013c085812f033612dc08681331a660ec40c28920826714140878a4a825f042c333866517ca013c25b810d01fa198c0528669025e322c011816d00fe08d41868ba110122acc0994185856e339a097c10b0cce19945f2804f096e043433180a50cd2120c097816d046a2e84140807f0cd219944048ab31b3a197c51a416d8cca2f9410681d2825f300432d8daa8217042c5838c8a821719945f2804f096e0434036810a821b140c537410b8cc6029458386650cce2f9402784b7055e30ec4908d330a56066c6738669021a01fc0858b7113ae115c4f2410b81fa198c052810b10122acc170828d046504363328be5096e0abc61d8b0705da208411782d31146321c23182d9042e0654291810c8217198c052852b0cce19a43328ba11ac620f418988210bf2228c58740ef92ea0f844b8409f833609ec1578c3a809f199c3328be50cd206140d7810b0c220efc02780590bda115404f86151ade176c6bd88230312082c103812f0092322c077826707362154034412f8b7a193434281d8813f042c2e98bc707e606bc308804f00b211542f68613030a19945f2809f08d2322c3328be50cd201a40ca818b03760acc209409f8d061a1c345864d041e08441308c8a809f06bc085851b0bf20614333866517ca03f433180a50cd2321c0b483eb178e174c0dc805b0a1613f404f8cef0a4a01fc027889b1252249449881e71011042e0d786670cca2f94085812f190e07d430a84e10baa0f5c0b68a6483eb06bc0978ce90cca2f940c28bc71acd04be2f6884d0bae108c10386490d02191a085c66517ca07d4690886719d20414273810b025e06e2128c96d056e23aa0f3caaf0f66147460c88f4835f061433286631a66199c49080a5025a12245f280fd03ce06bc25d8ce7056e02d41d8822f0cb20c9446383ad15ed08be333866517ca198c117805907d631bc65a85790c2a225c2178411147211ac505808c845f198c333866505e20cbc198800d10d60fc46c041e78cc60294295866517ca03f433484eb0a06079c38e807f0c76310c17841e7901220343d987cb155a276c28e8150835f0614333866517ca198c232837b178e36020c2c66517ca008c28282450d061b045e3857909ce17c40f940fd8cc602943348665176e06144a88023129a17ec117807f03ce2f9458380970a0a091407e8b250d06203c3608daf0e4a0e140d7825110ba10d20d7c07f160e117407e8023123e06bc18682de83cf198c0528669030a2544011894d03ce32f436a80d5128d079e3348949069e19a40c2895103ce0ccc4a341e78cd206144a880230cce250c33180a5128a14c4332822f1ac620243d98bb70aa21c3c49f81e7123e0224128c669030a25440118bb70cce002600484b706122e3c58d8a6e801312dc004422f8cd206144a88003045d083617e8279016d074e2a0805a830b19a40e940218902008415c82510c2612dc0c241b988d6119c25b8bc682db004c42c40ed81da146a0a9cceb190201ca076c04901da120a0a6c4fb17c903b60b6870309820ad46fa80ed0c72054c2b5414588fe121461f8872826337042d68912820f31d42258c7681ff1b1404540fd928e24f437586e3129a008c4a840e39b0a2782047c9f113c6277448c89eb129e17ec0d3832518e501de45185da805f16a454c402d85f20a92014c02901fd00ae3798498805300a4332888c805303fc014866710f900a6014889d0cc6225407e802c805300b401480fd112900a60178029110200ac29884790f6a28b404788910046038a016c029110200b4015802f00ee2254083834b08f1041e2988663014900a601480ff80ee225207ec58b111100a62ba8029012e038e44c86571111025e5f284b30df2051203dc70317ca13ec1ae84b308a62fac0dc812919222f8a014c57517ca020444e8029110a14ac03d87b50f721ecc51687731012023c44880231132025c365885f14fa123418980e30cd221a2071c081113a00b4015802f166609dc43282cd00fd025e25d866910d222b43d58870811f00b4017857e80f7020444e88850a5600ac0178478805301dc44a8889005222440118657113100a6444807b10ca01dc44a8029110a195c1998898805300bc01685870afa1f6439a872300f6219403b88950aea00ac014854308f21234293885f11020ad4047407d8daa1aba014c875091200a203dc65f111101de328888880c30cf416b82d501fa284c0f884010d4d017e0fc81f1020e03f41f4805a80bb01bc03880e30299013e03f804f10122acc32d8130809f28341b786ae809b1e941f2404b8096103c46c404b868a083446a8077114a022402588c1160e1414122804d11420a4c24384bb061a325434d8a8d0b9a30cc04b404d858622f410688d50096230404482450df2231458388b106f20adc290404b841a235401188d100ba017c02680610096013c1a2884705ce237403d8589119101ee16188bd01fe017402f804d00c2012c0278345108e01ec03e852c8587083433388d481ff083446a82c311b2008c46884a911620b9c46e86d501fd0b9e106866311a90b0e10688d505ce231436582c285cf083446a8077114a136445882e711a216f415c83dd011111462868450897b040402d44019636))) (q (ReplayFast.packedGroup 6 0x293c3d88313064a1ddc03f8a0f01e2048426b83e3165500266008003811219a401180730cc6199c0128045134e029433284310b02202455980490006027c01a8009017f0cd44d4403588f626b2004c8090f6600d40118ab3000601fc3348667013e1574407872510162bc45578663008a10c401289a701fa029400485fb017e164c54c812d14ee177c47786a705120b74560413f84be096c0f0412d901a1f2c40484eb03ce032e01888ee817f09444c2409f89760ad459e8bfb0d3a02fa004c023008a199c3348008806b009407e86670cca25c44b989790e1e058c4b688e9096e00d415a80be809301cc33180a501fa012418f809f06e501260228049125a197c4e2404980e60124491809f8cbe25da024c6651b3a198c05280fd00e6027c33480230cce009402289a70cca10c42c088091566188c2e487b31196032c25b8049050224ac471892f057a010c2e08565149a36a2024c4b70cd2199c01280450b9203f433180a50cca197c45d80491a52067415e80430b8216d46d440cb9312197c6ac409f8cce0c1a03ccb1b0d4d01ce6508088808b0114044404993a225dc4898079125d011602287030046009407e8663014a199c3348665013e04fc0b5804913be26b44dd88f7016a032c03989791afa262c36684e281971994022809f02d6012448a80fd0e0604fc47b828d0cce26b405a8025137612cc33180a50496032c2dd82d31316024c248803b17aa206a024c045013e05ac01184b3029a092c2dd812d008a027c0b5814d055e032c13088a3031a03f402481a70966092c2c38703027e1444011866702ea23bc01d828d038e1d743e9857b15162c02065c4b30a22011438180250cc6199c65c82ff08a21024065816f06d20a0c2a7417581fa339c1d681a7016a124423a4049808a027c0b58023009105ae2de82b307b905360228703013e04fc011802501fa198c052866700e60534483890d121e246c48488e1063e1b342cb414d808a01cc381809f027e03f4333814d135623d44598988829b199402280730cd21c0c04f813f0046199c32b8274813f120c022c09f19160114331809f0dc2199405286690cce00941db863b10122acc07e83b11242053459e816a829b0114331809f0dc2199405286690cce00941db863b10122acc1d8892101fa05340b5c62319cd053628684b30cd20e1c15a84c5067228ea065cc750196016a04fc4b30369011602281b71b3d02664c589ad137623dc05a849107bd011625987070d26011404c81bf0b0e06dc33180a50cca171c1b68663036e00943328667014a0edc07e8367034e027c0a68657085505363eb857a813f03f40db8663037e1c1c052832500fe095432f8c008133011425987070d26027c33180a5036e02640db86670cc603f40d380a5004a0edc2c38c70813f19940db8af6808b06dc02280498466246a022c4b30e0e1a4c2c38663004a06dc05286670cca333c0228513076e366c33180a5036e012404cc5fb046d012633180a509661c1c66781b70d2604b433389210b0e2f4435740458cc60294332812d0cce2484012853306ce14c411b86c90bf6306c47e83871915009633180a50cca2f9401286c5048a012425980450dc202640a68ccf0572027c349414d922e1b2448d409f804a1b143328be5048a198c02480450dc2053469684b31bae0e94344837b178e10442fb861d1b5e086411340998092011433281bf0132171c0248045004a1b143328be5048a198c0df8099029a1b8404f84b304960fea04cc66517ca00943628049008a091433186e1014a02642f28da68133198c3328be5004a1b14024814d008a091437081bf013e04942598dd7074a17dc02a80991915027e2598dd70fc205d42e383d30ad9012601286c50cca2f941228663014a1b7c21880210422027c25d82bb045a32041ed80490ae22a2c2f583a1001a11940b58dc91746321a108c91b0d96244204fc66517ca009436282450cc61b7c21880a5013e1b2c4798211130e12dc61d89c5055e361a108c0fd0cce26a433288b3138d027e33180250d8a199c3328be5048a03f44ef89b31a1a23f40d3809f1322166c28e87b5145a186204fc665004a1b143338be5048a198c36f8669096e027c687404b80960c42107c04b16d100a6014804b0bb10836025834681f700a407d40c580520312000c029009600020fac04b0052182a00bc04b0052005a0e9c04b07810076025801c8377012c01483768033012c00c41b98052012c1e241af8052012c5e0419b8052012c22340f38052012c07941898052012c304418580960ba20b6c04b005208820b4c02900960ca2031c02900c5054e0148b60825f00a40258a06821b012c014873a81db00a4025871a81cb012c39b40518096014204bc04b0e2901ee0258af4809f012c50440258cca013c04b807b191619945f284b31bae14441598025082236443f14025856619945f284b30a2201140a68d2d06ba025c33183a5004a15e4125806907d6064c6888c2f04a60c3a03dc04f008a19940a68d2d17ca12cc6eb835d012e198c03d85110dba0264012857900d20fac02d819505c9026633186670cd21994208805b0432085c130827f0d0a0abc072843717c501ee0278665012e322a022c6670cca2f94259804519d616f41ee807b05660fea022c66517ca12cc6eb804507b6054c0768ce2808b) (q (ReplayFast.packedGroup 6 0x167453f867f13a20a2c3398948800b19444d589d301ca25dc4b08843191e011433c80890f121efc3e387e716e604841fc8443131204a408187ef0ebe2bb4002829b02ce06bc07d41298ca2110c4c489771086323c312812911ea0a6c0b380fb86b203ec1ad412999e20222090c9d3108615542ad84ef02b2059c0af88f5035e18c42ce873d0d79040e3288961008a1efc5b987e70f8e1de44d589d301ca25dc4218c8f0cf2040c1fc81210c5627c435e86731a7a0252090c627035e19fc18c80f5069a0b1a081c5550ab618b427780fd82be06ba072c65112ee323c044841d0836105c23887b50f662bc43e3802f0c5a156c4c4831d02b2059c39e88f481c719444b089ab001e177c4218c8f01c631942f48a130d8a1a6c4e980ed1012202c3b087b315e203f408180e5083a106c20b84710cf618a2081c6511356323c044838108e211e4133826308fe19f433d8497004602ac0c682b102e60354489831d0072072a07ec651191e003c0718c650d8a03b440687cb100e1ddc34d8a131356011404483fd0eb203c409a8159076a27142b1851081db2584359889b0eda0a844a440e5823201141f287a50f421df402887a702d21524403880b101a1d5c57887cb01ca0b2c10082c681cb03c407a84cd026a03b40ac860304760ed422240e3991e037e0758088811b02240508cf108d6099c69e8859042e004c0cc400f991e1dfc02284c90ca219e404486a10d4e292c36282dd060625dc00784cb099e037c66e8bdf11ea2624251829b011a2714276878f13a616745698030811b19444b08c8f0cf2022464f8a8f13b216743b6808c81bf02241278b6b193e3452007c651191e1a9c181877f0cf2003c0aa876d0cde3452066c4b908d9027e33c8a690cfe026633989f080e7274c4e2867919ba23d443f816705362f7c4c4859d15a6002a007c651191e1a9c181897705ba1a84362877f12c20f8c00789d9176a201c3ab82c503c6176a007c0450992003c3288c8f0d4e0c0c4bb82dd0d421b14525877f12c21bc43c789c50ca2274c647867907c602240398397073226242ce849d013223d4050809f0cfe09fc14c828b04ca244c4a481930321027e02287f10ff21d5c3e582c7099a2b1204cc167053620ac5794073991e1944044846508d6105423f80a1086e23d40b3829b0b5e0d52007c651191e0224353830312ee0c2c16e86a10d8a292c3bf89610cf203c4007801100d2119c235847f073201cc68a878f0b3a19bc4a48155051602361638b950cfd011632883e30112346402280250102141430084e10d42139c16e85250d8a03c464789d90efe0c0c039c96112ee1db416387411769012618d8b04808b34643288045137217a42f7865113a602246478da10102276442183e30a0a139c07884e10a4a1954327867900922714386834900e6085c02d81f30a3e0464082847f054225844a483251136201c40687570f960b2c163820105d61e04072844107fa1552039c5050c5e028c61440498112368428284e10ac204ca022c0890d8a00946d08c8e804b19444dc402391ea124c4d54009939626c467f8527010226fa001c0030112322c00484bb000601140128048801319a402286630012199c001827b004619a402286630012199c0018b9904f5008e011866301fa011400480a50cae01364bb82b7138901265fd80a101be2cf2011c6670045002633380090047000c49040218bf629ec5c540098006002412c8c8a8013002400180251382195c4dc40098006011407e8663014a19940048021004610ac0448049171a058c0a8804d0bf612ec47b4049808a000c33186df004a199c4d380a50cd219943d887b30eee20246b180cd05da325a011c0450006198c01086df055e009433389a701fa029433286af10121ecc01189df139a232c0b1899111fa130c02480888047198c0128003014a011401086df0cce269c35788090f6603f4011847f011201340b18d32809b000c1578b99009330fc6d980a109ee28ea011c663004a000c052804500421b7c33389a70d5e20243d9802301122fec05084bb07722cf201ac0510099008e07e86630cce009402289a7154a2e62010c2af004213e461d40218046198c3338025008a269c3328003014a00d436589df1322232c3da8a2d01fa0084108859b034e1862010c665008a008404440358006198c3338025008a269c07e80a50cca27344c380350f6a28b402480210eb637ea024c9c7075a31741084035930e01244e340238cc600943338045134e03f405286650046271c4c380350d5e20243d980498a3a040c1b588f2806b1c141578663004a199c02289a701fa029433486650bf200d43d988090a8e1acc1768d2114520c4c16982d706ea04a428f808d07d22caa01ac987138e147408188f300421312011c705055e198c01280030cce01144d380fd014a19a4332802313be262c2788489009200d43e288070aae29f40718159077500d62fc8665000600d44ef404980920262011c663004a199c02289a701fa029401186af10121ecc465816311d601261b5808880471c141578663004a000c3338045134e03f405285f90046264427880350f621f1440381630e3a29f4475807f062636cc17683751702302201ac4f10cc600943338045134e1ddc26883e309b62caa011c705055e198c0128667008a269c07e80a51196) (ReplayFast.packedGroup 6 0x253c47d88730baa02d418040e38606000c04486011446278c07189f08133295c2ce4073800a027c00189d5011202644f18cd91a2a040c4c785a70b1a24644ee808b013e02245df800511f6263c66c884f04b21a541f186c50dfa1bfc4e580ed10f625f40b38673129e137c1448799101220344078ab30f961c94058826f0aae14bc1ff835906aa087c08f812f041a01ca081c09f00060224002809913c6336468a89d5020624642c7867113b9040e04484a7013e00144f18cd907c606fc5df88fb0ce2277454789cb01da19d46578a57129e137c36280bb12fa0a243cc80a302ce20244078a6715661c94058826f06b20d542bb81ad04060b740c786a70ed213ac0868417197d03b64e585250a522a744df40c580a2046c1aa40bb8112119c58d869d032e099a04cc0030c3e0262026c04d1291027e00184e4809709bc138819f034602e405d804a80a3059c58a855707f2105c24f80970335011645b8ab514c100163278651000a275a01ac223100500c622185a91016203457887cb0c520814562843d0bce13cc02887dc805f0224379879f0d46145c522400f883a106c56e4005808a132432886790112323c421800509d6145c58d850f171e07f44e2803113562dac24b80c512ee1ba400780a1005e274c01a87bf0f8e134c5ff83b506821554078898902b205940a9873d054a244c35e85b705ea25240d1867f02aa286201ac651005e274c0078089000a143c4e280c512ee1ba40188497008a13245b589ab191e145c5c784eb0cf229a401a87770f8a2ffc1da898902b21cf415286bd0b6e19fa01ac0350ca200c404480050a1e01142648b6b1566323c00780a1018a2c6c28b8b8f0a3213ac1f184d301e20bd44b08a13022a34f415285a4806b194404480050a1e00bc062810313b100be6478089001e028432880050a1e271406289770dd200c424b804509922dac4d58b1b03fa145c275884319b22764017896101da0cb4404880707f2105c3d9877708e22dcc1c08034801f194404480050a1e271406289770dd200c424b804509922dac4d58c8f0a2e2e3c27588f5001e0a6c1c887c70f8a1f0c4a48777148e027c66c89d9184e04f44b040c58112001428786510062125c02284c916d626ac4e28b1b03fa323c28b8b8f09d6210c33c82fb13a61b9409488f5026603144ec413391ea271437286790de628fc1098217028e0d8c13f82ab12921af45538162825302240028c8f0a2e2e3c68b40318ca20224002850f138a2c6c0fe851709d6323c02284c90cf200c44e98129025a14ec4ec8133014230dc5df82a1131216744898949051e0482099c651138a274c3728843191e19e404488f510fe0316062806d12261af450a40c58fde1fe452387cb07a20374062412d8a1e04b2094c031011200142878128825b19b427641298cf2040c3368d1482431b94562849d15a5040e647867901121aac072c70d011500c63288089000a143c4e28c8f0a2e2e3c58d84eb008a13241f18cd913b213b436882fb12ee00bc4b08bb51012203455987cb001e022405089610cea34f41338a35041228dc4e8400f801e2712017c651138a1b440178c43196500be32889c5191e0224403880d0eee1f2c26980f105ea0284007c8f510fe2af2002c0450992022400780050062295c3288c8f0e320c0c0448cdd01ca00bc06a887e81cb307c276402f81aa19446478089005e252407582a0805f1944647871913b2274c367808919ba23d433c8291005e1acc2c8880913a229a4072402f8ca2323c0448cdd11ea0a444e2871913b2274c36785df0cf20c4c19289610ec60bbc0f984a71312167433f87f715e200bc369867113a1026633889f080e7080c0c240318062001400785e9191e19444bb80730132022433c86050e1a12942888a128133323c0448cd90ca2323c0448cdd11ea0a6c33c89d30dce01cc5c78c4f138a059c04c84a713121674579871f001501ce32889d30dce0224647841113fe01ca018c0050cea00c204ccc8f05b60222018c045099e19444bb8005001e026464780450992194435280310dde2a3c27640318d4a1b1402284cb191e0224002800f006203ee25382da806319444e98c8f0112337447a829b0cf226242ce8af30ff21f2c01889c501d62ff204cc651191e022466e88f512ee0a6c32a867905ba297c17c8b8f13a625840aa8bdf0dce0b1c4c4859d19aa1de2002cc8f008a13243288679011200141278b6b1a2a010618286f10a71001632889ab001e323c02286790112001417c86a50d8a01043808a570e32345c4e2849713a6276447a809912920a4405a816307be1cd436987f913a2039633f80e382e21af204cc2f7142501060028c8f05f21a9436286511356003c2ef80450cf202244bb85e913a6026468a8c4f138a125c07280e311ea010433789488083059c14580b502c60e8c3dc873508861ce43b987f901b205b41398c830e52070c02040e385f2023204cc5e90ca225dc64782f90d4a1b140468651135619e447a802315c2252407186af101229a404c8c8281c71aac369867313a1001664786510cf202240718d150e3225dc00286c50dce32bc4e94005991e02240458651191e19e40718d150e32003c2ef80890d361bc437789c5092e03ec075800481f719444bb89ab191e02243d98a6901f633c447a80950536027a07dc6791312)))) (q (q (ReplayFast.packedGroup 6 0x1425d84ab001212e423f8015009603ac08f8127860605c4353411f802a001400f847f011212ec25584b9096a002402580eb0b6619ac4f5870d0c0a1a9416e82f9023e259a075c98f1362022448c85cb19b232bc31e8673024d012e04480a1000a13ac28b8b1b171e036448c85cb19b2295c4f586c712fa012c152894e80970c7c02540d98562300a00fc09f0112007c61f8b1b01422d0c0948074803f000c002801f0ce226c200fc005000623ec04f8015011211bc00f8873091e143c547811d0b72278c4be8919052e090c339894f01b2259c18a842915661e2407582dd171e0c2c1a9844d0d8a2f8a075c00300ee027a06cc2f900ed007e339809f029a0be42378005000623ec044894f003e13ac2828b1b0a1e26fc4e5800902c61ec43bb84d301e207b403a401f800a000c4a7809f029a0be4075846f11f6275400a877f18a2177c00f811d02e2002448c8aa5051a1ee43b98a27062630e450782ef0bde228c28f8818803f1a943628005129e23ec0a3800511f625f414489e308de000404484590102313c4df89cb0012058c0b387b10f720e8c3e787390ee6105c22180d902da09cc07181c10f26007c2b9414d88de001400188fb07c6027c0448967026626fc339894f005605344be87e9001214c402089ea829b297438c8150805700144a7896708de23ec044850f00121fa44be814d1232126401581518d8a126a0a6c46f000a022428780090fd225f41718c9d13d5052e0348466826702242828dae81d7001400188fb016a04ca046c6d5159d01de00280890a1e2a3c6c68c4f023a051c47d401580060054272404b850e00144c789b11396002421f87ab082e202455987b30095005600a8075800a000c339894f0ce226c433589eb07c602246a380750a2e141458d850f171e272c046897d056e23ec0508d3d01ae01dc133408d939626fc4a789b113d6022452b8d1713c623ec43986d5016a126c20c8313196501d600280031a8e19cc4a78671136219ac4f5808900ea023447d8051028e05c428a80eb1851051e002894f13d60f8c4be84df0c462acc40486430f32152429284e1137d023604480a1011a17842354075800a351c1f18a4b0efe350200ac005000619cc4a78671136219ac4f58089002a246404f8d4700ea32b4362814711f602d4028828d13c6041c28787010d4e1dfc4be82dd12ce20fc536885a828f02246568005136227ac1f180a1089203b40948cf1028a049c4c7412981122c6c34e8256824f022465686c5129e27ac353877f0606227c4be84df10120a1c55987b30a6a012e1d3804a80eb00140018d470026022403a80a101ae33c466240d781120cec58d4075800a000c6a38013129e26c44f5808911f602d4028828d13c6041c287811d12fa01d4311898f091e21643b8803b08d61d3406b411d8606307a083c00511f626c41f18089139603b443986d5154a0b8c3d98967101228a200ac003000a13940d98013000619cc4a78671136219ac4f580891a8e064c45f88fb002a011c5288075800602244f5894f1a8e25f415b89cb0a1e049452580738be2041a028ca8f14ae272c15b897c802b02240c988bf11f6062c0ee81db002a0aac58d897d00ea329c15b86fd1395000600280010006351a000c09f000a022400189d500e626c400089eb010233644df89e30b3a27c444386bd0b3e00ac0288673129e33c40718c4f09621bc45c7830b1909038e00289b111f602d44be82891396002410e887302ce058c1d187b9082e1ce43b9816d0a7901464be808909d6145c2878b8f13960874339810d129e0e4447d4001813e000c00280731362275442783e301121aac071897d0002246435e858f0b4e278c4ee898f021e047427585051636143c4df81fd13961b1c00481270252259c5da8807101a203c3bb87cb0e4a2dcc028882f11f5014611e8050825300144df8b8f07c604a407884d30eee201c3d581338ce6253a094c08903da0bd435d8068824f001404f80030112047428780010d7a278c28c8a670a0a0f8c4ea89190b4e263c0878b8f0b1e27741c988a30815047604f808907c6001400180010d7a278c4ea89190b4e263c0878b8f0b1e27742c3811d0d4e02242fa8a670146099c0338633011216141e58466823b000c35e89e301121a9c0ef8a66821f145c2f98399089d0006002809f0006038c03983e30112043c16e82f9171e0c2c4b383f70a2e047c000811d0b3a0e64258844d17c61a6c20a411d951e027a000c00511f625f418d86ab1362213c4e586c7001221cc0b38a7d0a6e2024403880d0f661d5c3e58471058e155c1c084cd023a000208fc089014225f418d85170d5626c4224814508d6272c3638009072e29f44048807117e1ecc3ab819308e61684163410f800a027c00180e312fa01cc4d889d50112043c08180051362027c47d8079131e123c2c689dd0ce6253c15b8ae1139614c450289be80f300141f1808900f212c44e582b7129e0a8c16482631636028c2308a67089e016a03cc089023605744e582b7129e0a8c1648078823702242fa8a671636049a087c00312fa1aac044859d13e2190c339894f09be043447d82b70c46272c559850f096220243538549021e26fa086c0890207028469e40e3813e000c002807313620f8c04483030132038c4df82fb029603544f189f10d8a1af4339802702e2) (q (ReplayFast.packedGroup 6 0x43c5c7810d11f601e40b389b1094e19d405d811b129e137c05186a7116e0a2402d84eb100e203c02281fd00a21ddc39281ad018a134a000c005003a26fc04484e50032278c66c89eb151e272c2948a5712fa32bc362800f00020b7417c869d0d36259c024831b176a2efc403880d11f621ec3ab87cb02ce0b1c26685568003022400781030002001400e89bf0112139400c89e319b227ac54789cb0a5232bc362801513ba263c1d58a5712fa003c47d887b0056253c00f84ac805702241518d8b04c62c6c0518a670d4d007e5578ab3000a25f40b389eb0a52213c000894f09be22dc1448035101a203c05887cb0e4a04bc1ff80dd06aa0d6410180968033003c2728005003a26fc044801f00e6272c00c8cad005e25f401588fb007e13ac58d869d1b16253c025c0f9161100fe00284e5003e006401780730056187c00e80890d4e292c3bf82dd007e263c5ef866f0f5d00fe002801f003a26fc03989cb002a277402584e5003200bc4be802b11f6127c01f402b8112139400c8cad000a01cc007801513ba00041f18bbf136200240328cf1131e27cc015406581422c6c34e80d8803301cc00f800f09ca022400c82ab0e321bcc03240198bbe001403989cb0096003c4ea84e5003a26fc00a89dd000202244be807501420ac45df8c7b1362002458d8cf1131e27cc22183ad0e1e1ed43d9858315e21f1c1e3838d152e00642ad407589ca02240a4800512fa01d41e18073001e139400e89bf011201dc1cc8b8f01f6001430f81bf01c6253c15180df04c501de04480df08d501d600288fb00e6272c00f804b003a26fc00a89dd131e21ec01fc03f0f8e1ecc3878b08807f110c01f4073803e13940208088803f012c30f800f09ca001400e89bf002a2774000808913d617ec03a850f003e25f403983c30ad2170c4d8837f094a2efc232851111f6011c03b86a704b6097c09f81dd045220da03bc411171e016c0cb8d8b0426253c0ed8289033a0e7a039c00509ca01d4044850f07c6263c25880770bde01ec1ca807280f7119404440778a1e292c1cc814080eb187c272808901ca1394181800f011201d435385ef00d901d6044851700d9019624a80648097022407f84e4803f0224287811c801f001448c84e5003a26fc044801f0cde27ac33a89b10a62003c27585170a1e2e3c4e582a511f621cc025897d0d8e059c2ab80518f8a1f0c3bb8a47184e2ed44b3404b8cea0224272850f0a2e2e3c1528873000a19bc4f5801d137e26c4298801513ba00041f18a570542347c4f1846300d217ec5fb8388801f00144f5801d137e26c429889d509ca00544ee884f000202240258a570606047452e8d1713c6051436288fb0bf6003c2578add0aca02cc057838100f5012e00289b113d6139400e89bf002a2774000808912fa012c4f186430bf615a421d898f0bbe32b452581250e19012e002897d09ca2a3c36385e900931394547800513d600544ee83e30112292c3bf810f12ce0c6c6c9401f800a2464272801d137e00544ee8089129e069c0258b1b003e278c66c8a8f14ae27ac4e5804912fa141c022401f811213940258b1b000a00544ee8919129e069c1f1805113d61c644be80750bf2022c2ea86f10d36284c02480a3003d01d61218005129e2754272801513ba000455d8a330fb62abc2b787730fce331c46686c519b6259a028c005002a27740d389d50bf62a043ed8a2d0ee6202c02886b712f90146272800507c6022408e8a5d01da1b14357404b800a253c48c89d509ca00744df801513ba022402889cb00ea01dc4be8a5713c6012c516880b00fa02144f5407d800a02243798b7480ef001400a89dd09ca27544a780511396069c00e89bf01120a1c02289eb19b2278c02587db0eca1dcc0e288cd031a014c4b3404b800a00544ee800107c6012a03ac005002a277427289d51232253c02889cb00b200041f18089014223ec146807513d633644f1807712fa0b0403e87db009501f64ee894f034e1d943b98553119a0634617896680ef022464e84e480eb001400a89dd034e00744df800107c60224294804b008a28b44be880b14ae278c2fd807c80a302242878a8f023a0c144f1897d162e27aa025cabb0bf22132024c001000a02246788c3f131e11fc25589b10012029a015caab15bd007e1608262803b1394002808907c614146a3801d0efe2fc4509401d811200146a38da10d8a0f8c28284e10a4a139c078808113d6259c00e86a705ba0c0c4be804917690076044850507c635e4235838b000a351c6d084e1026615844e589670d8a275432f852509ce03c404089eb002a277442780010bbe1a6c2f48c8d13c61c3408c85fb05421abc4a7808f1012201c4058325011a06fc3e88aaf0eae2bc416383f90ae606ac31582030039005600280031a8e19943388089003e005422f84e5000a26c402588fb0cd619cc03a89eb129e01444f1814706060474353810702e2246200ac67309ca00144d8804b11f6007c00a8089005616e42d984c70a1e047403b846b028e2e3c2088c9e80571394025801f002a035c01584c7151e172a015c0051362012c47d894f09ca007c23f8015011216c41ea84b113c611ac61589cb09d62c6c015869d137e03e459b826306c225f206bc4e5003e00540448caf195a172c1ea80d708d5012e00f80890976139400f8089096a) (ReplayFast.packedGroup 6 0x456131846b07322e3a028c0030cde000c02880df8cea0462065c3091b1502a633a800280a30214096827f08de00540188151089205ca018c41906260c6c03f82f905ae098c130812301c2323200ac46f025a09fc0cf80150146028407e8297028200c402881b5191a058c5c740518146067c17c8c4b03361a940e1805b080e0e5c2af81a2806302840cf811b02d22f1c0da8025189607cc3bf4015833e11bc13f826308ce11ac5c78bc7082200940d186a1029e158405485d4800709fc06580a1035a2efc00a844903b2037c06c8b1b08d62f1c02881e1025a049408c807f00060c54018808503ba106467280248063078400180cb035a2efc00a811d0232112409f812d00a2028406c8b1b08d60e2c06f81df19b211cc01881750f6a1ecc578879d0f8e2bbc08a80f880a301440b74003819606b405080d9163611ac0f28b8f072e02ac13f82650326024407882dd177e112406f81df03b20054092813f0232047403f800304da0774042808119b200c40ba82c702b21dea0f2c0cb04fe2bea06cc30901b1045608e8443010230942ad84eb06a211ac2ef8bc70229056622187230f9630942ad84eb02b211ac073838b079107864fd80c483bf0024077828b06dd0776355827f019607640d68449177e028406289fb024a00243cc88070eae01fc0ee80d916361a9435385e90251077616e8b8f164e145c078846b072e09940c9809083b30be457d41af802a0284306808b181e01940e341ad835a0b44096406b830e0c0c03586a682c305840d741d788ce11ac2b084030345074e0c381cd8606345a0e5c3950d75071e5e3846a816713ac0cf852901662e2a0e2c1d703b216fc02341c3995201a2035c27f00d62bec0a0828d01f907060b181a2820b0414012419b83361dfa0ddc4d116f6155a099c32500fd03ce08e813f026604640a883a7087a03ca0dcc675023506de0a78112836b068c4318024836712e453740f5858a0b2c10680f5025d043624e86e90b5219fc3fc87cb0016057c08684eb0886116c040843d0ff61c943f7875f0fee2bc43558cdf075206ec0dc81f5044a18820d6c5b7024a0a1c0a0409581960252090c149024100561c380148023132400841118992044208bc4c9022d06ae26483f48227132408941a789921512012c4e70049068e2708024820b0414012419f8a0a00920cec5090049066e27f802483230fc4012418b87e600920b1c3eb004902560b185c48047008c04a41218316073207bc4b101ed04362d4812080bb13a402e4029948200a202cc05905e9037e06f810c80bf07e402f402380460392018c031023d063e28b8bde8317332c08c401f90fe0392001c003003d061e0018d48830b000c29f400980060022076c00301d905e600188608093000c0244145800605120bac0030b3905ce001848e82e3000c1de416f800608720b6c003119905ae00184de82d3000c26e4163800633f2002c003000905760018d1482a7000c15f4151800627ca0a6c00317b5052e001887a8293000c439414780060b020a0c003123104fe00189ca8267000c427412d800625f2094c0030e190496001894e823f000c4f1411d8006263a08dc003098d046600189b0821b000c2424107800624d207ec00311f503ee001867681f3000c4ee40eb8006170a072c00313a9038e00189f081bf000c439801513e50376233846b094e216206bc3e309a9032e0018cb1129e2ba44be40c5800627f44be40bb900e1ddc04740818102009205bcdbd12ed02ce53c86b2815b059407e40a7875a1032052c97102c623a204ec5550aae110c153409b8b9e092204cc433084e159a04bc3e309a1023e00084d0811b308c591407f80fe259a042c0a513d501f62d581ca80f7061c16a402f8a3200ba012c003004a26fa03cc4f5029501de3af83a7075a1d0c23b85fd03a5013e5bb80b1015a013a02fc1f703e2017c00683e707de12f203ac32f097d01ce52c814a802b009c25c801519e1014e4a480030ca2253a00fc6c50db608743638089003e2a4458d820b0a32183c63c40518d8a32ba021c90313ed00fe1958b76806b032c4c2403192f60a2c4a6402196c600d40108699142617bc051803108d60e74009806d0a2900c60518818804300d4022830316c61b140218c9d049a328452b86010d4e00ac58d8031041207ac1b181bd00a221ec02386071a2a00846b1880914d201245ab867e8043269c01f802080a30ab41344049811e259a01fcb8d007e178a018c03514ae093464e83030d4e146458d8d17009201441508601008a2d8c3628ca10bae19dc2fc8d150043008400c89ca804321ec275803113c6263c4ee88fb137e14a401040318d2a19444e9812d1372210c4c480311b1101462eb85db0c6e10b40bc800d048e08ac12e83708093327452b85d70bb6316454d4045860632741268b631942295c022804919f62c6c0f88cb303ca0d84070883080932d8c50985ef16b6028c036836100a6228c61c40458a0a02dc64640439942026201fc5fb052900d66508d48805f145c58d8505192a0d940f6402b8a2e2c6c28281ef066d007e3628a890db50076007848b003319444e2401580860ac404e83b2801f19444d540059a6a026c6ad4001800600146a38005003a26fc00a89dd109e0f8c04484e5001e00644f18cd9151e32bc52b89eb13961b144be85290002))) (q (q (ReplayFast.packedGroup 6 0x2c6c2f8802b00d20df4287814b011604a40cf84eb0002000c0188671046a00b43f787f9148e285c3a687cb0036004402a8a550462155a008c235139e23cc4a3895f0212271c210804e801b2c6c28c808b0a1e04a42f8802b00d20034038839b0296187c0cf84eb0002000c01a8043002219cc01683bf0fe20e243bb80968023143c0cf81a7163614640458129001a05fc01880c9067e00440ab400d8a362cac63c83ef03d6003201ac14b139e261c4ba89a911e627142d18c830a6214dc3f7875f18aa0622017c0010006004c66c81750a1e052c33f87f90f961fbc50b8047033e13ac0178079017e0274293803501dd00be66c85191636067c01781e901c201a4335815301d606f40ed820705b230e419e811080a3099c0ca805080ab14a4689405184ce065c0bc40438a4e14a44da40138026010c35385e902ea00040018013189e33740a8867f0fde1d7c040866b003219444c489ab0e1e2742021cc4f0085004e35385e9191a028c02b808b0252014413382630546004c28a40518d4e022c2f4812908923234051837f00aa015c000800300a2119c2358c770ac615845e38383026a068c037808d01f501be0ba81730cfe1fbc523811700de07ec2ee85f90ca23622046c08d059e05e40e781d50136161203cc55d12c9016e52a8549135100de11a8a550a522024403880d02e21d2c55987770f96006c328808f11ea26244a480b712c213bc2978b1101620d541ac820d043e04ba016c5010cfd0006001812d005a022c00082f9171e1a7434d80370cde2e3c045869d007603f40c7811905f201fc185830905ba021402580f7027d012e18d8d5114f900ee050805a806f19bc045808500760fb433a803706be028425a846d178e208a01bc119023e047407e867301f200dc0b181b503ad00ee03f8085063604fc33a8119023a19cc52780f8800300ec000850f096214446464001805a19bc01682a501fa04b409f81670116021409485e90d4e13ac0cf85290cea052400081ba807700b409680030076012c28786a7191a17c42f780a304ce098c15181990027004c63b404b811619bc094403b823a0a9407e83ed19b217a409f814b010a1a9c0b384eb033e2c6c2948d8b0aae05043e387c300761d2c52380db027a1acc049807f06262cda016c04b0892012c287802d096201e40288309061603da028cc8d0146099c1318193028d00b607e808b00961bc40b580850a1e00b4092811d00a2028c6468a1305f22e3c1ec80670232053405a8419010f058c0da4067894a11940398bc70baa19c4129863702ee0262028c11d0de20214287837f0232053405a8419179e11ac2b08bc70345012e016811f0116049409681290096014458d85190d3a01940a0818504861e6c335818d041203e40d48a3280a3028409f811f177604640288b8f00b60474040846b0cd60e2c07c870f17722bba028ccf10d4e323402a80a102061e6c0cc80131989012e016808b0252020409f811f024a04b407e805109d6012a028c02d011604a4092812d006601fc33680fd0232052400487e88087323405184670cda046a019c2f90efe018464685f10bde02340be80a3028e04d41678193020207cc235866d072a046a016c08b024a04b400183ed19b217a409f808502d600b4050803309d6067c58d85190d3a019445b8529028220244038ab30eee010c03f816d0c1a31e41048152808707c402c824901e2035c6444033814204fc092877f14961a9c5dd807f00b60b7408c8009143a00fc4048807101a203c05c8ab30f661d5c3e5872504de2c9c162835506a6060c0b281ff01e604e2016ccd902d602141f6813f0bd20494096800301fa00b4275819f116e14a405d40318bd200ac045869d1636086c0a980e102f100b6092877f14961a9c03f82dd15821e1c3c28757148e0b1c45b80f102c6009200ac51b1911000e00a800300a200ca001c0310a2e010c02b800304fe0d7c050802d054a3374033819308d6100c1cb80c1012204ac07381d104fa19bc6a983430226031c0d14067802a031414c86511225016e1cc80cc8087112400a804300a30a6c4fe4043802a00ce32888f480630054001827f171e0a9413182610146016c0cb8042802b03fc001827f006202ac019835f01420a9410a8b8f16362eec08c801500ce09f4339866f062636340d980f9010a04fc527811c802b00cc0508003054a0d7c10a8b1b177604641858b8f005a033c01880ab04d609640df8cf103260a7c2358775072e1d1c0438091017a04dc0898014806704b4001827f01fa0a5c0a080cb00662e3c02d80a304c500ce13f8003025a03f414b814101962c6c0288263022a11ac23382f9082201fc0198c9f0371014602b8003025a03f414b814101962c6c646800301fa0be403f80a700a20e643378032814f015c509405185f201fc1ec82dd00ae09fc001812d01fa0a5c0a0803101962c6c06880d30cde0214019831b031e046407b813f001229f4406880f0f961c942ad8357086e08e420a86a1025207140d883e900d100ce0968085063600cc05481188067021408e8003006219cc07c80d3014e0052018c12d000601440188141052e03f41af80a1054a12e410a8b8f163600ca018c051025a000c13f80cb163633c433780850cea045408c80a301ee016c0a48031024604a40b1810e82471a9451882f90369) (ReplayFast.packedGroup 6 0x274467c867f0bf62922012c187001e000415083031b1602240518b1b1919008e0008303001e0a944f7401d80020c0c051819f1919003e00781870112006e0e68000802b00045b1802100ca049a007ca43002a003c5ab8185001a00143288949003e258433f83250fde164452389d1113619c467c4015802a0222008c19f0021003e00789ee8023000417986a7191a04140c885d100ea1532007c00f033e004400c8186801f00540088187001a003c00c84eb008500660008017024e03ea007c001002e0034002804700b61ab40078d62802f00040c7806c802b00040228186802700041798b4100f632342a682d700be072c0804011830e0004010800f86060aac09382c91635003606a800180020222005c525000706740e04001830e03fc009866f0002000c0068b8f0a2e004401d801319b205d466e844902a219fc3fc87cb0fde1d7c50b87f715e21fc43bb8081019e0fdc17c800f105a25544b8896d12f625d4077893d19be110c5b9800b02760ea4031820f04460812007c001000600345c78517002200ec0098cd902ea337422481510cfe1fdc51687ef05f2003c30d802f002a250c18a895a802b1d7c0408527002a0c54412893f0e1e0432007c001001a2e3c28b801119ba003c001800d05ba00045c78517002200ec0098cd902ea337422481510cfe1fec392835506a61fbc3af808107ee00640b2815f19be005c11f82410ca21cc41d48988802f19ac68140158102149c41489651276255c03b810c802700345c78517002200ec05082f900260d7c2f781c71045004e0068b8f0a2e004401d800119ba004c0a882f9000608d40458129002e0054016867f035e04c200bc5ef0a2e058c0d18025029e146c2ea401388920046009866f018a00440068b8f002e063c17c82dd0002000c328815d11ea27144d5804b12c1005e00986750022052c009800d171e145c1fb82f905ba0004001811b00e6060400d802b0fde291c3af801712da2604474897512aa25c4077805b064e229c52d83a70051005e3f7875f148e1fc43bb814b0046007401880470636005c20f87eb12b500c64b58993136a273c18b852719be229c1d383a9005100ae339802c80471fbc3fd8a470e4a007402d8cd106a9006e28b808708cd0046006830b061203dc1f6800d05f2000400d8d830021007647788e7039223fa00bc32306420c6c097895b0efa206c0578016803719d40094011801a2e3c0ba83f705ba000400181730cfe1fbc3fc87fb148e1d34392801b002200740158031004626042a4897080470d4c0118354806319fc3f78a4708420572015c8ef0a9223fa011c15b02c100764f38549135d004e0068b8f05f200040098081003a00ac0c78023003100ae0068b8f003a004c66c82f905ba0004001802b0ca20552015c17501020fdc336814b0cfe1fe43a6801b0ff61c943f7875f142e1fdc3ce80bf00f200ac5c2835306aa09040b380ad007a23ac21c88ee804719444d58527004500be30b89648057029449e401d8082004e0068b8f00020074015818f002500ae00e800d05f20004001802b02ba052c0628037003100ae00e808b025200345c785170616058c0d18025029e042a00ec00d06160c2407b800d00220fb45c785ef0a2e0fdc18582f90002000c0ba801d06fe0f64033401d846a05cc33f87f10fde1fe43ab8a47142e1d3403c801b0056260447f801d12a500ae35884210a9217e4301897112b6287c0f180f480232e3c28b82f902c606d4008401d92d610a44da40118a2e11ac0eb8411195900360008003001a00ac05082a50972099c081818d1146004466c8c4f005e13ac58d8519032a11a433583950cda0614040801d0cfe1fc43f78777142e1d7c018888b13d2229c055809101e22072018c185003a19fc3fb872100c20b640bd8ce501d2194401c89d312260c7403e40118056003408180a104ce228c25c82a501160004001804d005e143c0cf8b1b0a32145c34c8129032a11a400883950816166401880c3012206dc089847d02860f3a018c01d0cfe1fbc5238a1700b6152a017c00d19e200ae018866f00060004019850f006219cc58d8d8b006a1fe43e587ef148e1fc43bb808b033e13ac0948675005600bc298804709a217e41f18c0e806300cc58d80510066143c0008003012600c466c866b0cda038c0a4867f0ff21d3402740318066022c0cf850f09d600040948031046a19444e289d900862952019c0550cde015462786a70bd2000400180330cda0514029866b01c6194433f88f51356055462b87ee80ab323405186a70bd2022c006812909622f3a027c651012901361898c390469010e40387770085011e42286af0a5226a2021c651011e14a44e240358b3219fc328801e805f273c4c089d911fe247402184a0805726a40218120802719440ae88f5009a26aa006c013163600ac006866b0002000c66c81750a1e19b40a8867f0fee28b405080d9054a1944565402b801a19bc017802b002500be006866f0cda00ba006c013163617c404585170a32067c2878001000604a400680a1054a03640988011006a286c5e388230f3500d611a81510cfe00563f78a4700b60572008ccb303e2016402e8083022206ac00a400d80260034008867500260034015c0511635004658d85f10a1e046c2348bc71ade208c133400d8026003433a8013001a)) (q (ReplayFast.packedGroup 4 0x3c042818700060004150800501ca061408f867301f217ec06f8001060604fc001814108de14ac35788090f662abc0d281a1075e15640448d17003a052407e80291035000e00082fb001e0034001866f0109000e044800f00261aac07280170002001c00a80030bde01b40c34003833e00043538a4502c6000c1cc8415084a0f3200ac017001e0004044824d00122d8c3628013023e03e400682a9023210144038777030e023c1818b5b003d004629d8000801b003c000800d0a760212006c017001e0394009800701f2047c00085fb011200340138186801b005c000824d00122d8c36286ab024a04640a480fd016a0f7c0cf8011003201fc1428106800f003c07c8119023e000408e8021000e003409f8009071d004e3398015001e049401180010cd60214002808903a604fc00b81190002052407e80b50026067c008806b007e01fa009c01702320f7c20c85f906260c94009807e802b00940448015030d0096011866b000a003c042811d024a04fc07e8089030e003c08f8001024e011409980b28047003c0128107001e00041268022802f061c00080890ce2005c010402580021c0424c40238cc2001a007c089001e3274000400f801e057200fc4eb1919003e521800f030e003400280230ca2007c47a8025030a244c3398675053a) (ReplayFast.packedGroup 2 0x4f800101aa00040c380890022295c007813f010a006c07e8003001214a400580ed003a067c525818b01b9000e0c380890022000452b800f010a0014022807f000e049444d88091566000c024832502820a3451386710231001e00082fb0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h114 h117 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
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
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1065 6),(R u70 Z1935 70),Z2814⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3961,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1376,Z2224,(R u123 Z3083 123)⟩,⟨⟨Z612,Z4032,Z612,Z612⟩,Z1519,Z2359,Z3306⟩,⟨⟨Z792,Z4101,Z792,Z792⟩,(R u1 Z1653 1),(R u123 Z2638 123),Z3603⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3907,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1127 7),(R u7 Z1978 7),Z2861⟩,⟨⟨Z463,Z3979,Z463,Z463⟩,Z1402,Z2242,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4049,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1543,Z2379,Z3335⟩,⟨⟨Z902,Z4120,Z902,Z902⟩,(R Z1744 u114 114),Z2660,Z3661⟩⟩,⟨⟨⟨Z164,Z3924,Z164,Z164⟩,Z1178,Z2025,Z2905⟩,⟨⟨Z503,Z3997,Z503,Z503⟩,Z1426,Z2268,Z3257⟩,⟨⟨Z709,Z4066,Z709,Z709⟩,Z1583,Z2422,Z3386⟩,⟨⟨Z954,Z4138,Z954,Z954⟩,Z1798,Z2693,Z3756⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3944,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1317 u89 89) u122 122),Z2158,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z565,Z4015,Z565,Z565⟩,Z1483,(R (R Z2323 u105 105) u125 125),Z3279⟩,⟨⟨Z751,(R Z4083 u114 114),Z751,Z751⟩,Z1620,Z2467,Z3510⟩,⟨⟨Z1003,Z4157,Z1003,Z1003⟩,Z1851,Z2764,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z379 1),(R Z3965 u114 114),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1381,Z2228,(R u123 Z3087 123)⟩,⟨⟨Z619,Z4036,Z619,Z619⟩,Z1525,Z2363,Z3310⟩,⟨⟨(R u65 Z830 65),(R Z4106 u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1687 u105 105) u113 113),Z2648,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1142 71),(R u71 Z1997 71),Z2880⟩,⟨⟨Z472,Z3984,Z472,Z472⟩,Z1406,Z2252,(R Z3210 u122 122)⟩,⟨⟨(R u70 Z670 70),Z4053,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1550,Z2385,Z3351⟩,⟨⟨Z911,Z4124,Z911,Z911⟩,Z1751,Z2664,Z3690⟩⟩,⟨⟨⟨Z190,Z3928,Z190,Z190⟩,Z1194,Z2038,Z2909⟩,⟨⟨Z524,(R Z4001 u114 114),Z524,Z524⟩,(R Z1452 u61 61),Z2276,Z3266⟩,⟨⟨(R u71 Z721 71),(R Z4070 u114 114),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1587,Z2431,Z3432⟩,⟨⟨Z976,Z4143,Z976,Z976⟩,Z1825,(R Z2697 u114 114),Z3761⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3949,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1321 u122 122),(R (R Z2167 u105 105) u122 122),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z575,Z4019,Z575,Z575⟩,Z1506,(R (R Z2328 u105 105) u125 125),Z3283⟩,⟨⟨Z760,Z4088,Z760,Z760⟩,Z1627,Z2484,Z3545⟩,⟨⟨Z1032,Z4165,Z1032,Z1032⟩,(R u117 Z1884 117),(R u117 Z2781 117),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),(R u70 Z1950 70),(R u117 Z2835 117)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3971,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1385,Z2232,Z3097⟩,⟨⟨(R Z628 u69 69),Z4040,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1533,Z2368,Z3318⟩,⟨⟨Z872,Z4111,Z872,Z872⟩,Z1715,Z2652,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1152 71),(R u71 Z2003 71),Z2885⟩,⟨⟨Z480,Z3989,Z480,Z480⟩,Z1415,Z2260,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u70 Z677 70),Z4057,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1563,Z2394,Z3373⟩,⟨⟨Z926,Z4129,Z926,Z926⟩,Z1763,Z2679,Z3718⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3934,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1207,Z2051,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z533,Z4007,Z533,Z533⟩,Z1462,(R (R Z2297 u41 41) u61 61),Z3270⟩,⟨⟨(R u71 Z729 71),Z4075,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1604,Z2435,Z3443⟩,⟨⟨Z980,(R Z4147 u114 114),Z980,Z980⟩,Z1836,(R u117 Z2736 117),Z3778⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3953,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2191 u41 41) u59 59),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z580,Z4023,Z580,Z580⟩,Z1510,Z2332,Z3293⟩,⟨⟨Z777,Z4092,Z777,Z777⟩,Z1634,Z2560,Z3578⟩,⟨(R u117 Z1039 117),(R u117 Z1892 117),(R u117 Z2788 117),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3903,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1103 70),(R u7 Z1965 7),(R u117 Z2846 117)⟩,⟨⟨Z453,Z3975,Z453,Z453⟩,Z1393,Z2236,Z3198⟩,⟨⟨Z633,Z4045,Z633,Z633⟩,Z1537,Z2374,Z3324⟩,⟨⟨(R Z894 u114 114),Z4115,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1730,Z2656,Z3653⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,Z1163,Z2016,Z2891⟩,⟨⟨Z490,Z3993,Z490,Z490⟩,Z1419,Z2264,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 Z688 7),Z4062,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1572,Z2410,Z3380⟩,⟨⟨Z937,(R Z4133 u114 114),Z937,Z937⟩,Z1775,Z2683,Z3724⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3938,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,Z2117,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z552,Z4011,Z552,Z552⟩,(R (R Z1479 u89 89) u125 125),Z2304,Z3274⟩,⟨⟨Z739,Z4079,Z739,Z739⟩,Z1612,Z2459,Z3472⟩,⟨⟨Z999,(R Z4152 u114 114),Z999,Z999⟩,Z1847,(R (R u117 Z2750 117) u125 125),Z3791⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3957,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1365,(R (R Z2196 u41 41) u59 59),Z3052⟩,⟨⟨(R Z601 u5 5),Z4028,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1514,Z2342,Z3302⟩,⟨⟨Z787,Z4096,Z787,Z787⟩,Z1638,(R (R Z2615 u49 49) u59 59),Z3593⟩,⟨(R u117 Z1048 117),(R u6 Z1909 6),Z2806,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1071 6),(R u70 Z1938 70),Z2815⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3962,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1377,Z2225,(R u123 Z3084 123)⟩,⟨⟨Z613,Z4033,Z613,Z613⟩,Z1520,Z2360,Z3307⟩,⟨⟨(R u1 Z804 1),Z4102,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1670 65),(R u123 Z2640 123),Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3908,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1129 7),(R u71 Z1988 71),Z2863⟩,⟨⟨Z466,Z3980,Z466,Z466⟩,Z1403,Z2243,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4050,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1544,Z2381,Z3337⟩,⟨⟨Z903,Z4121,Z903,Z903⟩,(R Z1745 u114 114),Z2661,Z3663⟩⟩,⟨⟨⟨Z187,(R Z3925 u114 114),Z187,Z187⟩,Z1181,Z2028,Z2906⟩,⟨⟨Z504,Z3998,Z504,Z504⟩,Z1428,Z2269,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z714 71),Z4067,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1584,Z2424,Z3388⟩,⟨⟨Z961,Z4139,Z961,Z961⟩,Z1799,(R Z2694 u114 114),Z3758⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3946,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1318 u89 89) u122 122),Z2161,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z567,Z4016,Z567,Z567⟩,Z1484,(R (R Z2325 u105 105) u125 125),Z3280⟩,⟨⟨Z752,Z4084,Z752,Z752⟩,Z1623,Z2480,Z3512⟩,⟨⟨Z1004,Z4162,Z1004,Z1004⟩,Z1852,Z2765,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),(R u70 Z1946 70),(R Z2832 u53 53)⟩,⟨⟨(R u65 Z396 65),(R Z3966 u114 114),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1382,Z2229,(R u123 Z3088 123)⟩,⟨⟨Z622,Z4037,Z622,Z622⟩,Z1526,Z2365,Z3311⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4107,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1693,Z2649,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1146 71),(R u71 Z1999 71),Z2881⟩,⟨⟨Z474,Z3985,Z474,Z474⟩,Z1412,Z2253,Z3211⟩,⟨⟨(R u70 Z673 70),Z4054,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1553,Z2388,Z3352⟩,⟨⟨Z913,(R Z4125 u114 114),Z913,Z913⟩,Z1752,Z2665,Z3707⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3931,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1200,Z2042,Z2910⟩,⟨⟨Z525,(R Z4002 u114 114),Z525,Z525⟩,(R (R Z1454 u25 25) u61 61),Z2278,Z3267⟩,⟨⟨(R u71 Z723 71),Z4071,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1595,Z2432,Z3434⟩,⟨⟨Z977,Z4144,Z977,Z977⟩,Z1827,(R Z2699 u114 114),Z3762⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3950,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1322,(R (R Z2168 u105 105) u122 122),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z577,Z4020,Z577,Z577⟩,Z1507,Z2329,Z3284⟩,⟨⟨Z771,Z4089,Z771,Z771⟩,Z1628,Z2486,Z3572⟩,⟨⟨(R u117 Z1034 117),Z4166,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u117 Z1886 117),(R u117 Z2782 117),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3900,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1099 70),(R u70 Z1951 70),(R u117 Z2836 117)⟩,⟨⟨Z421,Z3972,Z421,Z421⟩,Z1386,Z2233,(R Z3104 u122 122)⟩,⟨⟨(R Z630 u69 69),(R Z4041 u114 114),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1534,Z2369,Z3319⟩,⟨⟨Z873,Z4112,Z873,Z873⟩,Z1720,Z2653,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1153 71),(R u71 Z2004 71),Z2887⟩,⟨⟨Z481,Z3990,Z481,Z481⟩,Z1416,Z2261,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u70 Z679 70),Z4059,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1564,Z2395,Z3375⟩,⟨⟨Z928,Z4130,Z928,Z928⟩,Z1769,Z2680,Z3719⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3935,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1210,Z2054,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z537,Z4008,Z537,Z537⟩,Z1468,(R (R Z2299 u41 41) u61 61),Z3271⟩,⟨⟨(R u71 Z730 71),Z4076,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1609,Z2450,Z3445⟩,⟨⟨Z981,(R Z4149 u114 114),Z981,Z981⟩,Z1837,(R u117 Z2742 117),Z3784⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3954,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2193 u41 41) u59 59),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z590,Z4024,Z590,Z590⟩,Z1511,Z2333,Z3294⟩,⟨⟨Z778,Z4093,Z778,Z778⟩,Z1635,(R Z2564 u49 49),Z3579⟩,⟨Z1041,(R u117 Z1895 117),Z2793,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3904,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1105,(R u7 Z1971 7),(R u117 Z2847 117)⟩,⟨⟨Z457,Z3976,Z457,Z457⟩,Z1394,Z2239,Z3199⟩,⟨⟨(R u6 Z641 6),Z4046,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1538,Z2376,Z3328⟩,⟨⟨(R Z896 u114 114),(R Z4116 u114 114),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1741,Z2657,Z3654⟩⟩,⟨⟨⟨Z161,Z3920,Z161,Z161⟩,Z1167,Z2019,Z2892⟩,⟨⟨Z493,Z3994,Z493,Z493⟩,Z1420,Z2265,(R u123 Z3242 123)⟩,⟨⟨(R u7 Z691 7),Z4063,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1575,Z2411,Z3382⟩,⟨⟨Z949,Z4134,Z949,Z949⟩,Z1777,Z2690,Z3733⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3941,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1307,(R Z2139 u41 41),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z553,Z4012,Z553,Z553⟩,(R (R Z1480 u89 89) u125 125),Z2306,Z3276⟩,⟨⟨Z745,Z4080,Z745,Z745⟩,Z1613,Z2460,Z3491⟩,⟨⟨Z1000,Z4154,Z1000,Z1000⟩,Z1848,(R (R u117 (R Z2751 u113 113) 117) u125 125),Z3792⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3958,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u123 Z1368 123),(R u123 Z2216 123),(R u58 Z3066 58)⟩,⟨⟨(R Z602 u5 5),Z4029,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1516,Z2356,Z3303⟩,⟨⟨Z789,Z4098,Z789,Z789⟩,Z1639,(R (R Z2616 u49 49) u59 59),Z3595⟩,⟨(R Z1051 u69 69),(R u6 Z1912 6),Z2811,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1073 6),(R u70 Z1940 70),Z2823⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3963,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1378,Z2226,(R u123 Z3085 123)⟩,⟨⟨Z616,Z4034,Z616,Z616⟩,Z1522,Z2361,Z3308⟩,⟨⟨(R u65 Z821 65),Z4103,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1673 65),(R Z2643 u113 113),Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3909,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1130 7),(R u71 Z1993 71),Z2869⟩,⟨⟨Z468,Z3981,Z468,Z468⟩,Z1404,Z2250,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4051,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1547,Z2382,Z3339⟩,⟨⟨Z905,Z4122,Z905,Z905⟩,Z1746,Z2662,Z3670⟩⟩,⟨⟨⟨Z188,(R Z3926 u114 114),Z188,Z188⟩,Z1186,Z2033,Z2907⟩,⟨⟨Z506,Z3999,Z506,Z506⟩,(R (R Z1450 u25 25) u61 61),Z2271,Z3264⟩,⟨⟨(R u71 Z717 71),Z4068,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1585,Z2429,Z3390⟩,⟨⟨Z973,(R Z4140 u114 114),Z973,Z973⟩,Z1820,(R Z2695 u114 114),Z3759⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3947,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2164 u105 105) u122 122),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z570,Z4017,Z570,Z570⟩,Z1485,(R Z2326 u125 125),Z3281⟩,⟨⟨Z755,Z4086,Z755,Z755⟩,Z1625,Z2482,Z3515⟩,⟨⟨Z1009,Z4163,Z1009,Z1009⟩,(R (R Z1875 u5 5) u53 53),Z2766,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1093 70),(R u70 Z1947 70),(R u117 Z2833 117)⟩,⟨⟨(R u65 Z399 65),Z3967,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1383,Z2230,Z3095⟩,⟨⟨Z625,Z4038,Z625,Z625⟩,Z1528,Z2366,Z3315⟩,⟨⟨Z845,Z4109,Z845,Z845⟩,Z1705,Z2650,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1148 71),(R u71 Z2000 71),Z2883⟩,⟨⟨Z477,Z3986,Z477,Z477⟩,Z1413,Z2257,Z3231⟩,⟨⟨(R u70 Z674 70),Z4055,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1561,Z2389,Z3353⟩,⟨⟨Z916,Z4126,Z916,Z916⟩,Z1754,Z2667,Z3708⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3932,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1202,Z2048,Z2911⟩,⟨⟨Z526,Z4003,Z526,Z526⟩,Z1456,Z2285,Z3268⟩,⟨⟨(R u71 Z726 71),Z4073,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1598,Z2433,Z3437⟩,⟨⟨Z978,Z4145,Z978,Z978⟩,Z1828,(R u117 Z2729 117),Z3763⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3951,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1328,(R Z2169 u122 122),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z578,Z4021,Z578,Z578⟩,Z1508,Z2330,Z3291⟩,⟨⟨Z772,Z4090,Z772,Z772⟩,Z1629,Z2487,Z3575⟩,⟨⟨Z1035,Z4167,Z1035,Z1035⟩,Z1889,(R u117 Z2783 117),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3901,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1100 70),Z1952,(R u117 Z2843 117)⟩,⟨⟨Z450,Z3973,Z450,Z450⟩,Z1387,Z2234,Z3158⟩,⟨⟨(R Z631 u69 69),Z4042,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1535,Z2371,Z3320⟩,⟨⟨Z876,Z4113,Z876,Z876⟩,Z1721,Z2654,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3917,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1155 71),Z2005,Z2889⟩,⟨⟨Z484,Z3991,Z484,Z484⟩,Z1417,Z2262,(R Z3235 u61 61)⟩,⟨⟨Z682,Z4060,Z682,Z682⟩,Z1565,Z2399,Z3376⟩,⟨⟨Z929,Z4131,Z929,Z929⟩,Z1773,Z2681,Z3721⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3936,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1212,Z2059,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z550,Z4009,Z550,Z550⟩,(R (R Z1476 u89 89) u125 125),(R Z2300 u61 61),Z3272⟩,⟨⟨(R u71 Z732 71),Z4077,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1610,Z2456,Z3446⟩,⟨⟨Z992,(R Z4150 u114 114),Z992,Z992⟩,Z1839,(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3787⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3955,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1347 u59 59),(R (R Z2194 u41 41) u59 59),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z596,(R Z4025 u114 114),Z596,Z596⟩,Z1512,Z2340,Z3297⟩,⟨⟨Z784,Z4094,Z784,Z784⟩,Z1636,Z2594,Z3581⟩,⟨(R u117 Z1043 117),(R Z1900 u69 69),Z2794,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3905,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1113 7),(R u7 Z1974 7),Z2857⟩,⟨⟨Z459,Z3977,Z459,Z459⟩,Z1395,Z2240,Z3200⟩,⟨⟨(R u6 Z642 6),Z4047,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1540,Z2377,Z3331⟩,⟨⟨Z898,Z4117,Z898,Z898⟩,(R Z1742 u114 114),Z2658,Z3656⟩⟩,⟨⟨⟨Z162,Z3922,Z162,Z162⟩,Z1168,Z2022,Z2896⟩,⟨⟨Z495,Z3995,Z495,Z495⟩,Z1421,Z2266,(R u123 Z3243 123)⟩,⟨⟨(R u7 Z694 7),Z4064,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1576,Z2412,Z3384⟩,⟨⟨Z950,Z4136,Z950,Z950⟩,Z1778,Z2691,Z3735⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3942,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1309,Z2154,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z554,Z4013,Z554,Z554⟩,Z1481,Z2311,Z3277⟩,⟨⟨Z746,Z4081,Z746,Z746⟩,Z1616,Z2461,Z3508⟩,⟨⟨Z1001,Z4155,Z1001,Z1001⟩,Z1849,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3817⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3959,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1369 u89 89),(R Z2218 u105 105),(R u58 Z3068 58)⟩,⟨⟨Z609,Z4030,Z609,Z609⟩,Z1517,Z2357,Z3304⟩,⟨⟨Z790,Z4099,Z790,Z790⟩,Z1640,(R (R Z2618 u49 49) u59 59),Z3596⟩,⟨Z1057,(R u6 Z1914 6),Z2812,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1086 70),(R u70 Z1941 70),Z2824⟩,⟨⟨Z368,Z3964,Z368,Z368⟩,Z1380,Z2227,(R u123 Z3086 123)⟩,⟨⟨Z618,Z4035,Z618,Z618⟩,Z1523,Z2362,Z3309⟩,⟨⟨(R u65 Z824 65),Z4105,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1679 65),Z2647,Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3910,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1139 71),(R u71 Z1994 71),Z2878⟩,⟨⟨Z469,Z3982,Z469,Z469⟩,Z1405,Z2251,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4052,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1549,Z2383,Z3341⟩,⟨⟨Z907,Z4123,Z907,Z907⟩,Z1748,Z2663,Z3689⟩⟩,⟨⟨⟨Z189,Z3927,Z189,Z189⟩,Z1191,Z2034,Z2908⟩,⟨⟨Z507,Z4000,Z507,Z507⟩,(R (R Z1451 u25 25) u61 61),Z2274,Z3265⟩,⟨⟨(R u71 Z720 71),Z4069,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1586,Z2430,Z3422⟩,⟨⟨Z975,Z4141,Z975,Z975⟩,Z1824,(R Z2696 u114 114),Z3760⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3948,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z574,Z4018,Z574,Z574⟩,Z1494,(R (R Z2327 u105 105) u125 125),Z3282⟩,⟨⟨Z758,Z4087,Z758,Z758⟩,Z1626,Z2483,Z3522⟩,⟨⟨(R (R Z1027 u5 5) u53 53),Z4164,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u117 Z1881 117),(R Z2778 u53 53),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),(R u70 Z1949 70),(R u117 Z2834 117)⟩,⟨⟨(R u65 Z405 65),Z3968,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1384,Z2231,Z3096⟩,⟨⟨(R Z627 u69 69),Z4039,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1531,Z2367,Z3317⟩,⟨⟨Z866,Z4110,Z866,Z866⟩,Z1707,Z2651,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1150 71),(R u71 Z2002 71),Z2884⟩,⟨⟨Z478,Z3987,Z478,Z478⟩,Z1414,Z2258,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u70 Z676 70),(R Z4056 u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1562,Z2390,Z3372⟩,⟨⟨Z925,Z4128,Z925,Z925⟩,Z1760,Z2678,Z3716⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3933,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1204,Z2049,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z527,Z4004,Z527,Z527⟩,Z1457,Z2291,Z3269⟩,⟨⟨(R u71 Z727 71),Z4074,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1599,Z2434,Z3439⟩,⟨⟨Z979,Z4146,Z979,Z979⟩,Z1829,(R u117 Z2730 117),Z3776⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3952,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1344 u25 25) u59 59),Z2170,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z579,Z4022,Z579,Z579⟩,Z1509,Z2331,Z3292⟩,⟨⟨Z775,Z4091,Z775,Z775⟩,Z1633,(R u58 Z2559 58),Z3577⟩,⟨(R u117 Z1037 117),(R u117 Z1890 117),(R u117 Z2787 117),Z3858⟩⟩⟩,⟨⟨⟨⟨Z35,Z3902,Z35,Z35⟩,(R u70 Z1102 70),(R u7 Z1962 7),(R u117 Z2844 117)⟩,⟨⟨Z451,Z3974,Z451,Z451⟩,Z1392,Z2235,(R u58 Z3175 58)⟩,⟨⟨(R Z632 u69 69),Z4044,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1536,Z2372,Z3321⟩,⟨⟨Z882,Z4114,Z882,Z882⟩,Z1724,Z2655,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3918,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1156 71),Z2011,Z2890⟩,⟨⟨Z487,Z3992,Z487,Z487⟩,Z1418,Z2263,(R Z3236 u59 59)⟩,⟨⟨Z686,Z4061,Z686,Z686⟩,Z1571,Z2401,Z3378⟩,⟨⟨Z931,Z4132,Z931,Z931⟩,Z1774,Z2682,Z3722⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3937,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1213,Z2061,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z551,Z4010,Z551,Z551⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2302 u41 41) u61 61),Z3273⟩,⟨⟨Z735,Z4078,Z735,Z735⟩,Z1611,Z2458,Z3467⟩,⟨⟨Z998,(R Z4151 u114 114),Z998,Z998⟩,Z1846,(R (R u117 (R Z2748 u113 113) 117) u125 125),Z3789⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3956,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1348 u25 25) u59 59),(R Z2195 u59 59),(R u123 Z3050 123)⟩,⟨⟨Z599,Z4026,Z599,Z599⟩,Z1513,Z2341,Z3301⟩,⟨⟨Z786,(R Z4095 u114 114),Z786,Z786⟩,Z1637,Z2601,Z3591⟩,⟨(R u117 Z1045 117),Z1905,(R Z2805 u114 114),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3906,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1116 7),(R u7 Z1977 7),Z2859⟩,⟨⟨Z460,Z3978,Z460,Z460⟩,Z1399,Z2241,Z3204⟩,⟨⟨(R u6 Z653 6),Z4048,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1541,Z2378,Z3333⟩,⟨⟨Z900,Z4119,Z900,Z900⟩,(R Z1743 u114 114),Z2659,Z3658⟩⟩,⟨⟨⟨Z163,Z3923,Z163,Z163⟩,Z1172,Z2023,Z2902⟩,⟨⟨Z501,Z3996,Z501,Z501⟩,Z1423,Z2267,Z3247⟩,⟨⟨(R u7 Z700 7),Z4065,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1582,Z2420,Z3385⟩,⟨⟨Z951,Z4137,Z951,Z951⟩,Z1797,Z2692,Z3737⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3943,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1312,Z2156,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z560,Z4014,Z560,Z560⟩,Z1482,Z2317,Z3278⟩,⟨⟨Z749,Z4082,Z749,Z749⟩,Z1617,Z2464,Z3509⟩,⟨⟨Z1002,Z4156,Z1002,Z1002⟩,Z1850,Z2753,Z3823⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3960,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1375,Z2223,(R Z3077 u59 59)⟩,⟨⟨Z610,Z4031,Z610,Z610⟩,Z1518,Z2358,Z3305⟩,⟨⟨Z791,Z4100,Z791,Z791⟩,(R u1 Z1647 1),(R (R Z2620 u49 49) u59 59),Z3602⟩,⟨(R u6 Z1060 6),(R u6 Z1920 6),Z2813,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
