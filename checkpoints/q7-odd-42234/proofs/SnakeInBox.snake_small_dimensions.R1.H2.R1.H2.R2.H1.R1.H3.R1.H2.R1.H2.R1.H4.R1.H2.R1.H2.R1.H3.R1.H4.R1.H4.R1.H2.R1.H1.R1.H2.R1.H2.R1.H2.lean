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
private def s2471393 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 696373) (lf 155653) (lf 155653)) (node (lf 56627600613411) (lf 3252619) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 123709622395033)) (node (node (lf 1302663) (lf 70927023841393) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 10200743943) (lf 3020251173) (lf 3020251173)) (lf 117111747289283) (lf 52232909938767)) (node (node (lf 31338296188951) (lf 3195149) (lf 31338296188951) (lf 31338296188951)) (node (lf 101716973625493) (lf 98966247473176) (lf 101716973625493) (lf 101716973625493)) (lf 120410416439491) (lf 61029942616103)) (node (node (lf 6375612447) (lf 3277119) (lf 6375612447) (lf 6375612447)) (node (lf 9150449853405299277976) (lf 109964048269376) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8265082710607389065360) (lf 16980517101))) (node (node (node (lf 172037) (lf 8120901689) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 3408255) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 121510733373595)) (node (node (lf 1204243) (lf 70926621089857) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 14362402902) (lf 15906218149) (lf 15906218149)) (lf 56630687948871) (lf 122610245099727)) (node (node (lf 119309428007061) (lf 3277079) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819308727) (lf 102265856147496) (lf 12819308727) (lf 12819308727)) (lf 13758980293) (lf 66527500755017)) (node (node (lf 8191210140627843104918) (lf 3457353) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103366643761306) (lf 136352864600136) (lf 103366643761306) (lf 103366643761306)) (lf 1761367) (lf 16175194343))) (node (node (node (lf 1122313) (lf 14020102025498287898684) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678565896) (lf 12080021509) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96718788228421268288241696) (lf 68725987057741)) (node (node (lf 117108525670547) (lf 141304224686305) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 10201735192) (lf 11745452199) (lf 11745452199)) (lf 48933703852103) (lf 106390194929471084095471648)) (node (node (lf 102814874558611) (lf 3195173) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136281) (lf 116560312827956) (lf 66524279136281) (lf 66524279136281)) (lf 7449731147) (lf 16175145161)) (node (node (lf 106113677893785) (lf 3490135) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187741) (lf 138552827412566) (lf 106115557187741) (lf 106115557187741)) (lf 48934106603593) (lf 62129856946257))) (node (node (node (lf 9887797121271134814212) (lf 1720445434923302974) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438613270563) (lf 15033171973) (lf 32438613270563) (lf 32438613270563)) (lf 9445602264933595480224) (lf 139103053717709)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (node (lf 97318524526761) (lf 14362484822) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443769540) (lf 8302034753247350751392)) (node (node (lf 4093878293) (lf 3309873) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184567) (lf 126456051843126) (lf 136902151184567) (lf 136902151184567)) (lf 53331750412361) (lf 130857723052202)) (node (node (lf 1351717) (lf 3424615) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697948) (lf 139653412798566) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526963769369) (lf 141303419347121)))) (node (node (node (node (lf 1204357) (lf 2039991) (lf 1204357) (lf 1204357)) (node (lf 56628003266595) (lf 3449251) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405495) (lf 8265118743802991411352)) (node (node (lf 1695903) (lf 70927023808609) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 12080021511) (lf 7315267629) (lf 7315267629)) (lf 13758963909) (lf 69825364418639)) (node (node (lf 84628054252200188107210772) (lf 3326221) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101167217803412) (lf 109961363914776) (lf 101167217803412) (lf 101167217803412)) (lf 981897982156300482) (lf 1612349146718330918)) (node (node (lf 6375596055) (lf 3440961) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371881812010) (lf 123158187999296) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 8855446076609772716176) (lf 139104396091565))) (node (node (node (lf 1220741) (lf 17249018041) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 3539327) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7084410014100092207262) (lf 999920078253801626)) (node (node (lf 1234000593027235859) (lf 141304359002353) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288719399) (lf 15033491552) (lf 3288719399) (lf 3288719399)) (lf 118210990497987) (lf 140202699612319)) (node (node (lf 7969822186296669536392) (lf 3473689) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292311) (lf 117659019165736) (lf 12819292311) (lf 12819292311)) (lf 14832771277) (lf 66528037642281)) (node (node (lf 53330676293663) (lf 3260747) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026797) (lf 119860995244116) (lf 35738222026797) (lf 35738222026797)) (lf 1540282755513507910) (lf 140203907735783))) (node (node (node (lf 110512261243017) (lf 139104127525053) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 12482723845) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421881) (lf 139103322218715)) (node (node (lf 117110136316053) (lf 141303956250817) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 12080783412) (lf 16040452263) (lf 16040452263)) (lf 99135754491495030974873608) (lf 141302345490653)) (node (node (lf 120407194820755) (lf 3227943) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279119913) (lf 126455917625396) (lf 66524279119913) (lf 66524279119913)) (lf 14027448523) (lf 15638012073)) (node (node (lf 7084274890716363292816) (lf 3490139) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100906021045) (lf 131956025983066) (lf 139100906021045) (lf 139100906021045)) (lf 66526963769431) (lf 62129856716849))) (node (node (node (lf 1286277) (lf 17249067231) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 16107044869) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 9298167940976811344028)) (node (node (lf 87421443301523) (lf 3326211) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607919) (lf 15033573472) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443769480) (lf 9445746396616225063072)) (node (node (lf 14832345243) (lf 3359031) (lf 14832345243) (lf 14832345243)) (node (lf 106115288703129) (lf 139650191573046) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192781) (lf 68727060930637)) (node (node (lf 99517145063587) (lf 3178861) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 138555109113976) (lf 1564735) (lf 1564735)) (lf 136903762043093) (lf 141303419117745)))) (node (node (node (node (lf 1335431) (lf 1892567) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 3187075) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372719) (lf 52233044189259)) (node (node (lf 139273) (lf 70927023611969) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 12483354682) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 123710025195727)) (node (node (lf 88520954929301) (lf 3260687) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638441930775) (lf 123155503644696) (lf 34638441930775) (lf 34638441930775)) (lf 6241755211) (lf 16040927463)) (node (node (lf 12819112095) (lf 3457347) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371814563866) (lf 138551351017536) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 121510599237781) (lf 69826572574823))) (node (node (node (lf 73735) (lf 141303956185305) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 139269) (lf 26940786663433) (lf 26940786663433)) (lf 9371810785588483047582) (lf 53332555817045)) (node (node (lf 84672462880915) (lf 141304358969569) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243499) (lf 16107233392) (lf 4228243499) (lf 4228243499)) (lf 118211393151171) (lf 9371950412022486253726)) (node (node (lf 50031738724379) (lf 3195163) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813353) (lf 131952670539816) (lf 31339772813353) (lf 31339772813353)) (lf 15906611405) (lf 16712016103)) (node (node (lf 53330676293657) (lf 3211601) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977645) (lf 136353669906516) (lf 35738221977645) (lf 35738221977645)) (lf 1540282755446259734) (lf 140203907735727))) (node (node (node (lf 237585) (lf 1153060608667254972) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 13422362629) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 121510733455517)) (node (node (lf 7822230218758660702340) (lf 9482770506747171700928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688745) (lf 12483436602) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147973) (lf 123710025179297)) (node (node (lf 981871590655615122) (lf 3424553) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023577) (lf 139650057355316) (lf 66524816023577) (lf 66524816023577)) (lf 13893198023) (lf 136904835670185)) (node (node (lf 1335331) (lf 3375457) (lf 1335331) (lf 1335331)) (node (lf 106115557138589) (lf 126458870415456) (lf 106115557138589) (lf 106115557138589)) (lf 66526426882073) (lf 111225898279995991730552880))) (node (node (node (lf 918828892453732484) (lf 141304358756543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12550774955) (lf 16912449541) (lf 12550774955) (lf 12550774955)) (lf 13356277955) (lf 1826911)) (node (node (lf 118209782161559) (lf 3482023) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607913) (lf 16107315312) (lf 132504104607913) (lf 132504104607913)) (lf 50033081278531) (lf 15906414757)) (node (node (lf 12684861589) (lf 3506487) (lf 12684861589) (lf 12684861589)) (node (lf 136901614280857) (lf 117660227125306) (lf 136901614280857) (lf 136901614280857)) (lf 101553901350691461298487312) (lf 16980517101)) (node (node (lf 12148056227) (lf 3285391) (lf 12148056227) (lf 12148056227)) (lf 69823350956091) (lf 123709622509721) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597603) (lf 2039929) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 3416479) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 1558297154291458074)) (node (node (lf 1187977) (lf 70926889525345) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 13422878792) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 140202833862871)) (node (node (lf 88520954912905) (lf 3391763) (lf 88520954912905) (lf 88520954912905)) (node (lf 1396149973103861782) (lf 138548666662936) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315529805) (lf 1908841)) (node (node (lf 14966579355) (lf 3342663) (lf 14966579355) (lf 14966579355)) (node (lf 105015911211163) (lf 119860189937736) (lf 105015911211163) (lf 105015911211163)) (lf 120960776315028) (lf 69826572574767))) (node (node (node (lf 1122439) (lf 1153058409375531192) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582308) (lf 10200743941) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356162593) (lf 68725718605909)) (node (node (lf 86321931657363) (lf 141304358772929) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 16912539772) (lf 11879702699) (lf 11879702699)) (lf 8486466154191170060422) (lf 53332287299617)) (node (node (lf 10404368998033204142098) (lf 3211553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953558553) (lf 100067638165556) (lf 35737953558553) (lf 35737953558553)) (lf 5436465223) (lf 132506789404873)) (node (node (lf 123705863954589) (lf 3359063) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714816837451367415836) (lf 123159664394326) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 14564384919) (lf 17114718415))) (node (node (node (lf 368645) (lf 70927023726655) (lf 368645) (lf 368645)) (node (lf 8560118009301034123400) (lf 14362001413) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 139103322218709)) (node (node (lf 47830433718291) (lf 9482761497348356702400) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446957) (lf 13422960712) (lf 62126769446957) (lf 62126769446957)) (lf 128107132035269) (lf 141302345441489)) (node (node (lf 2214830107) (lf 3260715) (lf 2214830107) (lf 2214830107)) (node (lf 101717107974297) (lf 116560447045686) (lf 101717107974297) (lf 101717107974297)) (lf 16040714439) (lf 15906463915)) (node (node (lf 11208532131) (lf 3490145) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 139653010145376) (lf 139100905971885) (lf 139100905971885)) (lf 66526426865737) (lf 141303419363561))) (node (node (node (lf 9961593105864873607174) (lf 140203773386943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12550758563) (lf 139271) (lf 12550758563) (lf 12550758563)) (lf 1613893) (lf 69825498701911)) (node (node (lf 7896026205551422750854) (lf 3178761) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827497287824) (lf 16912621692) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 13893214411) (lf 15839297700)) (node (node (lf 1302559) (lf 3440955) (lf 1302559) (lf 1302559)) (node (lf 136901614182553) (lf 131953878499386) (lf 136901614182553) (lf 136901614182553)) (lf 123709085556937) (lf 1941709)) (node (node (lf 12148121765) (lf 3457393) (lf 12148121765) (lf 12148121765)) (lf 69823350956079) (lf 136903762026697) (lf 991317))))) (node (node (node (node (node (lf 286725) (lf 2089209) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 3375481) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 136904298930329)) (node (node (lf 1433735) (lf 70927023841377) (lf 1433735) (lf 1433735)) (node (lf 4094009387) (lf 10201653272) (lf 4094009387) (lf 4094009387)) (lf 13758931139) (lf 69825364451415)) (node (node (lf 48930482233367) (lf 3244301) (lf 48930482233367) (lf 48930482233367)) (node (lf 103915996881045) (lf 100065759117336) (lf 103915996881045) (lf 103915996881045)) (lf 13893198019) (lf 57731273252903)) (node (node (lf 2080595991) (lf 3350935) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 116561118134336) (lf 1531963) (lf 1531963)) (lf 8855378520966094717072) (lf 16175177933))) (node (node (node (lf 303109) (lf 13872528070709319761976) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 3441023) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866527) (lf 122610245001371)) (node (node (lf 1543675923) (lf 70926620958785) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 14630469639) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 140202699612375)) (node (node (lf 6789122479188201341064) (lf 3375385) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107859607) (lf 105564391079976) (lf 101717107859607) (lf 101717107859607)) (lf 14832738507) (lf 66527500754985)) (node (node (lf 1318945) (lf 3490121) (lf 1318945) (lf 1318945)) (node (lf 104466155389082) (lf 138551887888456) (lf 104466155389082) (lf 104466155389082)) (lf 52232775721031) (lf 17114734831))) (node (node (node (lf 40134926082057) (lf 141304224653533) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 12080685108) (lf 97318121824421) (lf 97318121824421)) (lf 96718788228421268288176160) (lf 68725987057693)) (node (node (lf 117110136283283) (lf 141304224686273) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 11274616849) (lf 12819226795) (lf 12819226795)) (lf 57729796874311) (lf 106390194929471083827036192)) (node (node (lf 120407060603027) (lf 3227941) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953542185) (lf 117659824472116) (lf 35737953542185) (lf 35737953542185)) (lf 6375989319) (lf 16175145129)) (node (node (lf 123705863938201) (lf 3539287) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472891) (lf 139652339056726) (lf 139101174472891) (lf 139101174472891)) (lf 66526426882133) (lf 62129856946225))) (node (node (node (lf 1286289) (lf 14093889002892771967038) (lf 1286289) (lf 1286289)) (node (lf 10994520702001000833058) (lf 15033475168) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933327044768) (lf 139103053717661)) (node (node (lf 47832447049751) (lf 3227907) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849709) (lf 14630469649) (lf 132503030849709) (lf 132503030849709)) (lf 7969930299079227113608) (lf 9445746397716005191840)) (node (node (lf 10805813403) (lf 3375413) (lf 10805813403) (lf 10805813403)) (node (lf 101717107875993) (lf 131953610063926) (lf 101717107875993) (lf 101717107875993)) (lf 62127843434569) (lf 15839346858)) (node (node (lf 10773096719422698307588) (lf 3457383) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9298023808194401632412) (lf 136355548954736) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526426767385) (lf 141303419314385)))) (node (node (node (node (lf 1335429) (lf 2089191) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 3473785) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 9150593986187843240088)) (node (node (lf 1695919) (lf 70927023808577) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 12080701492) (lf 4094009381) (lf 4094009381)) (lf 14295834821) (lf 69825364418591)) (node (node (lf 84628054252196339615170568) (lf 3162383) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103366241058964) (lf 116558433779736) (lf 103366241058964) (lf 103366241058964)) (lf 1679437) (lf 1612345848116068390)) (node (node (lf 6375858207) (lf 3473729) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371881811994) (lf 126456722931776) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1744981) (lf 16980484301))) (node (node (node (lf 1351813) (lf 16712016089) (lf 1351813) (lf 1351813)) (node (lf 8486322024707362447494) (lf 57349) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751548590) (lf 120960977551514)) (node (node (lf 10134659219) (lf 141304359002337) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 15435874311) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 8265145767599913156766)) (node (node (lf 7969822190145161576584) (lf 3490073) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855785096552431766) (lf 119858042454056) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 62129453998121)) (node (node (lf 35736342732825) (lf 3342667) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026781) (lf 123159530176596) (lf 35738222026781) (lf 35738222026781)) (lf 1540282755513507862) (lf 132507192058063))) (node (node (node (lf 6198790635083801870468) (lf 140754468831452) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222793) (lf 12483338298) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744829) (lf 123709890977949)) (node (node (lf 117110136348821) (lf 141303956119745) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 12214255633) (lf 16040583343) (lf 16040583343)) (lf 99135754527523827993837576) (lf 123710025212065)) (node (node (lf 120409073901723) (lf 3309863) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279119897) (lf 131953475846196) (lf 66524279119897) (lf 66524279119897)) (lf 14027448519) (lf 136905372803273)) (node (node (lf 8264866511433774596240) (lf 3539291) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100906021037) (lf 136354072559706) (lf 139100906021037) (lf 139100906021037)) (lf 53332287348761) (lf 62129722499121))) (node (node (node (lf 1417373) (lf 17249067199) (lf 1417373) (lf 1417373)) (node (lf 11745468587) (lf 16107217008) (lf 11745468587) (lf 11745468587)) (lf 5033730115) (lf 9298167940976811278492)) (node (node (lf 100615582834835) (lf 3350935) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751766697) (lf 15435874321) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443753096) (lf 15906709701)) (node (node (lf 10805813397) (lf 3408183) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184565) (lf 105565599039546) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192777) (lf 68727060930605)) (node (node (lf 11342749859) (lf 3244397) (lf 11342749859) (lf 11342749859)) (node (lf 35738356244535) (lf 139654620758136) (lf 35738356244535) (lf 35738356244535)) (lf 119311441764505) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597575) (lf 1892535) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 3219847) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372703) (lf 51133398212635)) (node (node (lf 270353) (lf 70926889590897) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 12885426183) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 140202833862875)) (node (node (lf 84122774184073) (lf 3293455) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772698647) (lf 126454038577176) (lf 31339772698647) (lf 31339772698647)) (lf 7315497035) (lf 15638257831)) (node (node (lf 14966595743) (lf 3178821) (lf 14966595743) (lf 14966595743)) (node (lf 105016045559979) (lf 139650862661696) (lf 105016045559979) (lf 105016045559979)) (lf 119311307415701) (lf 62129856897103))) (node (node (node (lf 188423) (lf 141303956185273) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 1187845) (lf 57727649128487) (lf 57727649128487)) (lf 9371806279240076607646) (lf 53332555817037)) (node (node (lf 1220629) (lf 141304358969537) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 16643981319) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 1843297)) (node (node (lf 50031738740763) (lf 3244315) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813337) (lf 136350717116456) (lf 31339772813337) (lf 31339772813337)) (lf 8707854109071898132676) (lf 15638257865)) (node (node (lf 87045020344130017658339344) (lf 3342673) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738221977629) (lf 138552693194836) (lf 35738221977629) (lf 35738221977629)) (lf 122610110881991) (lf 17114718439))) (node (node (node (lf 368657) (lf 139104060407996) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 13422862408) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691323553) (lf 139103053766861)) (node (node (lf 7822230220957683957892) (lf 9482770506747171569856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 12885426193) (lf 62126769446959) (lf 62126769446959)) (lf 128107132035271) (lf 123710025113761)) (node (node (lf 981886983952629915) (lf 3457321) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279021593) (lf 102266795671606) (lf 66524279021593) (lf 66524279021593)) (lf 14966972619) (lf 9150666052579047833768)) (node (node (lf 2617548835) (lf 3408225) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472885) (lf 131956428636256) (lf 139101174472885) (lf 139101174472885)) (lf 53332287332425) (lf 111225898279994892218925104))) (node (node (node (lf 253969) (lf 17114718431) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 16912523388) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 53332690034775)) (node (node (lf 6715326495144419672198) (lf 3514795) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7084346957107568115856) (lf 16643981329) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1486230763086635074) (lf 15839592644)) (node (node (lf 14832345237) (lf 3522871) (lf 14832345237) (lf 14832345237)) (node (lf 106115288604825) (lf 119859250413626) (lf 106115288604825) (lf 106115288604825)) (lf 123709085573321) (lf 16175177933)) (node (node (lf 99517413531813) (lf 3309935) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211759) (lf 123709622493385) (lf 9445818464106941382832)))) (node (node (node (node (lf 873787397950718084) (lf 8658034777) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 3441021) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 1558297154224209946)) (node (node (lf 1319057) (lf 70926889525313) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 14227767303) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 123710025162911)) (node (node (lf 119307817394325) (lf 3178773) (lf 119307817394325) (lf 119307817394325)) (node (lf 1396146674501730326) (lf 139648178307096) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 6241755205) (lf 66528037642343)) (node (node (lf 12819095703) (lf 3375433) (lf 12819095703) (lf 12819095703)) (node (lf 104466222637226) (lf 123158724870216) (lf 104466222637226) (lf 104466222637226)) (lf 118761551593620) (lf 69826438291535))) (node (node (node (lf 1237127) (lf 2072701) (lf 1237127) (lf 1237127)) (node (lf 89464347790445215167578120) (lf 10201636888) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738221944865) (lf 53332555767885)) (node (node (lf 99516071190675) (lf 141304224751857) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 17046683655) (lf 11879702695) (lf 11879702695)) (lf 8486466157489772093574) (lf 106390194929471084095537232)) (node (node (lf 87421711769747) (lf 3277089) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524816023607) (lf 102266661453876) (lf 66524816023607) (lf 66524816023607)) (lf 6376005711) (lf 132506789404841)) (node (node (lf 106113677910169) (lf 3408215) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899516968988) (lf 126458199326806) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 999917878962077846) (lf 17114718383))) (node (node (node (lf 630789) (lf 69826438225983) (lf 630789) (lf 630789)) (node (lf 8560118009301034107016) (lf 14362386518) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7121298999747529801888) (lf 123709890928797)) (node (node (lf 30238650343447) (lf 3162371) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446953) (lf 14227767313) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906181) (lf 123709622460577)) (node (node (lf 4093878299) (lf 3309867) (lf 4093878299) (lf 4093878299)) (node (lf 136901614297269) (lf 117659958689846) (lf 136901614297269) (lf 136901614297269)) (lf 16040845519) (lf 16040681643)) (node (node (lf 11476967587) (lf 3514795) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971869) (lf 131956831289446) (lf 139100905971869) (lf 139100905971869)) (lf 66526426865689) (lf 132507192074449))) (node (node (node (lf 1302673) (lf 1153061708313116862) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 1187847) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953868503918561476612) (lf 53332690001951)) (node (node (lf 1253401) (lf 3211529) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 17046683665) (lf 1482805) (lf 1482805)) (lf 120410282221763) (lf 129757942939812)) (node (node (lf 2214846491) (lf 3522875) (lf 2214846491) (lf 2214846491)) (node (lf 7084382990303170461848) (lf 136351925076026) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 132505178579145) (lf 1941677)) (node (node (lf 6641602578041397330052) (lf 3482023) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956063) (lf 119311307448473) (lf 991285))))) (node (node (node (node (node (lf 548869) (lf 2040039) (lf 548869) (lf 548869)) (node (lf 56628003282983) (lf 3408249) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 136903761928345)) (node (node (lf 1695879) (lf 70927023841345) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 11274616839) (lf 3288703013) (lf 3288703013)) (lf 14295802051) (lf 52232909938719)) (node (node (lf 48932092846103) (lf 3260685) (lf 48932092846103) (lf 48932092846103)) (node (lf 103366442524836) (lf 102264782405656) (lf 103366442524836) (lf 103366442524836)) (lf 14698537163) (lf 61029808136231)) (node (node (lf 4228112411) (lf 3375425) (lf 4228112411) (lf 4228112411)) (node (lf 34638710399003) (lf 117660629778496) (lf 34638710399003) (lf 34638710399003)) (lf 8855446076609906966672) (lf 16175177901))) (node (node (node (lf 565253) (lf 17249018089) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 3473791) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833775) (lf 122060556427466)) (node (node (lf 1812111379) (lf 70926084087873) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 14630838362) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217821735768159698950) (lf 122610245099679)) (node (node (lf 7969714099905612644488) (lf 3408153) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416639143) (lf 109962437656616) (lf 12416639143) (lf 12416639143)) (lf 15906480331) (lf 57731273269289)) (node (node (lf 35736342749209) (lf 3539273) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548349) (lf 139651399532616) (lf 1548349) (lf 1548349)) (lf 52232775720983) (lf 16175194319))) (node (node (node (lf 79790579942186610048679940) (lf 141304224653501) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 12214255621) (lf 128104984289447) (lf 128104984289447)) (lf 96718788228421268019740704) (lf 123709890978005)) (node (node (lf 99516339658901) (lf 141304224555201) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 11275477032) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877828) (lf 106390194929469984315408416)) (node (node (lf 120409073885339) (lf 3162407) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953542169) (lf 119858847760436) (lf 35737953542169) (lf 35737953542169)) (lf 7449862223) (lf 16712016073)) (node (node (lf 123708011454621) (lf 3391835) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399665325) (lf 123159932829786) (lf 103916399665325) (lf 103916399665325)) (lf 48934106603545) (lf 62129856913489))) (node (node (node (lf 1417361) (lf 1720444884026638398) (lf 1417361) (lf 1417361)) (node (lf 1342097980676988962) (lf 15435874309) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9445602263833815416992) (lf 9298167940976811344076)) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783081) (lf 14630920282) (lf 106114751783081) (lf 106114751783081)) (lf 8560226109437932765320) (lf 9445746397716005126304)) (node (node (lf 10537361557) (lf 3391797) (lf 10537361557) (lf 10537361557)) (node (lf 136901614297241) (lf 136351656640566) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192783) (lf 15973564586)) (node (node (lf 10773132750418740527108) (lf 3506535) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9298010295745849426076) (lf 138554572243056) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 123709622509781) (lf 141303419314353)))) (node (node (node (node (lf 1597573) (lf 2089175) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 3506553) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 9150593986187843141784)) (node (node (lf 927837191354318982) (lf 70927023743073) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 12214255623) (lf 7315234853) (lf 7315234853)) (lf 14295867589) (lf 105784551419033653416149022)) (node (node (lf 84628054252200188107210760) (lf 3211535) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 846777897163456660) (lf 117657945423896) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 13208364209916567142438)) (node (node (lf 10805829787) (lf 3522881) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455803985946) (lf 131954281152576) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 12544200349672429617172) (lf 16980484269))) (node (node (node (lf 1613957) (lf 16712016057) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 1105925) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751548574) (lf 122060489179290)) (node (node (lf 10403094675) (lf 141304359002305) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 15436144742) (lf 7449485359) (lf 7449485359)) (lf 118211393167559) (lf 9371954918371161129118)) (node (node (lf 7969822190145161560200) (lf 3522841) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515577) (lf 123156577386536) (lf 1515577) (lf 1515577)) (lf 14832738501) (lf 66527500509225)) (node (node (lf 53328528777241) (lf 3359055) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311931) (lf 126458065109076) (lf 68723839311931) (lf 68723839311931)) (lf 1540279456911376406) (lf 132507192058031))) (node (node (node (lf 7379382255801213173892) (lf 140754468831420) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521225897) (lf 12885426181) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389105) (lf 121510733455565)) (node (node (lf 6641530511650192507012) (lf 141303419248833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 12215001142) (lf 1450033) (lf 1450033)) (lf 99135754527527676485877768) (lf 123710025179345)) (node (node (lf 120409073868947) (lf 3375401) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953443865) (lf 136351522422836) (lf 35737953443865) (lf 35737953443865)) (lf 14966989007) (lf 136905372803241)) (node (node (lf 8265006124671624773776) (lf 3318163) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100906021021) (lf 138553095848026) (lf 139100906021021) (lf 139100906021021)) (lf 66526426882121) (lf 111225898279995991999184976))) (node (node (node (lf 1679517) (lf 141304358887647) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 16643981317) (lf 102815948431523) (lf 102815948431523)) (lf 5033746499) (lf 9298154428528259072156)) (node (node (lf 118207768879251) (lf 3416479) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030833321) (lf 15436226662) (lf 132503030833321) (lf 132503030833321)) (lf 1663051) (lf 15906709669)) (node (node (lf 12684894365) (lf 3424567) (lf 12684894365) (lf 12684894365)) (node (lf 101716973658265) (lf 109963645616186) (lf 101716973658265) (lf 101716973658265)) (lf 101553310987325458780586000) (lf 1639378441399271468)) (node (node (lf 99517413499043) (lf 3309933) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356244527) (lf 139654889193596) (lf 35738356244527) (lf 35738356244527)) (lf 123709622509769) (lf 9445818464107210014896)))) (node (node (node (node (lf 1335443) (lf 1761463) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 3375485) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 52232909840411)) (node (node (lf 401425) (lf 70926889590881) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 12886007872) (lf 12684992683) (lf 12684992683)) (lf 56629748359235) (lf 123710025195679)) (node (node (lf 119307280507017) (lf 3326223) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638307581975) (lf 131951596797976) (lf 34638307581975) (lf 34638307581975)) (lf 5436448837) (lf 16040911047)) (node (node (lf 10671579287) (lf 3195205) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559963) (lf 116561655005256) (lf 105016045559963) (lf 105016045559963)) (lf 121510330671253) (lf 62129856897071))) (node (node (node (lf 319495) (lf 141303956054201) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 1089553) (lf 57727112241161) (lf 57727112241161)) (lf 1581121) (lf 68725987057755)) (node (node (lf 46732801155093) (lf 141304358904033) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 16644104312) (lf 7449468967) (lf 7449468967)) (lf 7896134315035445444742) (lf 53332690051105)) (node (node (lf 50031738707987) (lf 3277083) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136309) (lf 138549740404776) (lf 66524279136309) (lf 66524279136309)) (lf 1695823) (lf 15638257833)) (node (node (lf 87046200935750735069642768) (lf 3391829) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723839311925) (lf 139652204838996) (lf 68723839311925) (lf 68723839311925)) (lf 14967054551) (lf 16040911055))) (node (node (node (lf 630801) (lf 1153060608667254972) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 14227767301) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744801) (lf 139103053766813)) (node (node (lf 1237015) (lf 9482770506746634698944) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 12886089792) (lf 35737416605737) (lf 35737416605737)) (lf 128107668906183) (lf 141302345474265)) (node (node (lf 981886983818403986) (lf 3522857) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115288719541) (lf 105565330604086) (lf 106115288719541) (lf 106115288719541)) (lf 16040714443) (lf 16040960203)) (node (node (lf 2886000675) (lf 3440993) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472877) (lf 136354475212896) (lf 139101174472877) (lf 139101174472877)) (lf 66526963769429) (lf 141303419363565))) (node (node (node (lf 385041) (lf 17114718399) (lf 385041) (lf 385041)) (node (lf 11745452195) (lf 17046683653) (lf 11745452195) (lf 11745452195)) (lf 13624729795) (lf 69825498701915)) (node (node (lf 7895918115861830975622) (lf 3547567) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855234388183685070992) (lf 16644186232) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1486237360156401730) (lf 15839592612)) (node (node (lf 14832607389) (lf 3359035) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184553) (lf 123157785346106) (lf 136902151184553) (lf 136902151184553)) (lf 132505178595529) (lf 16175177901)) (node (node (lf 11611218085) (lf 3375473) (lf 11611218085) (lf 11611218085)) (lf 35738356211743) (lf 136904298930389) (lf 9445818463007429755056)))) (node (node (node (node (lf 1089541) (lf 8658034745) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 3359103) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309471) (lf 122610379350219)) (node (node (lf 1450129) (lf 70926889394241) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 14228185172) (lf 15906250925) (lf 15906250925)) (lf 47834057990211) (lf 140202833862863)) (node (node (lf 101715094446217) (lf 3195157) (lf 101715094446217) (lf 101715094446217)) (node (lf 11437260579666835849238) (lf 98967321215016) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315497029) (lf 62129454243913)) (node (node (lf 14966579351) (lf 3408201) (lf 14966579351) (lf 14966579351)) (node (lf 104466222637210) (lf 126457259802696) (lf 104466222637210) (lf 104466222637210)) (lf 120960574849172) (lf 69826438291503))) (node (node (node (lf 1368199) (lf 8389501021) (lf 1368199) (lf 1368199)) (node (lf 89464347826474012186542088) (lf 11274616837) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 70922862469153) (lf 68725987057749)) (node (node (lf 117108257235091) (lf 141304224751841) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 17046757502) (lf 12819243183) (lf 12819243183)) (lf 8486466157489704943750) (lf 106389051217826615441096736)) (node (node (lf 102815008792731) (lf 3359011) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772715033) (lf 105565196386356) (lf 31339772715033) (lf 31339772715033)) (lf 7449747535) (lf 128108608430249)) (node (node (lf 123705863954585) (lf 3424599) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187765) (lf 131955757547606) (lf 106115557187765) (lf 106115557187765)) (lf 1777753) (lf 9372026984762097385646))) (node (node (node (lf 368669) (lf 1720445434923434078) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 14630469637) (lf 1400875) (lf 1400875)) (lf 9445602264933595545776) (lf 139103322218701)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (node (lf 91880723694654925561987088) (lf 14228267092) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595131529) (lf 141302345441441)) (node (node (lf 4093911069) (lf 3178801) (lf 4093911069) (lf 4093911069)) (node (lf 106115288719529) (lf 119858981978166) (lf 106115288719529) (lf 106115288719529)) (lf 8781650092566125297862) (lf 15973843146)) (node (node (lf 11476983971) (lf 3539297) (lf 11476983971) (lf 11476983971)) (node (lf 7084401006900703232156) (lf 136354877866086) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526963769417) (lf 132507192074417))) (node (node (node (lf 1433745) (lf 2105473) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 1105937) (lf 1417261) (lf 1417261)) (lf 117111478853827) (lf 69825498701903)) (node (node (lf 18143619768341) (lf 3227913) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608667668) (lf 17046839422) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13758980291) (lf 1892455)) (node (node (lf 2214846487) (lf 3178813) (lf 2214846487) (lf 2214846487)) (node (lf 9150449853405433594024) (lf 138550948364346) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 132506252353741) (lf 16980484301)) (node (node (lf 1368103) (lf 3506545) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 136903762026649) (lf 1024085))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2040023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 3424633) (lf 56628540153895) (lf 56628540153895)) (lf 96111964126363120197550110) (lf 9150593986187843240136)) (node (node (lf 1433759) (lf 70927023808625) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 11275395112) (lf 4094042157) (lf 4094042157)) (lf 117111747322053) (lf 69825364451359)) (node (node (lf 84628054144109948558278664) (lf 3293453) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103366442524820) (lf 105563317338136) (lf 103366442524820) (lf 103366442524820)) (lf 14698504387) (lf 1612349146718330950)) (node (node (lf 4228112407) (lf 3408193) (lf 4228112407) (lf 4228112407)) (node (lf 33539064422427) (lf 119859653066816) (lf 33539064422427) (lf 33539064422427)) (lf 8855446076609906933904) (lf 139104396091597))) (node (node (node (lf 1122437) (lf 17249018073) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 3506559) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833759) (lf 122060556427418)) (node (node (lf 1812127763) (lf 141304359002361) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 15033171975) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 140202699612367)) (node (node (lf 7969822190145161576596) (lf 3424537) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639127) (lf 116559507521576) (lf 12416639127) (lf 12416639127)) (lf 14027432133) (lf 66528037642313)) (node (node (lf 53328528793625) (lf 3195211) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026805) (lf 117661971955796) (lf 35738222026805) (lf 35738222026805)) (lf 52232641372183) (lf 16175194287))) (node (node (node (lf 79791760533807327459983364) (lf 141304224522429) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 12214902838) (lf 128105521160359) (lf 128105521160359)) (lf 96718788228420168508112928) (lf 123709890977997)) (node (node (lf 117108525703317) (lf 141303956250849) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 12080021521) (lf 12819226791) (lf 12819226791)) (lf 99135164195684672269221896) (lf 123710025212113)) (node (node (lf 102815008776339) (lf 3211559) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023605) (lf 123157382692916) (lf 66524816023605) (lf 66524816023605)) (lf 100949364644900102929465414) (lf 16712016041)) (node (node (lf 123708011454617) (lf 3440987) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399665309) (lf 126458467762266) (lf 103916399665309) (lf 103916399665309)) (lf 53332287348809) (lf 62129856913457))) (node (node (node (lf 1679505) (lf 17249067247) (lf 1679505) (lf 1679505)) (node (lf 96218878664867) (lf 15436128358) (lf 96218878664867) (lf 96218878664867)) (lf 1597507) (lf 8265136760400524181660)) (node (node (lf 84023517546408279781031942) (lf 3285391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849705) (lf 15033171985) (lf 132503030849705) (lf 132503030849705)) (lf 8560262138234951729288) (lf 9445746397715736690848)) (node (node (lf 12684861595) (lf 3424565) (lf 12684861595) (lf 12684861595)) (node (lf 106115288703145) (lf 138550679928886) (lf 106115288703145) (lf 106115288703145)) (lf 53331750395977) (lf 1941613)) (node (node (lf 95119098552483) (lf 3539303) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808193998979228) (lf 139654083887216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 119311441764553) (lf 132506789224625)))) (node (node (node (node (lf 1204359) (lf 2089143) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 3539321) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117051) (lf 1794139)) (node (node (lf 1187857) (lf 70927023743041) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 12214919222) (lf 7315365933) (lf 7315365933)) (lf 7822338331541218279556) (lf 123710025195735)) (node (node (lf 84628054252200188107194376) (lf 3244303) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1499191) (lf 119856968712216) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 1612349146650951718)) (node (node (lf 10805829783) (lf 3547567) (lf 10805829783) (lf 10805829783)) (node (lf 1414163272302936090) (lf 136352327729216) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 121510599237829) (lf 1957999))) (node (node (node (lf 1105927) (lf 16711884985) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 1089543) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 1810525)) (node (node (lf 10403111059) (lf 141304358969585) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 16107044871) (lf 3154468903) (lf 3154468903)) (lf 127007486189767) (lf 9371954918370892693662)) (node (node (lf 1269787) (lf 3162395) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 126455112319016) (lf 35737953558581) (lf 35737953558581)) (lf 15906480325) (lf 16175145191)) (node (node (lf 53330676293661) (lf 3178833) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860085) (lf 131955623329876) (lf 68723570860085) (lf 68723570860085)) (lf 12617996333166656798742) (lf 140203907735759))) (node (node (node (lf 7379454313395251101828) (lf 140754468700348) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 12885991488) (lf 128104984289417) (lf 128104984289417)) (lf 106115691389089) (lf 139103053766869)) (node (node (lf 7822122132367603810436) (lf 9482770506747171700960) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 12482723857) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527527676485861384) (lf 141302345490649)) (node (node (lf 837756402579759250) (lf 3408169) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524816023593) (lf 138550545711156) (lf 66524816023593) (lf 66524816023593)) (lf 16040730831) (lf 132506789159081)) (node (node (lf 8265006124671624741008) (lf 3342687) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557138605) (lf 139652607492186) (lf 106115557138605) (lf 106115557138605)) (lf 48934106505241) (lf 111225898279995991999184944))) (node (node (node (lf 1679533) (lf 141304358887615) (lf 1679533) (lf 1679533)) (node (lf 11611234467) (lf 16644087928) (lf 11611234467) (lf 11611234467)) (lf 1450199766641705027) (lf 9298167940976408625308)) (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607917) (lf 16107044881) (lf 132504104607917) (lf 132504104607917)) (lf 50032947060803) (lf 15637979301)) (node (node (lf 14832378013) (lf 3473719) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280873) (lf 116560715481146) (lf 136901614280873) (lf 136901614280873)) (lf 101553901283135817486237712) (lf 1974509)) (node (node (lf 11611185315) (lf 3342701) (lf 11611185315) (lf 11611185315)) (lf 35738356244511) (lf 136904298930391) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597587) (lf 1144050660230742198) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 3391869) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117039) (lf 1558297154291458122)) (node (node (lf 663569) (lf 70926889590849) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 13422362631) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 119309428007063) (lf 3358995) (lf 119309428007063) (lf 119309428007063)) (node (lf 1396149973103861798) (lf 136349643374616) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 12819095707) (lf 3227975) (lf 12819095707) (lf 12819095707)) (node (lf 103916399583387) (lf 117661166649416) (lf 103916399583387) (lf 103916399583387)) (lf 120960776315076) (lf 69826572574799))) (node (node (node (lf 581639) (lf 136904835801273) (lf 581639) (lf 581639)) (node (lf 89462576903014139050622984) (lf 1187973) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356228129) (lf 53332555816989)) (node (node (lf 83418980840616371454885892) (lf 141304358904001) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449600047) (lf 16912449543) (lf 7449600047) (lf 7449600047)) (lf 8486430125394151096454) (lf 53332689952801)) (node (node (lf 10404224882845128286226) (lf 3178785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35737953558569) (lf 139649252048936) (lf 35737953558569) (lf 35737953558569)) (lf 5436465227) (lf 136905372803303)) (node (node (lf 87046201075363972919820304) (lf 3424597) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 68723839311901) (lf 119861129461846) (lf 68723839311901) (lf 68723839311901)) (lf 122610110881943) (lf 16040911023))) (node (node (node (lf 237573) (lf 2089087) (lf 237573) (lf 237573)) (node (lf 8560118005452542083208) (lf 14228168788) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 123709890928845)) (node (node (lf 30238247673875) (lf 9482770504547611443392) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695672361) (lf 13422362641) (lf 62125695672361) (lf 62125695672361)) (lf 119311039013061) (lf 123709890896033)) (node (node (lf 1286173) (lf 3195179) (lf 1286173) (lf 1286173)) (node (lf 101717107974313) (lf 109963377180726) (lf 101717107974313) (lf 101717107974313)) (lf 14966972615) (lf 16040960171)) (node (node (lf 1306066984232058915) (lf 3473761) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 139101174472861) (lf 138553498501216) (lf 139101174472861) (lf 139101174472861)) (lf 53332287332377) (lf 132507192107217))) (node (node (node (lf 647185) (lf 17114587327) (lf 647185) (lf 647185)) (node (lf 12550791339) (lf 17046741118) (lf 12550791339) (lf 12550791339)) (lf 111063963566275) (lf 53332690001999)) (node (node (lf 7896026205551489900678) (lf 3383707) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827497320592) (lf 16912449553) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 113813212455107) (lf 15570862244)) (node (node (lf 8117414157133615939732) (lf 3391803) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184537) (lf 126456320278586) (lf 136902151184537) (lf 136902151184537)) (lf 132506252353743) (lf 2072813)) (node (node (lf 12148088997) (lf 3441009) (lf 12148088997) (lf 12148088997)) (lf 69823350956087) (lf 123709622493337) (lf 1024121)))) (node (node (node (node (lf 73733) (lf 8121032761) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 3383707) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 122610379350171)) (node (node (lf 1712273) (lf 70926621089889) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 14362001415) (lf 12684992677) (lf 12684992677)) (lf 56630687883331) (lf 140202833862815)) (node (node (lf 119307280490633) (lf 3211543) (lf 119307280490633) (lf 119307280490633)) (node (lf 1396149973036613654) (lf 100066832859176) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14027432139) (lf 62129454243881)) (node (node (lf 14966841503) (lf 3424585) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844155546) (lf 131954818023496) (lf 855787295844155546) (lf 855787295844155546)) (lf 990910679573102740) (lf 13503584177088541343790))) (node (node (node (lf 1630343) (lf 68726792364093) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582280) (lf 11275378728) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96718788228421268288241712) (lf 53332555767837)) (node (node (lf 99516339626131) (lf 141304224751809) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 10200743953) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 106390194929471084095537184)) (node (node (lf 120407194837147) (lf 3178789) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136297) (lf 109963242962996) (lf 66524279136297) (lf 66524279136297)) (lf 5302214727) (lf 16712081641)) (node (node (lf 123708011454623) (lf 3473751) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187757) (lf 136353804124246) (lf 106115557187757) (lf 106115557187757)) (lf 53332287348821) (lf 1974385))) (node (node (node (lf 630813) (lf 1720445434923434046) (lf 630813) (lf 630813)) (node (lf 32438747504683) (lf 14630821978) (lf 32438747504683) (lf 32438747504683)) (lf 9445602264933595545760) (lf 139103322218653)) (node (node (lf 47832447000599) (lf 3195139) (lf 47832447000599) (lf 47832447000599)) (node (lf 91882494649641645491191824) (lf 14362001425) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107668971721) (lf 9445746397716005191888)) (node (node (lf 6241394717) (lf 3211569) (lf 6241394717) (lf 6241394717)) (node (lf 106115288719513) (lf 123157516910646) (lf 106115288719513) (lf 106115288719513)) (lf 1712209) (lf 15973843114)) (node (node (lf 93469629776035) (lf 3359079) (lf 93469629776035) (lf 93469629776035)) (node (lf 9298023808194401697964) (lf 138553901154406) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332287234073) (lf 141303419347177))) (node (node (node (lf 1695889) (lf 70927023841401) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 1187975) (lf 3288703019) (lf 3288703019)) (lf 13490495683) (lf 69825498701855)) (node (node (lf 18143619768329) (lf 3178765) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447589) (lf 92369177608216) (lf 103916265447589) (lf 103916265447589)) (lf 14698520779) (lf 61029942616135)) (node (node (lf 4228128799) (lf 3277117) (lf 4228128799) (lf 4228128799)) (node (lf 9150449853405433495704) (lf 139650460008506) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132506252353737) (lf 16980484269)) (node (node (lf 30239321546787) (lf 3539313) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 136904298930377) (lf 1024053))))))
set_option maxRecDepth 524288 in
private def p2471393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2649ca33145a00742f6857f119a1fcc37386e90fea1a5c34d87830f0a023403882cb02ea118202cca591906296400281030202060c18a8059087526d650c89b480b3296407d8025003e01640d88a61102220345328a751116208c5018a0b11ee23c450e89a110be1c142658c7314a132462428596991f06c4646ca6118e717b43fc87f714aa29c4631c48b0cb2165a4f4c36703ee094a4bec8870f22208c42f894f940624de50f8a1c80b3293451e81fd00ae000402c81371262238448681b7146228ac631873500f208345324059949a28f40fe894f00b206da1ddc1f7060906de5198a2d003a1fe43fd805b14aa2904602804c80b71fec52081f706ce095a02cca3d00b2015c5188a2b18c61cd4532820d00f2242c46e893712ba25f44f481b705ba016c02c80570ff61fdc1dd87490e860e245288a690eda25ec44f856b0fa623d44ff4c638e6a29943a48a510932318c3a1899b14d223dc3c98c28929f0164518800314560abc4a78c729917281c50489f6929f1fec5208a3d129e21f44118a0b11e226846318a510e9232263fc8c0514a9320624586f6929f29343fd894f148131b6505882298cb1264383494f8fee253a4d6c9a110a327ec5054005800a214406f8a45070e29143918c86935328c40018a2b00f2084c48788e794022522428c00514b208cc21dc80714d908ce3918c6a800b31b406f8a45070e31b406f8a45045e040c08081a31466008c00f80050482254c4788a0b0ff6208c520887d0ff21fdc52a8a7118fa29341aa83d308be0c14232841103f221343c082f4800b31b406f8a45020604040d18183025e03545198a2d00ae28c4001800114560aa41198a49026e24bc49888dd11c231944868947104601e41098a030a6a23dc4dc800518fe06c452e8a6108760e8c13b808d0d2a068221dca33145a107420d808c84670aa463680df148a08cc08181010306015c5188003000228ac21d80791216243448788dd11c2239449b8c651262252441181390426280c47b8975137228746408057146206dc33985a90e0a21742a3c80f14e913d63fd8a4088772914644843b149a001447b880f140629d43fd8823110e21fc4448a4110fa1fe45348a7114c2295421ec3d30f021964428443b887210ec21e8823140623dc4ba8388800b0aa40c1805b00b2015c5188005000226b44dc8c7f027224bc49a88dd11ce24dc4ae89a9036e0b7c3c984f50a8d32265228c8790262992642c8ad109531b652c8c6d190720545224c81887210ec1c44c75891613aa4cbc8f31345253e53888ed87a6098e3bb884c846707f41578233132e081c52282630e460e1e4048a6c84c729140c18263070e040c08080d500ae28c40118021003e28ac120894d129e254c47b88ed11e226e44ef896514160bf4520880914da208c3fc87f714aa29c463a8c7700f2242c46e893718fa29340db835511120cac20a8a7498fb21f40d888a114c229a463dc65918f31e044254c77894216a42a2870698eb060c02c8003000228ac63a4997855e01640018a2b132e31e2637c9bd1412288a4cbca6501be204452c49599402265a119c183055e098c1c381030202016402b8a3100060004515823312b204e46378a4518ee296463d8c7d11ee26e463f8c7380f231cc4864c7f8d0212842d44c7d859a068c011802112c6280c17e8a41101229b4411887d087a1fdc5268a7106aa319a63dc2af00b2000c5158c79842631cc4a34c77855e016400180011456168463ac0e7123e31ce470895704c931c6317861698df037c636c20714b231ae4088a6498d31ea43f94c63804a007c6314c6787a611924acc2af00b2000c49a88e712b20992632c95d126e016402b8a31087a06dc44f82de98c7132c29c84ce84c7016402b8003000204dc131893513e22562630ca1f13bd317e296807098bb12342c9830b07a2316e1e7807098a7148c6294c598dee1bd4297878500e1315e43f885e98ab08e44ef8a1f1299314e292884a98a3108c210808c989f038c0708c18989b25bc625c9fb13c531260ba839c988f0e740cf8626988b05343134c43881a0e72620c0df063130fe1038316987b219c4264c3b8df21bcc3a381fa9873194c0384c37879a309a61ac75f0eca0a8c292807098672434618c0611203238448048db91b6001a617c5070ec530b6003806111b6284447f4c2b943e25a2614c9df0e0d309e3bf8c258efa01c2611c50518431a9c3124c1f877a0e7260ec3fd10bd306e25385018a0211da60cc20b041a305e003807911be284c4864c15921a01e2609ca1f14053046239875c981f1fe45d54c0d83d20c22605c0c90b3519de6068b8d16aa19dc5f8833f06820cb45918b070ff2302c5c14c0d981a2d8c5ed833b10461c6439087f90de62e7c2458bfa981b19dc196833b069e0d441a38b39163e2c0c3fc8b59181707dc604c0c9061119de41187190e361c9c3fc86f3175a122c5ce4547894219dc2b28546980f1c6438d87210e462e7c5988c058916300e0fb86f698032d2438d8b4a97eb2fd45f94bf9868e2d525facbf517f207dc5ffcb5517fb0d3c58f4bfb975a1c6c5d74bf997ea0cfc19d81f716452fde5fb8bb90bba2e5a5fbc5c90b9a2e6a5fac32d060a2fce5f88b55068e2ce25f8c33506762cf25f7cbef17e22e9c2e48baa97e317542e18bb897df2ec45df85bf17a9) (q (ReplayFast.packedGroup 6 0x16e52c881500b51f1e3e38caa923f2174470c93713a122ce0118021003e043c17e8105124914f6163808c895b23bc4ea405b94b204bc52288e1149a016c4038a6d095a08cc53a44ad87d20ff452487fb183e2902119c7f7046510f6444867d0d8610ee29e885c820b28644b2405b8006060c07d8021003e22cc082831318a2043c491892b11ee23cc50e8a0d00b6247a119ca710ff21fec52a8a4107a6285a02dc80714da12b453081fd146628b400e843b009a016c43f888714e229a43fc87fb14aa10f4520405b90461c64119805b147912b64448cd4887710ec4448c8c887733546464105800610ec45980d5020a201c53685db0bc2178c52a8a6114a2247c2de880714da206c2564cd18f1201c2256ca33145a00744088a651982218442f86710f1e1e442dd8a69095a12a42bf86df0dce195c32d8645037e1424038808d04d61d92663cc2b129922ce00181830042007c43e8cd30626331c087892311ee28746688a611166335602b8a31000228ac430885f0cfa19d415a8cae99a323144658cd099a7000c663843a916729d445688b319a329c4667c7f714d933360878ccb941a33264ed892a88771c0c1a0843a8e07008400f810f0e06248a663c80714da178453088c5195533163c8885e99871c643918c051479330651188ef12da0c5a65fc4870b2d32f64b48a1f1309238652c8c5111c132ee4778a06996f314452c492f942224ba65aca0714122622628c43b0b7a176c2f085e314aa29845288c631955301e245859691c3291419c80030042007c087892311ee25a465a83e911c20c5a498c19f086123861f4892711de262449188f7143a060c6038a71196e0fa45198a2d00ae28c40008a2b088211141d682a9149204dc49888e1121a01e429a8c5114ea1516430854510bd32e64518c8f14c132d649188f712d232d44068a7519130fdc18b420f90fa229c4548a6d14d2208c10787190e4e1fec51e8a511912290265ac183062a301c5388cb5196f225c21d4cb5924e23bc4c4812f08820e941d68cb3873a2922603c92b11e6283449388ef1312248c47b8a1d180e203453a87c7087532be03c8139121a284c49847c79116111442f8823059a1e3c38c87c714d21e043f64c0790fa11141548c0714ea229c12184f514d9301e43e805714620004515886110be151403c890d11c224c409c867514c222f44608a6d14d21f1c411424390fa229c4548a6d14d2208c16d87190e4e28f46448a5080070354081800301be301c1214ca987860e72121ca4d148a068c5198a2d195e298412183e9082a10442098a75011a0e1c33c8a33145a00744448861144623bc4de87f90ff61fdc2d48a55148229c424883d306aa0c1c18280c3019607e40f8801b00e2121427b8476848729141c38a4d148a32ac51987fb14820f4c1aa8ca908b60c1419588c305760a6412182f4995f29345228387195e32aa658c94f10c132be46287f90ff629545208659195b0f4c4274cab8fee29c2654c3d306aa117a653c2f108c5301e0d88a610006037c522812f180e0e1c1f487fb0fee323c5208a7114ea0fc45248ca587920e72651c48d0b3a328618186f89937312c3854c078006037c5228103020204bc1c381b114c2203c53a87f90ff61fdc4458a55148229c432c88131936299450e88f71406208c60388c118f132762468070841f008c00f82db0e5208dc1078822992723c44a94c8f946600743fc87fb0fee29545208a710cb222ac612c84f10960f641ed8c2498fb1a84282862c80072964001843a81cf12042cb400380060fa452c812f0ff21fec3fb8a55148229c40738a4d07a6285c53a8c1f14920ff46414a179466007445689e9909e2134330866312c71e3403840e794b2039c48fc80d14e9039e0c18057000228ac1f883f7026e039c4988a13123d2526330884a928f286450b400394b2000c21d4005881e307a001ca590006040c08080051905239644488518cea2182002c023003e001451e881114ca1c8c11e894d0e0723dc4b48316841f21444a94005825e20444068a6514ea068c18b896912da23dc4778a031446001438c871b0e4229a45288c8f149a0bc46498a61111221843fc87f70ce219d452a8a7114ba193c31341b7911629d202cc2f108c900163fd882314821fe43fb8a5514e207dc63e8a4d07a60d9c182400383060354002805901be06dc5228a3d03fa015c001800114560acc107894711c224c409b83e9101e0cac53a835d07e229320dbc05901be29141c380d503060404081800500b2037c0db8719148a28f40fe81a31026203c5328a750e021c0c38d872114d229444a48a4d06ba0bc419589e90812290452488e5074a0ebc23288c314e125260d8888b14c2217c2bf8a2311de26f43fc87f70b52295453886710be6196446086de836f29140db838691cb015c51880230042000c0008a2b05fa258c47b897513720e24157820f128e252447088e51262243c09c8c7f00f106de64e81b6993f0f245384c9d948a28f40fe83e90ff629041ab832a836f29140db8a3c993706c44458a6110c219c43418a5d190f191431341b7990e28cc00e87fb14820d5c0fb8309101e0c1453a817112fa29a43a18c5880b3016452c8005036e10ea64cc37505e209620dbca3d102206dc5324c978f021fd20dbc71903fa03ec3908a51191e06dc5264c9587aa) (ReplayFast.packedGroup 6 0x34de061830a81e3026c04c832d06760d445668ac101e217ac0954cf5915233d269ac37d01920dfa699c09f013a1fcc42187ee8e6f027c04e88bb0e6e1fca698c815159934be3c8885c9a5b1cc43de4d2b83621afa694c2070e11349e2e98d258ad61aea684cd091a32348e4038af49a43223c1fb8cc1080d347e511896d941225b268eca231a3728244f04d198ff22b7268bc7770eb934563c7875c9a270f4c2304d11813a026c196833b18ce2b52684cadd00fe01ec6848add100633da687c9c11a1b276c4b841218242045c0584d0b81360264196835102562b0220ac09d01360cb41a084149093212423044ad895a281a684c6af0d621924683c7fd15f134161038d0385b608fa680c80115b933fe04d809900f629fc07a80f906b204b267ec20f140533ee06f85aa99f31fec57a4cf78ff22bd267ac09f013a1e8c679c7710fe133c616d87ce99df2024566443d912210f2676c64f0c49237604e8099065a0d0446e4ce980ce018c6744ceb8c92213a674c5910ccd21461f8885099cf22a4426498d9152212a47ac8f51319339633c885c99c715ac3e64ce1914a15ac3e94cdf813a026410e825099bb1e3c3844cdb81be33661f5831899af081c3854cd5821a25a64b48a1f1245237e50988de99a706bc619cc3300f133461458285088d333e06f831a998732bc2624c29943e30a265cc1a907ea111264fc36f04b5325604e809b068e0cd420a8ad4991f06c43614c8d874e1102634c09f013a22a463448ff91fe018246ec259043a2b3246dc8dd11b51056566841508c50f862728ad887bf0f8403583de9293230c6418c390f0e2522641c84f109a198c6554c3987ae3252612c52b0a4e1bca4b1c9630cba1e2c425496392c6212c426865f192929a66298508948b14b424745ef8136027c5708ae90bde1b9a1eac3d50f161e345224a4d95e2223457e478987aa1e243c38a45942a01c41eb884e87ab212c42683d5142928f65e185e91769285632a8c3893530f4c18349a18d2e1b7a4c0c16f0a6233424bac2f108b9254e3fa82bf0fd524ae150807091ef27ec4d048f387fa015a478c29f00e123be47b89b90b511bfe49b8a148a8f23dc4ef870a89eb1bcc4218596887b19e4203c3f710c10e1e33c8057070b31bc2d44233941226f2107ca1f137100061198a6d070a08cc536800109e906de03c8407122227c44c0400180020e1c119820f01be03740db8a4d148a29b4519801d06aa1fe43fb8a5514e20f4c1838305019607e4038878b0cc2214a0dbca6d09ea29144098a65101e29d453687f90fee29545388547087a06dc51e8a0306ae07dc47b830512ea0e941e48a4907e20e2a29dc1f70e861bd221eca33003a10f45308659184a230429d872914d110f64458021003e06c433c810f1246249c494892b11ee23bc47888f3137228744ea8953141a16a402b885d087a208c1fc8c9f0dfe26a2639c78907b22132635c49b0e0d083e1198a6d0ff629641078c828e0707dc3a187018ede1bd20dbc823191a06da29dc3510046008400f887d1046282c50688f111e6254c4958241021e0b6c0d88a691182298221dc53b0875083e520823314da0e1c519801d041e1c0452687f90fee295453883d313d101661b380588e032964519880d14ea1fe43fb8a5514e21c040d181b114c231cc2f286590dc61ba42cb884b0d2e12343c085828e03222c1a08021003e043c380892d104623d4507420f846629b41a08a4114b20e1c43e820f149a1c0c53888ad118629d4534881114ca1e4438d882312fa280c18a88f713be1c22381c233199d090e1de8304841f08cc536834114b20e1c6678a71041e06c45308c8f118231cc53a8a6914a20fdc393897d18d5083e43e823314da0d041c38021003e043c493892b11de23cc4c48a0d10461c0453a820f04860c542224701803e0084087892311ee28741fb870310be1c046354cb7939e23ae03c88eb122922ce43184450f921b0a119c8b304650ebe1d7838a996715ac3614caf93be287c4cd4c518f3621721c3c387196d25563c1807092a3283c11e87c791ea2552387c76f0fdd08ce4038a5880b71e44387400394122542000c0030306035402d80df148a0e1c6288a6d000208cc1c2c35306960d4451e8a41149a0cb43e3423387d2008400f810f125223c44a98233149a32bc51e84f50046007c1aa832b102607f45328723047908ce00f8021021e24ac4798a0d070a29041198a3d1026203c5328a750e46222c4114c9f8046007c11e87190e5a1ca45288a690fee1fe45388a550f02285e24586f284670d5c4078a7507e20eec52487f7193d00060008a4d142e000452682330042007c087892b11e628346578a3d09ea204c4078a6514ea1c8c411897d10fe29a453883d30f022132657c4f506ba1f1a655c78719a108ce1198a17865a0d4c1a58a3d14821f1e1dd83d31955151e3908cc314a108ce43e8021003e043c49188f7143a08cc3fb8a7514e221844628a168003008400f8351021e248c493892b11ee23bc4798a1d1312283400087c70a8d323665c8822800321f4000854698a3016c459c0df101229121c2c3e9025e0d1445983a5070a32ca518c49b0f221c1a515c49b0e15285e33c8a6092cb126c2d440018002111202bc67910c1000602b8a31000228ac430885f0d121a0c1568cae870f037c52285d1070d))) (q (q (ReplayFast.packedGroup 6 0x15ac26246d580fa019451b807f00ce1ddc3af875d0a120064239827b0de630ec1e488251099130e03e807f0daa130c57a88031a2720143de44c38eee1b54578878f15ca344c57684c315fa3464443862f0cb22ba433a885d143a287c4e88d3915b236263998a168987344c2614c6998d2026c04f8d8115d22b84339883710461fec67f8ac89a271b5420a8d09013e026c03e806300fe019c37e87bd1a26199c6c0c8ab0dcd344e03f86d500fa1bf43de8af1082a2b94317865915d2344c6c08ad9101a2b84339849b1b0f34e46c2cd3b0b51360e0fb8d5a9b03019451b848b0de61be43a48d8103f6166c1818c3c9b0301fc033801903b614243b14d138b92344a36ac78f082a2b94684809f0136018c033862f0f021e8c3d08afd15da35ac57a8d7d15d2199c36a85dd15b235fe3a08a169afb23043734d6b8f02027c04e88bb122b1cfc3fa46d58cea29ec04e8099011e222442e8a23144228745048a19143e278450389c513a21aec35f86d510460cb438487070c2e18640fe853908da14340bd84f31356260c48a8079040a2b143a182588dab1c6439086f30bdf122c56c44159a12105435986d51ad617bc21b8af49af707dc39a86f69aef0fc442f4d6b9ad62bd40338063082a17d4336860315822b7436a85bd15ca20045648c6715aa35dc6bcc80315f935de3418d759ade33ba6b9c791093635c61c2885c9adf037c19c8cfb07ee35b6687831898cf027404d836b18cd35ae21b84149a230c646278316992b0cb464a8d111591243e48780789a2f1e8c43d4cf5893616b2674c72f0de516e606a8122886f1fdc3fc8af90cb22b7220ac5bd15ca026c04c806300ce2ba4333866b19d216e420a81230bd617ec2fe832d15c22b6457a8673086e2bf4634883710461fec4518c1395920da456a48379406287c4dc85a90936130e4058aec886f17f457a85eb15c219cc2fd8ad901f616f431784371112130c5788727095a34e2261c8890c5e16f433984c300ae061c42e82b70f1e29ec0478d330e32208c5028a031432287c4e289b90c2e18642d4853f014e01e4488883713e2230c4908ad5080e0392261ca23143a282450f89bd140e27442d4882309861aea41bc8890b7a027c04e88370e32208c5038a09144621743c78cf2906f027c04e8c968e6f28746098822882b2ba42de862f1582105457a85f90bd22b645708673100633d439b88bb0b7a027c04e8aed093616a44e089db144e33cc45d8afd013e027404d878f10ba21943b8889107d21fd456a883708c51cde3d0873699eb19cc5788a4d0ad61aec4ea8a09137a33ec677490d893621262d489bf087727ec4f18706882b2ba421d8afd082a228c44f8ad515e21fec56483d30f8b1e04673441588762bf4560858f15d216f404e809b0c5e24345788cf51092179c57086730f8a1fec5048ac913aa1afc0d88ad5115a10541e9882308ca1ca41b38ac499eb16f467a490d8876243457e4cf599ea344e4068ae099eb280c50f89b90ce633ec4078acc921b22a404f809d10921d0464b484990322034306443b9582163c57485bd0c5e19d4444843b0bce2b644248a09140e1fec5648cf513b2276c513890c99eb027404d8d390d7e2bc40d88ad511860f4c2328059065a2b144d3c72d1045243644486750ff62b24317885d10c21e3c1f4890d13a628644e2861709da345a486c09d013634e435f8af103622b544618d129093222404f809d013618bc4ea8a231a721afc42e886115e206c43c783e915aa230c424443b95d2222433a8819158216f4570860d0f8a28244ea8a2308751f1604f8099137a281c2d4849109ca1c6441183530e922b1221dc88900ae19d442e82b714f6023c35f86bb034e10ec03c890d1426269c3e28a051406286450f89c51372185c2d4850d08da13ca3e2c8890d7e06c456a86bb00ae0fa442e809d01361fec6b58ac9159a0f4c1a084611046230c3e28af08b7316f403d8a7f0c5e035467a8afd0cea10dc56085b915c203dc40485ab15ea26e44e08a1f13b627445138d6a886f19d42de8a7b011e18bc07d85eb0bf617f45708ad915ea22242d589bb1372270450c8a1f13b627144e88a03144e186469c86bf0d76015c42e8af102b205ec21d878f056e34cc03c87191222208c4f88437127606ca6b5c09d0136222402b86bf0ff60fa40d88ac915aa0f4c1aa845a9ad3222404e809b11862bc43938d3913aa276450489db140e289c4118861065a0fa422d484990921fc26b3c8e10d7d35961fe88611a3e0c6267ac62f0b7233d26b1c1b111461afc256c4ad104523761a988dd158931a638c87210e4e2bb46348af099eb203c570867301aa16f403d8a7f01ee17ec2fe85ab15b22bd44dc8a1f13a234e467a8af09ac3118c56a4d5f93b627626aec4e315b1356e3fd8ac89ab322c469f4d5784f20e8a69ecd3d1aab026c04c83710bfa35026a9c1b119f6354669d86be9a17200c57a4cff86760d446858acd158203ac0648cfe9a9f21cc3ae4d3b841e2742684cd0915f234fc4018d4e9a1334ec684807f00f6193c32c86aa9a9f34ec684807f00f61abc32286b09a9b201c69f4d4b9a3a1c3269dcd3b1a4535263e68d47943a287c4fa4d458f7a1d7269dc80d1a76350e3fb8af89a8303240964d3f8fee2bd269ec7ff159134ee684807f00f6193c32c86ac9a73227c2b585dd0d75) (ReplayFast.packedGroup 6 0x2132706c2710735242e48580789c1713e43ae4e098a5a1be2703c7f71765381626684cf08d211ea701c2b7056a0c5a700c67f10c137fe13882a4920f01844e689069bfb1a0c2d44dfb8c6a2ea26fcc479098927e64fc89fb13ad267e3c888051759257e06f83330636343c2d749019412267c26648df91be001a16ec2dd00c224044af4df785560aa418b4df584ee0e6a4caca13132937ce3a88605107137c60ee839a9bdf1d9c37a4ded99ca351c3e74deb809218140954de981be2c2a6f3cc6f19f537963ff8bb29bc70a4c1cd4de184161c226efc2790735377623f86f29bb70ef422f4dd9900e2e9a6ebc18d02c6072a6eac50308ed374e466857f0fe537460fb82429b9f12243794dcd87460e6c0b38c349b971d9c3e949558f0a25526e4c3fd0715371e60e885f1b8b0fc45aa4d6d8c4e1894151816718a601c2216c0df1ada3702215c42d010e10aa6e1c68b10c135266a48c1c9b83037c2e785ac9b7f10ec42f4dbd85b60fc421f4dbb896a152c2ac87ee9b73198c33080709b6f197432f80709b6b01b403783dc9b5f0c241828171019d367e29585809b0b0cdc634c3eb062d31360f586f487c3081c1f087068a7b00f429e4a4d805200b42cd4a1d8e7e1bea4ecc5e90b3126f655a808c9373200c490c80d177d242e508890a81cb01e4072891113e224824dbcd7d0b5103f607e89d91a1a10544dc864f15ba192457485bf100a2bb42d0809f013229fc03f862f1b5e2b6424d880315fa367c33c8d8487c3313418b40fd900618bc6868805137210543248ae90c9e2b744ec8af10b7e01f451b807f00ce2bf452687bd0cf231a442188311b6a288c50e83e11412287c23c8c11091e26dc4de89d10b1a18142d586bf01fa2b026dac80515da27645788791082a26e43248ae919ca3432634c80515da27645788afd0f2210544dc864915d2343433c807f00fa1ef4526864f15ba200442e8ac914421ddc6338a19109a1d7c56a8977074a0f2412e8ad107e20e224eccd6b1373105457c8da70c8a2ba44dc88831af126e64dc8af1082a369c3228ae91a1a18bc63485bd0bfa2b0439f880315fa19e46da88c915aa06c435f89d913b6289c2038cee9b6b027c04e8db098d335e44dc8af10c5e105468688051b4e1914574873f15da16846da8ad90936171c04f809d0136026433c876f0fea1fbc464878f15aa33945118a1d0de6282450f8595137a27442d786bf01aa06c46344db58e9635d24f1c2db0fa526e64028aed1b6634344028da713c62be420a864515d22bb431789b89abb2bb438c871d1aea2b624efc09f0132124424d8d5c937322643ff8ac91372355456c8ac10b8e15ac24d871d13be1c1a4f1c80515da369c2fc8ad90e3a343424d84150c8a2ba42b585fd158216f457c88990c5e277c38e849b1b661c1a4efc9df13c6287c4fd89d1133626fc26685ad01fe1b126d9c7911af136c63b787f49b5f1d1427584e908fe12f21f0c09f0132288c50e8a09143e26f44e885a91a4a12441f0470f813e02743d0870e9b5b17e44dc4da9882a19246d44d9f95e22bf452686791a4d34365708d9f1a45249e5048926887710ec51249a39a1a268a6d5c7fd15b936a63228da79a0e2b726d2ca09133d368e574864515b925ce4c789729b43193c6a149ad935a13126cfcd991a8536763c7875e9b370dcc22d4d99882a193c68c4d818b2a04926becc4b137d35d604f809914fe01fc27484eb08fa12f26b4c94f10b935866c9898a9ab3201c5704d258b8e34926a6cac118122b22699c5090eb931a60928ac0898732ec411441589862be46a68414940f1e3c42f48378bc6208a20acd09013e105404d806300ce130c33586e715f220dc4f0cd5915f920de5728ae11a12027c20a809b00c6019c261866b0dce2be433686830fee1ffc57a8ac91196355456a8ac1106e2b644dcc74518e920de2e78d748dab1c643938c7515b1130e20a8ae51a12027c04d84c30daa2bd441b887d13c22bc46998d7d0e5e1d043a188a911861c645748aed15b22b1457e8ad50bba19d41a78823140e280c5048a1f144626e44308cf312ca2b824f0c6d515ea10dc6348ad91ac22bf436a8af5082a2b9403180670c5e2ba43338c750e321ccc4f08aec9ac320dc43e86d515ea10545728d09013e026c04c806300ce36044568ae90cce2b542458c7509c61c643a48491158a0d3c4068ae10ce617242d48c9599fa208a634c6d515ea20dc43e841515ca342404f809b00c6019c64a8d81115a2ba43338ad50bba20346344c958daa2bd43df8837108e2b943178c95086e2ba2679c3f71a61325657e8af50d66177433a8d6911ad20de36a8af5098610545728d09013e026c03180670c5e1b9c3338cf315e2325463a8ad90e4e20dc56287fb0eee1bd40fb8ac898eb027c04c8c7499e7027c04e8cf2992b1c6464a8aed0e661cd456c8ac5106f027c04d86e715d2177444f809d106e2bf433a8d3913aa276450489db140e289c4118861065a0d3c1f48d60992b027c04d86e715d2227c41b8afd13c31e444f04837813e026c3738ae9013220344078ae1159a19cc2e48c951046280c41b8a1f15b226e424584e3092216a24f0c89f013e026433a885d144628745048a1f13c2274469c8ad90916138c24887068dab130c36a4d97944a36563e88d9393f627e26c8c71d1b1f171c6c6c49b1b17)) (q (ReplayFast.packedGroup 6 0x81c6904919923228a2756cbd10f222f4a755c7770df13aa63c88c1c9d4f1cc45c54ea58ad6177c35d44a388d2128a751caeb155630ca750c2050402305a74fc6331d3b159c35d4e9b8dee1bcc15081fa9d3330942c04e9785b610fa109c241047e074c1094e9585b629ca534c77714d236e44254a698f1a213414f82950df21d7c3b184850aaa29a2749c8ef14053a466af86ba9d1f05d43334e8d9d1a2eac2e08b9a9d1b16fc2e38b949d1731bc42e4e8991ea28a2743c3fd187d24ae37b86f315521e2c4954e8585b60d0c21f4e8386ee20e2740c3fd063139fe510885c9cfb121423b4e7b85a21f4273cca6f15ea39c2616c135185939de2b584cc9ceb025c04986c29ce339c43318661184e30e44264ae595ca004c0078011131d39ce16d8a529ce3212c42783d7184d39be0d988e9127539b65a28673168539ae735834f068e2c72735cb2306922cf2734ce69067e0d2459c4e69963a0cd458f4e679cce39a45e28683177139a633a8679176d399e5ec8bc30ce62f3a732c26b0ec1398e5ea8635179539862a6855709d1397e1f583ad087d397613c8dcc9cb715a42b28c329cb3135c26d87ee9caf032c1e883069cab037c2d74e539ca62c7c1a98b029ca70d0419f8afe9ca30d4c02182409c9f2f6431a8bce9c9b064c0e54e4b92aa01c424686f89c930b1416481de9c8f09e44aa875e9c8b25543ae4e438116154c3b28a7d04f539060ce80f69c7f15342c34e3d83621b0271bcdc51c6d38ee1f883fd16a937164308e351b8938e603f807b0d5d38de5b5840716a538d61fe88609c5f156c3de8df3810e1aba6f6c02b00520c22699c08501021aba654c7d90fbe1d7255ecd0f06352a7654e8ab9957217742f18b1095732e6c2f08b08953b2f5458b85df17412a5654e8a94809f02640274ab5956a2c7c19c8afe956b0d3419b8b0295630054160827b00ca003a54eca9d177217445884aad955219ac2cb4aa98b3605cc2cb4a8b9a1219345454aa585ea0a74550c2910ebd2a762e485e116192a6650085c914592a565ea8bbf0b962c5a548cb47168617245a64a8f8df2297e0ed8a5e86cb2c041b28b38951718743288a7d00e12a1e1f58337087d2a0e2428a7f8a0e11da53ec75d052e1d92539c1b1069a111a52fc29303f5294e1f58337040e0c5c51bccbd087d28d6608848d1a6527e64fc87d292c723144b1497d8e3625f2517c88319c9006e535801a945b296c5164a1f94ae287a50cca4f1431284e5238a12942329cc5084a0194c628024fdca6f13f527c653b89f093b7294c4ed49cd948627324e4ca3b1391271653389c4938328fc4e04991949626424c7ca5f131d260e2048ca892f728dc4c14977946a25ea01cc027007100be517802e803b00744bb408d857238ba027c027009d012e013804a809b009c02640478122011a022c0910089011e0188046808b00c4022401380260232008c0110119003e007808c80372ac400d4a2d9542006a50fca9d0035286654a801a94272a3c00d4a119572006a500caa9003527ee55a801a93e32af400d49db9532006a4e6ca8b00352726541801a938b2ab400d49c1950e006a4c8ca910035263e552801a930729fc00d497b94fa006a041c08300350206040801a807f00fc00d403d807a006a01cc039003500be017801a92ef28b400d4085810a006a01dc03b003501864c18060800f260c0034079939a01e2482c9f1120923a64f888e891c7280447149439402250a47eca0111f9255e50989569283284c4a0491d942624724a2ca11128902a650c80a8927b28644e2492d943225da0ebca1f03ad242650f89089233263c4bd4917931e24b2489c9db139124464ed89c088df27ec4c8846e83af24f40eb40a9923202a2484c917015101e64898078920b244403c406192120182481c90300c123a64828060800f23a400348e391c6001a6f5c8831bd931760168c5c989f00cc6274c19806a3062607cc0f17a9260604d89809b7700fc6dd478991861e2267fc0f119fd12961bc8df285bf0de46f541e5812a0b7a0d9c093036506d604981b4816f008405b4023804607920f1c02303c5084601a8210842700d410944a3806e129223dc03709450096012847a8adb025c2b64047803e011a022c01f008915c604b85708adf025c2b74e3386d6090a717c09d1c5d37461b38dd098cf22fc6334d9f813e367a387c72f0e1d29160168a448b0f027c2c344bd807e12f225ac03f096912e601f84b8897700fc25d44b7807e12da027c039009d162604f85888b03027c2c04585813e16122c1c09f0b05033601480cc81a300a406840cf8052033a069c02901a50bd604e82f485e7027417942f9813a0be20e4c09b0391073e04d81ce809700e4025404d807201320e5c09b039503ce01d80f281eb00ec07a40f7807603da115c03d0455089601e822481f300ec07c448f805a123a17bc09d05ed073604d81cc845300f4114422d807a08b2113c03d044d07ee01581fa9baf026c6eb4e318ba233ea717c29105ed38b63bc86f49c5706c41a284409c5305d4337806f07cd389e28286249c4b0f0c6754e238fda153c3fa4e218a0a1ed43ae4e1f8a0a157270ec3331881386e024812c94131d6431549679412259a70cc16308bd385e33c895e9c2b122437d4e138ef21d7429086f29c2306641ce4981909a26044274e0f984e) (ReplayFast.packedGroup 6 0xfa4097839c92ff23a44bf4975918625d24e6c00d001600247f48a11139a3f5a525c009001a002c50f85f71ea12736004800b001a3fa45088ff714ee291c7f589cd2006298c80283331496401e5168801143e17a452650058012002c0068fe914223fac4e68a3b200a3ece2fe8fba9497292c1fe86791f654016014802700120ddc403812d025206ec07c5003801600240068feb139a4006400800d0016002450f85f51ea13fa6006800b00123fec006800b00123fa480044498612112418550018fee27ea7ffc97306353ff67e289cc9faf3f5c4fd4fb38b963eca7ebc00b001200347f58fd69ff71ffc4e64ff981c616aa7fbcff5148600340058009100627ec006800b00123fac7e94ff5801a002c00488031fc13fce38c802d00561bda7f8c6a90c493fbe24d8dc09fd300a40158fe89fdb3d445084feb805200ac1e9830a9fd30dac1844fe7877a0e6a700c4011c013f963398d249fc711140ae843e9fc31fec4fd4fdf915a21327eecfd313f535c63448d709fb719cc7d74fd9843610441954fd78ff627327eac7f914ad3f4e3fb8a109fa31fe44fd4fcf8806380c42f4fcd84ee1d7a7e5c19f03320e7a7e4c2db150d3f1e3fe8a569f8b1ffc5084fc38b8a35ba7e0c12d0252063c0e64fbf92ca34ec6934fbd91c23492789c4e71e2613aa7ddc80114ad3ee63fe8a109f6f068c35f4fb58aa618aa7d9c0df063225c44888cfa9e673ccc2204fb1912219e471b4faf914a34927d6c5e50b313eae3bd877900e13ea61b88fa781920c1a7d2c5ad1f4735f43854439840e037c24d8725008637044df89c31926245c4b9823f021a10e418e4fa18e9613aa62fc49f0942305a4f4c3d907b601c24d1c84d10960f641ed8c5e925720144048807178620a4196892b1f22268c58d837906ee2e4c4f48f9d90022ed2478c84d10961bd40ba88f093d32f845b48b37040e2bf453b8f9d174a126c392870b13ce25cc4f4831693473e44495880517c220245b48807178620a41968afd14ee268c5c988011f3a2ed45d2849b085a27a61f58b7f13d23e7e1e583cd1b7201c4297884a934724ac4d18ba51f3b20042458bb49f37051431549a3900e2f0c4028be1093624ac23c880916d20cb41bb837516362cdc06f85cf040e1c94021831b1346132a7ccc57f09d13e5e23884bc9f2b15fc374492b9f2220b4417892a9f2705a41d0492b95fa29dc400892b17693e463ff8bec9f1f0e741d1829507cd3e361ce829507453e2e1d68e729f1307dc37a4f8785b61ca43e843b7876e06ac2234f85832607227c1c1f70ef61de4182830902e201c27c0cae90022003c5004543806e30c42a140f3832a03ca2a1c543031630527bfc31905660c6a249c4930b5932762cc859b02ea327262dce5718b53df63a48f7b8092139a7bcc6ed0dde14ca7bbc4871e513dd60088013007526862bb89a09ee7178c2e78bbe9ee312346744f6f812e02442678ad69edb15f43744f6b815603327b4c2ef0fe13d9e32c864517993d962e185aa9ae31e5c24b8d709ec7043448b89c29ec3071c3714f5f85460f727aec6450b3132de65b868c9eb71b8c374854d0b053d6668d8c6a9eaf364c3e64f55812e02543e84f5387fe1e6442f4d0982d61ba24b1cd0912c53d46014802d14ae19642cf4d098136027c68486e89e9f19642cc4f4d805600b475549638136027c37343d784c60f5c4b14f4b9d1221827a4c34906862e3a2f6c5ed18c53d1e2f98f458c8a301a777c34d1ddd128e2ef84a29e870ab415a823e9e8308fc11e828503c93cfe6cb885e9e7b0d340d884449e770ff44be4f3984021c2279bc91d016d3cd677c859c94f30fc453c4f3391ea2772798cf1d0989382670486f90dea1f643a08c11091d3cbe24985a89e5b0e947794f2b89163ca62f385969e4f17ac2cc42ab855608fa792c64f0b313c8e3178ef29df73bec0da4f218dea1be43a2848e88771e6c24c843b18a13c7e245859a9cb7025c72d4f1d841e266a78dc80510122d8278cc75d1086189278bc3f11d0b0e9c7424f1587e22182789c54b0b093c462fc8c069e1f276477c86269dfb3bf43124f0d8ede1bca785c6f91e13297c3b14f078e5e1e0437a4f018c6e3c02782c3f1074e38aa781c5c702bf15ac692815f0d853c0609886189dff010c2654efd833218aa0d9c1b31df7241449d45178d86145c35f4ef982ca02b40664ef787163bd649689868947010c26684a3099d39de01b80311cee2a5a779c77710a539ee3cc8e7a9de310041ff8c149ddf0fc46fd4eed8e321cb450b8b3e9dd7147c2c04dfb875a29e60d8844093572b24007801300222732279c63d1bf5001e27989ab00c229e40034ee98306029c09c4ee7830e05fc08642b185620992772c01113813b8e00889fa9d3b24b41c546418c823a72770c2ef08c53b7e17787f4927324e460a81b31dbb158436140218bd217f458640018042007c000810a9db713fc2c04ed989161bea76bcc0715ad3b5605385aa9da71a241c28c509da32d2c3c88b489d9f213c426878d14293b3633c85aa9d97077413d4ec997260fac5b44ec7812202541204ec58f222e2a753cea70e7e1e445c64ec384de1d7a760c19308c100f6009800f00793afe3b787529d7b1dbc75b4ebb8ef61be275cc043099d3ade39786f49adb213c6b6884a9d6b193c759c77710953ac648c838a9d5f)))) (q (q (ReplayFast.packedGroup 6 0x284a81cc8c305e21fd281bc6451f5940d68198b9111162fb2819c87f112e2e4a818cb9116fa31a45b3502f8afe23343744fb59f6a189a4e4cac10022004c00789c88c770cbc18b45698ad218ec6f6463f835e18fc35f502d82e20332815cb1d16922ce45a58b3d16762d1c814c2db114a294a813cc3f1775409626d8a4493470b6461940098012268a7cfc0091f3d316e0048c5a93d300244f44f7580123dd27d5c0091f55383e0048e0e9ce300247384f8380123e0a478c00911e132760048c9c9adb00246b64ecf80123b3a01ec0090079392e0048e4a94d300245344e478012391a72ec0091cb9020e00480829a6700246994e4580123912545c0091515020600480808077002401d40858012021201fc009007d260600489809b7300246dc4db7801236da6e6c0091b99255600489549b5f00246d74c838012320a655c00919552526004894887ab00241ea4c39801230e23c4c0090f1128560048a1498b3002462c4c3b801230ea038c00900e130d60048c34984f00246134c37801230da811c17502d20e7a80ec68310b9406e2fd8124a00314842844ff585360bda7f9c167029d3fae14a87629e9b1964476c8c11095090e00488ed117e0f4c04182430eee3d347ea8fea9fdb05cc33385950b22138a7f5c00910a627ec04287630a463fac2844fd5852609ea7a6c8ed117e27ec1e9877710a63d341868fd3001225ec6dc85951d75090e7a688ed117e27ec1e98243060e3bcc004808112f605cc7f5815107420a4c7ea4feb8c9e3f4a7a6c8ed118a280445689f1117e27ec43e8fe900360f4c196836706d20d5422889c11392284c39485e11046280c49b8f4d13223bcc0048ca510fa02044bd8feb02d205441cd8a1505260c2a7a6c3fd11e625f47a68a2c9fd700240408173019e193c4c781510cea329471a89909fd3230c4764fe182d205427eacdb91fa71fe450f4fc78cf216fc6b74fb382e60c1a7a6c81113890f5e00483d69bdb19e435d4c519156212a537c7a10e2d0f5e46283d694d7037c0844a638e9a20e2527c7b71f9903d60ca80f4949b1f5c3724a4b8ce616a2523c0dd0d0a16aa344c68918a1290e13d875e8fcb117c22d87e5119d28fe166843e943b1a0c2d549cd8aee1faa016c68310c100ae33985aa80531894013c55b0eb900360bf818110c1002e11382c9203500267a6800b001200340168a6f1ffa009c014802b06b60c22016c00d001600247a68fd2804f009c535802d1fd628fa016c00d0012002c01689c5149a291c6f689fb143a16f45258ff3139a208c5018a3b985630fa016c02714d600b4015872f0ded2736006800b001237b44fd802714d62734527802d0056225c50887810df1009e50e85bd1496003400580091bda27ec4e68a4f11423fcc4118a3b14c6291c0138a43149a280c6158319005200ac184830b074a283c47a843f05b628fc1b689c901be28b42f28fd49477003400580091bda27ec4e68a4f1142293450e85bd1496009c521802900563fcc184830b10460e9450788f5087e110416d81b1147e0db451d4a4d801a002c0048ded13f627345278a47004e290c1f58991149a3f4a6f6ca1d004e290c014802b14ef20bc1844a5b8c9231e252bca2301be25b418e4a4d805200ac1e4830a943b009c52189cd149e291c014800d001600240158a1d07d6264418583c9142229347e34a1d9496287400680090016296c53789cd149e295c00d888f2001295e52d8a5714dd299e2e28cfa94b7292c50e89cd149e228c52d4a4b804e290c1968dec943b009c52189cd149e00a4006800b001200ac525896d1312299c537830906160dbc1d289c1087e0b6c50e8a6a94af00b4015873f0ded28760068009001600ac0168a4d14ae1ff450887811439292e006800b0012292c4fd8a67801a002c00487f9149a287a525ca47062e009c5258a4294b7298c006800b00121fdc3fc8fec949700a4006800b001200ac184836f1382081c4028a66804f27345278a471496298c7fa8a7711220fdc7d98fe114b628a447a802694b7291c80e8a5b139a293c7fa8a77149610f45314fe1a03a296c5258a631fea29dc4e68a4f2046291a7d9c00d001600247f08fe91f6628ea811c96d144610f280cc2db00d315ac3e84027948e292c7f48a3b139a293c19780690052009c18c80d5203204927e2c0d51f894086142843ea033068c0e68191031a27345278a47065e00340058009088232341d29018a03f17ac2cd501d9fd228ec006800b0012200450f85eb1499406e160875ea0330e744c8501784ee10841d15015865e0fd407183189f7732d422044978d12125c2d44a4b94963eea7e2c1a30249323619783eb1919292e7f48a3b001a002c004858b14963f12804c129025a063c07c500790c2151465b4ffb84ee0e8a7f4c00d001600247f08009001600347e2800d0016002480389cd149e3fec5318a47001a002c00485cb1002287c7f4898f0ce635bc800c80314ed3fee004800b001a40047e249cd939a0024005800d1ff628448048a6f20270f0c45f82629ff7002c004800d005627348048a6f1c663fea808c10b12d20c6a807c207201b126c4af500b91921d2c41c5009939a00a401587fb14860ef41855005880a0c640c48860a00710147fbc0db06313fae3b7802d00561d0c37d4fe9805a00a47ebc64f0b393d4633a88610c32) (q (ReplayFast.packedGroup 6 0x126c2a18af10ad6240428d49df9ffe279a2a1c73f013e02744138db08567026c5748dad15b22b1469e8ac10bbe0acc4028aed0a862bc439f8803100e20e457e8ae110fa2324404867909362b54566840718de39522a1c09b15d236b456c8d3d1582177c02180fd0ad6146c6d28eb9099a11e44ef904b15c1146e04d8ae90ad622644fb8db30f990ace416832d01362ba46d68ad9158a34f456085df0086023c51990a315e222642b590a515aa06c416d89e313ee27f44ff80031b4a357c47a823f04823ae426686c50d86111c22283b705660a2c28d8542a14b01fc03e807b06d631d2851c09f013a200c8518ad5119236c2851cafd01362ba41968ac51b5a2b64560804303621ffc564835b159a27644918937087a35624ecc09b15d236b456c85df01fa043c08680b301be276457050a191923a0a4bfc3c910a50ee64bf83b8a13f17ec2cc509d8192167284dc2790ebd368e04d8ae90b7a17546d1906f15b942660578626a12f0d3c4115093915a32b246ec49101362ba403e807b00fe2b8425e85a908ea2372846c93d0c2d422603186269f430f4c57c4cc78636331c11e4edd802e0332766cfa11f2e13a26d4c67d1db923ee47d8046996316fc766497b92da3222031c07b00c625ec00a8279029d25ee03e806512f6053413d49e1912219d4203496388ea12da459c3f71122270c11988f513aa288c459409b99622b7404d8ad9212636b457a44159eb2288a04dc963082a2be404d89e09abb17dc6a0409b813636a404f8cb115ba424c57a85f50dc219c44b188c715e24234844909715c22174511880515da35747ac5097a126348a84acac11aaa31d2846d08d12c6231c57a9093882a350a848c68312c94236846843512c6105457c89e115e2258c20a88570f222344847c80515d942364b1841515f22b544658d3ea1171ef43af496399622b7420a896315f142266588add082a2be443e896392c617d469f50878e522b12842c33b0639268e16989a2a0ff20242184cdf83e20c2a658c4151a0d17b60f0823c882b337c46088bd15ea22ac43e809b082a027c2f686710dc232c483f8ae09963337c45e8af510fa22ac46085ed15fa01f403d807f0d0632c457250838a0e189266fc77719bd420640089aa99bf10544254cb18136105404f85ed0ce21b842de88c515aa2bf457887f915ba17dc31385e5158204bc8408a05140624b449b8c2b0eee3bcc1d28cb10f1e216c3af825d072e0e345684cb195820d445708afd00fa01fc6bb8ad1072e1d7c3de8813159a1b561fb8c408bdb231456a8afd082a01f403d807f0bda0fc45688ef30792304a20ac649082917b657e88c515aa2bc404e809900fa019403f86d5158221845118cbb0bda0cb419d834f068e2b345628ac903ee337c18282510f7a21141e48ecb0ebd17b62f68ae1086e16f430088230e4e2b622f6ccb115b217b468c4cb18be21c9c41185d90ff62b7456480c91e9d1b564628ad506a232c4570907f10c2288c65d87f915ba1b542f6883715b132c64628ad5086e1744658908186a21fe44118add0e4e17cc56c507f8bca346283ec289087d41ee455884ea0f3193c20a5077829a0e826d1c4151a1a17242e18da2a0d7173448648dd8ce219cc46e4d75989628945174cff8e3a338a46ec62515c917be0a6862a886f17bc57684370b86173456e88dd15b131d63ff89aa91bb1ccc63a44378bde10dc46e4c138ff626aa46ecaed10262b3221bc5ef15da35d43978af10e6a2b1438c88dd01aa33fc56c906b14f6026c04c808f1466037c07180e1067e2b04411812b140624dc615820f182610dc797907320ee305a609c33f03fe32243fd8c12a0ef100c3cc8862a0e7083c24b4d758fee1fe43fd8af915ba2b2483986f30dea12140f8897b01861664792841491bb237468c4d4d825a04ac05580f891bb36846a68d750b5633fc56c85ef15da244450688dd0e4e41d63878af091bb17bc576906b0136026441187fb065a23745648d41158135366a687f915ba36842cb50738fee41c63bb8af89a9b346437785ef15da1cd4562871920d636846ba85ab1222283441187fb065a0d4c6a64da19b4210526bac09f013619c433c86e115d133fe2f78aed0e6631d468c45ef8b4241c421b85ef140633fc7a28ad91aea34627a2c20f12c935d637e85a11aea1d042458af113be1e446144cff90ae168404f809b00f601fc67f45ef90ae168404f809b00f601fc2f78cff8b8617242e68add15d22b647a286b1082a1b822f7c4370b4241c4835809d0136208c3fc87f70ff60cb456e8af9159233fc56a83d308ca230c57887911092126c2f789dea0e31bf404f809900fe1c64390906d15b110de33c8ae9013619c404f84370dc141be0648598a0db13a47cb84eaa0d721f4444896315d141a63bc84830eba156423b5067881241940b28c1ea0cb0d54183506385e21fb2830c3c90735417e443885ca0bb05cc522905b802e033a77ac3eb150e3bd41c4505984f21d8a828c309060a05c48285057860a41561e283c700e1414e18483050dea1bdc0b8852f20a30a8c038504f873a0e8c0ba829500e141361b783710095244e4898a26a09717a42cb50498a6205d40385047a086197c6db8cab208b0f2c4265043909e212c1e68caaa083309c1ed884ea07f1674378830aa07b15fc2f986dea0772b34008800f0026) (ReplayFast.packedGroup 6 0x8c457a409980ca0cb40318ad9013a02640fb874904b5023e0318ad90e8a023c56a8c670565023e28d8ac500ca202419b8acc80cb018c56c8065013e2b54633851c80cb2bd468c809f15aa03f457a8719086e026c574806315b21d04578889f1046280c49b80651a8641e4849406595ea018c56c873315da026c574874115e201f403f8afd0f7a1e44459808f0f2e2b845178af920f2019207ec0fd15e90ace1598af88f2f168468680631e562b6207ec06315b21e5c48a86f281e30ff418b409f94f62bd44038a7b15ea201421b8809159a018c56c8dad15ba03f40788a2319762764119809b15d2027c04c8ae111ba0acc2748af90c0a35ac5608af1107a35e253dc43701e2288c65d89d900c62b6404d8ae91146208c48a86f30dee1dbc0fb908715e127660318ad901362ba438c874515ea228c41148b380c6245456c40f19b6610dc4598af913b203c456e49d99b6633da48ac48b1a3122ce6d98d3e85670acc3b3806315b21bcc3fe848b15b920f606f81b10cf222cc658451d9b5a369a21bc06315b2026c574843715ea36b456e85bf1ab110de04d8ae90bc2368c56040f180c62b64245809b15d22bd445190790f2e1bcc38c87490e8242744118ac515e22b0450782db036223d422383a510a5023e68c8af480cf00540f88dae80c7023c57a8cef00c62be403e807b00fe31d40318af91b56147456a808f15ea146c562833700ce288c493809b15d2355456081b100862762033c06315f2023c57a80670ede24544578afd013a027c39f87ef0f1e026c574851d15aa2274517885f19e62b82047cd4300c7019c3b78d6b15ea018c57e8d991319018e04d8ae90a3a2b540338d6b15ea228c3b7808f097e01f403d807f01e220f4501893714f610dc42983c915a23c546bb86710cea1e3c57286250c4e11cc031875e886f2bd404d8d0d20f2168421b4a7b80ce35ac6ad8af4935b0fdc103863a81e3019c6b580f115e920f604d8ae90a3a2b5445185dd00ce1dbc41187fb069e2b2429d8ac480cf019c4d687970a3a026c41e90791096235c4028af1135a2bf457687910e3a023c04d851d0f2e20f403390791096235c574856b08f229ec6ac849b19171314614899a94f7026c57485c71ab120f6033809b15d201f403d807f15f220f42ee85df212a2bd241ecaf115f226b457e883d0f222bb44028d3e907b26b457e8af115f20acc28e809b15d22b54452856b0fee2bd453d885d144e20f47484a7b95fa026c57486791ab1019e03e807f011e26b457e879700ce12fc2478c110f7a026c402881115ea2b8421bc607086d26b6685879710162bb4578872701362ba42ee851d15aa22942b5808f08f22034570880f093626b433b470f8352334a28ec7970a3a027c04e870f12731cfc46487f48e1f023c28e870f1272019c25f848f00fe01f453d87bd01fa026c03f88070ebe28d471c908894f7201428e4a3391c237b249cc797011e121456e851d127222fc68349398e1e1474047807d00fe24546898c10922b027c04e89148e1f200c28ecaf519f22b24118c7f70ff22be456e907904610b4633a86350d7508c61e98ef282bf322c41140f18e421c3c576408f811e1e5c379408f8e3203c45708c9b15ea1cfc3a3873115e22b145768d790936026c574856b0b8e29ec0478a33111a19e43c88c2913a227d44cd815f0d861f443e684cd098a0b4416d82d70a3a010c1188c310e1a24e4625817f144a218a64dc09b01e22b8425f807d00f601fc40c8c9b10162bf421b86070c1a368484e8c129937326c3cb86f89937326c40c84bf1b061d4a64dc0f115c22bb424d809b15d2171c38c87430ede2b1466e8acd067e34c457e8d5b1936208c44a88a315f22b541e98ce69937081c64d8a0a99bb1c640788ae115da12fc3a18cdd1a62203c57e4fa18b8e2592698c09b15d2171c444867910463d145014cdd958a2064570809b065a0d241a7835315922b54560880f15fa10dc3038fa70fee3e82078c0f115e21cfc3a18af5158a337419f8d3099bb03c4578873f15ea1cbc5768743158a1c648258ac919ba168468690710b3a3462838c0c91a3133763b786f903c2026c5748af50bba2b040218cdd040e34c266ec76f013e027411e894d19263184505882310fa33743f8504b81e22bc439f8cf89a47005406647978ece0acc83840f19a461c6403e807b00fe1e5c65d8c1301362ba444f85dd01e22b54411832d0b4234343fc8add0b2e17ac5608353158a07dc37c83050ece0f4c1598af881e3208c0788d188f2f026c40c87bf0b42343482587670f2e203446b884b1a851e5e83a8d428cfb19f43cb905ea0eb1684686807d00f601fc77983d31825412e4fb809b15d2227c2b585a11a1a1c6415987cd0fa62be43c7904b00cb01f403287770ebe3bcc37c81db078609ea825cad505b62b1439a8aed0f22203457e4fff94be1d7a159c2b31b5536ce04d8ae9100620244038afd159a10f45704db181aa32c269ec3ad1f91327e242859c85671fdc57a82b300fe01f403d8c750a371d1c04e80990a3527f6064890186da0c2228dc1f7193d0ace56282b30a362bb44808af50e5241d2480cac50566146c5768dad15b21cac83a454387ee18ea28dc7230e4a2bd46d68ad885670acc69f428785160a1c11c42b3958a0acc84785e915c2026c5748dad15b234f456085df0086))) (q (q (ReplayFast.packedGroup 6 0x442e3998da2a213013412846c98d9e1b242cb51078a0e1d72882c5db0bb22c22881c3b5088143e616a90f8a2031ba434b8582a1ff10241ce50fd91262f9a87dc2bd0fe1072e0b581caa1f3067c2ad82cb21ef003c00989f085ab156c0cf82cb00210a2e14582d5048143d65c988a117cd43ce3f987eb053a0bca878c5071ca143be009800f002228b2876c8a3013143ae1d58e5aa1d31ca45974d5b8bc21ca46ad90c2a1cf14c403850e5809613a217bc25904ae0a6417b50e380e212342cb4ccb86a6010c4118ccb021525461a9804312a2208a870c29905e9437e2fb8ecb0b3143760f88308a1b707e482886f89ab732d441142e78d2a356a140c7a705ce1fba0f1c1d3055e0a040f146c1923e1b0286cc2bb05e9435e14b839aa1ab0314183493f87a20f3c03842118c4e18940a284ff00e1078e108893f03c5434e1e58e0ca0f7196483d50d186ae4142867d0cf160e0cec58150cf86a20d045aa4f858dd23e1436f50bf990642fc866c84d109619844f450c3914a430a865cea310b943261c490c784ba1d7a862c5210ec5430e16d8f3ca183213c42590bf8f0e27a285ec8bf1ce142ee3ff8b4284eb09d400850b98cb2314285bc8ad1ce1088e11182170ea542d63f186e2a1670e840cb8150a16318d47a850af87820efc03850ad90a642ae1e690a9879601c2853c84f186e212a852c7491901428e1828d350615411e4609046a0fb09e40ef502189361a0c5cc428f851e41f2145c28b2041425619b81ff1911423e510892d1b9142260a88071032e0f2c136839aa10f309c4295079865a0c2473450758f4a1e9c007504997aa18c45e5406380c64122826c0632099413e031904ea0a3018c828505780c6415a823c063208d410e0319042a0a7018c82943d780c60f5a004c06300113e7e0318f9e98b7018c62d49e980c627a27d5c0631f55383e0318e0e9ce3018c7384f8380c63e0a478c06311e132760318c9c9adb018c6b64ecf80c63b3a725c0631c9529a60318a689c8f018c7234e5d80c63972722c0631c8900460318010801f018c007401380c6004a6dcc0631b7136de0318db69b9b018c6e6495580c62552641c063190532ae0318caa9293018c4a443d580c60f5261cc06318711e260318788942b018c50a4c5d80c6317262cc06318b1012e031804a809b018c026407180c601c261ac0631869309e0318c26986f018c61b4fe187420e6c0cb8fe0a0e3018c328864d00e141ae3398964a0d305b47d3505586a217444114cf58b9a33d27bac0c91ee9412e03189e9109a4106150830a9dc7018c0098ee2937b018c35386a9137940d603181f71f121bdc2979050a0572f9c1fb8b8c9fb32d7c1038bd09fab0fdc18c4dbf8f221c746df4fb18dc61b9c29485829f0f018c82a4f7580c63e9c1848c5b053e3dc60ba83e29e0b018c613875e949b018c1e683cb072a01c450a84ff0c511f563ea8a4c9dcb018c0098ee49ddf3bbc449889517a53bbe5ea889917c53bae4498897171938460cf8e108ac312642b084cc9d9b3cc42d64ecb80c6195c32d80709d4734743844ea1911e3a461fb88629ca31d8c3ae82c504f5390e0318011001e004c4c84e3990ea1d72704c2c304f537ee03186530caa27a47074db380c641044254dafa06a2fa26d6cb6b11162dea6d5c063117e0f526d3c0630f02373c4784d8386ea20145a488071686360c59f8751107222fc5a78aed1b47018c2458c070de61bdc5548531054201c26c1c80316a2298c5a5849b0f221c74383837510062d445318b4b0f22312c5128d831b431d1c41c4d9993ca24442e3867912c9360e46588bf168e28bc5a74d798cf235ca6b5c2070e4a1c2a531c3751192298a6b1c55108ea14226adc06309fe01c4325813f0c4d2bd60ca8af49ab318b41cc87629aab05ac0e44d4385960b0c3af4d3f828a0e8269ec2710ebd34c63a78ad88a3f147c295875c9a330d0459c494591c2015a49fc945127d34363a787f49a17066c058424b9d9a018c125804a9a0f0de470d4d018a923baa18fc3fd063d33e6074808099ef0fc459e4cf38a1a15ba677c1a91cb5337614f839a99a716fc33986ba99370cbc66c4c67865e0d0c58f4c5f967a2cec1d6902a95fb066c2144af980d619ba57ac0af029d2bc619c83eb12552bb63fe8b408c73018c0078f7489e713cc5d5863917892ba62a4851f0b092b860d182de839f07340e7816b009204a21f3c17107cd2b7603180110026003c5084ad98092096256ac2c9007b018c01e44398b9e10e2568c4351f611b5619c86d491bb178446e466980c6059403846658cca01b43344439866e10e2566c03718bd2b263b78e08958b00d47504ac18e4241aa53dc4f720d129e62fd8c0693b322447774963912229e2495c89d1bf506ce04981b2922b299475148dd86a2358a459c89b1a7920f63c18f708f2f22847c3453d91223c1228ec55b1c85146e3968e50886f0d747ec42b38bca3d3a118c803125503f61608eca81eb15444b140f383b63f5204fc0af01e502760318011001e004c4e2409980c600440078013143101fe05780f480fb018c29e403d802200f203dcbb317da32c45e04065803207ea031c07f00fa01ec03289ab00c62b6404c8af51b5a340204dc3c3109d026603f807d00f60194609408f89161672032c065011e2bd404c8ac501360d3c56a409b811e) (ReplayFast.packedGroup 6 0x36fa8f1c30b060a0d6406751e182e605d41854c5b8112316a8efc3570611477649f9128a3b7475c8ecd16f1761475e3fd91d58ff22d028e9c7f916dd113e22784510dcd474646886e70322355421782c705860af415283df0176473e0ef8082a39b176c2e18b0ca39722b41ea51c9a38a1fe48e3cbd517c622945c751c5975e2eac4528b82a3071fe45d78bab164e2c2c5c18d5b86a2356a814d02921f73bac5f1889b171d40a65c88be911422f927dcc3590611389e2ad8012945b0e9c5164e099d8638e46a1862108522bf4058808085970b2c87d4cb5996a2f5c4488b90996b22144418b8898b7022c2194a2d96fa2f5c5b38b9117be2f948148b34875f2f5c2e48bc0872b18b40b48197029d0b5616a83af0dde350c62d8a2d090a4634245848d10ee0e548df808510e21cfc39885830f7a1d7c1388071104a44d441586af1a1216621cac8771a8631141088627010a09c41ca875f054a1f7438887bc90ef21dc1088c8b84e221d43af4c5b9de60f2c1e68393218a01c2516cd43075e0b5462d819f237e28b43a2847f1fa128b662d819f1a8628b416a91b50eba156c0098c8b10e1316e6a186ef075e0b548418c450c4a460c50f808509fe3c843fc8ee2945b21dc1d782d5210631147dc486f9f0e0c2a26dc7ff16950ebe16a84790dde350c26d8485231a122c24683af238a136c24282d5091646346a184790dde12341d7851d001e2844437842f0866316c63a4871801e3f72437c4db231a350c16a84790dde1214245848d075e1474721800f13b600bc4bb801d0ce20fa438c887110f21a8c349880b0ebe28b48d38f81013a097413d849b0b8e09f414887f1003622642b584c5133a266c47b892d041e30a44eb83910b5e1e4c3ca86411e06060c61943af9a860fa438c86270c4a389c0979179029e14144c8859900d6059c0b185bd1c12214c3af8a110f1e21bc217843313e2316c4d583af125a288462b89fb19171cfc696486f8f1e389c4ed86250a0a2034437880b0f4628b404e85830036126c3728f810ad6322a26dcd4305aa136c0cf851d002647043a28cb4a38b212c8b591c4996b067c0078ee300263f4a26dcd4305aa0fa438c90832382136c268874909121d143a091831c4e287c01d89c113f6006c2dd8a2d1f72170c779884b22d60e944f4887d1432457c65a91109c4f389c0074fb99f72287a8e0d1b52382123a8e2c871085d470e49b8e34a38301bc72851bf801e154c2f751bd927e34da62dc35518b60c128ddd1bb176620045a751bb8ffe2bb208ac11504a146e62e685c3172946de87e8bed17d2221c5f251b58a4211cc24751b396ee1e445bc502796b6409c59451b1927e0c2a8c2c2a500e145268a4918511362e4a703c7f91c0d28e605f80b08003000451c4fd19fa2287a8d7c3a7071546ae8d58628a35b2da419a8b50a35745e42cc49d98d9a1b3c3f844b593b23c52238c471096945068a08b8d113a2f4a8d4c36d060d469e26c85270b014696007801a97f3174c5dc4bf197e22d941978b8e97e32fc45fc51a397060cec5ac51a191122f4a8cfcbe717b2227c5f54af582ce2bd287ed0fd17d622045f15179815a45e28cecbe5172222945eb514ba2962fb45f2888d17ad466e3fc8bb2a33301b403783e2a32f2fb45f2888f172146560f682a4a01f2f6c5988b9f16c62c548078bbca1fb21fc87e518fa31e464e3fb91918ffe2d322d9c5b30969463e5f487fb169d46360cf918293b33a244ec518b858e462613981dea30f10842118010a30b22048a442d585aa350c008819f1a8600448c1c1970c4d454e7348822a2a3218442f91510f22454a8c0c801176145fe4008b6ea2cb1fdc8b2517d919a1fc28bdc19f032e18a216ac5050eba0b54312517982ca053a013c553004d45de5fb8ba1177e171c5ea5163a2b22fac8b18beca2eb2d1c4418b50a2e7077c407822aa2e32cbc5bb8b8b1d0a2d22069c129025605ac069516f90022d328b6c80116953f667ec8b2ca2d730e44295169927e459e1aa8304a2cb1ff45d85163912a2f62226c451089a1fc28acd16322b22fa28b1c87f11122f5a8b0c3691f4d36be8198daea2bf39ac411515d97d6456e3fc8bb4a2b3220c5ea515786de0c128aacbed178219e45eb515397a219e45dd515197ce2ef433c8bd2a29f2f6c24d8b9ea297452c5f3888317a5452e440914aa29b2f645da85bf1785452e44c8bd8a2932f9c4428b8ca28f2efc33c8bd4a28b214c42583c311ad450e182830b06da033a8a0c89b11322e2289fd13f22822c2c2e58baaa28316fc2e28b10a27f2ee45d385d716193bbe7778be517d2227c5eb513d879a01c289dc14502e20e8289ccc19062d44d60a288070c4e1a942da800f1dc644d442991378fee2b7289ac00f1f0e05c44d585991002287a899c5310eb944c603884ff1c8944be3af877312aa34fe7c38d3e815f065405780f887cb01b403783e4a25b1ffc5a8512b900a2f82894c1f706ce0c3287bc01121ed3db64668f6ca24f1fec5f551258fe21fac15c82910e860bca819d033171e22145f5512380e224fc86a51218a5a24fa88fc7432069447633985c90b51446e2f9910aa23317ac83751178bd6445406485990a5a36e44f481f306194456064901e99df33bc2225113914217740af8ce0985b04c4616511191420d3c74b510f858e0892886c8a9217d)) (q (ReplayFast.packedGroup 6 0x86c282875d1c5e189221bc089010e48743de86270ebe067414a80fd06550b9610a808d0dde353c3a991cf07ca4734910821ba1160d74007821b086e0b940759108a443473434a921d0c4d473e49f91df0a42479a8e6c5050d221892845cff104ea0a5491b4ff18ebe2b548e787bc842b204c1ef9199011a1bbc6a7848f0ea6477c8f38171018614141f18295042a422a6a7c48b24690236046884b10d2353a798cf311f41353e04688531096189c31281670a4201c414a88671e09330e5dd8cfb16252ac624489e923b50a263e882890f9923661588bbf1762171458b42b1a39a2e9c2e88b0a849f0e3c158838a848b04fc038408d85aa0234354824f1016021c04486ef08f21c647f886270a4206340a491fd01021e3c3ad880f101a219c0ef917303fa091c122874908c6160c37291771dde236433b87f714162f945eb8bdf17822e8c47b8d8c91b345dc5d08bd517ba2efc5f1856b0936330c386424f8d523fc431385210f4647f2046d235091a0234349862718464884090c00f0286045690c8070811b48d4245848d0dde0b54611923b101620346a78753011a048400787bb24324804172875f00e2166455881430229048616a86ef246a122c91d880f101a353c4058753011a308c07c81210c4e21cc9028fdc824345e40a7859902ce058c127860c811b308c46c9221001e1eec90c92010ebe21ec07e8599011a188c08ac60d024204540585221a44247d2924d137137948ee91a8c23234e1bbc3d192050ebe48ec31388690fe2449417782e904f548ee3d1875f240a48e491d8e4a9c33059c70c424f86e6048c127845aa48f126c5059245989635aa921c37d024549065b88b5b170a0fac813523f96ae25945b0523d975a2e9c5d58fa1172948ee90c842aa47301ac0a19237810609ea73ace7515cd48d68b28e0717d148ce5bd8b3317ba2f8c5c78f8b16c9353e6a78624a46346d48e09227002148be8bf8b3aa45b2d641f58b82a45718f45e85229829e09d42ad8628a403489c27f92050ebe09ac90052278eba0b143b1434b866a0d2c5815225a4461e445b18e3516f1488e5bb8e3516c108561358215010539963dd8e64842b08540ef52218f764814041521f96fa371c5f6521d810e1ef48fe521b810e1ef290cc7bb04d61d7a90bc149010148567618070a42718a4370818d029d48460f98304a41f2344372818d039148363ff8b46a4172dac1fb8b52a41306fc817520792320e22902c2750ebd47f609f814923fa01c2901cb93170a33945c4520180e209ec0608082a3cf18948f3862aa3fb3b0c04051f9a2f20c2a8f9cbc117be25945d151f187fa2d628f3c19922f1474658685cd1611460e5ea8b170bae2ec2714cb7d07fa2d9a713c6290dc206348d54e1f95a22f026ffcb7d07e22e426acc2e90fe110ae007814e85ab10ac1cc82d485f30dac18342d585f210ac16a852d0e7e1bbc3988f2120e2200c22742f988560be41ccc4730ec6350c60883990c5a067c7134c8b97ca22845c84a4d84e21d8a04fc09f0b750be616a82f90c9e1654215852d0dde21bc8c74875883e2f5c5f488a3172114765e08b4f16ce387458c44d98d4e1ee470f441f883e2e3c44e8bd4883f225444b8b8885f30b54812842b0a5a291437784d10e661d243a0841f05f2192c038844f9a8609c4194c75f0ec614143de42f98a5a13646a191ff05f20ca42828d588653350c40b85bb033618e217cc41d08120be4194844f0cde38a40a281730c5a0e84058850504f2137689b89fa89b314b48f090570cde002422888d6889328541e58ece883f0b5452287410e9213743779025085614b4406841f0c96322c038441f8842103c17c8875089e107c8f9837d0891113e50a8a4d1bfd1126211840f083e10841f4866f1dde05140b7862d1a9a141400791831dc510ae16a852d07d21bbc6a1844f0a3a136439f87310e8a3c8432285950c9e452c404842b100e112480687ff23cd40365a88b4b16922cfc8f28b4298bf2dd45a98b2116fe2cec5b68b7716e22c1410386790b8e403228ec019072a14740cf801289b30b542278d4309b219148fe819f151610cc2ad88150d5d136616a9025089e350c377852d148a134426c87330e8247fc62f864b0c9201c48f891bb22d247448fc51ff8c3a1d742ad87bca04b163c81251fd889e350c37782d518be165432791fd085611248c751fda3f2463a8fdca2f16e147e6190830898bf1bbc2968a45204a1344399874118be47c6219819b0b76205a62fcc5f23b5382643e916307aa47ba62fd16923c2235c8f8444f85aa21d4401844e95fb317c5a748758c3a21e43ae444f8dde0b54296839510ea19143248a45204a13646a191bb101e2bf4214893f089e0c1257ec19110d61b9a43ac2d5072a2bf4327918f05aa0e5457e90710b2a122c296880f101647e43a991dd10ea38228fcc6ef0f461d7c14a830a95fb1bbc16a852d148a409426e87490e8247cc6a1852d101e2bf420c91cb0cde05a4316850523ef003c8fad1371dc52bf61f4837d08522bf40c8812b2392460c8ec51f390d647848f8cdfb0cdd0e5600b8507072947be8f791f117a6223c5c451f1911a22445c651ef97b22f9c4528b92a3db2ed44008b50a3d72f8c4468bd4a3d3222c4438b8c91c3238469351978c9601c28a4d149232d479e5d18bc117be2f945f691e58936) (ReplayFast.packedGroup 6 0x2e845f59177177e137402b8c6f12c9353e3229071231e2bd43fb91b116fa2cd45eb8ba317220c2c2ee834f052a208c50189371b3a35da1f2c2e1011a14b437783e516f62fa45ee8beb17c61e446a78a450ea616543228bd5231e47748ef8b8f1b8e0c2448083ad14520cb458b88f512c50f96170808d0a5a1bbc6a78a450ea6165432283e5231e2bd43fb91df17be2f945c88bd7174637fc5b385dd067625f26c6c7911aed2ac63fc8b8285c3023416a8ab1246a41c41708eef1dd621d2170c2d5011a2ac491a848b101a45dc83885950a5a18bc377847905c22dec5d08bdd177e126c6c687431666203c5b2915b1dd62e3a8adcd85248a25ba6c2c2071b0936365ee8ba109362f545f487190ea62f8c2b584c511ee275c8c886c523ba2e3c0d88901162d0b865589235091620348bb87191b1a1d0c1704eeb8f4622dc7b4887b0a9a469a170c7f7101e2f7c5e08b3516ce2e8c92382e09b1b02345589235091620342ca852d08f21c643a983e522ee1fdc4078b9116ce322c19d8c6d91ee31b2645cbdf17822f945eb8d8d17452ac60468645246912de7758c8a85cb1fe459342159d1235da046c08d042a214c172872f0e6a12dc5998be3156245ac1e9848d23b12ac65f58b7b10a60e94425887d171e0b6c409915b16c912de17287350e5e023410a884b10a62ac438c84b711ae45ac1e9848d23ad12de42983a5109621f446284b7091a27a489388130ff62d2c59d8b3d163a2ce416d915b9f923bd44c2825d126e1d7c3c78dc6a24f449c5a844b79c4246d424791c1102648c43ae806d0a4e005434a878f242616f48ad84b70ff2468c41144b79406283c49b88f51b8e2c845bc8b6b16a60fdc88842e5811a08544258853156221f48fd874306ba12340148c39096e235c172921d16f62e845ee8beb17c62e3c5df83f123c9487642588531872235c01484b705ca27a443e9203243a1fec59e83f1201948763fd8b3aa41f3c54762885ca4071fec5a851fb9096214c55883a510fa1bbc38c87530f121f64654875f0a4246d412e829513d2392c0b381710c4e3c9433891fb16f62fac5c783f1240e3c528fdc5bd0ce2457c50189370ff647d65a891d196763c5459e4ab189162ac23f3c7e708c5473e8e88f730ba22e5a8decb6d07e22e028c2c5f720dd423e01e8639065541d63ff8b489d931fdc6ebcbe517be2f045d18e2923c935566aa86e290e33b245bf47e596ee0fc45c544dda28e2faa170c7f710462cd419f8b668437489442e42158dde085491a848d0052086c1708dd70f4e41d41efc01109b90b8610d92350052023410a86ef10e2469c8c2421b8fca48d4014848d011a085439786ef05aa086c8d3908f05c247f48de42e19dfa1f743ec82e10c4e064c1ef846085c30f7c170508f8e861cbc043822b04363bf44698fdd0eb6423c8dec6270d4a205a847c14903be02023f2d2350052123404682150dde1f948de91a7211e46168c288d31fb946f684788708da71b4c2304871805246143af9205237a189c8e78599240221c28e7c6cf0d9a3f728ded2391c9609ac21551858f4e41d48fa47e5a46a00a4246808d042a1bbc40a821b234e1f94847d169231d1f9610d872f0e821c6446987e51fbb44943af47e59b5e45dc77e878f0eb63f74313867115ea1f9451182331a3647cc3fb8ba117ba31ac5df4fdd9b5e052404081df03fa2bd43f28a231a361c245ee8e438fee2f7a57acbeb0fee2fb23f2d2031aee2df48fd8b7484371a5431391fd031a1f643ed86e4842b1bbc10a8e4304361cd491a848d15ea38843f287111baf48146eb918e9c9b05dc0384dd7a37a3f7257ac6ef011a0854721821b0e6a0b5491a848d0fca2bd44678711010e47f45528ec10c4d2bd634a86270e2247f23f2d0a3231d0b868fe813f0eb6461210dc08d1c86085437782d51a9e1d4c1ae848d00520b8410d8af5119e1f9440b8dd70c4e16d42cc816b00e23934175837308b9375e8bc8f271bad1f963f2824d08c12bd601482e104362bd4847862695eb45e41f2d1dd231d0b8610d8af505c20f943575109818e16621f2c3e50b6a003c2cc922701824804038875b057e0a92170c21b0c4e0f94007814305c10f967f883e495eb47342c18af5211f1a3c40b508b818e437a57ac8d115ea17dc36f421b8436205a014c50500513cee19f8f3a9fe309d47f84e439026390a762cec5171940de90e91789c87353c10a86ef0ea619dc8c742e180e209ac17082a49c3f02647218f1521ed2bd646886270dca058c907467786ae0c1210ac215246a12341efc93f231d0b9634785e505c90d768da848f23821d743b1922700da005491480890f7908560468215074a46dc377871923320f7c1ae87330e6a123c33b88110e2245dc3af825d052a01c40658309065a2bd45bd8b3317c62e3c5b282db1de92bd64118a03126e1fdc5eb8b911c3e2fb233bc7110ebe0a5403880cb061210de86f837e86bb466410a808d0dde353c3a9848f06ba0f7c8cc83a5236e205c10d8437018624042cc8a9d0b6a189c097816707c60a543af878f0cee2dec5f58b65211e371a33bc677140624dc3fb921e886f3fcc7da908a86bb0f7c8cc91cd24420d721f2c08323e90d768458817018640da172c62715ea16ea10dc089243a1a9431342159026085404686ef05aa0b946a7875306ba473c1f28437102a))))) (q (q (q (ReplayFast.packedGroup 6 0x493e654884ca49b09c450a9234a497121491dc39705aa0234296861f209d48de2fe906ea4631a843528012a4571a4434a8012a4530ef41b5839b0572117265accb517da2f6444e8b92a3f324fc7f9830b060a04fc1b480ce9fe73fcc8fc50b5a16a1b82912cb950bba2eaa1cbc39708e637ca667cb59199e2c2a910d0f517d647a65f1888f171d43d68f490f4a43f487c5f58b8f11222f5290fd21f111622245c4521f97b2228c5c952138936170442450a990a61204854518996ca0fdc5c74ffd8bb22e6a5ffcbff06760cfc5914ff18a9a156c3f84df39dfa00a46cbd227002534b66cb885c872f484c0468ffd1be6311431286270422052c1cb829f10061cfc282808d1a5a46247f84d2d8e7e14140418d2d0ebd37ce9098df31ffa0b5404692131bc61d1480791b50a42188c1d190af04e220ac7c7817119393ff60468de305aa377c429921f188a3ff290fd2131006487a2a3c5471335487e90f82d5011a484c3988d450c460e7290fc73f2427487c0468de32425487e6f18853231d4876779918ea427403c2909212a01f403c3155213a156463a900c6a9029a405c8df4d598f6222dc6ac51fb8c4a189c290814500e147961e58852a3b326ac8e9c7ff15b946268c482210021472613681dea3832f6c4408be0a05740ac5b14f5997160fdc5b04f3da47e2d6a6f1c08d05aa3cf47ac852d0b2a41c47c38de310dd46ae1de91609eb33cf40468f590b261bbc246886e9eb30b540468f3d0b32032c2468f871c1b38340384f3d811a0b547ac8f3d148946760a586950c513d6604682d51eb2467439f87310bde200c8a051a796b21ff45b351a397da1ff45da519d811a25fc91a5189a31200428b7c7a32261450682c8085204940de34890258eba489c3de500f872e1d8a79ec6ef09123e1c79e4f598a423e1c3778f3d87360e7443782710cd137ce412884a9973022c6f9435da3ce1662066ccb917d9023604680cd06ba209475a42e596fe2f845f38b37172639cc5b440cd811a1d14398873f0dde2fe41ae80cd0b2a19141728809100e35e279dcb7d17be2f9459a8b4f16ce38a41038791183a0cc46604dd78ffe2d2c5a48b1d16022ce41038791067a36761fe8cc1183935e68a58c5f1bae42ec3ff8d9d167e171c5a34c778ffe2df2172c82d061103361ae848d011a1d143a387310e7e2fe438c8c7705ca03342de85e90bea452c62f8d9d17ae2f7c5d18be51af22f026ced0bb0ffe2cfc5a58b491af22d1a62fd12d17d9033640480290b06166405990370c4e19c4066887d22961ba434781c71b3a3a8c4408bdf17462cd45e08b4f16ce317c58c4ea3973e2ef45a58b150b9e403a6cecd9d1785033640380cc95632c746948b38819b00a481b86270ce202cc02780cd0d5e064c0ce8ab106ee04aa558cab11e762f5c5ef8ba317823a8c5f64f3b956242ec3ff8d9d167e2d245a38ea38b8e35ca066c029206e189c33880b30b06232c91086e9038a071c066800f24021e3c7518bdf17462cd45e08bed169e2d9c7148b1909360cc42164ea3a176367442e8a230ffe2cfc7ac8b489b3b2f8459b8ba516a22da458d8c5f840e010c19880df15fb173c80842e598ee0d74246808d0e8a1d1c398873f0dde2fe440388091b3a17f42fa8c5f05ca2bf2746cb1d167a361459c4d9d8052166481b86271012160c0278825105a367457e86af032606740958c5f05cb1ffc1724d9d80524884374816b039202f47f88ffc98ef0d74246808d0dde31dc1b5893f060931de04687310e7e2fe463b8d449a9f160c044854d2355351691380291a8931de0468bf90dde1cfc398874506ba123463b4cb996fe2f845f38b3717263e2c5b44c778a0a160c4158807104a20b42cc906f060a032c81b83e31f0a189c14a8e2f0ebd0d7604687450e621cfc5fc8a4506b92fe6401808c95632e7c5e98bbd1696171c8074a2d96fa1ffc59d458da2824672268ce8d172e2fe45d342e5945a2e42170d22b17bd02ae185830506e2033a046c7190dde023481282e10c9e192452284d10e661d243a082e51c1202ac5d8916f17c62fac5ee879116662dec324852d0012235c8b48b65040e3a8c60e40ab8c9e476c3248655142a193c296800907b2235c2c691b1060a0da406780ab0b761a84352861d244e003a2c6d16917de474c3fc8bb5175a2ebc5938f3b16b10b9604682e10c9e29143a087490e6612fc32486ef08f21c648e5880d17de47241728ab315e62dec5ee8be316662f545c78bbf0b1a26d64078b648b1b0b6c103833707d636144b7897112da324c6258911131208fc65c8f3d008e31dc38488f90f2a242a172d1cb142a193c3178ab123a60b948eb83d9101e0c2c059858c85cb425c172458d940a280c4da8c2b0b1a2eb41f2cb271b0a2d62170c08d0a5a1bbc170872f0e6629142ca864507ca353c6ce8ba117c62f542b58beb16f63bbc3178b8f07e220444a24eeb91ea3a124a2cbd522ee2efc4a28dec9a9f0f94170808d0e6629142ca852d0dde353c6ced1b1231d353e32287330e5e18bc4088eef15ea1fdc5e08be517ae2e8c5c88dff0cf225147d743e590160b8604682e107ca458c8db86450e8229121f2c2e1011a14b4377871907ca1d043a18a450b2a41c43228d4f16f62f745f58b33231e46c45c783f11dd60c2c14a881516ca081c6c2896f189636743844eeb97aa) (q (ReplayFast.packedGroup 6 0x1ddc5c7925d1aee0fc493e8a291dd62d32940c2d500161ddc37c9099250207dc0f581f51ca2285477984ff00e205c450a859d23ad4a0616a800b0eee1be476490990ea64a04942928987a64a1e0fc8a151de54a163bb8a5f0ec613fc8b592838c9e475a940c77724ba0a7c50a884b11ae3d1c8eb927d853e1ddc0f889e909fe3942936ca1510a549868d78c9b0306029c60c525d90a63b3c32488d6a133002c3bb8d329d93002c16a87811a663b2437c81f903e228547288ef309fe27a2764c00b05aa1e0437c902310963b3c14f8a1491db1e0432488ec80172bd416a9281001649f48c74dbd8a0e4974841862d02d23eaa005d28124c23b245bd8be924da2f8c8db8b330ffe2d340058a2911ea42641968355171e0eb46de5099801628a447a92811d9249b48db8be924c22dec3ff8b4d16662f8c16a832924ba1be40fc81f11ca227ec27f8071017e050c18380b1074a0f440758b8f162e0b6c1f8834d087d002e9408ec924da46dc5f4926116f61ffc5a6881517ba2f8c3c882d510be35dc42e83e9171e19c426e83550652497437c800b03f207c41959197213227ea940c2d52502463c0fb8ebb0df249647d552819d922d945ee926d17c61e4438c926116f646dc60e8a231a3634a45994ec985aa463c764927d0fee2f7c9368be50f22381c764918f236e0b5438c87531e8e2f5c940927f140624dc42e881522a94a062fd8c0aa4ff2c642f091f8a4fb0d5c93dc1f71f061be293cc0eb007549ae2de8bef18162a52764d18f24da46dc93082d50e32381c3fb8bdf16fa2f945b38791183a288c68d8cbb0e12081c59a87491d922e8c88a8b19068220da194c6ed0ef2414210fc0c50619002e005926b043e0ca293bcaa91f5549d60b4862ca4e7497c8388f34a4e32cfc19a8b56a4df2d0419a8b58a4db0b548c7876f0df207e493081f11ca213fc0389259a46a489606592588a2b16f42e092251761062647589b30a2906060c48180a4d70774005526986920d4c58042ab840a0aaa0c0c1810219145626584cd0a2a15c2933c5cd01ba332a932c1ab1865498e322918485ab1bac16a52619a661bb43bc8fab231e05147c391e114120e827abc56b1ead435e430885d20561e447ac43bf877e435a8c4d18917d5497e8388626a4b725b431d52559746126c5e0523b8f5e1fc2699c08d1a661be47e884492046497489a8a151de60f3403884ff0bde450289ac29f089e48ec77950238e861f647ff44498892212a7e8c97f03f22852699c08d24aa408c6998fd1004e409427f8623226a49468c791bf9f0e0e7289acd43033e3b8a811d05904f2496c27f85050ebe07bc03887bd028a350c6ab4fd1a4ba49444fd4d33a4aa02348c786f903ee07e40f88753001649748118027204a13fc30e8f8700e237d47089135237e34cc7a38fd0a0471fdc92e92512282284427f850504f2077c0f7875f042201c43de8d43204549460a69257188a18b42278d4309fe14140389251001d497628384770eba1564812525ba0b209e40ef85050ebe0b243de5259a0e2167292bc14d188a3e341ce862d20e2465c0ba85230cdd306e60d80849be30efc6f891c8a4ab3f349158743011a495492b8ee30296067c0ce86a51aae089c8c7839d24b21be25fcca5f17f207ea92bd2551f9a1d0c046918f0df207c41139257033e06743528e1124b30bfc1958816a2470da4891525183364942771c00f1dc54956046918f0df207e492a52579f9a48ac89b5255842241c491a525182e602c2927c0110026003c87785cd13b53f363d38fcc9beb350c6fa51978c8e465a66eccdd03f548ae28287a50eb948963228596a3f3208c3fb8b3506a62c628edc5970b3a03243064ffd83f221ba4aecf8d20e10796485895d03c9378e14f907095f301bc57c4c3da44a17547fe4bf9853e0e7a046c2d5100a0b54405808c872f004c0a5862c811b0e5c61e864f0c920b546f1808d17f211cc31680170a5a1bbc39791db001247e446b4de3872e30f450a864f05aa1ccc9274c3d872e378c91a42d5987a200c1cb8bf905aa02342398c3d0e7e005c316816924a13ec641588251f6130f6915839724aa285416a808d182230bc14a8c3ca4570b540468017072e495432a847317f218b40a78089204a48ac1cb925505aa02343778a15159230bc14a884c9c7738ec4385243809e490a92ad22b2469494e5d5856b17290b561cb852d05aa494c03881451891494e1cb82d52475493e8da8a4ca4972c9c1038b58a457492c401922aa4972fe41cb924f0ca2492c046801708e618b4928c14f01124092925c39705aa492a927c73f245549363d18c10a49741c491dca4d0c423e32918c03f007616ea915c3971bc712146f1864f231d45b64008b46981f45b45d74bf997f2201c607503789b62f926cbd0af073d2fe61cb852d181e40dc5fc86a90d4e18743778d971e412fe681b839720e21aa435382d50c3e18747c68bf91cca004a81bd22b181e0e5c30e8731206e38bc3ae5037981e1cc491583970c3a40da915c73f181d46865b68b25173a2d5c6c28b80a2bb221c8d04e09913e2e32607d23b00320e5c30e86710a5a18bc16a8c11185e009c913878f245648c400986a90326492c9268e5100d60a54148866f249e2fbc38c847f04c6382446b845b065a457442e8a23144e32ec6af8823181e1aec5f1856b1741) (ReplayFast.packedGroup 6 0x22665d58899175d3e2e5d78b2716b23e2c5c153358e7e12e298cc67909694ab66e080df067a4ab44e147e7918e1d2c3a6804f06ee071c301812b0dce35340cd87e6870f126c1c351f18cf23952811d1f116dd3f765be8ba3166a2e447ee8b668973002c25c902326324c2e972930b17c62f5445291cb171d4c2e972932f23963822811c4b920464c2c7775333882e106497f8011001e004c449801aa5bf21f443d887524b24b7c97f8011001e004c50088951dc54cc63278d6ca65f22844518bd29c1338245c4532b8f16194c425530986622d324dac6450c49136606f833d063512e616a84b916f61f7c5f18bdd001613643bb91cb0df22e3c28a8b4d074e4c245998e7313694c263bb86f9260a07ac50a8e5109fe4c6a26cc4b905aa002c99790831846189c31284ff09b21eec7718149027e4caa26cc7df26121d4c16a84d8a65f12e416a8be9246a41c475d932d83f24642984c2d526114cae4fd807103de3aea994c78d03de1be2993ca1510864c960fc86f8a63b214c61386ed26394c8e6508852a6432f6c5c68b631b0a2cc298fcc2710a61be414f83dca63b059418551df83ee477a941c64f25ed48161a88b00897312e4902877705aa1be428a8a5f0ec613fc941931b9de6189c14f816700e1481625c82d50eee481437c81f723ad4c6632488ab1ad94c5e942931589fe1d7225cc4b90fbe4c2e9859234a627465c3135311a32e0b9c312530b85aa3d1c902875289734c2c3a484b900161e3c38c880d0fee2f045ef8bd7166a17244078b67067e208c505930f989634a2985c2d50fbe1d4c984d235240b4c14838925f0b3a189427f866889730b543ef84b90ea6136691a930d26124bda25cc7f700161f7c16a87490972161c26c84bb23364c349854121a40a0484041458986ce49ea26cc80d001512e60458505260e1d943ae827b0ef200642c484d9101a12e2984d30d180e189c26f84d526114c3632890711f563aec149875ea617189c97b9309827e3eac54190f523f94c1e2828a7ca60b07d475d5303986a0a541f153018322066c095513389fe44ca97fc41708322b7297dc2eb08b54bbe9778bdca4b31ec420b887a9fbb126c8ad47df80161f7c92c8fdd246a002c3a0874305aa4bea92cc78124b13f763ef8fdd24694bf621192570101496645484489fbb002c76dc7a31c731dbc3af827125191f7e3a0800b24b21a9c35486930fbe22a471c47df8016496434987410d521a9c3ef8e398f461dbc76d8e390ebe48147ee8f691ab209ea97dc6930d461e8c3b7875f15164bea3efc00b24b21d043a182d50fbe1f6434986a30ebe1d7430e923525f7476c547525980164b94811c00b25f6408c68b442b831a058c215516f83f241c48ed502385aa002c3ef86f90fb21d7c811829324b245ba97dc2d525ea002a97cd24b062e2d6297ac7a30ede4bd297bc62722f2167297acd4325e71d7c900c0f30df1441e4de87b10842441c30f9200a4eb1414978927518454afe28292bea5cb1dc497252f192aa48aa977cd8516c94bb65d985c31781257657592a715ad187e30f895c8853203c21452eb96ee2dc44b28b6c8853022404587af085221ea974c1c50dc94b9e2108e5d010538e671c86a70b013b6e036806f22dd38e63d1887b1c7248ac76d52e5a5ca28544c64df38a0e37ca972c06b0f463c1414a8ce6a44b01ac91252e3818a46a2970d051061603141bf52df88321aa443d52dd8846461c009800f143d03b6076803aa5b71fec5a552d98c9e213c42583c913d214bc29292d7a3ce167296aca2312da1b52969cc270caa30dc42745db8bc2176c5d552d195d216142a7875ca59f2d1c2f08b00a59b09c483b52cb8582077411652c98bf6165a128c29f05360942963c0c71eb94b165c58347169128260a28a091a7d4b0e3ac81dea58316142714dfb9bf636ca95fca7d25194af65eb85e116314aee88a92b5224245826c6cbe5172236345be52b982d605b418352b79186215423281c119554ad62fd906ea5671dcc82c52b1909e1f7c4294ec1833e3b02957c2c307394ab64b9831c84d309a41cd52ab8c9e31e27c0c0131f014aa604b80930d89441e72e910713f61dd44aa850720e23e6a953c09701222b7c24d84cca54b42bc94052a386da2c5a950c1bd22f14a7e1e29210a1e30064878529d83ce09bc152529b8a0e29f294cd1970421416627f9058a52f05cc0384d0ba4ae342c00752959a7e13fc3b152938a0e48ac7e683969a7f34fc03851079cba441c4fd52918f361284383528f883a106c771528da0e208428cac26f23294a2e7c39280a5131dcc27f857b090e19342995287812602542224ee5801e3b9289ed28121a644f2942c9e910a54a061ce839b028a497293ed0d32209383649f840920ce383292ec27100e147a601b80350e15441650a8210a1eb13fc29950db91822152868c16303914266322903c9dd7441458585e3172934ce03790da87ab43448cc867680170f545f5800b05aa1ddc69986f90a2a480a764c0c30b39145693e928687ab002c28a887d07aa487c47690f523d1145600582d51d9242643bb86f925022f745f18b7b0f223bac3a481eb03ea2e847288a1509fe3bcc425916b00e2235c5c781671aee189c51186710d1e08cc5df851512c93bae3bb8b331dd64a245a68a5f10021d8c5d884ff0c9e45aa775cb7b17c6))) (q (q (ReplayFast.packedGroup 6 0x419e1e3906694d33ad45344c73918231cc6db90c0a2730c6407180e12271282650480709a1705346854a37865e28da1c3c5c7070d422601c92c0896b220c25a4155a11205527dfc5d31f7d3b4e2508ed28fcf1f9c74141e5812a0792933c72d24cd332e3968cca92a3178c4a851138e4e444a825c06f209515a62df8568a4eb1a9c93a5327a64e37ea214c8a908514cce99984b6a453102c91442d191060b42669c63119a52b461c18ad0a58f17dc96353898b822592973c7bb25cd48e60a29238872b0e54841506b8b8e41aa71dc3831c75496645b9258a65f193c2cb4e09a65e38225f8c2fb17e1473e1aa89a8a1f320648e745b38aae16ca82ec59520b921e643c90f8a00311cc80040638546018a104cc3111fe305410488daa70f024c04a8446a70b1ddc37a537b8cf606a435f42098f2a0824384536d8f263052607c76f2455046e08d8c0f117a35b63248d6c981f046c1948c0f235f1ddc379936d0de9303e08d832926fe46bc401811b1b564dec8f783290eee1bd464d8c0f14be1d7c3c788091d1946be08d8329235e4dfe3bb85150de946be40191ec99371ddc37986f5091207d450a931a92330fc46bb8919235d12764818915093a238a1f2c96d06e20f945c14c6792da2e0c5a08b5918ce19bc64d8c8d172a0354570522f968e2c0459c80df1961330e6618b60a2e32e9c5c18b0b19b62d62746d22f1c76371c5118a2912da23d48b88c6710023a32633cb831682319c97c537b82360ca445d93789c471fd47118580a6f34cac3c088f0925f24bc09c4de99bd22e9a08dc80702354c4e98987250e3a2cc2989cb9f0e3e2c923f0cb671b0a2cd208dc3290fc246ec1b5811b11963a0c41c85ff262624fc3238625236a14943795313860a0c1c0fc93552625046e19491bb0fc20dac401811b22964de45ef8bed22aa4d0c42e8a231a364e0c5f2903526f62cd29bcc3290fc246ec08d87fd21cb0dac401914b175a2eac5d38bb5175e19e43c8885d1446346c872936f9012469a99dc1f70ced439681a937b164d414e0f890528cdf1e4438e933a82370ca43f091bb06d6046c41889550cde14b437944d79d061dbc9b7922b0de617fc2bf8f9709ae4392683c6051a0d135e4648a6305e2135c3fa47e186521f849bc8b7d17be2f045c891bb10062fb49bf9343229235dc511896d27024e0e4048b66a703336c6c28b19166a0dc481a537f97222f045ef88c71f8620249ba8ba316ce2c649bb843916694dbe9b78f08a6fb180c9a2537990124de29bdc71f1a514de619487e12376200c9bc91490ffa2eb49bb8f8aa6f30ca47e19370a6ef07dc1b79052a6eb180c1b88838a1a31b9486886289e131dbc37986f5236a3c229a2c37910713f0e46385ff0afe20e437386df0496070c8cb8d1198b2255414c87f48fc30ca49a28b7d17be2ecc5eb8bc1172216fc8dd8803196a2fb48aa8dff1e2a0e1c5118ba312da08cc2d4849f094220245b38fc31b0a1f8458c8b3511aa12923f0caf7156e29c47e18d851a222c6459a832d03ee1294024825b0fc214ea9b9c20726d325bc6498238a68b4da49a253718ede1bcc37a91b503f207c4728536f8ede1bcc37a91b503ea07ac72849ff8f8e27fa9b6d1b526d7489c98c536990060ca48dd87fd196a2dbc5d58ba717062ed41f88057144625b49b4837110120f9681a83e4a6d332d45d58b6f12563ecc1ad9034a6cf2eac5d38b83176a2d0458583f10a7a3a2402b53658ffa2dba495d22d16b22e0c585833917562e9c5c18b59161624ac9b1ccbd19b53a0e46586031d05336e19c8cda89c312442af84e08497231c2bf86e70dbe05bc8cb81c90112092c9b0c7750fe9118e178825904b6076411682c9058e1fcc36d8462a6af0a7c038411b91920ca41b588390c4e18949b0935702354d869aa830726af13fc49f5355815a0594067411b860e046c8bc819708bd4c6607987629f672ecc5da8b27174e2c2c98c8b829d9f14c429487f490630f447d944b9a2aa47ca194c4b906523acc75a864f10621664313859702ca309c0464eb3865212e49ab8ecf114e3aca767c4b926ae0ca44538ecf05aa4d529afcbd1114a2e2a9aec8a71bf54d5e25c832926ae4d6645e86491d654d5e19484b9100e30a29aaca15053e3aea614cdab0e7e47bc3a387450e324d5c607935523da1e449ac8b7116422db45ba8b6b093615ac16d8c2913ea1f429acc4d126a24d649adcb4310022e9a9accd73093619e46df83f117114d469a88b94a6af20946fd5355975a4d4e4008b48a6a3200459f534f9d1214f29a6cbb5175622445c1534ba1ea4a129a4cd9918d5389e45d8c73142a43026a7cd4f1c4d4d1e5ef93458ffa2eb2194c4b910060ca251bca370c754cd631c800f01a50ca625c8807065135e69a28b4a865312e43a282d506524cd49a3933f101235e29a3c32923754d1659d8b511102375a930c3eb24c14d0e5f2879117d9486e044921a865312e44018328a68307e475d4329865212e2960c03f010a4b0299fc6450bea165a7c5cf8b16dd4bce3fe8a1ea34b00448d24dbd927e4ae422f4329a66a201c1944d7d9afa1c32194c4b910121d1c3a2804f05aa20b44158dbd1a660ca437c81f11ca2141427f92f300e2021c04192b9017e050c6a6933d81ee02c2979c7bd25e54cee68d8c6b174d4ce614c829b06154cde27f86470c49) (ReplayFast.packedGroup 6 0x268c3e84f7d97da45547484cb18ece1bca64dc2330cde45fc3df8c9b1bca2d1c5a885bf0cf232c47d085a901aa2cfc2488745245e1c7c7be8b1ca45f1efc68d922f10122ac2917c233168e19e47d08b3f0e8a16fc2d48491196203547becf7d101248ba7bec3790092181416f8f7d09d2073c24480890b094cae4048b68a5bb127c38351cb8e7e3c328bfc66f1bca2d2c9bc87fd169d3796400866e9937206498b807a8cdf206403d8bad16824b743378a2319361e446f28bb499372e0c96e8bab193645fa6f2d2fd1bc945fe98b8bb4993719e48e5466f903201ec5d69317176a25b45c18b410cde2024593834316b2492c644466f903201ec5d692dd262e2ed43378b9523762eac33c823319362c2c89f8cfb22fd4c5e8dd92fd914e45c2973d32b21554b765d7937923754b4e0d686bea58306a43614c9b8ea24d9c64d51cb9d4245fe4048b58a2e34b4c224516585a61f3a872c037006600d47d2501795ba3fd62118ff49f673ecc0a690169feb052c6ab80870d524bf41cbc507072d3ece3dd827725ce141c3b24f8b88424b72759c86110ba0fa43c78e5c9ccb141c13c80809b8b17fc9604d798c06353226bc2531196046c349867116922d0c5a08b511b562d3c26b8b4b1da2220442e8a2304664e2459f85ff0e8a254c4048e831af1135e26b825384a62cec5b78dc52735292619b8c8884a7094c6e28a49268d371645e8dfa94932024633811b0ce229243499149241e288c4b68dc51cca15a2746c7471f1139968a4920f144608cc4b693890ffa469c5c88ba30e8a4e026e2cbb322e23e2c1b88dbd8e8e40d2633c11b0d221cfc9b88a6b918e17fc2bf8839209a41b2524c11b0d26468a129d359237501ee03d825318ce2d34005937f246925a63a4903490db472c91a425783ee414c12b449d8eee14549bf82d50df1094e03d8c67169a094c5f48dfb12d226f44368777093a4c5a4b4c07b18ce2d341298be91d664dfa431ca150c4d095e12d8257057608b2250c1b10672336c4b48a6a893b187450a88431cc9094e8b2807b84a601ec5d68dab094101ee9cb8dab10c620246d58803093a452c08d867114922f045d98bd714e22bdc5f68be526862d9c71485bf10ba0e1c7698a23174608cc68d807b19f616a407180e11632127c60c93670e121c7c59a4a49949230a63fe8ba69493200c24e87fd1b56452c5d58bb5175e2d6487288f30e8a288c3378b9490c74e6c5b7449d901212722b4c7fd1781127608d8803093a1abc2a6855b197210cc39f88c906d61fac3c18dbd12a91276464836b0236067c0c9845f07a224fc39f89550de612248da852d1df90f967748dc884a7046c3388c6707ca2aac5e88bad14ca2bac5dd8b7717162d242df886317b64d7c5248be10ffa0fc478a8bdf1446289c514896d0466357c47a8cb10b5215a431f880916c2038c0708253165e0cdc84a8fc9062e0ea4101849c94932eb45a487fd26ba2f7a431cb49175a389c250c7fd17bd0f9663383e5167620245b88b6f16ea16fc5b58acf1492046c3388b5318522de4452880316fe1e441fb8863144608cc68d8cb119f64bac2d48b050942127c9b38c4f16421c7c3844c2996de389c9cd43e59012319c1f28dc5100647bc08d86711f6630a45a18bc3170a2d6c86b8a2312da36141298b289853319c08d83e51b8a200c7468fb318524dfa129c36f023632e461481f720a608b41298ff506093a3671d91ef0ce22d445a38b3d1da22d2c59c83870b7e35bc59f8b0126ce3a327d9cdc51006046c33888d523763ecc8bf934d86e24d1630292c18e8a20e28c0ccfb1a1e336a6e2c11b10064de44048cb50ce23ecc8bf93670ffa2fb45c88b67166a371468f8d84a2ff38ec65a87fd17822f5c5f6838717453ece89f87fd17822fb45c88b671ade2c62683cfdd17810f9608d867118ce2e0c5a08803269a2ed478a8a231a0e30a4404896d07ca45c2683cb83176a046c338934d1e2a288c5d98d07175e19bc5ca874510120f944954d07a69a2eac08d873f26e21dbc60786f30dea3e24357848908fe07c40fc8fb3033a064c040807106e2181405c812698cf21948c0495386ea1d4441c42498ede17fc463874b107215fc4a987f50dea004414c824903f52196432939894b71d349a24865a2fe4b0463386930ce24e2c6d588bd0c92212c42782a305f60f740b6817114b62004432437b907220241bd486597062e9c5da8baf07e21e444328a23145225b468d88f51e2e2c9c6838b9527531c746354d079a0e20248b84a5b917a296a7cac5ff1f294e9e5e1888117794e96025906c89af1cfc26b53a3846220e24a9c8c70e9615fc4a953a19a1e38729cfc777270a4e76079875e9b3f1fcc6cf87ec98cf319c9ccc8011759319e9cc8c66a7371ff45be539985f64e5e6d591baa72b0ddc302900aa723003c009939498cf45fc9c892c11002319a9b3c60500921d4473086af033a064c16f51c5801e004c00889da98cf19c417d8b83175e47144018bb507e2483c9b38a23145223d44048c66a72b004450f539190024e429c9c76f1a854e463ff8bb326f322ec39f9378a71f14ac2c2538d9cb61b0a9c5c2fb2375431e3c790c6a583046c8c0515190ae45420aac01502a9356e44f8d5a9997178c66549518e5a25426d3c7411b4d15a644685689e2f223c78b51178efe2932860c36d222d)) (q (ReplayFast.packedGroup 6 0x42a868c49b040e0cf406f89df1ad5299e5b88b6f16a6299c582446388c62e0a7e8c7b70ec93f0e29485849e1325b46604e2597220fdc5b34d3f97862d445b48e1d1635333e6678ba699d709c43ba875e98cf2e245af863b168d2b6613683a0954b2e9c5d58b83087a2d62280c4b30a0128de3fe8adc8cab0fdc17043998ca642ac50a8655184e09c41cc4953900a2196401824889af1d441bc8ad8889f231c3a6937c84a701241bc80d28493201c033c66f1032019c124886504a6135c4658952849319bc12488cb00ce113c4a9c36b1b89113e3378249119638948dd424b919617fc4a98e832749092633780670bfe113c463874b1072092453593750d22092a124c66f00ce113c3a58fc30d2a303c124444f946e2024552866f1fa2113c3bd91971a7e09dc3ac919d08612a9651b8fd12515113e6a1844f0862465c34a8210946f19bc61d91ba94332f845f38b9316d22d4459b83b505b6081c51b49ad97be2fb45f28b67135a2cd49a1896f0e3e4c3a310cb55111e2d8a231cb8516aa299c583411b840e1e4417040678cde2064033811b10ca319c26b411b8cde019c08d8463077a0dac18388c706d61884204840d1c6645040fc9355232e18ac8da91ca8c430ef460f845f038e4d52231c067023619bc404873f1d06013478488c706ea118c531444984ee3732219c2f305220a6c1cd439fa09e189a15fc23116a1046e033866f208e046c34a869114321dbc7e6411b8cde019c08d88c723961dbc8da9293148a123c2be86df0c06434208dc66f208e472c1cb8ceb236a29148bd4067873e2024337881910ca094c26b836b1196046c34a8691228201340339077089210cc15f82bd1a8611940e28faa857f117c22e81c5057e0ae47d5875e886710cc3de8aa508b9112649f83cf09fe1de4728439f8cde0e7c3108448a2833a0c1bb81c70c0635343a3804e9af30ddc0e38d78889319bc1cf88cb1fa242bc2248e3306d6374491481f921c20c1c038816b08c91126337839f1196026c8dd439f8cde0e7c8cb84490c9618746cbc2711f561d8a61dc8bd22e10e7e404866f1b2e112434a8fd1073e46d43118c3b086247fc7c391ba9b2f22f4973884e9057423c37985698a4a01c2224c66f0892232c7e886212106123c2b485050b061b9436f81c51056423c0384569a10631148a085690c5118867e8864b232e3eac138844f149a18846cb44499012495c33784490cde4a5c2188d430ef64a6294bcfd1251646ea61dcd5725163e341d187591875495e337814b0c4e191c8cb904f089e09c403183a0a11f1bdc15086f288732f045ef8ba316322cd421c8b6699d70e5c0a592571aae02021cbc08701120e5a295c1f90615112645e864919d6112404d83cd215614ac62986e50dbe467430181c8885f10bc847526d96ea2e245af8d8516591f865be87e1172147fe95783a0935b2f7c5a78b91166a26b45b347f58fea1fac15f82f2a2db1ffc59c515789d2139c2938584a2674c845bc512f82e23bca83fcb8316160ce45ac50778e8e0dbc12b4fd9970633045a042f7807a0bda7a5d31317b62cbc3958b9c9d230cbc19b8b1c9ccb214c29990aa99830cbc18c4a5783ea1bd2337c80701d10e7e6a285690c550e661cf8a4c85c3330442f40e985c2206403d8dab0cde38cc1b58a571012232491481f903e2303c8e5876f073239943fe8a1f01d24e42732ca1101d22b7252bc80305c219bc1b5881900f60ef41838e3303f236ac1de8fd1250201c4334840d081605cc7da8a1995ba1ff49c84a0190024e42337d39705c115a60a28faa890707dc8ab42e185c22e9c337881900f633942b4439989060e64945439384f2280489787a50022052c1d092b31f0d03a60a6808901d2286418190771c220e4a50cc14d0162390468540e9817603a40584a018f4e09dc89749f186de1d4417b49c58792271496690d30106020483f49dba26601c21c9c14d0422495c316839309fe4a5c18349c5942a25fc3be8a088bdf1e0c6e742e190060b821f9c1f120f90c7603581f918b10b861f9881900f619bc672880905c21cfc60791cb0ede3f3437a81f103f20c749458f8700e20e642188e11010202fc685431d891213fc241852d0bde28645008a1313e2276c4e283f7070d0b86337881900f63df4672880907e6469c7e8928b07d244d4732832d063a0b845c18baf176a2c9c58586791e96430a18ecbd91fb22c4452b915085c316fc170831d17162f8458986791aa50c7618e87fd17210c767488be716362cdc06f8207218632f418e4e659f0e4a2c82b830703f24d5469f807104ee05cc05f84311cca18aa89ac37109713f463bc84ff244e40946a291ff14f618b40a691409efb1d1c9bb4e918b7e19e46a987fd163112e67c39057060e07e4062807085c316fc46a82e10c7a2e449a191551efa288c1198a6709724d3458c4de58ef234fa672c7771fa2326e37c808d0de919be337935a873f18841cf40698e3a01a2337c66f26a6206403d8c9b23761e3c9bc87771d221d743af91b504e209e461d4c9b903201ec64d8a231bca2e246728b91145e200c5c94ce597124bf45c983f319c93a463bb92fd0e8a4e143798489226a42ac9364de58cde45b440c807b262e326c51183f31bca2d44748922f90122ce21f9ccb526f247ba169c3f305a611128bfc56b22fd3a4633c8e90a2ff) (ReplayFast.packedGroup 6 0x19444aa8ec3253604549738a8300760b8c04093030ebe03cc69b42e3829209a43d1880304e607a4838865112aa0b8c08a92e723ed00ee541814904d21e8c401827303d241c4328895505c63b0c94d811525124b9c7fa8c0f00764acc01f85950b22139a171c5750a0a29fa0f4c11510d2200c13487a325ce308c80b91f6822b0524134928903d2194408a41e990d209a43d1880f24b23ecc04381492512200c841862722f22a0c95a92f70b320b8c0a1816703d2020a645c2ef0fd921a635486a7100609a497392491506200c0a4826904e64a243d188691916342e245922485c7255403882e31cb1322e4aa807105c61fb208ac95502292a0e4018f4504d121de5bd92a3171d00ee0a488031f0e203c43792af10ee0c1c0f981ed029a07341bf80390076406a3efc049203518762fd8f7a84e71ce43ef426984d23d1c0a442698292122c13441e986160c1c0f4837e848b091492f414f80e22a2c0a742698c3a09cc838864f10162a0c13480c31a16322a68cc0632081342e7d992bf1a1509a6541861d04e6202c838826919170ca48474c0fa57e3fd40074bf38ff63b8a541c2730c9e200c8c742738c3a308c84186250c4e13fc13992251d9201c45418bf325ee02040f68eba97e7200c0a58a8b23ed2a0e0438fb3029d09ce30e8273029118766078a830c3a41c4328930d1f563aec3dd931897e32fc45f98b4c9507303c54192250b3a479c27f934100e12a0e4018a83231d0d2e1a58d191601303e54186a90d4e200c7d992489507193c7eb8a8323ce13fc60792251837309c9424c0fa16e44bc98f4a8390d245c2515c733211d09ce9648df884d3052424590710c9a07e41e2887704d228ac437827300261644844442183e21be2134c42104d128ae04581490916306c84781ef04da1d248b948778846052c7c647b189aa39f2262c7f717822c647188b66885712ac23b43df8dea1fbc14dc2b901e50526401829b07be202c26283290856052432890710c9e3eac5f4932d0de9052684186250c4e13fc09f814900e23eac9a389fa885710ac61187b9260e41c2215c8030536202c771880d09762a0c215865120e23eac90c442b901613141ef832910060a6c77187bb1c261ec45f4862725ee322c8c843df85361314401928d1f664afc54583959fea3b8a14dc4c51016200c14d887d266210ac3d1887b24ea38e496f8329266e0e543228c87231a0f7a215c4c5053621f499888031dde40a43228c871846189499984ff10f6160c3dd86e5254a10aa1efc76f0242361a14dc4c5053619148418c87101628ac43b8329181e191443b84c50c4a13fc8418c23190e4bdc1ef87bb19150f7e3228c23098a420c97e8803001e0f7a645c1211f561bc40a18ff290ef131431284ff251a4a2c3bd8876981f4c440a4877b268e0202515c803098a0a6c97e918e86272e8c5158bc085371314405880306261e8c3ef8c8b1db60a6c3b78c0f1e1a0c7470986f50ebe493492f812101e50a6e04490170ca241c432689551d8616043f7829105360a646178d370101405e84186250c4e13fc09f895523f93b6e401831325ca463a6c3d39d0de9322e2628eda862720346c3880b098a1fdc80b8329100645dc9bf880f16ce441c5d18be517ae15ac5ef8bc109364d4c6458ecd133623dc6308a0b0e160c4c4114d878fee405c4018d87231d405e262928d1f664afc5459016a20f11e48b786f69bf33cd43134d8790161314194864f2662189c84186250f6213fc09f8c2710ce47f2545c64f0efe47923d8c64f2506123498d9384898b131434986a71016200c6c389bd15162f8c3ef87b09517200c6c38ba110162f743518bbf093626f43dd869317aa131485b91770ce21c742b5918f12ca26fc5458df89b0f131485b88030d26202c35486a71b0e1f7c3d89136898b200c351869322ee19c440584c525ce1f7c90a8ba1220e2f745df8b8f16f6463c4b2876f1f12270c4078b3312e64bba90ac4c51016200c3ef92e70d464d7c9b187f70ede3e247eecbdf1782203c7ee4f45a5ce463a53fc76105221fba262c8030d461a4c8bb880b0d4e12ec3388d87174226f45ea8bdd177e2f8c7d987bb09361c742b58e43098a11e453f918f1516476a721cf45133529fe3278fd7265e29fc8f3860d09fe02f40638083184e48526c3c8030d461a4c8bb867110164d6c721862f0fee361a721c80b10061a8c349917726b64d7c721935d0e4219c48ed84790fee47cc78e8c8aa6c71aa43538fb3226d37e647b8df923b54d7e401935b231d4d763fb8ba2a6b721a475a535982e2461a7b0c5f71ec14d4e38d8721173d4a8e5b292ef19b64a8c599534d85da07cc12d534783de1bd28c3cc2700e2214c14f86f48f631ec445b82e91b3d09ce0088273230e0e6a6c3cbdf17822e8c24d8d86a38f0db481a4e099c12471a990cf9f109d4c5e5f28b3519e22e42987c6eb01194bf64559330a5cf22a49554d619ac23f226c3cbe517ae2f046c38ba28a0314040094d9b8376366a966c1af08814abe43783c505260e82914cbe524522e326a6d2af1a993e5e7cb9156a57f1a9c3dc92bea567003c0098038a55f07340b5816f0b314a5e8688ee4a52702f42cd442d893610b292bc7ff160148a658a8b6317a62ef45bc919da6c62bc28bdc7ff1679440e1b7929e997b0c6465e91029a0f341c5ef51418166)))) (q (q (ReplayFast.packedGroup 6 0x34c67718099067600ec87b83f71f02224475a864f11ae1e0442983a5088206c44e491191825175e65a8bd709e6175a3f4c5fd009212941bc8d4d0112021c83687e91a622c7e58f825a9ec72f0465a8f62a2432d3c4498b4aa1e717dc6484ddb87d2376a7d8d1210b353abe1b390349cc3032c81f4a6b8a5a0c2c8f085950ccd1f9e40388091d06071c3f38d7901123ec2134ce6104d229ac2e28b27175a3abc5d74a6b962629ac57f4e6196522eec7578bbc84d335bc1348b1314d73abc58a46df96d22f0c5da8b1b17262dfc2e29180839341b40448e610dbe1b9c0b781c88ab3201c40285ff0e8a15fc4638a6b1b8a022c1b5904d21e61564274447380c605d437c852d08e64b267f58070a57f2b8c01d8afaa56719e43398b6900762d72951c6a7253717744114d758f221c746ba52938a5e30e2944d30f267d4a0e0ce812aa4eb1cfc8504d759aea31aa936c52d0cd53d762fa8f5c8d470eac351526597da19d45e64f639ec62c62926cb8916be2c4466d8b749ec72e447b18b669c9f393c5f6524997722f0431a8bb69ec72fb48aa8f62a4334b5421e4f63a5aa101a6b3cb19166a2f5c5c88b67179a2e8c5e081b121e2010c06f8f628baf2c645c88b6717662fb45e681b10bae19d46b389e0a42b46045ac81b123022da45ae889115a2482e3188d669e3b3c742654e3b87d20e6c438c8711c76482a8fecb6b110a2df28fbcb0d177234ac5c251e5978222145c251a581160bca8c8c3ad108128e609d8a38a31b2fb49a1885c87cf3e341f3839c9d4f1a442b986de996319649904a1b9436271c59e830f1c6e217431a8619025e1fdc3fe8b8f17063a9c8c683a51f0e21042468cb0a31b0c3c71b886107d20e72784c40707ee3c24511517383d64e128aed15d16bd45be6e3920b10bd457659c8b0316aa14f45a9512f968e2e245af83f71981441e9088070a1e3037c2e5802aa1db17f494950cd909a213c3bf8db899a3213c3bf8db6888f08cc7f743b183f201c21a2d18116d10b663c08d7e816b0ec43a88345088e334416c82fd17ce02d45da85f9274622ec7c84499892a126460b50998c6e4b4a841d17722322ae2824d049176134be5e98bd11a5e2f62279c4f3179a2f5c3188bb2a0f7213442583cb1b6d41a67d3906f2083018c86650179f52032442389e91ff3121c2cf4e1796fe2dc45a98b751676385c5824ff5887e110416792649b9f067435544ab895611fc27246af80e2309c6e746ab8d5600ec3574e1b8382386a7f9c03b00153e2e3a48f8a80b322dc02c4fd9859208b27d9c4af0f6a1c5a7c5c37320693dee39986f29e8b153c2ad86e69e33122c5544efb86d6395a76dc7451d9317e46d14ec381960dc42fe90690259396645d800898ab0cdc1038c551a5138e63598bc31cce3efa715c3d3117e2132713c8bd109a212c32e89e89a7f1d449bb40e98d6603a446b917081d31acc2d080e90c9e3c42250cb6916fe2d442d083a707d6200469f8bb510fa3ad2186cb6917262c6c19c81b101be1acc7138be723de38ac71c8b7f19b612844b680b31312430c2208b37074a0dbc0fb830c9c73389c5f38b1b03620f244a9864f25b2214c71c8e5906de20d459b8f25218602cc4c4892702113966183905701960a840384e3992a60f24327877d10a538ae1f48871194a0f244a981451b0f193c8434d6d8d6616845e78e670c6a354a69fcb511a7e2c6c4b689891c55345e3ff8b4499df3eac37c81f903e239442918070991741ec6288c4582e2309a611c59302ca3be4613934a8227044c2dd489ba2ba467a349c36d12d100ee401803a82432df45bc889b16d500ee090803b0d2648d2550c339162d1dd63ba8aa10fd930860fc86f48243048401d88ab2469303e00991a497fb1cd47c44af982f6056477d469382421a4c6b64121900600ec91a930b0241276e3a0858090d33b8c8768f808243200c09040aba3c202aa2edcfd916b10e662ed8b0b0baa2c42090c80d02410e5e0d882cd08890e569368bd082430e5401d8121101601ea090c03b024248d2194c8b71a2d07760ee822482430e5401d81210f6612748eb4273a5ba313a090c39504e6202c1948121273d0e56090827300760e5c1cc83950f721414610862d15f205144ed4397872e00ec91a43978ff20e5a1ccd171220a21ac8694397824209cc01d88690f723e2c9c883970296355c0408399188921a60908273007621a49c885051e3245c258fc1d904592a0e5b18335169529fe7f18cee937b0ec421f486d83ee0db418248698296108c1cf86530c4d218e10687088b5b00dc01985ad153d0486401803b246a3ecc139880b06520482354cc5903ea01c233dc67b1ff11a9e19d8bfc8243021c04587bb0eee384c90c90f10242218a351c3a9186109ce01d86a304e626f401d86a70d521fe49c846a390162192072c03301c909ce401803b10da00ec91a92e51f661a8c01d880b00f61fe413942e38eee4e1498786f884e73ecc351803b101601ec5f78bad17f600ec33882a70d462e9c7d98b6f101e2e0c56d8a5516b248b419d8823140630ac10783170632082c07080e3159a16a2134caff23022c7a0f4d253175d05269a98b9d0e4e2f6a08acbd117562e6c9c48bb880770524134803b0d2622d484c403b84d21e8c0a4880304e607a4328907112aa00ec45b8c8a807707a483882690f46) (q (ReplayFast.packedGroup 6 0x4c007801d1f0217d450f83d7146d28ce4328ae50e031a0c6b9401d90060044007801304a6006c87b8805013a1e4440386b321ee003c008801304a61c048e28805013a43bc33c81cd007e00e400e885d0e32288c8ab82330c0a20244e48cfb2075007640390ef21ee19e442e8a231a360072500c64f1516084200ec80721de4b7433c8011001e004c0e68977003a21747698a23046616ac3848c4f138320245094701900e43bc008800f0026094c00d8805013a1c7440190f70f224d22129c807002600440078253138247143a58039007e17e463d4253901240ec87780110026003c01f803913824714129870101323e0450f8a330c0a28044e44a338022004c0078a1f007e00e44e091c504a63e043a587010132202481d81cd09d220142af886510062b9487b8631112228cc4f04a019f8e200c87b49c18e0220240098011001e00e4500880718ea27242fe8c991382113c54c4c99940231d44e485fd001e0044009880721de201404e849b101240ec3808099100643dc1fb820722b635ac4c889e712e618ec4d58c0b091a44d263ac805013a201c877880920764a5c40190f714021c0404c8809207607340098011001e037c63a8a1111764aac5728683143a460411989911446411c4f08f8098eb1d3440190f714021c0404c8809207648647c088c70bea20e41b78c7495330de46a64a01897e0044009800f143e1c0450089ab0e7e4ddc51b873f11761e04379848f0a4e01bc3fa470190061cfc3808a9923891c060098011001e1c044d5836b119220e41218add0bf24bca54cc03d00260044007803913f61c044d5880721de0dac4648839100a027487b8ee5101240ec0e687250936335c4f289112122263c12485fd0bea27248f88f8093f71d3464c4701940225248e946cb8e7e1c02129c5ff153107361298809039a42044e489fb181e003c008801304a6201c8778039272a35e48e285c71f0107360078011002616f412986cb100e43bc4fd8c0f007e00e40e68f810b8e47143a58c7b8916139a0e6c253039a42044e483711356003c00880130d9627ec60788c70ffe31ec50841cda10227244fd8c0f0d9616f40098011001e00e431c812b02523a240b58a11039a48c64608c7aa10327ec607800f0022004c2de8253100e43bc01f80390b9e172c8e28a991f013a2636585bd0026004400780390c7204a40648c7493f727ec8e282530026004400780391012201440188072076027487b90ef0936171c2e78f81139235e404c888f07ee36fa6c0cc27109527ee1298edb0d9527c64b6898908891b2e12985bd0022004c007803f007218e401e8a1f13f643bc2df85c10b8a3e048e289c91532006c365812b266a068c0e3880913e2201404c903b10ca200c77282db15ca43dc19b8683111e0fdc2038e8908891b2e008800f0026094c50f89fb21de17143654d218d06348254cc74b1f3127ee40382528d9727241b890808d8f031c0e1812484a73b8c008800f00261b1c00d82530b7a1b2c9188811102a19c404e880d207643dc3c887f70ff61fe482f8a111356287c51190891a36471469485e3138243044e446cb9dc60044007801321de493c54c85c30ba2287c4e48c1313f64ad2363cee30022004c0078fd31dc616f4363881126611b1e3638ee30b7a004c008800f1fe61b2c54c9231101a1ab2365c6cb1392178c3a091c48d971b2c4fdc659226d1b2e2de8d808d8f3b8c2de80110026003c01c863913f6471492785d90bba178c9188a1f1f02272440a86c70d9636068378c128d971b2c6c046c78b2e166c36486cb1d961b1c095936105da0bbc69a49fb9dc616f40088013001e00fc01c933284a716f40088013001e00fc01c871913f602741298ee30e421c6c99b425393f6027438c85bd0022004c007803f007218e49a5801b0e3a1c7c8e289c109ce20242459077143e094c4e485c5100e43ba9a5d34b238a16f40088013001e00fc38c803909d215fc7c084e713f618e4245880310ca287c35685bf0b7643ba9a5c9fb013a004c008800f0e4a270440390ef0b8e173c7c0844f139127ee0088013001e4d2c40289faa697003c0088013007e16f438c881121de00e492785c309ce122c50f5337981e4714999c4e709d2122c2bf8a1f0baa3e02998c0110026003c01f8039249e2a642bf873909d14cb674188cb1df20dac41c53198b7a165a988c081010a020c445889721ee2844983c7811319422663182d9010a0204041848b262243bc00d8f8126324224036806f0f161abc6c486f90e321d243a2809d1fe63b940fd8ee315ca090c4bf889f153219cc04c8991069e4c1c4118a231406387c6158d852643203c5095089a6320214245803f0072161484484e50bf21ccc7f985090eee1be4732936aa63302140408083091636e4847878d0e8a1be477181f918254c4679485e70cc24222631c5f318c54c2e7a3898ea60f32ec3fc8a1f0466020404280830b9241ac41187f7238a1c6c50882d9181d4bf6009800f0022284c5728639007a00b442e83e90f1e0cac69e8813013a1e44607876f0eba40042848f0d0df201b43a1815103f60bfc1ce52f780d609c47824d3d8ef634f2973c00f00260044445888910fe4b9604c8f8107ae28428ecc3e91b9a09c48ec807109fe3eac3ae51d987d201b4945913d23b14b7e3fb8ee2a5b3015c969c81521dd) (ReplayFast.packedGroup 6 0x4bf401e8013001e004451f8a1300160fa431c824301320d8487b83f113221e3c3c88c0f19d6373400d8433102a0cac00e8039226201b491c928b227a4a041f3904f073e18ac1c0816d0d561d644ec81248017004c0078011147e284c00e8ee300363b941218099069e1c8c0e6836121ee222c4118a03126e1bf401f803912fa4b646078f81182643bc016898f001600bc24d814e805f1bf41b0801d001e00440098ee300363b941218099069e1c8c0e690f71116208c501893712fa28fc50992d9182643bc016898f00163e04607803f007200bc0a7d1c513823f4a017c36121ee0074771801b1dca090c04c834f0e4607344458823140624dc42f879d0a8a004c008800f005e25dc430897d147e284c96c8c1321de1a2c016898f1f0219c450588f7007218e457289c90ff2287c643864524c617dc31289ab0d8e13fc3ff814f1421304e009800f002228fc40a8a1295cb010c0c44a3f803a3b8c00d8ee5048602641a78723039a0d8487b888b1046280c61582071911281e19f8e86938317cc7cc4361803a3b8c0098011001e0d847e948698eee3c2a1b0c01d1dc60d8489b473b840e282c62587230e110d865348013001e00441b0801b1dca00747718723039a42dc04c834f1046280c1079089238a00ec57288ab1f0241ac40690ee86c30d841cbc24301310d8600e8ee3002600440078435112e22844348a11181e4c441cb865923ad006e1b089c10022004c007873b143e006c87b801d1dc607344d581f7140e40ec51f880b101a27f404e90ef1392037c5f990a523892fce3908c9519e928fe1218396940f006c40790f69383006c87b82430132007477180130022003c19d93208e7700743fc8ee2872f026400e8ee300260044007889710d222845088c73181d0d8600e8bf285ef270483d401b803a3b8c89b82f7140624dc42b82430132004c008800f072e284c1b0801b0e760fc44c88815102643bc04e87bd0f2230ec34191d9131d1cee008800f00260d8400d839714260bdc5018937003a3b8c12180991116204c662809c86c30bdc501893706c63e0400e8ee30486026444580130022003c3448a0706c11a261f8904713210d861b18f810026003c008839714260bdc50788f5140624dc00e8ee304860264445885706c21dc463989ab068e1cec572802d25a50e5e1b18f81003a3b8c1218397013a1a246078c7318251cee4608649001621543f683a5147d1a2604c83f7003a3b8c19d81cd12f90e5e1218857061e10c417b8a03126e0d8c7c08735072d10be3be9314872f0074771809911160044009800f007e00f438b878f102235dc61d90ef132219c434190d32532263a1b0c0110026003c01f803d06c10bde00e8ee30486026444581cd0026004400787f714220bdc19d88230ff61c644d581f727090bde0088013001e007477182430132222c0e687f714220d8c7c088570072284c63a842f1026205404e904721de006c17b8ff30e922b9438091c486c7007477182430132222c0e680110026003c01f803d072e1e3c1b187f7142231ec19d87f91046287c38c87172112027439091c486c7280c49b801d1dc6215c12180991116326470f83970e7628346af820f0d6607340098011001e25dc0178639007a101c4308a1307d20fec1fc832b102a204c1b190ef0d5602744e486890f2206c448585170d86434c4d7856f220a41ac5724c9984860e5c39d8a03126e1e3c00e8ee30132222c42b80130022003c01c803d0cf219d442d90ef131e4b64408800b086202743c88c0f0ee21d743af84ff227a09ec079829104a90e5e00e8ee3226e090c61b801d1dc6026444581cd002600440078039007a30ec5118a29197623d463d833b07ee1fe441187fb143e1c644d581f713fa09541cb89c898f70074771824310ae004c008800f142631d421787fb13560f2499d4c75803a3b8c1ab8c129877007477180991116217261bc01d1dc6026444588570026004400786710cf219d4877898f102a40ec2188253142230dc6bb927d132130de00e8ee30d66004c008800f145223d43fc8d31143d2b7644f8cb2848700747718243182529be6db8854848700440078013003a3b8c121913694670bc43a78dd28e77094c56e43618e7629ba129d2df003b004c008800f04a6006c00e880306c243da4e0cc3719a10d86446888f11024b9208dc7771c4d007640190f706c20264404903b07ee0044007801304a6006c00e8ee5066e046a00ec01d13560d8412980130022003c01c836f0e8e0bda00ec01d1f02270445e91d293830044007801313820d8404c8a331dca0d0c40190f706c202641fb8ee50022003c00982530036046e402811b013928de10382e09467200c87b801d1f020044007801304a6006c404903b100a02743c88a3313921d1c9be4a33900643dc1b0809907ee201c877801d1f0207340098011001e037c70e87ff12e225b450889111446287460e898f187626424dbc9b70e190d864018a37003a3e04465880721de00440078013039a43dc5198e8310722724196837506c20dac772903b1356037c402809d21a2081c8e2831b12e224444008a1d2616287a54cca1d0d063a2a519c80514661d148e24a33813a43dc00e8f81100e43bc008800f0026094c00d81cd14661c04944898e9467027440390ef0022003c0098253003607345194a378022))) (q (q (ReplayFast.packedGroup 6 0xb7e5e1802f0d661b7c1868e66839f38e43188bce81d335142909186816b1d4469f8b5119a2073c5da8807101217e49d188bb117e0b7c40280b5009235340448d691f2e165a05ac1cf176a17e43a888051a7e2d449d188bf172622ec5f3887d10122da44038bc319a22f6458d80b501d2128216fcd3f057d02d65ec81b11786037c2e5832f157629d45e78e6721e2354c4dd89c3046618dc082897311ea27547bf9015016a4e320e7c58b1a7e47b2069c60500921d4406982df002e073c04484bd22ad334645e85ff27452b8645e88a7175619d45da4665900e006e4a986651a12211c453887d19a200bc3178e6715c244fc8f68d3110022e0c5d58ba900362c2a698d13f16022d1c5a28b3d003706c400d86be95c3254c3328d09114e399c45d887d19a200bc3178d3116822d2c5a38b45167a2d0c5a885bf15c2278480e8b3910263b42570ca23144e08cc6af85ab1f5e1afc06a8ae1167d065e1d0839b032e10c26b4cfc320d934c64048d309a6f1e4480e4d3186f2254c3328d09114e399c45d887d19a218bc4008b8317562ea45d78b59174e2ed44f08f091442289c06a893d1abe185c7d784ed172a445c3a880490c0a0b7c094816b0d5d344e4018b509a13254c3328cf58e8e07b266bc8a50ad6003a668c95320261992662c65110c9329e1ce83bf193305a40384c958bea2c7c2cc8c9118f703040404c7587860e6a61dd18d17bd30de13c83a098272d7c71a8b74981f23349744b61a1f22efc58b85cf174128fe51f8b1711b216f48858ba110223dca51fca3f0e66204487c4b1f9d96438a51fc8d90b7a442c54e8a1f93b2284e7d58a118dea1bcc0fc848d00e12766065865b0b31236640888d887330e648c149c98e6a40d24e2c40d073527063da87b78f6e002a4d5c40d001526461e880c52251020e5ae863116bd02060408082931f02142978d7a810b0d9c72b893f220d020e0428083001525de5f58b1717962d945bd8bbf0d06379c71a413f827e18aa4acc7730afa1faa4abc0cb0b39237e043827b215e103423047ad8e9a17f4404804d163e09623d5c7ad0f56002a42dc683179920d65bb8b8b16c2336c58948338ffe2f92148c29105e920a668f802c8eff17cc60346c783fa0b8234cc8b50d3221ea344c94f134d18fe6848f848c73037c6208d0f143916163c0853a844b076411244e78192129e2fb8f4e88f700b46378a1c870b1a0c1c2802c886741c496b4427806600d418d8a8c873f196442742b790ba0adc430439786e6329a1c0c5c90d7d093e4ab88df026a093a1b0c749142d0a86341921284a70dac46588388487215c45893a283db1ddc42586f303b714b447841cd884e002a055c84f0cbe383a01fc0c71ebd007600e86fd007e032c0e6806f1f521614055830524220a84025884d104a41b2055c6fd007e032c0e6806f0b0a4134416906c803b1bf401f80cb039a030c055801d03da0c143bf8829109907366dc807110a6033e297859681571bf401f80cb1f5211f425385971b7202ac18292110542012c426882509cd02ae23e904d09ce20cc707403f9f5200bc183830b1e4a16642cd904d1b72198c23e904b03da20cc00e8f970112054c99e403d811610c2017c0ab0dfa00f400b80131176229c45f88bd005e0f2424180cf0096201c01f91ff073a3bcc3bb8809104a209c21886f301123e5c522403f80260f2401e80ad007d02ae40380ab100a2eea055c013117e033c0558151900a2e2a067c03d00260f240618d37060e07e441a8db90b3102ae1e4802f002622f4453803d02a2399c89580a1117621f41c180ab060e4d541ce83e9019d054601e8017002a004c45388bf1389033e404913f019e2f145888b5f1bce00b2067c0cf161e2ea47e38b5c829f172c6a940cf805a288c5108a27046624f46af85a90b56033c6f48bad026f204c5ac40cf8c7e18c4669937b0c32185c35f8539026e11b40d88933162a25647ed847a815720a4009403d807a1ddc4bf409d8b2e16642978668807b004c01783c9108600e47f0803d013309c46dc403d81560a4c01e8173007f20a4183403d819e01c4183852d10661bca01cc64f12a500be1e483711f4e0c141838953018a02ec017829300e200e44268531109d00e61e48371060e03147d38953017600bc18281db052622fc45388090072021c613801d00e2022445d84fd1a261d7201cc15123fe10c41ce401d810a020c040801c805f0f2485990608037274c4e8893d126e3d42009c3c904c5003e0d885df0d89002e00790f70016202c04e400f803a3b8c973801d1dc644dc1cb88570016027400d8ee5003a3b8c0088013001e10d41a7803d140624dc017877700721e3c40988110ebe10c4877802d131e0b8c217913d01e500e6005809d003a3b8c00d8ee5069e00f45018937002600440078038807b006c772801d1dc607340098011001e269c8e287f92112287a01cc85f005f0fdc4098a128017006c772801d1dc607340098011001e1bf4391836121ee090c04c834f1116208c5018937147e284c00583f113222054877802f203a263c01c8c371f02094c50886890f7a476201cc02f003a3b8c00d8ee5048602641a78723039a0d8487b888b1ad2208a017c013001e004451f8a130016090c04c836121ee0fc44c8881521de0074771801b1dca0d3c39181cd1116208c501893710b6) (ReplayFast.packedGroup 6 0x4dc00d88d91ef62e5470391d70d722e0c1e98559175e19945d58a0d1abe213442988ad0c5e4c9c5da8d390cea2ea209bc01b23ae15645d786651756227c5fe8b270e5223647bd8c3d10460cfc09b48d98ab22ebc00d91d71c0e1ae45c1866517fa2c9c39483d31756227c40c884d10a622b42968bb512561ccc4148071142a05cc0b48ba9239e19d45ac912313520cfc46c84511046329450191c316dd24ae31787291756227c9298c3d10262d6419f8823141a357c6f68811174d1ae635c880b17691ae621a8559175e006c3328bab113e206470391d710ae235c0098dfb16de2ea41f88851144628945148cbb1b2623d4524892b113e1ca41a782db0f2e208c35c8444954b004c3bb8db304c600240ba8cee949337ec3c787770eba36cc13185231d1d19962ac8baf0036381c8eb86650e6a2c9c52483a507920f4c1ec83db16de2e0c6db8c27114231445da83f12222261c4c2892d126e0e246bb825d0f1e3c12524c01b0cca1cd459387330e3215645d78e0723ae0f5c5c1834f114202ac4558bb50d3a214c3248db70cbe2ea40fc86f9148a005c8f1881116b22e9c1fb91b9133f1cdc01646658cca24ae593801b23ae381c3bb8bfc817f02fc04046658036381c8eb88291b6e19941eb8b8290531e3461046658cca1a7600d87771c0d19962ac801b1c0e475c3798c5112fe2ed42edcb6f1de60fc45d7801b1142381c8eb83a513d244442908987130a24b449b83891dca35da2acc01b1c0e475c39787810b0a0c742ac88c11b6e21541e989e90ab730943fa4559803620648eb872f1c0e1e0437a81f10b0a2c9c379831d175615645c1834f101620444098bb5174e2fbc5528b590cf2288c4b6823319763f5464485a90ab603540fe8491172a1c5c23f86af0f5628e4040455b91461cb495145598036475c7f48e0689071a7470f401b80362ec21adc55b0d5509ce5938b592496292200dc2732376006c1ad893f17063e1c5b78bb31efa2c9c4018807100a20245da8871174e21945d68b59110a2ea44148d8486b709cc8dd848306b609cc33285db0e8a17fc4018bb5237620245ac825320fe2e0c4a98ba9100e20142ac8ba7175a2ebc9258d2091334b5442f466584e646ec00d83710aca0ec418245db84e646ec2418e2686b709cc8dd835b03ee006c0fc80710aca2c2c5938bab12a62ea44028bad1012492c5ac833d100e2d645858ba7199e343c878456586e243521adc6cb175e0d6c2ed8b6e86b72eac13991bb003638cc89a905710de2e0c5859355065a0d6c1b7839d16b22c9c1f490c3131225b418c8c3f0aca37a22edc27323760c141ad836b0bb50bd622f8465057a0bd22edcbb317060eb45ac8899175e0dbc1b88b27125639cc2b2c811175909ce139801b0a7b1ddc131884b02ea01c414f84731e4109ce45388bb176a2ebc4cf8777114e09cc26bc805049109ce13987191a5a229c5da88bd10fa006c5d48ae110ba135c9c286f30a7a11fc8008665011615549ce4273917e2e0c4538bb510fa09cc0178b6f1aee135e510893d00364a14317802f1a5a1d149c2937f26d62ea42768ae10c2d09ce45e8bab11762ebc26b85651a5a22fc5c188a7176a21f400d8a5515b61d149c286f308fe19945b783f11aee288c4038805101225b468d8ba7175a2d642ed82730e11199629e89532156142477985550cca3ffa26bc8bf170622ec5d788a7176a22f443e801b1bb22d0440284d68a7b1d8c9b58a5f2156199477944d79a5a22f45d588bf170622ec5d788a7176a21f400d8865175a2ea4570885d144628945138a291a36364c6af88f50e121f440fe82cd05b62c9c26b8b0b0a7a38f45b7862f21563bca6eccbab005e27a49428b6f0c5e35dc5128a271b26357c3e882db164e201c5d38ded227e201497188650ccd34b64028d2c9adb351c6bb4d2d91762e545d788a7176a21f44328bad17521e4438e8d531bb1006e4028865175a2ea471c8e89172a200c4038bb5174e006c43e88bb117a2ebc2688700803734b44018bb5100a21945d48807174e1a0c4048e891c721df4037884b18a621346db801b0ec60e9491e8b6f204609744dd892d071134b64018bb51d1238e4402886517522eb45938d6d1a5a3e063be884b1ebf314c29688689a5b2e54392887d117622fc45e8ae1175e07a45c182db0f2234b2799cd4710b93c2e7998cd69dcb1e3c771c25d0ec13a2671c806f00da3a1a47dcb83164e0b6c52a8adb16b2492c9168d85066e39cc4b7896d07520eac6498989186208fc86188fa9d0f1d143574e398ef238e424487450de538e68dd87791d1a389e4028d6c9c3f1a7c0054d6d809e2e54593886517522eb4401880710122ed45d38b592496126c34190d11ad62c2c4f289e706e224444b990910b6248f42de80d50256071c5248b829ad319d430b891310b9354e6358d1d203934266848d5305f61bcc24687ff17da35343278f2526b23bca6a9cd090de61bd4246848503ea07ac0388081018216643318f909a9b1bcc37a936b14be34fe80085550ebd34263ff877717d91fae44e85cb1ad9028e086810f014602da14dc7eb0fda15dc800829b0ec133463d287a7001529d61738efc807b022401e47518ebe15543b145258ebe1d9429285088dbf14b42cd460588363fea25ec0c702ea1662250c5fd06e20324094430d8f7e1acc5c991ef2031)) (q (ReplayFast.packedGroup 6 0x2f345ef8bd70ba6469c2eb8807272a3df45e08b19166a037c878833d040e2af22ebc1370ffa1fe45f488030bad176e06f8abd21e1175e09b87fd1722174c8d38bd7093a46ec3fc8be9100a21945e68bdf0e7e468c2eb89e114463df44b685ef226a1f822e9c1370ffa1fe44048be8893b04dc3fe87f917d220145ef8ba3093a21f446388c9115e2f5c40491a3026e1ff45c887f917d2469c1fb8807070e2f0224ec1370ffa2e8c8dd87f917d220145ef88650e7e20248d382af1632013483b8b3521a2201c5e042af900e4dd45e088031efa399c9c4849b166a49144df41e983d204dc40087f9169a09ce45d873f03d907a63c081e90e7e396437941e9826e1fe40f481f716660abc7f481370ff231cc5ea8aa51e1a22a43978ff30e8232a45f58bdd179641245d084ed04e619d42e98617138e08cc84882b1902a2efa157c1e903f207dc09b87f90dde0ac45ee87a1055d0ac609b87f90f023fa40f481f90dde1ae40fb8b3318e62f5413986ef03f207dc3c082af0f4a0ac49bf900126d50ac61e4897f251e0e742968c98855f3fa43c08e1318221d749428a45142a4004045857505e61fba139c6fd17d62e3c5b28207066e32244b68a2313c22f2c672849c83d31e04755800903d22b2442941e99d5627a429093850f023aac6548008826f04dc00d88191c0e475c13987191fe62ea41588bab03d22ed433a88890bb60f241e98b6f17063c545118cbb055e2ebc3a18741164e30f484b42af826e006c40c82731fe62ea48eb8e070bb60f245b781e9176a0f4c5c183f1074a0ac45d5867511123c54510892d071604d40998389145223d45118d1b0e322eb452a8adb15361e4488887070e122c9c15781d50e9212645ca45db85622eac00d81e9176a222409b881904e63fcc5d486750e322eb470391d70cce2ebc3c8885d1446288468d893d0e12176c46b869d16de37449258983025e4c7446cc62f0c311a7600d88190cce07a41588e0704e604dc5d68719176a2ebc3c88bab11123fcc5d4867510ba288c68d87090e0e289c6af8a21127a295456d8ef30c5e186430b8d39026604d429f846d172a2b143a48b268ccf006c158827310321d0461e8b950e862c9c5d581e9176a222409b8ff31752381c8eb8fe925622e0c317834f134e2814501893d126e21447a88b6e83d309cc00d8e0723ae07a42ed88a903d20ac45d5801b04e61c6470391d7175e227c1cc8b830cce07dc33b8749060a2fd45ca8c3d06da208c5858a0d1abe3c8c66b46678036475c7038819026e09cc15881e907322e0c5d78ff3175a2c9c3a9880f16b2492c16d869d10a6236433384890a461be45d782db0e32078468a8c5491b3006c19f82730e3204dc5d68e0723ae47840b481e1047225346158d85187e2dbc1f48ca48d3b1e2c61386ed25c1176e426884f184e1bb48f04399915a2a920f4c01b1c0e0ac45d58273026e2eb48eb83a507920f4c1ed89e916de2e0c61388a303d21e3c2ed8baf0eba148475581f7164e39cc1cc45db97061d0c4c688a9164e14a43f882cd14a60e664078b5883d3006c1588bab1c0e475c1e98b83114609cc38c8137175a0e645ca8c3d03d21d0c593834f134e282c6258709101e492a0f4c01b05620e6461e8b951756381c8eb83d31706228c4f4850b07922dbc1d28137103209cc7f98ba90e322eb452a8adb15362ebc0f4880f16b248b419d8823140a282c4968d9318960e2c14487071bc21254616439980360ac45d58e0723ae0f4c5c188a313d2142c1e48b6f04e61c6409b8bad097e1d243a08baf101e23ea158c01b1c0e475c158838387060f641ed8c270cc90ac609b801b103209cc7f98ba90e322eb470391d714aa2b6c54d8bb50bb60ac41d283c907a62dbc5c183f11116217c5118a211452346c49688f50e121c1c1c58389026a04cc15781d509322e543a48741164e44445d742b18d3a006c703884d0036475c1398e07073223645c1892b06160c141ac9355026e2eb45da88c1175e0d641968321102a0e741588b6f07e225f2495c01b23ae381c0fc8db71de523664628355060a1bb40fc8a6e8733006c8eb8e07026e2eb42ed8bb507ae0e622edcbb50f2231cc5d7439996b22e0c1fb801b11162fd41398719026e2eb48eb82e110be492c51181f70e9232ec182882306da3baa139c01b1c0e1ddc1394383915602aa139c399170604dc5d6801b1c0e475c4148f890de62c9c39185db0d722ed446c8bab07062dbc1e4897f0c5e28542968ba900e219d40b9816911ba0c1c6528b0b07d20d644728d1f04e50e0e00d8e0723ae20a437a81f10de60e0c9bf91af26d617bc23f85090aaa022c52148d9918236dc3fa88550afa27a22edc01b23ae3e2459386f31c0e20a41cc88d9176a2e0c00d8e0723ae206400488d71b6e25fc2ed48d987322e0c00d91d71f122c9c5d782db069e04dc5d687230dea078446c880f16b2492c9b48c3e91b3006c70391d710523e2459386f503c20e6440783e917062ebc16d801b026e2eb43918e0723ae2d649168c5516de1e3c1e4897f073a384c64c46b999ce263445489e90a5a14a437d81f70fe919966db8c508ab329ac4294399803620648eb8e07026e2eb434e8fe9175e0f4c42688ad176a1e4443e8bfb10a60f5c5d588291f121bcc50a8b270a5a2ea4891867516160e6482f83530e6d04de00d8e070eee) (ReplayFast.packedGroup 6 0x185c045893d2002274c7bd8d2717410a860e480b5026e1fe400b8bd517d622340098801169a48d43bb851526d62f2c82484ed1ad1004e05a92350eee04dc3fc8801016a2d3491a801303f2005c0e487bf12fe0a8446b844302d201c429188670eb9110e05a81c90f7e48d409b87f910022d3400980170542235c4358ca4854304dc3fc81c9016a48d44008b4d002e004c0fc897f142a2f2c317887d079207dc5998bd5115a2fac33a82a1194a0fa42288861060e288c51381731a36357c0388d270a5a148c5d086f30eba1ccc38c878f17ba34a44c18b64854302d409b87f9002e2f5491a8801169a25fc50a8bcb0cea18bc009887d025e05a430c8071127a148c51081519a2a2172075c8c510a9005e09b87f9016a20045a6923507062fac0e48777154a0f5c43e8b8f01d63bcc324865f1b6e19745e5827d03f220a475d871902a20b945bd82a116661d24247801722850b9652692f70aaa4002150c1c905b604dc3fc80b514da2bcc3fe83f103d22884512892d1b2633c43e885190eda27b448383ab02620e2a0a8c78f0f2229f45ee8733236903ae05a81370ff248d41eb8b8f10022d34552887d07062fac0e483a507920f6c5bd83f101d62c5c0a88b3305b60d3421f8987130a24b449b83891aee09743c78c3482a304dc3fc80b510022d3491a83c916f60fc41d28777039207dc5fe8f891d562f743a482e481d702d409b87f9246a0f5c5c78801169a0e0c5f583c916f60fc4552884707b60e9443e8777039203ac0a88b6505422ccc0fb836d043e3aac5ee82e5a36a1e443b181e904ba481a150c3a505b63f2477a898504ba24dc61a878f1aed054605a81370ff20544130c81317b9054609b87f9100202d45a69235079207241c18beb154a21f41eb8b8f108e03ac5d08b7b07e236fc24d82b081d70f245bd83f113d20f6c1ec83a50eee180435784890af21a4c3998eab0a662ccc5ee81f105fe0c0c27e82db1ce61e440408b6503d203ac514812711ea068c221413987160e2476a8139126624d4471826111d102d640380b52376072409b88011686054458085c505422c741728b4708c6092443e88bf114e2cf45a882db0362127447a8953218629cc5a283f1074a18c46988b3a893b277435f863112a62d12231cb431cda19e401d8b5085cb02d415091bb117a092216fc0df067a33ec6878e80854302d48dd874703da04dc40080b51686054458085c5237607243df887d117e22f44538b3d168e2d440d88fc70cf22ce440988651da22d14905885c82a302d48dd81371002054458e8747055e2d1c67a88a716a2201415042af917a4df2150c13710022d0c4328b450d0607243df8ed116920de48dd86b30b7e223454c8d7301aa4d4406988bf0949054609b8801016a054491742499f0214f20a8c137100202d468981c9016a04dc4008b4302a24d4439587bf100a2d244328ed105422d120a8c0b5026e20043a2880316a2201411781c9026e20045a4871f026e20044328b4516920c3c0e487bf1da21a0c5588c4b144a2174750888d167a3a0c5a340b583921efc09b87fd016a05447be8b3504920dc49a28807100a4e0c401887d17822f7c43291a326861c7c5e6901d1a3a34a2124c807016a04dc3fe8b191782092409b87fd016a2e442e288091006469c8d18d6f0d06135c5e64249816a04dc3fe8b1902a20dac12488cb1b89092605a8803234604dc3fe8bc10b8a07243df914b100a20245ef8865234e4d0c5e680df1531054640281370ffa02d44038bc102a22e8c5ef8865049220248d382af1632013486890771669092609b87fd10ca2f345ef85c1039221f438091a311622f5c27986731f7d054609b87fd016a1cc43a38b3517be2e8c4038bc10b82126c0a889bf189635ac9b74151826e1ff44328bcd1bfa200c8d140b5900e02d208dc9130c2d02d6404824902360b7c05a411b86e20f4c18380c5184e38aa05ac24904d202d442b811b03921efc8f78b85171205445c042698e8a09a20a8c1370b7e19e40e48d7302a10b7e05a8857005e21c408d81c90f7e47bc09b880510ca45447338a23144e25b41198d5f05be1d143a384d11e7a045497591a11a4e18c45958d85178d0b7e0178249235e09a64148e8707b61592124c805016a09a40e4802f023644fc2e982df0cf2215c3df91ef10e2015c511823314ce118c432921516063df412442df90ae21c43df91ef249a25b4511880522a109a65ad85d3005e2dc405a83fd0392046c5dc888d227e215c3df8137100a21948a88e67176e289c3188d5f23ed02d640280b4843f07dc5fe8c27108a087a05ac11b039204dc13480b51549073e0cf86aa816b219401787bf10fa22fc4538bd9229a2f840e782df174a1d1405a82e510520e942b28e8684d30c3c55288a72655092655a826883d3223c6bb41c9826e1ff43fc880103922f8c5a58be503d2046c5e941e9826e1ff40e48be510022d2c3fc8be303d2092424e8bc8849300bc01d82490e624dfa24ec6750939174e45f8aa4893b2f9c4538aa483d3072409b87fd17ca20045a587f917c600bc5bc81e910fa22fc4538b8d17ce3c54511896d101220147be913283d304dc40081c916961ff45528be4839304dc3fe87f903d22fa48dd88050e7e12742e988c7100e37142bf85ff26ea0dac82681c88ba7127409b87fd23761fe45f4880510ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243bb802716fa2fa40588bd700762fb43b78be50286452c3bd8fab0ece41c491280cb0de2122c2cc8ba321063174393856b1722352419d934310462f7c501893711e60e7e4088bc082871ddc8c788050eee050c40c918e82871ddc3b790370eee02c43bd8fab0286002401d9071018e128484f85fd0bd62e845f48beb17ba2f546ba8bbe8287050c00443259c521472190c79106422f5a0a1c77b20e200ec3bb876f0162463c788880702862fb45eb8bdf26860c865e08ba31b324ea20a1d0750ef6009c8388f1100761ddc3b780b122961d9c1108143225908865bf8b6d16ea35d45b841438f223c440a18a251b261ffc9068cff167d050e42e8c1d0ce23c3c40488fa816303443bb80b1231d03068cb8a7481631dec01380090642088406880c11fe6465c01d8fab0ef2489406586f101620204829830b102e059c19292c30c5502c6065803b028641440588327102d0b9e0a18080857b414c05f830684431dec8cb87790d1e189c3348fad0011030600480c10ef6465c7d591cd044204fc008c2bd002108863bd9197239a3eac9638f470182006417387590eaa0044110839f0b2e48946fc85b30e2e1bb40ef439f8de2077a060c77b232e009c7d58009258e0c8404081430182321c7d688131c8202c2190c507090a10ca068c77b232e034400a8c9512a503467d5832101a2201443280cb1eb90c863bd87790cd23d744a942bd84ea3f42068c77b232e3eac31386710d1e20244028865258e3d747d5816b0ef6465c8e6802700761de43bb876f01a23c442fa92890b061ba4402887d11960894438900d043621c451187ff12da1472112cd0916a1009e3bd8fab028a009c190895320e208949638f5d192a03048168c36844b08947d581450ef60af2190c02705ab1ddc8c742bda0e218ac7da875907460e8489d819f193a16d435542259f5605143bd925f0011009e7d581450ef60af43ac862d0ef60af43ab8fab028a1de47c391ff007638440058c7d004e3ed42ab8dd11c1a20c48f0822506d61bb438b8816857b379494a40278076009c3bc8fab1f0e4a2c5048173060e0c8401e42438bf6368a118c3d3195a21340b98c2681d30af4870403f80122014118803f17920b540e48b4b106617f401f8bc9094200ec11888050c9e309c074403f83922d2c4048b6309b62e341978231100a17f43f388a717a6090c5f38807177a1a0c01f8a4916620abc419403f8bfa21f48a48659196216641cf803f1095229e3f381c9169620245b184db171a17f452a8b9f100a2f6c453906b1429229e1198a2313c22f9c53593a28fcf1f9c4018be68fcf136c0e488090bfa201442b87e710fa47bc8a486591e9e031c6c047e7971a2d8c42b8b4b065e201c5de868314921d1c59844db83922d2c85e88328943031c32885988903201c1bb87e68463136c5f290bd0bfa136c5f2932f179207245a5880916c61204598833114aa013c87688050462128406388a7184e1eec37c88bb1099229e43e88bd114e2f4c5f38675149108c62408b3103922d2c4048b6314aa2e7c4028bdb046225bc6258d6b229e2852118cb8d16c62cc41988bdb040e32241184a6f874a421a26dc1c909b523a61f48e5c8fcf071c6bc92830fcd128680f9008890317f42cb8aa90e8e423c87386f2839317f4064859b14aa20240c781c901920dc42fe89fd1f4e23a40f98081090212f403841c983ee07220c7c0c906e2013c761818f091a3e9c9ab8308831f12841b885fd1a82063c876911501f129ae453883294cf03247dc4a559db60022524cbe717b62d8c81590d71487347c61f4a15900e2ef24eec5fd0c9e3c9406390869307103c22f49338bfa0022495c74d06ea298c46482f10bf21eb40458d9e92270dbc2fe80c920de46a46f1830892032cf41fb8b5091f72d7c9598b5a91d30dbc60648bb82e20a7c18183dc8fdf1b0c69d8cfa8f77429c6dc878d20890b1e163822a8cab1e4432a47b98dfa2cf458e8b511da21ae61fb8a368d5f47045ef469d8f721eec0054667a2021b8a32ec49b1f462592324cb2b0d062cda318d0bf001117be8688b428baf162c00445d3852a30d21a2cb7f16360d145c945bf87fa31022bccb8707e22dca2b2c0b1010115668ae8b688a7b106423044f3a0021d8a26bcbbb0d062f1a0edc1db109512965a88b01167a2d1459d8b4316721276341918085770b2415d87ec87531d042f741378a62018c65340b58ff62c7200bc65921b5004e1f683ef075243aa004c0b5246a04dc3fc8801169a00241e98013002e110e3bb8eab05c615621ccc5591d550a860d883391e15072605d8900801302d491a8399184e02d409b87f910022d340e487bf246a005c150801320921efc1508bcb1c122f5437c8559001227a446b84891372202c5d086731f7e2f721ccc0b5026e1fe491a8801169a004c1ed91e11de50a8601d88d71bf5004e150880b0542203c09b87f9016a20045a681f7166607245ee871f08860a8491a801316f62d9469489e712e64bbc1cc8b8e88871e3c05a9235054200ec09b87f900262dec4008b4d03ee2ccc0f881f903c207243bb8aa526d61d7c456827b171e022c16d90010de61c644078b65066e202c5ee937325dd0a8600980b5026e1fe44008b4d03e207e400b8bd5246a07245f5888d05421e3c3c88bdd0eee14549b5875f17964124276827b0cea) (q (ReplayFast.packedGroup 6 0x2ee05d808081f3053404040ad815a0202050c0a10101005600a80f88fbf2cd44a88ba28ec32c6459a8ccb1745199e14a8760896f00241afc7770fbe2e443b780b117d212dc1af8be517be1c6c03d86670b7a17ac2f28b1917ae0d444118a03126e2ac6406809c8ccf0d7c3ef80b100f63eac3bc87770ede1d9c554848b101a2e8c5f484b717ca2f7c38d934311a2199c5eb809d1323351c67146678cb63eb40b586668fbf0d7c3bb80b11f5600243ef85e513b2463a3efc35f00121dbc3bb80b10fbe2f945ef8fab0ef21d9c5588bd717d21c6c5708aa908f2122c5d1856b19c617744fb8da51976133c41189910082463c19681c11a812b865eb8be90e3616f42f585e713222e8c7ab8a0a95631dbc3bb880d26851f7e40691b686bf1ddc0588be915620d7c004876f0eee12dc7d587790cb61fec890893f1cc10d7e5588777178202c45f4835f163217445ef8fab0fbe2d9c1a080df17e62b845d147df8eee1dbc5f28bdf00f62f340588bc10ef23eac1af87df140624dc69b880f17d92b86004865b0efd1f7e5e08be91632174438d9055233647e43ef8b9095631ddc5e080b117d20d7c58c807b0ede2f945ef871b1dde2f5c1128ae117222ac482a4ae18eee01ec1128bd70ede02c47778bc117d20d7c58c85d117ca2f7c7d5877913222ac65018937041e0274718880f16cd26465f4871b233647e43efd18f019647721afc7770ede2f940588be917be1c6c03d8bcd1f562ac47778bd7044a0ebc1af8ae10382466c3ef8823231e0cfc4c847df97822f7c57b8a711406083c5258c7f005647cc24f80d5189e28346af8a0b19261c6c06385fb09161f7c80d81270b3e2cd4020832d0c5e1cec11f87c90d752b861af877701622fa455883af00f608943b78eef17ca2f7c38d8fab17220cec4118a03041e47cc00485fb1e310d7e3bb8b67156202c43b7877706be1d9c7d5807b1dde2f5c4078be517d22f7c38d9343013a2894004918f1b26031c8ef931686bf1ddc0588be915620ebc3b78eef178201ec5e68bdf17ca3eac0e0835f0012031c4078bed26862a6419080d50bf6049a558c77b15623eaa564c80f236d26464c88b34956b031c32d848b0b3d2ac68458008942b1a140718f649203083c6e0458d97922f344408bce844b2f345eb8673178102c601f8008813b499461d403f900e229c50c874701621dec7d587770ede027401f85fd018e0de440190df107223546c187ff17da0c845ef409d914e28643a380b100f61dec7d587790eee1dbc2c689010cb617d426d8599013a20244018171186e45245248a1504491636404858c94ef19bc5d14a6b8ffe2f322c6c58d0b7a229c50c807b0eee1dbc401914b14d62f4c5e28bd117362ee43808bd894d71dbc3bb807b114e2864401914b149216342de80b114d629d65e48bcf178e2e646ba8bb694d71ffc5a58b5116922cfc3808b428b1b229c50c80b100f61ddc3b7858d1b06200c8a587ff149116363b7877700f602c42c688a714321d1c4018f6311aa20e415f8a15a176285486b8a230466147492b85cf0cdd29265f28bed17be2f345d18b19178228e62e7870094331d1c7644a158d06345a504c85d241e46ca453c809114d259601f8b1492a71ddc40180b118bd229e0048edb0ede1de47d588311202200c058807b0eee1d9c45349019196196c2fa81c51eb5229e7a5914b12022f945f68bdf179a4d0c5d188a717ad24068a58f4b225a1ffc5a58b451da22cfc5a388a78cea3ccc67148318eee200c3b780b1106220bc3ff87e69067407424d8d4a906345244d68a1910623b145c58b3d16462d541988a36906345b474887ff0f722d22417ce2517d91f9e4808b388eaf2f5c5c881b1163110e621c8b908cdf1ffc59f4641818e17f409245b5966a155e5e08b1921a22e8a28eccc3247e16ac4b280df1611136e32d8c9488ef2ad45838b23067a2d52058c803016110ce0f881de886317d400443a38bf20022058c8090ef202c47c38fab0746136c1ce43a381620e8c3bc8f870866201c7d5803d0a3a09dc3ac8431033628e4040847710de032c00444778de21bb423b84bb1d92002228ec77901623e1c7d583a109b705a47308008886709e40f88ddf2316065a1d1cfab02e73bec00441438f2234a2058cfab0162018c0b991e1060e1bc4417813995520022058cfab0ef202c482886f112ae0022074cbed16fa2d9c5e08b3505be2c62066c46501d2117a058cf7d1012201c7d5832d06e20dac417882d0162276400440b18eee1dbc8a480cd10e23d8c9149151144625b48138395106a35d43fe91a11d924be203dcfab0162050c03d81390cde331491280cb0de229dc2cc4139900a01ee09c88130162050c09c88150eee00ec7d5876f00f62f945f68bdf0642342c004407b8162050c09c88150ede009c7d587f700f504e60a1803b0eee1dbc058914b004e3eac3b383a302721fdc01d8bdd17c62fac5bd8bd516ca1e4460e8a251b261ff45d89225091633fc5d0407b80762f7403d8be317d62f545df9225091635d45d04139874600ec0a187770ede02c48a580270c1e3eac0ab8779102210cc3fb8be315662fac5368af316f62f545b29147177e0ff471a8a231442289c119892d1abe1ff45d892250196122c3788ba1236215ac7978641171e1b0c1d681a9027110ce5f79177091649aa1d1c77716ce) (ReplayFast.packedGroup 6 0x350458d818f225934f62fa8d3d09b62c7a6a0cbc30b9e2f0c5b480df0936081c7d24249917a29a41244953900a254c09080089a770bec3ff8f3a9a631d7c3b185550a1134b672487bc98fb31f43e84d279d6a219220dc39b083a106c0054d2180de14c43fa4a4390ae0c3c59e8b4916862d143f38b1d110a290c0164d1d81ba036460b4471811611c21a2cb1b0b960d12150c3eb0541053e339814e9a27035409785649a1f4d3c4284bd392ca2f245e98bbd16962d8c9d090f09a1b173c23d4d0ba6862f7a684c7310de533fe05f8564988f311c8ff86270c56154c0054c478296311a342c685205133d677c83e699df0c240fc8c9d060d333e3fb87fb172232c459e46859076200c8a446818d021a144874cc58b9a221c6b94cc38936173c72a4393a5160e4c27f87730c9a18ac6f980f8996332c464bcdb907b2325a658cca7195b309c06583db207d329e6568ca7264532b62ce8ca7891a4a1264bcdb903f2325c1854c99890a1be264bcdb903f2198c61385950df10e663dd8c971b72193c42181f90731325e4bf8e61184d28de6568b4f163a32645a68c9716921c8c59e8b39001228dc5a88ca71a52279c62589731416361459d87bb10fa22ac967915e994f2d3c3c7835f14d222a43af8a5f1d564e142458752946f00246588b45195a2d3c64b8c99169a2c0459c8b3d1d222c7451b8ca71da248c45a34cb1995a2d3c64b8c99169a2ce459e8e91163a00ec7f98b51146e3b443c787711ffe4e12656cc992325325e64b8c99169a2c0459e8b3910222d0c2e880df10162d443f3888b08f5329e59e888b163a17843fc89e11682288c65d8ca5a2be1ca477687811695325e64c8b4d16022ce459e8e91163a2d1401d8b511116325c2e89219168e32944b98a0f0ff2269c5a08f47167d329659c8b0100762d4436a8b3c993320140048b1d16722d245808edb167e43444038b42946f2c0442b87e7167a2ce44458a371692217c511896d1882325e4088b428f732cf442b8b4b111e1ee264ac8bd05ed1ee659e8b4916723a443dc4c8b8f2a4db22f7cb39167e2c042f78b1c954b06fc005434d869a3a5a124caa5049131f66a3901c98ef231c2fa883898df1c2c15a870698cb0d647d34b77901222643a6818e96eb2334178857f1a192db665d89a680fb1eac03e871696d722dc91d4b5398de28ba4e6c8cd0f5627343d5800b05d21fb2300c601205d1046208841300152c86466893f08be11740e282ef00e12c16241887a8e1f1aec35f85190e1d22c639a8ff2915f1e6c63246878d0e0fec4304397838e23341cb467f8dea28440fc81f109b50fd61fa81a50889034e40280d284d307640fd42218cfe4b02069c0091012034a090c745142d034e0698b2116a604844578b7682432ddc0698b2116a604845bc8b3b10062dfc1a18b6b04d22c1476d8b6d21a20882134c0d30bfa09a476d8b75009e12021a1c791111e0d0a090c12116762ddc0698b2116a622be4038edb16e22db40c790d1160922662fe90a081a7034c110c80716e1034e40480d306de2cec1bc8b0506ea2dac5bb8b5302422de44018b7f10e2223c3c88898824309cc63b40d390122ddc76d8b6d18fa21f44038b7101a622bc46488c716fe21c41c38b7481a7201c5b88c7d10fa3b6c5b68b7710122d4c5bc80d316ea22c4465812116fe2c143c8916f088e288a069cedb10122d4c40185a116f22ddc5bf822116d6034c90c8b0498fb3b6c5b6880916a61d1c5bb8839100e200c7be85bd0bea17f45b88b7f16ea2c14026849b2432385c5b581fd044227ec5bc4c358c6a2dba5facd3b20d52dbe3398d5120d528b686690411b65235645e86590bea165c4279293109509a613482730e7e2df485085fd26c909a61348b7916ee200c76d880704410abe9b58c9a84432dfc4468b6d0d662dc411085c716fa1c046d58b7281a70abc40180d2855f0abc4018b7e855f04841bc885711aa17f4134c5d716dd034e5b58b7f17ea04845ba8a2d16e62ddc1398c35144608cc4038b7120d62db476d826901a504865168b7316ee04845be8747055d048641d8009089e04845bc880316fe1e4476d880716da2dc461ec71d1aa528b65bb8865187630f45168c558bfa12844ee932f1e4a309c45d808d2709235646a8da0987b17f401d8dab14c62df45bc87471db6201c74182209877244c43246b98b0602242a68d5486870d0c35c4c358cea2822069cb6f0d66201c1bc880316e2034c6d88b7e8ba71e8c63c865f1b6e174c0554c2d8d9e3d3a585c64f1fae4cbc36485f70db22c2c3134c238c9e45ac46b884a8e9f0bc42bf874f192d30361fd8dc297f71e641fc885e801b19fc00686be97eb10d48fe8dad111e09cc5bc4bf3969a2d947848b8e976b179c6d14bb1931e3e225d7cf4f0cb2031c6488c27163e4d1c05e4bad8bee166464880bc97572f5c2b58be4841347a41044b95869a3fd25c1c5c71c852c9e452917e943719e450d4a7f914a29fa23bc4771acd1fa69ca87e886430c845f64b2390ae435a28ec5a10a391fbe2e587ee8cab223c32a42a1914a0a82585c64f18452b8687d923295bb00ec6a247eba4321faa4a8c5cd17e5214644888509137177456e47b38cb2322a033c03b00cd05363d9875c8187206444d4081818602020a0c141010104ee09d8080828f051c04040b98172020205ec0bd0101))) (q (q (ReplayFast.packedGroup 6 0x24c04b874b0bfe4e54403880315ce2afc56f8afb0cf2220c3f74237846e0cdc70b4237910a08dc943880915960fdc65e423780e601d4029807700a201543988915012a02444c480030d9620240f08acb040e08da70bc8091595384623e85969c1b00243fb87fb107a2bdc5638781192e4a12442c8851979381e4478cbc9bfb0e941e9938715a537ee44b8dfb15ed24062ec85e3120137ee45188a115ce31cc5774ddf927e195c7fc4c478baa17742f085c915b62b5c6238abe9b9711e47b74dc381be0432398c73115ee20146dec7f715e514061cd82771bbe4a0407c814b0a02002c2978e209b631ffc57b4d8f95ee33963ff8ac690631dbc414c7a10ebd1cc63988777100a2bcc6c7882912fe325c26d4829a70a145441487770de64dac4188521236a36e4942451599ca14526c7c8051a97244c5794cb9900a2bca623d2bb15bd2f6657385c7174b201c56f4a3d81920022516caf715ce28661eb8ad2940317442e1890195b6032455f47318e321cc4397873315e62b5c409881115962b7c19f85cd15de2bcc04a8091012e24045058d93192623dc76384cf03c211e44058eab0df246dc6e549538ff62bca489c7fb158d24064d3887990fa224c0048a6915ed17a63fb8af689b71fe456d415da42e057225ec2710741092603d894b142d08460388ecb197d079e0a28c46807f002401f824903ce084441282bf8de61bd424681eb03ea136c0384211807e17d412482bf1b41079e40280b0807f201400481e717ce08445ec824917c2201c5e18747007e3a3450c86f50de62d445d281eb03ea11e4242848d27461c740388d8f10fa31ec47b859913ae36c46dc8dfa83cf079c004434586f203247d3906f12260cc62cd84bd24d9079e0f3833103ce0d14139824904222fb41bc85990b3614b433584bd0ffe0c1c5a8434584e62fb419880c922590cc61398bed225a09241088a63100e202419841e7849208446d88599068a0d7427f8d4b16a2032c038880506de20240f38dc2868b36c41088599049209cc5f687ff16a2032c8818393251a21e48984211900a08441248375068a36f45a84345868a084600485fd04222d444048900842300241088827145908465ec80090bfa2c6c5c981b119662f842fc8ba50b1628f42de824917da30d45e78db10bd220245b4919d088e2dfc4ea9103042219c44a945e997da2024124874d001217e42fe804d06de4d345ec85bd0b1628f45d28cb316362e4c0d88be1186a2f3c6d885e916d246745bf8211072632e4498490197c22c6c5b485bd17b2162c2f485f9147a2e9448089d1130a0d145c98cb303621ffc6468bed16fe09cc4a986711402399a6fdcbd9179e393c7f243459f3a1ffc1a24901893624026fcc9550f0a422a6f4c76f19351f5692c87af154a1f5260bcab314da305a6f2c7a30ebd378e3a190629bb3154c80086f89acb0ccc6b24cd5910232f64018afa8fd300ec551466d918a39c212dc06f00d619b20f3c03b04e609242fc8a63196a2e4c5ec82ed17da1d345b4880717861fa458d85cb01be0ce48ce81b116fe440c5a88cbd07d23e3c77c859b08fa03e40f391c904b607f40208cd50635370e3a68913009a4d3215fc24906de0afa6d9c0f9074136c601d8db31b622fb26d9cdb31b86378c4328dd920e1378e01d883b15e937660fa868c9b8700ec41d8dc29b6720146d88db29b8b293c0054dc384922bd26dbc5950b1e33ba6d9c03b15e936c632780089b5b1cbc7f94c438296310a186c5e7222a3ca42cd8aa90096020403884a906193286205922709fe4a925cacd691935273e77e86ab0c49252e3998ff28d1b01ec64d4653992e4272239c0cb184d0ffe2458c97049f16740658c27194221520f6c77704c607b4755884b08e61d245224189a156060627f877d0ca6403a09fc17502e204fc283856482c319140a5815d8d2a189a02fc72d1046283c47a8a03126e282c6498043199205744cb805f00ba058442f886103022e547a18a0b1926010c396805d03ca305428d823f1282074c01141618e5a208c50189371416324c502892d008610041f883ff07fa3bc44758079031207944e7894b0a3608fc10981d30e0a126c24a885d049e1a320aec15d02c2043a6cfc0bd0b35366600c8d309b07193c4294d819bae3cea6bcc29f02e201c26b4c1eb03ea01c4173925e9aa31e9c3af826b226135061fb802c8bff17fc1294b15962a2e345b18cdb177902fe18080bf1f561bd269fc0f30116400262fd3850eee297c3798d3f0ec52cde3a28831a70a1ddc9b586f32002122423f808b01e634c2124ca5504910d1685e8bec86632c6c5e18b6917262f6473387eb068a00bc5f6430d8a52138a124c24916362e944038b37100a2f8439288091a81092600482491012063c6a84249849220245b48009031e2d4459b8331100e2f645d28bc30b8e2f9c395856b18be20145f08207093620c418686f9193611e47338f30861b2cdc5c982db0e56078452f82390ebe000c3c789f70619359e2cc8597018e309c8544c5f901200240c790bd18bd32ce6598cb49aab03246774cb384e647ba4a9cbd917ce47bc6594249966e254c5d28009100a2f8439282491012063c58d88071a8135461398c5e9a9709cc7c84d499bea1ef26a3c6f9090a0202124c24918bd35164048953174a00244028be1100e09245f68b370e56) (ReplayFast.packedGroup 6 0x1d246d1415f83962b2c0af89231992083c1cb8abf0e962bec95f880d15be43c457387f715ee22ac17b474b83962b2c1fb874b15a52576444887f110e250e573878795ee1df68238aee8e9708dc3a58ac282bf072c56582371586057c1cb8abf0d8a2b7c4068afb07ee2b4c3a5cdd112250e5e50683bf072e283411b8ac3077e21e4577853b1225168e0a08070877f016411b8ac310461fec38c91c7158d057e03b807500e601540288053132e0efc57d880d10162b7c48a86c5157e057c2d1473195ce19cc73a45a3846e2b0c2d181f71225057e3b38059012a025c1cb876f15de1c6c0af87d2872f08dc561887915de1e0457b8895112e2b9c1cb8ad28d8b072c56580590122024c6e145698efa17a21dfcd5f03962b2c40c8093012e0fdc56986c515ce222436192a90ce208c433a862f15be2b8c4088ff30c4e05143128731077e15a2398c6250c4e051411b8ac3193620ac0fa91fa8d8b072c56583f70d7b2b4c318c4130bd1168e11b8ac30dea1be438c87491b9511962fb90df018e2c7a209c8c5078641ec09b884e8397072c4894363913e22544448aef15ee2bec3c08c848597024c04b86c50d7a222433992be8397072c11b8ac3001207dc53342318ce619e495f41cb846e2b0c40a81cb043f0d5c4b441cb957e204c56b81cb00b208dc561809100ee01d403980550126014402989150e4225744d28917021e02cc8ef41cb83962afc2e8898a839708dc561881515be17242e18ae703e62b6a02cc5a315ce0164569833b1596072c2e4898a8397072c577805915a60d1c563832d046e447c56141cb80b22b4c19d8acb1316087c02c8ad3068e2b1c19d8acb0b462b9c451832d046e2b0c04980970cf21b0c4eb81cb0e4e25a456b421f80b22b4c19d8acb101e2bea02cc32d046e2b0c02c8aef0fee2bdc11888ad15f60b2c565833506822b1c55f87310f22087c57542cb846e2b0c3fd8ac703ee250a0e5cd93039508c619687fb158e08c44d441cb8c623d5202cc913046e2b0c0e585e9116e0f4c4c08058839708dc561832d0b460b2c55f8341159617a417891cf07a6230c4ba84650826072a165c2cb15961fdc57b8a3d239d0b2e57d85a315ce1d2c11b8ac31f160cb41878787127e17a417888c312ea119462d81c1037616041b18cab05951e1e57d85a315ce1d2c187823715860bc419687f715ee0f4c461878708ba119495b8c5b037614a416583628e9708dc6e88ac28e63221c11b8ac31f162b5c3938095012e1f444fa8937183a00248d58ace8b47168c55f83511431168e2d189128c631e444098aea8b4708dc5618349801207ce06489fd03e6437a11bc23715e6168c1a4833f069e0d4c5638acb15a62afc3a58adf0c6216f42e185cd0b92280456d8ad715ce377c63246318e962b7c11b8af30b460d3c56986310126025c5d28ae7111219e436189d71b261fe43988adb0fee2bbc4a48af6974b08dc57985a3069e286656989f987ae17a2398c63100e601d4029807700a201543988915046e2bcc3918095012e1e443e8474b846e2bcc2d1833f102a2b2a2d1c23715e6168c3a585e88b4718c4039807500a601dc02880550e62245411b8af30e4602540488aef110e1e447aa89f713ea000c68d8cbb126e08fc41182071596417c38385a31317205456f474b8e962b1c4c58c7315cd262e3a58ac70c6201cc03a805300ee014402a8731122a08dc57987231112262c6498a0b104600242de85dd192e3b5a4c5c631046e2bcc444874b158e01cc03a805300ee014402a8731122a1c8c04a8091047e3b1c10381e11596250c569898b1bfa0f244c28acf126e21446f48ae2931701cc03a805300ee014402a8731122a0254048823715e61c8c11f820715963b1c0f086311112024c182830b06b202cc55f85e1199a208a4a1c3d322cd18c611b8af312262bec4a18aef13162bdc454863093d72524004498b846e36f24a1c23715e617a457d8943070608dc6a5494395f608dc5798ae712862b4c48988ad046e2bcc44f807300ea014c03b805100aa1cc448a8723012a025c84983d3188e18bc42692a90ece27e24a1c23715e62b9c44f874b158e250c11b8af3069e01cc03a805300ee014402a8731122a1c8c04b8c930006262c4fb8dfd13c600243b38953992e214a4a1cac7046e2bcc1a78ae7113e20ec039807500a601dc02880550e62245439180950122025c11f8ec704020784011894313d6110c6fe898b1b261db44f1474b846e254a2ffc3d715cd132685b8008846f32f42648ae7046e2bdc1398aef111a01cc03a805300ee014402a8731122a08dc57b827315de1e4438f8f5513ee346c6948e1689932e944018afb046e2bdc45e87311a4e2b8c039807500a601dc0288055122a09cc57787910e3e025404b8c7d111e286211bca55100e2b7c11b8aef19aa01cc03a805300ee014402a8731122a1c7c0498ad709922b9c2ff8d75186a4afa264c07300ea014c03b805100aa245424d80950122025c4018afb0f223d5463e89f715c63694432933f08f213222ffcbd915ad08ee3c88c7c846f339411b8ad3045e202456585ff15ae013c11d85bd17b2201c2408adf0b9e2afa11dc07300ea014c03b805100aa1cc448a823715a6202456585ff15ae081c039807500a601dc02880550e62245439280950122201c95389a50f8e1b2c0f0823a8bff)) (q (ReplayFast.packedGroup 6 0x2b9c6d58ad3257e0efe90c8e1686c7002402c8af304e62bbc116c07300ea014c03b805100aa057c48a822d15f608ee04a871d1db62b5a04ac2bb15be072c039807500a601dc028805502be245404a809704750aee02c880715e5072e02c8af303962bdc1398aef1c0e2b4c1168afb111a17fa116c05910062bca0e5c05915e6072c57388831979072e02c8af3046e2b0c4428ad319aa2bbc3a6837518ee00220afccb900b308dc56181cb00b2026e3a48a170011016611b8ac315ae1fec56381f702be2bbc039807500a601dc02880550576245438d81cb10f2026c02c8f890df2091c23c822d18da3dba15dc1cb046e2b0c5fe89128397072c489422d846e2b0c0fb89010611072e11b8ac303962b4c1b381f700121fdc184847315ed072e0af8aef10f2026c0fe81cb1596016404a8093045a2b3c1f589f118d108b63bc84db046e2b0c0fb886f0196309c2f4415f8ede15a41df8ad302be08dc5618743013607f40e58acb00b2025404982bb15f608b41f48445131225b431d853b158d0aee2b483bf15a608dc561874306c63e24563422d916a0aec58287a90a0208b200bc7811872005a1dfc87d02be08dc56187430136072c569888b112e2bec57b878105761994405934704590d8e04d81fd03962b2c1df83f724b626220afc4db15ce0d8c0af8ad30aba2bec3fb87fb15ee4434563455d813607f40e58acb00b20efc4bd898882bf057c46185e882bf057c2f4450183b21bd20afc23715861d0c3c09039184a08dc56182f102be388a1b1c23715861d0c43e88a3111222545698afb15ee0d8c17887811d9e30e467344138cae3db21dfc1cb1596016404a809307ee11121a4c5f7175d0b2e64b859d091a27a4185415f846e2b0c00487fb158e1d24602409b81362b3c0af83bf05962b5c1a48afb08262b4c00487f70ff62bdc56388ad07fd104e0e58acb07d61b14280434981362b3c0af83bf05962b5c0e5881910ae104c40b42cb80e601d4029807700a2015448a81cb159608dc561834915be203457d83fd05962bbc3fd8ac70fee161457b43bf877e2b5c2d28ad306922b7c4068afb111221fc2ae434980e601d4029807700a2015448a872103962b2c40c82371586024404b85a109361fec2e68817099a2b1c42b899b257e083c8358dc115ce0d2455f45a59bf6244a1dfc5a515f620341df8ade8b4b21f411b8ac31112222c43f888715ce2b4c57b874f15dd0efe43e81cb1032168440b83bf15a6228c44b88a115ce2bdc2e98aee877f16941df8aee8b4b224c44f855d8bfe2bda1dfc237158627ac57b889515ce1e8c519415f90162bec0af8889111621fc516415f90222b7c04d8acf02be2b5c2e683bf1406248c3be43bf90162bec0e58acb10222b7c2e68787144623cc57383fd0126025402c8989088a2b4c43082371586024404b8c2b1d0216fc2d38abf077e282c47b84cd0e323abc1eb8d8e82bf072c565809b159e202c57d83fd10222b7c02c815f15a64a1c2808989130a25b449b8e810b4a3c520afc09b159e204456f86bd03962b2c4058afb10222b7c3c38a2311e627e4573409b846e2b0c04d83e902be18c4569840b081a103c0058afb12ba157456b873115de0b2c575873d1f651cc604d815f07d218c456985698fee27ac57b455d87d218c4569840f15f62574205840d0016072c40c855d15be205c3c389f7144600b4571856915de1e242f44569812a025c39387d30ece38822aec95d0c622b4c02c82371586024403b807500e60154028809700a6204448a87210596208c5778a0b1406283417888f7126e357c266849119a233ac39886970aee45f42ae856912aa1d648578f93181d1cc64ae8ae71cea1fdc47286710e622bda318c0590c624a1c28089890e962b5a318c8a3112e22844a1450180b24a1c4c4878715be104e00485e70c61057e00485bd02be2b9c2ee863115ad057e2de8237158618c456b85e30825026e0af896901361404362c5bd0c6308dc561839700110b2e04a80970e361e4479f409b8a0218c443e82cb15de224c4508af701362b4a165c95d15f6203456f887d0d8a27543ea8af7208e410c573862f05951f564ae8afb046e2b0c44b889515a62b9c5198b7510e604dc3ea46c590fa206411b8ac3124e1b1455f86931b4e463a318c501046e2b0c3188adf001225d62f383968e63441457146318396016440c8095012616843c388171312275442b8445257e2b4c318873092d3057c2808059012a024c405881115f62b7c7068aef110e1af43c38989144611140168ad315c64a9427f8569244e1d74710800b0f1e310c62b83c315ed1e1e4938cbb0efb1b141df8abe8d7b08dc56185bd0b860e5c56d450180b22b5c35e8ae70bba140456988a3250e26243a5ccbb10461c843938aeb1c1a2bba280c6bd15ce2b5c2ee87f715ee01641e1839d013621f446188ad15de2bec3a5872715d6208c5018501126e2394571474b80b2025404b87211046282c3c88d9481370f0c04d813710991af656b874b0d7a1df444b88a10f0d1df602c9287131232ec3fb882315ee1c9c3be474b846e2b0c2ec85e312d1104e3a58abe82bf072c565881902be25d41fb8ad30012260456b85dd0bc62b9c55f84132356463a4c0c15f0b7a08dc1cb8ac292eb08dc5618afb101a2b7c2e485d10b862b9c4b4cabf15b61d2e0f98912872f) (ReplayFast.packedGroup 6 0x1a540cf819d033204941f388a71a990dbe0de88c70c0604ac1b78838872306f4463860306e24dd4095836f8fb606743734363877a27121adc20716690d167658fac864b1a0c16f431f83320d6a188cb5f16aa229444e8b6304e62d9a15dd22317c10a463918bda849f06ec077812684770ae41484237877a260a116c237079e08b211bc0090bf6032489184870b3508c600c8e50845b4584004415b87120e440ad8ee882bf046c71a413b8d2e1a6c0054107943a0c440164095838e180202dcec10dcd00c604a8ab30062057a01bcc7b027605da01ace2310aa0bbc6dc4031812a2acc004803115261fec544803387a6325c7794031812a2acc0af8095156608dc546833b084e002401b8095156608dc546833b00b62aac01a8031006625bc6498107155e3c1c16c81e1152e1cb46634107806e02545598237151a0cec01a80310e52340a01bc009020e2adc5428037150202545598237151a0cec02d8aab006a00c401987fb06362a244b88a3f03ee332408580b3059500de04a8ab302be08c455d803b154608b45448095156608dc546833b001200d4019803709ce43045538a9f157a4472118c009045a2a240648237151a0254559803500660fdc842897112da2444511823b154e27845518107156e43047928a9f0b7a08c2083c095020d08ee004822d03e62a22116c095045908de02d8813155508c601980370b5e00ac33c87e9157504f64e986ba812b016c4028aaa80b7025409e805b153e00c401b8ab300121fdc3fd8ab71512325c1ff9119152e2a0439085e323d227944cb84cb08f2093a09ec095156608dc09e88c502bd04f6553813d04622a2404a8ab300b62a7c3fc8a9b0bce301c64b815e827b0aec11d809515662a5c2ee8e77027a266a15dc095156608dc55788c302bd092e1b383bb0e8607dc1e88c58847708dc1188a89012a2acc38c871b0e421c8c5578a97150a07dc1b383bb127e1e0c70a423784622a2404a8ab3046e2adc11d87190e361c843918aaf152e2a143c081f71db2002211dca93012a2acc11d8a8d067600d4019803713be1c2a11dc05b102a2a7a11bc095020d08c604a822d8ff62aca09ecc6123d1025602d8807153d016e02d8abb10062acc0af80950e422a5c38d8aaf00b62aec4548da682433b640fa8db880b7025402d8ab30e361c845578a97012f1dbc6bf800880b7025c5518033006e1a0c2d889bf1896016c5578273156e025437e80b100121ffc0908a89152e3a343928a84812b025c5518035006600dc04a8ab3027a3e8c2d8413d8d06200c01f40958ff22a6c87285cd152e16f404a8da2812f025c559813d154e1724872809715661c8454b82490011057e3fb8ab6827b025c559813d156e057c1168a970b9a4392116c09715661fe47a38a9a82bf1c6c4768aae827b025c083c7f71565025e01d8abb012a1bf401a8031006e219404b85f5267e191423c8107155e1e4409e8a8102be1c344f28997180e2a5c2e784ca839722f4693415f8e3a301c54b413d812a00d48c288091d062a245468a93065e1952083c8650c8a09cc55b8107230a1ffc544410790ca20245468c77065a3d7405985a1006a00c40198a81020e2bf454b4107918e21943228f5d0bea15fc7ca8ea702d6092c7c240978dfa219401d8abb012a2a9c33c8097137e270c1198c4b12e6288c02d8aaf04e62adc08388831502015c2e583e9027a2024546413d80762aec01a8033006e257c18f8a890726034a083c5fd10122a34850843d1525016e01a803700b5025e01d8abb154e19e401980370b61025604a8ab30e3200d401b873f0e8a2abc04b8aa70a8e041a04bc09515661d1454b873f155e1d1c38c8035006600dc4018d450f221c344f28911012e2a6c9448aa30d0616c2083ca970b8e39da04bc5a10b8216b204ac0950ff62a2204ac719006a00cc01b8fa50b862a6c2e88a810b9a2a5c2de848b1815024e1738564812346e45cb85d9174d01de2318b4680eb09e41388147027a13f40384073810e022420d819680ab034c02a8a2312da1ffc192405990b62f0202acc1d11f62172029c6730b96257a00fc051003e00c4619405180b22bcc0af809515c621940e580511e8e2b5a028c09515c60164579815f10ca072c99f84791eba02cc11d82bb15be01cc03a805300ee014402a89150122024c04b849b0b9e131c4d28917020e037c70b41cb80b22bcc0af809515c621941b18af7257e08ec15d8adf039601cc03a805300ee014402a8915046e2b0c57382310b9639d44e88937145e1e3c3c88aef12560efc569409584760aec56f81cb00b22bcc0498097012a2b9c11887ef1c2d025602c8af308620164579880315f6025411b8ac3068a2b6c1168aef18ee0dbc239422d80b208b4579409580b22bcc11b8ac30e321d3404a434580b22bcc70b823b05762b7c2e2805915e6200c57d81cb01be200423d8ac707ee094c569423b957e002402c8af3197a136c02c8af30bfa08dc56183630a0208ec57788c7068a11ca11dc07300ea014c03b805100aa057c48a805904762bca280c4db00b22bcc2fe823715860de441c8a5b0e32025604a8aee89b7057c02c8af3046e2b0c5718c3b08e72b1c6d8836380b22bcc004836315c636ac3278eb508e62afc4ee85fd18aa42ac4228f251ace416405e447385762b7c02c8af306c62b8c0048eb5117a)))) (q (q (ReplayFast.packedGroup 6 0x2ca41298b2b165e192469b8a231db608cc0278b251986120457f408d8bea232c6d04067882a217202ac803007e201c402806700aa21f475a808d0bea046c8a480d104a60dd40dd883884a72cc44408b348377201c402806725120232068c08d100e20140339289011a046c02a887d100e20140338eb510061abc11785ad262645240dd85f51eba00e401f880910724cb4129832d190e19c40588ea301a222043c88e2924aa0f820ddd2891d05023602a887d100e20140338eb5100600fc8a58cb307fe16c42d785fd06ee22649ca84a1009e4bc44aa8d51011a002c2cb81bb26023b8483845b1966a220c59645af900a201c0338055100600fc2d78883162216c42e1cedb173516c601c8807177220148688bd08b5f200c02a887d100e20140338eb500722f7c5e091551632081c2d68ba30e4a330c4df8c4b062516b640288071db6019a028c051182d017e0288e6e806300c4028805e8b4f00c402886808b4b00c40288d1c8b0b00c402890068ad300c4028870e8abb00c40288c8a836f00c402881b68ab3014435140138062004a24cc03100a212622a7c03100a22b922a3c03100a22be2280c03114fd13ce028913881cb014407244db80620144593420980a2082216ec05105b9131e01880511345079601881e4890f0144930447380a200c465b43b980a20ee2218c05115990f9e01880511de106ce01881b287b300c472d43bf8062238a1b2c03111b50c4601880511829096e0188051121d09160288031121507be018805111d5079e0188051120901e6018805100f1073e028890680c3014403041cb80a2240a0dec0511861064e02888fe83030144562416380a2313a0aec051183103464028807077e47340338161001609dc08d8f5d0396200c6f98add1a8637d4650875f09fe0f9c6bc8d2d0159015602a811b100a201c1df91cd00ce17d499f8f5d0396200c01f88091db60344944848d057e326c33f804f14be35e43af87bd1bea034c79d87ff1b0212043dc411b900e201403385f5267e0efc06892891922123436582bf0cfe057202ac805100e019c76d8054815f1234378905080ab201c402806700f6326c08d90711be600a44e784ff00e2015406581f101260b9c6e7925e80ab201c402806700f6046c8388029139e13fc6f98c9b0862013c0388803007e202452f81fb0ebe0604069805524be091498d80af02c633443208d8080ab00fc3c7804f1c5e1aac6e7819304e6190402a85ef169106069468145039e355a08dc807100a019c03d8c9b0072200c40481f503f20a6414981ef053e1d7c3b18c2f1b061e3c6808db3007e034c1fe811b127234ec806411b9a0e096c3ff81bd066e2cf2041cb8124322c2201cc803007e201c40488051e360d945b3827316c61e4401c80d30106019c6d581cb1d6a0c446e38825145223d49bf8dab18aa1562041c803007e20241b28b6704e62d8c0418621111a0f5c5af40839012201c5ad8803007e2d7434180391e360d945b38273100a086c511823301062d7c45e811b16ae4e245348b588237202401c8365166e2d9a00ec01d0bf20f644f48db9197d00762fc801c810720245ae880716b60d945b38273100600fc34188050072086c511823303023c6a01cc80906ca2d9c1398b63100e2d6c78d8803007e020c08d8c9516be00e45ae8d37144608cc0c0ca5508e500e61e6803903cd046e404836516ce020c1e6827316c6200c01f887d111a213c32f8b5e810720241b28b67100600fc139808310fa18841e18e0e810720241b28b6704e62d8c4038b5b1e36200c01f811b0c5e325484390a716be42ac413818116ba020c69b8b591446165c119848708e741ac5ab411b9012201c1b28b67023611cc5ad8803007e2d743418f1b04e62d8c69b8a271abe00bc59c8805192a309c88b8b5f0eba40940388d250a9e2d5c4008b590cc2121c299447384e6201401c8c2715b9046e404836516ce09cc5b18f1b100600fc403880509da046c03384ff151601c208dcb5b16ba1a0c08d8d3687ff24ac531837505e21e9c2fc87ac86cb202440383ff11f62d7c1b28b630012200c01f8b5b1e36201476d8b570b8e02c4239922b0f4a2d743ae90910c6a13b484689ba88e7201440480b106ca2d8c8e580091db62d5c39f83ff16be201c5ad8f1b100600fc74c84c708e63df41c88c210196194477d87f5104e1662263c5c716ba28d4848878f16a511ce404916c88632e540fa81eb1b9e188c0388c7b0ac9057652f815c884f1bcc246848502bb201c4028d310ebe0efc668815d268e03021ffc80922da20241b28b6300120e4e2fa89d907231cfc1b7c95514210d960048809100e2d6c78d8803007e220476d8b571aea2d7c2fa87ff16723df44ec818f160628e45ae928914250b163928c6a837b00fc438825b22da06f4337425b8ffe2c720ded0750e4a081c1f082e109364792032c8c70e7e0dec0de88071006096c7a286b100c9096e36b816f1a4234440384065918e1cfc1bd81bd107209cc7a286e700161f5c16286f30dea0d9412d806514890d96401803f14ee03ec19688070f1e3b2c14f8e3b06ca2cd45b38bdf24aa1c941f04365865a1ffc5218364837b180c02788c7100e09cc4018089037a0e441b7882d07261b9c37187d7077e1b2c3798a5f09e50efe322806687771ffc5e04393902e180c0278481037a) (q (ReplayFast.packedGroup 6 0xe8c805405780ae200c403805500b2399c402801d007e02b44418bdf17463e844df8c4b007202c42d88725040e0c4a058c80500b20ffc00440ad803a200c403805500b2399c01c803f100a2e6c05689bf18963df45e8849b1ad616c2056cb9b01622f4202bc80300aa201c02c8e67007200fc402805717a22e6c056885d144608cc058ccc3022a2ddc58840ad91920dac4018055100e01647338039007e2024402878f016208cc5118c1310c20ef46758eb307d20be41ce845f02d619a405684fd1c8902c65cd8bd11986045458883ff031d015e464836b1006015400e880700b2399c01c803f101220140588bdf173a18d42e3817301a2274c51086bf00ae0aec0d18dda81a31e3c402801d01a22f7a0b9c17307c102c64018055100e01647338039007e02c442e8a2304663e848788b0902e72ddc00440b191920dac4018055003a201c02c8e67007200fc3c780b1174618d406889bb13a6288487888f300ae2c2406983e923560ef422f84d11f6d034631a880300aa201c02c8e67127a185c27681731c8902c6464836b1006015440380591cce00e401f8fa1070e26ec1f483fd127a034c60f812f1c32186c2768e44805f200c02a801d100e01647338039007e20145a78b47169245d431a802f01622cfc7d08387137608cc1fe893d1446034c30b8a2f1ea213b43c783c11c8902c63df8635097e4e5458080df21e2172c4dd8233153211ec769893d13aa1e7420281ef0c2e0b444d98cf2805f0164401801d169e20145a48b47007e2d2c6ba8b3f1db62bb200ec009101209cc0688803100e015402c8e67007e20146598b23144625b4058802f041606ec00e924d177106ee41a8bba803b288c11981bb04e625b401780d31012201c1058b15145223d45128d931a36200c02c8cb3007200fc00e8791057e1c746718c9718d61d9c586885306720e944b142bf81062e5a105c5fd06e248dc7d4884720d100761398059100e202400e41bb80aa00e44038805170a2e1c5c5906b21e22e0458385f9202e0dc483440b1901209cc0688803100e015402c8e67007e20146598b23144608cc01c839301620fdc7ac8b891f420afa058c0d1072620241398803100e015402c8e67007e20146598b23144625b401c8bd3016229845e88b47171244bc633901501c2082c10684311db636fc5cd40b181a20e4c40482731006201c02a80591cce00fc4028cb31646288c11980b1170e2e2c83582be81632024403805500b209cc5e980d10726200c733803f100a32cc5918a2911ea289c6af8a2312da00e436a80b114ca2f1c5a48b13202a0cbc2fe81bb1db62e742e38fdb1ae23a7c31784c70b3210fc0638a6e81632024403805500b209cc5e98803007e399c068880519662c8c511823307263e8401c896d0daa28a447a8a251db62c245cc900d14a217f42a1901519820cbc1a1820b041a03840dd8b2508621d1c1bc883909ea11e405884f3048a11bc2778193098e26f2058c0551006201429a9001016240921c9c80904e6200c403805500b2399c01f880519662c8c5128d93144224b45118d1b12da00e452c8bb917762e145de8b430f223b6c1fb854306862e5c594871d1b7e1d1c4578ce3092a121c3b380d306f71bcc37a848d03ea42ac6dc8852857f3b6c5c042539f422cfa0ddc3b32599034685e8008819f0a140f2405980b20022046c207066e1952032c96d187d016602a8809100a17d402c88c71db61cfc06780d1011a113c6fc84650de61bd49a38485053202f43f680650b31023606880cf00b21cfc46385f5100a02341bd40d180b217d453180cf00b21cfc40288a70d96297c21340cf87260162057cecb019e01c202cc5f500b23d3c45e8659015631144254059900a01643a3808d81620afa02cc80500b2200c01f880901a202bc046411b9db620147a5880300aa00e401f880704a606ec08d40af80aa17d44ec8b1f00de34cc0fc8485015e0c1420ac2951a61034602c85f5105a287c06841bb840e06ea068c805100600fc404808d8f721ffc4d6405980aa00e4401803f100e202440288d500b20dac1ba83771db602343578bdf17762f1c58983e1173a375c06f878f0b9e034c23d88e91a7902364028807100600fc02a8edb04a63d2c01c8557011a03443c88bbd12ca43445cf40d1900a201c401803f00aa3b6c1298039040e3d2c52480d1037642ea129cb2904a62cac5978b3115fe28e459243e1973a2eec5e38b1301be173c54c408d807e1634357841504a501662fa88cb10721c6446a80550072200c01f880710122014046822f07c2163435782071db6013c2408415178201646858ba324aa2c642e789b6882b081c01f93a711021a0c4b28b9f229e173c9568859136d0f86046822f1006015446585f5007200fc4038809100a3b6c058804f09020f845ce8bbb178e135c58980df0b9e287416f8a990466034c3c78a231d6634f21f0cedb10721c6402a8039100600fc4038207023606ec5de8b97161a1e4419e80430e1200e4401803f13ce312c3e38973144a08f411f80f110be078416680d307d21be422e848d215d06ee341902117322f245878dc10f2235f208dcedb045e00e4401803f100e202440280d10f222ef44b28b9f1d46453c06f833d0086173c4778cef12464502068c2072195023646a85f500aa00e4401803f100e2024402808d1662) (ReplayFast.packedGroup 6 0x36245a48d371fbe2d420cec7fb1696227c7918fe4832300cc004417389da00240c8817313d212343c5816082e7009c0b9862f1146288c33987fb09da1ddc0ce898d02a22d420cec1730a22009c31b87770ff613b40048b4b033a2cfc0e4c48b06c221a20d7c5410a7e21220ceca23004e19cc3fd84ed033a150433e8ac116a205345a4419d93aa226c0d48727148227dc2768d1509b506467918173914627544e380270ce61fec27680090c321afc35d812f034606c42af850d0a6e05cc5808c97031e27a44298c27019605da0c7c48d0f1614ca0b9c8a313aa19cc35d855f0d7e068c4e38619025e1fec0b9818f03221ddc0048db9086a288c4ea819d16a24744855848d1cc906760048db9086a26345a58faf167e122c2fd8e650b3e05c41ee419185463faa0c7c7fb13aa228c35f81a302e6290435d855f035e4dec5118009031e09f43c681bd06220adc5a88ce716963ebc59f848b1b1217ec9948b4918021e546cf8849092239f20c7cdb9031e309c038848d0a65063e063817682e7002464b86530192123416589e903f2393209fc89f1a721774256411b83620d447dd8836804f1fec2768027023604fc004864f0c5604bc31286711dfa212c0b58173091a14cc7eb932f0d92153477c85eb0d5505ce01d8b510012193c425887d1b060e948b590ab167a474459d83f11d6105ae0049285091a058209fc11b004e1fec2768b45027e05860048c970b2e16740658a110df207e40f8830300e2020442a85331cfa1f8c26986d90a96161a09fc0270ff62d140048c97091a27a4779411b804e1fec004807b168a045e64b8cac80531bc42ce40278fee2f34276807b027e189401387f71032463c0048671027e046c64d81f7166a045c0b080cb0051058640c803b15ea00243fb918f0b3216742de848b091a2e8c0388e571b5e2e44430834f0d11045e0f8800906020bfc2cc859d09161234242807105ce024c0bb85b7022e1b44306411b9032046c8c7413f9032463c09f8008804f206401d8af50fee463c00483e900f605840138dff1c520d5472b80290c9a41c40fc91688053002464d8a1103f24c3c6d6894b00e2165c29986cd1c7d009e013861f244e00a400541618012189409fd071023707e464d40d1978217945eb40258a1e0092058c6451a9d02b63c186fa80ab3e1c8ff4027829601540138f8d20e2497c77e819d02960e747c684ff1aae04fc03840278296067c92f80b1004e423c7f9819f0296497c0588027211e22c42cd841d081a189c056819b032205844088a2b24860342013c14b033e497c0cd930f090a009c9a3856481a3163c515860c8163052c0cf862724be16548478ff30296497c3138595211e1c4498640ad8c9a4abc0fc90571a6a165445886f6813b1e548b24083807600248c780590c9e45c48a283cd21560f2c58f848d0d9e17dc93940598012360c8c7405797aa2efc26e867300762f2a01cce6916664c245b2402f962e20445df80df1c3a25c448890f1143a2f5488d8b60804306bc0d4892f03250076004801d007220145ef805917ae0084401803f005e32d4404882f070e3b6c5d1403980b200e40048057241900e6004802f0072015c8bd40398042200c01c803f100a10f451182330012015c04187ff169241ac76d8b3e8107015c02a8d1680af0724004880900b2200c0178807003a3d8c01080550072020c02b920d0fd645ea041c059100600bc00e8021196a00e401f8805160e2c4c58883f7070e3b6c041405785f6008402c8803003a00bc65a8055007200fc06f80571db602743f585cb005608cc5118a1a813b037c5c48b9b07ee343202bcbc50fd62e1a010c059100600740178cb500aa201c7338039007e2ee49248b85080e289c6af8021161a47dc89f85df1db62e5a010c807003a2f0402a80590ffe2d0c07d800900423ea40648331246d00be004801d100e00bc5e0805701f60ddc01080b12175015e0178057100e2c3400e8bc1100600fc02c8bb91106015492488051776399c5de805314aa2e5a02bc807005e00745e0809d00ae17e46144057813a201c0178057168601640688608813b2324403802f00ae2d0c1b5811a80af00bc403801d0775014e3c8891f1d4900be4018055003a201c02c8039100a00bc02b80ad17be2f5c04e8933163205ac92a804d0b6a014c0fe89fb2296292204ec059003a02b402b880300aa201c01c8805013a29545d1416b803a200476d8bb2813b2f5c5ef84bf20d608cc51181730b6a0dd4531816b013905ce5eb837702d649d404e416b90fa452c08dc73f107104561378070815b1ffc0174057805e015400e8a6a805f01540178b4500ae02b4068cefb072102b602a802f175200743fe8bcc80af007402a8bcd100a01645e28803100e295453a402f803a016401c8803007e20140178057015a342c00481151d5a43c44b280d10f2217f4589411580b20074401914b00aa201c733803f101220144dd8233127a288c10d8d2f077a42c2056c80300aa007401f805900ae452c4038e6710ba288c1198039015a16f400480d121e2173c2e140d180b20074401914b06d620140588b131efa046a058d06f2356032436f8f74815b200c02a801d007e016402b914b100e399c42e8a23046602b40048fa9019217f47d89236815b200c403805500b2399c404880514aa147202bc36b00ae))) (q (q (ReplayFast.packedGroup 6 0x253c60e4371972235b498b42d79032463c3fb8009091a2cd403880cb06120d148d8832d17824c5c2e68b6d13ed001e0a887f717ca2cd40528ba314e220648c784ed001207840fc81f11d96461458c85e30fbe47e45058d9311ee4c5c3e787cd05ae157c286853706e211e424684851dfe24fc0388081014211b40ab9065000e07fc5b34371801216740658fab0a6601c21afc7f7166a0cfc40c918f001212345f288371632032418591b110de0e945c893171ac22df2105c5cd0bc62f0488a8b18814b1fdc004820b014a17cc1af40a584161fdc00480a506bf0d7c1b5cda3001102960a887f717ae0dac1058009091620648c780270c1e16f42f385fb178208940528371043e2cd41ba875706ee1ca45f2859d019625521bbc04b091647e45018a0d041e357c88e86c30922157c272835f8e660d7a1bac819231e00241aa8e571f550dc63fb8b19178220648c7800916ce13141a080df1386244448b8973141a0c6c41187190b3a02cc08586f7046a06160fb8b34814b009c30781510fee00242f38225178217ec2de8bd706d6082c40c918f09da18bc298859100c619ac0ab8169030a44a48328e53014906163fb8bd71032463c004875707022754119830b223a00ac0f882fa814b1fdc0a88b19178220648c780270ff600242c59129166a41945b384c501be26ec4e18233122224f448b897313aa283430c83191efe0c6c35d8823030a08d429b810b0622029479b436b84160544004848b10320dac2cd85f30ede3bba1b5d18f00120c4e0658faa84170544004848b1032463c1058313065e0cc6065932500e10cbe004848b0b3617cc6bf8eee862701bc004848b1afe3bbc2f98ecb0b2d082e3fb8151001236245ef8819231e082c59a87230916009c276831300da01bc19781f1061a2f0419880c901022c6450b8e7d0ba2124426a91f9163e280c5eb820f22390cc63fb8819231e01bc004820b0916183c19781f1061a2f046c48bdf166a1c8c2ce859b0c5e195c2de85fb17ae08948fc8a05140624f41078619223a00ac09782fa865f002424586f886270544004848b004e13b437c87f7001236245ef8819231e082c59a8723091607e40f88071061a032c5548bc10b3a16f42f985fb02d22f5c8fc8a03041e447401582fb8922035415fce7d0ac9082e0fb87491db105861f781331dee44420a8c7fb09da00240a8820b091605846318b4682c3045c0b0420b8416094e2768162841705443fd8009168e196477987fb057e2cfc10587770ff600240a88b4721722d445808659004e206427683d71e9a212c59e8b4b24420d443938823140a280c496893705f642ac59d825323a10bee004848d0a661b64004806f00da2c7a129c61504a50afe3fd8151168e002432c8ef300121fec0a88b470cb217dc2cb83490dd6123425380c700e213b47f54253874a30e467b838a841705443fd80090b7a206c4108183167e2d1c2e685e30cb22d0c5808c910b2e16641a480bd091a031c3d986eb0dde01c45a88853102a20447a683d7052a2ce43f38ed10d8e077a0c1c5bd0012325c2cb8599091a032c60d41518ff6206427680090d6605442e485dd030645dc55c8b3f192e44620c1c0090b7a1fec2458c070b3636e464b9329259e2d0c10580bc82a31fec276800902a2058c5a1817d03063cac42181c8841712a473e41838ff60544276802702c62d0c0c186750415060e3fd84ed004e05440b18b3f0eee05f443e8b430eba1e3c1298b4b1152230c0c187a116a22d2442e87210e6d094e3fd8b3f10fa29043fb819d10ba082e4068b50833b15ac3938a25144e364c6af87cd051234e474f876d0c6e01844f74183903220545f8417d94d200220b9c615071505ae45d86f882c7058c004415189da00240a88163992e05ac08bc117001105462768009004e19cc0b982330b5211b429f85ab1976346c3fd8a410eee0afc5a88889033a2d2c10584350306058c6c48151167e144431b8727104634542b58727111221745128a271b26357c144889b02fa040402f41638ff6290406a80091692300476888230e120cb40fe816316720cac429844b1ce1060e3fd819d1696009c3398173046632ec3bb82bf16a2222452084ed001216a42488e7d08da14fc2d58d1b0c5e36e413e8151169230047d08d37167e2884513848b127a357c99486190d7e1aec050818302b2143410441518ce600246c48b3f1fca274449b8150833b00244a487fb004e19cc0b9823319761ddc15f8b51111213b400485a9092239f41298ef31b7206745a48fa1167e1d040908ca5163906763fd80091d6e06740fa8eed1639094e3fd8b511112009c33984ed00120bec189848d0a6620f42bd825316910c4e1d287fb167a2d44013860f21562cec8fa83f1144224b41c4825d1a610bee00482f9908e29a215fc7fb00120afc1058b4b19ce26346dc829f1d6e2d247d08b3f05a31d0476c42bf801222b4642884d0577198461c420b913e1fec004820b1b120674139c727167d082e3fd8b3d113e1efc2d4849100122d246008fa122be415459f848b0e921874580419d9032208c4098bf082e71ddc27680270ce6288c0048173199e06444ea89790ff606741d283c318722cec24686610a6632142af8b51111237b442e86130f1e3b8c1c7419d804e288c0048173199e06444ea87fb13d62d2c0ce889f167e) (ReplayFast.packedGroup 6 0x2d9c06f80a90215073640c918f236e0bbc4aa919481d307348c78009090a12345b38b3517463eb45e0820b236224fc0fc81f122c201c458c81c502ee43440a08bdf10162bd434180e8841707340048fad231e36bc8c2880b087107368c78009091a16547658d1903f221bc8d88daf20523adc4068d0682c305840a88819231e00249a08eca81532494054892282c31fdc0a88157166a207440d81510d6605843fb8b67014a2e8c40c918f001246142ce8b190166010c06f810b2022249449181ff015330ac10780a88063001c0a88819159220640a8918f0fee001c0ab8b35103602942768009039a082c1aa8e5700e21234018420b90320544003880f1b5d0536004814d0b3907368c7887d17460024037806b03f21e1453391691d6e2c646d78bdf00861be423c820b039a1fc499c85950b263e120e6cba30abe15dc267899b041e073434c887b0ce247ca0e6c4250399082e58c878f101a2e8c5e09255058a32bc77f415782a220648c7815706ae40d43a18ac882af20640a8918f0fee07dc40d80a5004e00245b381a31d9607cc58c821b02ae1234038808501962e441858fad10de0e945e08b7d041646041f5896b0c2a3a7210dc819231e00248148217810a0d9c246927a834701ac037918f03ee21f4004808503e640a4026874312aa0bb475b934704aa3f643f640078d6605443fb80a5174620648c780270012001c0fb81a3091a12140428b9103e62c6402685e306a2208c5028a03125a24dc615820f051603445e089d9163e085c8ef830b10de4ce45b383a516fa40c41f581fd0716095430a880d0e6a1d0c10d8af4842f05443fb8819231e002404281f70102085c167824705af09bc21942478012091c50942cfa0ae484481881fd04a10a2e0a887f71032463c004808517222c641a880a5009a07dc10580b30196020403881d10152085e33b83570427085c12840a98b4205443fb80a517462c642f18a71004e2d9c26280df0c2a3dfc24980a9077e169a105c1f723be21bc5b38cdb16f9068e40c8151231e001c0fb86f902a21fdc40c918f000e35ec25b41618fee0024068859682af07dc3a186f68047018c2ce400782a220648c784ed000e008c0a6876f001220648c7859d264a3b2a018c7830cae00c20a6c0090196255437c81f91d9601c4018c57d0a65008e00387f702a22cd40528ba31032463c276800908f2008c01880b3019216540658593163247e44aa8a1100860d4c5058a0d11ee332475c810f0abe068c65486e88063001c011881902a2463c3fb8009091a11e43df80a5009e2cd43598ba314e2009c3fd814d163247e402183531416280c5068a0f192623dc10788f51d723bfc28685370ae226bc4d889b3123a058443791b116fa2e440ab827d0f0a06f475b803117be2bd4406925482af29c4004834500e22f040ab8a4700c209141f6828a82c31fdc0048485091a2cd45d18819231e1fec2c581e103f207c43ef851b068a01c405082a91782055c05b92670489053640c918f001217dc0a681f921bd05363fb8b351032463c0048a6710de0c2c8d88b6720f22df41d28b91134e0fac5018a0f185623d466c8fc50881008e40c8151231e1fdc004848d166a1acc0528ba30b7a20842f18b1920de35540648df906b20da47658b67172207e475b886f06162f7c5be83a50fc2456c1f58a5312d625b429f82cf125a26241c585470881001e3fb8151166a02945d18819231e13b40048be5000e1e3c0a680230b7a178c58c906f01923b2c18582a30ccd008e40c8151231e1fdc0048023090a123423c84ed014a2e8c59a8be5000e05342a08a71004e058405980c9019602043b08b1923f20744021835314160c4c64988f714223d0c77f875308da20442d28bc082c31fdc40c918f00120c2443791b106160cb45be8b91074a269c0b082db1416283c64988f711ea3f248888b6707da299c12d8b1911ce010c77f82130e0a340a011c4ed02a21fdc0528ba3166a2f94003814d1032463c004820b0046269c8fc832d1811008e40c87f702a202942768ba3166a2f94003814d0df200248c78a0b1406283464988f71856083c66483130612008c0e9c5f70b35008e0a886b305ae0cb400487f71032463c0528ba3041615045f28b35004e1fec58c80431e86009428d823f03a6291c1888941004609f41afcecb0b390b5e3fb800901a2166a012c1510fee02945d18043065a150440c918f0012162c3e482db099e13346678469004a0d544c98b67048a3b9c7fb414d8fee20648c7800903c207e40f88ecb230a2c642f1804306a620dc5058c9311ee146c3e482d6800f05443fb8be5166a02945d18819231e13b40048007029a07840fc81f11d96461458c85e300860d4c41b8a0b192623dc28d87cb05af133c26684790922167473e8080829b1d9c00486f9091a20640a8918f0fee00240528767029a24fc8b491b122c22d9c05980cb16321d8450880df073e1d4a0a6c1510fee2f9459a8b9105b60d3c0048819014a1d9c5d1918f09da1bd43a982d7134e28fc0648a6710de0c2c5b38b7d074a2a1c4c28937029a45bc57a42d78ece054401387f7103213b45018937029a2bd480e839e800f05440528819231e13b4004800705ae1be475d8fab1d96255a16bc7f7174620648c78009091a0b5c3bd8c21149a1d4c5be814d15ea0dc48b48b6706be)) (q (ReplayFast.packedGroup 6 0x2a45ea8671136a25da0c2c007003a2e84013919303ee2d9438c800917ba095c38e832d06ce2f8c5c780ad024a21bc5bd83eb085a2efc0a8841f03460d120a8c00716ca2e845ee919304ae0cb41b38b8f001207dc5f180ad024a21bc5bd83eb085a2efc0848bd502a218bc7d64151800e464c12b8367171e00240fb8be3015a04944378b7b16ca0fac19681851cbe0b3412a81fd062e05444b5418596f6464c1b38b8f130e251c8c887670a7504260038b8f00122f8c0569193024a21bc5bd8b650d660424578898702a3251c6f79190824b00240658c58815b123405641099bd2398a072c635029d02a6004886f014b032c50940a393c2347c644403180122aa41b74027800e009600e8be8800f20643fb8151231e02945d180070e5a1c9c3908b3517ca2f7c0fb8ebc800f05443fb80a5174620648c780270012001c05480e5004a032c0188b3501462ff44aa898f04162f92051c7f702a200c459a80250166009c0038bd701ca2c640518b67014a2e8c2ee80a90682208c501820f21e22f045068cc9126e20648c7860f17be042406d812482132c645eb81090eae092c55841258fee05440518b6701ca2c641a080a51746001c5eb85dd0152208c5058c4b140630ac0ae802514e220648c784ed0012035c09280cf0a821c1a0aece0310c504963fb815101462d9c0728b1901ae00940528ba3000e2f5c2ee80a90682208c50189371416312c47b8a711032463c01384ed001201e44f980cf0e161c1c18a815d11ca11ac6c5879e819f12440674031804a02cc0a887f7014a2e8c0038bd70bba02a40518b6701ca2c641a08823141a33245018c2b1416312c47b8c9314e220648c7802709da00240218ccb0436043c06d80d7036200c45ef8d6b187e124415580cf9cfa12640e880808063036c3fb8bd7174617741a088231406083c878893710321bf40678031062a239457a40cf8fee2e8c021822f0bba0d044118a031856282c47b8c930fbe08fc6fb828503de07944cc856b0945009601381510fee001c5eb80e51632028c5b380a51746177405483411046280c10790f1024a06140678b35004a0e7c5ef421b8a7e14dc26640cf8fee20648c7800903ee0d9c5c888dd0c5e1674246886f16fa0c2c1f583a5023500960a887f7014a2e8c0038bd70bba02a40518b6701ca2c641a08823141a33245018c2b1416312c47b8c93103208bc0218207187e34a41bf85610fbe0c6c11f81870556009421a80ce830b05443fb8027000e2f5c0728b1901462d9c0528ba30bba02a41a088231406083c8788bc10c1e2034932412582a21fdc013800717ae039458c80a316ce02945d185dd01520d044118a03041e43c45e08819231e0c240f081f70fbe2cd4103881117bd03963fb815101462d9c40c918f00120324072832d067e061418440e5800e009c30781510fee02940928225178220648c78009019202a45d18bd70bba13b44118a05140624f4107802b223a039406a8491199e39f41b48e5721ba03a42b2859d025e2362072c1510fee02945d1800717ae177405488231406083c49b80270c1e04940518b671032278457a80e5101647ca092c819231e0024064901f0bd64464246848519de19ac1b691e102de013c0f880ed024903963fb860f101a0892051c0a902a21fdc0528ba3000e2f5c2ee8819231e009c307800901ca2e440518be5041603240e691df044a2cd41a788231406083c40991f284172e445eb85dd16321d5c1a88823141a357c66b86111135028e40780a2839b03241ac85eb19dd028e0a887f7014a2e8c0038bd70bba02a401380e51722002440c918f02fe2cd41a78823141a357c6648a03041e24dc30787fb0b162bd49328687056e214442e8b7d0a82091448d80a306b2002440a84b9107a47ca051cbd716321d5c0219099014505fe3a1815786ae40d2072c819231e1fdc5d18bd70bba183c004843506aa395c0b0848d02ae41941de8b7d19de167431780e5107a203c57a926502fe06de40a860c82ff2e8c5ef843b001203ec88a8bc123e6354c5b7838713761e740bf893d1e0206ca072c819231e1fdc00483551cae05840ab848d0b3a18bc83283bd16fa477c59a830f17462f5c2ee860f17ca2eac4078af524ca04fc69c835313aa274c4eb89d1163208cc49e8d93126e445430c8e7b0cfa38045e0813501ca00aa0b0c3b122d1055e00487f717ae2e8c307850b091a055c5d5880f0fee2f9440c918f086a0c3c57a85890fee20648c7800901922c640598ba30bba29c42c58b350ec249fc0218a0b1406364c47b89371cf6381433e88e5132a061c1f381b682af1fdc40c918f001203241aa8e5712aa20f429d8bdf24fe280c4078815041e49947d08bc08153001c0a8881922c6203c003881902a21fdc0528ba317ae1774013860f01522d9c43a91631dde2e8c8c78009101a2f04112815701d21674335883d17be092c1ad865c81d303a4004415797822d9c43a91631746463c036806b23ba2cd48918b19101643445ef40e9891a24fc295807081531fdc0a88b67000e20648b18eef014a2e8c8c780090192032c58c89550a76202c59a8bdf21a200c64068bc0800f05443fb80a5174620648c780270012001c40d881d02ae2cd40188161091a121407480b30192032c0408b1900e2074402180a9178220346d7893f039902a63fb81511632) (ReplayFast.packedGroup 6 0x2efc01881d110261cbc39a80930142002440581ad18ba1be4011830a83a300240fc86ef06bd06b60038b1700120dfc0ed830903f23b2a049c0a1001217f42f585f70bf6094c00380310e6a2ccc3978eef10262d942de8be9035a2e3c0e880c90b3a4c3c731809283a316f431780938126202c57a41ad8012032427691ab06d20c24376936a81270fdc049418b81021662058c007067a037c08590111246080c1078cfb148e185448480508143001c00e80310e662e8439a8b33035a2c5c0218a3f0e5e009c2768009102620445b28bbf067a037c0e880b30196042c8088929124607f410181ff11ee30ac107821b188233ec2498dc1031619c402b849100a22c7c73e80a1121201bc0fc91c90c2a02c45e541d1801233bc2cc859b06fe14b437791b0835b00c427680090192166c38886eb0eb905064219109184d043667c8564815330e47794031800e002400e880b1022204c5f58bbf16ca05045f4918f006202a47578b3301d2015c086916106d2018c6db86f2821b002458b8a3f067a0b7c67d8b7b138625cc62083e9183e04dc0b48a1081d30024765865b211e165407440a9800e00744098b6510222efc4058beb00122e3c819918901522c5c51f80df243211ec5ea8645179502a6317801d000e00240718243166602a48bb80928153002406490df0cb634645084093866e001c5d08bbf17aa015c4a2843d0a6e288c4b68233012500c600e8141231e001c5f4881316ca20445df880b17d613b40048031171e40cc8c481d1144625b411986d5162e038c121918516662e848bb8057066e0432018c01d0282463c0038be90152204c408880b0012079451f820b044a08d424584850102166418580e90c1a00c40e291b702ee06b41738976846b0024379908f1cc201c2112c01d0282463c004806d1425082e004893f091a1bdc181859c83cb002406491610b3a123449f4141801207940a087770de6214c0f7c48d187105060f28007003a204c5b28811177e202c5f58009171e050458b921903b648c45ea4141800e00745c781e509da02a40b18b4d10262d944088bbf10162fac0048243069245dc5ea8037243e10f45f98a2301aa25b411985430b5207f42488e7d0e2e02f42b2878f0b3a04bc2468919230e05045bd41e5800e007427680a902c62d344098b6510222efc4058beb001218bc330864f0cc636e432c8bcb184e423c5ea80371b121bd447884850b1e16545d0917703ea21f40c28d25009e2f8c4a4918906fa3f0401741db800e2d945f584ed171e462436a896d144648840e8c407005a19c40dcc6251795043624b80939e5e024a054c10d0eee13b40868163015200740038811177e202c5f58813001236243799347009e12340ed8db900e221f442990ab187205c40b3816d193a46241be862b0b7a2f2c4bb85b908f50436054801d000e20445df880b17d6204c276800917d2463c0f890530dee1bd4245848d0ece2e8408680c906d20c2c4378b8f20660a8c7b883e302ce2dec86f862b17aa398c56886ff2321043619681f1003a2ccc4098b6510222efc0048b17147e0dfc06f8043236202cc065901100e207f414b84328153204c408801d000e00248b98be9231e35ec5fe8eaf03e2038c246876f0151009e0138777021906b60048165193e0502086c10d0012009c0d68db90cc613b46cb41ad804e1c64004810d10a642ac24686f2821b009c38c84ed26d64e1201bcbd50ce219d46768bca804f009c38c801d232600dc0ab801d006e001c599810d17421c94130410d800e00745998037004e464c38c8009021a032c50b895517c61c7c130410d800e0074004802723261c641b585fb162e17cc2f38057177e16f424580370b3a04340fc81f120e205cc379418593aa274c119893d0b56344c30c41738c5e001c5ea919309da0024031853120ca19ac5c7841f02d206c435f89d5046616a417d85aa821b0024245859d1db202de031830a806f009c00e91930e32002401b80e3048602da071c0c906da07dc18440b7800e00745d080272326002401b80c90e322ccc395872517c62f7441e831d21be02dc89180e11016234a070c7f51c4646942c040b7800e00745d08b330e561dbc5f14093862e0c640ff820301c2038c0284037800e00745b2802723261ffc38c8009162e05cc59980b717421cac3928be317ba20f418e8071019600c418491b106fd00c68c98009107a0c7403880cb147e001c27681f10062121437881850b3204342f2880b15ea024c77e81b9006e0f447c3903312ed024e5b28b17177e037c4e680f7231240cc049847b1795061600481f10062121441e831d00e2032c51f865b20e205a42b2880b22c6204407b8977033646fa018c009107a0c7403880cb0062167432d810d9022183205bc33d000e29b438c84ed0012162c245836b0bce17cc2de8bbf17aa015c06f8cfb1386245c4b98c4106363dfc10381ff046a2f74773810d021628ac37b842b035a02cc0f8859d014241c405b8bcb12360914278836482e7009c00e91930e3200240fb8c81004e00748c981f7000e2c5c5b2871909da002402681851af628fc5d8848d171e20445df81d1024a0c7462c886f06163dc40b38b7b074a0fac8c08cdb0ce225ac314892d02e62f2a0e8c01d004e1c64054c685000e2efc5b28b17171e464c51f84ed0012202c57a92191ade))))) (q (q (q (ReplayFast.packedGroup 6 0x2160118059000e02dc5b28029014a00248c2804d162e13b40b18be917ba032c0678bbf0bca32442cb8b1f010212340d1880d010a2fac5c7833905ae07f432a8be30e860542067c009019607dc0039185162e2d940528ba117ba009c24d80df0b9e37047d289c303fa25cc067848d00e212140408085086609b414a88770609033e0b28008814b1dfc0044029800e02dc5b2805900462f7400480a503ee07c4599820700522e842458f2903121672014c007016e2d9405281f71666008c5ee80590012081c06e8b17067a0784536802709da010c663823d01b6035c4a68c61185635ac694815d0f1e033c014875c81bb009c0038009256a41bc5d085bd0bd62efc02b865c814b001c05b8b6500b2008c5ee800901ba122c2468ba1014a032418491b110de0cb45c78b7b00f63c9c5df40a580120374003848b1742123423c8bd5016e2d94276816300462f740138b17153a02945df80df093643447668b330ad62f8c3a18100814b002406e800709162e84246803109da058c5f48e6317aa02dc5b280ff02022f8c052830b236221bc1d28b8f05422dea080c00717aa2fa43df8125236221d408440ff80120374242800709162e84246803109da058c5f48e6317aa02dc5b28bcb00462f74375880d17d6458c33a805317c61d0c5998207067a028c5c7875d236224fc3ee80cb0102465403840dd80b2040205bc007004600c4276816300b2037405b80ff020300240b2859c81ff00245338b1717d2398c5ea8bcb17ba122c2468ba1153a45a45c7887503622dbc15840b7800e00c45e5802317ba009c00481f903ee07c4080848b091a121405b80ff009e01c493c835918ca05b40914101820200240f881f900b213b42ce859701fe02043d886f28203002402c86ed0de202942ce40dd80b2001c0188bcb00462f7401384ed001203740fb877f230a02dc2cb810b0bca04045df40b783ee2ccc58b8ba1008602da085c0090efe05343a986f28203001c02c800901ba461458b877f174213b40b180311796008c5ee86f1029a203c5f18beb236e28e206ec05900121dfc00484ed01ba477c1ab8677019649ec7c1848d259103760038023166605d40038ba10012299c58b804300622f2c0118bdd004e02de23c8ba1101e20545f58bbf16c2424424d8f1c80b313b40b180310012016405b80dd1d763b2a06ed1e1037102de05b805909da001c0118bdd004e00240fc81f11d9603745d080ff0b3616f40db85eb18ca2efc02b80631a2a243207fc009004613b4065808100e239f440a8a7b0975037600481f103f23b2c0fb80b700b2001c0118bdd004e13b41868bbf00ae037406480cb01022a54038880f075239f45f58be309221e4442440dd801207e4765800703ee07c402c830d00ae2efc25f8bd5166602dc31784ed02c62fa40188bcb00462f7453680270b3616f42fd81af162e05cc19780ff0402081406e802b137608cc4a389d521321aec35f850d0362069c5c7824520ca26bc0c983a50ade1dac42040dd800e008c5ee802714da13b406e80d90862345442440ff800e00242cd85fb162e16f40f080311796008c5ee802709da042c06a81391496124473e81850aca1afc097810101fe186411e87c7139504e6004802709da26ec4df893d18961864385812f09220afa085c00700622f2c0118bdd004e13b401589bf1896345438440b780b2001c0188bcb00462f740048b6502162e8409c8b33040e02dc0fc81f11d960c345ea8bbf0312166c2fd8b17067a176a0c4c007177e009c27680090192020458b8a951cfa037c2488fa4816f00240b280b70df104e63a48c028217001c5b2805909da058c0188bcb00462f7400484bf021616840c48b3301c607dc0d6860d027206e633585310df106b600493051d95062624d800921a235ac58b89e50192244483581d317a9042e25f800716ca0164276802317ba29b40138009177e445458b810b0b122ccc19e8207008605d40f08cc7047a036c06b894d18c230ac6b58d2902ba1e3c24c876504ba075a0bac6f91d7e1bda0b2c0cb1f561be2085c00700b200245df9115162e12fc5b28b8f0672042c03686570a622f5400380311796008c5ee84ed0012284c3ae86f903ee2ccc3a982070f46028c5f5410b800e2e3c02c8009222a2c5c5b2862f09da058c5f493411d9601c45ea80cb021607dc37b886f0e862dec5f183ad0541042e02c934100e205d400480cb222a0dfc183405980121234242859500b24784185807100c602c614a80311a6101ee24d800907d610b48ad8b1701c62cca02cc0091b6e0cb4242800709162e842ca848d00622f2c0118bdd004e07840fc81f703e23b2c0388b3317aa05a42b280d5064e2d94103831b198e25c40218911162e41ac0768bbe80630024018918f00b241c40fc868c80b300c48c780231fe60024276805900f60aba02ccf9b142500c627680090c9e18ac0118ff302c600c42ce848d0eee0024327805902ce461a018c64f0c56479c0b281891b0d008e00e80310046463c27687770e221d72050cc3921562e3c5bd83f1042a3a12049c009109a0aec4254023900a20440038bbf01262c5c05080310e661cd45d08b3310262d94011833d01be010c2de8027000e13b400480b30b22042c8088929124607fc47b820f043633ec2498671016206e2011c093014200c4399860d000e) (q (ReplayFast.packedGroup 6 0x1964779808500de01ac1e5829f052a4c7c64d84851a61021632c8ef324620074534877701261cd405193850de61fec2468485010a35e46168d68812719647799231003a29a443e87771b12029438c80b70df2326c2468093215602143fd8ccf16a22cfc5a28b4316761a0c2e680b11e2902de38c86591de648c400e8a6910fa1ddc3778a5f16161d7c049878f016e1fec042cbcb17c602145f540b7969a2d445a28b4326324074058c94f22bd02963bb938518be297c3af8e2101821eda051c6591de61ddc5348735270a1bcc2468485215635e440983491e9e0d142de86cf1ad21292044d18f0eee362453488d70e5e3c1c3d088310eba297c1498d011b720a0404480f281071fec40c918f0eee362459f8b39002e0f5c5a58b470e4e17740418a231976454c050c735270a1bcc0fa848d1b7202a2041c7fb1032463c1eb8b4716962d443bb80a1167645140418db9168a4bdc33a878f20bd02861eb8b4707fa3074472878f168a193c217916a802f0b6400b40859de6183c42b8777010a00240498bbf0d0600bc5ee80a10efe2e82050c7911879024e0048fad0bca05c42cb8c91163e123420a40898012214c85583cb079a123441e85970de61be42ce91450e6a07ec2fb8d22805f183c42b8007001200bc58b808916f6024c3bb808510262d941fe8e35144628844b3892d127a185c3178ef3074a0e2412e875f0ec6155480086530de61be42ce8b4d0e6a0784059803905f9024e0448b7b005e2c5c3078857000e00245f4918f0126204c050815f16c902260178b170c1e215c003800910262d940448be9231e02848d58617171e36bc49e8a21080d022642b800700121ddc04280890c5e36e430b92f7127a1e3c73f408980123bcc05883cb079a17dc58f403581660bf2017c8570c1e03ec0448be9014a2d343bb8085000e002440980a3005e2f54058862f0cc636e430b8d9705ca24f441589d3006902c63bb8009228a3bcc41e90aa805f2d9442b83d7231200ba051c08917d2215c3bb80850c1e03ec052881316ca2d340048d8916f6028c6b28e35153a040c51483d711ea32345c740a390ae183c07d808917d21ddc04280a2814b1ddc0428009147e325c4bf8813014720444bb4089a32620ec30788570012028c87e91631b5e024c3b7872f107a1e844e680e9077a1d7411a80892001028e8c9881301f628fc4088b6501f6183c42b8007177e25dc67d8d6f01be26ec5c7847b127a0fa430d812f183d028631791851cc5024e43e90fd22c61dbc39787a11d6e0a6c37940378db21b6c06640358e5e1ccc5f18ea5174100c649e89ba805330e407540178f02230c41e872f1872005c01a4007803a001a013cbf51fc9008e7e586ac800f008c00384ed00122f740188bcb0052463c01b802713ca24443bb81c921722e845ea906b1241009e01b80070052463c0118bdd004e13b400480930146210c05040a38052463c0498ef30052463c4228037000e00a48c7802317ba009c2768009014307243ae8ba10f1e31ac4904093805205f48c740378052463c004803710fa0214613878b0f02198c9108c39109d021643e80091096024c32c921e806f001c5f58029169a463c0188bcb00462f7401384ed0012021459980a3174202c468a8d53177e029405b8c4b144a217401b86591e9a17945f18597091a028205bc0071666008c5ee80271a5202da052c009000e008c5ee80a317422fac0138031179613b40148085166602c468a8d53177e2d348c7884d10a618bc32c8bd5014a25245c78f4900b202de40a8b64816300a416a40a3810a00a48c784ed0012122c43440858052463c27680090eee07240038ba1010a2fac0148b4d231e00c45e5802317ba29b401384ed001234546a98bbf01460f5c7a682b30bca2e3c5f18171163e09f41e58b7b07e207a448c8133026a04c46df8a23144a14fc2368d1b1b260824289850d0f99028e0148085231e002417c84ed000e008c5ee802917d63454013803117962f5433a885d1446346c3848a251b262e84042822f231e29b442580a30e862f8c46b80a50ad601a421a85110c6e0a2415482dc8147009c003802317ba00c45e5867510ba288c68d870903fa0024014918f01462e3c61c845708b2123412c85970b3a047c02640a3800e00c45e58675174200a45a6918f00462f7401384ed0012354c42e8bbf144e357c05180b1091a063c2cb855f0b7a17ac36181b1162d02c600490ab00e22dec0b88d0f193a17ac58b40a380de01ac8c34085800e00a48c780311796008c5ee8009010a2e84051862f0cc636e432c8c2703ea2134052874327090296013800717d62f5433a843b17c6235c3c8856b00a610d442e86c1144628845128d1b127a364c384861900d205ec0ac82a90365028e014921c810b00a48c780091de601ee3a48663184e048202cc207014500a6003802317ba009c276800900b202dc5b28029014a2e848c28b1700f62ccc10390d1067a2efc7d685e50196324458f808103f220345f580850162279c4b98c3f01e20fa46f88b7a816334a43c78a7c810b00a40048059000e008c5ee80b716ca461458b80a5174201ec59990d1177e3eb406585e5163e07e42cb848d19220dfc8519051016101ee003802300b202dc5b28029014a2e845ee800903ee02142ce83091f5a12341968367177e21bc5c7807b16f5) (ReplayFast.packedGroup 6 0x63e1e483990011062e39482408133214c04c839a830b1e8c454877119ce42ac1e68c531c89058e3d188a910f61fc47f8851f0b01055e00e8bcb02ae058a0c1c5230eb905ce08e8bc5003a2f2c2ee808b1e562e620abc01d179606440b240b78cc602da058c777016207c4942848d1d5505465058c4b1461047600e8bcb0ff205b45d48151023a2f3c00e8bcb0fee0e0c5e6415599463e1a0a8c155170e00745e5834702a1047608e8b5d102606140aa8b87003a2f2c4458173178e1e440c18a0b140624dc42e8c4b02ae217a0c1cb99003a2f2c393888b0fee208c3fd8bcd03062d120abc185178e1e440ab801d179605cc5cc8155170e0fec1fc86b31b261e5c2b182c508e5055e0b98b99003a2f2c0c28727175204745ae8155170e222c595814d168a055c0be91df06ae1cd458780cb178e178c41b897d141615e46258a31253e2edc0c4c5e5163d06165e4801d17962ea4918816482fb17dc1ac8d54823b00745e58163003a2f2c3fb8173173200745e5817d0e4e05545c3833b11162ea43598bcd1ece139c587883714061ddc4bf811c82fb2f240318bcd029a31cc5a2417b86160c1c0fb843682e700745e587f702e505d6708818a82e700247b3877e82a305445a2416f9ace02f20b6c14d168905963fb8bcc82c71fec5a2407584ee09c403a800b09f2140c2d1415f881626aa0aec8cd0aee15f4005893f24b2105c17486d282b300745e5872d0e462e6400c8bc682ab00745e587f707ae2f3208ecc2b126e00745e58fcf023902be32b806f015e43142cb40e781ce062a0a9c1c70bee104c49f916082a300745e5834f06a22cac0f98b0e829b00743fd8bca828f2f34031c01d0fee2f2a00cc733142e00643bb848b1af6051c6d140198e66285c3b78733142e1ddc3998da30bf6012c0a885f922362ed42458a2b0dee285c00c81f11016284c3bc88cf01961674031816f02d20c1c2b28153029a204c11d837f11be03da0a9c323221e4364230837e82a3446c2458733142e12ac2158549271d00663998da30bf6012c2458a2b0dee09a474d8a5f003205363998da30bf2446c2458a170492053438b84af0a4905363da938f0e2a13920a3c5f9231d05063b1875f2436155456a41398596164c37c41298b32165c063848d230d049e2468652814b21f443a8e09243e00240528c79024b36e414a86630f463c12090c4190651047e3fc8ba8823b2c3c5b983410b7e0ff480185848233159c35b85590881044e33983808223105c20c811100160714229857712aa2daa088c4170832002c2bb87af090622d437280091d96196c4aa8f6882171d0424585f30afe042427581f5009504262f981039d96301a006ca0d1abe280c49b800c82030d542be857708222c8207fccf50b32166c296866b02d23122077c22904560b1c1648e5c81d718fc29386b881d3051c1ce40db81b606d206ec79904060b8206dc1e7127501862b680611365035e0d986c2819f0c845f240cd85820772051c1d9044d02163bb808507a6254a042c0cf019a39c443e90bd010a19b44a4883b01ae036c06e80a3169503764a490bd1ce219b404280cd019e035c3fd80db90fa20ec5368bd517c62e845ee8b17179619d42b5879100a6217431b8633144a364c6718289039e27b43b640d7a17a25247f980c2819f42dc85e9126819b42dc85e8949019e033489340cfa5b62f8a066c949004619b485e80cd169a2d1c59f8b491686118c66240cd9292008c06690bd019e035c3fd8ba081af39c443e90bd12921fec5df870101863fcc5e540cfa17a1fec5ee40cd8cda42f44a48a9d004645da051c7fb14822d1c59f8b451da2177433a819d10b902164a487190185008e73890b70bd6050401180cd1b72198432788470146021406740a384e2293497b8d310a0620446a440239ce217ac0a090b70cda42f40519145078636e4330864f016209c401180bd01da0e6c22a8451024d008e2f5847d0952035c80f92d10046044c27140a38bd6028a067d0b7217a005c3a980c2819b39c40a080cc810b0214066c85303de165a042c373019a42dc3368e710cc636e433080b1108e0bac0678595017a035c042800b0d5a350c91392fb1ac604442dd408581de366c0cf85bb1022021206bc4b11ba9033e1b9901f049e054c24280ed0ac9028e066866d019e0dcc02480a3184e035c8438f771871035e33080b125a2035c80f812908fa03b206bc0bd09523fb2067d0b71ce219b479587770392122c88586631b7202c442386f915d2166c6cf80850532297c28184e31e0a047408c87bd1a86116a051c0c70145033632784a106ba421c27f8c38818742dc33690bd0eee4e14379848d090a30e46118d311de60a4c6dc40c19da2407205bc6611b72193c855815515b102c63308db90c9e09bc6cc40a590fa320c43a40a386e6386a049c4af0aea13a2045c81917de2a545fb85bd0916166c06487fb152101162b585c709361b0c5c184cd0352011447e825a810b11d4042408994be3372043cd1b2751021625890248107022c04386aa805f467c06191ea802f1ddc00b83d70cb2329c042401794d21ddc00b8c97250a3bcc246883d07a6342446b4017802e29a443e8085117e00bc4098082805f2fac5ea8bcb0cea00ba00bc7771b12193c1718e210a2a021400b916b0b0e123487a4085810a007404440858eee))) (q (q (ReplayFast.packedGroup 6 0x46b401f40b59802048a022c0b503b500ee3fd8e6b167a0d44580803b00f62cfa01dc25b1686087403b808b167a0d445a388a31cd608bc0048225103e06bc5a8803b001a202c962865d121a3e8415a89bb046624f44ea81570c5e4c1c5a58793008906be59e83511602228c7358255065a098440992c51da20e1c3a183e91e1a4e141958485035d098656088131691096e40a8254843b168403b808b1cd609540fe821d258a096c59f87210cb9096e7358b3d06a22c0403dc009044a17ec03d42598c5a003212bcb4101db35fc59f4069830a0764041806902c502e638d8708814b03b405c401d803a02920bdc01d02f5095600e8bf08073007401c4057803a015a028c01d00a1094e00e8b60849f007451f4249803a4bba123c01d2311090600e9028847b00748ed4235803a46da115c01d22c500be00e802e845300745704227803a428a112c01d231d088e00e9158843700747774215803a45da105c01d2289082600e8222840700746d74201803a3dca0ffc01d153907d600e8a9483df007473c41e5803a0dfa0eec01d11a1076e00e8b3283b300745ea41d7803a29b20e9c01d171d074600e88d6839f007430541bb803a0df20dcc01d16c9061600e8be282df0074467416d803a234a0b1c01d1741057600e860c825700745df4123803a2d32090c01d162d044600e881681ff00743a94083803a2f7203acb4f0c6a2d1a018c01d219e2d945508b8e802b1e8c01d876f03721d7400a88b50062378c03a8329160a154c34f8d59200205745474075802a0444018c015116a1e8c3b7875d037200ec8928577200200c49c9800b08464bd2018c015116a1e8c3b781b9224a15dc3ae803b0afa142443d8b050d9a09ac0b78008802b005404181b904ee1e8c3b7875d0062108c005854910d64492018c01d002a020c01881b90f461dbc84d875d00ea203407f8f0d0df21d043a1804f17f20e7417f8f87078e0c0c2918fc1022e181a07fc01d002a06140dc87a30ede426c3ae80750a424942041c1b90f461dbc84d875d00ea00ec20788b71bc600141948bf91bb100c6004801d03721e8c3b7801521361d7403a8185101a00ec6bf80210c1a21ac0b6839d01fe14847c34015803a020c3d1876f0eba06e401d81210e82340409180f30df214848da8015065222dc7b4844d216e01c472b918e802b1e8c3b7875d007606e409180f30df2400409087411a021d0c3978719002a020c018880d01160034892842910fa47e45018c2b041e203c86791a1072a06ec835924082471e8c3b7875d007606e409087411a02005440687430062022c161880f057235640b187f708ed04863b78120802b1e8c3b7875d037200ec00a874102431bd469f8f0c802b1e8c3b7875d037234041ef87a30ede1d746808083101a06e43a1804f039e0ca445b880f1ab204847b4844d0fe203cc13d84530df2005409591b50b26048a0e7c7430f461dbc3ae880d1016340401881b9224a22a43fb8fdc810720343d1876f0eba06e401d8553010640049004031812e1e8c3b7875d1a020744406801d17422f542768bbf00ae202c5ee8fa10062073a0e8c1b90ede1e8c45489eb2249073e00e803b001a015c5f48e630c2d06e63b78de4836f1d7c03a875c817302e42b241b5803a05fc8c741b3803a2e3c6678008835f07ac93c41ad8ff6481459e41a9803a234407541a7803a2efc7b98cfa833f067c4dd41a38c6a28840cfc93d02ad014e4468052810f1e44043407b80f6301a0cec8a51d29064e01d800c832326245118fe3088a151434380da831f010c7a04183809e3f020b9c67502b239fa0b7c75d182213f4554807082db165c556853103050596276861682b324f431a8157800e185a0a6ce0b00e1051e2e3871d1219034e0698b7a807f00fc5f5412782de166208ecdf50ec61d7c0cb8555083504662ce82cb091a1bc494241179cba37343b781550eba01d41ce40638d7616a429c856880431dbc3af8d7f0eba3404892400d82da00345b9811d031e051a006c01d1796055c5c3814d168a00341a7835116562c3c01089fd001100860a681f7168900360318bcd003a2f2c08e8bc5029a2d1400685d50bba17845d48b99161e325c95a400d8012049c0318bcd02ae2e1c00e8bcb023a2f14451814d168a00841f8885714ba045c4118c9714062834507800d126e357c47a8d771e2a15147338f2b22322e6458781b1001e111408c82ad0621049e0318bcd02ae2e1c00e8bcb023a2f14451814d168a00841f8862f001205cc08b88231406283c49b88f51e2a1ad47968440822f045c004871902b23e245954021803a2f2c0108164823f179c78f4021829a2d140c88b73033a27a43c5850b07b60e945e7801d179604745e28157170e228c52e811f161e17841a881270042064a093c01d179604745e28157170e228c3fc882317521c64508411f829a2d140c88b73033a27a400e8bcb024e047a010c3eb140a280c507892d185623d466c83890716110421f827f014e00820cecbcf0f8a2f2400e8bcb023a2f140ab8b8711460674587886d16560d3c394819f0ff2208c5d48c9702e5067e5e7819d161e21b45958157170e280c615819f16ba36144058bc6833f00745e58c65023d06763e28bc9023a067459581f7088506760ab8b87023a2f1400e8bcb1ab60fac0c9c80f16b906460a68b45023a) (ReplayFast.packedGroup 6 0x2d2a172c659215606bc6298f9f1e6a0032164c65905660b0477c82d884bf06e401f812101a61274095425597ce0fc45bc41a5887e069422041ab961a00b458d41a5834a06aa121cbe7005a2ef20b5cb9316362da45bf8cdb1785059680e885d0cea2ee209cc93d02c9046633986751785039e0b5859c8163325c7798777023202c41e489e9117604e4073421d82ba16620e7c8150255072e1658080836f0be45ff81d2835706ac26341af835e3be400682d90a421b220d7c5990b3a1b3c29082dc833301c46dc859902e2214a083c2ad0ec503e60db8c1e81af0ef403d8a4f02be002c0a5839c80bf051401c8e4701f100a612a802913d6089201cc2af0eb900a60148039039e017c09187490486200410e405f8052089402f81d907ae0952008c07b055a394400682dd0332004202fc22500520c640e782550d66072c00d810700be214c61c8023055a1d74006831f05b9017e18d81af00521acc11283190396006c083820b01a60b240e78255030a223433a8e35144e357c510892d144608cc1fe81630ad61acc0eb80fb086a008c429812b042a0e94781867b092e1b0c74f838901ae097c02f4107844a00a40e5801b030a058c2b5831b035e223435981cf0592095431782cd004604ac10a8ded13aa27441198937020d072e0148801024506f631a802682631c740998131026a06f40e5855d1bc20efc24a870683d707ac10c907c845f489c00582c705b9051e15a82e5062101ee3da8314805300a401c82c9066a004c5a8807b0e861cd4768407b8012095403d80c3044901ee18c803900521e3c12a82f10fda230c11240298012089412a8949039e0954011807b045e0b2419a801315060c640e78255168600a45a38077028e005c5a440298cb217dc2cb848d0051073e164834b039e048a09ec02502c606140ec821b00ae08542b5863502b204f218dc2fb04a9035e359812b042a19ec06b43198eee089203dc34b00f600e218ac2b50eb90c4e77982dd055a30e2188c23f061f0ad416182dc85ff2c7c063834485ef0ab416e42c983721fec59c42bf828a0032158c71f0e36076a154c2b70efd0a363a4824282af1fec0ab8675168d099e04089d90866099c58f428781f20b6213fc359097108fe15d82bf00e107b62bb82c30dc9073e1998120831719c416c4187858204bc16c416991761672052d115090a17ac88a906f0a5a0b8c8f0816903e202920c0c307061607dc0f24125a60e04943e2401d83b6215c0dc8247040e06e40e9801d05f20b82089c20709b1043e24286f282171cd452b40d9874a0ed44298024816b179c2458f2908422aa464b830d00de0b8a055c3551cae058424685971afe20540ae409185920ac4005408f8116094c0be809080eb0aa458c4013901600540094049809209fc031c9551afd012608581090f0a0b42020c5f3072d004e1128013168e2d2c5a488ab01560e9417b8b3b02460bec59e88a10eee203c534866516720a7c73981ed163900ae37986f90e92297a009c19300262cfc5a480b502460bec59e8b4b11421acc01d85dd1046280c107906b101a2d0a009c2fb02461acc01d8b3d1696228405a8b491482064c03a80410026012458e82db101a2d0c04580771046282c5018a0d141e364c649820f1abe23d411f818b223a00ac10287050f2e33c414680630a0218dc0c383d88093064c17f82fb02461acc01d8b3d00921d24580825b0362208c5018a0d041e357c40686b302462d0c03b911d09c21b0a009c0750082064c05a812305f62cf45a588a10d6600ec2de8013104601245068b011992357c0d8810f016620345a181cf022618bc0474075832602d409182fb167a2d2c45082ff0d6600ec03a85bd1046004c3a480d90bce475206cca0d1abe280c10785bd0d66048c5a18077223a1fe42488b4109ca17ec2af8c8f1601004e05a812305f62cf45a588a10d6600ec2de8823141e23d45068d5f1406083c5058c93169229040c98b1d05b620345a18077223a00ac63f849f061e17ec58081b11ab629cc52388dd2132036436185170026060431a828707710c3e8ea812280eb20340c980b502460bec59e8b4b11420bfc1878b1d0d662d0c045807722be282c5018a0d1b26083c6af911d0922138c2af8ae913c61aec669876700ea07245a0430f8d661d2478984eb0a52301c00442ff8246122c8ea4257968e048c2ea85dd04ad0bee264822485f31a9c0dc833703b50bb63e785190fa10bae15a82dc85cf09dc20d4173910605ca0dbd09b036d0b960358d9685c7183c33542df8c1e1422006c62b00190b76312800c85b3189c00640f981f2003216bc2e700190b56326800c859f19440064145828a00320a5c14b00190b36327800c859713ec00642c98d4a0032163c69500190b0e348800c85831a3c00642bf8c96003215dc64700190ade322800c856b141400642b18d420032157c50700190ab627f800c81bb100c06e40eba0ba03aa155c241262d016619b80588237228c08d42a98fbe0092150c76100490a6e1208d8c842317cc10842978e861aa208ccc97023104fe393813e80e72714039428b86720fd2144c88f17f508864488220850b466c01240938e72024a00bc017001109fe2fd8ab484fb4af4012427b8cc23dda136c77b184109a61d7802484c34bb4012425ba59e048a117d27102c50876937801a835f)) (q (ReplayFast.packedGroup 6 0x30665880c080570024000803301b201dc01780010eee030c38c80e70116454c5018937002e0214245802b0ebe1e3c7178165059a0c4a073c7770002005c0428f2b0916047c13d81c9059a198c0158edd0349036600480a18eee00041b080a10109030603b87fb168d02de04880b081130b3404440b185d60b640a5800a813f0b7416c80f5013d022600083c310a6421c15f82b50eb2057c63a4045a4d2011203bc3d7000101861ab89c880030004004403d859614ca01dc14b058e0b6200ec2ed003900d6163800a804f0b5c16c401d80c21f42009c27901d10006000887d14d10006058801d0002122c3bb8a690056219c3af4001802602c400081d3003a04943bb880b101a020c0b1818503260764091812b00ae3e8401389bb137e18bc08288f701b2364423c86f903c2203c01480350b390076000801d0eee29a46bf81d0803b004c01f800103b202c409181d30eee29a40e8803b01a60e9c1f8801d10a22884496838904ba1d8c3af87510fb2043c379848d05bd007605880130246074c01d80d3074e000453481d10eee00fc16681411de6020c6da80e7090a00f403b881503b6020c0e983f10492007403ec96b0f1e24b486440778eee1d0c14b9385189a0b5c9b582d91a020a04048403d807e034c1f8816303b20e1c095403b800229a40e88777002600fc0ec81d3007a020c060803b102a06e402c81db0e860dea01dc0010026076401f80c10cea29a40e8803d01061ddc0b180b10256085424d906b070a08cc1f48a2302ca026475990d30f1e42ac1e68e4b03f61d0c70940138162004c0d987fb007501ce097818a8077049c3c080730162000401d8b51168e2d2412b807d167601dc4288a231976208c39080ec80ef01f4000812701621e0412b8073059a214c1d28077091605a4168407796a22cec1f88b49168e00ec59f87211046046c5018b01126e47d4338807705b20b742f58f2722f2065407a85ba80fb000409380b10f02095c5a38073007601f40768b5116921c844118a03126e083c4f0906b167220545a1407d80020302039c7fb025100f63978781021e3c1c41e80190162204c85588531b7202dc08582990526204404480731b7600f403e41298032049c3c08ce9107a02c4000803b16a22cfc5a3825702522cec1f881410cea23945118a2112da32ec49e89a7000e2c7430d812f10261cbc3c08c4d021e20f414b8c7b01622cec5a88b391d0203542b241418e5e1e040878f07107a00641668853230e0a7c0b3819910521e8416c85b301fa1c5a094c019000202c440990ab10a636e4331858f0b2a042c51b81bb0305049e00081d114d1031e2a882de813321841f4809881830b343dd81d10ee2214c85580bd855a003402fc05f02963342057c2190e2d021e77c83a0800300044079231010e2054000408798c602c4057803f03a6000405e80d3025606140b180c11446204c0438082818306140f487911026020a05ec12b030a00fc0b186591026020c0b582530e02049a057c0010cb202bc2fb90f3094e04a42cb80bd018e1bac3778209163e077c14a8852815f0304058825302a2280c49b800110261fec05740c18162094c0a88a03126e03040a04151835a09ca0a0c0b1240503060008659018229a440980b1035e3bcc3bb804d04a6282433882d902ce461c038871901fe0a540a0875f04a21e3c196885f04e646f43f28187170a05445c641879aee09540a88b7081831964060816b8bee05aa060c0010cb202c43bb8ef3079642ac1e6848d163e03042ce41278cb20b9477940c18f76196436e86d90d9e214c1e690ab1df2164c7b586051cca13e4005841d034102be5a880c11685000600086590eee3142009c7fb0025000632c80010bee02bc09388c10afe1ba40e18cab1e99049e05780010162049c0e981b9007e06140918019051a020c1a181da824f02c490180af000202c400c828d0ff61ee2057d231000202c432c80af03a600fc091812701a606ac0958f27018e421c61383dd1b6a0a54879875f0ea21d8c3c782df030e24620d5c0b1015e048c0e98001048e00fc0dc812701a606140b180b10cb23bcc6da877721e60e9c2fb8029094e04a40cc80b3017a1c64137875f0f1e45bc1708a23144228a44b38d1b125a23d417e83891e2e31ac0f141278bee19640b540af800217dc32c80b1024e3c9c0639087184e02bc6da83dd052a43cc3b1875105be160c16086e125420b62093c0b12406196400085f702d602c432c8ef31b6a1ddc87985f70052129c0cc80bd04de1fec3af8b3f16861e3c2e6916f129e09ca057c659210e42ac2fb812704f202ba0b5c5970252123437590ac8003318c918865901620004123803f02d617941648597192212347798777035606620b5c0b1024606e409081d30cb2094c0958e1d01be25ac4b6847b125a288c7798777074a0b940698389218e35da000c65902d6000415985e50b2e3bcc3bb8c91091a05c403881ab852a1d8c0d2c75105bd00060b580b10cb23bcc90183a50eee02c4014825304e6280c49b8a05125a0004438916f005a1e3c8648b7080030e94014825304e628346648001141e23d450189372156142c3fd87e7035600b41218545034a2e120b5c0b100521964164825304e6280c49b8c2b1de61ddc172816b1c6e45bc338878f05b21d7c0b3829507b909ce3fd882304e6) (ReplayFast.packedGroup 6 0x24dc0628c6f03be153a013c12502fa07dc10f91df0df2164c0d4400b85821684359916f1c6e15143c7879d00721d7c3ae8473055a0ad40bc800b04ea09ac11f802700e1027e381812480c7002409287f7017a018c060871b0356050404f80a1011207ec10880e702663aa41708a23040e32ec045804101c6089604c8837018908463fb80a1013e018c0a081ab017a030438d8201837e07ee054867510ba288c65d82251045018e00481250fee092c04580bd00c604ec0248153005e025404c80c521a2039a031c1250fee092c045809f0142022405e8139015219d403180e7140e347c71a4063824a1fdc050809f015219d409c80bd0496022c3918815032a018c4118cfd0269027e00481250fee02f40fd80c10142084415482b701324614062809f040225f40df813284231fdc0fd80c1014202f4108813312fa08960ca81ef0365084609280ed017a030438d81ab028202840358161091a0b542cb85bd1046280c49b885d102a05420fdc7f70112002409280bd0496022c39180a10156039c5038973141e12dc6bf8099039604ec08841cb82724a6c05440ab839602ac10d41bf824a0d5472b81610203123403787790422049450886f903ee03fa01ec125091a0b542ce8597142e108426f803d010100be09288cd06aa040472b895502c2123432b84210b3a14cc04084f70df21044181845f08ba06fc0174063824a0d5472b806282ef0214111895502ee0716092848d090a1bbc0fd4177824a0adc37c859d066202042be82cb1ef1021609282b7038a0f4406581770b3a337c042422386de04920e5c12502020d5472b82b712aa058424684210a66072c2ce421b824a0d5472b895502c2123416a8d7f047908661488b30842f0abc16b406b824a0d5403583d125724cec17a420b824a05840378fab055a3942104d1b50462123a09dc1250bca276458f806f02c20f3c0fc88cd12aa0bbc64c82a5259646c41338331027631642ca89a1154a42d205ac1251e5614c405a409f8bca0b0440a82b7013d080e10b8124815704940f783551cae25540b082d5015507ee04091b083df04941b485eb1aa905d609285f302e907b616a8f7683c70b5404882f6828f0aec3bc82ad028e08ba01dc03b061e002a0efc68b080221820eec397013107463fc80c2839304a4016809483870284099887f012a031431c80e683831e8403241bb859e01c20a6cceb029904f615b803b061e2704005815f08910006000813c814b00040524075800201d20dac00105c506ce000827c835f00040da41a9800206a2067c001019d034600080d0835b000492a41ab8002342a0d2c001054106860008f62833300044174195800209a20c5c0010555061e0008d06830700043f0416f800209820b6c00125fd05ae000829a82d300049814165800209020abc00107a905460009154828700041424141800208d209cc001045504d600091f2826700047144129800237fa093c00123310496000822482470004111411b8002086a085c001040504160008a7081eb00040ee40ed800205ba074c00102d9039e0008b66804b000401240d980022e42062c0011631030e0008bb2818300045f240bd80022f7a054c00117ad02860008bec813300045d1409580022f02049c00107c5022e0008b34811300045be408785aa1dcc05e405f80560e748ff815f01220ad412c405b8bca0adc1608f61207a205404f40458be61ce42bf804500be3b2c151829d0fe61eac0df805a80f71a0c718407780f63712032c75f0eea1fb415c82f280bf233439c80450afe3b7c76540458e7217cc04a920900961eac0498dd3005f0ba4005402b828a255402f402985ba0abc1434017919a1e8439c857f1ba625643ba82e900e208fc0e28c0f03da00d2000c00107ae01dc00b4023902204aa00bc0010052002400b88ad03dd005e004802903b203640ed80230372000401f89eb0eee030c0228185005e1c6433a802b01a638d400b8a230106346c0a1402b811200041e18853013218bc6dc8a2102722932014c02b0002230c06c8263005231e2011c00113d601dc00084c9004500a67af8c388047022c01f802f024603640ed818500021ddc011812b00ae00a403280d30012001c00b80c301ce020c38c8a5f0f2234dc3af8751144628843de8d1b127a0a9c79c92dd2522186c09a813300a10196045877700020f0c20490d310a636e40504029808a0022011c8150012022c0dc802901b2076c017803f03b2011433a802301a60ff471a8017144601940414023811600fc0ec80450cea000401181210eee00bc0c283c3041602643178db9144e09c46af80871d4a047c0b140a19002006a045c08b001100ae00082fb0055022e01590b7000100ae015800880670da40e080c5025900ae00080330055021624282d68057480c015807799620022015c00900560116166800101423bcc61c848d055a21a2015c009000200ac04580a100ee00bc3bb80e714be1d7c3c78045144224f40ab80170c5e29e4042408b814200ac03b802f00021ddc01180c301161c648a98a03126e05943c7875f14be3aac24580170109011640a81648057002401580010eee028465880e714be011408382cd015101163bb80a1196200ac0738a5f0ebe1e3c00080c30e32011403b802f018219d442e87fb1446096c26140e780023aac24588130109)))) (q (q (ReplayFast.packedGroup 6 0x4920abc30b024904d61e2812482530f1c0924127877a049208ec1f90249041e0f8812481c307dc09240d186ae049202dc36d024900761b48124802f017c00387f7002e007408381d0803b049400e80170fee028402f810b017a016c04c80d1012a06b42e68009070a05f40cc40d1802e001c05d800880b71fdc03181d0803b005c0498008802f1fdc00e805f00ba022c00b805b017a1cbc02280d101c1016e09280a90e46002403180a5013202540e58cfd20d5005e003801d00be1fdc02e808b002e026439681cb140624dc3b7805b00ca002202dc0e90142042c0cc885f0f1e016a086c0e900563f3402d811d01221d6c12c40e18ede0382083c12510261cbc18e80c9107a3e1c0bd40bb824a17c4064911505fe12347fe4065824a09fc63282d502a90076092836d0039015611f8054802f049407486930ede0194015801700b602ec0868cd08127049415b918480ab0494015800d00760ab402a4065824a00ac13c8c371f0e1dcc083400b8016044202fc125000e46ac004400b824a0ef402f40078016001c0498065101e00c2071cd4702490196005809301e20192049c153000e002c3fb880f02dd01360718124800f002c0038065024a001c005832d01e200c402691df2676049c0b8905b0126123c93d4093824a002c00380f1043e00c2026c1250016001c0788031065a07dc8ef821f2676055c64c80cb009a02041098092800f001c00440cf8e3643a2003c153001604d40a9800700160cb4094804f030607bc3fb816f019e204c05e4183824a071c6ae415384060022078c12501c60022003c153000e03c20bfc2cf0b3105de67f8124800f054c00580070fee05be045833f01cd056e07383410189001e07e800682a7204c00341358fee022604583530189001e003808901e303c4004413381b20cec07340f1824a002c01880e317fd0226003800b035e01963fb805d81b20d3c045405b8eba1d7c03282ad056a276c892400780161fdc00380c506a60d0404581af01cd001e09287f70016001c073833f0496022a003c125000e054c00440078fee04a40048125013202a42ee881518ca054449f8007026a086c24689bb047a24f46384035858600d201cc8cd00b5005e3a08ddc8017002c405805d0016050405c81250fee022402e8141021604e443e800b007205bc409822d0386005a044c81100150176005880b0fee022400580a102fe03040bb80990e4e056c099805d102202542e6899e80bb039c39380a1102202542e68823140a280c4968937185641cc7a981df01e23a040f38079126a256c02e415b9026002a02ec15b03aa0994141805d07c905fe0058177017105e600c800882ef1fdc005801903a10386074855b01c105b607480e082d7049439a8eae806f049421086f30df24d04765859d0b2e02041988301060613f401b412d824a0da42fb8d54806f00dc7bc4011824a2844008811300e207141378713086504560928e611f5504160928011127e041408981c519be1c4c06581150865044e0929341066206ec2ce4105824a1bd40878a1104da07c404082cf1022448c10e40fd824a1cbc7574033824a16f4019824e81e7049441e893f0e5e011403880cb19be05dc16783070b320da4408815c81731cbc02287a110623af478680fd01e620442388716816b04942f291191f5a06a42cb404b90160502008c06f05aa0042022c31d024900e60928045131e2dd2005c009025a1fdc05e804b013204140628095001600e405a816512a2037c05c40b5817a026404a880f01ce4344101808a80971fdc082812d012a002c01c8089016a031402580d9018202f438d85d102ca208c5018c2b19b602e640780e68097002445c80c50ba2030405e871b0be6203c07380df072e122c045804b0226081c4b789711f4a312c4888491017216ac271878f0ce215cc0b6887a820b00e43fb80c1017a1c6c05a810502ca04b404a80d1013217344118a031856002409280e302fa060a096c80d001504160948105001104a61168124820b04942fb80c906d2071c09681f3009d02d63fb8129001600e406281b3001202f4060871b0236208c501820f0152064c05a8105013102d605481930916203c07390f1012a25d479585e7016a2aa40da41298072046c00581930fee02f406080a90e36034404c85dd1046280c1078105a0d6203404a40d180c6002204bce510de614841044063824a03242fd8f1e80730054005401da23e0492005c12500c6042c3fb80bd01120284094800b035603040b5871b12fa288c5128a29001216f468d8cbb1b2623d405c8707003a038c1cb8224803b030438d80d9020a022c0c5879722220b6c102828f0a7213041d585010039002e09287f70142018c09480d9017a042c0058009012e0264390803901ce027c0458183030e081c02c89730b420b8405480d1141e1e3c4ec8b1f106e07e406280c902d20c2a01cc12502fe022c09287230142042c01c8837039605f40624039940624dc40a81c8801704943fb80bd00c6002401c800b0e321c843918099011601245da86930341002e092803900121fdc0508063025202f408584b70e0635fc0c18099030e25b44b98a23141e002c0e5403980121fdc0508063025202240858125017a05fc04587230f7e12dc40a8d7f012a02640d6808f070e269c76980a91416280c0be88f71896) (q (ReplayFast.packedGroup 6 0xe32010c0e9004100ae004807f0017002c0158007000a00fc00581d301a60fc41d6810b01061dbc04f881503b606e40db8249040e01f4170400b80120014055803903de06e40ec81390242017c00580d280bf001411a81db067a020c1038435007e1efc1fe831705c225bc4b6879b0f3a324c511876f1c0235fc03c816312c21c940c74025800a075a003c025000b001402f87f7000e030439487270116019404c400780121fdc02f8005000e006405180990e5a022a032c18308fe001c070805f0412060c29781e704a2001438c81eb017d017e00287f7017a1c6c39180c1013e022a024c0cb0445005e0cd8176800b01244058009002e1fdc062800501b202f40248193096e00544068165012a4154501820f101e039c7f790f1013202a42458263049e017a02ac1c902520402002c007030e0124207824b00aa08ec2078005024e016c07c869d10ce063429e405b824e3eac09b81f880ab0054024c0090fee028400b80c50092081402a80e702b6016c06c810b1046280c61588110daa025202dc7f7002e01540ad80e700920814050805b0282208c501820f000e061c00c8017018a204404a807b01be04f406b81a502ba3eac059817e80b702c40034055902601263fb80a1002e031405e804901b20d4402a80c100b6039c0cc897d011a16f42f181dd0115016e3fb80550356012408580d90142005c0628007102a025482a8a03126e407442e803b02a10156024810b0fee005c00380a300aa079405e80070146022c0738207002e12dc0778d7f03ee01d40f080e30449015602a87f70092042c06c80bd0142005c06284b7102a35fc04a81ad011e41543418e9280ab1fdc0248065002e001c02d805503410196003808700931fdc05e80a1002e03140038187011601940918141005e012409d80e70132434404a40658fee005c00381870112028406381ab019a07ec0678007030e12dc03280ef006e02b40fb81c50455033e3fb80a1018e06ac00b8007030e022410080cd8fee001c25b804700ca02dc0f180c9824a165408940c78fee031c05e8007030e022c0738207024e005c25b80ef1afe07dc03a81e101c6055a063c0c70fee005c00381870112028420481c3005e25540fd878f01f1031e003805b00fd030e397809f0ede015407481c0816305ac418872f0ede1e840668f0d01ae1d7438b8e131822031a048c1c9073a0e6c0a2925c8077051c15b81c9007500ae3b78fcd013e00ac02a810d016e024412c8523039102b62f282110311028e070874304c202b44aa80cb03cd021e0158055010e03a40108203083a334204ec5e504220874071811d031101fe055811080cb001c0c38111000e011c0938017045e05c420490ff014601fc195405580aa04d401584bd00a9017e765817480770c3c173803a80bb02c40068931055a080a02dc087005607248ff83a1016e09c40dd4013824e08b42068012808f102c13b824a802f005c3fb80c1008e033c394805b0115011e00b87f700be03640b2805d01ce030c06d80950232280c49b8d41014204fc06d81191406083c5058c931b261fdc04a80c300ca0174073805f0266005c06080d902ca03ec04e80f10116062c9238d050f26011c04c40c38fee0324078808a80cb1fdc06d80650232030c09fc80b017904663fb809500be0174099801702ca0462061c7f701b60254078808b01920174073805f0266005c06080d901f6282c50192470e76324c10780990f2a1e4c682804780c6011c06188f9142a0912032c7f701b60254078808b0192017c02e8133002e0594032811983a2208c03185cd0131036e3fb80f1011603240038009017702ec05240c980be1fdc06c801701820b6c02e813302ca03ec0c980db017a204404a80c90286208c0498194819306640508a03141e24dc47a85450191036e3fb805f0142039c00b80c1011a0362064c0e701b202840cc8289181a10f47f180db08890196501893719761fdc073805f0266005c06080d902ca03ec05081990512278442f87c3032101760328009002e1fdc060805f01b201340be806300ba022c054809905b6444a032c7670012005c3fb80c100be001c026817d039a089c032806300ba02a40aa880f01320464317813e80df03240a4806f023a079a0a4c17b1d960552067c0170292095c067821880b7016c128412585aa0b3c0f3811d00e1005e00a801680c30184092426388420492130c53b0249035e06b812484b70cc409240f981f204920c0c181024902960528124811f023c0924117822e04920aac1550249095e349812482f705ec092425598060492128c9c9024905f60be8124849f4d04092416182c20492125cfe70249090e8328124839b0734092421f843e0492120c30d024908de11b8124847b0af4092423584960492118cdb7024908be8b38124845b0d8c092422b84da0492113cc65024902fe05f8124844b0c24092421d99de0492002c0050249086e509812481030204092421388660492108c9d9024908265fe8124840b093c0924203a37e04920fcce61024907de1f9812483e749ec09241f1a35604920f3c86f0249077e113812483ab24fc09241cba24604920e4cf870249070e8338124836b414c09241b39f0604920d7cf89024906a672b8124830f374409241839af604920b8c3550249032e065812481930324092416f860a) (ReplayFast.packedGroup 6 0x2c0268121001e00040b180e1004206e400e81d302ca020c01f80f5048e1e4442f8a231442111c4a3812b016a02b42f2862f0cae093c075919103ce034a000c003000a058c0ec801f03262034000401f8006001400a80830e3a008400e8165007e091c3c8899110bd003e3a4848b04a9002e00280070006008400e8767001e08a4005802b00de015407f81e50436043c11e400b8006001c0028021037200740e98165010607640058193137218d40a780330242018c0b1400b802a000c002801d03a6076c16d8021036e020c0dc8165007e091c3c8800b147627d4034400f8006001400a80070ed21dac3b38021037200740e9816501060384026809b035e1be4090803102c61c6423c800f004a2034095825301be126c2238dc11d9a26244df87cb0f82158c47b8c4b05160edc265870d041a007a012c007000600140128015091a058c09087690ed600840dc801d02ca020c01f82470f22217c5118a211a36111c496812b016a0adc2ca818103ce0e9406981311b91003e002876701c21be423c81af0e32026c0b1801d004201340188121010607640ff800f03262034019812a801f000c0028015000e00740e981b10ad61da43b5802103720594041803f048e1e4442f8a23144e28a46d28d5f11ea133c00782211b520b4c321801e8043203c0048005007e009c0698003000e001400a802102c600740b28083102a04ac6ba81d902fa00ec1298700804f001c00a8005010600fc3c8801d03a60eb41f881e9145223d4016817d024200dc0ed80d10366009a01bc003000a00540e981650699009e00180d1004e08c40f9402d802a0014003803f010600840b181d91aea073a010c80f00120084015c48b0be6093c081402180120054003800503b2020c01f8791003a074c10f81db05620b6c0058deb039d002e0018005002a001c031812103b6122c0ec81d302ca1d9c131824f048204ac5178a271452357c47a800b107e067200ec003000a00840c98083005a06e40a981db006e04ac015816301fe43441158121003a06d401988b9025a071c11b81cb0ef2025a019c0050006001c00a81d9023606f2015c0050372064c0048005000e04ac019806303b2015c09081f5005633ea01bc80d004100b64078021800600540028037037200b4041802102c61c7401f87910282054c0ed8207007220cc095403980060014010808302c600b40a980ff045600fc0048005000e00540f780ad0242076433a863500a500de001802102a603fc00481710352086a016c0370222005400280030106054c0ed80370372081c01080ff007e1e440a08009000a06e40f7821b02420b3c19e802d008e02da01bc0070006001400a802102a603fc1158163028200fc0418171102a06d40958d7503b208fc0df801b0b8235cc338802905b20b7410b820a8043008400480338006010424585f3006e093c7d58ecb0196167a017c5d70035008600a8007000a020c01f879103b205cc0108008805b00140dc8d9d01a5008600a8007000a00840dc81d9010600fc3c88063024200b4095805703ea379c517402d891607b42f3811f24ee096a010c00301da01ac0b080090ef200f200ac003000a0612009c7fd0035000e004800310160014001872f008a0054056812b0042004c0e9801902c6012401f810b0d0600b40dc8d41144608cc0d390df024100b640980028043064c01040158006202c00a402b82b226ea00ac005000e004c0ec81d3007e00540dc802113c219d40d140218026000c00c80c30171005600980030e5e011441e801900c21dbc0b64013800a000c00c872f009220f40ea880b007e090c0dc804500e203f4027803303b603cc0e58121002604ac19280b101a5004e4088003802a000a005c00500ae076409081f51a55000e00480050006042c01580a303b6002c01f80830ede35fc0b18725002604ac341849b004200b43c78066805b0014095876f1afe33ac84d8ecb175a045c12983e907090086002803f0d061dbc6bf816302160764010906b0f1e3a2a009c005010600ac05181db0ede000c0e9800b007e02ec40a81b901de07940fb809d00b20762001c005001600fc041876f1afe00bc002802b0146076c0f881210ede35fc0b1804301061c94005803f027620540ec8139037219d4103833d005a1e3c668885d0026288c64c80030bd900b63ae80f91a02057c22681a9029900ae004800501a600fc041802d0056074c0858d77144625b468d8065025600140e9809f03b62054124402d800a034c005803f01061dbc04f8d7f03b6058c01581d302160fc401c812b093600b41c28a23042a094c4b6817d049100e6002803f0056074c04f81db0f1e034c00580390bca02b4108811d102a05a40ef4039800e00140ec80a50cea12d4090402b800a1dbc6bf800b007e020c015802f825600e4002876f1afe058c04f81db025a00bc09090d1037100e6002800702561a0c0b181d90c6a067c7d0402b800a034c40a813b03de06e40ec813900be0482005c0090056002c03f8087022100ae0048005007e034c01581d30216002c0958083007235dc5118d1b00cb00143b7809f1afe076c16281628073001c002803f01a600ac0e983f1075a002c09580830f1e1dbc04f875f0eba35fc0ed825d055a058c0898725093611e40108093056e04841298eff133a266c49688ef00e6))) (q (q (ReplayFast.packedGroup 4 0x33646448dc90a8a401406a81fd025e029c3fe821300a2006c23380810ac9003e002803f01a600740dc800f0022002400280010016076c0968121040a0c940114011800a003c0178001010a3eac008400f800600040038005003a06e401f80d3009607640078675034638d2007c0030002001c002801503b200740dc803f01a6012c00781630042006c31e80250256015c7de88f2804b20440004021800204143bc8fab03aa007e1678114803b204c000400f82f20002006c23f0051002e000880b000200140038735041203847168fab0016079c0658012801700240028001001605ac0e98061009a0814408825e8017002400082091f5605ac0c180610e6a0064026848501960b3c0c085991022059c16c800d1c8216cc3aa80af02ed000600480070006001400a8021037200740e98083001600040ed8229056206dc16d8207001e058c07f821b045601b4065812903ce05ec0f081d9047227fc670400f8006001c0028021003a000411480ef03ee06e40e9816500c6122c090824f048204ac0888193001e04240ec400f81ca001a000c0050006002c010801d01c201340908031001e058c000801f101a04ac01280d300aa06040b780cb043604047d58071049a4a740714025800a020c00e81d3004206e41f5842c803f00540018007000a) (ReplayFast.packedGroup 3 0x7240cb8c3704e2003200fc005000e005409581d900ae10f431e88e0802f0004007807702961ccc7bd822b0dea122423f8071020e005c0484013801e004c3bc8fab0392007a009c0050002003c409803f002201dc527814b00ba0b5406440118012000c0028001002200740dc80250256003c02581f10242081406f847b15320fa43c7805b01f100460008005000e0074012800f024e035c3bc8fab0ef602440a281cb081a057c61b80f7056a05dc2598e7d0025003e000880b0006000400a8007000a034c00581db009600fc00e81b907fa003c0e981b7075a0b6c45980dd1dea26244c3898504ba25b44968937212a)) (q (ReplayFast.packedGroup 2 0x94095800d0372350451488f5087e0e945138d5f144608cc341801903be058c08e81a7024211940ec86351fb500360028001007e00440078813001a1de47d581c9012205148ff83a112621d6412c400d8006000400280130036003c40981b9004a00fc00881d3009601dc527814b002e058c00f8147006a) (ReplayFast.packedGroup 1 0x1101600240018001000a001c00a803f0022074c025801d048e002c0db81db05b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471393 : (runProg 6 (evenMask 217) (s2471393,get4 s2471393 0) p2471393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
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
  have good : Claims4 f s2471393 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u58 (R u57 Z2956 57) 58),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z902,Z3854,Z902,Z902⟩,Z1550,Z2267⟩,⟨⟨(R u71 Z308 71),Z3266,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),Z3943,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1724,Z2393⟩,⟨⟨Z533,Z3373,Z533,Z533⟩,⟨Z1309,Z4016,Z1309,Z1309⟩,Z1889,Z2601⟩,⟨⟨(R u7 Z695 7),Z3610,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1427,Z4090,Z1427,Z1427⟩,Z2059,(R u114 Z2790 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u58 Z3068 58),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3882,Z937,Z937⟩,Z1575,Z2311⟩,⟨⟨Z368,Z3282,Z368,Z368⟩,⟨(R u70 Z1102 70),Z3960,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1763,Z2419⟩,⟨⟨Z569,Z3427,Z569,Z569⟩,⟨(R u123 Z1355 123),Z4034,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u70 Z1938 70),Z2655⟩,⟨⟨Z735,Z3656,Z735,Z735⟩,⟨(R (R Z1479 u89 89) u125 125),Z4110,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2170,(R u117 Z2833 117)⟩⟩,⟨⟨⟨Z141,(R Z3182 u61 61),Z141,Z141⟩,⟨Z977,Z3907,Z977,Z977⟩,Z1610,Z2343⟩,⟨⟨Z454,Z3304,Z454,Z454⟩,⟨(R u71 Z1148 71),Z3980,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1804,Z2459⟩,⟨⟨Z612,Z3489,Z612,Z612⟩,⟨Z1385,Z4052,Z1385,Z1385⟩,(R u7 Z1974 7),(R u114 Z2685 114)⟩,⟨⟨Z777,Z3722,Z777,Z777⟩,⟨Z1510,Z4130,Z1510,Z1510⟩,Z2225,Z2862⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3234 u59 59) u61 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1009,Z3923,Z1009,Z1009⟩,Z1637,Z2372⟩,⟨⟨Z490,Z3320,Z490,Z490⟩,⟨Z1190,Z3996,Z1190,Z1190⟩,Z1846,Z2483⟩,⟨⟨(R u6 Z650 6),Z3550,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1408,Z4071,Z1408,Z1408⟩,Z2016,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z845,Z3787,Z845,Z845⟩,⟨Z1530,Z4157,Z1530,Z1530⟩,Z2242,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u123 (R u121 Z3029 121) 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,Z3861,Z911,Z911⟩,Z1561,Z2271⟩,⟨⟨(R u71 Z312 71),Z3270,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z3947,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u114 Z1731 114),Z2399⟩,⟨⟨Z550,Z3380,Z550,Z550⟩,⟨(R (R Z1319 u89 89) u122 122),Z4020,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1900 u69 69),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u7 Z704 7),Z3616,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4094,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2063,Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 Z3085 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z948,Z3886,Z948,Z948⟩,Z1581,(R Z2326 u125 125)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3292,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1116 7),Z3964,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1774,Z2424⟩,⟨⟨Z577,Z3436,Z577,Z577⟩,⟨(R u123 Z1367 123),Z4038,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u70 Z1946 70),Z2665⟩,⟨⟨Z749,Z3666,Z749,Z749⟩,⟨Z1483,Z4114,Z1483,Z1483⟩,(R (R Z2191 u41 41) u59 59),Z2837⟩⟩,⟨⟨⟨Z187,Z3204,Z187,Z187⟩,⟨Z988,Z3911,Z988,Z988⟩,Z1614,Z2358⟩,⟨⟨Z463,Z3308,Z463,Z463⟩,⟨(R u71 Z1155 71),Z3984,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1822,Z2464⟩,⟨⟨Z619,Z3501,Z619,Z619⟩,⟨Z1390,Z4057,Z1390,Z1390⟩,(R u71 Z1988 71),(R u114 Z2689 114)⟩,⟨⟨Z786,Z3739,Z786,Z786⟩,⟨Z1514,Z4136,Z1514,Z1514⟩,Z2229,Z2869⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u123 Z3243 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z3931,Z1032,Z1032⟩,(R u1 Z1644 1),Z2378⟩,⟨⟨Z501,Z3327,Z501,Z501⟩,⟨Z1198,Z4000,Z1198,Z1198⟩,Z1850,Z2487⟩,⟨⟨(R u70 Z668 70),Z3572,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1413,Z4076,Z1413,Z1413⟩,Z2025,Z2767⟩,⟨⟨Z873,Z3810,Z873,Z873⟩,⟨Z1534,Z4165,Z1534,Z1534⟩,Z2252,Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 (R u121 Z3039 121) 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z3866,Z921,Z921⟩,Z1565,Z2278⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3274,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z3952,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2410⟩,⟨⟨Z554,Z3386,Z554,Z554⟩,⟨Z1328,Z4024,Z1328,Z1328⟩,(R u6 Z1914 6),(R u123 Z2625 123)⟩,⟨⟨(R u71 Z720 71),Z3627,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4100,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2156,Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3095,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z957,Z3899,Z957,Z957⟩,Z1585,Z2330⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3296,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1124 7),Z3972,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1783,Z2434⟩,⟨⟨Z590,Z3443,Z590,Z590⟩,⟨Z1377,Z4044,Z1377,Z1377⟩,(R u70 Z1951 70),(R u114 Z2675 114)⟩,⟨⟨Z758,Z3690,Z758,Z758⟩,⟨Z1492,Z4120,Z1492,Z1492⟩,(R (R Z2196 u41 41) u59 59),Z2841⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3208 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z3915,Z998,Z998⟩,Z1620,Z2362⟩,⟨⟨Z471,Z3312,Z471,Z471⟩,⟨Z1170,Z3988,Z1170,Z1170⟩,Z1828,Z2468⟩,⟨⟨(R Z628 u69 69),Z3510,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1394,Z4062,Z1394,Z1394⟩,(R u71 Z1997 71),Z2693⟩,⟨⟨Z792,Z3758,Z792,Z792⟩,⟨Z1519,Z4141,Z1519,Z1519⟩,Z2233,Z2884⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3247,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u117 Z1039 117),Z3935,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z510,Z3335,Z510,Z510⟩,⟨Z1207,Z4008,Z1207,Z1207⟩,Z1863,(R u114 Z2586 114)⟩,⟨⟨(R u70 Z676 70),Z3578,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1417,Z4080,Z1417,Z1417⟩,Z2035,(R u117 Z2781 117)⟩,⟨⟨(R u114 Z880 114),Z3823,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1538,Z2256,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z3875,Z928,Z928⟩,Z1570,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3278,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z3956,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,Z2414⟩,⟨⟨Z564,Z3403,Z564,Z564⟩,⟨(R (R Z1345 u25 25) u59 59),Z4030,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1921 6),Z2647⟩,⟨⟨(R u71 Z727 71),Z3651,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1468,Z4104,Z1468,Z1468⟩,(R (R Z2166 u105 105) u122 122),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z3903,Z973,Z973⟩,Z1595,Z2335⟩,⟨⟨Z448,Z3300,Z448,Z448⟩,⟨(R u71 Z1139 71),Z3976,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1796,Z2453⟩,⟨⟨(R Z602 u5 5),Z3470,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1381,Z4048,Z1381,Z1381⟩,(R u7 Z1965 7),Z2679⟩,⟨⟨Z769,Z3716,Z769,Z769⟩,⟨Z1506,Z4124,Z1506,Z1506⟩,(R u123 Z2206 123),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3220,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1002,Z3919,Z1002,Z1002⟩,Z1628,Z2367⟩,⟨⟨Z478,Z3316,Z478,Z478⟩,⟨Z1178,Z3992,Z1178,Z1178⟩,Z1837,Z2478⟩,⟨⟨(R u6 Z635 6),Z3522,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1404,Z4066,Z1404,Z1404⟩,(R u71 Z2003 71),(R u117 Z2736 117)⟩,⟨⟨(R u65 Z821 65),Z3762,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1525,Z4146,Z1525,Z1525⟩,Z2237,Z2890⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3257,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u117 Z1048 117),Z3939,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1693,Z2388⟩,⟨⟨Z526,Z3351,Z526,Z526⟩,⟨Z1214,Z4012,Z1214,Z1214⟩,(R u117 Z1881 117),(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z686,Z3593,Z686,Z686⟩,⟨Z1421,Z4086,Z1421,Z1421⟩,Z2048,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u114 Z889 114),Z3829,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1543,Z2263,(R u58 (R u57 Z2949 57) 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u123 (R u121 Z3026 121) 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z903,Z3858,Z903,Z903⟩,Z1552,Z2268⟩,⟨⟨(R u71 Z309 71),Z3267,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1065 6),Z3944,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u114 Z1725 114),Z2394⟩,⟨⟨Z534,Z3375,Z534,Z534⟩,⟨Z1312,Z4017,Z1312,Z1312⟩,(R u117 Z1890 117),Z2604⟩,⟨⟨(R u7 Z697 7),Z3613,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1428,Z4091,Z1428,Z1428⟩,Z2060,(R u114 Z2791 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3077 u59 59),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3883,Z939,Z939⟩,Z1576,Z2317⟩,⟨⟨(R u1 Z370 1),Z3283,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),Z3961,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,Z2420⟩,⟨⟨Z574,Z3432,Z574,Z574⟩,⟨Z1356,Z4035,Z1356,Z1356⟩,(R u70 Z1940 70),Z2656⟩,⟨⟨Z739,Z3658,Z739,Z739⟩,⟨(R (R Z1480 u89 89) u125 125),Z4111,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2175,(R u117 Z2834 117)⟩⟩,⟨⟨⟨Z161,Z3198,Z161,Z161⟩,⟨Z978,Z3908,Z978,Z978⟩,Z1611,Z2345⟩,⟨⟨Z457,Z3305,Z457,Z457⟩,⟨(R u71 Z1150 71),Z3981,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1805,Z2460⟩,⟨⟨Z613,Z3491,Z613,Z613⟩,⟨Z1386,Z4053,Z1386,Z1386⟩,(R u7 Z1976 7),(R u114 Z2686 114)⟩,⟨⟨Z778,Z3724,Z778,Z778⟩,⟨Z1511,Z4131,Z1511,Z1511⟩,Z2226,Z2863⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3236 u59 59),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1025 u5 5),Z3924,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1638,Z2374⟩,⟨⟨Z493,Z3321,Z493,Z493⟩,⟨Z1193,Z3997,Z1193,Z1193⟩,Z1847,Z2484⟩,⟨⟨(R u70 Z661 70),Z3563,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1409,Z4073,Z1409,Z1409⟩,Z2017,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R Z868 u50 50),Z3789,(R Z868 u50 50),(R Z868 u50 50)⟩,⟨Z1531,Z4162,Z1531,Z1531⟩,Z2243,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u123 (R u121 Z3036 121) 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z3862,Z913,Z913⟩,Z1562,Z2272⟩,⟨⟨(R u71 Z313 71),Z3271,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z3948,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u114 Z1733 114),Z2401⟩,⟨⟨Z551,Z3382,Z551,Z551⟩,⟨(R (R Z1320 u89 89) u122 122),Z4021,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1905,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u7 Z706 7),Z3617,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4096,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2117,(R u114 Z2796 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 Z3086 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z949,Z3895,Z949,Z949⟩,Z1582,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3293,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z3967,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,Z2430⟩,⟨⟨Z578,Z3437,Z578,Z578⟩,⟨(R Z1369 u89 89),Z4039,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1947 70),Z2666⟩,⟨⟨Z751,Z3670,Z751,Z751⟩,⟨Z1484,Z4115,Z1484,Z1484⟩,(R (R Z2193 u41 41) u59 59),Z2838⟩⟩,⟨⟨⟨Z188,(R (R Z3205 u122 122) u125 125),Z188,Z188⟩,⟨Z994,Z3912,Z994,Z994⟩,Z1617,Z2359⟩,⟨⟨Z466,Z3309,Z466,Z466⟩,⟨(R u71 Z1156 71),Z3985,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1823,Z2465⟩,⟨⟨Z622,Z3505,Z622,Z622⟩,⟨Z1391,Z4059,Z1391,Z1391⟩,(R u71 Z1991 71),Z2690⟩,⟨⟨Z787,Z3741,Z787,Z787⟩,⟨Z1516,Z4137,Z1516,Z1516⟩,Z2230,Z2875⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 Z3244 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1034 117),Z3932,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u1 Z1647 1),Z2379⟩,⟨⟨Z503,Z3328,Z503,Z503⟩,⟨Z1200,Z4003,Z1200,Z1200⟩,Z1851,(R u114 Z2579 114)⟩,⟨⟨(R u70 Z670 70),Z3574,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1414,Z4077,Z1414,Z1414⟩,Z2028,Z2768⟩,⟨⟨(R u114 Z875 114),Z3813,(R u114 Z875 114),(R u114 Z875 114)⟩,⟨Z1535,Z4166,Z1535,Z1535⟩,Z2253,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 (R u121 Z3040 121) 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z3868,Z924,Z924⟩,Z1566,Z2285⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3275,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z3953,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,Z2411⟩,⟨⟨Z555,Z3388,Z555,Z555⟩,⟨Z1330,Z4026,Z1330,Z1330⟩,(R u6 Z1915 6),(R u123 Z2629 123)⟩,⟨⟨(R u71 Z721 71),Z3632,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1456,Z4101,Z1456,Z1456⟩,Z2158,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3096,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z3900,Z958,Z958⟩,Z1586,Z2331⟩,⟨⟨Z421,Z3297,Z421,Z421⟩,⟨(R u7 Z1127 7),Z3973,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,Z2435⟩,⟨⟨Z596,Z3445,Z596,Z596⟩,⟨Z1378,Z4045,Z1378,Z1378⟩,Z1952,(R u114 Z2676 114)⟩,⟨⟨Z760,Z3696,Z760,Z760⟩,⟨Z1493,Z4121,Z1493,Z1493⟩,Z2201,(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3209 u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z3916,Z999,Z999⟩,Z1621,Z2363⟩,⟨⟨Z472,Z3313,Z472,Z472⟩,⟨Z1172,Z3989,Z1172,Z1172⟩,Z1831,Z2470⟩,⟨⟨(R Z630 u69 69),Z3512,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1395,Z4063,Z1395,Z1395⟩,(R u71 Z1999 71),Z2698⟩,⟨⟨(R u1 Z795 1),Z3759,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1520,Z4143,Z1520,Z1520⟩,Z2234,Z2885⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u123 Z3254 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,Z3936,Z1041,Z1041⟩,(R u65 Z1673 65),Z2383⟩,⟨⟨Z521,Z3337,Z521,Z521⟩,⟨Z1210,Z4009,Z1210,Z1210⟩,(R (R Z1875 u5 5) u53 53),(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3579,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1418,Z4081,Z1418,Z1418⟩,Z2042,(R u117 Z2782 117)⟩,⟨⟨Z882,Z3824,Z882,Z882⟩,Z1539,Z2260,Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u58 Z3064 58),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z3876,Z929,Z929⟩,Z1571,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3279,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z3957,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,Z2415⟩,⟨⟨Z566,Z3412,Z566,Z566⟩,⟨(R (R Z1346 u25 25) u59 59),Z4031,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1923 6),Z2652⟩,⟨⟨(R u71 Z729 71),Z3652,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4105,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2167 u105 105) u122 122),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,Z3904,Z974,Z974⟩,Z1601,Z2340⟩,⟨⟨Z450,Z3301,Z450,Z450⟩,⟨(R u71 Z1142 71),Z3977,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1797,Z2456⟩,⟨⟨Z607,Z3472,Z607,Z607⟩,⟨Z1382,Z4049,Z1382,Z1382⟩,(R u7 Z1967 7),Z2680⟩,⟨⟨Z771,Z3718,Z771,Z771⟩,⟨Z1507,Z4126,Z1507,Z1507⟩,(R Z2218 u105 105),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3231,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1003,Z3920,Z1003,Z1003⟩,Z1634,Z2368⟩,⟨⟨Z480,Z3317,Z480,Z480⟩,⟨Z1181,Z3993,Z1181,Z1181⟩,Z1839,Z2479⟩,⟨⟨(R u6 Z641 6),Z3524,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1405,Z4067,Z1405,Z1405⟩,(R u71 Z2004 71),(R u117 Z2742 117)⟩,⟨⟨(R u65 Z824 65),Z3763,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1526,Z4154,Z1526,Z1526⟩,Z2239,Z2891⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3261 u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z3940,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1718 u50 50),Z2389⟩,⟨⟨Z527,Z3352,Z527,Z527⟩,⟨Z1269,Z4013,Z1269,Z1269⟩,Z1883,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u7 Z688 7),Z3596,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1422,Z4087,Z1422,Z1422⟩,Z2049,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨Z892,Z3830,Z892,Z892⟩,Z1544,Z2264,(R u58 (R u57 Z2950 57) 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u123 (R u121 Z3027 121) 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,Z3859,Z905,Z905⟩,Z1553,Z2269⟩,⟨⟨(R u71 Z310 71),Z3268,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),Z3945,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u114 Z1727 114),Z2395⟩,⟨⟨Z537,Z3376,Z537,Z537⟩,⟨(R (R Z1317 u89 89) u122 122),Z4018,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u117 Z1892 117),Z2613⟩,⟨⟨(R u7 Z700 7),Z3614,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1431,Z4092,Z1431,Z1431⟩,Z2061,(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 Z3083 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z3884,Z945,Z945⟩,Z1578,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3284,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,Z3962,Z1105,Z1105⟩,Z1772,Z2421⟩,⟨⟨Z575,Z3433,Z575,Z575⟩,⟨(R u123 Z1357 123),Z4036,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u70 Z1941 70),Z2657⟩,⟨⟨Z745,Z3660,Z745,Z745⟩,⟨Z1481,Z4112,Z1481,Z1481⟩,Z2177,(R u117 Z2835 117)⟩⟩,⟨⟨⟨Z162,Z3199,Z162,Z162⟩,⟨Z984,Z3909,Z984,Z984⟩,Z1612,Z2356⟩,⟨⟨Z459,Z3306,Z459,Z459⟩,⟨(R u71 Z1152 71),Z3982,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1820,Z2461⟩,⟨⟨Z616,Z3498,Z616,Z616⟩,⟨Z1387,Z4054,Z1387,Z1387⟩,(R u7 Z1978 7),(R u114 Z2687 114)⟩,⟨⟨Z781,Z3735,Z781,Z781⟩,⟨Z1512,Z4132,Z1512,Z1512⟩,Z2227,Z2865⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3237 u59 59) u61 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3927,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1639,Z2376⟩,⟨⟨Z495,Z3322,Z495,Z495⟩,⟨Z1194,Z3998,Z1194,Z1194⟩,Z1848,Z2485⟩,⟨⟨(R u70 Z664 70),Z3564,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1411,Z4074,Z1411,Z1411⟩,Z2019,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R Z870 u50 50),Z3791,(R Z870 u50 50),(R Z870 u50 50)⟩,⟨Z1532,Z4163,Z1532,Z1532⟩,Z2250,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u123 (R u121 Z3037 121) 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z3863,Z916,Z916⟩,Z1563,Z2274⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3272,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z3949,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u114 Z1736 114),Z2404⟩,⟨⟨Z552,Z3384,Z552,Z552⟩,⟨(R Z1321 u122 122),Z4022,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1909 6),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3619,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1452 u61 61),Z4098,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2139 u41 41),(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 Z3087 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z3896,Z950,Z950⟩,Z1583,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3294,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z3968,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1777,Z2432⟩,⟨⟨Z579,Z3439,Z579,Z579⟩,⟨Z1375,Z4040,Z1375,Z1375⟩,(R u70 Z1949 70),Z2667⟩,⟨⟨Z752,Z3680,Z752,Z752⟩,⟨Z1485,Z4117,Z1485,Z1485⟩,(R (R Z2194 u41 41) u59 59),Z2839⟩⟩,⟨⟨⟨Z189,(R (R Z3206 u122 122) u125 125),Z189,Z189⟩,⟨Z995,Z3913,Z995,Z995⟩,Z1618,Z2360⟩,⟨⟨Z468,Z3310,Z468,Z468⟩,⟨Z1163,Z3986,Z1163,Z1163⟩,Z1824,Z2466⟩,⟨⟨Z625,Z3508,Z625,Z625⟩,⟨Z1392,Z4060,Z1392,Z1392⟩,(R u71 Z1993 71),Z2691⟩,⟨⟨Z789,Z3756,Z789,Z789⟩,⟨Z1517,Z4138,Z1517,Z1517⟩,Z2231,Z2880⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3245,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z3933,Z1035,Z1035⟩,(R u1 Z1653 1),Z2380⟩,⟨⟨Z504,Z3331,Z504,Z504⟩,⟨Z1202,Z4004,Z1202,Z1202⟩,Z1852,(R u114 Z2580 114)⟩,⟨⟨(R u70 Z673 70),Z3575,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1415,Z4078,Z1415,Z1415⟩,Z2033,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z876,Z3816,Z876,Z876⟩,⟨Z1536,Z4167,Z1536,Z1536⟩,Z2254,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 (R u121 Z3041 121) 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z3873,Z925,Z925⟩,Z1567,Z2291⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3276,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),Z3954,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1749,Z2412⟩,⟨⟨Z562,Z3390,Z562,Z562⟩,⟨Z1339,Z4028,Z1339,Z1339⟩,(R u6 Z1918 6),(R u123 Z2637 123)⟩,⟨⟨(R u71 Z723 71),Z3633,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1457,Z4102,Z1457,Z1457⟩,Z2161,Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3097,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z3901,Z961,Z961⟩,Z1587,Z2332⟩,⟨⟨Z437,Z3298,Z437,Z437⟩,⟨(R u7 Z1129 7),Z3974,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1794,Z2439⟩,⟨⟨Z599,Z3446,Z599,Z599⟩,⟨Z1379,Z4046,Z1379,Z1379⟩,Z1958,(R u114 Z2677 114)⟩,⟨⟨Z761,Z3708,Z761,Z761⟩,⟨Z1494,Z4122,Z1494,Z1494⟩,(R u123 Z2202 123),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3210 u122 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z3917,Z1000,Z1000⟩,Z1623,Z2365⟩,⟨⟨Z474,Z3314,Z474,Z474⟩,⟨Z1174,Z3990,Z1174,Z1174⟩,Z1833,Z2473⟩,⟨⟨(R Z631 u69 69),Z3515,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1402,Z4064,Z1402,Z1402⟩,(R u71 Z2000 71),(R u117 Z2729 117)⟩,⟨⟨(R u1 Z804 1),Z3760,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1522,Z4144,Z1522,Z1522⟩,Z2235,Z2887⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u123 Z3255 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u117 Z1043 117),Z3937,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u65 Z1679 65),Z2385⟩,⟨⟨Z522,Z3339,Z522,Z522⟩,⟨Z1212,Z4010,Z1212,Z1212⟩,(R (R Z1877 u5 5) u53 53),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3589,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1419,Z4082,Z1419,Z1419⟩,Z2043,(R u117 Z2783 117)⟩,⟨⟨(R u114 Z884 114),Z3826,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1540,Z2261,Z2911⟩⟩⟩,⟨⟨⟨⟨Z35,(R u58 Z3065 58),Z35,Z35⟩,⟨Z933,Z3880,Z933,Z933⟩,Z1572,Z2304⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3280,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),Z3958,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1757,Z2416⟩,⟨⟨Z567,Z3413,Z567,Z567⟩,⟨(R Z1347 u59 59),Z4032,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1924 6),Z2653⟩,⟨⟨(R u71 Z730 71),Z3653,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4107,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2168 u105 105) u122 122),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u58 Z3175 58),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z975,Z3905,Z975,Z975⟩,Z1607,Z2341⟩,⟨⟨Z451,Z3302,Z451,Z451⟩,⟨(R u71 Z1144 71),Z3978,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1798,Z2457⟩,⟨⟨Z609,Z3477,Z609,Z609⟩,⟨Z1383,Z4050,Z1383,Z1383⟩,(R u7 Z1968 7),Z2683⟩,⟨⟨Z772,Z3719,Z772,Z772⟩,⟨Z1508,Z4128,Z1508,Z1508⟩,Z2223,Z2857⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3232 u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z3921,Z1004,Z1004⟩,Z1635,Z2369⟩,⟨⟨Z481,Z3318,Z481,Z481⟩,⟨Z1184,Z3994,Z1184,Z1184⟩,Z1841,Z2480⟩,⟨⟨(R u6 Z647 6),Z3545,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1406,Z4068,Z1406,Z1406⟩,Z2005,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3764,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1528,Z4155,Z1528,Z1528⟩,Z2240,Z2892⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3264,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z3941,Z1057,Z1057⟩,Z1721,Z2390⟩,⟨⟨Z528,Z3353,Z528,Z528⟩,⟨(R Z1290 u25 25),Z4014,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u117 Z1884 117),Z2594⟩,⟨⟨(R u7 Z691 7),Z3598,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1423,Z4088,Z1423,Z1423⟩,Z2051,(R u117 Z2787 117)⟩,⟨⟨Z898,Z3831,Z898,Z898⟩,Z1547,Z2265,(R u58 (R u57 Z2952 57) 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u123 (R u121 Z3028 121) 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z3860,Z907,Z907⟩,Z1555,Z2270⟩,⟨⟨(R u71 Z311 71),Z3269,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z3946,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1730,Z2398⟩,⟨⟨Z549,Z3378,Z549,Z549⟩,⟨(R (R Z1318 u89 89) u122 122),Z4019,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u117 Z1895 117),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u7 Z703 7),Z3615,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1436,Z4093,Z1436,Z1436⟩,Z2062,Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 Z3084 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z3885,Z947,Z947⟩,Z1579,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3291,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z3963,Z1110,Z1110⟩,Z1773,Z2422⟩,⟨⟨Z576,Z3434,Z576,Z576⟩,⟨(R u123 Z1358 123),Z4037,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u70 Z1944 70),Z2664⟩,⟨⟨Z746,Z3663,Z746,Z746⟩,⟨Z1482,Z4113,Z1482,Z1482⟩,Z2188,(R u117 Z2836 117)⟩⟩,⟨⟨⟨Z163,Z3200,Z163,Z163⟩,⟨Z986,Z3910,Z986,Z986⟩,Z1613,Z2357⟩,⟨⟨Z460,Z3307,Z460,Z460⟩,⟨(R u71 Z1153 71),Z3983,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1821,Z2463⟩,⟨⟨Z618,Z3500,Z618,Z618⟩,⟨Z1388,Z4055,Z1388,Z1388⟩,Z1979,(R u114 Z2688 114)⟩,⟨⟨Z784,Z3737,Z784,Z784⟩,⟨Z1513,Z4134,Z1513,Z1513⟩,Z2228,Z2866⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 Z3242 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1031,Z3928,Z1031,Z1031⟩,Z1640,Z2377⟩,⟨⟨Z500,Z3324,Z500,Z500⟩,⟨Z1196,Z3999,Z1196,Z1196⟩,Z1849,Z2486⟩,⟨⟨(R u70 Z667 70),Z3566,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1412,Z4075,Z1412,Z1412⟩,Z2022,Z2753⟩,⟨⟨Z872,Z3792,Z872,Z872⟩,⟨Z1533,Z4164,Z1533,Z1533⟩,Z2251,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 (R u121 Z3038 121) 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z3864,Z919,Z919⟩,Z1564,Z2276⟩,⟨⟨Z315,Z3273,Z315,Z315⟩,⟨(R u6 Z1077 6),Z3950,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1741,Z2409⟩,⟨⟨Z553,Z3385,Z553,Z553⟩,⟨Z1322,Z4023,Z1322,Z1322⟩,(R u6 Z1912 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 Z717 71),Z3620,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4099,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2154,Z2806⟩⟩,⟨⟨⟨Z88,(R u123 Z3088 123),Z88,Z88⟩,⟨Z951,Z3897,Z951,Z951⟩,Z1584,Z2329⟩,⟨⟨(R u65 Z405 65),Z3295,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z3971,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1778,Z2433⟩,⟨⟨Z580,Z3441,Z580,Z580⟩,⟨Z1376,Z4042,Z1376,Z1376⟩,(R u70 Z1950 70),(R u114 Z2674 114)⟩,⟨⟨Z755,Z3689,Z755,Z755⟩,⟨Z1488,Z4119,Z1488,Z1488⟩,(R Z2195 u59 59),Z2840⟩⟩,⟨⟨⟨Z190,(R (R Z3207 u122 122) u125 125),Z190,Z190⟩,⟨Z996,Z3914,Z996,Z996⟩,Z1619,Z2361⟩,⟨⟨Z469,Z3311,Z469,Z469⟩,⟨Z1168,Z3987,Z1168,Z1168⟩,Z1825,Z2467⟩,⟨⟨(R Z627 u69 69),Z3509,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1393,Z4061,Z1393,Z1393⟩,(R u71 Z1994 71),Z2692⟩,⟨⟨Z790,Z3757,Z790,Z790⟩,⟨Z1518,Z4139,Z1518,Z1518⟩,Z2232,Z2881⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3246,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u117 Z1037 117),Z3934,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R (R Z1661 u41 41) u49 49),Z2381⟩,⟨⟨Z507,Z3333,Z507,Z507⟩,⟨Z1204,Z4007,Z1204,Z1204⟩,Z1857,(R u114 Z2583 114)⟩,⟨⟨(R u70 Z674 70),Z3577,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1416,Z4079,Z1416,Z1416⟩,Z2034,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u114 Z878 114),Z3817,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1537,Z2255,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 Z3050 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z3874,Z926,Z926⟩,Z1569,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3277,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z3955,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,Z2413⟩,⟨⟨Z563,Z3401,Z563,Z563⟩,⟨(R (R Z1344 u25 25) u59 59),Z4029,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1920 6),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z726 71),Z3645,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1462,Z4103,Z1462,Z1462⟩,(R (R Z2164 u105 105) u122 122),Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3098,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z972,Z3902,Z972,Z972⟩,Z1593,Z2333⟩,⟨⟨Z446,Z3299,Z446,Z446⟩,⟨(R u7 Z1130 7),Z3975,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1795,Z2444⟩,⟨⟨(R Z601 u5 5),Z3469,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1380,Z4047,Z1380,Z1380⟩,(R u7 Z1962 7),Z2678⟩,⟨⟨Z763,Z3710,Z763,Z763⟩,⟨Z1497,Z4123,Z1497,Z1497⟩,Z2203,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3211,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1001,Z3918,Z1001,Z1001⟩,Z1626,Z2366⟩,⟨⟨Z477,Z3315,Z477,Z477⟩,⟨Z1176,Z3991,Z1176,Z1176⟩,Z1836,Z2476⟩,⟨⟨Z633,Z3519,Z633,Z633⟩,⟨Z1403,Z4065,Z1403,Z1403⟩,(R u71 Z2002 71),(R u117 Z2730 117)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3761,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1523,Z4145,Z1523,Z1523⟩,Z2236,Z2888⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u123 Z3256 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u117 Z1045 117),Z3938,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R (R Z1687 u105 105) u113 113),Z2387⟩,⟨⟨Z525,Z3341,Z525,Z525⟩,⟨Z1213,Z4011,Z1213,Z1213⟩,Z1879,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z682,Z3591,Z682,Z682⟩,⟨Z1420,Z4084,Z1420,Z1420⟩,Z2045,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u114 Z886 114),Z3828,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1541,Z2262,(R u58 (R u57 Z2947 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u58 Z3067 58),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3881,Z935,Z935⟩,Z1573,Z2306⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3281,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z3959,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1760,Z2418⟩,⟨⟨Z568,Z3424,Z568,Z568⟩,⟨(R (R Z1348 u25 25) u59 59),Z4033,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1935 70),Z2654⟩,⟨⟨(R u71 Z732 71),Z3654,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1478 u125 125),Z4109,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2169 u122 122),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3178,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z3906,Z976,Z976⟩,Z1609,Z2342⟩,⟨⟨Z453,Z3303,Z453,Z453⟩,⟨(R u71 Z1146 71),Z3979,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,Z2458⟩,⟨⟨Z610,Z3488,Z610,Z610⟩,⟨Z1384,Z4051,Z1384,Z1384⟩,(R u7 Z1971 7),(R u114 Z2684 114)⟩,⟨⟨Z775,Z3721,Z775,Z775⟩,⟨Z1509,Z4129,Z1509,Z1509⟩,Z2224,Z2859⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3233 u59 59) u61 61),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1006,Z3922,Z1006,Z1006⟩,Z1636,Z2371⟩,⟨⟨Z484,Z3319,Z484,Z484⟩,⟨Z1187,Z3995,Z1187,Z1187⟩,Z1842,Z2482⟩,⟨⟨(R u6 Z648 6),Z3546,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1407,Z4069,Z1407,Z1407⟩,Z2011,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3784,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1529,Z4156,Z1529,Z1529⟩,Z2241,Z2896⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3265,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z3942,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u114 Z1722 114),Z2392⟩,⟨⟨Z532,Z3372,Z532,Z532⟩,⟨Z1306,Z4015,Z1306,Z1306⟩,(R u117 Z1886 117),Z2600⟩,⟨⟨(R u7 Z694 7),Z3602,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1426,Z4089,Z1426,Z1426⟩,Z2054,(R u117 Z2788 117)⟩,⟨⟨Z900,Z3832,Z900,Z900⟩,Z1549,Z2266,(R u58 (R u57 Z2953 57) 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471393 ok2471393)
