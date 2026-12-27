import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8121147447) (lf 155653) (lf 155653)) (node (lf 56627600613411) (lf 11274616839) (lf 56627600613411) (lf 56627600613411)) (lf 12953575611) (lf 104576584816600607743361050)) (node (node (lf 9961593105864873607174) (lf 3195149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 14967070927)) (node (node (lf 118209782161559) (lf 3244351) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148056213) (lf 119859250413626) (lf 12148056213) (lf 12148056213)) (lf 13758980293) (lf 62129454227497)) (node (node (lf 1302559) (lf 3506547) (lf 1302559) (lf 1302559)) (node (lf 9150449853405433594024) (lf 15705358438) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 48934106488855) (lf 9298226494919463764140))) (node (node (node (lf 73733) (lf 2072701) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 14630469639) (lf 127005338427555) (lf 127005338427555)) (lf 35738356162593) (lf 68725718605901)) (node (node (lf 1187977) (lf 3277079) (lf 1187977) (lf 1187977)) (node (lf 4228243499) (lf 136349643374616) (lf 4228243499) (lf 4228243499)) (lf 7896134315035445444742) (lf 8302034753247350751392)) (node (node (lf 88520954929301) (lf 3244363) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091735) (lf 131954281152576) (lf 105015777091735) (lf 105015777091735)) (lf 100949364644900102929465414) (lf 136904835915945)) (node (node (lf 8191210140627843104918) (lf 57349) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 48934106603593) (lf 131407411994799))) (node (node (node (lf 1630343) (lf 15973728446) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 10200743953) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 869299194305118368) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 3211559) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446953) (lf 138549740404776) (lf 62126769446953) (lf 62126769446953)) (lf 128106595147913) (lf 13134550210374361710628)) (node (node (lf 32437539397651) (lf 3359067) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279136297) (lf 125358553464916) (lf 66524279136297) (lf 66524279136297)) (lf 123709085573321) (lf 131407546245323)) (node (node (lf 1335331) (lf 12482723845) (lf 1335331) (lf 1335331)) (lf 68723839311925) (lf 53332287234073) (lf 132507191877809))) (node (node (node (lf 9887797121271134814212) (lf 3227907) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204227498147) (lf 14362001425) (lf 129204227498147) (lf 129204227498147)) (lf 55530505183301) (lf 53332690034767)) (node (node (lf 7822230220957683957892) (lf 3424565) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 105565330604086) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 2214830107) (lf 3408231) (lf 2214830107) (lf 2214830107)) (node (lf 106115288719529) (lf 126458467762266) (lf 106115288719529) (lf 106115288719529)) (lf 5839151123) (lf 13429788193594314162220)) (node (node (lf 55528894308389) (lf 15435874309) (lf 55528894308389) (lf 55528894308389)) (lf 7084401006900703232156) (lf 119311307448473) (lf 811059)))) (node (node (node (node (lf 9518817198302440767492) (lf 2039929) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 12214255623) (lf 56628003266595) (lf 56628003266595)) (lf 12953575599) (lf 122060556427466)) (node (node (lf 1302663) (lf 3326221) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 100065759117336) (lf 12685025453) (lf 12685025453)) (lf 98530627489893313900199942) (lf 8265145767599913156766)) (node (node (lf 7895918115861830975622) (lf 3473729) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 15704997946) (lf 31339772698647) (lf 31339772698647)) (lf 14832771277) (lf 66528037642313)) (node (node (lf 4228112407) (lf 3408249) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399003) (lf 16108044400) (lf 34638710399003) (lf 34638710399003)) (lf 103367511432038939215151126) (lf 62129856897071))) (node (node (node (lf 1122437) (lf 8389369917) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 15301640199) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4362575905) (lf 53332555767837)) (node (node (lf 1204243) (lf 3490073) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 1013430876934635680)) (node (node (lf 119307817394327) (lf 3375445) (lf 119307817394327) (lf 119307817394327)) (node (lf 101167352037526) (lf 117661166649416) (lf 101167352037526) (lf 101167352037526)) (lf 16040730831) (lf 132506789388457)) (node (node (lf 87046201075363972919820304) (lf 139269) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103366643761306) (lf 66526963769431) (lf 16040911023))) (node (node (node (lf 79791760533807327459983364) (lf 8389599297) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289445) (lf 12080021521) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 139103322218701)) (node (node (lf 46731190542357) (lf 3408169) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849705) (lf 109963242962996) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 50031738707987) (lf 3342685) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023605) (lf 136353669906516) (lf 66524816023605) (lf 66524816023605)) (lf 132505178579145) (lf 130857723322570)) (node (node (lf 6644129827) (lf 13422362629) (lf 6644129827) (lf 6644129827)) (lf 106115557187765) (lf 119311441764553) (lf 8892402629997261095088))) (node (node (node (lf 1286277) (lf 3326211) (lf 1286277) (lf 1286277)) (node (lf 129205167022243) (lf 15033171985) (lf 129205167022243) (lf 129205167022243)) (lf 112713432342723) (lf 52232909938767)) (node (node (lf 30238650343447) (lf 3359031) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840803) (lf 119858981978166) (lf 3959840803) (lf 3959840803)) (lf 129207314768067) (lf 1908841)) (node (node (lf 6241624093) (lf 3244397) (lf 6241624093) (lf 6241624093)) (node (lf 136901614297257) (lf 138553095848026) (lf 136901614297257) (lf 136901614297257)) (lf 46734814781461) (lf 132507057873069)) (node (node (lf 95119098552483) (lf 16107044869) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808193998979228) (lf 136904298930329) (lf 2040037)))) (node (node (node (node (lf 1204359) (lf 13872496543862660726840) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 12885426183) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12819325111) (lf 122060489179290)) (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 116558433779736) (lf 15906349229) (lf 15906349229)) (lf 118210990497987) (lf 6510321745)) (node (node (lf 13745439023113) (lf 3227975) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 109964048269376) (lf 34638307581975) (lf 34638307581975)) (lf 15906611405) (lf 132506789404901)) (node (node (lf 12819112095) (lf 3539321) (lf 12819112095) (lf 12819112095)) (node (lf 32439015923739) (lf 138554572243056) (lf 32439015923739) (lf 32439015923739)) (lf 122609976533143) (lf 132507192090799))) (node (node (node (lf 1105927) (lf 16980484285) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 1916935) (lf 57727112241189) (lf 57727112241189)) (lf 106115691421857) (lf 123709890978005)) (node (node (lf 1812127763) (lf 3244315) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 117659019165736) (lf 11745452199) (lf 11745452199)) (lf 99135754491495030974873608) (lf 6913024067)) (node (node (lf 119307817394313) (lf 3490133) (lf 119307817394313) (lf 119307817394313)) (node (lf 35737953558581) (lf 126457259802696) (lf 35737953558581) (lf 35737953558581)) (lf 14966972615) (lf 136905372803273)) (node (node (lf 123705863954585) (lf 10200743941) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311931) (lf 66526426882073) (lf 62129856946225))) (node (node (node (lf 7379382255801213173892) (lf 8121098337) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 12482723857) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624713411) (lf 9298167940976811344076)) (node (node (lf 83418980732527781374738436) (lf 3162411) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607917) (lf 123157382692916) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443769480) (lf 56631493189671)) (node (node (lf 102814874558611) (lf 3514795) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953443865) (lf 125358687682646) (lf 35737953443865) (lf 35737953443865)) (lf 8855378520966094717072) (lf 130857655943338)) (node (node (lf 93469629776035) (lf 14362001413) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021045) (lf 136904298930391) (lf 1007735))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 15435874321) (lf 3288703019) (lf 3288703019)) (lf 125908377215173) (lf 15101321435)) (node (node (lf 47832447049751) (lf 3506487) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661720085) (lf 15704965174) (lf 33538661720085) (lf 33538661720085)) (lf 5167996997) (lf 57731273498665)) (node (node (lf 14832345243) (lf 3375473) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184565) (lf 131956428636256) (lf 136902151184565) (lf 136902151184565)) (lf 12544200349672429731860) (lf 132507057823949)) (node (node (lf 125905692598437) (lf 16912449541) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211743) (lf 9150562459341049888920) (lf 2072789)))) (node (node (node (node (lf 1597587) (lf 136904768684216) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 14227767303) (lf 127004935774371) (lf 127004935774371)) (lf 12819292319) (lf 53332555816989)) (node (node (lf 139273) (lf 3277077) (lf 139273) (lf 139273)) (node (lf 3288719399) (lf 125354526933016) (lf 3288719399) (lf 3288719399)) (lf 127008023060679) (lf 123710025179297)) (node (node (lf 84628054252200188107210772) (lf 3408201) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93696104703966975552176150) (lf 123158187999296) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6376005711) (lf 136905372803303)) (node (node (lf 14966579355) (lf 3391869) (lf 14966579355) (lf 14966579355)) (lf 94905178124557991190806554) (lf 999917878962077846) (lf 16175194319))) (node (node (node (lf 581639) (lf 1949918) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 16643981319) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171377) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3244321) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 126455112319016) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 59930162520101)) (node (node (lf 7969822186296669536392) (lf 3424599) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558569) (lf 138551887888456) (lf 35737953558569) (lf 35737953558569)) (lf 62128917192783) (lf 9150666052579048063176)) (node (node (lf 123708011454617) (lf 12080021509) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860077) (lf 66526426865737) (lf 132507192107241))) (node (node (node (lf 630801) (lf 3162371) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 13422362641) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 9298154428528259072156)) (node (node (lf 117108525703317) (lf 3178801) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497287824) (lf 131953475846196) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1486237360156401730) (lf 108203214782563847118569510)) (node (node (lf 120409073868947) (lf 3457381) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288719541) (lf 136353804124246) (lf 106115288719541) (lf 106115288719541)) (lf 5704933443) (lf 62129722662957)) (node (node (lf 29140078338083) (lf 15033171973) (lf 29140078338083) (lf 29140078338083)) (lf 106115557138589) (lf 136903762043033) (lf 1007715))) (node (node (node (lf 385041) (lf 3211529) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 16107044881) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 123710025162911)) (node (node (lf 100615582834835) (lf 3440955) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363446580124630417428) (lf 105565599039546) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755205) (lf 66527500754985)) (node (node (lf 12684861589) (lf 3359091) (lf 12684861589) (lf 12684861589)) (node (lf 106115288604825) (lf 15705342052) (lf 106115288604825) (lf 106115288604825)) (lf 14832836821) (lf 9298240007368016167116)) (node (node (lf 8412526037914533249156) (lf 1105937) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11732417495893667069982) (lf 67626341195803) (lf 1745077))))) (node (node (node (node (node (lf 286725) (lf 7986798679) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 11275395112) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372719) (lf 122610379350219)) (node (node (lf 1302673) (lf 3244301) (lf 1302673) (lf 1302673)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 14967070879)) (node (node (lf 118209782145171) (lf 3277119) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163456660) (lf 123157785346106) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 66527500738633)) (node (node (lf 4228128799) (lf 3539315) (lf 4228128799) (lf 4228128799)) (node (lf 9150449853405433594008) (lf 131956831289446) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 47834326425623) (lf 9298240007367613317292))) (node (node (node (lf 172037) (lf 8389615725) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 14630838362) (lf 127005875298467) (lf 127005875298467)) (lf 4362592305) (lf 68725718605853)) (node (node (lf 1319057) (lf 3375385) (lf 1319057) (lf 1319057)) (node (lf 4228243495) (lf 138548666662936) (lf 4228243495) (lf 4228243495)) (lf 8486430125394151096454) (lf 1013431976714764448)) (node (node (lf 84122774184073) (lf 3260747) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 136352327729216) (lf 105015642742935) (lf 105015642742935)) (lf 14027448523) (lf 128108608430249)) (node (node (lf 1318945) (lf 1105925) (lf 1318945) (lf 1318945)) (lf 104466222637226) (lf 66526426882133) (lf 16040943823))) (node (node (node (lf 1122313) (lf 15973728446) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 10201735192) (lf 97318121824421) (lf 97318121824421)) (lf 869299194305052832) (lf 123709890928845)) (node (node (lf 46731190509587) (lf 3227943) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494649641645491191824) (lf 100067638165556) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107132035269) (lf 13134568226422339960868)) (node (node (lf 50031738724379) (lf 3391835) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136281) (lf 126458065109076) (lf 66524279136281) (lf 66524279136281)) (lf 132505178595529) (lf 131407546245291)) (node (node (lf 2885984291) (lf 12483338298) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 66526963769369) (lf 132507057856721))) (node (node (node (lf 1286289) (lf 3252619) (lf 1286289) (lf 1286289)) (node (lf 129205167038635) (lf 14362484822) (lf 129205167038635) (lf 129205167038635)) (lf 55531042054213) (lf 53332690034719)) (node (node (lf 1237015) (lf 3473717) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 109963377180726) (lf 3959873587) (lf 3959873587)) (lf 120410416439491) (lf 127558852591782)) (node (node (lf 1946378261) (lf 3457383) (lf 1946378261) (lf 1946378261)) (node (lf 106115288719513) (lf 15705260122) (lf 106115288719513) (lf 106115288719513)) (lf 6107586627) (lf 132507057873125)) (node (node (lf 55528894341157) (lf 15436128358) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697964) (lf 136903762026649) (lf 679987)))) (node (node (node (node (lf 1204357) (lf 8121032793) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 12214919222) (lf 56628540137507) (lf 56628540137507)) (lf 12953575583) (lf 122060556427418)) (node (node (lf 1433735) (lf 3162383) (lf 1433735) (lf 1433735)) (node (lf 15906250925) (lf 102264782405656) (lf 15906250925) (lf 15906250925)) (lf 98531217785703672605851654) (lf 1843297)) (node (node (lf 7896026205551489900678) (lf 3522881) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424767508503) (lf 131953878499386) (lf 65424767508503) (lf 65424767508503)) (lf 15906513101) (lf 66528037642281)) (node (node (lf 6375596055) (lf 3449251) (lf 6375596055) (lf 6375596055)) (node (lf 33539064487963) (lf 16644915320) (lf 33539064487963) (lf 33539064487963)) (lf 103367511405016791359471638) (lf 132507192090855))) (node (node (node (lf 1220741) (lf 68726792364093) (lf 1220741) (lf 1220741)) (node (lf 8486322024707362447494) (lf 15301927012) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4362477601) (lf 68725718556749)) (node (node (lf 1543675923) (lf 3522841) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 105564391079976) (lf 11879702695) (lf 11879702695)) (lf 48933703852101) (lf 6913040483)) (node (node (lf 88520954912905) (lf 3391829) (lf 88520954912905) (lf 88520954912905)) (node (lf 855785096552431766) (lf 119860189937736) (lf 855785096552431766) (lf 855785096552431766)) (lf 13893198023) (lf 136904835899593)) (node (node (lf 88521357631641) (lf 1187845) (lf 88521357631641) (lf 88521357631641)) (lf 104466155389082) (lf 53332287348761) (lf 8855513644349823500462))) (node (node (node (lf 79791760605864921497911300) (lf 8389533793) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 12080783412) (lf 101716705222793) (lf 101716705222793)) (lf 5570650179) (lf 139103322218653)) (node (node (lf 46732801155093) (lf 3457321) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 116560312827956) (lf 132504104607919) (lf 132504104607919)) (lf 7969930299079227113608) (lf 57731273482311)) (node (node (lf 10404224882845128286226) (lf 3318163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638497305) (lf 138552693194836) (lf 31339638497305) (lf 31339638497305)) (lf 132506252353741) (lf 130857723322538)) (node (node (lf 11208532131) (lf 13422862408) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 136903762043093) (lf 1085498367919390896))) (node (node (node (lf 1417349) (lf 3416479) (lf 1417349) (lf 1417349)) (node (lf 837765199746654370) (lf 15033573472) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111478853827) (lf 52232909938719)) (node (node (lf 47832447000599) (lf 3408183) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840787) (lf 123157516910646) (lf 3959840787) (lf 3959840787)) (lf 981897982156300482) (lf 62129454243941)) (node (node (lf 10805813403) (lf 3309933) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297241) (lf 125359358771296) (lf 136901614297241) (lf 136901614297241)) (lf 48933972254741) (lf 139104127639757)) (node (node (lf 99517145063587) (lf 16107217008) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 136903761928345) (lf 2040021)))) (node (node (node (node (lf 1335431) (lf 16712016089) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 12886007872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819325103) (lf 1810525)) (node (node (lf 1695919) (lf 3522835) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 117657945423896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007083520195) (lf 6510321697)) (node (node (lf 31338296188951) (lf 3260743) (lf 31338296188951) (lf 31338296188951)) (node (lf 65424633159703) (lf 116561118134336) (lf 65424633159703) (lf 65424633159703)) (lf 8707854109071898132676) (lf 136904835916005)) (node (node (lf 14966595743) (lf 3187075) (lf 14966595743) (lf 14966595743)) (node (lf 94905178124558541550665770) (lf 138555109113976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 122060287959238) (lf 16175194343))) (node (node (node (lf 73735) (lf 139104127525053) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 1917063) (lf 57727649128487) (lf 57727649128487)) (lf 106115691389105) (lf 123709890977997)) (node (node (lf 82814444134824463330082835) (lf 3277083) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226795) (lf 119858042454056) (lf 12819226795) (lf 12819226795)) (lf 99135754527523827993837576) (lf 6913024035)) (node (node (lf 6789122479188201341064) (lf 3539285) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339772813353) (lf 15705112648) (lf 31339772813353) (lf 31339772813353)) (lf 16040714439) (lf 136905372803241)) (node (node (lf 123708011454623) (lf 10201636888) (lf 123708011454623) (lf 123708011454623)) (lf 33539064504365) (lf 53332287332425) (lf 7584211025))) (node (node (node (lf 7379454313395251101828) (lf 8121098305) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 12483436602) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 8265136760400524181660)) (node (node (lf 99516071190675) (lf 3195179) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607913) (lf 125356405981236) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443753096) (lf 108203214782563847118798918)) (node (node (lf 120407060603027) (lf 3375461) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023593) (lf 126458199326806) (lf 66524816023593) (lf 66524816023593)) (lf 8855446076609906966672) (lf 1941613)) (node (node (lf 1351717) (lf 14362386518) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 123709622509721) (lf 974947))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 7822338331541218279556) (lf 123710025195679)) (node (node (lf 84022336846697872777953286) (lf 3522871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93089501971846011145191444) (lf 131953610063926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7315497035) (lf 66528037642343)) (node (node (lf 10805813397) (lf 3408241) (lf 10805813397) (lf 10805813397)) (node (lf 101716973658265) (lf 136354475212896) (lf 101716973658265) (lf 101716973658265)) (lf 12544182333624451366932) (lf 132507057823917)) (node (node (lf 125906229469349) (lf 16912523388) (lf 125906229469349) (lf 125906229469349)) (lf 34638576148527) (lf 9150593986187708924056) (lf 2072757)))) (node (node (node (node (lf 1597603) (lf 8389615707) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 14228185172) (lf 100617059377319) (lf 100617059377319)) (lf 7084410014100092207262) (lf 51133398294605)) (node (node (lf 270353) (lf 3162391) (lf 270353) (lf 270353)) (node (lf 4228259887) (lf 126454038577176) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 123710025113761)) (node (node (lf 84628054252196339615170568) (lf 3457353) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407757334) (lf 125357211287616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6375989319) (lf 132506789404873)) (node (node (lf 12819095703) (lf 3416479) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 122060220711062) (lf 16175194287))) (node (node (node (lf 1122439) (lf 1949886) (lf 1122439) (lf 1122439)) (node (lf 89464347790445215167578120) (lf 16644104312) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557105825) (lf 139103053766869)) (node (node (lf 84672462880915) (lf 3178789) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040583343) (lf 15704850472) (lf 16040583343) (lf 16040583343)) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 7969822190145161576584) (lf 3473751) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953558553) (lf 117661971955796) (lf 35737953558553) (lf 35737953558553)) (lf 62128917192777) (lf 9150666052579048063144)) (node (node (lf 7084274890716363292816) (lf 12080685108) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860061) (lf 48933972287513) (lf 132507192107217))) (node (node (node (lf 237573) (lf 3187075) (lf 237573) (lf 237573)) (node (lf 32438747504683) (lf 13422960712) (lf 32438747504683) (lf 32438747504683)) (lf 55530236715075) (lf 9298167940976408625308)) (node (node (lf 117110136316053) (lf 3260721) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 136351522422836) (lf 3691421747) (lf 3691421747)) (lf 129206509478091) (lf 131407143297191)) (node (node (lf 837756402579759250) (lf 3506533) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107974313) (lf 138552827412566) (lf 101717107974313) (lf 101717107974313)) (lf 5704933395) (lf 68726792429645)) (node (node (lf 55528894275619) (lf 15033475168) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472885) (lf 123709622493385) (lf 1007699))) (node (node (node (lf 647185) (lf 3227913) (lf 647185) (lf 647185)) (node (lf 7315234853) (lf 16107315312) (lf 7315234853) (lf 7315234853)) (lf 47833655337027) (lf 15101321423)) (node (node (lf 118207768879251) (lf 3522875) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464596172608667668) (lf 109963645616186) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497029) (lf 57731273269289)) (node (node (lf 14832345237) (lf 3391859) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184553) (lf 131956697071716) (lf 136902151184553) (lf 136902151184553)) (lf 121510330671253) (lf 9298240007368016167084)) (node (node (lf 8412526040113556504708) (lf 1187975) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405495) (lf 104576584825608357357961290) (lf 1135043460841767092))))) (node (node (node (node (node (lf 548869) (lf 7986798647) (lf 548869) (lf 548869)) (node (lf 56628003282983) (lf 12080021511) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372703) (lf 122610379350171)) (node (node (lf 1433745) (lf 3260685) (lf 1433745) (lf 1433745)) (node (lf 15906218155) (lf 92369177608216) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 14967038159)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 125356808634426) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 66527500738601)) (node (node (lf 2080595991) (lf 3252619) (lf 2080595991) (lf 2080595991)) (node (lf 9150449853405299277976) (lf 136354877866086) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 103367511432038939215151174) (lf 1957999))) (node (node (node (lf 303109) (lf 8389501021) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 15033171975) (lf 127005875364007) (lf 127005875364007)) (lf 4362592289) (lf 53332555767885)) (node (node (lf 1450129) (lf 3408153) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 98967321215016) (lf 7449468967) (lf 7449468967)) (lf 8486466157489704943750) (lf 1013431976714698912)) (node (node (lf 88520954929289) (lf 3342667) (lf 88520954929289) (lf 88520954929289)) (node (lf 104465954168998) (lf 138551351017536) (lf 104465954168998) (lf 104465954168998)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 53330676293657) (lf 1089543) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637210) (lf 48934106603545) (lf 16040943791))) (node (node (node (lf 40134926082057) (lf 8389599345) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 11274616849) (lf 128104447402149) (lf 128104447402149)) (lf 869299194036617376) (lf 139103322218709)) (node (node (lf 46732801122323) (lf 3260711) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 102266661453876) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906181) (lf 130307497435301)) (node (node (lf 32437673615379) (lf 3440987) (lf 32437673615379) (lf 32437673615379)) (node (lf 35737953542185) (lf 15705210964) (lf 35737953542185) (lf 35737953542185)) (lf 132506252353743) (lf 130307900137643)) (node (node (lf 3422855203) (lf 12885426181) (lf 3422855203) (lf 3422855203)) (lf 95509714830349899919622172) (lf 66526426767385) (lf 1085498367919587536))) (node (node (node (lf 1417361) (lf 3260675) (lf 1417361) (lf 1417361)) (node (lf 102816082649251) (lf 14630469649) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 53332690001999)) (node (node (lf 30238247673875) (lf 3506485) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405347) (lf 116560447045686) (lf 3691405347) (lf 3691405347)) (lf 129206509461699) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 3506535) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184567) (lf 131956025983066) (lf 136902151184567) (lf 136902151184567)) (lf 6107586579) (lf 139104396091627)) (node (node (lf 88253503491431971867082756) (lf 1916933) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808194401697948) (lf 136904298930377) (lf 13651140118577370775602)))) (node (node (node (node (lf 1335429) (lf 8121032761) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 12482723847) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309487) (lf 999920078253801626)) (node (node (lf 1695879) (lf 3211535) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 105563317338136) (lf 12684992677) (lf 12684992677)) (lf 98531217821735768159698950) (lf 6510338141)) (node (node (lf 7896026205551422750854) (lf 3547567) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307680279) (lf 136351925076026) (lf 34638307680279) (lf 34638307680279)) (lf 14832738501) (lf 62129453998121)) (node (node (lf 10805829787) (lf 3473785) (lf 10805829787) (lf 10805829787)) (node (lf 33539064422427) (lf 16913350780) (lf 33539064422427) (lf 33539064422427)) (lf 103367511432038939215052822) (lf 16175194347))) (node (node (node (lf 1351813) (lf 14020088513050138345532) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 15435874311) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96716463925156082222497824) (lf 68725718556701)) (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 109962437656616) (lf 12819243183) (lf 12819243183)) (lf 99135754527527676485877828) (lf 6778806339)) (node (node (lf 119307817394325) (lf 3424597) (lf 119307817394325) (lf 119307817394325)) (node (lf 104465886920854) (lf 123158724870216) (lf 104465886920854) (lf 104465886920854)) (lf 14966972619) (lf 136904835899561)) (node (node (lf 123705863954589) (lf 1089553) (lf 123705863954589) (lf 123705863954589)) (lf 1548349) (lf 66526426882121) (lf 1974385))) (node (node (node (lf 110512261243017) (lf 8389533761) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 12214255633) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644392003) (lf 139103053717709)) (node (node (lf 46732801187861) (lf 3506473) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 117659824472116) (lf 106114751766697) (lf 106114751766697)) (lf 8560226109437932765320) (lf 57731273482279)) (node (node (lf 10404368998033204142098) (lf 3408225) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279119913) (lf 119861129461846) (lf 66524279119913) (lf 66524279119913)) (lf 132506252353737) (lf 1071986469458493610)) (node (node (lf 11476967587) (lf 14227767301) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 119311441764505) (lf 1085498367650955440))) (node (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747322053) (lf 123710025195735)) (node (node (lf 30238650327059) (lf 3424567) (lf 30238650327059) (lf 30238650327059)) (node (lf 1482805) (lf 125356540198966) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 66527500755045)) (node (node (lf 10537361557) (lf 3342701) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703145) (lf 126458870415456) (lf 106115288703145) (lf 106115288703145)) (lf 51132995510293) (lf 139104127639725)) (node (node (lf 125905424130211) (lf 16643981317) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244535) (lf 8265118743802991411352) (lf 2039989)))) (node (node (node (node (lf 1597575) (lf 16712016057) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 13422362631) (lf 96218610196643) (lf 96218610196643)) (lf 12819325087) (lf 53332555817045)) (node (node (lf 927837191354318982) (lf 3178773) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 119856968712216) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 106389051217826615441096736)) (node (node (lf 48930482233367) (lf 3342663) (lf 48930482233367) (lf 48930482233367)) (node (lf 93696104730989123407855654) (lf 117660629778496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1695823) (lf 128108608659657)) (node (node (lf 10671579287) (lf 3219847) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665754) (lf 122060287959190) (lf 132507192058063))) (node (node (node (lf 188423) (lf 139104060407996) (lf 188423) (lf 188423)) (node (lf 57727112224777) (lf 16107044871) (lf 57727112224777) (lf 57727112224777)) (lf 106115691389089) (lf 139103322218715)) (node (node (lf 10134659219) (lf 3178785) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 123156577386536) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877768) (lf 1876069)) (node (node (lf 7969714099905612644488) (lf 3359063) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772813337) (lf 131954818023496) (lf 31339772813337) (lf 31339772813337)) (lf 16040845519) (lf 132506789159081)) (node (node (lf 106113677893785) (lf 11274616837) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504349) (lf 66526963769429) (lf 7584210993))) (node (node (node (lf 237585) (lf 8120967233) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 12885426193) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 111063963566275) (lf 9298167940976811344028)) (node (node (lf 117108257235091) (lf 3260715) (lf 117108257235091) (lf 117108257235091)) (node (lf 7084346957107568115856) (lf 126455917625396) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1663051) (lf 108203214782563847118798886)) (node (node (lf 120409073885339) (lf 3391845) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524816023577) (lf 15705227350) (lf 66524816023577) (lf 66524816023577)) (lf 5839167571) (lf 68727060930661)) (node (node (lf 29139809902627) (lf 14630469637) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 136903762043081) (lf 974931))) (node (node (node (lf 918828892453732484) (lf 3383707) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234859) (lf 1916945) (lf 7315234859) (lf 7315234859)) (lf 8412670172895966150788) (lf 123710025162959)) (node (node (lf 84023517546408279781031942) (lf 3359035) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464596172608782372) (lf 136351656640566) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448837) (lf 62129454243913)) (node (node (lf 12684894365) (lf 3441009) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280873) (lf 138553498501216) (lf 136901614280873) (lf 136901614280873)) (lf 12544200348022960848916) (lf 139104396091597)) (node (node (lf 6641602578041397330052) (lf 139271) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148511) (lf 1794139) (lf 1876181)))) (node (node (node (node (lf 873787397950718084) (lf 8389615675) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 14362001415) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 68725718605909)) (node (node (lf 401425) (lf 3211543) (lf 401425) (lf 401425)) (node (lf 7449485359) (lf 15704719384) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 123709622460577)) (node (node (lf 84628054252200188107210760) (lf 3490121) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 93696104730988573316399126) (lf 126456722931776) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7449731143) (lf 132506789404841)) (node (node (lf 14966579351) (lf 3441021) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 1777753) (lf 16040943847))) (node (node (node (lf 1237127) (lf 1818814) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 16912449543) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 1220629) (lf 3227941) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 131952670539816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107132035271) (lf 13134568226422340206660)) (node (node (lf 7969822190145161560200) (lf 3490135) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524816023607) (lf 119860995244116) (lf 66524816023607) (lf 66524816023607)) (lf 114912858317001) (lf 9150634525732254580904)) (node (node (lf 8264866511433774596240) (lf 12214255621) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738221977645) (lf 66526426865689) (lf 132507192074449))) (node (node (node (lf 368645) (lf 3195139) (lf 368645) (lf 368645)) (node (lf 10994520702001000833058) (lf 14227767313) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 1826911)) (node (node (lf 6641530511650192507012) (lf 3375413) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 138550545711156) (lf 3959857203) (lf 3959857203)) (lf 120410282221763) (lf 130857454854342)) (node (node (lf 981871590655615122) (lf 3539301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107974297) (lf 123159932829786) (lf 101717107974297) (lf 101717107974297)) (lf 6107619411) (lf 68726792429613)) (node (node (lf 29140078370853) (lf 15301640197) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 136904298930389) (lf 1007667))) (node (node (node (lf 647199) (lf 3260681) (lf 647199) (lf 647199)) (node (lf 7315365933) (lf 16643981329) (lf 7315365933) (lf 7315365933)) (lf 56629748359235) (lf 15101321375)) (node (node (lf 100615985504407) (lf 3178813) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996881045) (lf 116560715481146) (lf 103915996881045) (lf 103915996881045)) (lf 7315628109) (lf 66528037642341)) (node (node (lf 14832607389) (lf 3424627) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184537) (lf 136354743648356) (lf 136902151184537) (lf 136902151184537)) (lf 990910679573102740) (lf 8855504637150434525356)) (node (node (lf 8412526040113757855876) (lf 10200743943) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405487) (lf 104576584825608357357961242) (lf 8121147495))))) (node (node (node (node (node (lf 286739) (lf 7986667575) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 12080701492) (lf 56628540153895) (lf 56628540153895)) (lf 12953575607) (lf 121510733373595)) (node (node (lf 1695889) (lf 3293453) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 98966247473176) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 14967038111)) (node (node (lf 6715326495144419672198) (lf 3408193) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930775) (lf 126456320278586) (lf 34638441930775) (lf 34638441930775)) (lf 14027432133) (lf 57731139051561)) (node (node (lf 6375596059) (lf 3375481) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (lf 103366625961301253300994070) (lf 62129856897103))) (node (node (node (lf 565253) (lf 8389500989) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 15033491552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738221944865) (lf 68725987057749)) (node (node (lf 1712273) (lf 3473689) (lf 1712273) (lf 1712273)) (node (lf 7449600047) (lf 100066832859176) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 1013431976446263456)) (node (node (lf 101715631349911) (lf 3359055) (lf 101715631349911) (lf 101715631349911)) (node (lf 104465954168982) (lf 116561655005256) (lf 104465954168982) (lf 104465954168982)) (lf 14966989007) (lf 132506789388489)) (node (node (lf 87046200935750735069642768) (lf 1106053) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 53332287348809) (lf 16040911055))) (node (node (node (lf 79790579942186610048679940) (lf 8389599329) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 11275477032) (lf 128105521160359) (lf 128105521160359)) (lf 869298094524989600) (lf 123709890928797)) (node (node (lf 29139004497941) (lf 3375401) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 105565196386356) (lf 106114751783081) (lf 106114751783081)) (lf 128107668971721) (lf 1062977070777794724)) (node (node (lf 50031738740763) (lf 3490139) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953542169) (lf 131955623329876) (lf 35737953542169) (lf 35737953542169)) (lf 123709085556937) (lf 131407411765419)) (node (node (lf 2886000675) (lf 12885991488) (lf 2886000675) (lf 2886000675)) (lf 95509714830349899516968988) (lf 123709622509781) (lf 1085498367919587504))) (node (node (node (lf 1679505) (lf 3285391) (lf 1679505) (lf 1679505)) (node (lf 129205167055019) (lf 14630920282) (lf 129205167055019) (lf 129205167055019)) (lf 97926681079912863791333380) (lf 53332690001951)) (node (node (lf 47830433718291) (lf 3522869) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405331) (lf 117659958689846) (lf 3691405331) (lf 3691405331)) (lf 129207314800843) (lf 130857387475110)) (node (node (lf 6241361941) (lf 3539303) (lf 6241361941) (lf 6241361941)) (node (lf 101717107875993) (lf 136354072559706) (lf 101717107875993) (lf 101717107875993)) (lf 1744981) (lf 132507057873101)) (node (node (lf 88255274378863047984037892) (lf 1917061) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298010295745849426076) (lf 123709622395033) (lf 2072825)))) (node (node (node (node (lf 1597573) (lf 8120901689) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 12483354682) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309471) (lf 120960977551514)) (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 109961363914776) (lf 15906218149) (lf 15906218149)) (lf 113812943986883) (lf 6510338081)) (node (node (lf 1253401) (lf 3342661) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 138550948364346) (lf 30239992635415) (lf 30239992635415)) (lf 15906480325) (lf 66527500509225)) (node (node (lf 10805829783) (lf 3506553) (lf 10805829783) (lf 10805829783)) (node (lf 34638576115739) (lf 136355548954736) (lf 34638576115739) (lf 34638576115739)) (lf 103367511432038389123694614) (lf 132507192090831))) (node (node (node (lf 1613957) (lf 16980484317) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 15436144742) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 105181121531399715726917660)) (node (node (lf 3422724115) (lf 3195163) (lf 3422724115) (lf 3422724115)) (node (lf 16040468655) (lf 116559507521576) (lf 16040468655) (lf 16040468655)) (lf 99135164195684672269221896) (lf 6778806307)) (node (node (lf 101715631349897) (lf 3473749) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 125357748158536) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 128108474212521)) (node (node (lf 106113677910169) (lf 1187973) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026805) (lf 48934106505241) (lf 62129856946257))) (node (node (node (lf 6198790635083801870468) (lf 8389402689) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 12215001142) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13356277955) (lf 139103053717661)) (node (node (lf 83417800140907063963435012) (lf 3522857) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833321) (lf 119858847760436) (lf 132503030833321) (lf 132503030833321)) (lf 8560262138234951729288) (lf 57731273252903)) (node (node (lf 102815008792731) (lf 3490145) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279119897) (lf 123159664394326) (lf 66524279119897) (lf 66524279119897)) (lf 8265082710607389065360) (lf 129758144315562)) (node (node (lf 11476983971) (lf 14228168788) (lf 11476983971) (lf 11476983971)) (lf 139101174472891) (lf 123709622509769) (lf 1085497268139327664))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 15302008932) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 123710025195727)) (node (node (lf 47832446984211) (lf 3473719) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538661834789) (lf 126456051843126) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398221003) (lf 57731273498697)) (node (node (lf 12684861595) (lf 3285391) (lf 12684861595) (lf 12684861595)) (node (lf 106115288703129) (lf 15705309280) (lf 106115288703129) (lf 106115288703129)) (lf 12544200349672429731908) (lf 139104396091621)) (node (node (lf 99517413531813) (lf 16644087928) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211759) (lf 9150593986187843240088) (lf 2072805)))) (node (node (node (node (lf 1335443) (lf 16711884985) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 13422878792) (lf 100616656707747) (lf 100616656707747)) (lf 12819292335) (lf 68725987057755)) (node (node (lf 1187857) (lf 3227925) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 123155503644696) (lf 3288719403) (lf 3288719403)) (lf 127007486189767) (lf 123710025212121)) (node (node (lf 48932092846103) (lf 3375433) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104730989123407855638) (lf 119859653066816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5436465223) (lf 128108608659625)) (node (node (lf 12819095707) (lf 3375485) (lf 12819095707) (lf 12819095707)) (lf 94905178115550791936065562) (lf 118761685827734) (lf 132507192058031))) (node (node (node (lf 319495) (lf 16040845503) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 16107233392) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691323553) (lf 123709890977949)) (node (node (lf 10403094675) (lf 3211553) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 125355600674856) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485861384) (lf 59930162520133)) (node (node (lf 7969822190145161576596) (lf 3408215) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279136309) (lf 136352864600136) (lf 66524279136309) (lf 66524279136309)) (lf 1712209) (lf 136904835670185)) (node (node (lf 123708011454621) (lf 11275378728) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860085) (lf 53332287332377) (lf 111225344864161882050265136))) (node (node (node (lf 368657) (lf 7584096321) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 12886089792) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 9298167940976811278492)) (node (node (lf 99516339658901) (lf 3309867) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855234388183685070992) (lf 15704948788) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1486230763086635074) (lf 108203214755541699262988326)) (node (node (lf 120409073901723) (lf 3424613) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279021593) (lf 131955757547606) (lf 66524279021593) (lf 66524279021593)) (lf 6107603027) (lf 62129722662989)) (node (node (lf 55528088969251) (lf 14630821978) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138605) (lf 119311441666201) (lf 974899))) (node (node (node (lf 253969) (lf 3178761) (lf 253969) (lf 253969)) (node (lf 7315267629) (lf 1917073) (lf 7315267629) (lf 7315267629)) (lf 8412670172896167501956) (lf 15101321431)) (node (node (lf 87421443301523) (lf 3391803) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363464596172608782356) (lf 138550679928886) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241787981) (lf 66527500755017)) (node (node (lf 14832378013) (lf 3482023) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280857) (lf 126459138850916) (lf 136901614280857) (lf 136901614280857)) (lf 12544200349672429617172) (lf 139104396091565)) (node (node (lf 8412490009117514285188) (lf 1187847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732417495893935505438) (lf 51133398278171) (lf 1876149)))) (node (node (node (node (lf 1089541) (lf 8255135803) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 14362402902) (lf 127005875314855) (lf 127005875314855)) (lf 4362592317) (lf 51133398294557)) (node (node (lf 663569) (lf 3227927) (lf 663569) (lf 663569)) (node (lf 3154468903) (lf 131951596797976) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 1013431976714764496)) (node (node (lf 84628054252200188107194376) (lf 3195211) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015777091751) (lf 15705047104) (lf 105015777091751) (lf 105015777091751)) (lf 7449862223) (lf 136904835915977)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 53332287348821) (lf 131407411994831))) (node (node (node (lf 1368199) (lf 15973728446) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 16912539772) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 869299194305118384) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3162407) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 136350717116456) (lf 1450033) (lf 1450033)) (lf 128107668906183) (lf 13134568226422340206628)) (node (node (lf 1269787) (lf 3539287) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 123159530176596) (lf 31339772715033) (lf 31339772715033)) (lf 123709085573325) (lf 9150666052578913616040)) (node (node (lf 8265006124671624773776) (lf 12214902838) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738221977629) (lf 66526963769417) (lf 132507192074417))) (node (node (node (lf 630789) (lf 3219847) (lf 630789) (lf 630789)) (node (lf 1342097980676988962) (lf 14228267092) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 46734412161093) (lf 53332690034775)) (node (node (lf 7822122132367603810436) (lf 3391797) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187619) (lf 102266795671606) (lf 3557187619) (lf 3557187619)) (lf 129206375243971) (lf 130857454854310)) (node (node (lf 1286173) (lf 3359079) (lf 1286173) (lf 1286173)) (node (lf 136901614297269) (lf 125358956118106) (lf 136901614297269) (lf 136901614297269)) (lf 5839151171) (lf 13429734148748914294828)) (node (node (lf 55528357437477) (lf 15301910628) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 123709622493337) (lf 811091))) (node (node (node (lf 647215) (lf 3178765) (lf 647215) (lf 647215)) (node (lf 11879686315) (lf 16644186232) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 14967070935)) (node (node (lf 118208171548823) (lf 3277117) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058197) (lf 117660227125306) (lf 12685058197) (lf 12685058197)) (lf 14027432139) (lf 62129454227529)) (node (node (lf 8117414157133615939732) (lf 3473779) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614182553) (lf 138553766936676) (lf 136901614182553) (lf 136901614182553)) (lf 1761367) (lf 9298240007368015970476)) (node (node (lf 1368103) (lf 10201653272) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 104576584825608357357895706) (lf 8121147479))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x233615f81a31199247615f81a311ea0e4c466c3ad084e27141b28446891b27440138025004600840028003134230643ea87fd13c2084c03f8299091a090446488cd10d621c4495891d0ae612cc611c9cd139212646194c19804a008461182051832314612082f385e6232a611c9d103fe009c0128021000a000c4d089e10426097403f82991392123412084b311aa233238ac9d103fe045408981851352009c010800513420c3c103820313c21c544f68c171392313c43589191845313e01280231883237c61cc2f918411c560718185022604540ff82030626081c61c89e113a209744e487151352268461b48d590e2247238ac313022a044c1c8c51712360bce437898d1021097601380250046235424c8989186621ac4e6892b12aa15cc3ef86c10e2908ce0ff829f04663104103825d0de21be44ee87e913d909764de818504ba0e341c881150226038c01280230042090446488cb10d621bc46f898d05e626e460e89ed189b1ff44084c47890e161428f86d2988308cc0c2829f00ba000c4d08c4113c207fc08a811301d60c4c4e88c39187627b460b89c90e0e310e3f489dc98771ba438789c909321b8a61cc9d113c226a40138025004200144d08241119623344378871131a247446a89c91847145c2598081091a244644789851221235660b8c468467061414f825d071a0e440ff81150226038c02e805b1352000c00089a1046623540a68c23137a30ec4e88c431006312443a89351896020461c888c9897200c2ae8669090e1612624c025004623744c382f313723074623c81113d931161ac8c1e98870a7c02e8003134231061098c39118130fe2c28c3d88f21b8a61dc29f00ba000c00089a10afe03d444e8c3990be234c12f4c318a2e2722611c185053e08cc0ff8115022603ac1038c23186227b261bc081185e222a61ac5570ae530ce2e4859698630a7c02e800304be2344617c85b183130b62e389d88e2b277438a86e298571e4c3e64c298b9e309e33b86a6984b009401182f310222fee5fd88de984727444f0825d071a0e444d48027004a008c01080051342305c4e48c250102223c4318911091a308c2594c25804a008c28b8c23923221ac46f82f318431fb44dc4517804e008428b4c1f87b6111a46ac29f00ba000c459886711aa097a60ec35f0651306e22383db13e1306646c88b500ba016c4d4842b0352214416145178966145c25b4c1789321c7c371425d80ba016c001800102960974459896f11a9305616e83b705e9304e16d8333040e0be436b8c1191ba303e4cf895e981b118c3604c0b8d561afa602c533180930263d485330129301e3c58750980b0aec04a415182a22dba601c3310dd61f643e882c1040e078436a8c018472257c4cf88c697b310545ec4bff8f3220e25fec95517f7266c4c44bf981e203bc5d94bf7952e032c5684bf191de2f5e4bb89628e8f1054343884282a305445eb874704ce29ac5138bf102a22f5c3a3883a97e320e420a8bf097eb05643054bf387fe0e925f8c52d01292fbe437895897db078455a4be981d60c5a5f2c20706292f7e2c4857117bb2f7449a4bd797be0544133826314d6289c4ed8bd716ea206c5ae815702aa2f9c5e980750c1214443a44bd782a22f7c1d0883b17ae05445f2874310692f5e0a88bdf074229ac5138be917ae2f4a5f4ca6b13b605c43b6874897bf2f7c41c8a2714d62f945e9841507492f7e5f2815104ce2fa45ae881b16ea2fac3a4876516e22fb42008bdf16312fb65f283a497d720dc1d24be994d6289c5f34be582a2099c5358a27073e2f945ba881b16ba18445f3c6830d0202525f2c15107360f3c58c8be116e22f7e3f38bde97c721ac46f82f697c31e3441d4bdf90a62dca5eec87512512f1e00481e3178d2f5631f807482a305441d48a2714d62f545e987510e9605444ed8bcd16ea206c5ae84e7012a2f6e20983aa97ab054420a83aa979b0f543b6415194d6289c4ed815102de2f340ab8bd317a31d2c3a882910a0a01d25e6c15102de29ac4ed8b5d17aa206c5e6415194d6276c5ed815902a22d741d1881b17a22dd43b6874a97b729ac5138bdb02ae0e8c5e8875109ce2f625edcbdb16e62d7440d8b7507462f44200874b16321d944298b7097b7276c5138a6b0746065c5e8874b0ea214145ed801d17ba05542738075012a0a3c15b81d097bb2d7440d87e716e92f6e5358a2709ca2f66209809497a3065c5358a2705762f425eacb5d10362dd43a78a6b13b60e740b783d300ea136c5ea8bd7833220f25eaca6b144e02543d2874a97a71e945e8c7a301292f3e446888180c2217c4404bcd8eda2dd25e5c85900112f260048bc780c221644c9887e978b261c5e1c99f11d12f0637e86be977f21d4241895f0da51db63b6876b00e92ef62738bbb8d0218225dcc3c907492ede24c8592976b118c5964bb3841608345d8c009010221744ca888c975f217c5d6c88d010121b6436899c975725e44cf8986975311443a44ba78202165a29cc21f0dc5148624386650a7214825d2c34915c12e8e5708353154d2e865a186f3168d2e7e5cf8b4f0b7e2ca25cfc5a90b5a2cb25cecb9b15c20d245614b9b866e0cf45634b9997322df45c286eb171d2e665cc8b770de62dea5ccc6ed0dfa2e0a5cacb95172e2cec2d48b3e972f16d42d18b4e972b2d245ac859f16e5) (ReplayFast.packedGroup 6 0x83c10882dd103e0a8c14f8c5b113d305e03f89d1000a26d408a811301c60c3c62e8c1713d9318e16989e8982f1ba40ff810f1356268c00f8c6313c2305c02889c90fd2277437f89e918ca27640d289c518cf0dec169825498cb26ac4d185d10dc61b7c2ca849f0f2e19e404a4c63804e009401187e90fd61fb43f389dd139a26e44f886ef05f2272447285d510e2165449885770c4e19dc4ec4c618f2620e262fc79b012931764da81ff18b622364f086e90dc61b7c24c89c90e12223262dc6e903461bcc37686f713d227744e48c43138a31661698c4913b2211c3f789f098af0f7403a4c499356268c00f85cf0a9a1f3435386a90f9e19d433c87710ee6025403a82bb02fa110a621c1a3034a2764612c5cf184901fe00289b503fe0454089818501c6016c0018001134201fc4de80f5113a228442f8867115e23140a5814d041e084440f82a3053e0c4c4dc82dd0e5a227e4f68c5511ba21d447a8393075e227c4e2472d804a008c3fe88111312145e4cd88df05f10c4e1ad832880ff274400289b503fe0454089818501c60c3c189831100fe27b428b87370e5a1ccc39089c913ba27a44f086ab1892310c4ec4c538ae6314643889309893009c01280210a7612dc48c886b12aa1b02621c5d1004e009401086c112aa21ac48c84b3187b11e42cb4c3b8ae630de4ac8977125d30be17c8c27926230664a888e4975f246447ec99b1255145e28b89e1182e27243f689b9004e0094011802105f2237c435891911f9145e013802500461fa43f689dd13721aac17c86c1078f2fbc471407f804a008c03f87d9102224741e3442993b20e362e38c2c80ff26d44e8807f071a07fc4d489a1183227841068c27139220444c6886f123610a428b8bae8853083402e805b0006000445788d30296097c408898710ea23d42148392984f309c4e84c2d8cee1652613c1a513b2173c0d1885313d230962a68c2698331b7c429888d8f2627a21c6c1ff071a278449389dd0e52214c4f4439185f226e412ec36d03e6093a03fc9d1136a07fc02d80250046000403f814b115e217c446839104b90f1e4c489dd10d6237c17c87f713710e460ff89a913420e441c68081041a278203fc9d103fe0094011807f078e097612e89e11022262443588df05f226e44938bfd8fee2772493c6ab12390976013802104ba2724408898d10de246c47ecc3d09650f1e4da81ff00ba016c4d48025004626841c8838d13c20834040888b10b622d447e81a91022261c4c4887510d623d446f839305f2211c1e3438d804e008c010871704ba1c744ee89c913d2247440887df13122634435886f1256246c2b984b3096e273423c853b185a165a03fc38d00fd248e6078986923b009c01286c117fa2042246c67f0b3501fe61289b9053e016c4d4807f10b622d40d487f3108e27c21c8c39113c2009c012881113122634435886f12aa246c28b89c90e5e2774213c6ab0d8101fe02e800300fd0e4612e8391139108ce48d8977131901fe468825e800b07fc08a811301c6009c01280230466001403f80eb137a109c4f68c1d137212343ed87dd12270be44728871126215cc46cc7eb1399230e4e0881d13e112360ff848d1382218e208832c891b30744dc848d05ba237443a88f5113e27141d788630725227e1b2832890c70fac19644278dd207fc38586f913d2109c4f042139352000c4d080810426223c1fcc985118501fe002823303fe044c0c280e300b626a400089a113a20fe44f6870d137a03d460e889d113e22844dc885f10c6219c457888f118a052c0a682dd18aa207c46e887511ea01fc04082a307260edc466c7e713e101fe0ff83f913da000c4d0807f0426226e3788c428e1b07fc1fc89ed0dd2081c4f08c1713921c344f484278dbe1e2c4f243f98df230ec4f04005846607fc08a8113030a038c012802300420fe407589bd000a27b460e89b9084e0904464886b11be0ca41b28715938a136621482fa891b307462a89b8884f26f40ff805b1352000c00089a1053212343e884d90426109c040888d10be22bc290c14b103e0532246c1ff137a306414c8c1d1372016c0128023000600044d0848d0fae200c17c821311ba230443a885f11ea22bc0a588cd072512360ff89bd18320a6460e89b900b626a400180011342136410984270102223442f88af02960b744668c49072610ae43a88f4884f30744dc8515091a2714213842b13820b742908c490fb21f6c43a893512be311a215c42b0659148628a848d138a109c2108c1d13720b74624899f1239136602d80011182217c457814b029a207c629448d9356268c1b2832b080a100c04a400587f20454089802500421ffc0028c50885726ac4d1840f081a0252002c29907f203ac08a8113030a26a44d08c37030a123421587ff000a21d402fc9871021001614c818500be017402d89a9000a000449389351896053445688b310b6219c45a88d9124606a4161878709b21482246c299000626841098c2f117d0fe611981ff022a044c0c280e300b60094010800113421c544de80f51136227444f88a110b6217c4318867115e240446289130296053440f848d13da30744dc82dd18aa237446f887510d623d44648241053223341c9842107f1315616e802500460be2629c1ff183a26e416e88cd189221d448e8c1987d6108419583651389)) (q (ReplayFast.packedGroup 6 0x27342db85bb13b2272433b8c7c98ff10a43f589ec98fb12642cc411593a204540718c7b885227b463cc59d0fd627342db8c2d13b110a62de85c3042310a44e64115937a0cec00280230042047c071811513e22124427821113d9045609f88a510d624ac08a8c77804e008c42a89d90cee0e344e68c350aee2754309860a8bf3044c4ec41158fce27b2002c0e3000a03ac2fc81148a43101c4d589a30a4227c440d881d13aa27041d5883d065a0ac45f345219356268c0a689c1103e27944ea883b107a1e945f342f380b600042904115938a26f41798407022931d63aa86eb181504564e289bd18ea04544f64c7593b2239e42889e911ce20ea179c9c5137a101c17989bc87a30f441d24c7398da2362638c23d136931be5eb86d698db009c0118c628bf317e40d289d9000a03ac4de89ab1346105c20c8c6998d20252635c7990a8a1f2a634c67b10721e8c4f245f9834a17e44ec4c638aaa15ca62ec35f064d1cb643788ca8bf326ac4d1883d107619f45e989e4884b1f9446e899f12f10bce4d589a3107a20ec33d867d012a0ae419641a19356268c204840b012a1a144f28bd3107105361e7883d17d620ea089c677107900160a683eb13a2038c00282f3138a044c4de811586ca0c9a089c3eb022a044c09f80e3061a06821c7c02700461fac3f389cd13e2189c2bb41a18346009401181a118ba2752179c9d101c60694108c5f913b100160a683eb13a2001408a81130346061409f80e300b600940118001134227b439689e1084a271410889bd01ea310c44e89b910be22bc0a5838f18c508464f6818501c62004186821105e626d2108c9ed07d6068c09f8025004608444dc8c6385f2239443889310342275461a89cd071a276442889e918b31e4c41d472d93da0fac00281150226038c21289c5117e26d439689bd06c20c9a396c113022a00144f688bf136a038c0c28425061a1cb245fc7fd117d1cb64e289ed034608444dc872d0dd21bcc37686f713d2277462c89c8842327141b6821107d6318a0d0c9ab134619fc30586110b36068442184530a0614ac5e984ec98c70db40d1844508820b4c1ed89e9109627c2489c989115b266c4cc4211938a0fac0d1813f1356268c02d89a9000226844ec81a9116a216c44588ad02960fcc04086770a2a068422282c70129053610889ed000a0454089818500b600044d0891301ea227442f88af0296318c0a64c5d8fda31744dc4c6586d23122631c02500461fb44dc82dd18bb0be44728871126230d446c4bfd86ca2ff2624c21f065130d60138023186930fe5fe89c49227009c012802318461f543eb87ed122626e2611cc21004a008c16d82f9062a2ee65e188dc918310045dc45f98ba230b2108c9d1000a0454089818501c6016c00089a1042226f407a889d10be22bc0a688c113c2009401185f9136a0bcc3ea8c3f138a101c62189b918461f5c17c4c23804e0094011802111be23944358871119224c411e85730e1e308a621c359064d30fe0d18027004a008c01081a513b219dc1c689cd0ae624ac43588c9046e08f4160870f187b27a44e488418b9e153435342f385e61ba4385870f108227a22fcc21f0bf22714612c3611837101c19548c193a21ff446088bf1369230646089c5182f0d845fec407064d247616984449183068c0d289d911821bcc462c6f713d230944e448c1834a27643fe8811130e1a3c43a87df0aae257c4e686d70b8e30f245fc6f905e5084610889b510020bcc374870b0df21c3c4f489e11083272424c87930db90bce012802105e608f2108c8010346016c4d4800104221f8416d82e3137227040a588ad10b622d436689e10bf227140d4836d0792214463184468d9b2ff4376891c8d1f009c011898910d624ac2b9838d13990846400831511d221d446e898704221a3c4f085f9138a0874366471585a6111a366c9ab13461b34342868701291b364d589a30b36127c36d809508162102347c8110dd2068c37986ed0dee01fc4f489dd139227141698c4913b2009401182f91372211c1b68c1a84232044108888c8bf306941c8c9d9053f19dc109c85318c227a2108c8110dd2009401186f30dda27a44ee807f138a0b4c1c8407f8dee27243798c4313d1001608a811301c6001403f80eb0e2a084c10887dd0fb61f4437489bd136a07fc013802500460c4c4dc82f911ba239443a8871126a24c42b989cd053e161423c86cf0dc6278214fc13f0cba17e434789d5113e2762109c9bd136a07fc1f5832b06c210944e2421181c6001403f80eb137a26d40ff88c501c6001403f80eb137a26d410881ff06260cb44dc82dd08222702108c0e302260454002807f01d61c543ff86e9137a26d40ff818501c6016c4d480250046000c00089a1062626e417c88dd10ea23d449a89790d9a08444f088bf1182216c42f88b5115e052c0a6855d187e19a432f821303520a7c1d783928d9b1ffc0c289ab1346016c001800113421b3437987e513d215744ea814d115e217c460820f052a2f9c41c88e78f1a279238ac9bd136a07fc38a88c593da0da41944715937a26d40ff87ff1022262443588df0e29227e318860a8e2b00940118313065226e41b0871490cf21cc473407f800a26d40ff8113030a038c02d8003000226844e8807f182e26f407a889d11420c4c42f8867137222bc462814b029a) (q (ReplayFast.packedGroup 6 0x2114462469186860a5c4da8801135226844c38989131a21d4435886f11d224ac48d8315022e316c10685cf18620202347c0270046228c452887510d623d449588470bf227641f58401071a27044e682e3072a20a42bb452186da1c52257c343100227440118021071e047c0d289d90cee20e43c284af0a2f0a7c4f044af86862004257807f102112be1a18297136a06944ec8801130e1a3c43a87df12be166c23c8c5b0da50e3e45288a910d621c4495898f102221544ec8117053e173c4f086f713910c362e785771392184c2cd86a508f214dc25742f3868620043f086cc852f081c45f4117871a324a001c11501c6000c07589bd052e1fb44dc82f3065e0d1c08b429781c6000400180eb137a0c341978115052e271463889c118e621d447a87ed13721f9c16e832713e20fac1c5c3b707290c3600180eb022a038c179c9bd0fda26e417989c506ca31c44e087eb05ba273461c8c2718d90bce3f689b9004a008c3f587e7139a27c41798c6c822f27143f38c711185000e4e8811501c6000c08b85d10baa27644e487e90fda0e3c4ee89b9125e0cd41a5886f137a26d44ac8c6513c21bbc2134117865e0c3461089bc8007274408a80e3000617544e485cb139a17444ec80250046008408b89c50fda1f9c40b838f137227c4495893110d621c445288e5023e30e417d8c1503460eb416d89c108820fec4de4117804e008c01081a5023e2294453886b10de24ac48d85770c2a1a444ea84af0cfe045a001c9d1022a038c1c589c50fda26e400189bd05b6009c01180210fd630e44e688df11ca21ac43888a51262047c64885770d2627621c5c0e313a230b44ec884f11990bce49883c110e2239417d411788f2166a08ac115022d06163b8807481eb264411e800590e6233a001c3650619000607180250046008409f800500061f443ee800101d626f429089c501ea06144f68355023e229445388a910d621bc43888df1196263c17c88111372145c63489b4830b04fc29089c5052e0e2a07ac1150003061400182f3115e217c44e87db000a038c0138023004200044d089d101ea045c62789ed0686047c452886b125615cc4e6838d13b2215463cc9c5034217e2627c117030a000c17988af10be22744d0800101ea00141c58c21866a30821c5c7dd00460084627411793a2038c64680e318f22742001c00501c6000c07589bd022a0e2c08b89ec884f009c0128426822f31fc4e28117069e325e62e89b899171dd43e74c558ee21f3a08bcc7f138a04fc0118021023e229443588df18ba26e462a811713820eb44694c898eea322263fc02300420d5408f88a510d624ac636884919162732634c6e9004a008437c870f0e1627844e489e90f261b7c0ff8237057e1f342a6885513b1145e4d589a306260d6c10d832710aa106463489d88717000c07589bd000a04540718517071531ee35586d298ef1aac36b4c73925231ca1c5c13f0046008408f88a510d6237c3f689b9022e0eb41c54c7187f60c9a46cc21f0dbd0e2e46989c1071630e2469c411074904562d885a511b227b202ec9551191000e002818501c6016c00089a113a2045418280f5113a217c457814b000601744698c5f869e0d5462f89b891a7008c010811f114a21ac46f892b18aa26e44698c5f938a31762038c42987f1fcc4f848d3827e31da44dc68508531e9c41c438989321b7202ec00313a2038c214400380b6061400089a1022a0c1407a889d10be22bc0a5800501c627b400183eb071231744dc805d022e0cbc1934117804a008c010811f05f6308c452405d81c604544f6800307d631744dc800100b606144d0830501ea227442f88af02960e244e88025004600842ce811705f6237c43588c9061a0da44da8c7f13c2226c11e81ff0659000e4f6805b030a00044d08115060a03d444e885f115e052c00280e30006017428bc32f052e30fa186c9ab134616542cb8329064e067c298830b856e025214bc347184101760118021023e229443588df18aa3082001c9ed00b6061400089a1022a0c1407a889d10be22bc0a588d313a2001407189ab1346167408b800306ca16542cb8329064e14c415b84050129000e4f6805d000627143f689b918aa0b741d788dd11be21d443588f5120e0e4c216829704bd04564e8800501c626f408a830b07d60c1c188830d0a2e27b42fcc5f91356268c42889e9107a20ec343868518bd145e01180210a2e313e08f88a510d6313a28bc9c5004a008c3f689b918e2145c4644c718b3a31c44e485bb11b131c6012802118e220643f4837b0b2e27744da8499047a1bc44f04c71804a0084374873718e1308e4cd88de86170014071802300420c2c61181ff06120c3c63d811f114a22a4435887111be263c61c89ed192e19dc44689c90b9e165264bc9d9108e27c4012802305f21fcc4dc4c958dee2042446c8110dee2232649c9cd192330d44ea8c8f8cda165261cc025004630e2620c54d0e6a0b4c3e6430b81c6009401180210fae2014185880113c227b463f811f114a21ac6204c7f8b3a31fa611c0051846323c19a834313721fb44f6495593362552647c0210046047c452886b1256009c451887511d20c543f18573139a0b6c3fc89b89847038c08b8c23191b10a44f64c8b8fe227c2644c77700e9321e5e188c6990b047c641c98f190325444544c7f98fe) (ReplayFast.packedGroup 6 0x197430980a50146019c0318cb5148633043388c210cb2204465c8a4b01962f7c65180eb1262293c438840711ca110c1d683cf18be0bda65cc6e9014e029405183db088e110c1b68837148e1f3465c4cc18b461554660483394be298c65f8a7f0b46042c2aa865d0c26019c0318a6b0cb6215452b8cb5148630844198cc1930e262443a886b126a24ac4fd8ca3149e032c62e8a4a98430294051832f06863082419c7ff014e029405188110dd2214453d87cd0f9e20dc4198442996b168c3ff8555014e028c050813b026a0de419780bd148e328c494892b10ea21ac49a89890b0a204423c86e90e1e32d265fc06700c61f9c65bc65b0ce219620d0c1a1194527ee4038cb68217297c32e861300ce018c4fd8a6b0cb6042c615c7e714fd042e531859f01c6155405380a301421ffc5ef8589017a24d40858875149624a44c380cb0ade2154521845714ae04f41bc832f198527ee0718a5f14c6155432e8613014e029405180a113f6292c65f8a7f0ffe168c2c48bdf126a02f40658875148624a44c3813d0ade0cbc22b88110dd2134c52d87090dee29ec6158a72997f019c031867118871f9c32c49fb997e042c3f68a7e8217038c5318555014e028c050808313f61ffc2d18589126a21d449489870ade115c621810b027a0cbc1b98cc29887115c53185a31982006407c8a431886296c23187f714dd310e53187ff014e028404389fb09a6132c37484a518862042661c811148e1ba438784d314b5330605180a1010627ec084810d06ba04f265fc0e314c602f43f68a7f0b462f7e2aa87ff17bd32f608b898699771c3c4084cb98e1629ea65bc0eb0b1132d62688a5a995332a417b4cb3814e02943c687650f9532c62ce80a7014617943528a5b0c2632be231856e995b19c43524cab8aaa15ba654c11711b9329e23c84cc994b1e1441c4ca38aaa15c25d5c6ed0fca2eac6264ca184461b9a64fc6e9099932762768608921713b4308487390e6242a64dc0eb19330b8c18b486d905a21b44ab4c9786b2111a649c7850da9118623086bc9923157c42d4c8d840e1b5a63fc8e9133e228a63cc9f71356025c06080c9179131ce2c584a9023521764ca885c979f2f3c0404c6985b60c5a632c0a501460d2419b8c2114ad031e06382f698c7032c6314c5f85ba294a62dc0a7014a30aa43fc87f00c12f5605380a50dd21bf45ea4c578cba1a9262ac555189f032c2b84c438e460d5c5234c3f8e0630f623186bc986330ec35e4bcb88f2115c266485b90b62f2a616c4830b0930864dc8a4e937b26f44c74bd58f9e29ea4e8c6fd14f526f662885709373101c22249b5814a028c4248a57105a0eb41db84430802294a4d0c0cb05ed256623186bd186e15ba49cc7d303c2246c1e386be92371f5c06581e106960be21f2c4510a0211d21f1c3e500de0f8a481c54b18a9239e1b0821f04a9233e1ef8c56919b0d8419248cb836e192c35148c5907220f42058c049187144403a864b0f0122fe5b585d116a122be4538b2d0ba22ca2453c5d50bca2d3a452c50d08e922763cb87cc911b028c0538a6314d61744353486f8f2629ca42fc06500ce029c3c087ce8e2b1c54598870715711c5637786f115591c363208bd48dcb1e642a187cc8d9b101c41e469386f206e409d46918bce1a9a347c4970db917e62e685968a2f1c6c36f44d983721c52257c7ff10220a5c2d18c6c87230854129438f842e0ca2179c97712350a7e0ff86e6852f23f44c4421390ea257c36b42118f1a20e20d4c98b127106865ee8584822f267c49a407f981e254a001c11713c10006071800313da000407589bd18be01fa08bc42713b90456448896f120501fe00080eb137a000c4f687ff022a038c4d589a300fe27142038117102206844ec883d107619f433d80950f361ea44f486f313c1068620388e6822f101c62189b9004a008c0108989131a263c435886f10e2237c46588a905f6047c1d681a3064e0cb41b081ff136a08dc15f844280ff000400189ed022a00940118021109227c43f989b90fe22734636892b126221ac43888a511ca136408f405b89061b4a000c00313da038c4e88001069e0d0c1aa89b9137a27140d08c42800300040718115000627b44e88c790fa2008c010805b10aa27641c78677053e047c4f081a30351016e3ed8027004600844c4898f10d621c449588a900fd00064e8800313da0454071800100b626f408b89c5080e17e208bc34f00460084108838f022d08460138025004600843ea87d705f2237c472886b10e22294498807f823e15cc0d2821080b7000c4f6834f022a0094011802110020b6c17c88dd11be21d443588e9114a262408f8811022a000c4f688010dd226ac4d1805b138a17e41f5840908160c5404a81ff0e1a22344da89c918b612544f087a70dc9016e0d289d900fe145a000c001137a016c4e280e3192d016e00189ed06aa274408a80e30046008402d8117823e068c0d289d90cee045c0d4821313c106a63fe881110a61bdc61e405b871e1ff442a839113c100060718115000627b44dc80e9000230fc25789c50686274402d89a900460084347811f0346211c4ec81a90cee22d442d888b108a27a463089e1052e0bcc4da83eb061b0db448e4117871a273433b8027004600844c4898d10d621bc495891b061a045a179c1a30686200417986911022)))) (q (q (ReplayFast.packedGroup 6 0x34c669886d29a831cdc2ea88189a7f16742d78b271a7b1cdc40c4d3b87920f340704d398d0a20f269bc361064a086c6388d359436297c41d883d0a6a067404a4bd397a62d12699c55d167934c63ef858a9a5f15343e6477b87560e8c0b78bd0830b1dcc0c247798ef201cc3bd4d2d96861e745a24ce599ca1b52695c21f064934a656f880715fd349e3ff880115cd3496111832c9a4703ac2d7858a9a430ad41364d1f8c9e193403a4d1d8c92192c03a4d1b80e201cc1f04d198b3e32aa68bc40501fa0c9a68ac50b0a9d344e3c6879b14ee02524acc6ab12b1344619c82e31a1f0fb418a4d0d968a342e4cd855712f725ec3f2430b807e0c2a684c79b1a0f104c41d42c9859234163cd87cc995f16cc2ab8cae9a07106441e4d0185ba0b6c56f4bd9812a2f6467e4cff883233f6343883c997f078465f8cd299f728ec04a4cf98336166a67bc6ab170133d602e823c99e7197c5b7488b9326222a65fc3c705e9228622884ec80ff1b4c03f86bc91231f9465f858481e70204079889112de2282678c85118bd33be16e82f499db15bc61b86c09887200c6214baf8dd6118c2568baf0add33a61db8cdd933a20b266dc2db17d132e637586bc996329bc05380a50e4a1f3c5dfc76314ed253e473894f14e6017c03180670fce1fac32d87e914de1aac3f58a5f0aaa200c05380a30d4e20e453b85e519621e143c68a5b125229ec37f8bbe9937212c535494f80be253a496c98b125926664258a8292af262c4ab48e791ce29fc3f388e714fe017c05380a300c6019c4cc86a70fd6196a4ccc8e714fe298c03180670b96174432d48f3921a23ca473c8e714f6017c4cc4c65908e2a0a62dc79d107130f635587551879239e4738845150515de231857698330de421e48e78af218d4473488d81720e922bcc05f014e028c03180670af230644464c438b0a1b4c60fcbd71275294e374873314a530663f8857900be029c051806300ce1a9c32b4bcb88f21612529ccb90da926d6241892b8a7612b2473c85114d5223635386528af3299c02f806300ce184c2bc868b11ce298c44685c70b9e174c53f8a5f0cb2296c5218557188a24ac66349319262306417b492b8b3a1c0c231856f1256266c4c48c4d1369239e2bc806300ce239c53f85dd1885239e533857900be018c03386131936239c32c431186221b62473c8e7107123d618b8bf90629239e52f855d0b3a239c2f388f5065e31945258c1f149e336462d48f594b623d43ff8cdd1021223e447808091cf297c404855d0afe290c2f888e714ae214c62f48e7988a1ffc2ce80a7014a02844198a7b19b61ba4379870b14e6291c473883d149e294c07588eb11e6266c486892b127e15bc5e5858a99b731143ff80a5014626f44088a4b130e0f6c4cf844311d2294a64dc5790b3a017c05380a50bb6177c3228a5b14862a0c66d8845109229ec52b8c9b10df1ba44374c9b8ffe20444c3899f11d2294c673883e94a70fac2038401149e326c5294cdf8906162a66ec989133624ac2b78463198d31161aa8343069e295c5278c45149521be3e686f710dd316e52b885318b5336e2bc806300ce2a0c32c88490bbe295c6108a4298b7339c53d49b594e6253e4a788388af3018c03385790ca521c605380a50dd221c24cccce71071253e3ce8a7691eb1ba437b870914e6316c53d487592a2253a435c55d13f51a5e05280a3080e0d94222410b814e0294674405f99b62a0c66e8a630216197430980a5014601940318cdf14fe1ffc4248847108a295c5358a7b0c621a5c533855d103623d44cc8875126a25042fe813f00be293c1b184071486110c2d8858901c621ac1ac83e690d70214032883b07561e3419681cf04d9017e40d855d0ffe017c4354999814e02944c389971332292c4da8ce18ea6339c3e54999865e1ffc1b7836d1486291c2d888110e1e338452d486b928225e42fe87e5027e0b6c1718a4b1182294a02fc32f0ffe029c0528ce70f9a21ac3748ceb126a296c43a85ad00bd21ae19787ff014e02943e687cb0dd21d4c6758a5b0b5a20444fd8989148621ac1b78999136a292a675c71b0e4e29cc3558a6e91eb206c32e80a7014a028c222844707d620dc2008407075a1f2c5298a4f0ea60b8c416899710ea23d44a083930bf6096426a875114ed33a63e68ce78f1a29da672cc0f132d338e43382f499c3029c05086e90e0a134c2388a6e99bf1fac0854cdd80c6019c33b867f0cae336e3f8810a99b3029405189b899af0b6c17a4cd587d620ea669c1e11815042e0338063021619dc33f865299a3029c05287190f99333e6078928922324440404ccd81960be2665c2070da923b64c588ec9993078417a83c71819331e3f78a6e996f0be42b586c0937b16f406589bd1021307e05280a3065e0cf460f8a56988b02940518c448217019c0318cb7021629ac53b87e7196629fc662c85114f5330e1978c64998324f44a888f0997f24dc4cd897a9973081c5234cb59006155424184630b0a2f742b74c5f94f620ce6598a768217297c53186130146028434b810b197e20cc53f8a570b46317c5ef898910d624ac65180bd026a290c06587f314952f7e4248bdf1505317e05180a1065e0d5409d8a4297bf1ffc05380a510221ba44298a7b10e31f343e787930ede29cc3768a6e906720cc52f8a63197e29fc2d187ff0216) (q (ReplayFast.packedGroup 6 0xdc5d94c3d8dea30f24dec34f1379231602088c490b3009442c4d23900e348a42fc0a510bd249e3fe89269a9f0dfc6b54d4b86fe358a6a3c3631a2d334e3788cd2895f168c2574c0980823022161c09d0585069e04d81a681a3008c06841e5804a07920f3c02503cd083e01b820e891300e4244448b8072122a233c02708cd01260108048808f0084023404b8042012a067c023019d34560538d14914b00bc45244a580821292250c0410941128e02084a280a700ec029454f814e153a2a9c0a70aa51546053855081bb00ac06e40df8056037a070c02b01c10b5e05282d685ab029416a42d9814a0b620ddc0a30375013e01d804e80a300ec02841bd814606f2602c0411809041e01e8106821300f4084422b807e08aa113c03f044d043601e810c88e700bc23941fd805a07f20dfc0a3037d08b601f822c845300fc1144475805e11d223bc02f08ed07ee01681fa83ef00b40fb41f9805a07e20fac02d03e922ee0518d469143140445043e5805e0f9242cc6ab0d621acc00481e710b2264c45d4d498b6227ea6a2c17d0cb601cc1f44d43809a04ea69bc49f0dcd2f9e352869f037217c25ecc1b5088d2e8629a85270f9925de3e385290f9d060e20081828d3b139c3cf87488b1b01342684183830616341698b4712ee1a745a449778dfa21145ec8b408d3b16341698b4703061ba41bd87e710321fa45a58b4110961bfc59f85e5164d163634e8b410fd22d244bb8a1b14be20ec3d387a9107a163404a8b470cfa35b234ec97703061a745a486fd18b22d1a34ec9770306286c52f837b17ce1a7469b844492ef2d0c0c189770fd22d245d0858d8fd22d2450d8a5f10761e6c3cc883d012a19f459f858d108e0f3c5a549779a862c9c0c18b410dda2d241bd8d4112ed350e0c186f70dde2d2469fc7e9168134de3d487a7012a064c41e4d2d809a04f234ecb270dd2297c1bd87e910322d0436e86ff168e0b4c3e387cd088a1a742928d1497cf0dec6a087e912ef35ac69f8b3a8e8b1d1430748e1931623824b1c16b0881252e0cc83a4926b157459d488b8ece1da403a44ab84c60e8a040c88b0101060e69b8ae509562d244008183164e34b459f8113167616b44a5832f06f22a444088987133e24d45f3494b89562d240c18b271a5a2cfc0898b3b0b5a34dc57288011436297c4e78d43169621145a382d3087e11141d683c903722b2c5488051066e20440758d611a6a26344c3871d12ee267c5a18963126a252a6a1c3cf087e110416381b3012a19ec41e4d2d89562d2452f868b10a2211c5a38b4b05a60f3c2c6c43f06f216325f3cbe70aba2cf4689c67110792f9e4fd8bd38cba20f24a5c4831a610a9e15382a50629221e030894b110d25c630b8b3c92bf1a743e748df8f8e142c3e644ab91be2cec1bd8183164e34dc5728a1b107620f43f48535168212ac5a382d31a2623a60c98444895720ec69684830d561f9c5a58755100e20ec41e878500fe1b4c4af8963133e25dc4b8893b09561edc42582bf167e111433881b9167a2a442ae8d2289571974241853b09562cfc62186711a65237e50d8a5f17a5060e1178d3715ca129c46f832f06f62d241bc8a9106da060c56548a98d562d020c1c2db100234d46a185b101d620444c68987131e25dc4cf895112c623a449a88a90632060c18b485d90ba00222c6cd550885060e0758a1b14ba273450c8a5f107620f432e89fb0b1a157c2b0855d167a2f9c3d48b431aae121c0048bb310b2060c4c9811d10ee012a6a1ca1b14be2f4c59d4d358f0a20ea641c29b05320c5246fcd350fd22d2446f82d3168e21145ecc7ef1695237e69b8ae51a6a1fdc56588df15220cd45ec80eb0e5e201c21f8445075a068c6b08c830fd22d22641c8070b6220446418d5c9a7706d422048df939e34ec59f804d1a6e2b9469a87f715960b6c3978bd9100e15fc3f48b491a860cdc40889891336237c6a282d310a22d1a6a2c43f1a92095a69dc04d1a7635126a1c04d139e2e5469d8d429a6b34d416982c7168e352c50d8a5f1ade20ec41e867d1aa1352e1698b470e6e20643f385e51696212c59f4d359a6e2b945ec8d35152203ac403843f088a0eb41e481a315960b6c19a8d3f169216c44088989130e263c4cd899f12a2237c47488a905ea0c646ae81d31a9534fe69b8ae5152210fc1e48acb066a0b6c22281a307960eb4075880714be273c39b8d3f103235842f280431a8e04741d588a91ad2254412788f11ab134d66a782d3058e2d1c6b58d351a8a35be5a48d6d90a22cfa69dc5e7037204f469d84409ad71cdc6adc5eb1031353e4e7843f088a0f3c0dc8b4b167e353c39b8d5a9ad307340fd4d67809a04ca6b2c1cf0745358e02685eb0275358616d825704aa074c0ff82f517720c626afc1d303fe093a6aec043009a2a440758343023934ee05a8d3a9ab7013412b82550fda356a69fc9cf1a7e1fb4548804d04ae09546adc1cb03f60a3414083a29ab307fc18c4d57900a082c35986d4822b1e1c3c48081022a0fda6aacd470749354e13483a29aa314d404a4d4f908e2d226a4c3ad03a60bd25eccd4916922cec50d8a5f107620f433b8685167e2f64428879b168d2f4e41d883d0d0e2f4a6a6c67f1085352e0ff824c9a93350459d4d47831a05ac0de4d45809a06e42f3813a9a872d2459d859d172a16c4548804d0d25) (ReplayFast.packedGroup 6 0x87c1b482529c6b02fc17082f69c6701342674e318026005401e4e2f837204f2716c78b0dbd38ae2e285af16b138a604f8099096e2962713c54b0d5138962ab85fc9c470b443e54e21837211026cfc7f11b3d387e2d18dbc9c3b1bf455b4d3f8fd634fa70dc28905ad25ae443896a9c33265c48685fa9c2f31444bc4e1583721a8a4d0c3471341384e2aa8aae9c23309c2b94e0f8ba22d52706c6790cea36d23d8c7b10471382e5f788849c1300cc01b8a2903c208f2703c5c716a9239e05180a711ce1a926e0cdc103c229b2702c1b906c61102701ce030146029c02f86a89c07028c05386a69c0300e401a858a858721dc0244299848208f414c82c29bff186c5e44dfd88ca1d5c6d94dfb8c3615ba6fcc34d068a2c8a6fbca0b16bd37d6065857284031acc10086d49be721ec4414ded9bda12b26f8c5570add37be23d8dee85370a6c11f4def8abe16124b5c96b0ebd37b608b89169bd715542c24c4f8baa2eda063c34b018e313c4404de98a4a154a6f3cde70c11186630c81430bf9379e0cc860e81bb05b405b80dc9b3f1fd45bf4d95807200cc6ca8a14978b2f146c044fd8d5e1ab427e8bc8876b367c5d640c785ba0ed40634de58eba280a6f1c4ff0a9d378622f84b692e3292c008801500262612492c62712e1002626b892500c227d400442a18d561bc4360425f8542097a6efc01312f93776009899484e7070c139825e815702ac2b085889bb70b443e7400180460084000811a9bb31fac50c4dd7820204e26eac1d5179102c62b080b10b11374e2ad80c50ae137465eb88849b9f1aac6644dcd8a3a16126e5c76515ad37260e7826a9b8f012411e4dc59262328a6e1c88912a61afa6e0c099013a09026dfc29d054a08e26dec5550b1136ee16e83b51b73033417b4db78326110a6dac015002200fa6d9c1e10d8536c63598bb09b5f1e2c36e4d9f8c5218944404c4f85ba367a2b4c2f90fbe15a43604bb99772282a617c0cb185e25b22acc5590ab6216a4b6c5b7189d15962b288608ec31d84030896c9b5b29c45168bce9b571c3c5974da98b9a369e08085949b4b158c4a14da3840a08045d84da182020c9a6cfc3b303ba0bd26cec3651631366e6cd8b3f0b422cb26cdc59f0b4e2c9a6ccc4831885365e0a48bc89b2b14ec25a4d938d562c1c3ce8b089b232dac5a8865f16bd243e53380150022004c4b7446788ce002448749158d562d843ce8b6289171abc35686ab007215bc6518463018a122c00489149b1f1894232856e9b1b135c43089209b171aac4a14d89967e2cf432f8b3a9b0f2d543ce8b529b0b36141a9834915493616555834d158d360e6c18341069a2b0a6c1caa5066e2a9a505c3af1415360617183149aff2dcc30b8b669afb1a1434380149af7149c29884d09af309a43bd4d779aee2a9c1ab8a889aef0d0c1a08a849aeb06640ae4d7386ae01141204d71856a0ae40e84d6f84421b9a6b6c88b0e9135ae049852d0ea20a141354d698e361b726b1c81d16113586298852d08a93576020803d0b2d356640d8b629aab2dbc30b8b62997f32fc5c44a2f833a0422511ca2f14453546380870b16f9014e0508052997f1d545bc4cb593de29fc03a4a3f95da284c5614a2f945e2d3c2d88a969477040c1934a37903620745804a3384fe1d2a517c5a90b862a4a515c99b0b5227ca513c96f0c2e266a511cb7316b216ac5504a1f95a22b342d48ada9437010401f86e6942f250c36b85838b060c620fac1cd03e9284e0f08c14941f2bb41b58a9894170b741a281e105e9281e2748454850b1d24142875083eb0a040fa4a0383be302a4ffc6f1197d27e62d08cb4924f1bb4493401d93d600724f9c9d31405275e4e789fe934f271c4fc49a3937e268a4cfc9f3133d266e4ed899a932b27bc4ca499393ce264a4c5c9cb131526164dd8984930726cc4c1498193c626024bfc9df12fd25f64db897c92f7270c4bd496f93ae25ba0a6c3fb029902564d7809492a326b44a8403b805200ea018c9a50061241600f890480a700a4029404f8052013a028c02900a1012604c8048808f0264023404b8132012a024c0330091011e0198046809700cc0254095934e025200ac0150129004e00980948023004404a401d946e0072501ca1f003927fe50d801c93f3284c00e49a3941600724cfca3f0039266e513801c932b28ec00e4993946600724c5ca1700392616503801c930727fc00e4981945e00724bfca2b003925f6501801c92f7283c00e496f944600724a8c9f90039022e045801c8113022400e40418082007201fc03f003900ee01d801c806300c400e490593460072046c08d003900f601e801c80c324140304009920a0022434c96f10d121964b7886491b725bc46d487d92de21f2430c98510c122f64c288bc912f261444b487b930a21ea48fc995123d23464c988d09127262c4494943933625ea4a0c99b128523de4cd88f69113267c444490d933e2502059c90d016523ee48688fa91572434455494792a2251a49ec95112791f964c187e492f326043f2489392fa1f92444c9790fc922164bf87e48167224c059406191120182441c88300c121a64428060801321a4004486590ca0022430c861001123d640288f4982720146094d31900634c2664c7071991294e4028a5280ff1aac03f49598dde2562623c803188d2fe601a8bf89767))) (q (ReplayFast.packedGroup 6 0x263461182f305ee0bd406289ad134a007c23d885d03aa076402383e088f726b400f845908f632ac25684b309ee3b7c02343e1910213d46f0406d801e00340058995144e271c03689df07031fbc756406d85da289c01689b30afe107c1c08e83139e003c006800b132a168c2aa89bf100e0b6c4e38331135a26940358069003e1ad43fd8ed91022214c4c489eb11fa308c75283831396270c1f08463075e36ec677806d195615cc0f181db12de031430d881f1106250c356886089fb26b44d2801f19561b0c27e86c09db3003c006800b1db21c0c4f5898b1d4b00bc01487351d493a0e51389c7001e003400585671daa267c3f58c9d9092265247fc84d0039107e0158029001604e409e818f021900b6513800f001a002c74189951dce276c016861305da271c0358069001e00340058853109227ac4cf88ff07c20e0e7518d09012a1054762402d801e00340058e83132a26fc40082ed144e043c1c182db138e0cc4014802d1dd6273c06585bd193a25bc2ab89bd0ae21ba449489331786219c17b82f9083e0c540ff823104a626da64ec00b001a003c51389c7137e0cc416d8e83132a3bac4e78849133e3b9c4ed82ed00d601a431a885313d619c403683ad07c224c44f98113073a182a036c6710c6a003c036883510721d943cc8c9c9dd7003c006800b1d06265451389c70fe23ab2774c52901293b9e007800d00163a0c4ca8a2710aa271a745c65f1a913a0e51389c70016003400787e7133e3a0c42789da98e715542d280cb1cb60bdc46e88e5022e32046394931819616944988c549d0726fc74189d301d60b6c51389c70662003c006800b0fce1fa43f5899f13be273c1e080cb0b4a3b3465482f70cba23946288c8118aa046430981a30d453a0e087800f001a002c2e887eb139e3a0c30987e7133e1874745896e9d07289c4e3800b001a003c3f3899f078226fc16d833101960bdc4728c511d06003c006800b0aee262c42689eb13cf1cc44f345778b7615da772c11b18fe0c62728c2071ca13b8e39888189c2307843838e109d331ccc74c4ee1844e1b9a76fc1dd11013b7629586e69db702b40a549e7805e00a42a685cf09a523fe4f38834878b0f1443488fe9db31bf476bc7ef13bd3b56005800f001a3b4e3f889d69da31f9c4cf4ecf8d562242766c00f001a002c2e885e90bca274c4c189cb08c6396a765c7eb13ad38be01580291c5d3b0e2f48e2e9d2b224c66e4e7d91e60c62513ca271d2a003441d84010812102c73e80949d2b289c41c4e879d0e23c273fc5571d8539ee21a86a299fb03c42c44a27937e39ec2058cfd1d8a26ec007800d0016289c4ca89db0fe6211c4cf4cfd801e00340058e7b081639fc67e89f29cff26fc73d8e7f1d293b26428801c9d8f120c6914ec58cfa20f274ac57f001e00340058a27132a0cdc16d8801081601a4015802900da3b144d981af107a19f4341819d145604cc1bc897d1d2a267c3f787f113be194c759870503c220444c4895518461afc17a8753075a20d2762c00f001a002c5138995081620f42d883371002003c006800b0cba19f46a489db127a263c4088851108e27ac4cf87930fde260437689de944f102c007800d001620f432e867d0d061a1c0ce819313b6274c76289830fce1fb43f5899f130a273c5138e709d8b00ac014837d02653b0e0658e3c9cff39ec73f8ebd881620f273fc00f001a002c34186871d7939ee73f8e7a9d83100475fc3cf07453af64b7855d13a53aee1e483a29d730abc16b4eb78b46328a27ac4f509ee32aa0b4c16902ca328a75ac5d70b293ace007800d00161aac4c9879d13c53ac63d480949d5f086c201832a9d5b21244cf46b791fa250c35b856e9d5721544ed4ea9880e3162753c1b908893a66014802d1d313a962a684d2874f067c0cc83a69d4719ec5ff4ea1805600a40d8819b02653a7e41d883d0f361e6474ec67d01293a6e6eb89f29d330b4c12b4e978f361e6404a4e95908e276a749c6ad0d5e216a708c463181a0be43ef8e1093cf1d944f34e918cee20e2747c72d058208e2746c83b0d0e1a1420480949baf00ac0148dd69d1719b43058e39191d3a265f78db29b9f1c946e789de9d0f24f46914ca98aaa16940658ca913f53a164038be89d071fa44ef4de9899e37a42694e8188c607846764e7f8f4a279a73ecd6b13cd39ee04a87a313cd39e6200883c9cef1d5400e4dcf801e003400587190e661cc44c0897d1b9e272a73ac46508ba2f22739c84b003939c62cf855513f62f744b64e6f832606fa616c803185939b610386b1063203bc4304e6b80e201bc3c04e699006162c733cc1f0dad108610380eb1006120c37d80451a4624ec49f872d115623cc11f811d08420c6a732c73109a5398e24284871761398618b8e5f91e61f9272ec5570c2a25b26fac5550b4a37d272dc5550b4a032c49885729cb315342684e57889e129272ac54d0d51394e475881b128539464b086d49c9f169462a4be397c623aa726c3a505060eaa08ac2db0dd61aac66989ff040e254c1e08c0f17861b5418c831503120452725c3c1068a07844ab88e10d7e39263f082f49c8f10441d1415182a2207c5814e459c161af2721c81d02a22c0a720ca6b002600444cd4bc783b62f1a71fc6af05be250a71ec3b70c3a38ee17b8c270ae138e60ca810685470c5c15183189c6f) (q (ReplayFast.packedGroup 6 0xda44be835f130a0dac4c1832f03ce00ac4dd89df0aaa00be0658c3a8053002c006800f133e01a44e3884f13b621244f7884d13d600bc0148e828707002c006800f133e01a44e3884f13b621244f7884d13d61fb44c28383068e0d144d989b70bd221ea1c1c00d0016003c4cf8069138e21244f787ed130a213c4ed847b13860b741e087eb139e21344f589bb13be373c766881880d717947714069803e003c006800b00d600744b789ef06ca1fb4034406b8706276c4d7801e80d30e0c4ed801f080e079c2bf806b00d2002c193847b07ce1104702818f02110e0e00f840700160034007899f108e212c4f789eb06ca3a6419283bf064d079e00f800f001a002c4f9838313b6274c4f581e7133e211c42789ef134e0d9420388b91d2e20ea0f3c00b001e00344f9838313b6279c0f389c693cf002c007800d13e6274c4f5801f0d9a1a1c74b8e8c93a70e0c4ed801f001e0034005885110ae27bc4d3836501290e0e00f800f001a002c1c1801d12de27bc3f3899f109a3a6a45cc01f080a0414193487b803e0da42e6c73310310e0e0898ea3134900ae00f800f001a002c2ce802b136621ec4ca85cd13e6375c1b189c71092214c42a899f13d6276c1c18ed48b9b003c006800b10f626542d189d71daa267c42485cd134d21ee01589b30b3a007c007800d00160dac3f5887b10321f9c4e789d3133e167c71b89db131638bc39888ff138d00ae2ce801f001e0034005810f0056273c2d285bb0b7a16dc4f9898b13de276c75089e71d36107433b8113107222e43d189a4805700ac3f589ee8057002c006800f0fe2267c015801f0b6221244f98e9b935a269a71bc59d003e003c006800b0b76168474d89b28b9b00ac00f800f001a002c3f589950b6226cc1b18e368057007c007800d0016276c3f589951456170c4d985cd02020d8c0154ead8f3a20ea755c19502113a963dd86a498771c1c2318c3b1c213a8638f802f005212642ea84ce9d3b128c2cd4e838a9a3992737c3af05ba27fa730c10506590efe41d883d033a0efa04ac01f080e1b3404a819d064d025600f84070d9a0c9441d82b9012917362e6801e9c6f177c7174e1183c238443f08c0c8b9b17346eb4de188b61ab436049a5934a007a6eac5450f8936e60d2811888f7007c208883b064a20f415c847a9aeb104441d4c9d8f4620e2641c55d0cbe162243dc01f0bb2375a1dfc00d077e21ea04ac5350129315e231862719552f6e3908e36944f15542c549bb801e003400587ef0fd2267c4ca89bb13c7211400e49bf8f461a0442149bb801e003400587e9132a1fbc4cf801f1092211c4d389db135f101c74f49ad880e044a4d2c417083202524b7c01f001e0034005885310a2269c4ed86cd080e11ec33e867710760ae4192832d06c6042245cc01f00d220e441e82bb0f56106429481bb0d4d22de15b822890f70ae41144873880e20ea2adc3171982162a28cc2e70ab6250a27ec463187e1f7c2b944f78fe63ab227ac1a318ad11fe22e856e88f719ec74e43e98b4a27ea1c1c00f001a002c2de85a3136627cc1c1867707d1007e00f89bb144e271c007800d00161fcc3f68c9d133d107e2ab861d0ae100ae034802b0052173409a8e6f0b2900b638e86de803f289c00f800b001e00344ed89c7083e27bc3f3802c883f289c4e3801f1d550fc616d833107da207c73041e790aa07620eac8bd03cd00b6427899e803f00b44d98a27138e003c006800b003e27cc0ea899f0cee0e0c42689eb07d33a5c41c43bf8f4e3ac21c1c5d3005600a40d880ff026907663f389ee83ab00b44d9800b001e003400f89f30ba619dc41c883d05761f9c4ca81d503b2049c07f8ee90d4d07662e989af005600a409a8599036230120eac02d1366002c007800d144e271c7508e97008f214c00e401f803e1f9c023406d84ce2f6a023c2ed144e01ac034800f001a002c4cf83e900da011c40e881b12f6264c4b78671107220f43d187a5082a0252036ca27138e26fc034800f001a002c1f583ed12f620f41d286711ae9011e51389c70782007c007800d001600b44d9857f0bd2107c1bf897d1d06273c2aa89bf100e0b6c198884d13d6373c3f489df03c20bd446e8bc311120c543558eb303fe1b7c4f1401f9d06273c4df88070afe1a2c01689b305b6289c4e38331001e003400589950b4601b42f389cb08f620444c489871322308c5e1887305e2011c00f83ef190607640d388b7117221ec0ea41d9801e0034005842d10a60ebc4f5838312f5011e40382db06620fc40788316803f289c4e389bf06620b6c74189cf100e003c006800b132a168c2bf802d136601b42f3847b1022262461182f1130e045c4c682f3139615544d689a503b221e45d6847f0b0a162c28c80ef095a12d4231845f08b2011c4ef801f05ea0f040eec7ef133d007e4d689a5003e07746ea41d9944e271c4df833105b63a0c4e78807001e003400589950b4615fc01689b300da179c23d88111312308c1788987022e263417989cb0aaa26b44d2801f03aa21dc43d808108fe16142c5851901de12b422f8459110621741de81d905e90bc61df8db883ab168c408898911fa25542aa89ad001e003400f800b03aa0f041de899f1102117c2b980c505e213f476b447b9396003c37486f70e12278c4f587930dba12841f0c67b107107562d188111312) (ReplayFast.packedGroup 6 0x21fa085c25704aa028e0e581fa8143114c2514065890634c2006c2fb00ca297c0068a83014e028c0428083010e380c2ce85dd0bbe171c2ed8a7f1486298c52d88490ffe211452b8a7b184202844088987022e0e0c352890f0cba157408542fb80ca297c3188578821727ec6168a4f1d5229ca050c0a7014a21ba033c62b08be15ba031c0a30142018c09e813b016a0382032c2fb001a2a0c70185e914fe01944228a7a80cb147c47382fb1c0617a453f87ff0bce296c2ce800d1506029c052806500ce042c37484fd14e61e4c388871d0f9629bc3c08a4708c63ab465588fd1092262452b8811080e0d0452744fd8a3e0bec70185e714b6239c2ce8ce709f9147e0068a83014e028c3098c9f0d4913f605280a70f961d4c2aa8959177e29ba17dc567001a2a0c05288e70afe380c17d8a7f0be2211453d84fd14e61c6c3c98d2e89fb290c0068a8305f629fc4248a571842211453d88e70ffe159c701857f0be216940428083010e13f4374872719d61cd44088a6f148e2624646895511fa302c35e8a0303ae11742328c79083e328c4878613070513f60068a8305f629fc4228a7b0ace380c473857f0be202946738d2e85f7380c4738a43001a2a0c05380a3129e17943528a5b0cba15542d28c9f05f6293c4fd893711fa31543f68a4a85f71a5c52b884d14f630c453989f90fd229ba13bc0cb05f5091e1b08d2a80bf147c6e6400d8fce29fc02f8753014e028c65a86a50cba380c2ce89f7012e021404189ab010e0e0c473890f0ffe1fc43f787f314be29bc4b88871198620440068989130e296c4aa88fd022e118c61f84fd0d8632ac6f786af018a03340f18dfe83cf1c5c29c405f9856202405380a3196a1a9432e8e030b3a02840428083010e0e0c47387f10fde1fcc53b890f0ffe157452f8a6f12e232cc5ea8cc3102229ec4c48987001a017c0f3811714b61624616827701c629cc05e879d02661b9c36e82470e7d32d631a8578995b0cb41238326994f118c52d4c9f810a020c04386270c3a29ac338890e991b029c0528ce0822b201408a4c89866627fa618c79319a1239e531867711cd2fa64a188eb17d12f7e05280a103fe081c523837b0e6609525e8c13d027602d40864bcd8ea61f225e3c4d11cae134a533c2d30f8d286e1ef80e68b07201c3f1858290ef261c5e188070fba0c6407780eb062a06243ec898d17ae1cb436a8483054e398c04081d710ee371a4f7c7d90fa2323245bc329116e0c9a4f5c2690e9d279e2f6804f0999277e2d78d988acb14440be80748ac7158c2b249db8aae16e403449d38a9a176c34f49d18e3a273e10e86de88c31d6c23049cb9136270c4dd89c78d0e3af24e1c7a9081220ea4ddca4f0026004400a89a2936f0b4c3e749b3964a2c3c6878af689fb16e427e49af8dbe1b7424982230081146628c82e510c11ae635c8e48853f1e1414f49839486004c00a80111305269616d88071d9d265616d83310629261641e8a2f065925be40f8942919f118c618487190e22742005c00b1c19230e0058e309173002c6da488b801635e2045c00b011521ee0058d6c8113002c044403d801600f2046c00b011900fe005803e8ef7002c6ae4041801601023b6c00b14351c360058d1e830b002c0c2470b8016347228dc00b0ef513d6005888a88f7002c461446780163222224c00b119d0efe005870c80eb002c03a42df80162f42073c00b0ed900ae0058bcc801b380c4c78c81130e045c4c488fd0aaa168c66187ff014e028c05080850106021c2f38a43019631542b9861308ae0e0c352802b121e19740738585001a329a13bc8fd194615542b9861308c629bc16f8a67070629ac31382768707029c0518cac85bf107c13bc7ef1505017e2b3806700ca018c65a81e7010e020c042890f0aba017c32e8cc30b3a1ffc2bf80a7014217c452180cb04ee16144fd8589149e039c00684cd08ae15cc47e898910222f7c3858a57148e0d8466c400d8196129c2ae8cc30ffe27dc04b89ab0dd220444de89890c36187c4aa88fd184615cc22482df075a20d43f7875314de00340148a4718161c8c53942df93ee025c4d582f705f60b7c014846684ef029c0508937127a23f44c785731022115c64f41e7810e020c042890f0aba1974661859d0ffe11e42c2893d131e204437e8cc6822b0ccc08a41df8bc204d20ecc50109d50256140826a80d3250c4c488108053119422e8bc6803f1aac014801f00d202520b4c58b0a36162200fcc0b1406007a04acda3175a08e413b888080d308146df86d48057162427a81188053077c00fc1d7179100362aa857303c2003422e82f905f61f8417081690d7e218413e8882801f002c01f803d05b60b744d1886312f500360ed82df05f1002e00f800f001a002c015802913b601a44ca896f10aa27ac75489a680530254014402b805200ac04ac1d9003e003c006800b12de02544f589af134d00ae00f81e70afe003c006800b13b601a44ca896f10aa00ac4f589a706c60d843668407145e20ec196879b045102564b789eb10aa276c75189a51d3d00ae007800d0016215401540698fce00a2015c095134d00a6007800d0016267c03489c71092213c4f789db005217742f289cf0056272a014c00d0016003c4cf8069138e21244f7802913963b2c015c00f001a002c00f899f00d2271c42489ef0706))))) (q (q (q (ReplayFast.packedGroup 6 0x122e2aa848a8a331f5c28c41158eaa0452210c5af0841294e2ab8a5e94970b6c5294655866a292a328c65100e2195228cc7e10a3100a63838e10804b0094014442186721082531c0391cc5297e16e8e3c94b700dc6d14a5785ba39fa529c3351951293e4f08dac9497201c66d4a47868a39ba30cc81f0c31290e29a8d6a8e1f1c3c6b94a038de237924e8c79713a127de3ff8e1e93571e7437349a786c23aba4c0c2b11b91028629580a0812b073404a494f817238e218fc803063e21c641d81618212200c403816115de10642038417163a090443888390cf622e64278b6c911b213458e4879899e149426948718832105c3e8c241063f1e8c5c04241801a004c008801513010586403816104821e7457842418fda201c0b08ac30fd62b943f48aed0212090418f868f833e20e218fc7d70fa61db418584090dbe2b84390871f07822a9c57183451991090640381090fa22bcc41c88070cf6212c57541618fda042420c8407082e0584120831f0d1e2b1a18fc76d0fa21fb418f884d15b10906006841708321e9c1208011061620544618328863f1fa43b687d110e20c7c4268b7a90e31fac419c84d168d1f4641c87190a621b7218fc31f0fa21c644268abc863f0f043eb87d3068a3324426831f0dba1c6438f8b348d1f1fa458d8aab03c218ac3d3868f0fa30c7c36e468f8f4e1fa458d87eb162604243ea87d30dd21c7c41c8b110cf61a0423185a116322494676462b801a004c0088015134d042640188070ffe21bc08487e90fd61f9c3f68b7f16962e1c56e868f080e18ac592468f8fce20ec3ce8b8c8c571f5c3e98419082e104458783af02c22b041a28cc916721c7c120845f8d1e1db2120c00d0f4e302418586e282c3003410f87210fa1042600681090ffe201c4378803170a2e4c3f787f316fa2b6c0b08b3704822c8c4fb83eb08321044586845f0a2e2e3c3158abf0e461f4646c8c090dc518ae1d78b7d0fae1f4c3e881e11416354447188dd17de10ac35f839317161d4c12c879d0e95117e3ff8411161a10645918803170a07fc18588330f4e125c0f08df914161b746b488e30dd23a3c5c7438581723aaa120c00d1386101c3668327064a20ec0ce838482c300343ff8b930fe62b6c3f88b490fde2df44018b850212201c43787d302c207843838c0d12ba219c48d8aa10482351c4e18407064a20ec1c2c2230f4e22e2120c7ef16fa1fcc56d8b23141609020b0c00d0ffe2e4c3f88b490fde2df423187f315b6200c5c28109100e21bc55f88331a560ca404b8419080e105c5868b23075e058455080f911861e9c373831f8a6220e20b0c7d7068e396a084c7ff100e21bc401857f10f22e145c987ef0fe21fcc5be8b4915b6058459b894f075a0c7c55f88330c560d8459183af161a10441d2832d032a2234084431f8fe62b6c1c2836316460ebc120cb0d082226aa0b0c7ff0fe62b6c3f88b490fde2df44f68803170a29f419787d70fa61f44253887103c20e140878363164627dc1f58411063e2c3428b83af14162e3c47188dd184635441608bef0e5a10ac483842d0d7e37f4120839502c21d6422f49f78ffe200c4d58b84870b08bc3f98385080e26ae7568b8a90e300343ff8803170a2afc41987230dc61b7c604841910e1253e19787ff0afe1f5c3e984631992396c3158aa08edb0034008801500261db243cc00d065e1ffc403886f10061f543f487eb0fce0d7c1b48817102a0dac5bf8b4b170e2b745608aa3009e169448d80cb11ca30ec6288b390ae6115c267887108320c7c60486de90e3003441e883b18121b6c0ce832c90df2bdc3f38af490672afc10f8b848c570dac1b38ab10ffe2afa185c00d061514e600988b8894722ac49943b58c4e346205fc33119ad003600688331505029605f82f8812f1044192408782020d7419440858f120ed2031c0cb066a0bda006c00d14d621e4031887114f5020e73e896680c732c4251886f012e290c0068a6b010a020c04388331506253c4b8853918620294399873114e6291c52d8cd312b63144031859d0bc6176452f8c5714c5018e4378833129e2a0c04b8a43001a29ac315806306fa213c52b45398a7229ea4a7c7ed10dd128e437894f094526662d48c8291cf07340fb486f94fe00345358c6514fe00346788a6a8d2f085c1924579802e038214ec3ed1931029e1b985e101b634b204bc57914e6239c04b86e90dd6029453d4097801a29ac2bc8a73014e239c541884714fe257400289531786303c355884b109e29ec52b80a50d2e1ccc3988a4f148e296c402833f17be294c02286d70f0a147411f823d08fa0a740eb809710dd253e3aa8c8d14f5239e0538bef131a15e4539800d14d61f9c53f85c30dda311462640a790662a0c053800d14d61fac43c48cd8f1a217e200883a906714e462f40a78a7229ec4198a5f0a7229ec2bc8a730d562a0c4668c8d014a1ba43988ca70d79029635a80a7014a1f343c6885e919b00345358879908e29fa438c00d193521be41d83eb063518ae0068a6b0fd629fc3f88c648be30b6c18c45798af229ec0068a6b133230ac0068a6b198a15e66188a7f001a29ac53b8cb318c9025e4fb8097135603a40728bb08a73003453588511096128c53f451f880e233228bc7930a2d13f618c8c870479128e3f38a8288bf220443c804887071aac36a42fb8eb2) (ReplayFast.packedGroup 6 0x2c3c4ef85150f3220e432e86850d022d6c5b485550b3e185440f88f48233329c1f5841d075e2c3c20989df0f3220e432e86850d0214b45ad8b690232185455189f9171a2ce414287311a9e0b545d048158fce20545c648f58fca26944fc88f3090a2f8c59c48e38aaa167c44887e5090e121447988f4902b20243f487e716fe1aac5ba87b110de1fb456e87eb169608443c6819f11c6277c6848409102a2c92471c65d0fda1f9c56e87eb16961fa45bf8c9b0d0214b45ad8b690e9218543a989f918fd20565878211033e19743c682db0d561074198841b01260acc3a5875313fe2b0439982c91a2a31e46a78b5b154619fc0658b6905ee155c40f84248f630fac3f387ed15ba1fac5a58419080e105c20889df164a2c3c3cc83af18620b7441c8b5b0d0214b42aa8b69103e1f9447d8393171a09643a843078fce0fc45ba87ed15ba2e1c0848b91190e0c1c57b87b1195220542038411193d20563f38b8707e22dd45c88c8702120c1c57b87b119520eb464c8bd50fda2b7441d883d0f0a1e8c40a89df045206746b28327161e0d9447147b186d21ec441d883d064a0c9c3d18cb1833a29da3d8c7e70f6132a63f38109170e0fc45ba8b91190e0c1c57b8ca90f63101c3d84ca98fd21f9c5bf87ed15ba2b040f08c8702122e1c1f88b7517220c1c57b8c9917aa1bac41d883d0f0a1e8c40a89df03fe08a40ce81990706073c193896107560cbc6118cef161d326620b8c0297ab326c5ea883b0f4a3262653c40b082a327e59283af161d238e1d78b24860f1f9c3f48b7f0fd62d2c3f68add060e2d6c64d88e30f4a20ec20487b091c71f9c4718c9899371a1464e4c998fce20f469c868713bd300e3d2883a860f0c1c41e883905761e8c471c9df08161ec642b8b24860f167c2aa82db0dd61aac32e8c8d1672326424384850f62238c477893b110a2f8c4fd8dbd07d60c1c551883b1a9e1e143d287a31582277c0f08c0303260bd459283ad06fa11023d8c65d191a2ce42cf85550dd61aac54089f117de1cb45eb8c9b13f636f45518bf91a9e1b54560833303c21ec46694c9b8b3e2a044f88937127e23f44798be307d620ec3c287a50f460e0c4ef81810d062ecc5b486151ba52f8e16d8a81147a27c447a865506662f8a64cc2db188622442c28785127624fc41d8bd711e60fac4f7865517c72f8c5604c8d8b3e1554375848308c614ec6f68c2c990f1f9c5c64c7f967231e616d8a4b1546353c6448ac098cb0aec3d54c5f8d0a315e24a859282330cc42cf82db01d6032c0d28e8518fe04625f1cd4f15450fc63f38b87021231141f8883905762f8c4ef87a317192f8e1f888390f0a0fac3f388b916b61fb456e87eb16961fa45bf8809081610640cd8191082a2c944378b0f1a020cc41d78c571546032c5f18e8498af155435585e90d461a9c3098c571672120c2d086ef08c61b4c6678caa98af1aac2a68d4b17222b046018c55884a282a1f8c7eb0fce2d2c45c8b5b0aaa1fa45bf86ab150227c43f68add1012197433d819f0ce2277c5b482950812105c2098b2510de2c3c6808331103e0fc41d787e5128603ac07880ef10ce24dc5518a0b19de2b040ed8d4f14c62ce42d08584988b1f9c41d883d0cf619f44ef87a51719277e0068013002a00444cf4815801a19743f587e716962d6c2aa8b870fd22dfc3558325065a0da440b881506d62b040278aa3145e1bc44ef8019167230ee2528c2b899e13442838474917330ac08941098fce04240b088b916b62e1c4028af7080e2f545928c3118562dd2618c6850fce20e43cc8a5f90ae2e4245cc10902c21f543f587e914be22e43428c31100a30ac41c87a30f3214cc2978cbf0b2616742ea8c3b168a32fc3138c4512b22de2622cae3080e30fe4278b10987716743f587e9167e2dac45789590c2618743048b5c9863297c45c8685021230ac41c8b6d0f322f7e4258b829173297c0848bdf11722c742058409048122e60848a5f17be22e4615c00d0ba219dc2ca88390b2630860cd8c0497bf2f544028bdf1376102415d8ae1109e3a445754bdf8816066c3438ae10b2a17444278aea97ab003420c84170616004c00a80110ef6230c40b832894bf0034084816116a620145738419082e297c0098015002227ca52fc10902c2297c5dfc7a316a9297e084816116a620145738407162a20e433d884f169d04260848939907a14d441d4109821224e452f4a8396a22c545ab8ab107821d541a289fe94ff013412b4a7b809a095253bc2b90a7129be0828594927320143f587e90fce1fb441d883d14de2d445738b3b16b62b3449c82b9130a14e40ce832706d20dac5588a77152514e60068538930b1d545aa878d16ad24e600687ed14de2b343f38b5b0fd62cec4028ae70fd22d4441e883b064a0cb41b4836b033a2ac44c28a930de2004449c87a50f3632fa537c83d107620143f38a730f4a2e3441d82b90f361e9440287eb0fd21fb45378cbf16f62d1c56c8af3064a0da41b58abd153e29de378893894e700343438d7d002600444dd803f007a0cb2537c1131076201415c884b15d60c944268d9c94bf04245a9883b107a1a1c120831f8f4a2e02084c83b100e200c577831f021220f452f8b830f36090433e819d16da0c9c1b28a6b909e2c7252fc80302120c7c4038aef107a212c5b6867d04820ae419283651119)) (q (ReplayFast.packedGroup 6 0xe9441e82b50a6a252c302801102b909f637681e3181609f417a4e11892e1b82706c00d0a72004400a801300821b82702c6ab0dda1af2701c00d0c7a18e403a4dff8aba197c6164cdf8b5a337a6fec28d03f537be1b38da09bbb003400a8ddc99f70034340868319f537b641d8a77065937964028c0f178617343f083189bc72bac1038b6c9bbf1a8c35385090aa1375e25e86a6820f164c2cd85d7020d183600683d507a60e7403a83bf09c218326e7c00d002a377a610c00d06521b8c61086de9b9b32645c04dcb8a5e184424686091b9305c46594dc79b8e21144238b709b8f2dcc4258b8e9b7f21144248b209297067c4a54cf599ea0a82323c00d0c86191c03a45198fba14626dec5a7185936e64288b0c9b6b1d3c3a482b504d536b60068013002200544bd485d9616207c5b245cd840e1bec36b414186f61732061c52b08a613aa059c88110ba030c0a080b29ae3040c19641ed83da35c26d1c7a9108532ce0ca8cb29af3067c6bc4d998e221b7a6bcc1970c1533960aa83a894f71cd453d4ce186862b0a653c2e3103e342a414c1b90d4d061e30085fb030e3b6a3ecc43315b620a456e8849108a211c5638ad915a21f6420584091d4625c2414cce51072329c4148ce510720aec2198adb10a63382672c8290fde2b4c2198adb033e20dc6d18ac3100236646bc8ad910a621445638ce515a136662198adb0dd21bb460f8ad49af320a46bc8dcb1b3135e62198adb1052368c56187f1159635e40cf865d0fde2b4c5638b9b10aa2b4475186710cee25c41858acf159a34242d18ac510220b8c40f8989130e250c08b86ab0b0a2b5456b84791355368e0cf8407082e2b1c4b888550cf62b42414c43315b620ec4148ad110a2329e6538ad89b3b1cd43e74829907620f429a88288fb320f43ec883a9b33102c20489710f322ffc296874915ad19ce205840912e10a5e14b881088671fb456b84330ce6084456c4d73933a24b46554d6b833602ea6a5c7530a6e1f12125c00d0496013a68fc5231bc519ce3f687e715ba19cc56688b910962b42339c7ed0fce2b74425867315a1336e07b808888671fb456b87e715ba10cc3d28d4b15a2336c6b54d1d86ca279a66dc7ed0866329e3c68ad693cf06740cf83268ecf09fc16a44338fda2b5c3f38add1a3e2b4468e883b19b62b246b987671b32329c0068731033e347c3f68ad70fd61fa4200840912e214c42938ba1148610cc169801b103211d42f589e69b331fb40cf8d1f15a21f9c56e868512e2213c2048ac69af315542ab8acd0cfe2b3a6b9c19f0fda2b5c3a4874b0a5a0acc4b84cdb8fda347441d8d6d15aa067c68f8ad119b6197456b87eb15961fa456985b313f22b3433f8685159e25c415985570e961d4c4ac4d6d8e32307a68ec7ed1a3a2b626b5c84b15b135a610c82529abb17442c94d4b8fda19cc6a58acd0cea25c266dc7ed0fce2b743f58acb0c4e336a6a5c7ed0ce619e45664d1f8fda22e43398acc9a3b1fb43f38add109a212c41d8ac715a2067c672c4090cf625c266dcad10c3a19cc567866d1599307e0cf86df0dba21c6298830a905319f44b887a515ad1f6629a867d0f3625c2339c7ed0fd22b4c66d8673159219f441487d90a6a25c43d48ad50dd61e6c56c48298fda1fa43f587e715ba336c3398ac90cfa179432e8acb15a620a43c2853514ee25c415782bb0f522b5435588030ce21e6c3d28acf15b232fc6ac861d109a2b1c4388819064a10fc39b8ac3075a2a941038ce5105921c6401855506ca0df41bd8ac3150e2a9410385a513f6307c36a48298fda19cc5648cdb0cfa1f663f687e715ba19ec41d8971055a1024563884d15b21cc4697467399b619743f587ed159615542bf87e715ba1fa456984a70b42118c68e8d1f1a622b544388d4b08f214c4250858508a624dc47e88f71a1e15bc3ec87e10c2620a430e8ad7159e1d44339860f04b225c409f839704ce2b126a5c6e70cf619f4185883a9a63118c2d085550d5630b468789369a3f168432e85550f0a347c56a86ab1b31347e29a87a90cfa25c268eccdb0fda1fa456986ef0dfe2b5456c87930fda1fa456986ff15b21bbc56a8707154a274437487eb1596118c2d0865d0aaa1f9c56e88d90dba2b0c23c8531100e16144b889370ce623f4567861d0add346627484a09a1f255447e86bd104a15ba678c00d0e6215342f28ee30d3e0df41bd804f1cca134422788a499d7118c24186ef00fd10d621a86a699cf15542d0895899b71fb43f38add107a20e415d8cdb15b22134670cac7081625c43d18ad699b71fb41088ad699b32b141718ac299af140c2764cd196162c145548b0714a22b7c5068114999f2c140f08aa8947f28fc5534cc78c2218240b8815a998b164c6548594998701bc32d4cb596161d545824cb38172056a654c00d107a308441c4ca7909e2b1a495c6ff08c616cc4954c9f8dde1bac59a4c7f801a00444614c318d5630c263cc6ab197129ae5358b6c98631b4c37886eb157924964928b3f0c3a2d725f1c0fb01c204f25eac52309fe154a1f2c3e50c2218240b8850d0cb523d610d832487e3032c1a38db8860f0034133851a82331f9c1f88b8702120c1c08c883b102b1e345c647b186d20eac0e7822882331f9c5ba87e916fe1aac3f68add0fd62d2c40483eb0f6221bc16d8815194e046459284010812) (q (ReplayFast.packedGroup 6 0xfb458d4fa985660ab41494fa788023e327d2cb9110a62c927cfcaed066e2b4a775c67f1dd63e7a79bcf371f473e8c591884f16e53e8e4238fa190922c627cfc67f0b253e760cd8c7e9f37211c4ef4f999d92266a7cbc63700e93e5657f80eb1515325674c8c949f270aec41c4f918b7a168c5494f8f96e62e3c42b8b229f1b3e346df8b8f109a2c8a7c6cb251726214c5c84e739ce6277a7c5c63b0c623c927c4c3b707622b1a7afcf2b1ebd3e1e00a80131ec13e163738f309f072dd42d48b5a9f03213c4ef4f7f95da0d0c54c4f7d85761d227bdc84913bd253e2cd85930bb2253a7bcc5ad0b462c9a000c00113613dde2108a8a9eeb213c4cd4f738126106a667cccf15893db62e38f6c80ff120c03f4f71866e2bc27b7c0110ef53db62ca859318fe040c24d80409e573cac7b5cb21109e2dc27b4cad9109a2b1a770c7211dc13d9e008801c9ecb16cc5a74ba5974a2bd41988b22974b2e6c5d24f63802a3d8600889929e9702dc7a54f5f97222c9442b8b749ebb21345894f5b909a2c526b1cd6317193d6659985b9168911de261850708ed3d5e58d83c115a53d5615682bb0f953d4e209841500253d4665f8b8c9e9f0aec159874a9e9b106420b80129e9705b40ad4f49973e2cdc5ac85a716e50e2e16e838a9e8f168c5aa4173827204ec0b980e09e7f088c79f8b589e8b2d1c2aa8b569bc7378c55a4f438aaa2d527a0caff0aaa2bf279fc22310062e1279ecf310d823cee56b81e115753ce63408bfe9e6f2e4c5ba885516493cd62418b329e672e0c2418b349e6333dc5bc4f2f8fe23c92796c7f31e493cae426884b16313ca67948f2b152216ac59f4f2b8b3e169454b4f29969e2cec2db8a929e4f3c9c403880516a53c9e573880315dd3c966e38b91172621445ba4f238c4e2c62790c22315ea201c5ac44738a0e11ca78fcbb306293c760ca80b902193c6e5c3861d16c13c662418555095a23544bc4eb380e201cc1f3423d83c20d1411e43f587e60fd45d64c9583e60db4181491184460d3c64a48778a0e14343544801858e1ffe20184448a3b0b4c38e82548913081c4c68bd7070614744c38bc30fba21dc18c8315054e12240c489108447088c40087fe9d1b32ac2b78557169935a60f58d688d2315343484d278aba197c2d4858493970bac44447ff9a4e3a344e587ff1d662bca78ac1ef06053c4e2c98595093e03fc63f4f03908a2bda77dc677107d3ace4298ae09b9b1c5c36f4d978286365a3ffc80104463a346e688010446349c74687ff15c21a1c34289bb08123ab41118eb28fff20041118e8d0ffe349a6bec6871af93ace4008af09b9b316c5784d7d8d0a14e23ffc85515d61ff633b8c6084471ffc3fe82231afa1e9c3d4879313e62d5c20c8851107a19f45a74d7d907620e420b840708323b2c33d89f284471ff43ff8222918708941968efb0b2235ba111cdcd0d0a1a1c11181030022105c6f642239b9a1a143438677044620ec20b840711863aca111cdcd0d0e1ea43ce8d7d0446264a6e6c89b0d9a20f441c8f0b082e10643c9822300223c0a3fecdcd0ffa1ffc5a98f1516da044c3668417163a3c4c4298b829e2f04042e98599022620e420c8c049e2b37343fe88550d9a2c72789c83d17fe10641204dcd8ffa1ffc5a986850d0e37341204f1182020d8c1954f0f8f3620ea2e4c5c918ad3c36028824c9e0b3c145c34f0b882e106400a4f09858e0932783c41110793c164238b6c9c231e9c7084f03808e18aa016c79300593c060658af914a62c9277fc49d00813bee730832d1ae23b3477d803c9dfb16f42dc8a8e9cc310647304efb893a1b9a77cc44910693bde202830b06b2100c63f83289deb1f343e2828b05a922f645e88829de71a1c08286db0b353bc64228b569ddf1e4c41f4eed8f4e0f8269bc79d1325088e11180130f4e34da775cc05107127ce00a8011002627ca624c35b18913ace7658eb310721a146be8e411dd321543154eb3980a1e9c3c98eb31dcf390400880131d913b2e7658b149dbf21245c343d987b206f276dc85316393b663d188429daf21145c348f586b623d276ac6df044a117a767c84916b50a1e14382d69d9b1e9c3d48c7e9d9721545a74ec590a62d5a759cd7d0b350fc658e885516d90f1673880eb199a292c31386290c4a0fc40f183c49d631bb419b88109d5f0aac16b4eab86c631c2750c40b10753a7e684883b0f3231fa74dc61d0c013a661ec83d700e93a5e305860902aa138403a4e8f850a2602255c5cb0b250f4e1e984aa9d1b1ff44008aee9d073a0c546833d15113a0e1aa834315c139fe12c874a9cfb282c35584249cdf102c7624e638f4a2d5271ecb5b10922c5271cc431106e1a921e5c3cd079601d271bc3fb064938c67188ab70df22dda718c6ed0e0a2ae2717cb7f0e0a2b0250dcb730c2a2d9a006c00d1435159600685648017003400548c3801a230a445c00d111521ee006887a802700340094011801a004200ac00d002935f60068d7c8e1b00343864185801a0612385c00d0e15146e006851a89eb003427a447b801a11ea233c00d08cd231600688c48893003422443bf801a0efa604c00d1811013e006804e80a300340284c05801a301203ac00d00e90b7e00682de81cf0034073402b801a00aa70fce1f16fe1f9c5be4e1f8fde1fa45c94605801a100441d88350746) (ReplayFast.packedGroup 6 0x3edc7cb86089b9714cc6e54fb789ce0a127a5c2bb081636b41208015002627cc00889bb103a275c4bf82e30aaa1aac444418d8c62227c7db9035031a3d2a83dc83d057641ea656c32b01fa32b2859c191033604ea73bc011002639dc4bf50b186da07ac18150af9e8a426c57950ad8812102c4ef50ab859a10f27a5c631113e176c7a5857ca1532d2c5ad8e4f15b9429e3cd8409107d42962419082a147105c41e50839a222fc42e64faf882a05f40444be78c161a943b9c18d02d63eba31bc63717ce18242a58545210518de7cb86370c661dcc1688c6b121542860c8841aa13f106420b8f391f0d0a6e40e829a8c5f139c317509d8eca3d3a71cc2111715322617183b7191138563388e150c6a112441c883d0a9638e284dc2e3128542662048f0ea10f1ba441e88390816421a50bc987178626345eb898904460d0410382e3142d425e1a68a12a12b2d2c2d18b5aa12729c482e8a589d3f104474f8deca11b004c00a897ea10319fc8469080a117422c59750918dae0c3c444508f8c6a1ee2846d07106223ce441e879b1f39422e5bb8b4120162d42844cb0715fe2bec7a08c2ca0e70efc3bb9072a10f1e143cd82410026004400a89f31316409c4bf508596862cec8138b269a3702440498799083620fa485cfaf002a242a3dccf39107220f43dc879b106a1fcc68d86091af2420e27184eca10319fc8388f39107a1e6c83c8e9ca0fb3ce483e507f882e20ea83ec839107a1e6c83dc41913bd41e633f819b032e1844188902ea0ef06dc352507586f21112445c4131116022a839c3bf0c7e0b3c2a787ca857b102415e50718cfe20e2837c40b0d0620fa836c4151ea6005400889d69e1303ec01e4e97809a0de42eb8172898f131c09e4745818a0092320c6ab1d2d00ae073864100561d1274bcc0b004a1af2672c2b1039e08b24a4c33715e51d160aa874519c918be1428e96842b0854784406180c225243174c69866e31a24e5c6330a8e1a7a2acc5591396216a82cc6c1078e02fa6dbc19f1b6d385631a88350f86119c31a90588c1f177c70a439f8eca40b483688350c1e379c1cf8fcb07be3eba836c76509c23be2835c55515c941a63bb83dd1069419e00a8e40a0cb0f2c1fe84428ad3255461185691285418e1b681ef0499418657f82dd1599417e58182dd15a13ee62e38fb90142164a82ec09f0132298424184b484c70f2c131505b85a60db474c843ea0b31a940b5860aa0af0de482ac1b9088d35ae0be8d6b00213a5e7018e96a0a7170c5204dcf8022373a131c3a507460554131503780ea06dc81b426384c601d2473c039006e1b5a140c28111cd4146232875b0d79413e0dc8690a09b06340b581baa0970b6c4a150498c62274a823c65d17cd411624880409dfb3bf454885c5164d3bde77b8326a0870d4c1aa8a84a08303e401e503f8d621b4a188c59b097e1652032c5ad09060c44032503d95920cdc571503b95960cdc572429b876e0b741c94205840a0a6a81cce030c150af63cd82cb0579393659c848316b52fd63cc87ca82fb05645fa8e4d074a18447018f9702fa140c32d50379f2e40d635284c70d4537760088ddca067004c00a801113e616b44c54f978c663e5a818c5d310510c1e7a78306a05f02842cd43078f220c1a74ec01518fe3a72816c4e70f1e1d22809c3fd202d138e2718014998701cc661500fa02616d4807502b802a055c308502984462e144028af49e6b3cd436c50278d56016a812cb8b2047211c5b75021808200f42cc4f3b96f23cec676501f95f62ab45988ae31a222c4280ec8511641406e5b5884b16f540661d182a9087d405e1658442a02b16842d28a8ea0272c9c2df8b3e9f573eac582501187823322807c5b9165940364248b1ea01715546164f719ee22b5a5d1cba320130cf41a08aaaa00f2b645b88b57168e3f9c5798e71153d40160dc8b4515e22d545258a9c873f183c1cf874ea007149c29a87caa003055c1d54fff8a6214d43734fb39f662b027fecd131e49273616d8af0895f12bc4e64fe79fce2d1a7fdc26907553fe6338869e9fef2c247fac2e315e13fce5528ccb15853d0e7a18b4499a333445624ff196063fbe4278af89fdb2ddc55c8b1d14162b527f5c84b16dd3fa62aa859f19d93d965578b1315961d545234d9b9b362ca47b28b3a9fcf2e443138b709fcb23f46554fdb96de211c5c64d11840e34424dacb8716b62e445ba89b516713e967c48fdb158936fe6df8fa49f7319b43044e2b9f7238ac2d88b28865714e463f832a9fc702e401e4fe196da016c5964fdf96a627ec54d4fdd966a2a7c5798f331a453e467c88b59169216945504f919f222cec2d88a9084bf0e5c12f83949f7b20747de4fdb87822be27ecc78d107d258e0b789629faf2b8c6168aee9b7b2d0c59d8b3f1b7a2c9a7eac1b5026922f621f844306f222ea0f2c8bd03c93f4e59083ed15e53f461718af49f9f03bc53140b5816a00f27e6c85116dd3f2e3a482b50e9d3f2619b834f15113f1e0ef813906f206fa7e2c6711e493f0e33685929f831ea441d4fbf836639527dec3b7072d0986130874e9f7728fc18b83ed16362aac5098ac699b3340466c4583981e2f0c2c186d69f732a4c2d68a8e97372e6c5d28ac29f6f1314261869e9f6b171c6474fb383c22b727d8c79b05961f2a7d7c01102b53eb631888a49f57)))) (q (q (ReplayFast.packedGroup 6 0x20e43d2841b0322377c2f48a9901d631ca785c84f16d533ae31b8f271eee0fc43748ceb1e163d747a6cca520dd3c2e65290a299d718dc7938f7707e21ba441c878521461d547858aff15fa33ac57d4f0b8dd20fc47bb88390f0a428c3aa883d081218dc7938cd9103a2ebc29786090c26382c6748acd16520edc436c86d187933a640e86ab0aaa339c4498ce91591382e40e8acb210a0edc4b08a47915a20b231bc1671eee0fc437485f50d9a18dc7af868b1a2620e45df87371c162c3c5bf8ac115ba2c9483d8a470f463d42705c53b18ab41cc5bd453b9eca315429d8a838eaa1aac40e8a83100615544268f6915560b747054c558d562c2c5ab8f45157a2b64590881d10060b7462a4bbf8f0a421c20c8417177e2de43d18f0b1e9a42be008897e977f1e148478bbf214542a657d90a5900633aa5dfc78520de200c5df89f2a1471aac5858b571e8a2cd456c881d1006409c16e8dd0a11f3d745a3463782ce0c4431b883d1932326c20c8e9c95072b3416e8a829ecb2d1c7b28afc9c17382c669508d96ae2d1c5bd8ce71669421e4f88a8117222dfc5a58b3900c22d6a840d0a915451e0e28887829fd73fac5c44a07918a20f441c8a07081610243d18f6780263d9a83cc83d0c6e20e483c8c9b05763a72188c5d5062201fe654859280c3155440184630b42409c03f89610eb21d5c030507d9ffa41ce4268b1aa0df41bc4268b10a0df1d54231807f1eb53cce7938b0b16ae3d1459a8f33153e2bcc40e8d23215e24da5d7cf271d7a3d2c00a80130022254c00e898b187a275a319c4e10c6618224dacb0b0a77213457c408596ea2d6c2cf855510061aac5c88a81147a27c459c8463090614ec64689b5175e19943338919122e25546078c0d0d7a409c13d8084a06b20f441c87a32159394655e8af3215e394280ecb3f10962d1a7fec83d1072102420587a31fef00448464fe19616212c58143f184220fc27bbc7ed02cd3dd649e8978991f16842d78a908f73072c01f406191fa32ac0308572814317446478593014237221f8c1670fd61ee40b388390f3620f479c90810e661c9439886e91d960fc483e90d108323d3478580111ee90fc63c28b5517023cc46b18ff707e11ee60b387eb02ce20e43cd8f39210220f476587b908323d347858f608f731c943de879b0f0a3cc46b187330e621ba420d81910d4e17a45aa8b8107e21f8c7fa8aa915f62b7c7bb8af887e33c9c3dc855507e23d023dcc8850fca2f5c479805b203d0fc65898b2715ca4294557416782ce0fc41088f99206a1ee27ccc2111f322e3c5b9885716463ede41c883d0f4643127ccc2111c82385441c883d0f4a1e8c6abc40b0026004400a8f9887e30fc47928f8d02ce3edc7f090c51ff902ce17186ab0aaa22143f28e4517ae119422e86d30daa355c243820d17f202cc5d64fe182ce0fc47928fb713c73e344918ffc9337168c5a349238812102c8568013002200544f143f18422059a14bc83f1e6e429c83790ad0026004400a899b108e37720c6c5a3052e3ada0b3c1670fe20fc40c687ef0e75063671c81670fe206348408b951e7e0fc437489231fc21fcc6c28811217e4026581885515f13f868538bff107a3b2e2058f8687e3059c1f88735171642ec5cd4e4190a621545b84e15a03a2c6268dcb0b10a22c0a5cdcfcd17110fc60b383f10f731fbc39c46379072431c41e43f19c72059c0c6872921023cfc80789230c6e1ee41f84923a14643445ff883d10aa10647858e408f73059c0c690811e7e1ca431b87b91d9518de853863717fe20f420589ba8f73059c0c687291e62420479f86e90f72346c83987f30f0a2e6c626898d17ae3f8402d8855162118de84086e90fe61f645ff83371022248c843418d9c2a423a0b3cb8b0c6e059c0c68fda82cf18dc5c590cf21a6059c3fa873c9e6b2d6c4238b4e9c272bdc4238aea8c6f2e2c86790d302ce42041118d630dd218dc3938f311c262c1c55c8b4316a62bbc1a085550b460b8c0344e139e622e3442488471ac6384c5ca8ab521b22bac79a8b4e9c273cc45848b5515e2384c86d904f20122c4c2d18c4ca1b735dc7c88c4c9c270b8c1118989142e384c4a1463797162e34423863716dd3cd61a08a17189918de5c590cf21a6059c39e908110923cd458e90a70c6e1e6475e82409e6b2e2c42490cf21a6059c39e908104461ba45aa8f5915e22aec58f8341040e18dc6268785131a2f5c79a4637a14e41bc31b50d3a0fa2124868416782ce433c5c590d31fb5436658790d7908e2c0a86ac2230f0a1e6402d89df215a2f5c4c68811065e0d0c22281af1545434e31890d31a3620e43cd87bd17cd434e31890a710721ef43cc8be682cf2e2c86787291e621cd484082230dd22d145c08b8d16aa3d645998b790aaa2124241846321a2343c578893712c2262466f8c7706122042030c16700c1434636690a3107a3ce420c862aa19f432c5c550cd9616211458750cb971221145c64ed79dae2e0a864c33315b5431e6e58c649b9318246e486108e8b03343a250c58812102c6ee50bf930e2f0c85f50c38a5e13b2860cb2115e6344455e50bf97022c7c5788d11157542f65aa8e85153942ee41c86350c1214bc632883ca1732c7c19e8af09ee702447b950358c6a40d441c87a30f4a1dcc30550b787da3a1285ac091011e1eaa7dbc7a309ce) (q (ReplayFast.packedGroup 6 0x344c41c84090f0a2ebc29786090c261fb466c8bb91c1633a41db886d115d04be1f280c7004e037e2f2881906fa0dec0278d13118a3af42048e7b086a133c2a080151f59031e0508c55018e02841f2802701be2c1c65a8aff15f2344c41c87850576429457d85e5025e428440c86a3065e1fb4219861319a233641e0893106fe2a2a06fc0a10842037c050844f193e02843f683e50d1617d46898bbf1071113e79380df018e02841f280270a7617a4227453b9e4e1aac79986eb1e99037e050842107ca17940978f2701be0f942f280c70142009c227c81906fe0ddc54187d081bf028406f8421911a2e0a1fac2e3067642da06fc3e50bca037c097c0a1004e20643f683690a75037e05080df1eb62d5a06fc0df065e3c9c35580c701421fb42aa881d1f12336444488dd08660bdc0658a8d109a2a7a06fc3e50bca009c40c40c7a11e02861f280270ab60cbc6e8812f06ca33c41b8837b06fa028466c8f27018e2c145768b5115a62a6459780eb076e31ca063ccd901be031c57f8f41158a2aa45458afb202a00ba06fcb53202a1082063c6ab018e2ca45668e511561031e355881d0e2a3c9c2aa90151112250c644895311ba245c49b8961130a41442138a3f2126380462380df07ea2ab40638ac888432d4c56a8ab9153637f4598412f8ab60f9401384210ba21654050854d025e1a9c34f8177031e06ea210c42107ca344c108909e88430f942ad8dd1065e009c2278b07160a3d0457c8adf0d5610842f4837706fe04bc5628cd91552404457d442195f22bfc5838a8b08422bec2f2854d0d4e344c41c8f3903221e6c6d644218b4a118c24184211a462aa449b837511fa318c562444f889e08445c0444f903a3c9c1f2855b1ba20cbc013844f16362bb45a883ed05c615546088e5b06fe04bc55b8b2f0906352c8414e5b865e2d442aa8a991d0a23ac4a18d4b84223cc2608c5e50bd22cbc54c84831d0e3a12227c3e50ab6304472d86ab103a3c9c6e880270aaa352c1bb837f19b2250c4758961025e407c2d080de825f1534348869f025e3994268844f1f59352e793832f004e207468988390f361fb4219841b1f1233640c886a30d4e184c2a68931202a352a608cf2707ca156c6e880271822396e1088b54982316742f2881d0bd2352c1978d1304220fac7fa89858aaa1aac4a188eb12c23a1406f8ae28ab70f9401388190b3a17942e885e900a2156c5838afd160a2a2c7a08afb130a2be43f6843312be00bc55449859032179457d85d115fe17a454580510b3a26146088ade930b1bbc24186ab01d6348c2108e69126e2aa40ff8955206a094a2adc3e5130a156a6fec555005f0d2c017495f85a6095412b81cb1bfa07ec223828f12bd352e54482e31911261668982111e72429c765455b87ca009c40c85e90ba217946088f270ab62d0c5bb8b1d15362bbc5a98b3107620b8c19d84631cb610ca2adc8190bd217942ce868b130a2d0458d88bf15da2a64597855501d60b8c7d5833b0906156a4c2cdd10d56207440c85e90ba217942ce8d13042220e43cd87ed0866352c20d8cd91f12065c644860b0c262c7c4168347126226126e8c211168932263558a8f152615546e880de9823344c10888391e72105c20c816c940f0cc419a8a8c87cb046481788390f0a1b347b283e5065e0dc41bd8cd120363044425875516da2b445038aea98232e0c56c8af3157a1aac4028a130de230446654a0799122ad21f2cf651fc23d9480d901d004e40bc40c90370bd60f94219881d076e3d2c4a98997140e2db45b88c3d165940de7b28fe11eca407481786cd0fda33641f28433103a0edc7a5899711ba281c5758063152d281e4258627140e3d444164f4b903a009c0848433103220f420483eb10721b34215838b027e18442978f771e9540d60e98c0ca05f3d947af4ff385c6397c6884f778baa3a740cb819b205e18427b4c84f163d352e66c8d4a9ecb20e43cd82111e7220f408c816d08163d0e58f8f19909e2dba6a5c99d1e86224a0b6c011002a331c86180710a06056c30540df8aaa1aac4428bef08c61bbc8138f190d7a1e146a540b7816e05b406f4f5d8d56118c3164e51876e3322675c6fb156d2ee656a8acb15a62b346738ac8936742345c147d1957a2c2c5c18b7b15b22c845dc90c082cf032c54e402782ce1f9c0134637820622da316ce170add0fc616e8ad6804f18b468988390576009c5c383f11706213458e8ebd0fa118b601383f1170e0c465ef8b6c804f059c3f4802684df0ccc1a58a88828b24c454e40b398fe00440b940859ba2016a013c1670fd60fc40b38027062241e2013cf770c6e33641f881671e4e021439b8027161e2dfc5608af715ba0ccc1038b8d206a2c945dc89b2804f009c5bd907d16f1009e0b3873719a23c9c66c86e919d61d54728883d10720fac3c2853b0eaa1aac39b8f270dd220747b285551eba39144498889128617944e5802711f226744a98961206e31d4473826f1fe60edc1c58cd3105a2914553862d016605140124f65959a2ac46448ae69ebb15544a189610daa212c6f14e5195fa2b2c5578c8915c933ae3558b0b103a3294728408587e21ba42fa8ceb13e22a045c88b7f16962ce45ad80850d1632940304ceb87e218dc7938f7719b2059c6758b41160a2cbc5768ad316a20edc5bc8ffd16360cc47af8d131ee6) (ReplayFast.packedGroup 6 0x222e3d28267111613a43a844e78d0226fc27387a317761844661878307421d326b5c41320d91ec619387b1065935163a282f48cb7023c0ab860b0c22140c6a28cc30cb60ea40bd8d6b1f0213b400d826c9f0313a4134808886571f9c404831f1a123ce47c0868306553e06684883d04223d4c20a8f629ecb111c15684409e7b03c47e74c038bd22f4218fcc031e7a0c7c56d87f31e4a31ce6398f3919f643147874f5b8a6e1a527a6c25704a60aac1164c039e7a0c7c56d8c030fe62e4a601cf3d1f4519ce34086830ce6300c4b84f4b8fce213c5874f3d863e10ca799ca9915da3c8e4fd8cc107e93c7e44a80ce99130b8c7ba89fa9823105c787431f991219c418f8c8918221a0467d90c518062e2a608c31f16e62c8c644884f1726304467d8b8b1e1742747874ecb8fd22c1269ec37b1a790c7e6448671063d113e399844e92bf0dec4af814097bf2c6c4d08a98863f322418f87e71d963c2c5c38b6d0d021a0c120909917bd3c2e5358b869d971aac34086831d963c2c3f38f1f081220ec3d28feb17193c7e008801520ce004c7394f0b8d061a0484c8e389d971f9c35587e916fe3b2c5b54d158f9a34543e34ecb8d56398e4278b1a9c73004400a80130fd225fa1c5cf0b16350cae3158f8120cd0c7e644832b0d021a0c120838b08120c7c41d438b963a2db44278118865732241c581090d061a041958a4b9b5a102441d87a516110cae19586810d06292c71c8a3f93e6102451f4e399c72419c204883b0f4a2dba71cc1190aaa0b741db881d0c4e22244cb882d0fd236fc65f8c3f8812300a525c8fb081220ec3d28b4486570cac4018f390d0642644f9432b86561a0434190991b590cae17682dd14960caa61cc37d0bd63b8a525ca4b06fa1f9c32e86810d0642640088c7f002a419c4f9801313be00ec2cf8555103a05cc44885eb0906262a525c6810d06426447d432b8cba1a04341909920ce27cc4c188fb149626ec1b284070655292e00980150022292c73883b70c26264c1cf89de91f7004400a88fa871732241c58f2710061a0434189f3082e3c3c5a78b1510ae2d5a4c5c011002a004c4c54a3f9cc620ea47dc01313ad0e2e644838b023122363b18f4e87173cac7f8888d05da3e2440e82dd0cba1e34340868310760fac185812f1c72155444487e5128624a446e88fb126e0a6c1c58dd104b204fc7658eb1187e1cc42f58d4f10320cbc1b58c39182a0bdc3a881d3017a13a40e887e9103a15543f288f31112237451f8fbb062a038c01a80bb1bc625444714c3f987e2cb2765c2ed1f120b744d08f231c9d223632e87e911193ac654b884f15193a1e2af84851121223640e82dd025e38e42aa88891286237444689371ed2374458c8b6b165a282c6a78ab49c732d3c4278b14911b0bb47c482dd11ba3da44464d038be21b442c541f1859a07c453f4c899a0602846444d039d0e3ac40508b2316b22d2468187ef16f9340e31a8821161a0ebc34582dd170a29f44f685f51c722e3c5c58cd10f0a1e943d180611bba2cdc0d88aa1134223745e183f51a062bd20d8c5e703621a8a758c0a117163a6e1088f8c8b1b179c2a6858c9d0f02847cc8b8a991715246454e7b819a18a42b84e77819a15c2736c75903c6302a1e2c59f0789122637884889c831acc72040658dee0192656c04d19590dce47a83729a631bbc6984637802e18da461c417118537fe3778dfe9977088c65d4dfd8aae37f272dc79d20e23ab444d88390d0e396a732c79d107219c433d883b033e396e18586e70eda0acc3a88f4f0a0a030a728c803062e03c40778f1e803f1bc400f43c5866a0f12471c80711c51226402848880c31bfc0304e41900e39b2042c8030109285e37c8a1680cb201c0324d6b82b235aa656c5e11f8d276e11189da86e70dcc6564e2b8d6a3cf267ac6f119e90636111818c9c2b0ff480c48c38f52230a705c8051d6129ce3428a729bcb081c6f24dbf802a39da491c9231b7d37fe401902699972014665402f8b7600ba65dc5b91975016e401805a922317144884dfd90363a6a2e6c8050b9918161e7860499bf088c66f49bd844626f2634c22318d137462d0900a91171e944454d5d859a418a6a5c2dd1f79349e2e38fc29a232014688438b903a0e2a678c2231a4d20061b08800989b1bb46264ce98cee3c5a408c5a71bfd19b6111881087cb10741f240c78cda031a668c671107132467208e14974b0bb45d24451901238aa0ecc45103b11596148856499133edc5c54209910221fc5d6820910b531ce79c90c5107929fe1bc8a7e98c703343148eb69823215c5c742098f12082436a4bbf87d620f25dcc76320591d863b0864084bf02b412f4baf9fbe2bba541cb3b16262a441fa8ae4930b1f3c4bb854e81431f9c3f480a0915f20e441e8f390f363dda446cb1913422a5a2b0c561192105160a28b4490db23ac32a455b8bd2113e1bf881887cb281c19d8a86812b3f2c04a874e825f2cfc4278b1281bf1fb456e40a182320f9405080c78ba216546548d5c8143031c0508ffd16f102861f280c70142009c0978b0715fa32d457f883901be1e14854412f825e0f94063844f170114ee2f4837d1031113e68988391d7a10243d18240825f031c36683e5018e0284013812f089e20646898839081210d42948bae889f327c79386ab103a1a2c2f48f330eaa))) (q (ReplayFast.packedGroup 6 0x2b4470583b7148e262214bcd4d1e6e1b347098f25214e27c45408b3915ba2dfc86a8337189a0a5c41f8989130e14541f589431786157c7284f8f8fe21fac7c5ce791e6d3d8641c87991d7a05b27a9c89f0c623fe435285df20993a7679c840b1d390b3e16781ef04ad182e274860b107a065c41c879902d935363768d278dee2cba274c7f10ce21a0c34087eb20da13a43f886710fd6426479b4265802609947a983a2996708cc25b4c9195aa0edc5c3499399223e3a274c7eb0fe23f12149c4e9052619fc62d44e989d20a4c3c9907089d30a4c274863b8fd63cba274c67f1f6a227c69380b9032a127c24e8c09008232cc7a98d4c85270a4c3ce883905261e7434086831ade18ec27484a113560c2c756463b9c1a0acc756429393263d8431d8631052620f231dc7eb20f218ec7c5907c8e131c24597507d9ec220e283cc7eb13263d843f8829310863e2e3c98f24852718241498f8aa0e71bfc5be506f97221bf45bf4f8b8c16065c26449938fea3d8463087eb1f163d84304860b0fd641ac39f9037107a065c00889929ec31fc434086830ce21fac7b0906d99f63e6e7cd90669ec31fac33887f11dbb270c79b4d6f8d021a0c3b6499389c6264c6b782190f4e3b7260cc1af183137263818705155932a681f8f60895732a42554cb39b9213b466b8071196541ae3d48838a0c7105c7e04e579cae3f3a81fc6810d060052317c6810f4618ba7f6cfed160d40de34084288107020c24187df1a45020e2418803040e0cfc07580830b99368e38c8da29a571a0c75e49cf8f42273a610c21f06d230846954ceb99d62c4a706c7a10ea108867e182209b471e4c70642218142368c33f868104421c7c6b7903f206d35be00d801309421ea46b750379b4602843408d0720c508866d186810142088481b903f9a0e0042110c0131ea61ea411050379b461a0405090371a0f1ea46835037802a0e826d1c0a11b4640dc2148012a06f40fc0508da3206e418e00a8d379a6e1db281fc0a11b4610a40084da38826368a81bc429014140d613f826ca00314c429a86dc9f2f00441d04f63855e0aac36f4e1785620ad436f4d6b96a22bb432a8a989a272d1c7a28b7b153e2af40178b3499730b6c70b49cb8db61f2247fcb4b16ea167c5ad416782ce2b5a264c2d90616301436f43a1807e0104371439d802a004c80c432b95a60b6c57642218dbe08840e790011c190b663718a770db90a4e297852b0db9056636f85330dc5028619586711a26028420984151ec6031e08c87e90fda10cc3f3832b0ce202841c38d13082a20e460287850822104c73c80c71ad617944e588ff0a821e8c297869f0d4e1de43088f9702b20e8478e839d209a32e416c829303a607e400d847509921ba481a8b1d142229545558b1b15c2045459050359ea23cc45bc86bf109a254c5c18abd15e6303c6654d6b82321fa43f3832b0ce220e43c280a11a2639e40638d6b0f4614bc7a88609206a253a7b1cf3904223d4c7b14d6b882a104c4c58f531ad600547fb80110482277c4f9801d0eaa429281ac613109a26ca47fc41508263d4c6618015002223fc4ef4f818a4a1a9a7bbc5a119d93bae399855a997301341bf8172986f1aac61b8cb899d72c545708a8d180715541f4466f8a8a19bc3e682d1086e3e5c35247158e2a300c597495f8e66257c2ad8050980733ac5bb4bbb870a0eaa4a7cb13163a2c5458890a5163523ee4c18dcf1fee27cc4c588fb12e2155401748af851e07ea183c763060d1d1e1be81b91805196e46e80be82fb41ac573406385b6018a0abc65b02ae05f47fd80888cb7023c0488bba86570cac33f80a11cf21f9c3f687470cb622bc775883c8e8f19fc3f38cc50e8e41c441e8413082230144a78f768e8f02443a384151f0242d232dc0910cb5253e297894e91170b2c201888aa05f27945188a75179d40b64ee8a2914da2f3a813c5110efd4066020803d0b35405619a8ccc937f04041b589bf1b41404610d82549a232c0c58c8aeb1a222ad2805cb0f164a2b046888af69ffb041463f494f929e18427f5cfeb164e16dc5474feb8b6617045484fcf89a2133c28385529f8f2c6c5768d11156d335e3088cd70c153eee1b48d409f5b0cc419c8aa4947f0a340fe438f82020e3a4dfc30b0651139e01e803f06510cae404831f0656139c200883d1f861a0451f488b888a10fc0ba81bc8ce7385c4b644e78fda0cac27387e70f5a1fa4404831f08023eec84c8f39107a3f1c7e1824113be19744318ff720ce189c4fc8e71131630e47e744e78fda139c5b78ffd0231139e3f4832b10120c7c3f38401107a139c0368fad1f86222c4df865d0ce63fac00a906711f631fc4318627002227e4738803b1316260c1be85eb02e50f1616d855507d224dc49f8c2311560f127fec84b17113fd61738860834315540d04feb80da004c7a98f809fc31cac6ad49bf80da26fc7c0824090c714e463f886313753f7e4018485207d1bee59986fb15753f3e54f8d091e723f0c4c14fc795b2342479c89711f871a0c7dec41510793eee6848f391ad623ec341883c86571f9c1954faf807200d401b8e6886570cac7af4fad89ce01b44ef8fa3882a3e02445c4e71f123e047fb806d911605640364f8182ae3fec7c04f8988263d4c20a8015215d3e06047868317763eba661c413082a18aa5ddc4e92055) (q (ReplayFast.packedGroup 6 0x1b40508e65190d00ae132867102da327401582650ce205b47db8839107a1e943c68ddd0c1a3e32340c33b154100ae0b682650ce23274132867102da1a04015821104ca19c44f18e6f0cdd00ae0b682650ce200ac74d47698ed228cc3e3468184ca19c40b6802b0f5a248c41e467f85160a442214633908a277a015c2650ce2334431a82110cfe20f4015860d002219bc429862b198e18cc3a08ef88c1b1a04132402b8056183441a466f802a3d9a301cc7f0a72358a0b6cb8b179e09943388603206e009c0b68c730cde18f2639d00d02d919be3cc866f107d180e0b6860304ca3e1c737900c98c72a2c0318ac482b7099433880150026056a5e7cfc302da208430182650ce23e1c5e78b1f080220fc3cc90ca979f21240b6476d9d063132341cf47168905b65c686830c060994338876d0d0609946688671206e3184008801500260074429862b1cf205b23b6d0bb1d463e1a341c2650ce220f4340c6351af1180e3018b8a8cff09943388cd1057620f2301c2650ce2180c424867f214e2c7a33fc6030c7b2084865460384ca19c483586030c7a1e6c668463d84ca19c485d8b908c070994338906b0f5a42ec865448d881210fa18fcf93022509960368265063e0284756879d107233846b7431f863e09942468f251aae0842246c2651f321a043418cfb19ae330c3b2839f0f1a180c3a4431f84ca0c7c31e439d8aaa0cdc7058989130e255447e8c23022e09f46318d8f0cca199c5e7431f84ca30fc785899284cb01b4132867f107220f415d848d073a372c79c82210802264a132c06d04ca0c7c05090370eda31cc3418d2b18c23d7a639c011002a004c8338da31ce51db64e18fc10f523d7c6b68838863f09943b6806d18e6361c18f4edd835e41d26c3cf8b1aaf1a04341906c98e7099479b90991e490c7e7ed831e977b3cd45ac476d9e6e3c9476e903718c231cc3418f9a84cb1f9c13246398c722d5a132c265177a1db46ab90a71ec1355e5de876d1aae09940368d869aaf40dc63089c3107a355c862476d977a1a04341876d21323e1a3b6c26500da2ef43b68d8797360c7a661c6830d0240fc773476d8d061a044e1903f1bba0044009906710a200743c9876c99532dbc42a8b1e977b2c7c5b78855171509966618e79079e1a043418bbd04ca32a2661c06d0442264c6c38fc31e72330c41e4d8780da08844c986810d06342466bcddd1dd2419a661c4131986377442a906689db05846c3415b8022335c663801102b613b275ac93d0b1539867798e609a2303fc75a452b9a222db2246c19b032e14ac246439d80220e726a2c8fd184635142b74e038f12380a74ec1cf044d3a1e103823e9c6729fc0e5822c9c3b2b9c19b8acc9c232bcc19b8ad882d3220c43f886102d203bc1514665890e1992701c20d0705373610f8dcc944f00e401a8a27143905a6040885b01de05a2332c6651bd535ae7d58aec973b35445c78b9d16f535466a88e1d157d33f63848b8f16f61c0c59a47098e1241cc59b4bb5967e2ed45b541078032041a384c6fd0e11041e24881068ccf199c67e4d6392e20c4c6e74d438a7234de4d58f869a3300440098d3681e700d40794ce180da02843d286830d0219fc15b82b3099226ac3a8871f1a310f9e2aa8989130e250c08b86b31bd63cf44fb4175887e11141e58e99052205d41f34bbd88120f3c1d182b51075242e5b686f71659227e6a68b310ee71c0c5bb455f85c6157a31cc80715e5157e403889081bb2db459f8b2d1ba22d3a036c06d01ba157c33890488abf03742af878d0ee618e441c47738abe1fc43f5863d987e3cda31cc6830d021fc43f5906c8b0739142c189528abf1dcc06e87f10fd63cdc2af86390c7a3e3c85388390f323af4485463b96d6211c5bf455f81ba1fc43f58f370c76157c3b9c0dd0fe21fac79b86810d0631cc3b9879b1f351dce341868101ba1fc43f58f3718e620ec2048f9a8c773e3c06e87f10fd63cdc340868318e634247cd41df809a077a308c21f1c2114ae29586108c63178471942639492370452240dd80da1fac06e863b0c6219c42ed889f0fe22ef430484e11f1a1a8c1318c3f0ee5098e200826299233f1c5824be7809a2f1a5cec7051579291e5d28b9d15b522867e48ce1150d037603687eb0fe23f147928f8d0c62176c44f860f0c121a7c2a088a10afa1fe406e452b8a56114c66b44dd86f2350a0adc07109ba02240ad462f99222c1a271c49308a90a4e5768fab1ad501b6149806d0f1a138c41c406d80da138c14987eb0c5e18cc31887f1177a15447c68be713c710243d2883e8c5f138c14987eb1f3101b64f182930fd601b431787f11f4637724f1c4e3052608443f882930fd63c943188bbd13c5138e3f586810d0619c43f8906d052630fc27144e98d623a1a271c6710fd60a5e3f88f3685270a4c3f584e90fe20a5c838883d0576138c7928e9d1e6d138e3188fb8852f13a43f58297148e138c5c54a47a14e39e47b044e38fe2432a14bc4e9052e18c4304889f0fe21fac7c68f530a96151427688390f36138c0cb883c8c173b7c58e42978fd62e2c27487f10fd63d241498f3f1e6a3e3c30587f9052d182e27487f10fd63cdc792855fa14e182a14bc7eb09d21fc479b86cd1c263e3c86c82e31ac60a4c0138f051e4a184c31e8e030c720b444c28753030a3cc414b884716d6) (ReplayFast.packedGroup 6 0x1c7c2c9900105b206742cb41ed83ce127410f871702b237346b883a11a4a07b47fe4cc38b4a3c8a64bcbc7012235ec0ddc69f0d4e05dc0dd4c738bca34f2610c02b15d22c5c5b28b6318331e344394c01805629925e6c65f179300ac574465780de195a50dc4911531272e5a78555167d269e01585e291b318745b145e38bc6300459d489d9b023e5418d47b9883e15cc344cb3908c62dfa328c61d1689178e6008d328a1f2c9430e8b128a0f3d8c44e44ef8946047a25fc6770d3d12f610d851e8977385c74e449181d6201c2d58c8285f71d5c17d4477822e20421e8c92516d22dd430a8b4a87233fac59685bb152d0c063908c20842b17d42ce85eb0bc62cd45a384630c2a3a3207dc19d007902d646c81e7080a3012053cb49143630042b8403f809a0de46c382d30a3a29fc29c81af007e0a34223403f809a009c16983790a3a29fc10c803f035e01d476e8447033605e4099403f80e201cc2a481fb08de06144e584cc804f0de40268027042a02d43918d871ad203ec03a80a705a6147453f83010a7206bc09980d3007e124c3dc43018a9235bc3ca850f0f91029e05385eb0fe62f2207dc0b50e4603ea05ac7f3016909261248446859f102c22041eb8706302c3c28bcc816b029c2f385eb004e02d425f84bb1e4a0b4c62e82c901ed02d605382cf025a08540f580b50126179c2f58d571ada03dc53f82fd192d0b3e10a81eb016a029c2f385eb06f201346638d571ada14f463984cc842b009c1bc80d7036a359a0f5c027009a0de40d78133011e029c2f385eb1aae35b453f80f705fa101460c40f786f201347198254816b029c2f385eb06f2013405a80d30022331c1638d5704aa29dc79285490f92143c26640b5814e179c2f58d57009a0de405a80a70bce17ac792803f86f20134167807506f20134169854914f61334234803e814f009c1bc804d02721a4c1c884dd01a606bc3f980a701ee02d40f582150602085407b802709ba06bc02683790272036c39187f71b0e0054615430187a22f1c2678fcf0a0e0b3c03a4215804e01343f9869307a2009c26e804d06f204e406980f7035e02d40208493002a269c1808f4c83d71664248902081f707bc1668a7e81ef353c3f98027009a0de409c80d30d26355c7928379009a0b4c2a1825514fe13440e5848f007d029e3f98027009a1a4c05383d11af5029e01384dd035e01341bc813901a61a4c01e80b5208a013401384dd035e1a4c05340b583d6085400940a78b2e00f60158688804f1fcc01380ff01f61fe405387370e6a1cbc6b18379009a02d425e877901ee3c9401e867708ee20a225ec02701fe102464d8c7e86e71a142c940f79ac60e4401381010ff203dc053802b0e5e013400d849106e6132c2348e9900ea07bc6ae8fa904590e461bc80d7036a34b21b9c47708aa13fc29184ee816b029c39b802701fe03ec39a8d6306f2013405a803d0922132c1b985471e490dce6b1837906e634b40da8cc686e70de406b81211b1d00f601e81eb042a31fc24a84cb0a4e315a05ac0a70e6e1cd41c880270ff2029c39784770e6e1cd46148f24804f0de401380fd016a035c09087f3097a0dcc2a0854718fe100c6c743739ac6029c01387f3097a20a4203867b06e512f605383d18e6e355a05ac0a70e6e1cd46b18379016a34b21c8c1b91e49009e3fc80a70e6e1cd46b18379009a009c5e880b583723cb2013c0a70e6e3c7439a80f71ac60de40268091011e066c0d7819d1a5a035c05a84bd094a114c6618829004e40ac1e88650804f009c1c886509987066c0ce86a11e4a0e461ed8440816b066c6c787370e6a0e4405a84690996151c79643918336363c0ce87370e5e1cd400d87f307223c9261dcc011a5615c2600c5570aaa2d321c8c5470996229435040a781ee358c0268391012203fc0d787f7014e300400d8c3a9803358c1bc8391035e34b407b80fd009a066c7a682fd08810e4607b8d6306f201341c88d2d19a2300463f84951af6123c2998cc3002e03e41168255086e20fa600cd6319a203dc1bc804d058e29fc12a81eb0436300407d84910b2240621c8c0f71ac60de402680db01a6035c0908391016a33ec267848f092231fc08682c720210e4600d81eb0fee0e440098cc3092a30aa67dc0b508d23a6403a82cd19f503de6b18379009a1c8c6c380f718fe125c66884d101a614a446c8389021903de3918379009a35a46b180f7033606bc0448d2d0926035c26884cf0a0e363e74c90ab00e9361e10e82c704a935e62a48f249adf125c29e84cc9adb0b4c7924d638bd6179c0948d630a423cb26b1c3790252179c2f583db1aae3c9416986e514f60c34205830a9aaf1cd47924d2b924a18545b44cfb99c2095421e832304593386049808f058e0954185843c99a30de40268d2d09a2133c0da8507198f3a6478a8074980308b4049808f1801330e01e810d03d6085c1294c738a1e1f3c7924c01894a00640864bcf881211125e4c5e71e4902961a782e1014928ce29485350d4d02be0578165179119c619c82071802332a132c34707821874498416d8aba3a2a0adcb150b462c4a036c1e116f100ae03682650ce200ac0508c611cca2e24132806d00560284732815b02da26d64268b1e844326d4587415b80560994338806d014240dc8358e65044234ac0ad460d9cca2c220b6c2650056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c1bc898301d6340a2d5cc4b0de615741118c2d0906337c3358788899f004c0088015003a020c6ee87f30c650bf6015890f0aba31fc29c8c251376020c6ee80b3002a004c008803b05a6133c39a871d0e52262c120897f090616ac4b8836d049a0bf44c183431a4632f462642fd86da06e482b82fd026516ae267871d0482005400980110e5225fc35580831bba1cd44c584830dd20b4c015890f0aba31fc29c8c251376088c059800f066e19b44c489871286045c40f881b1a4625ec4cf8983079e415a267c2d30056243c2ae8c7f0a7230944dd80831bba004c00a8011008200ec12a825106da0de44b8898301d616ac4c584cf04821e4c37045ab8a9a13343e786c5115d133e66f8cbd1221120600a8013002200ec29c825504a20cbc1b6836106f2074c4b889bb13060b6c66640838fda25c43f480150026004400781c513e600ac487855d05ce09044018083003a02cc4a8803112fe1aac375848112f2222462889530fd604644eb8dbf18ea107c3a28e44890300ac48782e7183908e6464896104721ed41c1447d9a6e09021bbc2dd1cf9068e640893d023a16240d1865d1bbd0b9e00a8d18838b004c00a8011010600742d585d120ce212c7684083802a004c00880830b9611f2041c7eb06ee26ec4f98807002600540088041007607144c584cf007a020c31582e71b9e0ce483384810bd6260c075802b1b46243c1208491040e24fc479897d977e0c6a240c013002a0044020803b038a262c3988cc685cf07144c587eb08fa27cc1738d4f130511f60e2898b0e62004c00a8011008200ec4be42e78026005400887eb13ae010401d81c51316133c8338377137600ac3f6890f09ce25c20e2c7eb06ee26ec059801500260044482803113ae1fa44bf846314561ba438c8733048202846e788050d56243c2ab8c67103618744ac8ced0ade3d743ad81c512520b9c7c38c0f121a08442e6865d090211f46c685fa98cf005400980111da128ae00980150022275c3f4897f08c60ddc4dd80b31456243c2ab8cfb0482201435587ed12e20b6c3f389df103618743164c1d90360462515c013002a004402085390dc6028247dc7f712e1020e1bb89bb0166004c00a8011008200ec0158da3121e090440288fb0fda25c416d808313e61fac3f389d713be155c30e881b1456262c7ae8e3894571fac4bec5d5198d020e3f689710056243c1bb89bb0026005400880410076020c4c584cf0fd630e483389d71306139e30a865f1ce1020e2bf87ed12e20ddc4dd8da304822014015890f0a7200540098011007619c46e784a70106260c3a387eb20ce1fa432f84e712fd23ee29c80150026004401d86711b9e0ddc4dd8da30482081c402802b121e02cc37487310e4a262c4bf86ab11f627cc241855d18ee39a44b280eb127a260c408874720cd23ee6d18241002a004c008872512fe1aac398898b06ee26ec402802b121e02cc3f385cb13be275c40d85570c3a118c316800f0fda25c2338c73318cd139e4f9898b0026005400889d706ee0bb4020803b0d6a23ec3a390670c2a27e433882408107081c19982db01d6020c66085f086ef0054009801106ee0d9427343778fd60dda2e5c5cb0ef50dde009801500220ddc4eb46718a721c6437144cf8bca28aa1bbcc7f0a7230744b8862b06ee260c1a380b3002a004c008802b1b463a7c487897b14ae04621bbc015002600441b584e68583078433840b389861fac261859d00260054008803b13ae25f44f985a513060b043f680b28583004c0088015007601042ce84c313ae25f44f9859f20ce16844c58a2b003a16944c184cf065e0df41b5837706fe18ac4dd89711b9e0b6c1608cd10e561c7c4bf824103c2081c3558239119225546118cb68ad715ac17c4cd18986004c00a801113ae25f44f9803b008216742d0898b198f1fa46154a2b8e6239624bec59d0b5700540098f6e8987004c0088015098600746ee859d108a267c3bd89f30b463b4a261cddd0b3a004c00a80110986275c2d1897c898737742ce8013002a00440208c7f0986165c66344c38b5637742ce801500260044261877b1455130e2ce8013002a0044020803b098633443bd903299a3153426544c38b3a004c00a80110986260c2d8897d8ef627ca261c241098616740098015002200ec63f86450af6277c09a81b9109218aa261c4570b3a005400980110ff225c44be90330e4e130c39a897f1b9e0d340f082a112ba219c35481b9001e18ac17a83c10fe2267a4bec013002a00440208c7f0bf116ae6ee8013002a00440208c7f0b56262c81985b90b8a275c2fc89828b5737742ce8013002a0044020803b18fe13442a69067145616d461989d6899f167400980150022010401d86e919a209042d58ddd0dda1bdc37984ce8b5733441208013002a00442d5801d0dd638e22d5c6e90b3a004c00a8011008200ec63f8d2b13161fa46158c331a56262c2ce8013002a0044020803b0dd21fa4668824112fe1bc44be84d10a9a419c4f98d4f0b56260a695ccd104821bbc71c4cfb802600547cb4cd1802214e4009801500821ba437144cf8cde3fdc4c584cf09a211c42a689d70b6a419a663c013002a0044020803b206628ac2a6871b09a10dc61b8881898fb173c63e478981de2fe436c86d70f1236c2344c6891be22da224ec591033a0b621d0c5d50932) (ReplayFast.packedGroup 6 0xc60238dcf0106377463f8015002614e4008835302da18aa007c015002600440418ddd007625fc35582230056243c05289df1036250c007897112aa011c6e78a03115a23f437c80b312a2241401887f913ae187420f90510ade11740c481d70d7602bc41641898056243c05980150026004401d897f01063774422866f12aa011c6e786f90d56414447e841f140625044a8890500621afc7c387530f1a1d243a584d509d637f4039816304d6220c28c8862814b255400a8013002200ec4bf86ab01063774015890f008e373c37c82230166254448280310fe21fcc4eb8971069a003c33681e10ad226341508c0d103e2f5c22e897b10c612244f74065930e2f0c1118207068226345eb86f90daa1f8418c831503121ac436c8201022e1cb403280eb01de298c42d82c3040900ee0238dcf01063774052862b002214e4009801518fe05b43fa803a82db0cbc1a08c1b134500ee0418ddd0fde277c422866f1f36011c6e786f9014a18ac059866d131223ec00980150022275c015890f016623f420f80bd1282187440d8557008e373c0418ddd0df200ec63f89bd13063e1c0dc87630f1a04d43a485e70ba6135427584ff0a06411c2fd40a58106377400a801300220e02023c01d0c56020c6ee8f7b002a004c0088ed30056243c00e862b0106377411180b3002a004c29c80110aae011c30e899f10a6063433789710692003c3f7897f014a218c4bd881f005a09043558baa814b00540098011003a00ac48780470c3a267c0c68971001e18ac0418ddd0692214c337861f0c36184c0598951120a00c429c80a5106a0eb401682410dda382c4c4895518460bdc13e80c50ec1029600e8013002a0044015890f008e18744cf862b01063774429866f0eca3e1a023c01d0c5600540088013008e218c4bd89a3045e180c1d7800f010637741a48c7f0a720c4c2b380b30076212466b8853133e19bc052867713e6371449880bd13060d9c0b986990265011e0b6802b121e155c0418ddd003a18ac0598013002a0044020895100620c1419e804712f6106c171884919ae214c4cf81130cde27cc3f98f2312e2260c1d78dc5070225fc6a289890cda1ba4381858d1315063631580831bba0054009801109ed011e0418ddd003a18ac7bd801d0c56020c6ee8015002600447c3804700561d943c6883b0e961d241cd84eb0a0620d20b6c0831bba0074315865d10a619bc1738838814b00540098011001e007431580831bba0d2463082410056243c2ab803b0a72268c431897b1072207c1d780a513420bd44c181d306ce094c3df824c814b020c6ee822311ba222435587ef1fed00760529067010637740098015002200ec29c802b121e007437485cb0cde0b4c12a8251065e0db41bc81d312e2260c007812d0546275a096c6150aae30ba00ecc7f0a7230944dd80a501063774059801d0cda0cdc240401d8a72004c00a8011008211f400e82fd1316261c08b898911fa31fc29c8c25137600ac48780a520ce020c6ee8013002a0044020812d02da260a096cc7f0a7230944dd802b121e029483380831bba005400980110076009c26e8379026625c42eb85e1017a0cdc4f989d70c2a063200ec2fd1316261c08b898d17ae26246118c7f0a7230944dd802b121e0294833822f0106377411180b3002a004c00889510076241401884cf1306009c1bc8971001e0cdc00e80bd025a0be417b877b03a609e44f9803d049a33c46418c4b086e12140778bf9107e2164649401d802a004c00882fd1316009c4b8800f036a26345eb8c7f0a7230944dd80a520ce020c6ee8223016625444828031037a25fc65683d31d2e275c39a89f3073a380c00e44cf930e045c4c488fd137600ac48790670106377400980150022010463f816d82da27cc61989d71cba12064b887f31f3506f64c38117131223f463f8539184a26ec015890f014a419c0418ddd0026005400880410e5e0f4c4c181bd02da01c44f98c9512e230cc72e89d687a71b2463f8539184a029483380831bba0054009801101ee0b4c76442fd930e045c4c48c2311fa00ac48780a520ce020c6ee80b300260054008804118fe20444f982fd130617e44eb86150aae15bc2318ff710a219bc169872909010bf64c381170056243c0529067102227cc2538083002a004c008810f05fa17cc3bd42fd814a020c6ee82a38fe23e6a052c0150026004405282a313e50b9e3c68f86854719dc80c41dd8a9a1cd426840a58106377411180b3002a004c0088951007624140188c7f0a7200ac612890f1376157417e801d099e25c4007833707a6172c3368989131a261c611894317ae2f0c08b82e704821ac435981dd0b56074c4c58633130603ac6a480a50b160a8c3358a628c67179c34941dd87a60054009801105fa133c4b8800f0056243c2ae80831bba088c63f8539184a26ec19b80b3003a172c336898912860774355897e8b97020c6ee8013002a004402085390dd21bcc371824087a700ac48780150026004440f881b12f6267c7c38401079e20ec76083d30e861c2c41a41dd85fa133c4b880831bba31fc29c8c2513760cdc05980130022005400e86f30cda2624007802b121e157411185cb1286206c0ee45cb8106377419b80b30de619b44c38117178626345eb855d04460054009801112a200ec48280310a721ac42d5898b0e5e)) (q (ReplayFast.packedGroup 6 0x206c4108b570aba0df43f58d8d0fd22d1c5b8901b1fce167c10a87ed10322b64374871f0e420b6c59a886b157a118c4978933066607843168bef10ce392441386c2842b1fac5a3891b16ae36345b8859f00562d9432f88211fce1fa480d8da50c72206c2ae82151252045c48685850bf611e426a8b890f3a30fc4d587510dba073c7704da590422e247568e65080e3d7a6c7ce65171136362f4837d0a7606e438f8721138639bc029898317a134962008440984f17ac38f881894771f9c5c8491b9cb62e22264c36b0bb2369c5d3891b1476132248dc5d9174e127c6d3819f137d132677f85911a4905860cf84c881f3088c5c7810901f2088c5c7871f0602309431c40f984462e3c38f802b16ca2af43f387e90fd610cc6128b9116f62d1c5ab86390c3a058407c8a9f123626be6138e4e81f31c7c1b5832701f203f476689ae9b0b0dfc390881897b7074c5ed4d71882236826b6c8af03f601cc4c243e587ca2a24561834715c12f365758bcd15cd309661283889ad300ac3f383d49ac720f4214906b1ab3105400843d59ab22e3205cc4111e0e20ec29a90b50f5637b415a8e4707560f5405c815c84570adc1154d5d85b630ba6a1cafd15162bec554802f1609011e7f5896d0ade011c54c4d378322377a699c68517fd34ae5898a8d158e3c0458b4a078f461e9400843e587ca281c5634d1996022bf45458e5d15893286756879d18b6067c01e80a5148614c46504d178cba0842681c2dd12f133fe2418e67185928be1938325145e005c1144cfb8c92112267ccd17002133b61f6891c99af2d7c2ab8b4099a32a442ab8a94998f01cc037865320d112a67988c3b12850a864778bd70e5a23ac4aa86ab040e17340f0823d09520a8265bcb3d103e32da661cb5115fe2b3458a8ab106ee2d4a660cb2f15922bec5568b1106ee2cc265bcb4115fa2abc5a18acb06ee2c4a656cae916be2cac5598acf152a0f1c59e4c9d9d46324c6088188992b2aa416e8aa4817702ec04449a195ae2c7c54e89a11689324e7878c9192a220f2631cadf18c62bf2347c68f107531fe008803d0f3620e2633c40b0885313e5838afb12b22bf261dcb09103e2d8a059ccd911c202cc7f64c258baa1c7c24c8c4f093b14d424e4c05907a298e20580109117023c44549bb8a220a3c27a81850f01268e1978a63150a35dc8218343155626ec55a89a310a22af43669099080e29ca4ddca6320862aac6bb89df065e101c5d58abd108a2b041ed89bb087d2eae608898294c7277c5d58aab1092298a5d5c9df17562ad41978c05157a21145314c05837230744a88c25081600442a287990d4a30143e58565088d30162178c04984b06e460e89511fb22aea60ec2cb179d30160dc844117f310245eec40b1d4600425d5c84714c71fcc56049df865e2a946c18d85069e2a144ef8ab5134621440808abd18361b3484c8d7c94571b346a389f392e220ea4f7ceaf0649277e552834f150a36146c1832f13ad1ffe16587fe93af06e420389bb0889260e3668e6f130526ee20386cd1cde20ec33d82af0021268e55a8851157a1b3420388730f32267e07d83268d5306e42f386a8808f011c548498b82860e524c1c67b002125fe64d8c9912f733fc00844b9833e00f2239c4b908e5254633d895092e314d401e42d78882111c15682d692a319f400847919d6a25e23c7c78f0f22004249cc5db0b9e269a48ec2e31cbe3602487c5570fd62d2a297c74b0a5e1d3a282c74b0ea214142754905907220ec684819f002109de1e0827691f70d84638489b900a380a435cb35195e2dea1f4cad1169e2a5c7278bdd07d1218e44d87bf10b3105420980108f7f226c41e8fc10f6b1a1c008478985b619ca0d4c2db202903760d4892d0bc6366c06e8c3b1b7909a613483a88ef71ac46d2400f881610240074761953e16c45ab449d8b2e12742c9474588a22d6455085af166d1d0e54f85bd168d1d0638586a88dc7400416c42fd8f3a0bf44d546e19dfa2a845a485bb166d18ce28280c30c651b160ce8bd08d770ffc1d1469980ea194c1669056811b2bcc1a18a9e8117067c67c40898112023404580108c671d0436e462b8c3a3a32308c3cb07fe110a301c1b90bce13721e3c0cb0b76078419982db199a0f1c01445f986fa176440c45f3969218745b345cb8f2e1e54008458d8892110229cc79518b623342968fff1d1e301a07ac0f50cd9113640f802b169909d640d88f9128a26741ca83930bf620b40e4844d09e609d46cb45198d562a747328a9a89ef2c1c58e8aef07ea2a6a267cb5f0e022aca240c54d059109fe13f82d688fb16c443543d395fe0b8c573435d86ba36820eec5e7009a07721c0c02b162d0c7e20b84190c22004217ec9810ea10b9e0cf8d1083db37340f6821f03ce30140cd832885871a1c342800e854700d401b85f1141109f61bc891c848339bc61f82058022080633d8c9c83af2cd454f8d4f157906f65208a4514fa353c52c418d9342018c5704189883200420b6cb171bee2aca059c8ed11261aac64840af96a22c6c7998b04814b3dcc49c404788c62a3a020cd7b1f9d005657d8b29151e2c9c6618ae2802719dc18f4011802600540088041001e350c120403b8ec61d2a007c0471b9e020c6ee86f9016631fc00a8013002200ac48780310cda2624007855d0aae27cc4eb838d0545) (q (ReplayFast.packedGroup 6 0xe847278afe84431fac57e88171382294413b85e50bd617545818a8b15fe3d043f68ac512da24a45e187e9160a08841e282db066a3a1432e8bbe84ef16743f58afb04ee176457f8f411d961f9c68e87770e321fac57e881708c61fb4562822105b6201c3168d9318b2307c63042778fce2c3c3f58afd102e1ddc54580510bda1fb42e88ac515fe3d04727893310ce1fa46a1895f15f23e9413b8bdb18c517b602887770fd62bf42f6878915f21fb4562802b1602155c62787e91a85313e338821d1afa3182306c84b0c1a2c0a40bc8170fd62bf2251c5730946046a40bc7e7161e18740158b0082e717640b947778fd21dda3c4cf4b160512ae33b84ab07191dde3f58afd01422c042ab8b07160a1aac5288a0d0eee10cc08481190c3a1e245458d4f1552088408a8b0b18721cc42ad47898fce34742198c4f15fe22e45818789102d313e3f38d1d0866088465c8e4e8eef02845808afd0eee37c408c8afd0aae2c1465a861d189d37c66f88afa8eef2bec57e8b050eee37c62d985a1160622e457f477781422c0457e87e7161e187468e8afb08c6155c58389590ade1d4c4948b09022e2434108878d0cba20ec2fd908909aa3df43bb4dbf95f6204457f46d1900a1f8436883188ad3076c2b48e3e9b73153469c4dad83720d8c2224d398e6a0b22100cd1d040230ee0158c3a9a3b2c3c0158a36840334741008bc11b7d080673782009a3b1f9c5864bc1993a1e343b28be11e9e1a3c20d4087810e3c5c10d800a87b30b4c2038c5d08f60c340c783d88eef1a143438dac88f7101c1b0843e803b0b4c2a6873518821f3c3b2876f0eee119c23d9077036e14d46db8443057600721dec759077a078c7248bc094e7205c5398ade8443205c56f87e714560884539cc1112a220f441c84190f3236b2515c3651306101c83f82b90649205e5158a73161a2c0c56f88171fe234663668407107634744b84817902e101c7f748179a72346419388170b2a1a1c6f64d19820a36b4608884b161529ce86b8a2a848f1c5c05a824694572c0c56f8b0f0fe21fbc3f387f315fa2c145868ac50b6a29cc5858db915521c141a6866d131223f4804802b1822101c3668a2b1a3136e65858b0f0fce2c348048d29982221cc1b084070d9a1e64193819d003929ce5878b030fce36e2515ca7314551f6e17080c505f115a63ed87df0fc615a268dc20519323242525cb0f0fce2c343d688531a362be47378b0904030804525455b860a2be40158b010fce2c3c40d884f160622e457f8d290aba1fb43f487eb086633647d28b0515fa0994545855b155218e4355860d160d3796630871d18b202940b04cff8d5633fa277c4ef0ae105a640381688413239c10443e78b460f9a1cec5a3073916ae2d685aa82e713240b94dcf900a424205cc02b017108e637582389913201c6444c6d8fc23902245cc6d09151e7e2bf879e99ff200c67f40a7972a029a150c707054113a640184e89b9b36c479241d78f3a075a13bc34704ed2f964028be48ccb167c3324667900e199a48ac6eb1cd9191632289d291371bac44d410385da10ca070c02b12290226081808881ab035404440d381a60222054c0a90111006600c80e082bb00640ae4017802e0572086c0170219372e20c830a9b8b2acc30e8aae8a1f143c58b4dc39712214c58f4dbf95f2214c5854dbd90a62d1a6d8cc99130527de33580f113ed36965b48b750cbe2d6a6c7c84b16c935c605f8a9e87233fac1c88b3e99c70b0c7de8082947730fc4ca8c9b0d0e020a4e7d01d1695265661f8839107a1e8c2058082834b2dd459281a51545053e0a78ffa8f3f3c9c5d78fd70b1230b40758a8e840b326420c82048d4318dc20a8413040918de41e883b0f4a254222fcf1b1685031e22380c70881108e313896c8557273c155415382a6022217ec1b90bce1a82155c0110f3e117a143c3250556260a10ac511088210fc0bb828b00e9075e14282fc818f0ab4143405f8682088c4c6898700ca2f5c5e181171bca173407887df0fc2390402f82a7111d02fe3f38215021218dc10a87eb168e02fc59a8b83084624dc4b080c716ae374432e87e910722dec3c28dfe818f1fb456c8637042a1fac0638b65168e2e4430e81d70aae02fc59a8b830fd22dec7ae82db05ba2bcc585836b1ae118de3f58b47017e2cd42d985a116e222e45ab442391fa08543f580c716ca2d1c5c8861d0aae02fc59a856f08c621aa0b9c10106d6014c31b87ed02e5075e5c8881b00562d9205fc0bf16ca08543f580c6817f108c579843305b602fc1be80f90bd6129c10a8b83021e075c7f0881906662dec37486ab03c21f9c3f58b91168e206c2ab87d18b0a1f944138ce2884702fc160c37d080e0c9441e883b1a8e14d453b40bf9a9e2c8455e87d115e602fc3f48b7b042a2e0c37886ab07d6108c3f6883b15b21e1416040bf94762af410a8b830fa22bcc1038b2101f21fb456c83c1132a23ac61180bf03c221ae3f48b7a8fa31f441b5886b1237025c208883d107619f433d8a7690d73cac51d47d1957a2c2c3e887e916f628ec40e8b2101f208545c18f2b0fda1fac6748ad91e8a0dda3e8c0f9042a1fb43f487d08cb71fe406341bf864e04ec09c90b301b206fa10ac215147518e616d81e11112196a2c2c2db03c2370a10ac2151b1e3caa10acda515e6246c31c802b16ca) (ReplayFast.packedGroup 6 0x3b415f8009061a38c40188abb04422b5c2e2866d131a1cb4036870e889701ac5c59023197e03b4165895105a200241868e3104422b5c0158b63104a15348278a9d08961a7c3238b450aae26f2225c9390bb6112a076c06b171600241868e3104422b5c8118825197e1d4c635852712a200440d980ed0d4e1f3c39e89390d22176c54e844b937a2d12076c82100d62e2c8118753197e0024186852718d600442058aff1c6200c41108ad700562d8c4118f3101da15345848b3305ba112c2ffc2230aba16b403445279f621e6c2a6873d0f8d0c360358b8b00562d8c811882300123cc465f875305a60c342048fb1214e152c2a6865d0cee1a6c8328b3316aa200413e8b090b5a15745788c8915390c363a98cbf00d62e2c81182d318d6088456b802b16c6088c41180091e6200440d9840b1dba111454e832f06c22bc416d830d0a9a2ccc2e284770cda26244a1855d0897044c5aa430d84422b5c65f82d300d62e2c811875318d600440d9840b088a0d8457882db065e25440158b630446208c0048f31177e1a9c3e7859d0e6a19b4599898913b6250c5a2855d1c0d08860358b8b204632fc3a9822115760b4c1868409081610966358010861b0b4c186905b0366152c7d88bf5002108860358b8b204632fc110835d97562bc2110cb79104201ac5c58009045e38c4018802b16c6408c11188231e622e04103822106ba250c2ab855d168a2d5433b838d0b8e038c2c9831908f231bc477435d80122e04103822f1c62208401882231e6223ac4b0898906322f946658c770cda0fac3c285811df62d52110c009170229d4518882100d62e2c1178031204627941718b090802044c5aa87f9168a168c6268d3500c901ae3f5882500123cc465f8b4501422d8c2ab806b18722de4599846317021bbc1108b6f0b66343c49b87ed10223cec5aa87330bf108865c086ef08c630e41be85571dd6014c76180bd0aea24bc5f787ed1c5501ae0358a9c838b426469989c7038901ae5a2800901422d8c2ab88271046209465f806b16de1fb456b835d12da09dc494893310be34242008e79121a219c29a8bd30bfa018c008813f15e206743d8406b97b600245bc8b81168a02845b18557104e208c7988cbf05da0514578836500d62ccc4af802f1575051640282db084a018a004ccbf0f2632fc0048b8b0e321d4c3e2844b16de149c0a282208a4f358c2938904828b00245c5814517b5112e65f800917161c643a987c71ec6071a1cccd09038f254441c400980124032076c1b30f82152c3084009801232fc4238b6f00fb19f437140098ea632fc00487ff204500260048cbf0f2e1e4c65a4009997e2b141f586e9197e1c7455d882100621c6c599879700fa261c5e1898911ee088c6278af118762c2417180091b02080c5bc875d07d63314015840b16c6004428a902f0776262a03ec66d204616742d685c512a22d547898a9c80132de43ae89e5161230ec1f5822315e2331465f8181002200ac5b180090cda33248114009828e01f41718989130e23dc4a08bc3072a0e646c0831710560eec0e380ed031617fc2fe844b001133262ce85c512a215144148a9c8f2f102465f82cb0f2e1c6c59988210e3a00c43748223189e1d4c0158eef158a3ec41ea8b6320463bec34d854b16aa110c2d6855d075a3a643368ad719b226244a18c230d722de2662c75b16f1313e65f8753198a101c58f8c4f0b81331662c8cbe86470c8c3734ca18cea19e40084afda01a2e2a3b9c36b184d17064248b8a88ef35343b9435d8d1640940a2c7eb168a32fc0a287191e621cc45998821198a00c46508aba828b213c58f8821198a00c4176868b028a2a740158b6308ee2ccc3f585c114ae2d120a2c82100622aec65f85f916aa1d4c0158b63028a2bf41ae87931d41331665f873305ba1d4c1c38c3b00562d8c30b884f163e0b4c533897721321fac3c98011168a3cc4084840b0aae19cc76e8a9c88ef32fc61c87eb153a2d142db8a56828b2dbc30b8ad7076e0b7465f8f4308ee2ccc61c87eb028911de5bc8a13170211dc46e4cb98fd62d12650c2dd076e33245bc4c4f8e32418c3c98c6118b21f1420c85271b452efe37489b71c612ede06584ee8fff172c6ea835c8dc7102c777435d8b96004416587c68207165c2c980ff0dc500c66278abb02062e2c1a08af1176e2efc018840706b900c65df8b8d1576040c5c5834115e22edc1978d471ea2101c65087ff00621e6465acaff2045328620381b918cf20ec4b886cc98c7179c72a41038206313e5df8bb715762b5c1a68b8b06660b04578440583c2118c7bb8b548807100c2028010976f2aec58f8353068a2eda5edc7ed15ad2efe54e8abb06960d5c5dbc43317152bfe4a8883e95fb1e4c3e2852718c12b163c9885e832b2b140ca8016958b3f8c0ca815c94e7171c24f8592949706cc63349c190523ec44a848318f1a20ec41c87490a5a003a40bc78b1c5a1da44c047898e3a299a00ec83100391dde25e89828c1b06e413e449d8cee3312161c00f058620f21c4c389093212745db45ed90922be22adce5b1d5a101c65043c786ca206213bc221161609dc52543c58a5a12e213bc77704421834585422194e61ddc11087190ab5088611087770e321fac57e88170fda050456288190fd22aa4667837d06ca2c145458adf03520f1c4728afb18a2)))) (q (q (ReplayFast.packedGroup 6 0x16c1f584010812101c2058cd912a22bb40088995066228cc29987a700c206e42c98f3115322d4419a831c866301ac16cc409038d01ae0358d1b16f10996208891b1e0e20ec089836b0cfa254433d82b50dc501ae03582650b9a0e643cc8f8884cb01ac3f38b7f15da1fb41958b1b00562d7c0888ad300b622e469f8061014a2d4430e880704ca2a6422782d90e3231640b08c6085b32adc6b582770fce2dfc7ab8ad316362bb4198832b13ba28a4536802b16be2ddc059860f1e62345c13a41119ad2207c350820080d731544048e1e80c300ac5af8cd70aba12ac5a8405b8fda0184035805b082e10644a884290021016e0308e6500b609dc03585e90bba17442ce843310262bc419d82d9066a044219dc0611cca383a18ec80717d10b660308e650bd22a72088ccd907d6269c40380eb1d0a23ac4788ad7184624f44fd858b0cba11e421482d908162c7c1d789a080c3016c13b85d10bba269c2f285e90b3a1a2c0308b2916762a4c5a9844d02223c9c3f68acd01960c743f488be863b1aac2318c531a0504462e880611a362d52030c7e700d6018420b84190022254468d840717fe2e3458f884d171101863f485d11e4e016c13b85dd134e17942f4802b00c22cbc5bb8aed1532120c1718d23126e24fc25488f307ea090458d40618ba23c9c02d82770bba269c2f285e90b3a00ac03087e702221aac19d88fd084e0c745728ae915ee118c315431d8b3a17442ee85e90bca016c13b806102220cec3558f27134e00ac1718611063a12a2213cb2b15c6207c84d433b934e24dc3cf865d04221c3a088c7e71e4e09dc4d3802b16622d845a18a9b15de117c40f846305c618b40888f31126e0c76108865d0f3d01862e8806b07d617742f285e90b3a00ac0308b3116862a6c5778463022223ac32a87ed15a904465a188fd1d1a37d422f87f315a9018601585d10bd217942ee89a700b609dc19d8f270b3a1a2c64f86ab0dea1e7c32e811105c60c744aa8943084e28dc40f883914ca2cac59e878500c10c7602d8277005616742e885dd0bd217944d38f270676327c37a811105c61e7c32e86ab00d60fac475891912c2424c62384ad13922c9c5958a8f103e19ac07589790f220c7462884850fce2ecc06087b8895b32946ff41118d562b945718ae91512118c241881f0b161f0448c8961095a12cc6ff81110f5e233a3e0c6ab12aa250c61e8cd90fe62bda37ac6ab0ba23c9c2ee85e50b3a24dc49d895505e62f5c3088ae515c6118c2418dff095a1ebc35e4611927e23cc49b805b04ee17442ee89a70bd200ac17189430952207c1208a9507ea2c5a19dcf2710ba2e0c579833b0d560b8c7ba405b80d61a8420885270ba217744d385e50bd2016c4b2893d16aa1c3c5c0433b9fba2d5a02dc06b082a104c008895110721e643c285270bca174402d8b5717062cd46ff886a80b717443508b550bca149c2e8806b0802104c4a888390d422c7c2ee85e9134e0fac20887850c222e0454e870f15e21bd449f833b00b623cc3f090bc8c2317943508b3280d717442ee85e50bd2167431b861100d6149c41d85cd107a42d44a8867b056a1b8c3f6883d0cba04644d3879f126e23f45a2802b15ae2a7446c8e4e8dc72eec6f6406b8c2218dc6b485dd0bca16740158c4510421fb42e086e316622d0c22f862f0fd201aa3dacad516c22d0c52b8a9a8f2f09bc543833f15851cf65528ab3155e295c542471596c62d1454e8ad715760d2c52b470f96662a747638af08dc72d8c5998b450c3a1fa4369cb790012339a035cb7700d6118c6b9882c8d372e1c5a182651535184631b8e0e8c1f081c67645cd9a1232422e0cfc11921149e6b18d0712a1092e29a80fa8327356441e40319a9e2aea004c5271716064c599824b153a17ac0048b79197e1cc46b48031163e3cc401587eb16c6113c40c8b45086604242ab8abb06d60f0431c8af08497043c0c98b33197e149c5c5873100622c7c0048753109e2dbc2a685e511721f3c40c824b192d149e018900c889708842e48d11002104e68208138880b19d42e4430d8cf229ba0c9c031163e064c2e042a58dae0a94369419380562d8c0c9830d0fda10142ab8cb8880b2bc456b8031163e0f0454e806b1ad20024798814519710d766848d3319c50c365ed8b79061a118c65c430d80622c7c1e0806b00122de4377830d16aa17640c98af11e6232fc82c81e1089e2aea0c9c193061a2d540188b1f0ba23c620c9c30d16aa129c65f835d089e369c1b58101174e014c09d8531032626fa1aec7ed15ae00ac5b1830d16aa00c458f8a9d0fd60d1c5a280cb0b76294c13b884f16de19dc783430d861a00ac5b1430d861a2bc40358483100635a40048f310aba0d7455d85cd080a25821aec35d16de15741868af100d6120c4018d6900123cc465f8eeb153a348c49b84058fda412c56b435d80623da2186c43300622c7c78c835d06d232fc1868031163e3bac0158a9d16c61fac1a38b4514ae246c13b435d8afe2de43f58009094e1c5455d8f31168a02842f188d908090c362d08cb884431a143da406d85a601b2076c64713a501b62a68d9c80d700245c0403180123cc465f8821104601ac5c5902300562d8c1108ad7061a00c471880ed05a20b2c4a8844b166601b454e82bf168a276c16d835c857f191c307406d88962ccc410806b1716) (q (ReplayFast.packedGroup 6 0x208400a83d1105a1d4c0048061203a04bc108878d14763a8401e852d0e9101863f4802b115a0edc40e8821002a0f44416800918460b740308a3b0bb225fc0c68eb080c30b741db84fb0fd223f40158821002a0f44456881d105a1d4c00486510b3a23dc1768e8d176a212c03082110f1a195641d83eb033e0a6c01e82590a5a1d32328c0150b3a23f417685eb0baa269c2b88bf70196212c7588a9f13fa2a643c687311a8a21cc533862a8c6f40040b043f187e2250a315c2ed0f2e2a9c19a8a848c231fa454c45cd802a213c53444fb89f629742e687eb14f9182653c85e99096177600a8a688b9b01ec03c807700b2015402b8849108e211452a8a6914f240bc2d7ce6f0f1e30fc0e34519908a29e227dc8ad103a0edc16e84fb105a1d4c28c8a7d044621244238845180229545348a790aae250c2e685af14da088c2ab894314f227d403d807900ee01644d4805500ae23f4393871114b2293c2dc877b0d66374c3af886112d117361118c230d6e203c35c45af80f601e403b805900aa015c73787ff149e20c4817451989f623f417685af14ca155c00a8a691096108c42780611482295461c8a59195e14622d7c5f5180114663f48a6c89f7187460044f980562882276c4fb09f220b2256c2cb0372415422285651ea912ae039806f0cb10ffe18181f78fee07da183c7eb0141055e5dc830700220ffc4a581568903379c01e860888df1abc1748888851b0a340bc807482a7054c81c43718bca0dc222fc06116e111362a3846f09a5109e1f48b3e881f1d4c4164197832e005a206c3a3081e103400844219bd63f9449b44139076307c41c43f18aba2d521c7c0151ebd0a262038363037236b4220828913dd0e064e18c9086770abc7c642bb8cbe0e02157c0151e55097e068800704bd09d670b87670f91099641c883b08260882043c08715a102ce4a88192810f2154563406196ca35c472e8ad880b719445b14045871e021a00ac7e9002900c633b85931f02377a00ac7ed0062005402d80450f261ea43d385c112a203e400840458062005401587eb0fce10cc08c810900c2254441b87a50f360abc15a8d691e6200240598265133a20b40228a2b04ea11141be837b168a187465642659ad222e44d3889305ba0b6c13b826515e109d600a89510f4a197445c87eb086628ac802406191721fac4d38109023210cc01880150f0a016c41e82bb00c203e400887a30a5235a479880090d3e184c4d9884d129e39e4366827719b20edc74a40f9812234da030c0150576016c3cc821117f200446b48f310012064420c84150d4633647d286131d2900c60308015006225443d287a91e6235a415a879b106e197445c802b0fd61f9c21981190212269c7a880b3008a26744cb8893121a0b7416d827704ca0eac5748ae5027e18747124045905a423c287861d0089018600a803112a21e943d48f311ad20ad43cd88371172018402d802b1a7a1fac3f384331456046408489a71ea202cc07c899d105a117c6e286f10b0a2ba430e8ae481f3273444940b3875a0edc1d1827680630054018805b1a7a00ac3f587e7107a39bc46282bb00221504519869f105206dc02786590a1a132a018c01500b620f415d80310a4e1a8420a8119002215043cc81bb136a02fa018c015107a0aec45c805b016609d436487930f4e1c7c00888190322106419786a30c2613b43f38f51086609dc3f587ed190e3e946b48061105a267447080f9142600c213ac0b31ad210cc13b82dd11721fac4d387e70fda005441e82bb00b600ac08c81091e6200247d28889132e20b4309850f0d461a7c42681910a82153433740b3886609dc16e88b90fd6269c3f68015107a0aec030805b0056346c732878d08363c9c08c8191146e3e9435186130166353c1f280f9133a108441686ab06761d5484789311ae103e616e88b9134e018447088ed11260bdc54180cb0a3102ce7d280f901661d5466e416d85763e72088c6770f361e643de80110d4e064408940158fda0052022c84d16c90056198827700c200ac022811103461fac3f3843311720464084883b1072269c1db8a3707d619744a88409002a05b43558a2d13c229c45b0845f16a62c7413a869b1a9e02ca0b6c409005628dc13b83b7134e224c6818943111225144ce893d11d623741f88cb702da18742fd882d09aa1d4c7be800887e30edc39b8d4f19d62a0c426818d090235c219dcae71676330c0a28d4f152500560158a3704ee0edc4d3806100b60cec355894311d600541f88b1515ce2cec661884d028a35c42278a92802b407c5888015109a3bac05f43f184ee28dc3558d03127a30b46e88c8f196e2c4c7758832867728b44f08a7116c22cc45a1845f16a6118c2d0862d195624b413a40f996422af407c837717050446198811119b10cc641d883908262542088cd1b04ca0fc413b4045808a04420d1c3e10d1e41fc00841119cca20e44a8906315e101160228e65107620e460f872115750116732804511722d52022c22f060a15fc0228fad0f2e0ccc6c68ac6808b399456b883b0fce201c2bf88390cfa19ec60f86e90e321c7c01580611cca149c13b8b63045e014c7a883051ad2016c2ae80450b0a35c428c8b8d0e8e26d2022c0eb171a284c59988e5008a16bc0d1406180c218dc5bc406b83660042030c06b00562d7c08887ed15a6) (ReplayFast.packedGroup 6 0xa7c71681ff02b2232427d8ac514a105563968909013a026c1a28cd50859050601d8283053e38b44c0839b18b100ee3c58a4909622a0414f807b00f201dc02c805500ae00ec816814102aa05640ff8e2c82ab0eb404e809b11921cb427d890914a2146c16f83eb079a29541a2842c8283015c02c807700f201ec02a829f007640b43c58a4909622a040a081ff02b2232427d8a510752301c3a584f502aa18ca0acc1e1013a026411b823b068a0d341a5870714aa29f45208c3914b1050614f8e2c81072924117807b00f201dc02c805500ae07d435b902d03f207f451f81cb051e020c2ee8a78810712c4540829f013a027c3aa8701108a29f436f81590f0a1e843db808312ea25cc725814114aa1aec52846b7845e07d435b803b14f11ade2588a81108a1fa453e45dd8f161d2a258c4b114f21adc52a885310ae177453e46b7896229e43f38a7d10a21a7a348c34d0a331fcc52444b1853e08bc16ac78b0eca1d2c3a487c70f8a1da4154852309fe0b54008844900ea20d40b88bf3102d0a7e03d807900ee016402a80570dd21a44816829f14fa12c43f987f1149229741a68dc10e5a263465d86b914b21c6c53c44b180ae016403b807900f60154348902d053e29f454084b10e361462258ca81096229243fc8a5d00ae016403b807900f60154348902d053e29f43748a590b72118c71482f3131a19b41a988470d6d12c602b805900ee01e403d80550d2240b414f8a7d0dd20d346e088c902c2294435c884914f2233452a429f8dd2027404c809f08661c6438f87e70fd6078453c8a59150229743aa84631b66256c4ae895511aa00144b984b104761edc23c829e8d73214c42886b794aa1a7e0c28a688d37214c52a83db0cdd036e52e80db14811a463888a790e2629f4338c7ef0cdf2114540466b8fea2972119c099013e12d4119866c8cab0dbc82a4621859a01d22fbc37b05a61ccc33887ed04ae072c6b645f38a460762287c545105100ee3c5803a89e715144bb87cd1742159475244bf85da0d344ef833715d62b843068fc889530b4c6d641618282208402d8f8d04be05040b08241171510de33b89e3086d06163ce81c282c3097c0b08185038639bc3d18010886f326c14dce6f0021061602d863c82c3016c4108c3f219501ae60e895080b7097c0158141115a20741db805b0ea620b43098161030a01ac21b855d05b20a6c27942d99d22171c3dd84be835b0b6451c406b84be01ac84c895080d722b41db881d00b61d4c416861304be20e4853806a830b058445683b7103a016c3a9882d0c26097c01581411042269c2f986771092143c853818500d71e640358ea4830b097c0b08e91134d058640e82dd00b606b4111894310920e1c0a0825f115a0edc3a9882d030a05840e184a88ac71aac5a844a9963a1aac57e87631635058602d81ad1092097c61184a90cf6254462c89d102c210243888aab212e2c6a254c25f070e0b740a0805b115a0edc40e8753105a061441c41ad870e0b740a0825f115a0edc40e8753105a061474884a9035a19f441c44a9970a3cfc5c589430ec61aac5be41ad84be3bb40a0801113a22afc209814118461c445be8a131bf2431441d41858c2600ac3c687930f321e6c3dd895100221a9434f81ad030a12a41118f3f0b8e17ca279c4370aba2c5222fca3913da2ec221bcb6710922c5a16cc84914210a6e4248b5884fb20fc0078c6b0a8a0b4421b86470d49070e16c883a80b705041db82dd00b62bf43c6881d11ee117a02dc25f0056050427d88f7184622b440e83b705ba0e1c02d829b171600245b18a3113ca2de413e8223212e20b460a8abb0c42188c0f18883038612a438e807d0ffd0a6e2d7825e84fb2e2c13e834f03722a7213ec2ed17160d3419b834f13be2bc454e840704f9016e35a825f0f5a00ac0a084fb1282308c45688fd103a0edc3fa85af1756016c5c58b6313ca2bc45a2882d066e155c6dd8063182a2a7413d81b912d613b4279856f0bf63d6432e869084bf050447b881d076e0b746e3829b04be2dbc3c6845f8e96096466a839284bf0a6c0a0825f16d600ac6e388ad103a0edc3a987631aaa20b214dc141108e2e2c45683b7103a050401583970c2e20b43a9884710423cdc14d8dc6838717dc2b181c31a95097e015814104be0e5e5b3884716b9097e32a86b5028222b440e83b710423cdc12f88470c2e20b43a9800905371e3441d88f70f1a05048628d330535097e41081411e6e00ac61188ad12aa20741db8b73072e20b412f81e319de0cdc4068e131816101c6aa8ead1e09097e45683b7103a0e5c416802b1aaa276445683b7103a0e5c41686210c4613ec4418897110e235c43f861d02822dcc1118a2510423cdc32a88f718460b743c688731c260cdc60a82f703b6097c2b18e3508bd0e5e41081411e6e19546118b73212e2ad4169822313b2289435a84fb11ee20741db82dd0ea600243ae875b0f1a21cc53387cb1c261cd438e8d1f066e2db43a68c150ef609640ed8d97072d19560a08dc68ca3363c5ae445f9d26250a1c5cf6b0eaa0e2a14dc655107105063f5806180c200ac3f488f7184622b447e881d076e2084176801507a220b43a980090282117c3c6883b07d639fc14d445fa0361d5422f4141802a40740978b410f1a05044398aaf15ca0ccc509406180561fa4456881d076e))) (q (ReplayFast.packedGroup 6 0x29e484c82210d99002e03b807900ae01ec02a805901b600ec522836103da293c20381410076291434b80451492027404c809b064e0c946f780e30112041410d800b1482004408e849b1902164c4c785cf122229620a0c03b148a0d84203814082ab036c01d8a45046e1bdc53c8a590ede01b20a0c03b148a37bc19383250d2e2904082821b001616f47b68a5c81b7015c02c807700f201ec02a80db205903d63f88a5c81b7036c11d8a6881b700ec522809d01b603d43368c4d0dd208dc3818a7114f2296418f8c5881eb036c04e82230132026c4c3898f022e320407a80e3023a29040808a611906300207ac03b182e291206dc03b148a16a42df85b514c2296452e9053020237bc6198da90a62100a022c03b148a0d6c02280f501b5020e32f8c00808b036c022807b00f201dc02c805500ae1fe452e81550fee40b404f8a590b9e020c08281410cea315a04fc09d0132027c2318703196619b20aac155031e2904022809d0132026c04180e3023a32044c7866d02ae1bf452a8bab14f1020e5208045007629141ad809d0446026403d807900ee016404d805500ae31245278c4d0dda26244c6898f12aa2f5c640811f017a020c18187f303a60c4c540884503fe090c1228a790a9a07aa041c69b010629e20c7ca41008a027401d8a45013201ec03c807700b2026c02a805714b2063c62480e3023a32043fb898f205a1c0c336418f94b2011404e807b00f201dc02c805500ae293c37b909305e6263462681558fee29b20a0c03b02822912022c03b148a16740228a410b8616f42e285b114d2297452c8a61061a10140a0c011082e23d2022c04514c2168c0a04045807629141ad804502aa29a204ec23f14aa02740c7423f813a29a411f885114f1098e20386cd10763b7429a897114ee3c4211fc09d00762914169823f14920d3c19b8a41149a1b34203909910763b741108970847f027406dca690fe6211c540409d865e00ec522809d149a0cdc1a1833d1492290452a81b901b60b4c30686551d32152c60e840b12a20044352851117e9036e53c884501b5027604e8a4106aa295411dc07b00f201dc02c805500ae36c481742378076291437e86f314da091c538409d865e03d45248349013903d60ab809d93ae2952041c1571756295201dc07700f2015c03d805500b200ec527823b14fa1be4117828314f2020c540809d14aa0d4c07a8a490fde1fc4816826314ba1aac0f088c90e5a2554611898d10aa3034505866d14d2296452885bd0b463a8c6498d091482298417384c2831f215453440f5847629f404e815714a902760418a81047629f4348808315021fc452e8c0101ea29a430a823b14fa16d403b807900ae01ec02a80590076293c37c809d0132026c04f866d131a263c3968875047e1a54103865d0d9a293207ac08315020a0c53c87f114ba01dc03c805700f6015402c803b149e08ec53e86f9045e02643f98c9d0fde29245268d83205a098c10382db03c2232407a8cf5184615aa041c28314f201dc03c805700f6015402c803b149e08ec53e86f91092211c52a8a69010629241a682370cda063c1478a40846f020c524823b14fa211c534884914aa0a0c53c807700f2015c03d805500b200ec52786f9131a1cb411b8bab14990a3e11d8a7d010629241a6884714d2212452a828314f201dc03c805700f6015402c803b149e1be411189f513520a3c1b18a4d040e0b6c11b88c9118e016c6078bc314a217c418a840107ee044c4808a6118da160436b428f8b3a08ec53e884714d2212452a81b9050629e41178c1d12a2413c4148a5900a615142d6813b098603fc5304083847629f44238a69109229541418a7900ee01e402b807b00aa016401d8a4f0df2027404c8bab149a0d04103823f0e5a2634336818f14820dbc041418f94fa17142d885bd14b2298452e854d071a19dc2e48c29214e063c2614083847629f4117828314f2212452a884714d22eac526834100ee01e402b807b00aa016401d8a4f0df202741038099047e1cb44c6866d0b3a06e460e8951209e2964029808302790a0e11d8a7d0cde1fcc141807700f2015c03d805500b200ec527823b14fa1be41178a49069a214c3388a5504c629d439687f1086e263452e8a610b4619b2141c23b14fa214453442758132026c52e85570c2a16dc5db423b83f2182403b807900ae01ec02a80590076293c11780990136173452a87e908661fb43f5902d14ba02840f086f114ca155c30e823b14b230e4520834b0196098c27788c90b3a308c77181a906ca293211dc07700f2015c03d805500b200ec52786ab0de2078411784a708c600bc6068e8100a629044ad85b306fa31445348575017a3b0a11bc07700f2015c03d805500b200ec527809d01320ccc743421394c2417440184830426245a0feca610b42417201dc07b00f201dc02c805500ae00ec81741f98fce2a020fac7ef15010566382866c82af212406dc7f31501020e2dc85c501b500ee2588083007505562da81418ff22972041ca810106295442487ed14f9020e3f68a7d108e1a7a01dc4b1150200ec53c884b0d3e0cea01dc08309620a7c117878b007605040aa8a6d0ec61b1c3fa8d991b5e385c3a48ba9039e140423980c30f9209d40ab82d104d50556524878b09622a0414f8e2d03fe05640fa8a55078205520fac4b11502) (q (ReplayFast.packedGroup 6 0x1fd450c4099813a28140158a210aba1ba44018037006600d401c8e011cd2026449d86ab069a0bcc5eb8a2914021b64394872f146a28543d984b4813b027c04e40b58a9a191441480a3835a28f204fc5a30ff2286204ec02b144215743748037006a00e473486ab01371fdc51440998cda32f4700408385ca3fd203dc71b0a0d01de51b881f16d101667bc8b290b722cea029c0830eca01dc3c5874900a620d428180590d3a0efc31a854f1c4501663b2878b0e92014c41a85030fce01dc3c48abf0e962cdc04c87f315b61fc45a480590186155c373802f039e0ac455082271a8e377427285232082388c755898080a701dc3c587650e921e2402987e7157e1d2c59b80990fe62b6c3f88b49079e11241ee83df130201ec26f84db09fe01643e585570dce0b2c21c843b005e12841358011154215e407f81328133208470f40838fce020c5c240778f1601da041c765106101ee31f839e80f31cd453340778e361d9453382d480b31f9c5b340579a2a14943e6405592be17da025c72100771e74209402d882a1e6463f4021801600846f9804a8017002c53e81f900ee01e402b807b00aa01640168a4f001629f401d8a450b9a17a452a8a79013229a460087ed0fd2071430b8a49205a29843f58d29010629745268d311ce206f204cc00b002a29f2044c793082500b60058a7d0076291439087e708262a043c98608801700ec522807b00f201dc02c805500ae00b4044902d00161ba437686fd14e229e404c8a6910aa29543c98c6118b20b4c3478ba10615026602b805900ee01e403d8055011240b400586fd14f21c0c0aa8a588017002c05a80a314b2027c53c885114d2214c52a8845150200b401d8a4501b6026452083790372026c22082cf0a820c2a04cc09f14f2211454080990a31026e01586a90c961a6204cc0b514ba027404c809b0b7a032c642866c81b7027c53c800b10a229a44228a8100ae016403b807900f601540388649106a039c817400b816a29740518a59013e29e44288a6910a629544228a810016293404e83ad08920f6c2a3864914921aa452085bd00c62fec33640b5813e036a051c09f14f22114540805700b201dc03c807b00aa02240f5409f80ae016403b807900f60154044902d013e295442a884914d22a040aa80b4813f015c02c807700f201ec02a8089205a00b401d8a4505a6300401580f514d2211c0ab8a8114ba331c3f9809f0aae18545248a59137a1cd452080a314fd03d601680f5056e2f7207ac03b148a01b452c805700b201dc03c807b00aa0224816802d03fe31643068113149e11443558212816b03d452c4089811219c453c40898cd600ec52280b505a60224394802d022229c410e879300fa063c3e641118076291405a808900da29642dc809d00f601e403b805900aa015c37b866d131a0bcc0fe8437205d02d652a884903e900b605a8a59005a297404f8a6d022202260448a68822300b452e8c01016a296404f8a6d0ce229e42dc8111013a01ec03c807700b2015402b80b314a2047c01d8a4505a61fbc12e8a811492295c52081b906f2183482b8c1d09e6298a016c7f5005a036e53c884501b500b605a8a5900ae016403b807900f6015481687030016293404e815714d21fc45408c010166206c52882e3005a17fc53085c703cd00b601d8a450d5600b453841e782ae29a44248a550cee23142c94111816a296401d8a4500f601e403b805900aa015c0f38729205a027c52e811114d2055e42380da822302d452c805700b201dc03c807b00aa00ec52281e70e5240b404f8a5d02ae293c355802b14ca1ba40058a4d013a07b454088491036295416980b314a20b8c2ff8a610cee10dc2e3811104fa3bec73582d90f8626ec21a88291e1907b605a8a5900ae016403b807900f6015401d8a4503ce1ca40f5d02d01eb03d404fc5b9013d079e0ab80b5101229e4338873882af00ec522871d14f221445348eed02ad063e2a2801082f3190c713415790a629544e1829a816b01ec03c807700b2015402b80b514d2055453c885314aa055c61f902e82af070c737807b00f201dc02c805500ae00443d1902e82ab00ec522807b00f201dc02c805500ae02cc036811f94aa212408f8a8080db1cd42a682c912a2310403682d30f3200440d98a4b0aca1a9205acc01013a00ec522885510a2211c52a8a7915021fcc3f8811d016a2922059c3991a121e64059411d85a604720a0c04d06f206e43018bd1033a066c15f82cd1db9007600e806c823f2f04817411d86f229ea022c3791c41002e022800b14aa214c64e8a7881b71fc4540404594d2002c42a8a5480170114524809d007629140058a6910a2211c53c8a8118020b4c3f88263016b09d45204089908e07d2005c08901b60114524809d0132026c05a8a41001619b44c78c81023e032c335400b80ee01e402b807b00aa016401d8a4501b602d40058247149e1cbc1b0823702aa29e4169890300da101c0ba400b8112002c53080db007629141b0809d14b201440a08a71043e079c28e847914f208dc11940b58112002c53080db013a00ec522811d14b2050453881e70e2e11e405a8233095208dc53c4141813a1bdc2418232823b06e41b085e70e5e180c0268d2d03e203f4226807502f205ec67080110a8235ec17e40898016298406d85a30cd5002e0058a6910a2) (ReplayFast.packedGroup 6 0xf24460840102aa258c21f81af05a2057400b80d307fd028e154827e813f028c07a87f9004e0dbc08f81b90bce01ac04f8e9907ae151c41486a90cf615942818923088a3ae43a490ca813f00ac16b80c7013e11042558fa912a21a8a0aac3c91a49047e3fc8027094e20247928f35023e040c3fb863b0e0a12bc0aa8f050f261c6c209415580160014081863b0e0a26345eb82230d56081c03286d70f0a12142448a1710be436208fc02706de047a081c1031581047e3fb811f00d604cc84a884513362d5a099c8090cda354455e815916f5047e4048b950c7619b40ac8e2f0207211c55a40f586de1fcc57b80f51c25028e051834102061fcc709411190a22baa081c0a306821fcc57b836f01e901ae0dc806a81eb06e44228af300d701ac82740a3804e268a04fc44705160b5a04ec1b906de1a8c04f86a90cea151c0088e991ec9026e33b86a28133153441484ad194101560dc8c62805336dc353400580aa28440028a2d005228940c28a30806b429c0084029805228e401a811e80ab107401480a3006b1fc401a40399a8e172c76a4035806a28740028a2d1cb628c201bc7230932175c08140358056288450c80291472088c2bf85a3144e24dc47e8055141200d41a1833d066e0d044fe8a11140a28040138a15006e32ac30e809c806f118c04d40358afe00a451c82230b46289c49f88f3000a28b401b8035063600e41f58c591f8228d44a88851144901560148a390132289402a8a1110a6327451a4055800a01545164099805228e40028a2d10aa21445088ea9146901562038380807315fc0148a390446168c513893f11e600dc01a897c80672eac1444029806a00e40148a1d0066045c00a8a250fd628642aa859f00a900ce0028a2d0132285438f8029143a00cc01a88a301ea28440888c7306e217943f5853b140228141e38a1913fa09bc06585a50235044607a8a11125200145168099142a289401587ed144228143f58a191cba27f41be8c2681eb005451287e7109e28f204cc7eb022228643f48a2908c600a450e85a10aaa00d401c87e7147a0ed4494811700ab161c09984f880531fb402a8a11013227f407a8a0106a2001451683a1142a1fa45148707006e00cc5028029047903d602a809913fa001451683a1142a1fa45148037006600d43f68301140a1fac50483e514320b6c2dd846301963b943ea84a280ab001451683a1013201443f480f50fda1c841bd80550fce206451a8a3d0ba2212c51240f59402001451683a1142a1fa45148707013227f43f68a0506963824014c8c912aa1fac50c85bb019600a204cc005145a0e8450a87e9145200dc0198035099217643f68a09140a0b6c6c28a0106661c1c70481e1119213f43f589550fa6303450c40058d9203d408480f50132287436480050fd628640508a210aae05540d68a290dde1bc450a8a011f76353c2ea8d3d1a820dd43f3843314120f941518a3d05b6394a0aac15501e9001607a8155000902d641d88391e9e0882002c0f50132287401b803311ce25844b38955000a06b451481bd03ce280405a8e09047a0d2c50885f913f9079e0de88e7035a28a44b388f312ca23544b0895501ea026450e80330072079c3f58d411432285423184b30fce167451e8819187a1ccc51a41e7865e0da415141bd886603d20d6c7e901e9055e1b184071b4103d651c80f51422055c42a8a2482af28e40ab80f5016606b451e8bc1146103d60ab8099143a28c43c680f4831f2eac1ec41578132287451a88531422055c42881131449055e04c8a1d001e326c51840f59936003c41d409f8cf206c204ec7f3147902660158a210aba200c01a8039013204cc2c7893711fa005451280f5013a28a437786f1142a28043f387ed0fd6353c51e8a051432108c4fe409d8fd2026607a8a390dda28a43798a3501321d8c5184099813e28f407a86ed14521be450086f7142a1bcc51a802b14420264401809d0afe168c513861d126e23f465584570d8e07cc50288491c9e058450889fd141a299c1698401023a1e6476e8a76813f027c07a41558d56055207ac02b144215744018037006a00e407a8a390266163c49d8bd718ee05563f48a288267197c08840f5805628842ae80f51432168c7d786ab146228a409981550fde28f20aac809108a06b42d78a34826728943f7811f908e28f207ac0f5144a211c08f40f581ea047e3f88a3c81eb211451a8809035a16bc51840db881219fa04fc6ed0fde28a204cc803006e00e43748099147203d45148c7712ca24f404f8a350e62036c50a409f813228e408887ad007200dc374880301ea28a463b8965127a027c502809914721b2401a811f0b1e197c32d8a20823f157427c40f5813228e43748803006e00e4392872b146a285408f8a250b4e03d448b8c0f022e1b5c3ef8e00823f026400a8a3881b7036c6ec409f813228e43748803006e00e45148c7712c225944aa88d5013e28d405a873701ea044600a8a2481eb28542d38d9481b715fc2d08a26816b027c51a8a291402334c3aa87e71479027e51486ab0dd21cc43998a15140207846068dd881331ba4401857f006e00d401c8809005628842ae80990b3a16b42d185a90b62285450c8a2513fa027c5148c7712ca24f42c7865d016a20243648a350e76214c50881b906f2050415f82cd1371027e04c85a3013b))))) (q (q (q (ReplayFast.packedGroup 6 0x3cda093c1311a5a3c74086837902fe066c0a783e28177036441087f5009a20240fd80bb024e34b41bc8f36824f01340da81271632094c429873516e102ee09a816b017502764048a23172a030c5cf846d00ea03640af846b08ae075c2d4859d156a1fd45b5804d057a287c0e081ab013a054c1b3813882a708b46728093053e0ae40a98504835703640d58cdb03bd07060ff85a91c86276411181c10432085c5b68aeb0dda1aac16d833703b21d743ad8155040a1f9444288f317ae07a618c858118ed076611181ff0432085c5b68aeb0dda381416d83370b05030e0eb85a9156a2dbc1418b9f1012355c01580731012288c5cf804d172a16740ec80c30c6217cc26841d980e616745cf8809172a288c02681d908d637a43c6828483b316745cf8809144601345ca82b703d203540ec41e980de01cc0f48261050a13d41458de91f9e395c36d825083b316745cf8809172a288c0bb8283056e00ac03780730afa0a1416281d91e490b16511804d0b3a1e3472b42b78f460a12141c8090fe22e520bbc80914462e540bb83790fe20ada0ecc723009a0aac3c5887b03b2030c31841779012288c5cf804d172a16740bb82830e1a01d423685091aae134a141c809172a00ac3f8828282ef03640bb8d2c857b20243fc8b94856f202479b42ab892e150c26841d790122e543f88f3482630d9c696407b8e361e4c03d8ef480b7016c3f38b6880b7016c00a865081c314b40eb405b856e1fb456787e716d21eb420e80e1152a04c45a68b63184223343c682771076016c1f5886c826328ec5b140e1838a1fa45af8c3916561fac59e8463002a1f9c1e8813115661fb456781e105562d745a68fe90d5603845b082bb8e32104a15bc7e7056e2da2155c7e90262133c5b28ab316be1ba4378808916c104c63f387eb026200541e842a78fe62da2098c1310fd62cf2098c1310fda2b3a098c7e916be0aac54a8d4f1656118c00a8b5d0b661f9c5b4837f05da0a9c58b86510e66113c2fb82d30bf204c47468445088e24b420083ad1d66267403b882d0ea62612153c01516ba1f9c15342ab88660aac2db801516b90aae08787e716d20adc15583ad076e09dc00a837b0802110445d83a485571f9c5b482b706f6032c3f48b5f05560cd457482bd057626744968e4f0aee2d347dd8b2a857b1f9c6b48077002a217c73c897f13ce25c215dc41d0fd20aec5af42ab8fce2da415b837b01961fa45af85670556267415e8e3b05ee178c4728c510aee350459542bd883a1fa45af87dd05b60aee416875518410ade58b8015109e2d72155c92d11c215c43f182f68553104441d853518223a7c0ce81990f610a9e4278b68854720ec1e28748853f024c047803c841f316c7568401218a14b429881d683a307441fc820e85372a5432f8a96851f067c438427d84fa135a141c0730cad09fe5af8a1b15d909f648f81e684f7225c0de4189882e062213aca990b622d42137cf711715098e07f9029111109765b98b590cbe00ac5b342479b062afc8648af483e71f844c38bc3068201940f982a703a109164c38117131a2f5c6e7858a848713dc5a9423f83e222ca11ec8a9168508ee2b18b5283cb07ac0aa408388c6303435e827b03c9001600280828017002c22f405f800a002c02f423780160bea032c00500160192119c00b000a16aa115c005001639d210ec00b07cd079600581e482d30014005816884270014005839c8413002c72840f3801603ca102c0050ac1080e005820883fb00142ac41f98016001432041f7800a3a4a0fac00b000a238a012c0050016009200fc00b000a007a0f9c00518d90456002800b022907c6002886483db001443041eb800a216a0f3c00500162eb20e8c0050016223a040c00b000a02020e6c00b10d106f60058882835b002c4404155801621fa09bc00b14b504ae58c82bb162904966e48dab156d041e0838b8482471e3464c820515fd04865758ae1109e1f9c57b4107961a2c8c55f8ff315e903fe7e88b0c813b1c8c15540998056055407f87f30372175c3fc802706de0274255809905ae30a42a38e9880ef01dc68e40ff81fe3a640aa87f30bae0dbc17f813703d6041c09e8c5f08623c3c00841078bae152462f801102420b2c09285970982341207fc7f302aa175c1b781bd0606041c24a80ff0256048c2ca81eb0d0e048660e801081ff202479280ff027606bc00882cb091903fe07f85910069041e1b781bd0606041c03981550ff2175c01381210b26165c09181cd035a1fdc61582d70e36110411581d1056608820e6c469099613fc22a41bd820e01cc01381f7039a072c0de87f302aa079c11041eb90123c920f3c809057a3c9209bc1af01fe04da0dec1550fe6175c40485931a22125400890a71e4905666998034820f05540ac836f020e088420481bd036a01d4162843e837b0884204836f0881041e2eb87f9004e0dbc2c98d11020e165424a80110fee429c20484750aa6134c092843d058a3ae4421415982aa175c0138809037a06bc0f3859302b2125401a41e7836a01d41b78221058a12320acc15909321fdc39d4121860604842cb41bd82aa175c1b781bd092a130409d813d01fe035c0088075058a111a0dec7f302aa175c1b788091e4a164c60e8220835b034c784813682b3175c2c941558fe6027a08fc203041a2ae207ac02b06de) (ReplayFast.packedGroup 6 0x159c0508b6d124a0592090c85f06ca3c1c71b8c710a6a32c2030c56716321fb4568815f16e2018454b839117ee0d1c1e085670056016c492855714ae38ec13b82db024205ae783841118b20aa2030c7e90ace1fb4568815f16e201840158925165a2dac0b2813516d9018609a85d916da113c0b9835d04ee14ac03088ea82cb2d3c04b89f882bf213458c4153900a3d720a7c391151e2a4454c8cd1152e04e630a8f5c824f1f9c06f410396962dd41e88cae81fb00ac3ce86df0dba125c249850501c30ac474e40df81fa038400a8b750056016c48780df1582353c3f687eb15462b741e88b4b12da24a408b81190602309408140df81be0462016c015055200b206fc0df15ee1fb411780e1002a00ac3f583a107a21dcc84088fd129a049c1b28873080e1e9c4cf907a824f005401580e1074236943f588ff07a204e45ba40df81fa03840938b8701be309c209837d0f260e3a06fc0e107422d6c00a802b1b4a1fac5a583d116ea2a8c73880de82730e3c0d28f5b00f503f6070871f0231038607e80e10112046207ec01516ea2ce407e8b5b0b4e00ac02d855d1b4a038437487330e4a1c645608b7f170e1aac726880319fe310c103878515ee20e443982a9164a09dc03b837701bd03f6070881501c203f409a8b87164a2ce400a88391a6620ec132822103120ab457b8d150e661c94560900b16fe0a8406f41358e320222098c47918f504ae70d844082072bdc2488b5a81c32e4459c801516ea00ac0818b250fd60f445a585b3024e2e1c3f48b7f0d1224bc179892b171a11e44ca879d1d5a217c07090ac824f1b2408c4103802a297c5ba40fd94762e3206cc16f0329033606280cd03c900b641e802d1071025e410865d012e04ac19d884f04222dba04bc0750cba265404b8b54818720f441c8799001d025e03a865d132a00ac679805a80eb208432e825d1b8e2ef479b8049108e00ac5ae8e4300ea0a6c630809680af0b4c38e80570db9025e32e86cd1c2600ac5ae855d214e01241118f050186025c19b834115a2268c04f87f705a62cb46c880d109061aac0088799107e100486c82e3013a03563c88961061231da04bc65d214e030c78286cd1c2600ac5ae866913b219b404b822307d6100405d82e321b103462058edc81873c1437c80c30206003c00882d31db9030e78286e912161be437282d3020502ee4c489870ef62f0c10440978cba025a03ac55d108e054441080751c26101c04b4075821e27641a1807505c60b6c86c8ad11182100456283c9117620fc78285210f0a040c054c6f900ca19b203ac0eb0686429c1118075012e0fac2058e85002223c44798799127a26442c5866d08f21ba436586dd16d9025e7ec8b6e80eb03ac1a18223063a250c3c883eb11d6262477783190cda1b3c782405d8b5a2cca024c04910122e544048f2e809320245ca87f100ea20240eb85a9173e01241178b6f1e6e1e343a5887301aa20c45b6404990122e540248b9f08d604c43fa87f11cd63cdc61f878d10723a846b08010809301d440482bd143e075c2d48a23173e2e5c5ca8097015202ec7c180c3024e390c05d85110aca1d4c309834d00de05c40248b03076e20b44ce88e114260172024c7f516d61e041348048818720245ca8097015202ec15e8a1f03ae16a451182db20be036457540bb8c9e119a054c809057a287c0eb85a9172a02a416d905f15d61fc440480d9144502a60eb85a916de20245ca87f1012e01d440482bd143e075c2d48a23172e2e545cf8f830186012402ec7f516d501260548e430f5a276408784a701760784382834d05f20bd40b283c30782034444a889903ee236c43e81cd00921d6c14c805d0d7d030e721834d0fea2dac0f080bb05ea284c1d68b0304d2354c4f581710c0e065a05dc22f0446202446e80c316da00ac35580ba812f202415e8a1f03ae16a45118b9501fa025a098c1d70b52049e27a8b6e81fb0b6c82f8aeb0fe2036679b8363080e1b34638824b1075025e03a8809057a287c0eb85a9173e2e5404b87f516d6078440580bd069a08bc11182f911ba2f0c5b780c301b22bac3f88c191e6d036618281e1045e2db46f186ab1826160418c4097901201d411781d70b522e545cf859d0afa11c45b580970d562db40618b6e81ab1c6c25d851681871c6c3c582d51e6e14e40158ac50a2e14142ad8c3f1d39025e03a8809057a287c0eb85a9172a2e7c2ce857d08da08bc51180c305b6417c575829706c60f2c1fd88d318b200ac04b8963032a359445b40c380ea202415e8a1f03ae16a45ca8b9f0b3a15f42388b6b08ae078438286c112a6088c3f88f831c8600ac05dc8890aba2d7203ac1d70b5201d45b7409d8aba05444a1407590122e5403a87f11f0501d606181d70b5216745cf8809172a2ad40bb8a23009a0af450f8821013a15f406c8075017603545b687231af2134a06ac821009a202406a8d5710f10356364801b104220242528d570c6102ee2be80d900ea390c3fa8b6b009a088c0fd80d509be11542718479091e2db424086ed0d562d742ae8127017607fc63b896112860b6c575821b0022351c07e81be8177049c02680ba824f0de47d040bb84a61cd44228b70813b030c0eb85a90b3a2e7c4048b95156a05dc15e8a2308da11ac03a80d9013a02ec410804d1012049c7ea8f36824f20844048127036a)) (q (ReplayFast.packedGroup 6 0x3d72000c02d10961fa4000804700fe3c9c015805b1036155c0168627017e02b400f8ae716a22b3411d8b1505b6222461c8929195e2ca200fc0ad000202fc3f4804700fe3c9c04b802b00b6206c01686270b3e10cc00f80ab102227e449b8b1b04be09dc46686d28157206c2ab862710422bbc5bb8b1d05b632bc2318929125a18b4486899d19ee17ec3c688cd09aa1d24317840e803f3c9c00f8b3118722c7200fc59f0056016c2ab80ab1a9e30e45558b1b15c2271400f40ab8056016c2ab8b2f15c6272458880a1155a1ccc16980d101862e8463f40a18b3e007e199801e800310cc05085671e52011c03f8f27012e00ac02d881b0aae00b431380cb1cba24a44998c0f022e24344558867175e17f44278ceb015618ac52b800104ee217c73c878512e2060406e8c03034219940588aa7090a04dc3f48aed0de20e0a06ecae700c60eb46db83a716aa1e3405140ab8056016c050802d1cba24a408b80470fd202ac13f8b50815700ac02d80a1005a39744948117012e159c02386271036213c675837b0aae01fc7948baf1e4e208435580fd0ce6401c68082d30186217c20088e912e10286023807f1e4e025c015805b1036155c016856710422a2454d8a8705b602843f48a99029e1aac39b8943126e212c427900719d60b4c1bd86e50186003c474803c81432a1c4d88a9300fe2a6c0238a890ace3ca479380970056016c40d8557005a189c542862b0c22007e16d84e90d5626940f08943110a1f94444862d090e232449b896117de219c49484650cce1f6c73d801e80ff02ac3f6807f012e0284023802d0ace208406e40ab8fda02842b3807f012e011c01688210e3202aa06ec0890157212c803407f80fe1c8420980ab0f263024082840b0f7d02ae05587a70f52004404587be815701fc390841280ff00ac03f886304ee28ec2b380a1005a0e847f587ed0e290286050802d18b205c2050c02d01421c640b840a18c6e31840b84047808e028409480dd015620fa094c8c3044103763d387a91cc20042055c189093e0c8c2cd40a1808e346403fc821026a0e3a023c0dd06be011c197807f0156159c68c859d005600b441081050142213c69540dd80fe02ac68c81090056016c40d8557005a189c06e841104ee1fb43f484331f4a0b74094899d105a057c1c5412991c2224c53586ab17bd037603f81448157011c1b585eb02c602ac1d680dd1622101c220812917f903763f683c1159102ae016884b008e17ac0b189c900fe2ca4598810f0212167404b802b00b6206c2ab802d0c4e159c41080bf0fd2028459782770d5605cc49b8deb090a05944ce899701ba224c486846f01560b7430c81fd1e3d05964168009109e1e344398b1082c7011c2f5859d00fe025c01686270ace05940b1884b017e1fa4845893702e722b40af4163805a058c0b8c84b017d058e050816304ed059603f802b00b600b431386b5195e24b44ce884b017e028413b815f02c70edc219415f8056016c40d882d0ea600240a5c2110f1a0a8a023c07f1042011c68c833a828b20f44f389f2808f01fc023840706ca34a4160888b145e20f2023c0a104ee1fb43f4807f060a00ac02d881b0aae159c41084330212011c3988819065e0dac1b48f290e7a295c3da8d2b06ee283a023c27704be24dc16e87e9012e00ac02d881b0aae00b431385671b36422c0a28047195e113c6604145925222243558a6a820b208419d407f828a1fa4015805b1036155c01686270ace2084219810900fe17544bf80471e6224a444482dd04ee04840508f5e80ff052c03f815f02960414342822103120c9453b907e82bf052c4108365064220f41108c111ebd052e2ca86850d0e06246f6414586d617640808da71b420ca43428dca815b213c01640a185523c1a030c0ad02c6052a025c33f03c23572016c7e90fda159c030804b0e3e028402d855716d62db43558925005a1cdc55a86e916e21d547218ad1028a2bac4028584809700b45b88b6b0eaa01847218567009602845b6805b124a1aac375855702be2bac40281650fda2b442c280fd156a353c69e8a971c9e229a0b2c02d055d057e02d8567124a1fb40a2c02d16e21d540308e4315a2057c0a28ad112ae334c7dd8ab482bf155c0168b711c8620845a7880301fa393c54b82c1071d03f63558755125224bc496888917de267463a82ef1059012e0168b7116d61d540308e430ace00ac02d89250aae012c2ea88a70bd62a5c07e8aeb0fda2b44727892d028b2674426882d16320edc090827681fb025c3f683e8809700b45b8804b109a0f1c58c404b80c22dbc02580fc805b018401685d50e62390c2b387e908660e245b580a116da1aac02d855702be2a5c0b28aeb05b620140a288890782237458c81a91a7a2fb20b2c061005a175462f8c1112f5057e39885d507122db43f48b6b086630e458c815f15d60dac40c415f87821aac72188050c72113c55a402d80c21cc47218567169e025c4e5815f01422db449288030fda1fa42198b6b0d5600b42f58c391a9e206458c8ab506d60f0431c8aea805b2db43558b4f1006159c4e58a97084e393c5758c51005a340c13b415f80c21cc4044406182ca1fa45b58b6f00c22cb451d878d0576057a0b2c5670fd22ed45b58b6f00c22cb45b886ff0eaa00ac4928a3b0866366c0af8e8d009624bc7448ab482bf) (q (ReplayFast.packedGroup 6 0x2be458d8b11162a0b8c35584830aba16b406ac94301a9020e0008ba5148e00ac02d80771e4227b407f8b59166e2c8c5868b9316fa157424186ef07620ce435589431112224c4b0895311f231dc23083950416050c04187f9169102be05780011d062bd43408b22815f06f403b80af02cb059457b40af800206dc0578d2716f906f6000855d1c7a2d62057c0010e8a3c840db8b7d13ba02bc5828b510cda19a417180ba836f00043a286ab036e261c3b680ff16b20c7455041b780021b247908bc3022e2224131889d07a60b8c1878cdf15f506760008af516b22c346448aa083331e341f0414f829e2bda0a2c00116b22cdc5a48ce716f902ae055878d17c222340e340ab8f1a20e4055878d0ec60a8a06cc0010056016c5ac855d04ba01dc5c98d7f0bf5024e37c89bc811f024c6ba8f07011e0662049c411065a024c112800108223c1c62c89511e49024e208832d00560514000808f08220cb411488fb037a3e32047c08f012610440158d751bda0ad406c4199833a06da0a2c1cf028a0eac0cc8f06837b000405988fb1e6d05be015805b00ee2d2c1e88e24828b0e8c0b783aa80ef01dc01583d480ef000403b878d140e051400080770f1a3e320a2ce6f1e4904d60008f3682570cdc56e4077825601dc41d412f80023c9203bc00100563e9c03b412b805601dc0008399119a3cda064c5bd0ade15c4064822a824300045c5411580022c8c5468e830b62313200ac2e31cbe0a72000c7ed002a0002017c02f16d5000600087eb0241000609a800081fb04ac22240df8382064a000c30701fa037c34587eb159600040978a3b1689000608a827705ba2d0c00084a7039a178c59d8d9b1b1230b4401893712861fa411e40df802a037a067c4e9100e1854355816b128625e431680f112c2251c232889b04fa17ea000c7eb000203f45934001825e005400080cf06ca049e2038119828a20f40de832505720882000c7eb00021cc400a8120800304bc00a81d7024e0e843f3811902b200044e741d7825e0df46ad4127934e1fb400a81271e52045413b8001012e2cec5488acb13f6058449b41cd822a09dc40f8182837b20e483f8220830700ac02d40df8fce037c00087eb167d04be3f380df0002005409740c78492031a090c7e701be000480e41158fd603f45a280150fd6048406783870fce037c00081bd03062abc0e687e916821fb45658115119a2d1a0e6c7e701be00043f581bd16861e7442f41bd8fce037c000812f8fd604ba0b5c55d1eea1622090c7eb0fce037c000816b02422c4a0b5c7e701be0004426816b168d00be5688b3f156a2cb40178a96823f09dc586405b80b62d9c08f81bd162d05de368858a823f047c5b0817716ba016c5b38851039a2d940c98c59081600f429c8b62838b0b4c38e8ba08383270c1104193938610a4602411f839a05dc0c98b69023e06fe1e784011cf220ec4b8819917d5047e0c98b69023e1fc459e411f82ee2d7402d8b67023e16fc0e28b5f03822b3c20e8851037e382c61041bf838a2d7c08f8463130e045c4c488fd02ee2d7402d8b670b7e07345a68e8d0d1a374208fc05b16ce05dc5ae885103262da402d8b6703822b3c58082dd038a2d7c0bb8b5d037e2cf42da81cd169a2d8c59586c9083a088c4ea8b6518421d943c683370426382c03c83f3023e2f120eacc9b187e0b0a0e6c05b16ce05dc5ae885102b22d920e2c1930fde2da20c9c177032507060bb805b072e0a9a0acc159213208820accebd02b106fe0bb805b072e1fc45b4416f82de005a0dec17710aa2d720ddc40718360674633417780b62d9c0dd8b1710a6016c5b381bb162e2d944248b69016605da03dc54d00f5036620680d9075506ee0dd81c312a21e945b141bb83863af45038b62836f14d400841ab8f26070a0d2c4490b1a10fc0db8620832f09143364195938639bc0e187a70021064e02d8396830f20044c1417f9a360cc405c883d0f5225420bbcbc116c505ce41e8bff031105c63c988de82cb033c0b1c14f15e9057e35585fe829f212457040ab8ec602aa0a5c0cf1e062bd2094c7f10213033c7098af481fb000409340ed88b61af2067c7eb10122b94000886e814f35fc5b38b590aba097440f8b7313da0eec1db83b9128625e456d893718a2251c24885fb0bfa05243fc8b49172a029c74680cf09e209ea061c9931e6e030c5c587650155030e5c58765029502fe10683ef062902c60ea81bc8137174c0dc809a815b10242058011085e15945fa407f8a9a176c7d8895101da1a9c16881b30849012e1bc8bd8800300540004047802219d40dd402d8286033c0f88898803f135c0c340018fda1fa405684330002011c015805b005a02c403f804b003e2de451d8e62803f206c2ab862710962bcc59a82db003d012e0258001015a20842ea8d3d071d012e21980ad2036011c015805b0aae00b4313884b15e602fc55e804b153d01fe056807f062102c603f8311008e00b4402884b15e502b6219800100fe011c015805b0aae00b431380b10186042405640dd9a1234cc110819281870b6c680835d15dd02c6015805b10363cc451d82110f1a19741108265016a20ec1598fa50ea61d4441684d51c3102b603f802b00b6206c2ab802d0c4e224c4ce884f016209dc1db80ad105902c61ae81c5163902b63a9800901571e3405a401f8b66) (ReplayFast.packedGroup 6 0x1342f3832f043606e4349819b17a212542c8801106160b1c6eb825483bb228410b821b0546413c0ee828f02390ac616989b7055f1dd4233844900950ab63ec88511291030e176834d01850aae0c48112855320f40d1879903110a662688533178d057619a80b481a70fec1d18e371c2a10fc6b29034802f057400b80d2844f18542fd40e1890a1174210401b81c2089c3a5875100361dac2968298854f088c4cc42a582e6304411042a39142183410b4233930e1ac408b8c0f046507ce2a085e71051036e06d895083a3005456b40f3842e102416380f2831703c40f940f3865e3a9c450400783161b5c15281d1000e03ca0a7c7df029d0a1e1ac828680bf120c02f42a1993a379213fc15904fd05fe208817e853f19d4539429d8bea196214dc5f50ca5005e2fa801682bb17d40ae42998bea13aa02dc63f00b50a5e270805a829f1f840a741f38fa607ca054c341015105062f0814080bf16b402f41038bea040a142c40718cd00e638d803885070d241de40cd86c633e205fc805017d008e01180cc833f0d2425f40f9833e03e201fc723007d09fe05981be82ff02cc0bf427d8e360aaa13dc3591ded08562b2821484eb09d40534277894e11da102c20503bd09c63a1816884df242c0de42699c3a04a20adc15b034d099631d80a684c741bc0b14261a12a058a12fd0d9023d097678280ae84a3433408f424b9dae02ba124d0b90241091e8658120848b40f4095423d9f3e029a116d03b020d08ae49381b68453268c0e040c393be0702043c02b0436346c58f402b810e0d240f8802b163d000600080c2844b0004137421b8002291a10bc001048d084e0008b9c8423000412e420f8002098a106c001041d03fe00080fe80170004005420b80022bf2102c0011b9907f60008cfc83f700043a241f780021b820fac0010e1107c6000899283d3000486241e5800240a20efc0011f1907660008f9083af000479041cd80023cfa0e3c0011b8d07060008abe837b00045b941b7800227b20d3c0011645066600085ee832f000457a416980022e3a0b2c0010ff5058e0008b928257000459b412980022d62091c0011729041e0008b4881b3000456d40b580022a82057c001170902ae0008738814f00045be409f80021cfa04ec0010e75020e0008b98802b000400a80830056107479b407589ae1802015c0010156020c03b80150f1a00ac02d807516462e4c5be887302b2041c5ac8b850aba1aac04e8753119a000457a8f211afe03fc5868263132e029c416409d813a00040418075119a2c8a04ec0010156020c03a8b7d1646041c5c286ab0056016c0ac8b590aba1e344398f2100ee005407f8979128e036426a874881071d9400a878d107202d415140758002005479b88cd000202ac03b8223002a1e34015805b015e21cc0ac8049020e048c5ba8b6d15d62d3c5b58b030d561bb4171855d013a020c49b8989165a01d46a48e0b152e027c5684123815e005486c8107002a0564024878d10e602ac03b82230056016c09181291e6a3c14423863b05c6157432f86ab1912157c4a18aa31c9a262404f8e0b15b9048e083801502b21e3443980ab0056016c4d3812b1fb20fac79a865f024504ae0ac89a7020e0054024878d10e602ac03b82230cba3cd47828e13108e18ec09186ab05c632244f88b4b07e6157c55182131c9a026456e4123809201dc79a8f051c26211c31d86ab05c632244f88b4b0abe2a8c0fa8e4d013204aa083c159002a1e3463085391d4200f2057c0011e6e005600080ab0f1a00ac02d81231d223c842d780d500ee02bc0598aff18b2057c00a8b2315f22c6c5708b1505c61aac376855d1286020c475896113122c442a68d3917462aac626820703d10056000878d0156048c74885af01aa02bc0598c5902be2bfc03b8f210056016c0838163161e2d6c57b8b7f07da157419e86ab002a183c2a68d391581058e424810780021e3405581231d2216bc06a80af016631640af8aff00ee3c84015805b15ea2d645868b7d0aba0fb435580151b72041a0afc00102bd03562d780b3178102be0598001015e1e342d781231ee603540afc60b1709053e35686af02d103560158c5b033e254418582b3135638342298504815f00041f585af0f1a3a440918f21015600ac02d86c9033221645e08077002a153406a8af501fe2d645918b0d16fa15743558943020e23ac1fa80af154104564248b1a81ab16bc0cc8859178203542f68b0e81ab1e342d7819910b22f047488e3d0f1a02ac09185af07d6066442c8bc1002a3a44015805b0aba00042a680770d923c840a782e301aa2c6c355894311d6262408a85e702862e8c5f28aaa82871cd45f340d585c6153403b86c9067a21245bf86ab0c1e0c745608aa3015f1cd402685e7178d0056748801481071aac2ae85ff0b5a120c06a4015800200ac02d80af021e01dc790868b010605940af89ed01fe2d6459b8b23161a2e4c5be855d0dde0ec4355891d002a250c4448893041a082c07880ef120e254c47c846107260e540a18163116a05540d382710859058e46881eb04e637820afc16500ee35340b18af916362c4458a82e302bd058e6a6819702c6157476741978d5621245bf4163800201dc7908ecf02c6212459c41638b5a120c0cb40838002020c0b18af68107000403b8f210056016c0418d4d067a)))) (q (q (ReplayFast.packedGroup 6 0x1be44d8bf1017d016e13b80ec80a30d24043404b8b8e127201bc81f0401008e7e98b0a803306e42ef8178801b0934127873500a1001e055800d042e086c1978085000e0064097800b830601340dc85e71a5a002c07b8bd102f60a7433e85471051002e2f381b91a5a002c04d4019810a003410b821b065e00640dc814108960b1c5e74019800e04ba005c17b0031001e005821b000e112441a87f1000e086c10b800d00160214011832f089201e40c1829b009601bc0da817b058e0b3c2208d2d1ace004420085d7021a09ac29781208033175c0268be30031001e011821b042e0034005808500f2013419780730c261934284850d045a001c39180371b0e13346b7812903ae08440918479002206840d780bd1ace03ec0c9400780e61934116805b0aae01c4011821b042e0034005808500f206f40b4800701b20b6c0578225012a047c40f87ef03aa08f409482110246269424380ce812b086c005860480e71fc410d800b106a0f3c0398071042e0034042804d065e042c28080f3044a02543a78db519ca15e4129824d098a10ec69640f38046085c006800b009a0cbc39180f30241042e116810b0046086c0058835079e047c10b800d010a01e40de804d0a2613540888723006e133409481d70422048c23c85551bd624dc4a08225052e207c11341118016042c289822d0046086c41a83cf023e085c006808500f203640f280af044a13540de8821052e387c40f85570c2a1aac68189470bf60754108410b8436085c006800b010a01e45ea853d0fe2042c0d780111f960892085c0850436085c006800b00f22f54039832f0216089441a83cf00e601c402680950e9e36d46728579098e094a085c21b042e0034005808500f22f5441a83cf009a0cbc391822501e702543a7898104a501e603c8cfb0d52151c22440e78fe2041a042c0e70046002c006821b065e03cc0578085080218141e78d3a81e7086c011820d044902160c18023023e207c07387f1045a05a404281bd0c2a04ac2d985571042001c06c82db02a6387a042c1830016086c3f8822d0aae008c095800701b20b6c00682170fde01e40ca823d03ea0f3c67d80af0d56047c04d81c3103e04a43c2808481cf089410d802302c609040e34079a0ae20d4166870a807f00fc03c400b801a02ac00540c785a60aba021c0150241003600388a102ba0362005c00b043600343bc8241025d00363f8821b018e060c005804300461d4c197822d0242039c006820d036a0b3c0578a07028a070c30a81bc818f008c10d80ad81be02bc0ea812080870894011832f0436085c0058043037a060c00380d905b605a411e80ad0fe2039c006822d041a06d42208557015e07a420081d50a2a047c09482110246207c06740ad865e086c10b800b025e010e02681b90bce010c0338437015a1e0c07b40ad8372039c006804b105e232c1638ca101ed019e0dc80670ef1008e011800680cf010c3be850b0e81002e003800b00470cdc3ec40198bae1372005c7ef0436002c0f48217065e0064169877102e9006610d800b03d2001c06c8335016a085c197812f0372111410a82c7002225440d886a50a161542005c753000e085c10d85150032060c3ec833705b60cd405a87ef00ee058c097867b037207cc0958043057e08b42ab861d015a20fc1f58401023e0edc416899d132e24b42158395072605240a38259018e20a4818859d0252075c651856f00ce224c22c81c90046096c00540c78a7e148c3a8877e815b19ec3d18529204e1a92021c2cd0522415a003c00701562bca00cc7630449001e00387ef0295001e0cb80ab1c22044410d80ad15ee065c0558e11008608f400c82451142085c19781b90fe2065482b8441045a0b3420085b90e1633640038ade815b065c0558e111042052a055c0150449010e0cb823d1586085c02180ab15e61c7457780c715d6067c450821b037203cc4a8800f0a8a02b435240c795de0064122821b0d1604f40c187f102b208b41348bcd0c2a27e2055c1970f5a031c02180190f5a04ec0554043832e08f408e80431c223c0c0cb821b079e336456f810b19f60442085c019048a065c00385b90fe22b92003c17115de1aac00c8245032e1c0c003826902160442003caef003209140cb8ac3069e088c10b822f090605f44a1808511221e444b08787000d05f62bf87f102f905c640f8bc88217065c450809b0435010e11e811d15de1aac00c8245032e1c0c45082230436085c19782d302e20ac422483dd0a6e152c46f810b15d61e1402185bf0fe208b423184b71232245c4aa8c0f181a357c36a4171842e086c16981971586228409e8aeb033e06e4279800e827b2bdc4238196823b085c10d813b15d60474169810902e2112209dc19504350476156819681ef04ec36286a2807f047439a82d3057203dc3ca803e8033065c4508217009a086c197801905a61cd408e80d10dca095c53b88df0616072c53381750ede22ba00cc19711420064063c2ad15d5006610b821b032e031c19781dd0032151c0d28f031c21031e45085e71142086c0798951105100662f3832f042e013410d81b9027a1a4c0cd8bd1051e095426580190cea328418582c710ee031a12ac21704360cbc2a3854100220b1c18580c784aa093414680c68033179c02682fd09a2132c0bd857b0e5e0064452428f842e) (q (ReplayFast.packedGroup 6 0x86798894313120082045cb6b16822bb42738a98804319b46268021168500fe00080c7007d0216021801280a7000400982d300820d840008173080e23a4142403b80a60482009c7ef000202140178121005e065c053803b015e1aac0418041025206dc0b480010116060c03c87f1037e15740de82110246041c08f80ff0026185440f855f01c20674107894302d6121c01389531252258407880ef01b2245404d8202811700bc057812902d204ac3f8810700f206f41088c8c807700bc01d81208083018c02040878aae04e2010c6ed16da2bbc0108a9a80c70564000402580020f3c069402181960b6c4bc87e50ce6314464088670c4a18a42b981a903c6009401080e50235012e2ab866d137a262430f861b184606a403182790161011e0178120808300bc0568000805f1fcc00fc7ef00021f6411180470186007c025802f1e6202e461d8041135a0a2458482dd0fe2269c0ec8943131204ca020c02f0002012c00f8407107642d436680470fb2060c4b881570fe2084c5b78b450aae18544de8a9c805f011c025809d0002007c3668407107614d43c287d90186084c0c182231b6225fc3f88c990092269c0668133009e06644c68bd7010201ec618802f08f20104689407b96d62d0403d8a98805f084c0408199009e02741118c3108f20104428802e81032db45a18a9b00f718544de404b8002007c2038ead171200040ca801f080e3ab47e6401f803e01e45c48001003e065403c804b0fe21a0c03d404b803e01e400081950226012c33b8e9100f62314632859d06e5007e00f8b891f9a007e04387d9008e030c10980010fe201d40df801f19b22dec04086ab1705021e0238b9b003700040c989c303061e74347801b1ffe0042023c001008e02163bb800106c2049a038c00106c21b3406f821f0375011e3ec8007008e2dec57982db00e2020c5c186ab17120206000818304461fc403a8079134e01240df866d161625bc4c44071808e00ec5c440478fe201c400f807900f6167424e804680f7007c03c8f310106001c3ec81830cda26244c6898712aa23f45eb811700f62d1404d8b7915e22d545c08087189627dc48a889b205d01ee4c480790002060c111811308022d1466c8c3b1a1501e61208000803f214400f4075993630fc1108c04803f001c00087d903062cfc5b68557003e07545b740718fe2001c00087d90306065406f89a710a2007a01dc0010326037c4e181950f3a00ec0df868f0e46004429880711485007e0248b6b15d6276459f8151169e1bf400f406f80020fec75f406795d62a5c23e8b4e80c32d1c2dc8b34808f16740008059008e0762026caf315b22e0c16d8d8a808f019c03c401f8cda261c08b89f7131223f404d808717862504611895505b6088c4a185690d5a053c0f1875905ea0be43ed86c3076615b40f6809f11622484334801e8047155c49a40018fde0002009c75708ca30dc04340018046004c00040238026018465480138026008c68d81208047060c3f88013020e155c05381a7036e1fcc3ec8197000e0b6c01180151cca1a840b48083015e079408f803700de1aac444889307da0ebc4a988dd11f20bdc677839305e2031413981f911a208da011c12100271fcc3ec87f100a2004c64e80ab0106008c33680470099008e3f987d90026346c0bf8b0905ba02ac7988c3b0446060c3f88d0d1311004e3f880130b3a008c00a849d009b056c6de85a31d89008e009859d093a01d4009c07b0fe61f64028822303061fc40098015010619b44c4898d17ae1a8466c80370046044c7488a070f0a01344a1855701162d040988b42809b02f4355804d1705008e041866d131225540018987022e2f0c11189a70046261c08b89890446250c11d804d15da2ddc7d58c4b017501363558eda802701ec3f987d900a2088c0c187f11e62013433b81131d22004c0408cd91876029420d8c6503222d142ab8943131219b4420889e8103013408983eb1d2219dc03d87f30fb2014411181830fe2037442c80830a2a14cc3368989131a261c4aa88fd18462f5c5e18003168a026c4e68b1f17122bc45bc8b8105060c5c44d808101c603a42cc85d31539013603d8f310fe61f6402882230fe2269c6e180b319b230ec4a18989010a19b43748e31113e01342f3854d05920a640a18aff0122106a03dc5c10a4e3dcc03d859d012a19dc74880130ffa05b420d8c7d01f1025603d80950b4639945aa407b9cca149c58487f319b217047b987d900a2025403d86771d22004c3fe816d083631f40fe80f90cda174c4c48c23163e0ebc0c68a9c80f7060c04a85571cca149c61d87f319b217047b987d900a2088c6e1879318c20a84347865d00f60c2c092866d1312261c4a1811716aa2f2c7c240959cca025205fc67b12a2062447a40478b3a1fc40898ce90556004c20c81f70a82011a03ac7f10d05018600a81f0800b155c47e856f08ba15c461a80871282250c1718005116224840308074817b2c6c4298b7a8157068c2e087a70311027e47e8dd311fa155c2b7845d1c7e08fc04f40058fc611fc002409f8aae23f44a0857100c2389204dc5570c3e39da04ac7f1168902060f38081035a08dc2328c78810f155c2328dfa810b23ac4c48293189a090a039cdbf160d008e5858b5717062bcc011881f18961dec104407193561e7410c809f0db9) (ReplayFast.packedGroup 6 0x211c13740739312261c0b0811700e62c0a043c7f500350096012898880370064021400b8036021a002c01b00090006000800a811f000404740c5800205ba05ec001020502ee00d81528173006c23740b5803617fa058c001040902be00d821c815b00040ba40ab8002057a053c00104c50296000826081430004084409f8002097a04ec00104b9026e000824a812b000412340918002077a045c0011ea102260008eb2810b000409740818036389203fc01b111101f600d894280f700044f8407980022bda03bc001164901d60008adc80e30004551406f80022d2a035c001172101a60008b8680c700045ba405b80022ce2029c00116b500ee0008b7e806b006c416402980022b02010c001161d0066000803516fe018c000803516fe045401a801500523cc401d8b770042056402680191c6201b46a64019803600040c1801504462d442ae804d128626242ff866d165e09d403f81b90032413c06d8780809b00041324035800200d40978001002a2e3401a8037802a408a01ac001006e077c01b802100521f6401a86ed0446014c02d804d0cee171c1c685931cf2038c23c806911d6258463b8c7b03fe1e14422851f107e2bcc1f58c6880d305844228b0a809b016c0298037004200a401a804d131231344228b570ec216b40dc80691669013602980370052060c4228b570aba00043ec8161009a023c128405b80a600dc02d84370c79016e00d8053006e00a43ec80350d561bb40c1822300b626246268845157a2d5c3b081e10aba0a2457982db0fa1016e029803700521f6401a818312aa016c68d804d0aba3bc2026c01b04462114026405b80023d4466988451579014e0008037004200a43ec803500ba016c029801b00021aac376818304462d6c2ae85ff12862ce44c48c4d0b622a8c0dc8069830e050202dc0010fb201745c8818315823ecc02d855d00a62d6a02ec00105ba0b6c587808f15ed016e00d80010d56088c4a18b8d1a362bdc1038238806f00dc017804f802a082a01bc0290fb200bc0ac803700da00d40278989189a16740fd81b906f2183460e800f12a2143a027c01b006e01b400a8009006a1aac37681830446255445681610006302c70283f1003600040ed81e3002a00240c182db05c20bbc41684ed0c4605540f5805b15f6023c5714037802a002401a8159002a2d54059801b044600dc4c48c4d0b62060c2ae80150d561bb402e804f15522a2c2c2806b06c62b7a027c01b0d560b741db889313fe2674542882d0c26015201bc00100361aac0c1895502c2334c5548159011e2ac4553855d209500be000802e806b000401b824a805300040148035002a04ba01ace65005300a4811801c8053000401482470e3a0222014c01d108a21243ec802117122c7c027898900fa00a4092866d00ba2d5433b829f0069013e0b0806e8053176c38d854d009e01a4323829105161f342e581b3005101be00a80b3161101a638d804f0a9a376c323404f8e36176c02a8fbf009e172c13e8d2f05960042031c84516f5015e68d801c80a710dc5c640478002081400e4041800204d201fc79300ad00ee00087d906560b740478b04806f00545c0402f802a2e32012c161161100860008164803b00045c6401b800201da009c223024100063f987ef0036088c01080b50026006c00081e502ae0732009c01b0446008405a801d002600040ca80df1386075c1b18407050a06bc07e40218036088c073801b0446036400981c1014e078409080790036088c06c801303820d2c3eb81bd025a060a00ec01b044600ec000401b8fde1fcc3f8801b00f2007200fc9af199900760238001003616bc090818300261f64061801b0002007416d8b450aae018c13f81950d0600dc017401d80363274578401b8fe61fc43f7801f020e03640de8013038200740cb81b70002029c0c186150aae008400d8075037e02bc0948211023e207c05040218242007e3f787f10306007c00e80070026000401080490046009413f80150fb2336461d802f032631643c983eb081600f428a85310dba1ba43368b450c2a26244c388fd12862f0c08b8b551f0a33c40ff848b062a2bb2017ce311e6201a2012c01f002a2dba010c063003d00763f987ef003a0a94000801d005e00841e783fb029a01bc0128363070a22ec19690130886073c168826c8043060c01780210092000400e80131876101c78787f110e61f641428c5900461e143cc80c303023cc471880cd0cda01ec0408989131a261c115894317ae045c8308c9505c23f7c1c18c47026d00be00a801c8043000401d801d8fde00bc00981c1014e1fcc06c81e1024200043668407107614d40c181bd0026070464c87f100ea03344d38107037e02d430a811f06960b7461740138002010400981d7039a065403840138fde004c02080010042007402987f3000e02140948ae7159a09fc2d787f1032a0b6c61d89a7007d021602980130002008400e8041000e060c2ae80d504fe1fc40ca8c3b19b2048401fc059007d014e0098c9d0043004c02087f3004200545aa40218026014c0c180150aba00040208007010a012413f8cd91876008401f819318b2071425c403f9e62227c03440218026014c0c18015000209fc61d8cd90fb21fc402080850092001c2ae82d3045e129c39a8c8b0dca112401f808b0042270c0c98db70021))) (q (ReplayFast.packedGroup 6 0xc0478d77030603740ec866d130e045c05988470012025c0334011908a00240018015020a02c4042809b157a27a4200800b00562bcc57f876116ae1e14054400f8032003c1058019001e0054048400f80060024009800f0042100405b8001003e005c00880231a4220ea011c01504820212005c3fd04ce0002004c00900160242000cebb000100864608000803f42c4000401786060002009c3c9000100460f78000801f0db4000400b802a007400a820b001300043fb80030012002c000836f0792060c46084011d760a040518303087a035c0d780168017000400180090792100402280848013000400180f50002000c1b783c909b2001e00082d30792230420088bc8007001c0488003000e002400a820b0059002600380910006002400380150491002600380910002002405f82a880130104003c007000600246bb8051001e2eac005400f8006001c0048051108e00c2005c84500b1002601e8001021e001c0c18003001201ec010803b00523174019801901c60404031806f004602940298615054e197c49b88fd017a15bc02d845d010a00e400980151e6100260038003001200cc005884500b9002e0018007001200cc00a822906822bc2004c007000600242038003065e0462004c847007d001e00087f70006001c00580550022003c001800b000e3dfc0c180550032011c30e8557002a065403680250012013c4ac8057151d003e001800b000e015442380348017002c01b8085001700040138019000e060c111801f01261fdc807800f004200ec037806900f2016c03182e30015003e8078183013e003c04e8847009a028459f804b16590046422808c800f0004008818f000d004600880490109004625e8d470022101c3cc883a80bb2bcc1a08abc80b32a7c1ab8abc80af0d0c571402980520d0403c405580f20d0c038405180520d5c038402d80ee0d4c01440138026088c47e894100fa3adc04082eb05d200b2027ca9b06862bba023cae506862a4201fcab506822baa01acaeb06862a5a018cab506ae2a5a00dc0011ffa09ea001c003003600c40488085030a0072018c02f003700c400d820a8063006c0018195204500960ac8058803f065401f401b8006005473281c6801f18740124003801e007c01880530006008400d80710b62060c2ae806b00d21bcc02b807901d60b8c111866d1312261c01a807c8063003c001801b009e024200fc003001e01a4010801b012201ac03d8183008e0124018805b00f2007c029400f80021fdc00740359786045c0bb40318372174c018400f8006041400180830032006c00780350006006400d8183009221145bd8b8316162d1c5798b3500c21874025c55705c602ea024c00103720dbc2038287137100d600180830032006c023800f806a211400180830032060c1118b7b17062c2c5a3827115e61aac2ab866d05c6003a01ac00103060d642038db1050e022c21f83ad108a2d1c138861d0cda244c01a4047800202640138032803f0b8c00f40378482025200dc08500070054001801c801f01fc4c3400380021fdc001400d822a1bb40554003802a082c0018e31113e01b404e80031c62227c03686ed108e2daa001c0151702006401b80030cda05640ec800f00b1000e00a8009003200dc0068bab1e62060c1118989130e255447e8047000601240ac802300fe2c241718a8915ca2a9c501801a80932eac00a800f02b2017a006c22300da024c0fb866d0002024c169836d175600547988183131226344aa8bd7008e302c0e9800d03fe1b543c281c2808f2c145768ca7168100f63fb8000803716f411185570c3a107c05c80c1019100663fc800080270bb4000c0130122000409082410035000600d8001030a004c04a40018026012403d807500d201ac379805d030600f4029855d0002030c01480190d6a011c03c804b0cda367c052404b840e088c4c4898700ca01f45e1878703160c62003c0b1012900060098183009200f4029855d003601d402e806b00d21bcc03d8223045e011c003807900321ad400f805b00021fd403880a500de19b402589890d6601f200fc6f30b5a007c119866c808f01240098046809f10dc00e40498036004c4228241171100061bc87f5000100f6009801b086e0252015c4010225006e0428013802600540e8801b00a2048200dc01b00262eac003401b8026005400d802b0241006e00a81210026001c2038015011e0744197834f01860b4c23d8089015a2a7416981570d9a0344801803c802700540098015003a006c02740258c2e2cfa00dc043003600ba00fc6f70169006e01281ab004a056400d81d1002a060c043802300e601540ec804916a62d0c5778a9b1572187416d80cb01d626f400f8231046a3b92024c023168a2a740248aba80ab00540578b80801f06e42a685e700aa413c4e085650cf625440079016815f00545a289e50d062d545788abb00be0b6c37c904f0cda19744a88295015d01ce043802503a200540c180b300e6024e5fc860c80bf2e044f28b5515e22ccc37d8abb0b5a017c3364073968a2a742de8b09168a059c5294025802a00dc00e401b802a0484754808702b200540e8801b003a2eac01240498c3a024a012c407002a023c0c1804900e60094393866d108e027404f86f9167e2ad452b82d3152e3b74372803d0d9901ce02480730cda) (q (ReplayFast.packedGroup 3 0x24400080230241000e021800180020024001803d014d000e001800500062b140034009807a003c0038001000600441094007807a0004004800d0002227c7188083000601b40034009800200ec3768068800b02cc0204001807a0024001800100e200ec00c806f0b7a004c0488085032a023c0348055189a262401d86ab0012000c010813f080201c403785bd0076088c00e800b192200744a0818300de018c06286150cba198432f86631db20014029801b00f1004e0178001800600040098105010a10042e0401181662b1402040018006003c0088013020a02142008001038620f429a82b50f55004e00c8009001e) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h58 h64 h122 h127
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3003 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z902,Z3945,Z902,Z902⟩,(R u127 Z1564 127),Z2301⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3373,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,(R u127 Z2422 127)⟩,⟨⟨Z510,Z3609,Z510,Z510⟩,⟨(R u122 Z1315 122),Z4081,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u70 Z1938 70),Z2660⟩,⟨⟨Z686,Z3840,Z686,Z686⟩,⟨Z1423,(R Z4153 u53 53),Z1423,Z1423⟩,Z2179,Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3158,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3961,Z937,Z937⟩,Z1595,Z2337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3427,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1124 7),Z4029,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1794,Z2483⟩,⟨⟨Z554,Z3665,Z554,Z554⟩,⟨Z1354,Z4098,Z1354,Z1354⟩,Z1979,Z2682⟩,⟨⟨Z735,Z3895,Z735,Z735⟩,Z1468,Z2225,Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u127 (R Z3262 u123 123) 127) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z3979,Z977,Z977⟩,(R Z1636 u128 128),Z2365⟩,⟨⟨Z425,Z3500,Z425,Z425⟩,⟨Z1181,Z4046,Z1181,Z1181⟩,Z1835,(R Z2565 u58 58)⟩,⟨⟨Z586,Z3733,Z586,Z586⟩,⟨Z1384,Z4116,Z1384,Z1384⟩,Z2042,Z2729⟩,⟨⟨Z792,Z3911,Z792,Z792⟩,Z1494,Z2241,Z2895⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3321,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1037,Z3995,Z1037,Z1037⟩,Z1705,Z2384⟩,⟨⟨Z472,Z3566,Z472,Z472⟩,⟨(R u57 Z1226 57),Z4064,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z635 6),Z3786,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1406,Z4134,Z1406,Z1406⟩,(R u57 Z2080 57),(R Z2777 u53 53)⟩,⟨⟨Z860,Z3927,Z860,Z860⟩,Z1528,Z2264,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,Z3949,Z911,Z911⟩,(R u127 Z1569 127),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z308 71),Z3380,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),Z4017,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1768,Z2430⟩,⟨⟨Z522,Z3617,Z522,Z522⟩,⟨Z1330,(R Z4085 u53 53),Z1330,Z1330⟩,(R u70 Z1946 70),Z2664⟩,⟨⟨(R u7 Z703 7),Z3859,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1431,(R Z4158 u53 53),Z1431,Z1431⟩,Z2193,Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3174 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z3965,Z947,Z947⟩,(R u64 Z1603 64),Z2342⟩,⟨⟨Z368,Z3437,Z368,Z368⟩,⟨(R u71 Z1139 71),Z4034,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,(R Z2487 u128 128)⟩,⟨⟨Z560,Z3707,Z560,Z560⟩,⟨(R (R Z1372 u89 89) u123 123),Z4103,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1994 71),Z2686⟩,⟨⟨Z763,Z3899,Z763,Z763⟩,(R (R Z1479 u89 89) u125 125),Z2229,(R u127 Z2850 127)⟩⟩,⟨⟨⟨Z163,(R u64 Z3277 64),Z163,Z163⟩,⟨Z990,Z3983,Z990,Z990⟩,(R u1 Z1644 1),Z2369⟩,⟨⟨Z434,Z3509,Z434,Z434⟩,⟨Z1196,Z4051,Z1196,Z1196⟩,Z1846,Z2594⟩,⟨⟨Z599,Z3749,Z599,Z599⟩,⟨Z1388,Z4120,Z1388,Z1388⟩,Z2049,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3915,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1508,Z2251,Z2908⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3327,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1048,Z3999,Z1048,Z1048⟩,Z1720,Z2393⟩,⟨⟨Z480,Z3572,Z480,Z480⟩,⟨(R u57 Z1234 57),Z4068,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1895,Z2647⟩,⟨⟨(R u6 Z653 6),Z3813,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1410,Z4138,Z1410,Z1410⟩,Z2126,Z2783⟩,⟨⟨Z872,Z3931,Z872,Z872⟩,Z1533,Z2268,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3076 u58 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z3953,Z922,Z922⟩,(R u127 Z1573 127),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),Z4021,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1774,(R u64 Z2449 64)⟩,⟨⟨Z529,Z3645,Z529,Z529⟩,⟨Z1339,Z4090,Z1339,Z1339⟩,(R u70 Z1951 70),Z2674⟩,⟨⟨(R u71 Z720 71),Z3864,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1445,Z4163,Z1445,Z1445⟩,Z2214,Z2836⟩⟩,⟨⟨⟨Z88,(R u122 Z3202 122),Z88,Z88⟩,⟨Z955,(R Z3969 u53 53),Z955,Z955⟩,Z1616,Z2356⟩,⟨⟨(R u1 Z379 1),Z3445,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4038,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1822,(R u57 Z2502 57)⟩,⟨⟨Z571,Z3713,Z571,Z571⟩,⟨Z1376,Z4107,Z1376,Z1376⟩,(R u71 Z2002 71),Z2690⟩,⟨⟨Z772,Z3903,Z772,Z772⟩,Z1485,Z2233,Z2863⟩⟩,⟨⟨⟨Z189,(R u64 Z3281 64),Z189,Z189⟩,⟨Z1000,Z3987,Z1000,Z1000⟩,(R u65 Z1673 65),Z2376⟩,⟨⟨Z443,Z3517,Z443,Z443⟩,⟨Z1204,Z4055,Z1204,Z1204⟩,Z1850,Z2610⟩,⟨⟨Z612,Z3763,Z612,Z612⟩,⟨Z1392,Z4125,Z1392,Z1392⟩,Z2060,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3919,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1514,Z2255,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3337,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z4003,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1733,(R u127 Z2411 127)⟩,⟨⟨Z493,Z3578,Z493,Z493⟩,⟨Z1286,(R Z4072 u53 53),Z1286,Z1286⟩,(R u6 Z1912 6),Z2651⟩,⟨⟨(R u70 Z668 70),Z3826,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1414,Z4143,Z1414,Z1414⟩,(R Z2140 u58 58),Z2791⟩,⟨⟨Z884,Z3935,Z884,Z884⟩,Z1540,Z2273,(R u122 (R u121 Z2978 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3103 u123 123) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z3957,Z928,Z928⟩,(R u127 Z1579 127),Z2333⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3417,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1116 7),Z4025,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1780,Z2468⟩,⟨⟨Z550,Z3653,Z550,Z550⟩,⟨Z1346,Z4094,Z1346,Z1346⟩,(R u7 Z1967 7),Z2678⟩,⟨⟨(R u71 Z727 71),Z3874,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1454,(R Z2221 u123 123),(R u127 Z2840 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z3973,Z973,Z973⟩,Z1624,Z2360⟩,⟨⟨(R u65 Z405 65),Z3471,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z4042,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,Z2548⟩,⟨⟨Z577,Z3719,Z577,Z577⟩,⟨Z1380,Z4111,Z1380,Z1380⟩,Z2019,Z2694⟩,⟨⟨Z784,Z3907,Z784,Z784⟩,Z1490,Z2237,Z2886⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3317,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z3991,Z1004,Z1004⟩,Z1695,Z2380⟩,⟨⟨Z460,Z3545,Z460,Z460⟩,⟨Z1214,Z4059,Z1214,Z1214⟩,(R (R Z1877 u5 5) u53 53),Z2619⟩,⟨⟨Z625,Z3780,Z625,Z625⟩,⟨Z1402,Z4129,Z1402,Z1402⟩,(R u57 Z2072 57),Z2766⟩,⟨⟨Z850,Z3923,Z850,Z850⟩,Z1519,Z2259,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3352,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),Z4007,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2415⟩,⟨⟨Z503,Z3593,Z503,Z503⟩,⟨(R Z1293 u58 58),Z4077,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1923 6),Z2656⟩,⟨⟨(R u70 Z676 70),Z3833,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1418,(R Z4148 u53 53),Z1418,Z1418⟩,(R u122 Z2155 122),Z2800⟩,⟨⟨Z895,Z3941,Z895,Z895⟩,(R Z1559 u63 63),Z2292,(R u122 (R u121 Z2982 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3013 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z903,Z3946,Z903,Z903⟩,Z1565,Z2304⟩,⟨⟨(R u71 Z301 71),Z3375,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,(R u127 Z2424 127)⟩,⟨⟨Z516,Z3610,Z516,Z516⟩,⟨(R Z1316 u89 89),Z4082,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1940 70),Z2661⟩,⟨⟨(R u7 Z694 7),Z3841,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1424,Z4154,Z1424,Z1424⟩,Z2185,Z2805⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 Z3160 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z3962,Z939,Z939⟩,(R u64 Z1596 64),Z2339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3432,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1127 7),Z4030,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1795,(R Z2484 u128 128)⟩,⟨⟨Z555,Z3666,Z555,Z555⟩,⟨Z1365,Z4099,Z1365,Z1365⟩,(R u71 Z1988 71),Z2683⟩,⟨⟨Z739,Z3896,Z739,Z739⟩,(R (R Z1476 u89 89) u125 125),Z2226,(R u127 Z2846 127)⟩⟩,⟨⟨⟨Z141,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z141,Z141⟩,⟨Z978,Z3980,Z978,Z978⟩,(R Z1637 u128 128),Z2366⟩,⟨⟨Z428,Z3501,Z428,Z428⟩,⟨Z1187,Z4048,Z1187,Z1187⟩,Z1837,(R Z2567 u58 58)⟩,⟨⟨Z590,Z3735,Z590,Z590⟩,⟨Z1385,Z4117,Z1385,Z1385⟩,Z2043,Z2730⟩,⟨⟨(R u1 Z798 1),Z3912,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2242,Z2897⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3322,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1039,Z3996,Z1039,Z1039⟩,Z1707,Z2386⟩,⟨⟨Z474,Z3568,Z474,Z474⟩,⟨(R u57 Z1229 57),Z4065,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1889,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3789,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1407,(R Z4135 u53 53),Z1407,Z1407⟩,(R u57 Z2081 57),Z2780⟩,⟨⟨Z863,Z3928,Z863,Z863⟩,Z1529,Z2265,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3069 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z3950,Z913,Z913⟩,(R u127 Z1570 127),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z309 71),Z3382,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1099 70),Z4018,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1769,Z2435⟩,⟨⟨Z525,Z3619,Z525,Z525⟩,⟨Z1332,Z4086,Z1332,Z1332⟩,(R u70 Z1947 70),Z2665⟩,⟨⟨(R u7 Z704 7),Z3861,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1434,(R Z4159 u53 53),Z1434,Z1434⟩,Z2194,Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3178,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z949,Z3966,Z949,Z949⟩,(R u64 Z1607 64),Z2346⟩,⟨⟨(R u1 Z370 1),Z3439,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),Z4035,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1810,(R u57 Z2490 57)⟩,⟨⟨Z564,Z3708,Z564,Z564⟩,⟨(R Z1373 u123 123),Z4104,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1997 71),Z2687⟩,⟨⟨Z766,Z3900,Z766,Z766⟩,(R (R Z1480 u89 89) u125 125),Z2230,Z2855⟩⟩,⟨⟨⟨Z164,(R u64 Z3278 64),Z164,Z164⟩,⟨Z994,Z3984,Z994,Z994⟩,(R u1 Z1658 1),Z2371⟩,⟨⟨Z437,Z3512,Z437,Z437⟩,⟨Z1198,Z4052,Z1198,Z1198⟩,Z1847,Z2597⟩,⟨⟨(R Z601 u5 5),Z3756,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1389,Z4121,Z1389,Z1389⟩,Z2051,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3916,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,Z2252,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3331,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1051 u69 69),Z4000,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1721,Z2395⟩,⟨⟨Z484,Z3574,Z484,Z484⟩,⟨(R u57 Z1235 57),Z4069,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1900 u69 69),Z2648⟩,⟨⟨(R u70 Z661 70),Z3816,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1411,Z4140,Z1411,Z1411⟩,Z2132,Z2787⟩,⟨⟨Z873,Z3932,Z873,Z873⟩,Z1534,Z2269,(R u122 (R u121 Z2975 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3092 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z3954,Z924,Z924⟩,(R u127 Z1575 127),Z2329⟩,⟨⟨(R u71 Z313 71),Z3410,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,Z4022,Z1105,Z1105⟩,Z1775,(R u64 Z2451 64)⟩,⟨⟨Z533,Z3647,Z533,Z533⟩,⟨Z1342,Z4091,Z1342,Z1342⟩,Z1952,Z2675⟩,⟨⟨(R u71 Z721 71),Z3866,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1450,Z4165,Z1450,Z1450⟩,(R (R Z2217 u105 105) u123 123),(R u127 Z2837 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3204,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z3970 u53 53),Z958,Z958⟩,Z1618,Z2357⟩,⟨⟨Z391,Z3446,Z391,Z391⟩,⟨(R u71 Z1150 71),Z4039,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1823,(R u57 Z2503 57)⟩,⟨⟨Z574,Z3715,Z574,Z574⟩,⟨Z1377,(R Z4108 u53 53),Z1377,Z1377⟩,(R u71 Z2003 71),Z2691⟩,⟨⟨Z775,Z3904,Z775,Z775⟩,Z1486,Z2234,(R u64 Z2867 64)⟩⟩,⟨⟨⟨Z190,(R u64 Z3282 64),Z190,Z190⟩,⟨Z1001,Z3988,Z1001,Z1001⟩,(R u65 Z1679 65),Z2377⟩,⟨⟨Z450,Z3519,Z450,Z450⟩,⟨Z1207,Z4056,Z1207,Z1207⟩,Z1851,Z2615⟩,⟨⟨Z613,Z3775,Z613,Z613⟩,⟨Z1393,Z4126,Z1393,Z1393⟩,Z2061,Z2753⟩,⟨⟨Z845,Z3920,Z845,Z845⟩,Z1516,Z2256,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3339,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1741,Z2412⟩,⟨⟨Z495,Z3579,Z495,Z495⟩,⟨Z1290,Z4073,Z1290,Z1290⟩,(R u6 Z1915 6),Z2652⟩,⟨⟨(R u70 Z670 70),Z3827,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1415,Z4144,Z1415,Z1415⟩,(R Z2141 u58 58),Z2792⟩,⟨⟨Z886,Z3936,Z886,Z886⟩,Z1545,Z2275,(R u122 (R u121 Z2979 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3111 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3958,Z929,Z929⟩,Z1581,Z2334⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3422,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1118 7),Z4026,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,Z2470⟩,⟨⟨Z551,Z3656,Z551,Z551⟩,⟨Z1347,Z4095,Z1347,Z1347⟩,(R u7 Z1976 7),Z2679⟩,⟨⟨(R u71 Z729 71),Z3875,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,(R (R Z2222 u105 105) u123 123),(R u127 Z2841 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z3974,Z974,Z974⟩,Z1627,Z2361⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3488,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1156 71),(R Z4043 u53 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1830,Z2560⟩,⟨⟨Z578,Z3721,Z578,Z578⟩,⟨Z1381,Z4113,Z1381,Z1381⟩,Z2028,Z2695⟩,⟨⟨Z786,Z3908,Z786,Z786⟩,Z1491,Z2238,Z2888⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3318,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1006,Z3992,Z1006,Z1006⟩,Z1696,Z2381⟩,⟨⟨Z463,Z3548,Z463,Z463⟩,⟨(R u57 Z1220 57),Z4060,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1881,Z2639⟩,⟨⟨(R Z627 u69 69),Z3782,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1403,Z4130,Z1403,Z1403⟩,(R u57 Z2074 57),Z2770⟩,⟨⟨Z854,Z3924,Z854,Z854⟩,Z1520,Z2260,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3353,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1076 6),Z4008,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1748,(R u127 Z2416 127)⟩,⟨⟨Z504,Z3596,Z504,Z504⟩,⟨(R Z1295 u58 58),Z4078,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1924 6),Z2657⟩,⟨⟨(R u70 Z677 70),Z3835,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1419,Z4149,Z1419,Z1419⟩,Z2161,Z2801⟩,⟨⟨Z896,Z3942,Z896,Z896⟩,Z1561,Z2297,(R u122 Z2998 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3014 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,Z3947,Z905,Z905⟩,Z1566,Z2306⟩,⟨⟨(R u71 Z302 71),Z3376,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1093 70),Z4015,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,(R u127 Z2425 127)⟩,⟨⟨Z519,Z3613,Z519,Z519⟩,⟨Z1322,Z4083,Z1322,Z1322⟩,(R u70 Z1941 70),Z2662⟩,⟨⟨(R u7 Z697 7),Z3854,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1427,Z4155,Z1427,Z1427⟩,Z2191,Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u64 Z3172 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3963,Z942,Z942⟩,(R u64 Z1597 64),Z2340⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3433,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1129 7),Z4032,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1798,(R Z2485 u128 128)⟩,⟨⟨Z558,Z3670,Z558,Z558⟩,⟨(R (R Z1370 u89 89) u123 123),Z4100,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨Z758,Z3897,Z758,Z758⟩,(R (R Z1477 u89 89) u125 125),Z2227,(R u127 Z2847 127)⟩⟩,⟨⟨⟨Z161,(R u64 Z3275 64),Z161,Z161⟩,⟨Z981,Z3981,Z981,Z981⟩,(R Z1638 u128 128),Z2367⟩,⟨⟨Z431,Z3503,Z431,Z431⟩,⟨Z1191,Z4049,Z1191,Z1191⟩,Z1839,Z2586⟩,⟨⟨Z592,Z3737,Z592,Z592⟩,⟨Z1386,(R Z4118 u53 53),Z1386,Z1386⟩,Z2045,Z2736⟩,⟨⟨(R u1 Z800 1),Z3913,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1505,Z2243,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3323,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1041,Z3997,Z1041,Z1041⟩,Z1710,Z2387⟩,⟨⟨Z477,Z3569,Z477,Z477⟩,⟨(R u57 Z1231 57),Z4066,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1890,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3791,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1408,Z4136,Z1408,Z1408⟩,(R u57 Z2083 57),Z2781⟩,⟨⟨Z866,(R Z3929 u53 53),Z866,Z866⟩,Z1530,Z2266,(R (R u57 Z2929 57) u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3070 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z3951,Z916,Z916⟩,Z1571,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3384,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),Z4019,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1772,(R u64 Z2438 64)⟩,⟨⟨Z526,Z3620,Z526,Z526⟩,⟨Z1334,Z4087,Z1334,Z1334⟩,(R u70 Z1949 70),Z2666⟩,⟨⟨(R u71 Z714 71),Z3862,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1436,(R Z4160 u53 53),Z1436,Z1436⟩,Z2195,(R u127 Z2834 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3183 u58 58),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,Z3967,Z950,Z950⟩,Z1608,Z2348⟩,⟨⟨(R u1 Z373 1),Z3441,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),Z4036,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1820,(R u57 Z2496 57)⟩,⟨⟨Z566,Z3710,Z566,Z566⟩,⟨(R (R Z1374 u89 89) u123 123),Z4105,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1999 71),Z2688⟩,⟨⟨Z769,Z3901,Z769,Z769⟩,Z1481,Z2231,Z2859⟩⟩,⟨⟨⟨Z187,(R u64 Z3279 64),Z187,Z187⟩,⟨Z998,Z3985,Z998,Z998⟩,(R u1 Z1659 1),Z2372⟩,⟨⟨Z440,Z3514,Z440,Z440⟩,⟨Z1200,Z4053,Z1200,Z1200⟩,Z1848,Z2598⟩,⟨⟨(R Z602 u5 5),Z3759,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1390,Z4123,Z1390,Z1390⟩,Z2054,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3917,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,Z2253,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3333,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1730,Z2409⟩,⟨⟨Z486,Z3575,Z486,Z486⟩,⟨Z1269,Z4070,Z1269,Z1269⟩,(R Z1901 u69 69),Z2649⟩,⟨⟨(R u70 Z664 70),Z3817,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1412,Z4141,Z1412,Z1412⟩,Z2135,Z2788⟩,⟨⟨Z875,Z3933,Z875,Z875⟩,Z1535,Z2271,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3093 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3955,Z925,Z925⟩,(R u127 Z1576 127),Z2330⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3412,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1110,Z4023,Z1110,Z1110⟩,Z1777,Z2457⟩,⟨⟨Z534,Z3651,Z534,Z534⟩,⟨Z1344,Z4092,Z1344,Z1344⟩,Z1958,Z2676⟩,⟨⟨(R u71 Z723 71),Z3868,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1451,(R (R Z2219 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3208 u125 125) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z967,Z3971,Z967,Z967⟩,Z1619,Z2358⟩,⟨⟨(R u65 Z396 65),Z3469,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z4040,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1824,Z2541⟩,⟨⟨Z575,Z3716,Z575,Z575⟩,⟨Z1378,Z4109,Z1378,Z1378⟩,(R u71 Z2004 71),Z2692⟩,⟨⟨Z777,Z3905,Z777,Z777⟩,Z1487,Z2235,(R u64 Z2868 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 Z3283 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z3989,Z1002,Z1002⟩,(R (R Z1687 u105 105) u113 113),Z2378⟩,⟨⟨Z451,Z3522,Z451,Z451⟩,⟨Z1210,Z4057,Z1210,Z1210⟩,Z1852,Z2616⟩,⟨⟨Z616,Z3776,Z616,Z616⟩,⟨Z1394,(R Z4127 u53 53),Z1394,Z1394⟩,(R u57 Z2067 57),Z2764⟩,⟨⟨Z847,Z3921,Z847,Z847⟩,Z1517,Z2257,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3341,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1067 6),(R Z4005 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1744,Z2413⟩,⟨⟨Z500,Z3589,Z500,Z500⟩,⟨(R Z1291 u58 58),Z4074,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1918 6),Z2653⟩,⟨⟨(R u70 Z673 70),Z3828,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1416,Z4145,Z1416,Z1416⟩,(R Z2142 u58 58),Z2793⟩,⟨⟨Z892,Z3939,Z892,Z892⟩,Z1546,Z2276,(R u122 (R u121 Z2980 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3112 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z3959,Z931,Z931⟩,Z1587,Z2335⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3424,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1120 7),(R Z4027 u53 53),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,Z2479⟩,⟨⟨Z552,Z3658,Z552,Z552⟩,⟨Z1348,Z4096,Z1348,Z1348⟩,(R u7 Z1977 7),Z2680⟩,⟨⟨(R u71 Z730 71),Z3876,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,Z2223,(R u127 Z2843 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,Z3975,Z975,Z975⟩,Z1634,Z2362⟩,⟨⟨Z421,Z3491,Z421,Z421⟩,⟨Z1158,Z4044,Z1158,Z1158⟩,Z1831,(R Z2562 u58 58)⟩,⟨⟨Z579,Z3722,Z579,Z579⟩,⟨Z1382,Z4114,Z1382,Z1382⟩,Z2038,Z2697⟩,⟨⟨Z787,Z3909,Z787,Z787⟩,Z1492,Z2239,Z2891⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3319,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1025 u5 5),Z3993,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,Z2382⟩,⟨⟨Z468,Z3563,Z468,Z468⟩,⟨(R u57 Z1223 57),Z4061,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1883,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3783,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1404,Z4132,Z1404,Z1404⟩,(R u57 Z2076 57),Z2771⟩,⟨⟨Z856,Z3925,Z856,Z856⟩,Z1522,Z2261,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3355,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1077 6),Z4009,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1749,(R u127 Z2418 127)⟩,⟨⟨Z506,Z3598,Z506,Z506⟩,⟨Z1312,Z4079,Z1312,Z1312⟩,(R u6 Z1925 6),Z2658⟩,⟨⟨(R u70 Z679 70),Z3837,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1420,Z4150,Z1420,Z1420⟩,(R Z2165 u105 105),Z2802⟩,⟨⟨Z897,Z3943,Z897,Z897⟩,Z1562,Z2299,(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3015 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z3948,Z907,Z907⟩,(R u127 Z1567 127),Z2311⟩,⟨⟨(R u71 Z303 71),Z3378,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1095 70),Z4016,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,(R u127 Z2427 127)⟩,⟨⟨Z521,Z3615,Z521,Z521⟩,⟨Z1328,Z4084,Z1328,Z1328⟩,(R u70 Z1944 70),Z2663⟩,⟨⟨(R u7 Z701 7),Z3858,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1428,Z4156,Z1428,Z1428⟩,Z2192,Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u64 Z3173 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z3964,Z945,Z945⟩,Z1601,Z2341⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3436,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1130 7),Z4033,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,(R Z2486 u128 128)⟩,⟨⟨Z559,Z3680,Z559,Z559⟩,⟨(R (R Z1371 u89 89) u123 123),Z4102,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2685⟩,⟨⟨Z761,Z3898,Z761,Z761⟩,(R Z1478 u125 125),Z2228,(R u127 Z2849 127)⟩⟩,⟨⟨⟨Z162,(R u64 Z3276 64),Z162,Z162⟩,⟨Z986,Z3982,Z986,Z986⟩,(R Z1639 u128 128),Z2368⟩,⟨⟨Z433,Z3508,Z433,Z433⟩,⟨Z1194,Z4050,Z1194,Z1194⟩,Z1842,(R Z2590 u113 113)⟩,⟨⟨Z596,Z3739,Z596,Z596⟩,⟨Z1387,Z4119,Z1387,Z1387⟩,Z2048,Z2742⟩,⟨⟨(R u1 Z804 1),Z3914,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1507,Z2250,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3324,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1045,Z3998,Z1045,Z1045⟩,Z1716,Z2389⟩,⟨⟨Z478,Z3570,Z478,Z478⟩,⟨(R u57 Z1232 57),Z4067,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1892,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3792,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1409,Z4137,Z1409,Z1409⟩,Z2117,Z2782⟩,⟨⟨Z868,(R Z3930 u53 53),Z868,Z868⟩,Z1532,Z2267,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3071 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z3952,Z919,Z919⟩,Z1572,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),Z4020,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1773,(R u64 Z2445 64)⟩,⟨⟨Z527,Z3641,Z527,Z527⟩,⟨Z1336,Z4088,Z1336,Z1336⟩,(R u70 Z1950 70),Z2667⟩,⟨⟨(R u71 Z717 71),Z3863,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1440,Z4162,Z1440,Z1440⟩,Z2196,Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3201 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z3968,Z951,Z951⟩,Z1615,Z2353⟩,⟨⟨(R u1 Z376 1),Z3443,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1146 71),Z4037,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1821,(R u57 Z2497 57)⟩,⟨⟨Z570,Z3712,Z570,Z570⟩,⟨Z1375,Z4106,Z1375,Z1375⟩,(R u71 Z2000 71),Z2689⟩,⟨⟨Z771,Z3902,Z771,Z771⟩,Z1482,Z2232,Z2862⟩⟩,⟨⟨⟨Z188,(R u64 Z3280 64),Z188,Z188⟩,⟨Z999,Z3986,Z999,Z999⟩,(R u65 Z1670 65),Z2374⟩,⟨⟨Z442,Z3515,Z442,Z442⟩,⟨Z1202,Z4054,Z1202,Z1202⟩,Z1849,Z2604⟩,⟨⟨Z609,Z3762,Z609,Z609⟩,⟨Z1391,Z4124,Z1391,Z1391⟩,Z2059,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3918,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1511,Z2254,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3335,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4002,Z1057,Z1057⟩,Z1731,Z2410⟩,⟨⟨Z490,Z3577,Z490,Z490⟩,⟨Z1274,Z4071,Z1274,Z1274⟩,(R Z1902 u69 69),Z2650⟩,⟨⟨(R u70 Z667 70),Z3823,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1413,(R Z4142 u53 53),Z1413,Z1413⟩,(R Z2138 u58 58),Z2790⟩,⟨⟨Z882,Z3934,Z882,Z882⟩,Z1539,Z2272,(R u122 (R u121 Z2977 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 Z3094 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z3956,Z926,Z926⟩,(R u127 Z1578 127),Z2332⟩,⟨⟨Z315,Z3415,Z315,Z315⟩,⟨(R u7 Z1113 7),Z4024,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1778,Z2462⟩,⟨⟨Z537,Z3652,Z537,Z537⟩,⟨Z1345,Z4093,Z1345,Z1345⟩,(R u7 Z1965 7),Z2677⟩,⟨⟨(R u71 Z726 71),Z3873,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1453,(R (R Z2220 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u127 Z3257 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z3972,Z972,Z972⟩,Z1621,Z2359⟩,⟨⟨(R u65 Z399 65),Z3470,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),Z4041,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1825,Z2547⟩,⟨⟨Z576,Z3718,Z576,Z576⟩,⟨Z1379,Z4110,Z1379,Z1379⟩,Z2011,Z2693⟩,⟨⟨Z781,Z3906,Z781,Z781⟩,Z1488,Z2236,Z2882⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u64 Z3284 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z3990,Z1003,Z1003⟩,Z1693,Z2379⟩,⟨⟨Z459,Z3524,Z459,Z459⟩,⟨Z1212,(R Z4058 u53 53),Z1212,Z1212⟩,(R (R Z1875 u5 5) u53 53),Z2618⟩,⟨⟨Z622,Z3778,Z622,Z622⟩,⟨Z1395,Z4128,Z1395,Z1395⟩,(R u57 Z2070 57),Z2765⟩,⟨⟨Z849,Z3922,Z849,Z849⟩,Z1518,Z2258,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3351,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1073 6),(R Z4006 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1745,(R u127 Z2414 127)⟩,⟨⟨Z501,Z3591,Z501,Z501⟩,⟨(R Z1292 u58 58),Z4075,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1920 6),Z2655⟩,⟨⟨(R u70 Z674 70),Z3830,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1417,Z4147,Z1417,Z1417⟩,(R Z2143 u58 58),Z2794⟩,⟨⟨Z894,Z3940,Z894,Z894⟩,(R Z1558 u63 63),Z2283,(R u122 (R u121 Z2981 121) 122)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3124 57),Z35,Z35⟩,⟨Z933,Z3960,Z933,Z933⟩,(R u64 Z1591 64),Z2336⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3425,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1122 7),Z4028,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,(R Z2482 u128 128)⟩,⟨⟨Z553,Z3663,Z553,Z553⟩,⟨Z1353,(R Z4097 u53 53),Z1353,Z1353⟩,(R u7 Z1978 7),Z2681⟩,⟨⟨(R u71 Z732 71),Z3881,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,Z2224,Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z3976,Z976,Z976⟩,(R Z1635 u128 128),Z2363⟩,⟨⟨Z424,Z3498,Z424,Z424⟩,⟨Z1163,Z4045,Z1163,Z1163⟩,Z1833,(R Z2563 u58 58)⟩,⟨⟨Z580,Z3724,Z580,Z580⟩,⟨Z1383,Z4115,Z1383,Z1383⟩,Z2039,Z2699⟩,⟨⟨Z789,Z3910,Z789,Z789⟩,Z1493,Z2240,Z2892⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3320,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3994,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1704,Z2383⟩,⟨⟨Z469,Z3564,Z469,Z469⟩,⟨(R u57 Z1225 57),Z4063,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1884,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z633,Z3784,Z633,Z633⟩,⟨Z1405,Z4133,Z1405,Z1405⟩,(R u57 Z2078 57),(R Z2776 u53 53)⟩,⟨⟨Z858,Z3926,Z858,Z858⟩,Z1523,Z2262,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3372,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1086 70),Z4010,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,(R u127 Z2420 127)⟩,⟨⟨Z507,Z3602,Z507,Z507⟩,⟨(R u122 Z1314 122),Z4080,(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R u70 Z1935 70),Z2659⟩,⟨⟨Z682,Z3839,Z682,Z682⟩,⟨Z1421,Z4151,Z1421,Z1421⟩,Z2170,Z2803⟩,⟨⟨Z898,Z3944,Z898,Z898⟩,Z1563,Z2300,(R u57 Z3002 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
