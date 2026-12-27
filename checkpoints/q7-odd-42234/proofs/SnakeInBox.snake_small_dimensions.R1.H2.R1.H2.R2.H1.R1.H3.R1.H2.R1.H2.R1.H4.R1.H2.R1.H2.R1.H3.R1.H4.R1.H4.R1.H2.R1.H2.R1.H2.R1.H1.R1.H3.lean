import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1024101) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 3408241) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356211743) (lf 119861129461846) (lf 35738356211743) (lf 35738356211743)) (lf 1558296054712582170)) (node (node (lf 1695889) (lf 70927023808625) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 16107044869) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 123710025162911)) (node (node (lf 118209782210711) (lf 3244303) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607917) (lf 14362001425) (lf 132504104607917) (lf 132504104607917)) (lf 936859236700815496) (lf 130857387475110)) (node (node (lf 1302559) (lf 3277119) (lf 1302559) (lf 1302559)) (node (lf 106115288719529) (lf 131953475846196) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192781) (lf 139104396091597))) (node (node (node (lf 172037) (lf 140754200363192) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 3375485) (lf 127004935774371) (lf 127004935774371)) (node (lf 105015911309487) (lf 139652607492186) (lf 105015911309487) (lf 105015911309487)) (lf 53332555767885)) (node (node (lf 1712273) (lf 141304359002361) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 12080021511) (lf 11611234469) (lf 11611234469)) (lf 125907571876035) (lf 53332555800609)) (node (node (lf 84628054252200188107210760) (lf 3490073) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101167217803412) (lf 16912449553) (lf 101167217803412) (lf 101167217803412)) (lf 1679437) (lf 66527500738601)) (node (node (lf 14966579355) (lf 3408201) (lf 14966579355) (lf 14966579355)) (node (lf 9150449853405433594024) (lf 138550679928886) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 5704818709) (lf 69826438291503))) (node (node (node (lf 1122313) (lf 8389369917) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 139269) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 70922862583841) (lf 136354877866086) (lf 70922862583841) (lf 70922862583841)) (lf 123709890928797)) (node (node (lf 117108257235091) (lf 141303956250849) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 15033171975) (lf 4228243499) (lf 4228243499)) (lf 56630687899719) (lf 1153045214564941984)) (node (node (lf 50031738740763) (lf 3211559) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 15704719384) (lf 105015642742935) (lf 105015642742935)) (lf 14832738501) (lf 132506789388489)) (node (node (lf 123708011454621) (lf 3424599) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311931) (lf 116561118134336) (lf 68723839311931) (lf 68723839311931)) (lf 122609976533143) (lf 9372026984762365821102))) (node (node (node (lf 1417361) (lf 1720445434923302974) (lf 1417361) (lf 1417361)) (node (lf 128104447385737) (lf 13422362629) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744817) (lf 69825498701911)) (node (node (lf 47830836387863) (lf 3326211) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 10200743953) (lf 1450033) (lf 1450033)) (lf 8486430125394151096454) (lf 1062977070777794724)) (node (node (lf 2214830107) (lf 3309873) (lf 2214830107) (lf 2214830107)) (node (lf 66524279136297) (lf 15704850472) (lf 66524279136297) (lf 66524279136297)) (lf 14027448519) (lf 68727060930661)) (node (node (lf 29140078370853) (lf 3514795) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472885) (lf 126457259802696) (lf 139101174472885) (lf 139101174472885)) (lf 53332287332425) (lf 141303419363565)))) (node (node (node (node (lf 1204357) (lf 827445) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 3506545) (lf 30239321546787) (lf 30239321546787)) (node (lf 69823216705591) (lf 15705227350) (lf 69823216705591) (lf 69823216705591)) (lf 14832853195)) (node (node (lf 1433759) (lf 70927023743041) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 16912449541) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 140202699612375)) (node (node (lf 7896026205551422750854) (lf 3391763) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827497320592) (lf 15033171985) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1663051) (lf 57731273498697)) (node (node (lf 6375612447) (lf 3440961) (lf 6375612447) (lf 6375612447)) (node (lf 136901614297257) (lf 102266795671606) (lf 136901614297257) (lf 136901614297257)) (lf 101553901350691461298487312) (lf 9298240007368016167116))) (node (node (node (lf 1220741) (lf 2072763) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 3473789) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551833759) (lf 131956428636256) (lf 140200551833759) (lf 140200551833759)) (lf 68725987057693)) (node (node (lf 1234000593027235859) (lf 141304358969585) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12685025453) (lf 12482723847) (lf 12685025453) (lf 12685025453)) (lf 117111747322053) (lf 106390194929471084095471648)) (node (node (lf 101715631349911) (lf 3277083) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638441930775) (lf 92369177608216) (lf 34638441930775) (lf 34638441930775)) (lf 5436448837) (lf 62129453998121)) (node (node (lf 1318945) (lf 3539273) (lf 1318945) (lf 1318945)) (node (lf 33539064422427) (lf 116560715481146) (lf 33539064422427) (lf 33539064422427)) (lf 14765695124) (lf 132507192090799))) (node (node (node (lf 7379382255801213173892) (lf 17249050845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678565896) (lf 10200743941) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 70922862469153) (lf 16644915320) (lf 70922862469153) (lf 70922862469153)) (lf 139103053717661)) (node (node (lf 99516339658901) (lf 9482770506747171700960) (lf 99516339658901) (lf 99516339658901)) (node (lf 91277957943850287122169894) (lf 15435874311) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 98530627489893313900199942) (lf 1876069)) (node (node (lf 87421711769747) (lf 3375401) (lf 87421711769747) (lf 87421711769747)) (node (lf 101167352037526) (lf 139648178307096) (lf 101167352037526) (lf 101167352037526)) (lf 1695823) (lf 128108474212521)) (node (node (lf 8265006124671624773776) (lf 3359067) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723839311901) (lf 125357211287616) (lf 68723839311901) (lf 68723839311901)) (lf 122060220711062) (lf 70926084202605))) (node (node (node (lf 1417373) (lf 17249067247) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 14362001413) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 69825364451415)) (node (node (lf 47832447049751) (lf 3482023) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446959) (lf 12080021521) (lf 62126769446959) (lf 62126769446959)) (lf 44535120453641) (lf 1612349146718330918)) (node (node (lf 6241624093) (lf 3359031) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023605) (lf 139649252048936) (lf 66524816023605) (lf 66524816023605)) (lf 14966972619) (lf 68727060930605)) (node (node (lf 88255274414894044026257412) (lf 3539301) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905971869) (lf 138551887888456) (lf 139100905971869) (lf 139100905971869)) (lf 48933972287513) (lf 141303419347177)))) (node (node (node (node (lf 1335431) (lf 8658034745) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 3408249) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823216672799) (lf 139652339056726) (lf 69823216672799) (lf 69823216672799)) (lf 1810525)) (node (node (lf 1187857) (lf 70926889590849) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 139271) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 9371954918371161194702)) (node (node (lf 18143619768329) (lf 3162391) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557072917) (lf 15435874321) (lf 3557072917) (lf 3557072917)) (lf 129206509478091) (lf 62129454243881)) (node (node (lf 6375858207) (lf 3547567) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184565) (lf 117659958689846) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353737) (lf 9298240007367613317292))) (node (node (node (lf 73735) (lf 1925339) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 3408255) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9371810785588751483038) (lf 126459138850916) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123709890977997)) (node (node (lf 84672462880915) (lf 141304358904001) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906349229) (lf 13422362631) (lf 15906349229) (lf 15906349229)) (lf 7822338331541218279556) (lf 123710025212065)) (node (node (lf 720660063086346376) (lf 3178785) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1396149973103861798) (lf 105563317338136) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 7315497029) (lf 128108608659657)) (node (node (lf 35736342732825) (lf 3359055) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414163272302936090) (lf 125356808634426) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1761367) (lf 140203907735759))) (node (node (node (lf 630801) (lf 141304224653501) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 12080021509) (lf 128104447402149) (lf 128104447402149)) (node (lf 96718788228421268288176160) (lf 138554572243056) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 9298167940976811278492)) (node (node (lf 6641530511650192507012) (lf 9482770504547611443392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 16107044871) (lf 16040468655) (lf 16040468655)) (lf 118211393167559) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 3506473) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953558581) (lf 105564391079976) (lf 35737953558581) (lf 35737953558581)) (lf 7449747535) (lf 9150666052579048063176)) (node (node (lf 2885984291) (lf 3277149) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187741) (lf 136352327729216) (lf 106115557187741) (lf 106115557187741)) (lf 66526426882133) (lf 62129856716849))) (node (node (node (lf 253969) (lf 17114718399) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 15033171973) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197695665) (lf 69825364418639)) (node (node (lf 100615582834835) (lf 3178765) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446953) (lf 12482723857) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527523827993837576) (lf 131407277777095)) (node (node (lf 14832345243) (lf 3506487) (lf 14832345243) (lf 14832345243)) (node (lf 35737953443865) (lf 109963242962996) (lf 35737953443865) (lf 35737953443865)) (lf 16040845519) (lf 132507057873101)) (node (node (lf 99517413499043) (lf 3457383) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401632412) (lf 123159530176596) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526963769369) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597603) (lf 17181909224) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 3506553) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691372719) (lf 15705260122) (lf 106115691372719) (lf 106115691372719)) (lf 53332555816989)) (node (node (lf 663569) (lf 70926621089889) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 10200743943) (lf 4094009381) (lf 4094009381)) (lf 55530505183301) (lf 9371954918370892693662)) (node (node (lf 84626873552489231146975240) (lf 3375385) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101716973625493) (lf 16107044881) (lf 101716973625493) (lf 101716973625493)) (lf 981897982156300482) (lf 66528037642341)) (node (node (lf 12819112095) (lf 3227975) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184553) (lf 126456051843126) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609906933904) (lf 62129856897071))) (node (node (node (lf 1122439) (lf 2072701) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 3539327) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356260913) (lf 138553766936676) (lf 35738356260913) (lf 35738356260913)) (lf 139103053766869)) (node (node (lf 46732801155093) (lf 141304224751809) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 14362001415) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 141302345474257)) (node (node (lf 828750302635262088) (lf 3195173) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1396149973036613654) (lf 119856968712216) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 15906480331) (lf 136904835915977)) (node (node (lf 87046200935750735069642768) (lf 3391829) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1548349) (lf 136351925076026) (lf 1548349) (lf 1548349)) (lf 1540282755513507862) (lf 131407411994799))) (node (node (node (lf 368669) (lf 70927023726655) (lf 368669) (lf 368669)) (node (lf 128104447402121) (lf 12482723845) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197744829) (lf 139654889193596) (lf 141300197744829) (lf 141300197744829)) (lf 53332690034767)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 16912449543) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 129757943210180)) (node (node (lf 981871590655615122) (lf 3260715) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558569) (lf 119858042454056) (lf 35737953558569) (lf 35737953558569)) (lf 6375989319) (lf 16040960235)) (node (node (lf 11476983971) (lf 3408225) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021037) (lf 117661166649416) (lf 139100906021037) (lf 139100906021037)) (lf 53332287348761) (lf 111225898279995991999184944))) (node (node (node (lf 647215) (lf 70927023841401) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 15435874309) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 123710025195727)) (node (node (lf 118209782161559) (lf 3293453) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783085) (lf 13422362641) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147973) (lf 130857454854342)) (node (node (lf 12684861589) (lf 3440955) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719541) (lf 123157382692916) (lf 106115288719541) (lf 106115288719541)) (lf 62127843434569) (lf 130307900350637)) (node (node (lf 125905692598437) (lf 3342701) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244527) (lf 131955623329876) (lf 35738356244527) (lf 35738356244527)) (lf 51133398212635) (lf 1024121))))) (node (node (node (node (node (lf 286725) (lf 1024085) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 3441009) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956087) (lf 123159664394326) (lf 69823350956087) (lf 69823350956087)) (lf 1558297154224209946)) (node (node (lf 1302663) (lf 70927023808609) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 16107217008) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 140202833862863)) (node (node (lf 6715326495144419672198) (lf 3260687) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607913) (lf 14362484822) (lf 132504104607913) (lf 132504104607913)) (lf 1044945627757707400) (lf 1908841)) (node (node (lf 2214846491) (lf 3350935) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719513) (lf 136351522422836) (lf 106115288719513) (lf 106115288719513)) (lf 62128917192777) (lf 139104396091565))) (node (node (node (lf 303109) (lf 2089213) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 3391869) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015911309471) (lf 125359358771296) (lf 105015911309471) (lf 105015911309471)) (lf 68725987057749)) (node (node (lf 1204243) (lf 141304359002353) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 12080701492) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 53332287299617)) (node (node (lf 84628054252200188107194376) (lf 3522841) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103366241058964) (lf 16912621692) (lf 103366241058964) (lf 103366241058964)) (lf 5436448843) (lf 57731139051561)) (node (node (lf 12819095703) (lf 3424585) (lf 12819095703) (lf 12819095703)) (node (lf 9150449853405433495704) (lf 139650191573046) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 12544200349672429617172) (lf 13503584177088541343790))) (node (node (node (lf 40134926082057) (lf 68726792364093) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347790445215167578120) (lf 1187845) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738222010417) (lf 138553901154406) (lf 35738222010417) (lf 35738222010417)) (lf 139103322218701)) (node (node (lf 99516339626131) (lf 141303956250817) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 15033491552) (lf 4228243495) (lf 4228243495)) (lf 47834057990211) (lf 9445746397716005126304)) (node (node (lf 50031738707987) (lf 3227943) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552431766) (lf 131951596797976) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480325) (lf 132506789388457)) (node (node (lf 123708011454617) (lf 3473751) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860085) (lf 117660629778496) (lf 68723570860085) (lf 68723570860085)) (lf 14899929286) (lf 9372026984762097385646))) (node (node (node (lf 1679505) (lf 14093889002892771967038) (lf 1679505) (lf 1679505)) (node (lf 128105521225897) (lf 13422862408) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744801) (lf 69825498701903)) (node (node (lf 47832447000599) (lf 3350935) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695688749) (lf 10201735192) (lf 62125695688749) (lf 62125695688749)) (lf 8486466157489704943750) (lf 1892455)) (node (node (lf 4093911069) (lf 3375413) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136281) (lf 131952670539816) (lf 66524279136281) (lf 66524279136281)) (lf 14966989007) (lf 62129722662989)) (node (node (lf 55528357437477) (lf 3539297) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472877) (lf 15705112648) (lf 139101174472877) (lf 139101174472877)) (lf 66526963769429) (lf 132507192074449)))) (node (node (node (node (lf 1335429) (lf 696373) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 3539313) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823216705583) (lf 131955757547606) (lf 69823216705583) (lf 69823216705583)) (lf 14832853147)) (node (node (lf 1695903) (lf 70927023611969) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 16912523388) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 122610245099679)) (node (node (lf 1253401) (lf 3178773) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 15033573472) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 50032947060803) (lf 57731273498665)) (node (node (lf 2080595991) (lf 3473729) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297241) (lf 105565330604086) (lf 136901614297241) (lf 136901614297241)) (lf 132506252353743) (lf 9298240007368016167084))) (node (node (node (lf 1351813) (lf 2089195) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 3539325) (lf 127005338427555) (lf 127005338427555)) (node (lf 7084410014100092207262) (lf 136354475212896) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 105180088500219139439820828)) (node (node (lf 10134659219) (lf 141304358969569) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 12483354682) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 106390194929471083827036192)) (node (node (lf 101715631349909) (lf 3359007) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339772698647) (lf 98966247473176) (lf 31339772698647) (lf 31339772698647)) (lf 6241787981) (lf 66527500509225)) (node (node (lf 35736342749209) (lf 3162443) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638576050203) (lf 117660227125306) (lf 34638576050203) (lf 34638576050203)) (lf 14295793812) (lf 140203907735783))) (node (node (node (lf 7379454313395251101828) (lf 17249050813) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 10201636888) (lf 97318121824421) (lf 97318121824421)) (node (lf 96716463925156082222497824) (lf 16913350780) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 9298167940976811344076)) (node (node (lf 117108525703317) (lf 9482770506747171700928) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 15436144742) (lf 11879702699) (lf 11879702699)) (lf 98531217821735768159698950) (lf 7315693605)) (node (node (lf 102815008792731) (lf 3408169) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552431766) (lf 98967321215016) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465227) (lf 136905372803273)) (node (node (lf 8265006124671624741008) (lf 3391835) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 95509714830349899919622172) (lf 126456722931776) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122060220711062) (lf 62129856946257))) (node (node (node (lf 1679517) (lf 17249067231) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 14362386518) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 52232909938719)) (node (node (lf 84022336846697872777953286) (lf 3514795) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416605737) (lf 12080783412) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527527676485877828) (lf 1612345848116068390)) (node (node (lf 10805813403) (lf 3408183) (lf 10805813403) (lf 10805813403)) (node (lf 31339638497305) (lf 100067638165556) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 13429734148748914294828)) (node (node (lf 95119098552483) (lf 3359079) (lf 95119098552483) (lf 95119098552483)) (node (lf 7084401006900703232156) (lf 139651399532616) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426865689) (lf 141303419314385)))) (node (node (node (node (lf 1597575) (lf 8120901689) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 3424633) (lf 56628003266595) (lf 56628003266595)) (node (lf 96111964126363120197550110) (lf 123159932829786) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 53332555817045)) (node (node (lf 139273) (lf 70926889525345) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 1187847) (lf 3288703013) (lf 3288703013)) (lf 46734143692867) (lf 8265145767599913156766)) (node (node (lf 31338296188951) (lf 3211543) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363464596172608667668) (lf 15436226662) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206375243971) (lf 66527500755017)) (node (node (lf 86441664369572614550798358) (lf 3178821) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101716973658265) (lf 119858981978166) (lf 101716973658265) (lf 101716973658265)) (lf 8265082710607389065360) (lf 1957999))) (node (node (node (lf 188423) (lf 1925307) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 3441023) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9371810785588483047582) (lf 15705342052) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 139103322218715)) (node (node (lf 1220629) (lf 141304358772929) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 13422878792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412634141899923931268) (lf 141302345490641)) (node (node (lf 828750302635278484) (lf 3211553) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1396149973103861782) (lf 109961363914776) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 53328528777241) (lf 3178833) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819341499) (lf 126456320278586) (lf 12819341499) (lf 12819341499)) (lf 52232775720983) (lf 140203907735727))) (node (node (node (lf 237573) (lf 141304224522429) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 12080685108) (lf 128104984289447) (lf 128104984289447)) (node (lf 96718788228421268019740704) (lf 139654083887216) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9298154428528259072156)) (node (node (lf 7822122132367603810436) (lf 3162371) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 16107233392) (lf 11745452199) (lf 11745452199)) (lf 127007486189767) (lf 130307766132901)) (node (node (lf 102815008776339) (lf 3522857) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813353) (lf 109962437656616) (lf 31339772813353) (lf 31339772813353)) (lf 5302214727) (lf 8855486620552901755048)) (node (node (lf 2886000675) (lf 3318163) (lf 2886000675) (lf 2886000675)) (node (lf 103916399665325) (lf 138551351017536) (lf 103916399665325) (lf 103916399665325)) (lf 48934106603545) (lf 62129722499121))) (node (node (node (lf 385041) (lf 17114587327) (lf 385041) (lf 385041)) (node (lf 1342097980676988962) (lf 15033475168) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197695649) (lf 69825364418591)) (node (node (lf 118207768879251) (lf 3195149) (lf 118207768879251) (lf 118207768879251)) (node (lf 91880723694654925561987088) (lf 12483436602) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754527527676485877768) (lf 131407277777063)) (node (node (lf 10805813397) (lf 3522871) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023593) (lf 116560312827956) (lf 66524816023593) (lf 66524816023593)) (lf 8781650092566125297862) (lf 132507057873069)) (node (node (lf 125905692565667) (lf 3506535) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808193998979228) (lf 125358553464916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66526426767385) (lf 9445818464107209818288)))) (node (node (node (node (lf 873787397950718084) (lf 140754200363192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 3539321) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691372703) (lf 131956025983066) (lf 106115691372703) (lf 106115691372703)) (lf 68725718605909)) (node (node (lf 1187977) (lf 70926621089857) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 10201653272) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 9371950412022486253726)) (node (node (lf 84628054144109948558278664) (lf 3408153) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103915996881045) (lf 16107315312) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 62129454227529)) (node (node (lf 14966595743) (lf 3260743) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184537) (lf 15704965174) (lf 136902151184537) (lf 136902151184537)) (lf 8855446076609772716176) (lf 69826572574799))) (node (node (node (lf 1237127) (lf 8658067517) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 57349) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356260897) (lf 139653278580836) (lf 35738356260897) (lf 35738356260897)) (lf 121510733455517)) (node (node (lf 83418980840616371454885892) (lf 141304224686305) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 14362402902) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 141302345474209)) (node (node (lf 1269787) (lf 3227941) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 123155503644696) (lf 105015777091751) (lf 105015777091751)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 87046201075363972919820304) (lf 3424597) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738222026805) (lf 138550948364346) (lf 35738222026805) (lf 35738222026805)) (lf 1540279456911376406) (lf 140203773452495))) (node (node (node (lf 630813) (lf 69826438225983) (lf 630813) (lf 630813)) (node (lf 128104984289445) (lf 12483338298) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389105) (lf 69825498701915)) (node (node (lf 30238247673875) (lf 3227907) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 16912539772) (lf 16040452263) (lf 16040452263)) (lf 127008023044291) (lf 129757943210148)) (node (node (lf 981886983952629915) (lf 3457327) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953558553) (lf 123156577386536) (lf 35737953558553) (lf 35737953558553)) (lf 7449862223) (lf 15906726059)) (node (node (lf 93469629776035) (lf 3440993) (lf 93469629776035) (lf 93469629776035)) (node (lf 139100906021021) (lf 119860189937736) (lf 139100906021021) (lf 139100906021021)) (lf 66526426882121) (lf 111225898279995991998988336))) (node (node (node (lf 9961593105864873607174) (lf 70927023841393) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 15436128358) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 123710025195679)) (node (node (lf 100615985488019) (lf 3326221) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607919) (lf 13422960712) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147913) (lf 130857454854310)) (node (node (lf 14832345237) (lf 3506491) (lf 14832345237) (lf 14832345237)) (node (lf 101717107974313) (lf 125356405981236) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192783) (lf 139104396091621)) (node (node (lf 125906229469349) (lf 3285391) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356244511) (lf 136353669906516) (lf 35738356244511) (lf 35738356244511)) (lf 52232909840411) (lf 991333))))) (node (node (node (node (node (lf 548869) (lf 1024053) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 3457393) (lf 1368103) (lf 1368103)) (node (lf 69823350956079) (lf 125358687682646) (lf 69823350956079) (lf 69823350956079)) (lf 122610379350219)) (node (node (lf 1433735) (lf 70927023808577) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 16643981317) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 140202833862815)) (node (node (lf 7895918115861830975622) (lf 3293455) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7084346957107568115856) (lf 14630469649) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044949476249747592) (lf 62129454243941)) (node (node (lf 2214846487) (lf 3375425) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184567) (lf 138550545711156) (lf 136902151184567) (lf 136902151184567)) (lf 101553310987325458780586000) (lf 139104127590605))) (node (node (node (lf 565253) (lf 2072811) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 3416479) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551866551) (lf 126458870415456) (lf 140200551866551) (lf 140200551866551)) (lf 53332555767837)) (node (node (lf 1543675923) (lf 141304359002337) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 12214255623) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 106390194929471084095537232)) (node (node (lf 88520954929301) (lf 3162395) (lf 88520954929301) (lf 88520954929301)) (node (lf 846777897163456660) (lf 17046683665) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 66528037642313)) (node (node (lf 14966579351) (lf 3457353) (lf 14966579351) (lf 14966579351)) (node (lf 1531963) (lf 105565599039546) (lf 1531963) (lf 1531963)) (lf 121510330671253) (lf 132507192090855))) (node (node (node (lf 110512261243017) (lf 14020102025498287898684) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826474012186542088) (lf 1089553) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 35738221944865) (lf 139653412798566) (lf 35738221944865) (lf 35738221944865)) (lf 139103322218653)) (node (node (lf 117108525670547) (lf 141303956119745) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 15301640199) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 1153045214564843680)) (node (node (lf 10404224882845128286226) (lf 3260711) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104465954168998) (lf 136349643374616) (lf 104465954168998) (lf 104465954168998)) (lf 15906611405) (lf 136904835899593)) (node (node (lf 7084274890716363292816) (lf 3490135) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311925) (lf 119859653066816) (lf 68723839311925) (lf 68723839311925)) (lf 14899929238) (lf 9372022478413690945710))) (node (node (node (lf 1286277) (lf 14093889002892771967038) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 14227767301) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 69825498701855)) (node (node (lf 47830836371475) (lf 3416479) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737416622121) (lf 11274616849) (lf 35737416622121) (lf 35737416622121)) (lf 1646665) (lf 61029808136231)) (node (node (lf 6241394717) (lf 3391797) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542185) (lf 136350717116456) (lf 35737953542185) (lf 35737953542185)) (lf 16040730831) (lf 62129722662957)) (node (node (lf 55528894308389) (lf 3375461) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472861) (lf 131954818023496) (lf 139101174472861) (lf 139101174472861)) (lf 53332287332377) (lf 132507192074417)))) (node (node (node (node (lf 1597573) (lf 2039929) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 3252619) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705567) (lf 136353804124246) (lf 69823216705567) (lf 69823216705567)) (lf 14967070923)) (node (node (lf 1695919) (lf 70926889590897) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 17046683653) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 140202699579599)) (node (node (lf 18143619768341) (lf 3227925) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827363070096) (lf 15301640209) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1486230763086635074) (lf 66528037642343)) (node (node (lf 4228112407) (lf 3506497) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703145) (lf 109963377180726) (lf 106115288703145) (lf 106115288703145)) (lf 132505178579145) (lf 8855504637150434525356))) (node (node (node (lf 1613957) (lf 2089179) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 3359103) (lf 127005875298467) (lf 127005875298467)) (node (lf 9371810785588751548590) (lf 138553498501216) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 105181121517887267174711324)) (node (node (lf 10403094675) (lf 141304358969537) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 12885426183) (lf 12684992677) (lf 12684992677)) (lf 125908377215173) (lf 106390194929469984315408416)) (node (node (lf 101715094446217) (lf 3408159) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307581975) (lf 100065759117336) (lf 34638307581975) (lf 34638307581975)) (lf 7315529805) (lf 132506789404901)) (node (node (lf 53328528793625) (lf 3195211) (lf 53328528793625) (lf 53328528793625)) (node (lf 1414164371881812010) (lf 119859250413626) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 120960574849172) (lf 132507192058063))) (node (node (node (lf 237585) (lf 16980353213) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 11274616837) (lf 101716168335525) (lf 101716168335525)) (node (lf 96718788228421268288241712) (lf 17047568510) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8265136760400524181660)) (node (node (lf 117110136316053) (lf 9482770506747171569856) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 1916935) (lf 11879702695) (lf 11879702695)) (lf 118210990497987) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 3424553) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465886920854) (lf 100066832859176) (lf 104465886920854) (lf 104465886920854)) (lf 5436465223) (lf 136905372803241)) (node (node (lf 1335331) (lf 3440987) (lf 1335331) (lf 1335331)) (node (lf 106115557187765) (lf 15705047104) (lf 106115557187765) (lf 106115557187765)) (lf 53332287348821) (lf 62129856946225))) (node (node (node (lf 1679533) (lf 17249067199) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 14630469637) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728417) (lf 69825364451407)) (node (node (lf 84023517546408279781031942) (lf 3547567) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62125695672361) (lf 12214255633) (lf 62125695672361) (lf 62125695672361)) (lf 99135164195684672269221896) (lf 13208364209916567142438)) (node (node (lf 10537361557) (lf 3424567) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119913) (lf 102266661453876) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 13429788191944442740780)) (node (node (lf 99517145063587) (lf 3408231) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401697964) (lf 117661971955796) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66526963769417) (lf 9445818464107210014928)))) (node (node (node (node (lf 1335443) (lf 13872528070709319761976) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 3449251) (lf 56628540137507) (lf 56628540137507)) (node (lf 96114251527134608856825886) (lf 125358956118106) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 53332555817037)) (node (node (lf 270353) (lf 70926889525313) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 1105937) (lf 4094042157) (lf 4094042157)) (lf 55530236715075) (lf 9371954918371161194654)) (node (node (lf 48930482233367) (lf 3227927) (lf 48930482233367) (lf 48930482233367)) (node (lf 103916265447589) (lf 1916945) (lf 103916265447589) (lf 103916265447589)) (lf 129206509461699) (lf 66527500754985)) (node (node (lf 10805829787) (lf 3195205) (lf 10805829787) (lf 10805829787)) (node (lf 136901614280873) (lf 123157516910646) (lf 136901614280873) (lf 136901614280873)) (lf 8855378520966094717072) (lf 69826572574823))) (node (node (node (lf 319495) (lf 1794235) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 3473791) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371806279240076607646) (lf 131956697071716) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 123709890977949)) (node (node (lf 46730922074131) (lf 141304224751857) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 14227767303) (lf 1433647) (lf 1433647)) (lf 8412670170696942895236) (lf 123710025113761)) (node (node (lf 828746454143238280) (lf 3277089) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1396146674501730326) (lf 116558433779736) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 13758980293) (lf 136905372803303)) (node (node (lf 53330676293657) (lf 3211601) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325083) (lf 15704997946) (lf 12819325083) (lf 12819325083)) (lf 1540282755513507910) (lf 140203773485287))) (node (node (node (lf 368645) (lf 1153060608667254972) (lf 368645) (lf 368645)) (node (lf 101716168335497) (lf 12214255621) (lf 101716168335497) (lf 101716168335497)) (node (lf 96718788228420168508112928) (lf 138555109113976) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1826911)) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 16643981319) (lf 12819226795) (lf 12819226795)) (lf 127008023060679) (lf 128108474179749)) (node (node (lf 120407194820755) (lf 3162411) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772813337) (lf 116559507521576) (lf 31339772813337) (lf 31339772813337)) (lf 6375989323) (lf 9150666052579047833768)) (node (node (lf 11208532131) (lf 3342687) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665309) (lf 139650862661696) (lf 103916399665309) (lf 103916399665309)) (lf 53332287348809) (lf 62129454063665))) (node (node (node (lf 647185) (lf 1153061708313116862) (lf 647185) (lf 647185)) (node (lf 1342104577746755618) (lf 15301640197) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 7121298999747529801888) (lf 105784551419033653416149022)) (node (node (lf 100615985504407) (lf 3244301) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494582086001678942224) (lf 12885426193) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 99135754527527676485861384) (lf 128108608413863)) (node (node (lf 12684894365) (lf 3359035) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023577) (lf 117659824472116) (lf 66524816023577) (lf 66524816023577)) (lf 1712209) (lf 139104127639781)) (node (node (lf 125906229436579) (lf 3539303) (lf 125906229436579) (lf 125906229436579)) (node (lf 1564735) (lf 126458065109076) (lf 1564735) (lf 1564735)) (lf 1794139) (lf 9445818464106941382832)))) (node (node (node (node (lf 1089541) (lf 17181909176) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 3187075) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200686117047) (lf 136354072559706) (lf 140200686117047) (lf 140200686117047)) (lf 68725718605901)) (node (node (lf 1319057) (lf 70926620958785) (lf 1319057) (lf 1319057)) (node (lf 97318390292645) (lf 11274616839) (lf 97318390292645) (lf 97318390292645)) (lf 97926681115943859833552900) (lf 1843297)) (node (node (lf 84628054252200188107210772) (lf 3424537) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103366442524836) (lf 16643981329) (lf 103366442524836) (lf 103366442524836)) (lf 1053962173398221003) (lf 62129454227497)) (node (node (lf 10671579287) (lf 3342663) (lf 10671579287) (lf 10671579287)) (node (lf 136901614182553) (lf 131953610063926) (lf 136901614182553) (lf 136901614182553)) (lf 1744981) (lf 69826572574767))) (node (node (node (lf 1368199) (lf 8389501021) (lf 1368199) (lf 1368199)) (node (lf 57727649128487) (lf 1105925) (lf 57727649128487) (lf 57727649128487)) (node (lf 70922862583869) (lf 15705358438) (lf 70922862583869) (lf 70922862583869)) (lf 123709890928845)) (node (node (lf 86321931657363) (lf 141304224686273) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 14630469639) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 1153045214564942032)) (node (node (lf 50031738724379) (lf 3309861) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091735) (lf 125354526933016) (lf 105015777091735) (lf 105015777091735)) (lf 14832771277) (lf 128108608430249)) (node (node (lf 123708011454623) (lf 3359063) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026797) (lf 139650460008506) (lf 35738222026797) (lf 35738222026797)) (lf 12617996333166656798742) (lf 140203773452463))) (node (node (node (lf 9887797121271134814212) (lf 1720445434923434078) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168319113) (lf 12885426181) (lf 101716168319113) (lf 101716168319113)) (lf 106115691389089) (lf 53332690034719)) (node (node (lf 47830433718291) (lf 3252619) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 17046683655) (lf 16040583343) (lf 16040583343)) (lf 127008023109831) (lf 127558718357668)) (node (node (lf 981886983818403986) (lf 3178801) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524816023607) (lf 125355600674856) (lf 66524816023607) (lf 66524816023607)) (lf 100949364644900102929465414) (lf 1071986469458493610)) (node (node (lf 1351717) (lf 3473761) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 123158724870216) (lf 106115557138605) (lf 106115557138605)) (lf 48934106505241) (lf 111225898279995991730552880))) (node (node (node (lf 1302673) (lf 70927023841377) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 1916933) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 123710025162959)) (node (node (lf 118208171532435) (lf 3162383) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751766697) (lf 14227767313) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 127558852591782)) (node (node (lf 14832607389) (lf 3522875) (lf 14832607389) (lf 14832607389)) (node (lf 101717107974297) (lf 126455917625396) (lf 101717107974297) (lf 101717107974297)) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 125906229502117) (lf 3309935) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956091) (lf 138552693194836) (lf 69823350956091) (lf 69823350956091)) (lf 1558297154291458122) (lf 991317))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 827477) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 25841275035683) (lf 3482023) (lf 25841275035683) (lf 25841275035683)) (node (lf 69823350956063) (lf 126458199326806) (lf 69823350956063) (lf 69823350956063)) (lf 14967087323)) (node (node (lf 1695879) (lf 70927023743073) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 16644087928) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 7896026205551489900678) (lf 3326223) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855234388183685070992) (lf 14630920282) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1044949476249731208) (lf 66527500755045)) (node (node (lf 4228128799) (lf 3408193) (lf 4228128799) (lf 4228128799)) (node (lf 101717107875993) (lf 139650057355316) (lf 101717107875993) (lf 101717107875993)) (lf 101553901283135817486237712) (lf 139104127590573))) (node (node (node (lf 1122437) (lf 2072795) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 3441021) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551833775) (lf 15705309280) (lf 140200551833775) (lf 140200551833775)) (lf 68725987057741)) (node (node (lf 1812127763) (lf 141304359002305) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 12214919222) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 106390194929471084095537184)) (node (node (lf 101715094462613) (lf 3195163) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 17046839422) (lf 1499191) (lf 1499191)) (lf 7315497035) (lf 66528037642281)) (node (node (lf 14966841503) (lf 3490121) (lf 14966841503) (lf 14966841503)) (node (lf 34638710399003) (lf 109963645616186) (lf 34638710399003) (lf 34638710399003)) (lf 14765695172) (lf 132507192090831))) (node (node (node (lf 6198790635083801870468) (lf 17249050861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 1187973) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 70922862567457) (lf 16108044400) (lf 70922862567457) (lf 70922862567457)) (lf 139103053717709)) (node (node (lf 117110136283283) (lf 141303419248833) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 15301927012) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 1153045214430625952)) (node (node (lf 10404368998033204142098) (lf 3309863) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 104465954168982) (lf 138548666662936) (lf 104465954168982) (lf 104465954168982)) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 8264866511433774596240) (lf 3539287) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311917) (lf 123158187999296) (lf 68723839311917) (lf 68723839311917)) (lf 14430027926) (lf 1974385))) (node (node (node (lf 1417349) (lf 1720444884026638398) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 14228168788) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 52232909938767)) (node (node (lf 47832446984211) (lf 3449251) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688745) (lf 11275477032) (lf 62125695688745) (lf 62125695688745)) (lf 48933703852103) (lf 1612349146718330950)) (node (node (lf 4093878293) (lf 3473717) (lf 4093878293) (lf 4093878293)) (node (lf 35737953542169) (lf 138549740404776) (lf 35737953542169) (lf 35737953542169)) (lf 13893198023) (lf 68727060930637)) (node (node (lf 88255274378863047984037892) (lf 3391845) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 136352864600136) (lf 139100905971885) (lf 139100905971885)) (lf 66526426865737) (lf 132507191877809)))) (node (node (node (node (lf 1204359) (lf 8658034777) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 3375481) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823216672815) (lf 138552827412566) (lf 69823216672815) (lf 69823216672815)) (lf 999920078253801626)) (node (node (lf 927837191354318982) (lf 70926889590881) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 17046741118) (lf 3020251173) (lf 3020251173)) (lf 111063963566275) (lf 140202699579551)) (node (node (lf 13745439023113) (lf 3277077) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 15302008932) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 62129454243913)) (node (node (lf 6375596055) (lf 3522881) (lf 6375596055) (lf 6375596055)) (node (lf 106115288703129) (lf 116560447045686) (lf 106115288703129) (lf 106115288703129)) (lf 132506252353741) (lf 9298240007368015970476))) (node (node (node (lf 1105927) (lf 2089147) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 3383707) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588751548574) (lf 139653010145376) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123709890978005)) (node (node (lf 10403111059) (lf 141304358904033) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 12886007872) (lf 15906218149) (lf 15906218149)) (lf 125908377247941) (lf 141302345490653)) (node (node (lf 6789122479188201341064) (lf 3522847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835849238) (lf 102264782405656) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 53330676293663) (lf 3342667) (lf 53330676293663) (lf 53330676293663)) (node (lf 1414164371881811994) (lf 123157785346106) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 120960574849172) (lf 132507192058031))) (node (node (node (lf 368657) (lf 141304224653533) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 11275378728) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288241696) (lf 136355548954736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9298167940976811344028)) (node (node (lf 117110136348821) (lf 9482770506746634698944) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 1917063) (lf 12819243183) (lf 12819243183)) (lf 127007083520195) (lf 13134568226422339960868)) (node (node (lf 102814874558611) (lf 3457321) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515577) (lf 102265856147496) (lf 1515577) (lf 1515577)) (lf 6376005711) (lf 136904835670185)) (node (node (lf 2617548835) (lf 3490139) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187757) (lf 131954281152576) (lf 106115557187757) (lf 106115557187757)) (lf 48934106603593) (lf 62129856913457))) (node (node (node (lf 918828892453732484) (lf 141304358756543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 14630821978) (lf 1400875) (lf 1400875)) (lf 106115288670369) (lf 69825364451359)) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446957) (lf 12215001142) (lf 62126769446957) (lf 62126769446957)) (lf 99135754491495030974873608) (lf 1612349146650951718)) (node (node (lf 12684861595) (lf 3473719) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119897) (lf 105565196386356) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 132507057873125)) (node (node (lf 125905424130211) (lf 3424615) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697948) (lf 119860995244116) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 53332287234073) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597587) (lf 141303956185273) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 3473785) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691405495) (lf 126458467762266) (lf 106115691405495) (lf 106115691405495)) (lf 68725987057755)) (node (node (lf 401425) (lf 70926889394241) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 1187975) (lf 7315267629) (lf 7315267629)) (lf 46734412161093) (lf 9371954918371161129118)) (node (node (lf 48932092846103) (lf 3277079) (lf 48932092846103) (lf 48932092846103)) (node (lf 103916265447573) (lf 1917073) (lf 103916265447573) (lf 103916265447573)) (lf 129207314768067) (lf 57731273269289)) (node (node (lf 10805829783) (lf 3342661) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280857) (lf 125356540198966) (lf 136901614280857) (lf 136901614280857)) (lf 8855446076609906966672) (lf 62129856897103))) (node (node (node (lf 581639) (lf 1144052859522465978) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 3506559) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 136354743648356) (lf 1581121) (lf 1581121)) (lf 121510733455565)) (node (node (lf 46731190542357) (lf 141304224751841) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 14228185172) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 141302345490593)) (node (node (lf 828750302635278472) (lf 3178789) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11437260579666835849238) (lf 117657945423896) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832738507) (lf 132506789404841)) (node (node (lf 87045020344130017658339344) (lf 3342673) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 855787295844155546) (lf 131953878499386) (lf 855787295844155546) (lf 855787295844155546)) (lf 12617996333166656798742) (lf 131407411994831))) (node (node (node (lf 630789) (lf 2089087) (lf 630789) (lf 630789)) (node (lf 128105521160359) (lf 12214902838) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691421881) (lf 139654620758136) (lf 106115691421881) (lf 106115691421881)) (lf 53332690034775)) (node (node (lf 7822230220957885309060) (lf 3195139) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 16644104312) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 837756402579759250) (lf 3195179) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136309) (lf 117659019165736) (lf 66524279136309) (lf 66524279136309)) (lf 7449731147) (lf 9150666052578913616040)) (node (node (lf 11476967587) (lf 3375457) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021045) (lf 116561655005256) (lf 139100906021045) (lf 139100906021045)) (lf 66526963769431) (lf 111225898279995991999184976))) (node (node (node (lf 647199) (lf 2105473) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 15301910628) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595545776) (lf 123710025195735)) (node (node (lf 118208171548823) (lf 3260685) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494649641645491191824) (lf 12886089792) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 114912455614661) (lf 131407143297191)) (node (node (lf 14832378013) (lf 3391803) (lf 14832378013) (lf 14832378013)) (node (lf 66524279021593) (lf 119858847760436) (lf 66524279021593) (lf 66524279021593)) (lf 53331750412361) (lf 130307900350669)) (node (node (lf 99517413531813) (lf 3309933) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356244535) (lf 15705210964) (lf 35738356244535) (lf 35738356244535)) (lf 52233044189259) (lf 9445818463007429755056)))) (node (node (node (node (lf 73733) (lf 16712007864) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 3219847) (lf 100616656707747) (lf 100616656707747)) (node (lf 140200686117039) (lf 138553095848026) (lf 140200686117039) (lf 140200686117039)) (lf 68725718605853)) (node (node (lf 1450129) (lf 70926084087873) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 11275395112) (lf 11879686315) (lf 11879686315)) (lf 117111478853827) (lf 53332689952801)) (node (node (lf 84628054252196339615170568) (lf 3473689) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103366442524820) (lf 16644186232) (lf 103366442524820) (lf 103366442524820)) (lf 1053962173263995074) (lf 66527500738633)) (node (node (lf 12819095707) (lf 3375433) (lf 12819095707) (lf 12819095707)) (node (lf 7084382990303170461848) (lf 136351656640566) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 51132995510293) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 8389500989) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 1089543) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738356162593) (lf 131956831289446) (lf 35738356162593) (lf 35738356162593)) (lf 139103322218709)) (node (node (lf 99516071190675) (lf 141304224555201) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 14630838362) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 1013431976714698912)) (node (node (lf 50029859659795) (lf 3162407) (lf 50029859659795) (lf 50029859659795)) (node (lf 101717107859607) (lf 126454038577176) (lf 101717107859607) (lf 101717107859607)) (lf 15906513101) (lf 136905372803301)) (node (node (lf 106113677893785) (lf 3408215) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026781) (lf 109964048269376) (lf 35738222026781) (lf 35738222026781)) (lf 1540282755446259734) (lf 8855513644349823500462))) (node (node (node (lf 1286289) (lf 1720445434923434046) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 12885991488) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 53332690001999)) (node (node (lf 30238650343447) (lf 3285391) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651750) (lf 17046757502) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7896134315035445444742) (lf 129757741613220)) (node (node (lf 1286173) (lf 3211569) (lf 1286173) (lf 1286173)) (node (lf 31339772715033) (lf 126455112319016) (lf 31339772715033) (lf 31339772715033)) (lf 14027448523) (lf 1941613)) (node (node (lf 29139809902627) (lf 3490145) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138589) (lf 125357748158536) (lf 106115557138589) (lf 106115557138589)) (lf 66526426882073) (lf 111225898279994892218925104))) (node (node (node (lf 1433745) (lf 70927023841345) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 1917061) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 140202833862871)) (node (node (lf 118209782145171) (lf 3211535) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833321) (lf 14228267092) (lf 132503030833321) (lf 132503030833321)) (lf 128106595131529) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 3178813) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297269) (lf 15704948788) (lf 136901614297269) (lf 136901614297269)) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 6641602578041397330052) (lf 3375473) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356211759) (lf 139652204838996) (lf 35738356211759) (lf 35738356211759)) (lf 1558297154291458074) (lf 991285))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c0108313100a0eec5448a5d19ef22e467ac385103933ce1028cb914a2290451d82b900f633ac66c88ef19ce33be1fa843f06960e1452e4ceb85c206a41dc8445078629745448385117211fa673c2e1035225d451683ad0772111452e838519ce11fa2aeca6914aa08145208023003e28ec675820f00f615744d8c249129e23a450b87ff102a29443fc8a890692335c1bc8a5c8abb25744988caf102a283c50988ef11ce25d44d889db0aba10fc677455d80aa014c52081bb05ee19643cb857b0d4a17e42ae8cf1896e171a677c445075933b6256850699d729a40128023003e00140018a3b14f2086c6608079057229842658249199313c465fcccb12a126865348271040a0454089818b01b20cb4108820d14f233244aa8a85195629841708a6914f206a402a80531482009400f8005000228ec4d0807b11fa23fc48088d511b22374498895d124e26640a28147099613c44cf89a311de239c4ba8a2d13b60eb41dc844514ba06ec17b8cc50b0632fc52883c31512202445c8cea997f0e4465f887708fd268617081a900460084656899f134223bc4728975145a259467683ad062629645288cb714ba339c1e6839108fd33b617081a90772111452e8ce708fe0e44528880919d729d4674c72f1031339e43b88ad11862a34540879b10bd33562788ccb91d6269a4aac7f907572a244128a7c84e3081406c82bf12aa0eac1088a5504e21c0c388871515022a1465c8a51100a2a241d4c8b5103109c652a818b04e20ea408a811301b2014c52080230042007c51d82491292252c4a788ef11ca23a44de89eb12ca285c1898a5119722a1440a87f91512332c66a807b11fa23544988cd714ba06ec1bc8883068610745464cd7910a208c5464cd5898e16d42ad86e69997062c02a8003000228ec66543ab92aa062c15f827107520eac02a80031476335c66a4ce594ba06d45384ce3938228545194cd794f2081408a8113035203645218a3d00ae290401280230042007c51d80e314d233243818ccd150a32ac530872915021bec37e87930f561ebc25b8a8d19be1eb40478a2d11de258c4cf831309da294466b807b11fa23544d98589036a2974670c3911186206a66fc85f10ee206266bc5750aee29c446086810d893336381872b14c2135437e4cc994d229e452080250046007c0028a3b0492254447589a71982298465684f100f6132c4808cbb941a26624aac18b057e09c41d48205022a044c06c805500a629040018001147608f465d814712aa29546668a6919ae336447789bd19b601ec66488fe99bb298426084f099b7199c26385b499b30b840d480230042258c507831314a232e4542881510ee11243fc8a5d15120de465e4cd7857e01540018a3b19ab086c664894099a716d4668c4b70df9333e4048a74999b0afc02a8003000228ec2d88ccb81da244c664c8d912ae09ca658c6110bf92556029818b00020afc1388cbb028e08f41d58205022a044c06c8a41004a007c0028a3b01c608445348a7919622a144aa807b11fa240446a88dd195e266440a84cb142e23a44d284f1198f2984660c4d50b8d25560718a69042229e411e82bf040a045408980d900aa000c53e827312aa23546578815141e285c47788e9145a26946568a6109aa330438088610f6a2a32660c6550b9132c65348a7905c209c41d483ab035201540298a41004a008c010801f000a28ec6558a61198201ec47e890111aa2374498895d1332132c278899f1342268c47788e511ce28b44b289db0626294465b8a5d03760bdc1c885831962331632a85c49987168c5324cc185c206a402a80531482008c0108003195a267c4d089a311de23944738a2d12ca276c1898a51196e09cc52e895507222354498895d03760bdc2bb8659196332c465f4cad804a007c6564cbf87221a944308617151a2a244568cbd87c211fa65dc2bf00aa000c49488df12b209ca65cc37f069132de0da82f114e22a0465ac7351967230440c4cb190ee224c23f83e1151132be4ae893100aa014c52084490376226417b4cad89e2153427a4cab89aa1ce437e427180aa014c0018001028a09c449489fb12b132a651789ea994f03341cb8853063d3296455881c9947031c2d44ca187ba01ba64fc6dd0db6150c3bf806e993b1b7436d85430961325e2b78c969937088439d86fc99330b743d6808e992f0b740474c9593d6324e5178948992303a40738c76991f25bc646ca0713e1322e0718332991308441984c878dbe1b643a381fe990b23fc641c05d11e7236447948d391a6001a640c00700ba234c50e88f098ff28bc4b44c7d93d61b9a63dc40910bd31e626a85c298ef085410b8c75800e01ec46b8a1f11fd31ce47f807a98e328bc5074c6f81f2171a635c2270df9318e06385aa98bb07b41904c5b819a16aa1b4c369179e2e2c6358c5d06c20d8c1a78b5116621fec3fe8bc918de2f021b4c369173a30fc1ae88150e06316c38987fd0db22f942568c6286d331ac1a7835d06e60dd41b48b6b169a2cb43fd87fd172e2e3c637c1fb18db03341904c6b902a1c0c62d870d0e4a1ff436c8bf5095a2f82634c4ad03f61b72633cb8b18cb0dcc5a64c6397ea1c345fc4c61819e03340378ae315de0d6c57b4c5f98be300c2f68bd898bf175c2ed8bdc98bb0d5c1ae8b6e98b7316c618870d1869316e3838719187d) (ReplayFast.packedGroup 6 0x352668d8a4d0046007c11f8cb714ba091438188ad1031349646288189a371cec68d499b90062992498c8b71a1d245e6958a8514d201e408a811303160364029800114761b8c3e58a5501da35844888913122a245c54688d511b2237446f8931124e24044cd8145028e34945268d5714e206d432d8a5d070a35946a48a510f3e33e44338d6b9a06258a6abc023003e358c5288cf9100a259454488e5116e252c40c8703048934961d28a691ac22a345218a3d00a629041c48d2514ba06ec32d8d490a921e7c4d88867044628b404788ef0836258c69f8cf914a135265208005147601ec3d088671466239c4f786e90dde1c0c264881b0e1e3522692c389086e06d45388d57103e347e5288ce58e8e333a3e5c023003e0cc44b488ef12921f2c5268ce504891f2e198896f11d227c44b488ef13ca267c0128023003e34943748d1f14ba0e6440f874f0e8e1d345308a75150213d43e586ce9a3f06d46888a710e8e347c53a4d69871235726b3c2bd047d355665c837f068e08bc6aa4d65870a28f465c8d3f05b208cc0ea831d08b220726b1c023003e0dfc40f881d0e06356c1228c93992628b26b0cd2d14e206d452e8d5f870a10741a34d5d844e0d226adc8771182217c6acc7951501355e1c48cb9068e088c6aac4311aa71a042e24d51915619fc36285c90d82158426a853d10321cd42ca4d4f94ea3536397881e9a97008c00f896912da23bc4738949146608fc1228cb70e06297466f83910f9e206c6a4c8c31501351e4568d458722206a672c7030e222a0440c88c11186339269bc7030e222a04699c8a9103134ae5348079022a044c0c580d900a629040008a3b1a56295407689111226235446c8931124e051c3fc8d3d1512293469b88ef104628b45468d330376350e4418d418cb6218269fc379068d34f6521801d0ff61ff43ff87f914ea29945288a8906f607ec18e83e707d201bc25787850dbd34ee1228d39129134ae6958a4d1a6e34e64778969066109c6138894e9a6f008c00f8949048a1c543958d35998e29e2695ca43003a0cc44b4896d11de239c5078a331a561c0c69a8a5d0ff61ff43ff87f914ea29945288a8903f60e341f086db064a1e143c380cf00dd34d60da8a711a5a2a34699c8851a6333144304d2f8f261bea696c67f0b8934ae3ff881514a21fec3fc8a75151207ec66b8a5d07c234a61c6831c9a4f0e64181826a9a4b1c0c68d43e387c601ba03cc079149a25545428d1b0e8e29d46928d1f14e134960da8a5d07322004691ca891a4322e440e4d1f901220045288a89072a347645b881c9a37344452e8d198732207a68bca2513713456681899e9a270e5440f4d11836a29c440f8819072a22dc5288d0f900a2a22686c4a70b4d342e3fe87f914ca2a24684c4ad0c7e169a683c8810f2a205442f8d05941e340e5178a2c9a0307ec18e4c69948628f400e87fb0ffa1ffc6778a7514ca2944634804899df1fec3ff8a7514a207ec1c6826899d71fec3fe8a7518d2299266cc4ad0db9112625f86e6888b1fec53a4271940e285a03cc2050226062c06c8271088a1c0c03c80e314aa11245428cef0a92081465c8a510352014c52080230042000451d8cd914b205144938349069a23641c283f5084a23fc52e8a8d00f606d41628a7119d628b44778963062633fe1e28cf390522a22675c86710be19543348877111221fc5368a81151218cc2c586c299b332e45288cd912c623bc4ba8cf314ba06d41dd8ceb14e133ce65c8a51070a0d2c1fa881b075a22e41e18a8899df32e452889b1195e297452c81b507763364538896311de25d4675c3ad07fa2a344a2c8ab1031112638182050e4e1c54540844914f1250e5208003147601ec10d89010abb28344a14079888a1c0c13882050226062c06c80531482000451d8a69088e2a142ae8a5501da32e44898915122e294446c88dd11be249c4808945028a33e44b188ef12ea01e403d82c3075a0f0c1dd8a8914ba339e45c8ccd870a206a03cca55040a111c5428703000628ec03c8549043626c43888a5d150206d46598a708abb08142238a850e06084453c8cab14c21ca454084498df61e9453e44478e2a333453c444584e2081408a8113031603640298a410046008400f8001147615740718a5508922a1465c8a51088a09244a4894b11de2394516896519b229640a28caf124e0d241a6854911b20e141fa842511fe2974546807b058a0c4c223885e99b332e4528802300420c4c1dd8a5d070a0d22222c20514aa33bc15c8cb914a2014c52080011476111403d88ff11b2249c0a28ceb19e63362222c549195e111452c4caf99f60d32222c54913622974222843f19b228bc67349b1948628f41c2834b0836106404744498aba038c52a8205022a044c06c8023003e26c42ae80e3022a044c0c580531482000c0008a3b0572112452c8145124a249c46a88d9195e23fc4a0881500f6086c50788ef137a336c67ec83514d933ee5218a3d0846108404744498aba038c1388115022611224d0c7ff14a111264d0843f088a112440a8a0f19e723bc4ba83ac9343295410280d914ba1ffc5288379069115761388205022a044c0c580d900a6008c00f80011476268452a80ed1222244c48a891711aa236446e88df124e24044a2899b028a051c2ae8a851972294467c896511ca252c679824899f3)) (q (ReplayFast.packedGroup 6 0x284a6c0c86f0b8934c61ad8daf1b562a346988d81151136ee5098db9942a26226c0c87f1b0134c61ad843709ee2a1440c881d1a3e23bc5168db3150222246984db38e6a1d346d98a789a3f252468f44f78216290c2f585f10be629945388a610c7e169c2d485c70b8a13dc34086c702e607126d5c35b004600846d18a8510462a246d38dab089e261c4c488e511ce25944a6831314a2206440e8ceb072a29326dbca790e9e36ce1088a4c9b5f0d6c43b8daf151a36c45428db3151236066c089851b6b23bc5168d309b6736bc5468877040a0d6c45b8a710bde298465585c514f219541088861149a28b43a788ef1a262614528844f077620a452c4db18bd617c42f98a6514e229846c9863f0b4e12b42224daf90ee08141ad8023004222945448da7089e261c4728965062629446d18a85115629c42f78a61195629e41088dad949a36a63a78d129b4717c46d048a5914a228453885f11509335e52a835b00f2008400f8cd7024536660d384328ab721842ad885e99af2464477896901b2335c6d18a891b32247447389891b4e36a46d5c8971b4136a622783f71b49369e1e08da5905e29626d1c8231b332a3466fc40306610d0e15e834299af062c06c832d19ae2a246cc887f112e337a6d0cd2d14e1366648e88e71312360622783c11b02296266bc92111d6286448e88e7131224644778a2d19ae208c54687cf1b322a126cfc07b028e23fc50f89269b33247c474894f103a206468fcceb149a0e5468f4d8f999e2942675c7030046007c108824914f20bc439a8a808f9f2214229885f102a0b843c987030f9e1fec5408a750ef61fba66bc87708a60ae41a18a8d11420a744d08a84868721dc0298a41000228ec430885f0ab601ec47f88d9124e051c32d8a71116e22ec5428a810f9e205214ec8771142228c5428a81102a0bc43818725149a33ac530407981b2044c08a8079053a038c66b8a5d14aa06a45218a3d0046007c6c78a7106860fd420e841908362a3404786611b362a141c28cf7151221f44308a2d146623bc473894913823664400881b14ea1c0c3a38d829b330e1420e8a8d0cc2290c51e84190836023c00e8459100a200440185b514a229d453284b71b3135d62518d749b3b32fc27a4d9b8cc2290c51e801d1106218451988e713821fec3fe87ff0ff216d453a8a6514a22a2425b83e106f2366618f831d018e033c0fe81f5003601bc2538d758a1e123a1a1ca5d14aa0d0c5428385068d094e1298d748687297452a8d9314861ffc52883e106f2363423a831d068622f416682a704960c1a6c7ca5d14aa06a46c78d991b2606a43ff8a51117e290c51e84190836023c00e83e106f211fc18e8349054e07541258201060e08cc3bd858b0e5a32643f64d8f94ba29546c78d99950a365e1c28d95918a20726c7cd8f1b271fe45444d9191de28b44304d8f94ba295445f89a11b1b0f841bc84789adf0c0c23e4cd7836a29c414e80e314aa01e408a811301b2008c010801f19ae0fd421f8441087635bc5428d7114a220141898a8912ca22dc472881d1296362e1c48d75847e29326b7c3f51ae9335e0da8a71086e0a740718a5500f2045408981a901b235bc66b8a851ac6362c54488051b0e29426c5ca431b0e2944404880b14ea299431f88190d821b1c3a2873f0ac6165467d806b00da1e141f588549b0f0dfc40e4d63915622dc5468a891002201453a8a5119720dfc40f8d7b0e5e29346b18a7899af06d45388a43003a1fec3fe87ff0ff229d45328a511512335c31f8d87150222ec3bd885507ce0fa403784af0b5a362618d86de9b0f09c46c2cd3d1499360e1228a4c9b0320cc53e4d7f929e11346bec8e9131535ee38188ab151a089c3a78a7914c2356c2608a35191a1baa6bcc4f1149a13041138a789adf06d4538829d01c6295403c8115022606a406c8a431ade2a146b88a51101220144058a751512299445b863f10321b0436387450e7e158c2ca8d77895e169a6b7c1b514e235bc54688851aeb1ffc52887f915121ff4532863f0ff629d4521801d1a7a0d1c5268271150222ec3bd8855062e0f9c1f485ad1ae712bc03742718046007c1788727047e09c440a4d7186fe0d1a6b7c917150a208c6aac34715120dfc691c80514a1346e474894e922f1fe46b6429d835204ec06c891707ea35545428d1b14ba35bc546829d14b2102452a83851a7e29444028d22853b0a74528880519e535be4568d5714a220146b6c8231511358625185a69aaf0e4440e4d55922e0fd406c87ff0ff229445448d1b14ba208c546882914b2102469f8a549aa31e1c0374cdf99be29c26a7c73b0732206a6a5c877118621743cd8a80853b0e441e68475076e0c74419829d059634ae0eb82869a3729a406c81b514e232dc66fcd2d151932de0c58053000228ec1fe8403028a03b44938a1f1225288e5128a22922f29a403c8113031603640298001147634ac542891714f2346c5268cdf06622954076891311b2249c0a28cb714ba0e146a58a511012353a6a5ca43147a32e469f822f0836023c26e85c69a931cbc37c4cb7874a06a45218023003e10dc0da8cb714e208fc6a88d5512962944472896519f1337e68d8a4d0046007c4b4896d11de239c4a48a33047e09141708cb70e0629746a48a8d19be352c3c987cf14a22a04404880511861fbc53a877b1511) (ReplayFast.packedGroup 6 0x1eac6b4c4d50df10a7614e834386ee361214ec021003e048c48c891d124223bc47388eb145a262450c829d14ba360c43b88610ff2196c54488bf14e10a7643b844f08a60f041dd8a8914a20d0c14e8a8c868721dc1a1885e889736c415bc0530316000451d8329064e03b448988d9124e051c0a2807901b22a1415b83f5074e35c4528844b1b460d3c1b58367149a29746b48a79103a21dc46288b9115a230c5388a89151a2a0432d86170f2a1a9c6edc85d1bb3340c4eb4da38046008400f8123062633bc48d444b81b20ca454282b707ea35c4528800100a6062c51d832701da244c46c8927028a0e9c53480230042007c08b831312ca23944a5844b103a0e241c28a4d14ba32dc5468db714f234dc1228975840a0d32225c00100a6062c51d8329064e03b448988d9124e0adc06c8a8507ea35c452881470bea29a42258a5d196e0f2e54688a51a1d0ade54280530316000451d8329064e03b448988d9124e051c0a2891511ba2404534807901b20adc1e5834f12ea20726c7c2d9011d33e647389da92eb0f2c5208a3b10ee25d446288b9115a230c5388a89151a2a0432d86170d4e275c4778a2d10c61e6c3ce807a92eb21dc52e836706e229445268d711bb2360454643cb8042007c091891b123a239447389651312276c67c8a51197235c416c8d8710ee0f2c20e88c511722a345388a890cb613de30b86a6879721dc1d28a5d089e0f0454488a107950ade54280530316000451d8329064e03b448988d9124e051c2fa8145122a2374480895714d201e406c8117056e0e1440e844b870a231445685c70b8a15b434b841b068d0ade5428a6900aa000c52e84f71b0e294467c83bb12c6259447788e512ea261c1d6844b056e09ca634c735103125fe25b86e689ef29744bf8a8d10ee13da4bfc877114a36045448d71078229442278cf919de261a27bca5d09ee290451d896312ca23bc4728a2d130e217c43084530cda0af403d44f790ae0e9467c8a51197235c416c83cb88620cae0d385c4865329a403c818b14aa13dc52e832b06520cb463483cb150a25fc6c1c917151925fe2048a590ff233ca2a8c55110b90f2e52e80230042007c1e58123123e23a44a78d8310310f2e52e80230042355c5288d31129623944b28313100a0e9c02a80530002051449288d512fe0f2a698c023003e34c453085ef14e234946c1c81d0e060e646c14d319032342e011801f0e061d3c6c14cfd903220743a283911b1d31a66348a850ff22a244538829151a102452c4cef944a2592634c87700a629040008a3b118a22e445688c314e22a245468a81081e102452c8145124e236447f807b0cc615ec6a58a2d11de275c354861719f90cae03c818b02160364010801f1a62368c1958de50246246448f892111de23a44758a2d134a28646778a8d1a16245c5424447948628f400e8815088e1c0c63480469a17009400f8dbd14c220643818d0b09e229c425b867f0b91342e012801f0e0636cc27a8583150133be6f08a851bb629c41028a43147a00746858049088e21e44408a8915021fec3fe87ff14ea2994528877b0c7e0f8442a4447902a1c0c2238cef1499376e4418dda9a1737a44418d0a9bd719dc2e24de99bb6342e6858a709bcf12dc2784de59bc2378e6d88a849a171fec6858a749bc3207440c839107322944526821114f21cbc6674db79a5a171c53884d51b6d368e69880791b4634e41a78363103a2a124f3ca2513cd368e69880d9022e34ec5428de11b462a326f0cd3b150a203c6e34dc98f0601ba69dc023003e207440c83990e0634ec5264daf98fe2522698c07903160364010801f10ee37241958d31024624644778a2d1b5e29c46f18ddb80a629040008a3b10c2217c331865b058a367a6d7c8bf118a3782698ccd714c234c468cc5c709aa29e41088a4d1b5e34626e4c07901b237246ed8de3951a229c4568de195121fe45424ddf943237764f089209bb721dc69c835f06aa0d8c5268a51150a3766012801f0b8a344c2e386550e061d3c25b8dd790c2298466a8a369a73008400f81231a7224626e4c0d9022e372454688ad1b462a12698ca850be229c445f8d9299af17bc2f98a71118a2a1227bca5514d201e406c8cd71a6213dc65b83f71b4b36945464dc19b462a1443b88a5115222ac5448a8114e217bc2bd8a610b8e171425b84d50caa1a2453c8a6d0f2e185c35486ef1952275a27bca5514d2370427b4dd590321d2c39c8dc5150229e43ca885e89ef0d6c27b8a8d1afb368c5428023003e34b440c8a710e0617bc530874b0e9e2a04526889f1ab30914178894f1afa114a27bc4371ab213dc5424d5986b6374453285e914c235644448a811ba71d2c40c4d599b8a218442f86550b92135440c8a790e9635626e8ca3d0b8a206432a85c70ada37144308dcf90fe22244458a89150229c43a587350c7e138424485a69b8329546e08a68998f17bc6634dcd90ee356c4308a790caa372e26a85c89b833704546835b1b9321dc6e34dc186b6372454488771b4e37026e4c877114a2a346e3c5c50caa21846e2ca3311ce25b41984dc38952169a6e0c331089e36fe4b48a2f130934c65348cd714aa01e406c832d1a61347e2e2881d103219546c88d1e9b7b36bc40c4db78bde29826d0c8191b5e29842f78da09b5f08146558db689ef13dc6c94dab91ce))) (q (q (ReplayFast.packedGroup 6 0x37c5348117022a000c06c8a41000a28ec138832d08060ffc5468dc11b6e22ac45288a900f629e45388a89150224042f788dd14c2266426485b30046007c69b82f10486114664a86ea84e321dc1388a8d1b6e22ac45288a914f229c45448a810bde298422885b3949a36a469144518046007c69b82111ab110966dc894c84e321dc1388a51053a0dbe4988a70853b17bc2f28a6114ca171432a8861146223944e5880510122a2453a84ad0b4e184431c85ff14d909c643b8023003e014c526827114f2331c53888c115020bc42298985131223bc4738a2d129a3734124872914c109c60298a4d10ee08446e3407990ee356c4608a2d150223bc178898508a5014e6898da90e8e298453a85ef14e222dc4008a88800701e40c580d904e2038c52a82b700062a14029842506ee0dbc1ba8a4d14a229741a7829c884b007c0108123123e23a44a783f51a7a29344ba8023003e0914381872b0e4e1c845308a8114ea1fe43fe8a8914ca1dec13ac4ad0db1014e0298a5d084a014c52e82750042007c091891f11d2253c2288a4d13420de45218a3d0046007c69f83490832107420d8205151a023c122823f1b361c0c38a872705c229c453c8a810b1632643fa445193420e0414e44458f02372213ac275084b0d3c1bb836f149a0a745284343883a34fa14ec29d07c2364a14ec31d03f6111213ac8770042007c091891911de28b448b87f9151a2a2443088bf04e9014e010801f06ea048c48c891d124223bc47388eb145a262450c8053053a360a029c877102a1fe41a18a89151a228c5408d3d0e4e2932001c07904e20adc0718a5501b2000c1fa8d7114a2014c52e83851af20d2c52c8253074e206c6d1836b0f9e293447789eb11bd094e45c8d0e80a70d9c6d183a7078a33cc52c400384e2038c52a8079056e062c06c8253069e000c5468053084a297420e87cf1ae20d2c4778a5113d60dac40d88df149910961a78025003e0d9c1b88a51149a32e4113881b14f21c0c3a78a61028f237c2608cd513e5014e1298a43147a21dc45688a1115222ac52e8a89150229c41b3837114a2293465c8d71044610a4212808f14b215241e0805311de27ac46f8d1280a7014c5208001147626144eb845105d201ec47f88d9124e051c32b84f6800703640c5807904e2038c52a82b704a60d3c00185b314ba1f3c47789eb1b0e29441b58a4d1036353c381874f0e9a29e45308a81098224963ca86e691bf1c0c10282270e9e29e453084c10dd51f3e1a7899f1b0e29441b58a4d10361c0c012801f1a9e1d3c66e8a788b670d3c012801f06ce0dc45288a4d1972089c40d8a790e061d3c3a68a6115021304444879509e2111e68a885e8007094c1a788770006297446288b9118629c45448a810cc2218451688ef13ae1aac2c18a61103e1d14221c80114e9000e43b825306ce0dc45288a4d197235c41138a79000621846ad82758cc229c2001c22714f20814528843710ee0d3c5168a3311de239c4c289d713de000c13a845108862a2445b88b514e22a0433087950d561f543744443840a110c6bd8d12888720e442b88cf05931d34689427587720f0418e8a8903f622d453a8a81028b1e5438286e8800728cc47389c1145a23bc4eb898510ee015c0298a41000228ec52c814519f6249449389290a92235446c88df136623fc4ac807b0f42000c22882e91502230453886610d56161c02ac4c10b69000e51a88e912b60154001844304ea0b22129c0230042007c0918919123a247c47788e711d228b44c4894f134a111c65b8a511b460ee42d98a8d0f9e29741c2841d08ee0d2c170820504a6206a2d9c01f0042048c48c88ef145a24744738989088e16cc6c2ccf514b935e620b83469acf089c37d4cb7804a008c00f8cb906fe081440d87031a1609146bc8a608f9f20bc52c83c11ad916ce00f8021024624644778a2d123a239c4c48447068621fc544882914b2361c52883bb1b450d0e1a18452888f21dc2238a5d118a22b45388a8d08971984430444790ee113c2298343151a22846d38a888687014c52080011476218442f86710cd20af46cf42b781c6295406c85df0bb217742d98117150a29c45308329116e0adc54483f51ae2348a194cd87103229443a28cce856f21dc46288b7118222ac52e8a8915022a344308a2d11de26142278453078a0bc46d68a5084e301e40c580d900a6000451d8a6906520c9c07689111226245446a88d911ba26cc4938901028a051c15b844b04e20d0c1fa8d850002014c0c58a3b064e03b448988d9124e05141d383f500f203646d18a511a7e297448b8cb715190d0e1a1810b0042007c0918919123a247c49088ef11ce23a44758a2d1312253c4d28a190ffe29446b38a5d1a7e10745468447110622043e74d67853a2a344118a8911220f0422747cf94e2290c51e80571482009400f8d3f0832106c04785490cfa16242e584b709a213b453044479482008c00f8a3b10be21842238d3d0cda08145268d6700f50a763e78d9284e3112c15b80530316000451d8329064e03b448988d9124e051c0a2807901b221dc14e83f504e236161a7834684e30004029818b14760c9c076891311b2249c0a283a707ea29a403c80d90042007c0918da3124229444758d3f14320d1c1a68a5d102a0dec1028cb70e06293454687150e5609c453c8a611502) (ReplayFast.packedGroup 6 0x333a21cca551b0a007c0108123123e23a44d2894f14aa0094011881d10320ca41c4870314c2293465684f1048a092417284c11285001652a800514e222dc544880514a235c465c83f5040a358a002ca55000a06d452e88b9115a0e145448a8d0cc22014528881f0e0622b4546838510ee008c00f8d3f19720fd422c820510c20c74516825111de29344a48244800b007c0108123123e23a44a7891d11ce276c48c88ef145a21dc52a800514ba22b44618385151a2a0440f8d790cc2296443086ab10ba352c20585830f2a250c6858a60800b007c0108123123e23a44a7891d11ce276c4c4891911de28b443b8a55004600145288da3078a2a2445a88a115022a3433088610d5621741fa8405087215ec3ca83471286362a002c023003e35c465c837f07ea081440f844f0e060ee4122831d04a22932000ca69000603640008113000a0ade1a7881c80f3009400f85830e1e1e5422384f4800b21dc0028a5d118a230c5388a81000a29741a78025003e17142e38655103e12dc381807914c2160c27886ab04e333e44d140798e721d3c526835f06d629546b28a50800b290c51e835b06ce0dc452a8a51149a35c465c82230b8e17142b681a7011d00060028a69000603640008a5d19ea295403c832d004a008c00f8cfd0b8e207440c8a61096e0e643818a4d1992091203cccf514aa378469d4001800a29a400180d9004a008400f827114ca00045468d2d14e206d4091891b11ca26e42d186231ad9000606c800314d2001415b818d07ea29040008a3b080a100c52a80ed068e361c1c4834d122a2944526820511ba01e448088ef00f628b4662843b14f2014c220843d1b4510ee1a685c70dea206215bc27114ca207440c880b100e294453a837f072a1cbc52a8a4d14f208443e58d3884e3008c010801f0b8a171c32a881d0ada110c474891f12ce048c0da8a711a5a2a34138843b08060c4c15b444390321c0c2e384b7004a007c4a789a509e229841948d0b1b7a2952138c4b7103228f46e7827086df1224270427190321c0c012801f04e2375a15bc44314a909c640c87390e9e0ca453c8a4d14aa08446ea4005800a29a400180d9056e297445c8a891336230c54088ad151a22e454488c514e221dc5218a3d004a007c2e285c70caa12dc2b6827114c2160c27689a311ce276c35286110c2e169c53684890d161384047836f14aa08bc4d8436f881220d452c42718b8a171c2b684b70caa13541388a78856f21dc534800301b2008400f82b7151a22ac4508a71151206d4091891d11ce276c2e286550d121a9c30b8a6c856f00140c683f510ee29a400180d91482000451d83fd0806101452c8a5501da35c41a38915069a29441c488dd040a2934480807900f623bc2a48cc5145a014c53c836f14e206d467f8da280a71e7c42e400590ee29a400180d9056e297446288ad118629c45468a81000a29842c18025003e17142e38655096e13b46c8899e800b17142e386550ada21845168a3311de239c4a4896d00a6001452a42b790ee000c0128021003e0adc54688ab114222a45388a89150206d4091891d123e239c4748989134a114c22782f1078a29345288d131b521c0c451ca610b0613d215bca690006036415b8a6510ee228c53888b710062a22452c37f103d228e010801f036a048c6da8918856f21dc534800301b2008400f85c50b8e195425b82b714c2228c09181b514e223045408025003e218451688ef133e13c438187291a222932451cd911231110e1bf8a50856f195443b8021003e218451688ef1232048c0da8a71116e1abc54485a7095a110a001c115056e000a3e7c77d00dd1bbe2648a1a8007000c6f144c9848a10964768952822f1dbc3f8400394d2045c06c800314ba10946ab8a5119ea2954264832d1a62252447789eb103220144048a8914ea1cbc39f88230b8e29e45408a8d096e16ce3ca86ee8993036408b84251bca34ea212c877118a22b44618cd714e22a345408a61198e171c26885c514f212dc32a82718f2a21745168a3311de239c4a489ef00a6295468c86ed1a161c4440f83991499014e1c289b1103e081468540059a320cc2001ca69022e045406c8a41000228ec0028a550006014c53884c9151a10941fa818d080a03b448a88dd069a240403d854904e20dbe5218a3d045e0dba264cdb704e1109621288891502206439a8270884b20741c48a4d04e22064011801f0e061cd454082f108a6109412443cb942a2532138c05314e2361c0858a3d003a0ca453085e914ca17142e3867d09c2005c24485ab0b4e190406840538bde0ca45304003800a29545348117022a000c06c80011476014c1fa818d1ae203b4528891511ba24041e583f51ae2294443b8a41147610141fe807b14b215246578347040a0e24526807911de28b4662827110b90dbe6a9808e84e31e7c3cd8a791502331c4608a7080f3008c010801f1292258c11f84390625014e0298a8d1b0222946aa405380a629441388a4d00f229e4663836e853b069c16c843080f3014c528887700f20a7453842718712339440f405399720dfc40f8703040a21dc011801f00a629341228db512910016534800504e20fdc2018da484e3045c08a80d904e22a346d08d7c84e3045c06c8819099222245408db30e9609c2264c11701b2347c6ea82719ba229842f48a64800b)) (q (ReplayFast.packedGroup 6 0x18e431f86969b9b22642c185ed0d49372603e8a9700c6291c0818017015612cc2d54dc781b233c2344c05f00c619fc34488230ca123ae47589de9b07031c1914d6d813a026c1a7835d06ea2bbc57180f9026d0e861d080cd07451936031805f1b0635b433f86890c9935b66b6806300be181c3264dc18f2621726dec0a1013636e626a87390a0936de0da86a69b6b08443744db38bc236962c186a49adb2c9c57f86550d5e366c58f881d103235b45898da51a7936c644484031b8a24c26d6ca331b4f28544b64da5869e361c4838d57072a2bbc5718af715ce100c4038b0f0e8a1cfc57d8b1b00861e546bd8c9310cd36865198d9f942a27ba6b6c8190e5e35b26cdc7fd15fd364e07c8383026d362e02f8a4701f203fc06948eb99fa23ac5044d85938a27844b84d83810201f4031805f0c0e194c411869a9b03027404d834f06ea33e609b8ae2942733e45094d7d90062c8a6bdc7030e5e1cfc5898b1b042235be17882469adb201c5874d6590162bfa6b1c09d013601f454b810502120df409c4d5b91d2283a6acc0e30b7135563ff8b1e9a971ff458f4d3d90162baa69dc8ef137a16e269cc2f10fb1250e44589429a6f0e5440d48d5813e026c1a7836311a934d611687009a6308b437e4d23836a094a68fc829104e2bcc583898f87fa3502476c8ed131d3466330885c9a2306d402183710245343e2c188930fbd342e1bf831c99ff160c3eb4cfd913e160c3ef4cfb8f261ba2679c0e319d70fdc1994ce58c22337624885ac99af08443754cd5824225a64b48a2f123102de0598320816b2a4c5218091016a02dc64048d7943e235a669c1b508a93216642807a9993038c19a4cc78982160c3eb89ff18fb28bc63e4cc3835e10042294cb7872a09b2657c3bb089d23c6478805c91ab09ac1138aee91a723544694cad883a11f21f7c88907fa218a1f6c3ef00d20fb2653c1d5067e0c821f2c22704d50f8e1f283e2993314fc29d86d894bb1ebc11586fa949b0e041a2495989ba25620a6c14d0c1d29062a084b09477006426d86f90dfa1ebc11849a1934228ec5a9871d17bd28ee394871b16b927ae5f58723187526864d08c3493732c6c4438b2693631c0c015802d14c61c8c36e8a76934f0dac4d2c043024526865f2872316c5266e4cd8be10e462d7a4cdc7090e162d4a4ccc197034611ea4c0c3e1063d25d626986f892cf1eac37c49658cfa1af24b1c3f7089d256e50389a492b31eb437c49558ebe1b624a9c2050e01253e35b8136929b195c353494b895a16ba47fc40908951a8e1cb881a80f32a143518079056d238e1028348914723bc4de85b480f31a8c54287db00f22944404880514ea2a243a388b9149a0d9452e407990ee036447f8a651006201c5448a75116a228445b88b90e8a1cbc5408a8d14e229745308a7911c6178403c47db869e207a351ca8511462944351880914ea20740008a4901b20e2c1cd839d14aa2974526894d14d2206438187450e5e1f6c5308a79129213044a5494d9032171c381872f0fb612dc53c894912970844472c8ef13d61baa3edc023003e1c0c47246a3950a228c5288001149221dc4058809100a299453a8a89116a228445b88b915022a345388a5d129629a433086a30fb6207a46ec6d9109e169a3edc7450e8e1cbc5308a4d14f2175426088dd0b6a23a44a446a38cc221dc011801f07160e7440b8a55149a250c20182f1145a28cc47788e7129226144ff89c10492237411f84530e5229e41028a6119a61bec25686a30f261b643af87da929729740008a4901b2290c51e801d0b8a252c40f87450e8e012c09b813502e6066c0e4494b81b2171432a80011492008c00f838b073a2954526893105e228b44778949049223743948d3492871984498c40310c124a6330844b124f338c2da4921942a270248bcc950489241e1cb881c91ff0004524839701b2290c51e801d019a04d4483804b0e8e29d447f85a8922b0e5c40f4907872e207c066874509fe29d42d788ff9002329c54448e9945e26f2472cceb04892376011801f0e22237a46cc2ad0641228e0008a49072e036440e881f10ee23744518a89116a228445b88b911b22a045468a7114ba29944038a750e8a1cbc5308a7900f2238e1fa84031ae2295246fc2f1049123760008a49072e207c40e88a3151222dc53888d914ca17844038a610e8a29d246cc397103a033465385a8914700045248397103e03645218a3d003a200c4008a6514ea03343a38745009604d2209c07b08261f2e48189fb130115460fd87430db500060008955150910ee1f483e70875111e26086e6888707ec3a1876f0db511062a78550887b0e346b7443b8f0201ba21cc3cd0639051e1968452800b01ec47189068007219422987d10d55000606c800101c62954002834f0006051c40e42538b061aaa0a3c14714a20d9c1298a5c828f0d3c40f870310ee28f4012801f1ae232e41fa82d9028e29341b88a5d118a22b4461845914e22a34540831d08960754516823311de1ce44cf88a2828f1c0c012801f1b521cec530814714f10ca64f58a2f133d001600180d90002038c070800514aa10e46c281b514e206a46c38a51004a008c010801f103a206419483890e062984526843b0492252c4a888e511d625944dc89a7062613d41e2857515121b1c308863f198510ee1788a810e7e) (ReplayFast.packedGroup 6 0xb1c16283309d63199443048f980ba274c47c4dfd8cd216d2503c61717dd281643d85831bfa34624afca05140e2772479c0e306aa0cd46c285bc91af235c00342f385e60174479895e9d5f0aec15c8330932b287c4ca4ead815a05b406a4eab896e1be2754c6110d4d3a9e6718d589d4b1e545fa47cb840a0cd210ac2150dd110563cb879900f61f2c20a4ea3899a170a750c74d103528563a3881a938328544e085b89d3f28cc3ca870513dd3a763a7881e9d3714542474e9983f610e274bca2314013a5625586d88f9f0f3423a478b8efe1f3a3c4c78900da1e2a749c07b11fa2572748c227068927be50a89ef0dd13a3e38e8d389d1b10241d74e8b98f6217c744c3fd17153836116834c8f1b01ac034878c885f038c7068e868657068c195442d885e022421646738ce62182743c0e30bba16ea742c9f110bd3a0e3768e8193de2854519885e9cff047c08e81b516b6010c5ee4e7d89be15842b787f08c8b1924323806e84bf190c322806e84bb097c12e850688cf119c22c83449cf701ac03683ea9cf3069c2184e7786420c740bc80d29ceb106c07a83469ce72ed41e08bcc993b327401686dc9ce314fc2c94e6f86b239b61fb83309cd71d3469b4d8f807a363a734c029005a16aa733c73f0dc13996405880917e523f650e88fc9cc7122c28d443b94ee10ec5bd4e6196f6202c5f94e5f9c7a16d272ec2f10fbd21be050809b096e13044374e4d8ede2c5a08bc0a1013e1e9408b46338c9a18cc72649bb942a26ea72dca33123b285448e49f193e228d272cc8ad1039395e4618c689c8339043264e55906a2bca729c8c31aad394617884529c9f200c57f4e4d8c5e392e6be8afe9c931cfc40f49a3942a268a723cda7066525ce4c889729c8b12dc06c85ca9c8718e46fb4e4190622c5a71fc5a5026138f664689c29c77028404d8a9701021414283849f09c538e6714898a8c9b373c3264e378e0a24946d088609b4b17546d24c6d95c631b4575464d8c9a2c3c716c8011645194e4198b168c9b1144050809d00be018c6e78b230ca21b143268dcf00be018c3288653164638b42288df301420274362887700fe01f454b88c1118a171458d8af70b8603644028aeb1c0238bc71b872f103e344c1a7837f15de040c2018333002a25cc11889910df628e43c9885e9c6f2bec25b807f00fa2a5c0408b1309c21e54387801700321b9c08189ef06fe285440f8a330e8e217c11983f5068938d639786fa9c6717cc40a4e2d88a2028404e805f00c6373c32886c5164638b4326c64d164d38b65838b0308a2028404e805f00c6373c32886c51646194c33488770ff2201458f8aeb118223147008b1b15ee2b8c7168e3195f638be3a28cec9c5b17747078aef06fe207c3978e13162538ae6ad881499db028404d8cec9c53281c5024e278baa1304712c58309d5388e39882749c431d0413a4e1f8ef6028404f88b51c3b1cfc3fb4e1b895a2bea70cc4b70b85385e0fd87330db938561fe885e9c271e542608e11924e2172707c0e306b635642018e0d9b0a0cca65ec09f013a0e4465e4901920201ea705c4c10b75382639686d8935728744d5850c9c0f1fe43fe8b230c7e2bfa638caeb071e2bda516ca2d18e22052702c4c11c0716d44e189f1940e27c43734df990462c9a6f6c72b1029373e4128b169b9337643534d818812218469dcdad0665284e0da889d0d4e277e509881491ab0ddc46a8ae691df1fec58748e793c2277a437c50115f51a2636c86f1091d19364558df288a3184432a864d08a22c0c3448dc91b022c7c4738af711de2bbc6e78e0115c637b4357886f161635c42ec8e0301b234ec4eb4ded91de2bbc6e78d811b0e2c7a6e7caeb1b9e37864028b2291df239c3268d81163e37246e78b2308a22c0c32a86111bf21abc58588ef0bb22b8c4dece011bc123be57b8ded1c06275c47789bd1c0235645714e01813a026c7004e03813a026c35381b515c638061cb8df49bf3114458188e715ee360458f8dcf164619544008805161e2bac6fc8819120e1d1457185dd15f537e640c881d120e1d143a3834f15c62bec5738d590086271c2128d7a9be306d46ac8de99bc61a9a473c6891b022c7c6e78b23115a239a6c0cdcf1bed358e1ae83751b022bbc57180f1019a358a6f1c8e913ad37266e78b231be6373c6e48b229b9f1144326808100fa18e431f86929b9321dc40c887711ce2bdc44a8de91635239e6ab8de08d131144326808100fa1a64317869a88a319343448b271b9e2c8c6f18aef11ce21dc43c887b10fe2c7c58d8af710321d3439a874b1aae2074381873f15ce2c4c57d8aeb069e0e6c587821103ca2b8c6e480430b8e091425b845091cf37c44738df9103a2c7a473cdf11bc61a246e78b23164e19546f98aef10321c0c47385c7096e2004587873f0e5e1d1c58d8b1315ce1e541088dff90ba25b66d086ec91cf20641a78aef01b2379439f872f0e8e2c6c5898ae70f2a084442e8a3311ce25b419a4df18d12020403e8df09bfb1f5c6fdca2d145e27fa6fcc6891b9e37de3fc8b229beb033409c4de38d12373c5918de31be71fe458f4de38d12020403e8de3103a37c63578def8c0e1a5a6f6cde1164537a639f8de590022c3a6f1c6891b9e2c8c1bf8de1900a2baa6ebc81f070a233a6eac09d0136374607c838b026d373e326808100fa)))) (q (q (q (ReplayFast.packedGroup 6 0x2e327accc470b062f8a7abc72f0e7e3cec2c18c3e9eab239c3524f538f2a376c6d94f518922077436e4f4f846200640ea8c9c9e9b378c6d24f4b9e962fc42e78bdc9e9717342ea8bd69e93338c42e4f4788963b147a2c8ed14713d0e39f86da9e8310246444f3f85e20d942264f3d84222f2a79dc72f0e8a2f8279cc39b10413cde20483329e6b28c442e4f338ade137a798c385179d3cbe4128be29e5b129c2474f2b8ac2164a794c2e70fb93c9e4128c489e4b1cd440d4f2387162072790c14319013c7e2c184f29e3b1ce440c4f1b813202543554f199846301432b8c14960f2c1c009800f002226b278bc2f1152926ae4d589929e2b0e6c40e4f139056312a788c1b711c224d2787c00713393c365bb865716e90d5e1ab836106da2daa1abcb4b06ae2d32784cf091e16304c3348c029e17196c3308c009e1330bc608865718413c1e615861718393c162b1856d0a093c0e1fb83c108993c065a8871d179d15ee2c0857b19093bfe06783df063d3bf607185bc9df73bec5a6837716593bee1b1836116513be61bb804304913bde617861718413bd63c5806f1de712bc36f4ef185ae0b6c0ed4eef84561c02776c56d0ad2123a775c03f0076171a774c5dd1ab13b9e0da86a89dcb309c30b8c189dc33a247704ee387fa10245c54e8990c23b747444ee1974a24c45c44adf95be311a76fc0890d2d3b7620488609db7160c02184f299af2da46228cd717453b6634885710d2e02240d287c30de2171a76bc0890d311a56015802906411a4634a808b0d213b5604380830d313b4e0d281049cfb39f4764cec90bda17cc59d4ec997ba17c45994e7d98562d142f78be69a3f12a42804ac3893e140255dcac31575012e04d804a9a0f341c5a6835b1651341e1b8835916592b7e3b08c3295b7308c30b8c1495af20145b54ad39672038c5c94ac39586300c2ef8b3a959f2b2c32885a6959716ac0bd85a6958f03fc1a34ac38bae17c459b4abf944a175c5254aab802a2aaa55dcc2b181a17645a24ab7807e00f43804a9783ae2a5a4b1c34f072e0dfc5a18b9d036a258a559cb2b07162daa557c70516bd2aae0638aa786420c7c156820095471ce440f4a9f87ee0d6422645178a2e123a54dc1b506e2115254bc2a103fd2a561fb835904220cc4545cdbf089929be354895f0fbd29ae4458d1e94b71c346834a4f90fa3462492c7051249006e541801a949729ac54f4a4594ce2a6a51fca5f152d28f652b8a94945f2a2c51e4a2594e628ba50fca87144928765478a1e941b29fc50e49fb94c628324f0ca5313f5274e52589e0939f29ec4e949cb94ee273a4e4ca4f1395271652d89c8935b29bc4e24991948e26b24c1ca45132100e60138038805f28fc017401d803a260a047c2cb1d91012e013804a808f009c0234049804e0122009c013011d0046008808e801f003c047401b95a6006a54fcabb00352a6e55b801a952f2abc00d4a95954e006a51ecadb003528be561801a944b2b5c00d4a1f95be006a50ecacf00352836559801a93f72a8c00d49e19536006a4e9cacb0035273e563801a93972a7c00d49c99556006a4e2cabf003526b654b801a93232a5400d4085810a006a041c083003500fe01f801a807b00f400d40398072006a017c02f0035260e51e801a810f021c00d403b8076006a02ec98300b9001e4c1800680f7274c03d48f793f623da470c9fb11c1236e50688da9277283449d490d941a24324beca1f1359255e50f89569273287c49c493f943a24fa488ca1d122102a651280a892ef28944e5492f944a25da481ca2f120524b651789c8832726440c9492b932225f2491c991124524264f089ce920b27844e24193925e064a481c92b032523ee496819281532424054407b920a01ea47bc90300f5017647d805c91eb23d402e48e191ee0172003c8e1000d236e46d8006882b1e5420a4d7b86b235ea51dc013147532460198c9098ef00d463b4e75807e39f2630c02918c1358e6b68d6288771dec21d44cb870639d217bc09705ed0bd604b82f4836f02540db41bb812a06ea0dcc095037102ee01080ba83d3008c0f441e78046079a076c03301d903ae01980ea843300d410c421b806a086a24ec03709950096012849c8b0b02642c24589813216222c3c0990b0d3b463a2881e9d9f0e4421c4ec9813e3b2274cc38d1d3132f645c8cbc9ce3028473841178e5a045a1b7c03f06dd29060168a408b3302842cc44e3807e138a26fc03f09bd138601f84e0896b00b425a404b8072012a2cdc0a10b35164e05085928b2f02842cb459581421652068c02901a1034e01480d281ab00a406a4307813e0c1a182c09f06090c2e04f830a861b027c18641c5813a07120e5c09d0395011e01c8046809300e402441c7813a071a64bc03f192d040e01d8102820b00ec08241078076041a118c03d0461042601d8108896300b425840d78052035a184c09f0611072604e81c8846b00f411a4233807a08ca259c02d0965080e0158202840300ac10041ff805607fa756c0291d59398e29a8e629d9b1d1c40f4ecb8bbe3562764c29f06113b1e3bb86da9d8b06d41b3844e9d8713743804ec18fde15943fb4ebf87ea217a75ec35519153aee24486fc9d7337643554cd1840a33423b9c39914291dc63b8877300dd23f647e807a9d6f1fe45fe4eb589e613d4241849c9d67) (ReplayFast.packedGroup 6 0x1bea2acc5590dcd391e06c8e4699030f1443f844c88030d4420080e9066507860f08c809b7736ec22746718ce212f42da5105835204c2657c35107ee32ba881c1970211440639d881ea1e70034005800921e543fe6ee898ca1fb208c54750fb903a20643a3839ea1f320a451750f7823e25a419a50f584221304479441188220ccc0c78860a1cf1044872c0df06652786004800b001a439451790e713c243ce40590ed9cd22912872c00d00160024876800d0016002487290f288af0c8422b8322a1e71fe450f50f192e60cd2861d0c313c143be1cd8ca4a1db20144f050eb98fe0cd2872c02900564392874d04d145d439e014802b07c20c8a872c3910641438e2068eb0a1c3195c6d250df88a6058c2264e118ce2384286ec657215d436e3fd8a1ea1b31fe451750d7918a355a86ac6f921a71bf43d78230a1a333a485850cf81ee0722866c26904da0b3418450cb873a2072864c2f10481431e1088240a18b0bc454f50c3900a28ba860c139026a065c0e450bf80aa378c6d950bd9012278285dc803145d42e63b0801aa16f409c22750b5905629fa859c19b039142c64038a76a15f227c6d250ad8ef21ddc03750ab872e42a6066831ea14f16ec71ece3d0dd5429619484f2a147084407184c10e2e010c74389c3138e346c4918973048e048421f8336a14313142638c74a13f0f9c1f4806ea13b164428244e38912138a84dc80518b142661e08f16a12f07ec36d509585e21c9c3ee5093879206c422a50918666420c20088fca11f066c0e2508d83f61de43bb831d064205e40374a25961600440078a24a1170dfc1a25085806e320c8425089915a3c52843c19d020542162ac8191832231ca841c33305860cd225cc4b90b754206113838904d13f3e4618fce9ae716a42d5817d1ae5328677f8ca0a0ff0044009803a8cdb19b4029507d8ede31224b2c58b12c941ee2e3856d06dd41e62f985dd181938262578e08a0ef1dbc62550758cd23012839c58f0d8d41c605580d09c231e6c25e8e10a0df231478a506d824241ae49189c68ed723e43b5506981160412833c5a90b5618f4832c4f920c7122425950618c5e16a27bfcf7f1f21417e36086c70ac61652822c365208941766cf8446a0b726cc2c250598d0219f47cd5057806200d456281e50489415604c80970fb9414e205879d10bd35463c28d50a0a320944138c18a09f05cc36350498eea00ac01686de88a31144824504d805200b4533863f0b5d114604e80a108a21b1a825c63f0b51364e0e18d92a093027405086c4a08b0ff482290479e8a2182822c3bb1ec1410e3178fc2a0831cd440f503f86e23f527f3c5ef1fcd40f62c185ef1ef2189c3558629201940ee17687dea07324e439580431df2036c27881e9092a235a162c2bd058a091a81bc247048a0a4c17b503586e206d4229503384161ba2818c5a7205f122c29a84b2a05b0ff4548502b904a2dfa814c74519b1409e47689e29f4f07747d35025897216d2811c2bb048d408631c85a89fe73fcc0dc501f8ece1f5a80ec6db0dbe1d14258501b8e7e2f224f8c79f097e27c40295019895a16aa803c2ed0ed21f624fbc5c50b5202ac803457b813215ea3b5c9f70ed5405e2de88e9133d24b649689d6a02b0ff479fc3bb1e7d404e4128bcca0230ff4430500f8d563da4806c1ad1909402e2b08596a013160c7c850078b52169c7f680d10912183c03588310ace146a802c76f0db13ff630c8ffca0070ff4800c3bb1d893ffe2ea81658b0636940b286aa9ffb04f42ff4ffb8e523e427fcc04309e13fde0d080b09feb06dc7f9c8f7126914ae355852b0d4d3fc611787009fdf08a41a24fed82da02b40684feb875e3fa649789869fcf010c7bac4f31eea13d278fc03700623c7c5584fe5977e22f45f24fe38e6235a27f0c62118e53f7e48e89da9fbb32343764fdb8f3a3ca27ecc40d081631ca7ebc577097a13ca7eac3fd1fa70f04548c1b5089d281e575800f002600444f049af8c46281a003c50d135e01745488006858306340c3812084e70b04139462b8c5623844e84fd1802227227b3c011143d189e3138f669f9f1cfc6664fcd926631cc0db8fcb8aee1aaa7e4c0b30b513f1e010801f0002047a7e2c4ad0dc13f0e25685a69903077c6404fc18ce2249c0294fbf8e262d7a220c66308813ef65c0879516f93eee25b84ea9f7319842dc4fb79a92136c64e4fb59b8a217a7d9c1d905093ec64b58a3106663ddc4304faf97aa0fdc5d14fad81f233027d5c22d09ba3e6a7d4c093012e09227d3c4910dbd110622086a49f4b2bbc5718dd516053e8e3ca8bca9f431d1440c4f9f8e7e206a7cec0e316513e6e009800f00793e666258f978ede3e3a7cacc4b1f271de436f4f91808613d27c7c72d0db53e363b185810fad3e2e0718b469f1308446d84f878f4a1be2495c92b14713e16397873f1f0730943ca8c288c4b1dd462646218c4a18846414f818f2a31ea7bfc95b123d3df66d98b429ef72f243978bca9ef3160c2f786a49eef195406c85c49eeb120c24e4b1196222b246424f738e562f7a7b8c5ef00863dbe0da81209edb03e42e24f6b841e082c63a4f698c2a3d9e2be86a49ecb1b7436c82af03fd3d8e64c85929ec30bc42264f5f81f20d1a10dc249048e073c10d4f5d85e22a6a7adc82518993cc67ad85831e622e727adcbbf070a)) (q (ReplayFast.packedGroup 6 0x4dc0c681850706394457b4c7189c62c4c63688ef0e5a2c6c3998ae70e06235406c886f15f6452c549809d0136024452180e301d2039c1b08ae3102a04dc5078d0318fe23a46388e07204a19c471d8c7498e30d841048cdf0ffe31c271dc40f0f3a2192338c8e90ce1358e10286fc98db1fe43fe87fb0ffe2c8c57f8b0f15d631b436c86db094e07d44c880c70b5240843264c6d8ff6390c58748d59b3638ec6368d630b7221bc57d84e31626241450c88d50e3e1c9458781179636045c58b48d589c62c4c8a5809d013620543ff834f11aa2bac6fa8ae298db31b43fe8aff1c76169a721cb170ff21dd45914c6d9b3623bc36a84e316261ccc5738703229638ec6b185b9120a286440a87ff069e0ddc6364e3b9c861932437c86f11dd33e61a7837719f1386e1fa88609ac7028404e86550cc21afc585486f89c62c4c3988ced1b35138e2d884e31c0e358c5078e1b11de38ec57d886f1b3538ee474805490df1b8c2d88e3b0e8212b458d886f0f2a31f270dc8570b62028404e807d0102386a6b1c8570b62028404e807d0102358c70dc5d10bae176c57f8b0b15f61fec58790430d36193435f4d639c0e16c4271914b013e02743fd88150ffa2c3c3fc87ff069e2bfc5918aeb1ac62bdc1f0847f117a2c6c3ca8e030982386c43744e38dc6028404d80810e061c4c2718afa9c0f1984585809d0caa028470386bea29b03342d444e38a0a138c283514b90ee220c2288b0a8f9f027c04e87ce9a57105c1bc8069229205b40b983b708ea20cc1658d2b063945261bc831ea28f0f045c451458e9a450e1c4881aa283220442e513f947223b42264a538692294c1a3513d82f6290489dc01701a544e644a8f029fd30fdc54f8fe9075944c6190831d02f244c289bc31d226b0f4c1ea806ea2670c8418e86db0dba05e42a19131856201ba897c73b1a2544b61ca8397008d44ae4848a36a253177470251278a8a05f4037512590aa448e2d686d70645448639b911f844a1bea88ec8ad1a9d446e5778011001e004c51e511998f233040d28102a22f44545e9888518b1445643c889117a9444e5e98bbb1cda2e8287ec6fb0df2133c116803e92a7102463d83310f26254a879c0c7019e05624e9cae30022004c00789d2a1db0d4419850e999420cc4199821101c62cfa86dcb4b16fa2dac5c08b6f16da2de486cc2f1113e2a52650cc89180d0bbe1778c8480130024650509f8012427a82cc00920b141fe004907e9aa300246a850ad801242b2846c009211935ce0048d729f5700247d54f9b80123e6a77ac0091de9021600480849dab002476a40838012020a01dc0090075021e0048086807b002401e4eeb80123baa01fc009007d2ade0048ab68c8b0024322478b80121e2a12fc00904bd1dc600487709cef002473b4445801211121f1c00907c5327e0048c9e990f0024643406f801201ba868c5430965430e334885ca17b0aa418450bb85420a12824c009209142d641489c48a9f0f8422e854ea16305dc0e3454f82e60c7a0c8c54f032142064128a0ca09b1ed438050498f261e5455b89ce9f770c7c1918395040139a633086a494ef038c08e46958ac6164a0f1c6570b6900a608080278d161712006c0e10cd616e2005c2eb03c60902004c009001a002c0148a77217a0024006800b0d2a00a453b802706fe436a547c10106992a1e7dd85c29507065c23e48e381b2238a53fc6690b7129ee334886094e7195c2dc4695805229dc0058009001a1a5485e4a678982429a531c73b2101297e1138e9104ca0b3c1844067838a1b12014c0670051294e16c82328053002c004800d14a62a1c01490c280570b6c1194029804e00a4015837f0641295e511898694a700340058009141a412486c49e1837a1afa4d8c2c305721132033d04914fd01962a68588805b208c5174027804e0024006800b14ae278452f83f7138a100c5314027805a43cc52989e114be019c0328029001a002c004802b004e0c8c4d88a2f07e221fc531c82f151d26c6016802713c2297c4d88a73111642d454749b1805a009c00680090016278452f89b10036222487e49b193622a1c826802d004e21dc21d90b0948f174c6ac49b1805a009c4f08a5f113a43a2016d0f314a60d3c34a4027a1e6294c4f08a5f0052003400580090056009c6d3898913622a1c1908323072a0ee44e4844d05e200b4541443b8e7e2062016c00d0012002c529802900560c8c523802d1cd2299c4018807145e29dc21d8e66804f00340058009004e287c4d8c00d001600243fe90ec804f009c52b8331040a0ccc8798a5313c2297c014800d001600240158321072a0e5c4e489d30422038c53d8a4b195639a453189b114ce444c85d88b721a1444e02185e9131a239c4c489a3123a0034005800914e606d40918803145e2a4400d85831f22167c3564a91916a31a2013ca57066243cc52989e114be00a4006800b001200ac0138a8722260c841918a73072e0ee454889d2804f295c19980d921e6294c4f08a5f0052009c006800b001200ac19183b9089e06a409889d3036a43a6539800d001600243fc87fd21d1444e8798a5313c2297c52b8029001a002c004802b06420c8c1ca83b91392113410882f114f632d454151119b4e28cc4a1510f898208443ca8e82a21b0bc4885c5830fb9441606c9104a2130a4c22651078e6e) (ReplayFast.packedGroup 6 0x35ec0ee81f50492091452982ed0416036405a811e9af739dc703801514a502766e78b0f0e5e2c4c3a38ae70e06084404e8ae3008635ec1228af703ba32f436f8b230ebe045a04ecdcf161e1d1c573872f1626084404e809b072e04dc06c8334a323045c5914d6d9ada20528a0c6630f36450208bc1171c9d463e39f8ce0a31b0f0486241178ff22c7c08b808100fe01f44378cb79b9e2c3c3a3809f013632da8c5c861164d46260668e3187260c8265bc1fb196d34a60fd8d28858716a405585c4822f373c5878ae7058638c45899189163e1c9c08b518995ce0b0c7188b131b9e2c3c7178afb0e52045a8c3c40321d938c66e78b0f0e2a1c5c7188b1e85870b0c6f95175906a2c1a697c2051a5d26f60598ddd02451f16376852fa1e227d2161cdcf161e2b9c1618d4d162614bc7248b1a8a5f04445858dcf161e38bc57d89bd15c617bc72085830a5e268c7c884910b4d14be0888b0b0b06224c8ba42c395ce26f45718dcf161e38bc57d8111161601fc03e8081069e14bc39f872f16362c4c449858305862bdc1c88385140e2bbc3e2917594061f5c842c7951cab2c5c4158b268f8b08440888b0b0b0617bc02183cb1b4e268c1238245066a3e4427982e703be120c25f9174858704445858583112617bc021809114860b0a297c34f02222c2c6e78b0f1c5e2bec57389bd15c617bc021809114861f1458d88930b06395457b82c3836a0bc472e8a031412282c1e589a311ce23b412382491f2213cc35686ab08aa114c84982c3053214bc8424e55810201fc03e839110dd1f166e78b0f0142027c03f80811a66395457b88c319d21fdc3fa876f0f8939565938111161621f41a78ae71b9e2c3c7178afb15c6010c03f807d010206d44028aeb06fe2bbc8c28919123a340c4c488ef1faa3954583518582222c2c6e78b0f1c5e2bec2f78e411f933f24091518391863ce28c0c1d7040145fe06685aca2fb044458585e31c82453457f517b843e0d128bcc01501a945de4158b16a2eb2a4c0488a4301be036c63a5173883a29328b8c79b0fb945be19a8daf048945b600b80d0a2d3044403e80810b8620c434b51638e46010c1b881b505e2160c35589db13ba0f2c4d18e2904923e443668cfca2bf0a5c14d84548a6714cc29686aca2ab03fc0584fcb8cc63f2a716c65b10b9373e6e78e2c9f7317347dc514f83aa0802823c76511e137961ac870b04221ba44fa8c6192e6337a4e0c9c1146527be10889ee91df222c32d89308ca7123427040038806222c4e3892111da276c51980028c6706d46c8845193ae1aaa088d14f15fe044457d9167163e373c5918e2f1bc904466e78b231be6373c59191630ca62bcc1e0845122be18cc8a78aff0142027445588c10d7e2c9c58d865507fa45b458185a70b5212444778aef1dba28cc51c8da7134623b46308f0322d20ccc22780d9022a04442e384b709e21f542764c6195de10dc03f807d00c202040318c6106a2281a477d16d0ca62bcc8b1845111562c9c1fe809d0c66028435f865511822c6c6e78b230782457c19388ef1f4a2b9c8aa82f1208e11328b6c65315e6458c22888ab164e0ff404e86330142453c57f86bf0caa230458d8dcf16460f048af8861147223b48b688ef15ce0bc479f844d15d645547008ae291df11441c48ecd11dd45b63298af322c611444558b2707fa027431980a1229e2bfc35f86551b9e2c8c8af88611466369c040807d0b621a6c830807f10de2bbc21b806100c638046308e1b15c545ae82e8a32a2d3373c591808100fe01f48a78aff15c6380443751679b9e37da8b2c66900a9458e2288dcf16462bdc4628df2a2c3010c6b7515f90ee11428aec72715cd456e1c5881e85df0ba41774e4d9c9a2c3a8acc72f1035455e06c8d70a2ab027c04d834f06e20d9c5738aeb10022c3c0fd874704d9454e1c08e908327101c0c948ef91de2c3a8a8c72911bf010c1b888dea29f373c6be4955892225528a5c1dd048940961e3844c98d71ccc6354e5185e21152721cd3d15fd38ee4058a069c37100c6454e07864202ac73b4cf9835a1a9a676c2970899193631c864c98e3323451a8a4e98db06d46e448ef916e38b246ac0b30245138e4048a0681d70c6436d40e589c62c4c07285d10bb62bfc57d80eb11dd21be4028a0681d71cc467640e589c62c4c8a5886f15f6235406c8c6d0e0623bc3998ae719f2205450c890501ca381c81240e598da1c0c8a588d501b2138c58988ef0e662b9c67c8815141e381c63687032296235406c84e3162623bc3998ae719f2205450b8d1b18e21cb458d886f15f601fc03e80811a06039407582078ffe281a075c55d15de03645498a431c762b8c06e804311b6081c10d82f115ee386c69f40e5a29621bc57d84e3162631b4477872d163619c4681870311aa03643998ae719f2205450b8d1b18e22bbc549809101ca03ac3ff8aeb1c762b8c07080431202081e1738207048d38ee04e809b06fa04da072c0d91526027404d809101ba03945718901026e1e741c18865080a2bda075c8d501b2138c5898c6d11de1ccc5738cf91526290c46b891301d533e604e809b19f103ae8a5886f15f6138c5898c6d11de1cb458d86711a0631c43998ae70e0623545498091102a285c50d8d1b11da03ac070804312021e7417388650586091a075caef01b2027404d8ae301d6))) (q (q (ReplayFast.packedGroup 6 0x7ec8ae8b1a8c9b017c57d8dcf161e044458587030e8a2c7c44e8814812302445218a9316462bac3268afe95d702446a54ae3895a366a549c0911be5045e08b875f00be2bec6e78b0f0db2200c2568afe80073b44581839715c6373c587805f15f638bc57f8d7d1b9e2c3c02f8afb1c5e2bfc5778a4302222c2c70f8b1b1bf2038c0da866100063ee2048cdcf161e017c57d874501222bbc0888b0b00fe01f404088191526209c4508b0711de2c9a549cdcf161e017c57d8a6b9c5e392a521c05f15f6373c58781111616290c58f8e2f15fe179457187cf872e3b42048c05f15f6373c58787cf1486024458f4a4382222c2c2f8917d15c51f3e4c88b1f148637dc326cdcf161e017c57d84ad02222c2c58f889d086e19343e786d90e061d243a0917f102a2b9c58d8ae314360bc40da88ed08aa0ee442a882311a1290e4c88d9b163d26466e78b0f00be2bec048c37f1da1018e00a81f51ced017e6e78b0f00c6264458f873f00be2bbc04888a515d5027e48e83cb0242238c12240918122378202fc091164601fc03e808110de02445918e4f00be2bdc4c88b1f196e2b9c1ac809f146624740888b0b1c022b8c0da80432309027e0488b2313222c7c03180b5148622a4593809f0142373c587873f0fe21e4c0888b0b00be2bdc44b807f00fa020470a885d15e6196c8ba4991812237da04ec403042243b2048c1111616017c57b8dcf161e018c70f8b1f113a02d403f807d0102208c4138829164e2c1c579865b202228cc6d580910e061cac5739097040d02460888b0b00be2bdc44e85ed00c602d46e78b0f102a1ffc1b98aeb0aa22b9a031c05f15ee02442728111161601f40408b1b22ee2c9c8b38b1f013a2c4c1b7870f0f2a018c591882714d61a5c5198d9f088e170c5814063a2ee2c9c8b38b1f013a2c4c58d879500c60444585805f15ee227c03f807d01022c5c4188833160e2bcc32d861707de201451b8aeb11ce38047bc8ae2813b373c587809100c6129c8bb87cf00be1394088807f00fa0204720872f0db602744678825104e1f0434b8d490df6137c0ea82c3132126e642588ce813b373c6748b0e80c745dc59387cf02222c2c02f8af71636227c2c1809109ca018c57f84b10bc20444585807f00fa020458b809d10621e4c583865b0c26376c352405f8f9e14c46e78b0f0142027c02f873f11861fda02fc05f162d018668a8f9080bf02448bb84e5010201fc02f8b2716262c6c3ca870f06de044458589b900fa20c4583865b10ba28cc6cf844722d22c0a02fc09100c6139454984b11b9e2c3c298807f00c2020439786db00be00544198d55050a20c43c985190eb935566aa88251645017e6e78b0f0e5e390402f899103ea16a440f839b01a135560888b0b1636160c8bb89b90122018c2728a9309622c9c720807f00fa02044188b070d2e185c1618b030baa293c69ecdd91cd12a4e3e78dcf161e02442538aff0a622a4c45c8d7c952700648bb8dcf161e14c4048807f00c202045218b17013a1f0c397881b0db60e446a781fe813b122c00c807f00c202743ae4a439b9e2c3c050809f1c3914c68b38b1e82cb196c30b86a481cb010c1b88248812302446e78b0f0f9e1b6204ec833050902460728b1f013a2c0c6e78b0f0e5e2c4c381873f16361d1c5738e550982044458585830baa2a4c0488a43110e19843ca8c7d13ae27fc4cf81650d561f743eb84f309d60b9c17882ed0a62010c11d8c830dda3f346468187146a2192072c09d16062c5c41580e5164d1f3e58b8dcf161e1d7c3ba91908d3f175402a436d8cc216f4671844a813b373c587809d16361cfc3a1872d163e2b9c05a869f069e0db41bb836115d62b8c57780f919f61b7c0ea8a528d3f027458d80b51b9e2c3c39f8b1f0e5a2c4c3a18ae70e0601fc3e78aeb0dbe07d4119869f1c8234f42d68d9a9a7b03346cd4cfb81f20df41a4469f9b9e2c3c05a86df03ba04445858b1f0bda2b8c0218cfb04221a7c5774cfb816a028404f82451292346c6548a17102a21dc67d87f28d3f2b8c0218b1f02222c2c2f6869f15ee22740da8d6d141e28646818ddd024203641a683f50b8a1954439918a8d3f010c0888b0b0bda0de41a4834501b20fd420e8b271106205450b8a0f1432346c4ad8d031bba091442f886102421b9434f84f28f9f027458d8dcf161e1cfc6aa4497802a034205acdcf1c99027672087031b9e2c3c8b38b1f0e8e1cbc2d38aff013a26244ed8a03146634f472085a715fe2c4c5738dcf161e0444585807f092e2bbc7d2837f1baa35ec0fa823314a60d146c583f5063e0ee405a8af7113e3d8224bc111161639042d38aff0bc2373c5878583152602445218211092e2b8c1af80430f9e2bdc65e8b23022e224c3b387690c461d7c6d986ad0dbe06240d981dd190609144a88ccb09e612fc63987991e511f3e1af811116162a4c0488a43113e0bc40da8e5d0fba330c356915f0f2e1e647f04497920e21dc24b8af705e242143ee4497920e21dc1cb9089164e1e5442f8c7b07ea1f3c579409d9c82459c58f85a715fe373c587874715ce390c04e8fa506b2125a7d2caff15ce16c47d28371092f2bdc05accbd1af902763819167163e373c58787470e5e16c472085a71c86268c6d383cb123a04445858aff0bc22c4c5738583013a2bbc7d2837f1baa010c7c884970926) (ReplayFast.packedGroup 6 0xfa8fec013141947168ff834d1c8647148fe803aa40317ac2f38b32a3ff10a454751f389ba106c20c91f2a3fb136c38051fb8d8e19f42ca51f98b2a1b1a446c88d18a547de007801314390a6614c82eb049147d620d807f06f2106465b8348a3e700448ef51f18f721edc65b51ef8f5a1ebc65b51ed8fea1fb41558304a3d720ac5e651e98d1e040437b85caa3cf1e2c3f851e59056309a8f1c7ab116221d28f0c37b1d21477e26d84dd001e00fa761c22d00221eec7614a4b8026003c0088a4aa3bb08bc7d585caa3b7029407651d98f622c428ebc50f0ae614ec24751d587be071a032c4f100ca13d2751ccb701fe08a4751803a84d709ac13482a706112c6e1bd8b1aa3a7474c0bd8fe101a5474e8e880d31aef35dc03751d180d605cc2ca86be9bbf0ddc02188151bbe047a377c37700861bbc40a51cf854e0c1a39ec73d0dfd47362b084dea3973f842d451c983ea0c828e3c22f084e0d128e2c7bb0f7a32da147c1fd22621b7a0f3c1cf057e0a3c0f351c39bb61aa28e0c2cd060d46fe064831ea37b0f7c1ee806e927f16a42d381790a8601ba0f3c219127e079a8ddc74f23730e2440f51b786f644c28dad1b516620d7459651b586ea0d8c5c551b396820dd45e6508f8d8e423c35e51b18e9634ca8d6c89f235946be7e9885ca35b0bc481a51ab83da0c728d4caf31e8a23ba8d3c809180946964008c049e671bec79986fca347442460751a1900a2dd28cfc1f50dbd46761418010a213209460447eb845a087c3aa43d18fd61b021e7c3d1079e01ba1edc73101690f661ed83d900dd0e8618e83a1064533b6260866917b50a6e14d8cec85330a64884519b86b2082466f5127900220145bd4357869e0c841ab40038006449a896c003225944c60019130a26f000c89b5133800644ca004c0030011427e001909ea0b3000c82c4d5180063542856c00321594236001908c9ae7000c6b94fab80063eaa77ac0031de900460018010801f000c00740138006004a322c0030c891e2e001878a84bf000c12f477180061dc2222c00308890f8e00183e2993f000c64f40478006011a024c0030091325e0018c9680df000c0375199983e29ec62c51978d5e192a8cac0030c7618dc03751938cae01528c8c175215146361ba85df1029382e2ed8e0aa3170df4850c0cd214146164118827184145f615783229ecf000c0098f66a2ef15b42b88d34a2eb000c322878ea2d3000c0fd90970dba150c898516798a6100c5e7515d9952393a89acb9504223092890c2f1048e0f2c4c48a92a22f100c1994e858f2a1c3c74250db8d821b1429e8594a17723046e950a3800644d2850c00321520c840049095855a421e0be83f0a10b0ac415783249fa3000c0098fd09627000c1a486fd16261bea83fce970fad40fe81f888d111e30a281fcc2b1126313a81cc88d11222f3a816c5c5200702ac0814577897e15dc2794ff585b608c27f0c0030c7a19040374fd7900e2ff27eac8651fa736843744fcd91123ede20188649f67000c008800f002627127d2c2d505093e6e5e6888518913dae88b8c549e532e944428bb89df3200c5b94ea1800612b47e186d90dba2b2c2a282af00dd39de1cc881d1d9a22e46fb4e5593e624142ea866100a9393e10887170dd539361cc88c31d41392e2b3848d0a31390e07f834c9c8307bc7784e2f8112023426f8e1f802e04126a5c19d1a9538760b981c49c371cb437d4e098e621bea700c1730d7d37e626885c29bef2dec6f9c801170924fe49f89369bc315fc24c84ea9bab19f43408a069b9f03f4041433988120ce26dec5950d7929361118a4c9b3706bc2bd4d8f845e1bea6c5c56d00fd35f61a88cea9adb20245d84d6596de2db41e090da9aab2edc3b08bb09a9702bc0ab4d1596de2dac5958b6d197b0d6c1fb8aea8e131c243828be4996f000c007907e964f1b9c385870516c52c8e4d78bf10c36304a58fc0f70b892c6e1118344962f000c0088013001e28ba589c1a3192d2c4616d807c961704042e2407d800601f2000c00116152c0e2ee8b02961f0d6c70d4ae38e5e2b8a509c5f11425193e001816d00dd192e325806b0c9d2c2e019903896070d648514aff806e428257dc0351ed52bde445903e95e7222c8164aef912e3f52575c8971fa52b9e04a8ff495c73f8c7db4ab794f22c42509c37514252a4e44a918c94d71df47044a439136425251fc88b2005273e2ea8fd693231cac77c49758f5e44820c8c0990321194e1698fb28c9b159c32941d783ae42ea298c0af210d045e0018011001e004c4e74111800600440078013147d02d64ba809b8006003c0098011156d02065b28227188101fe0018d8e80fb00447cd405f87163b42001c08100fe01f40018a071b9e2c3c02f8afb22ce2c7c7178d64800714c46e78b0f00be2bec3a2800315ee32f404d4003996e2b9c001899106b22bba001cdcf161e017c57d853100062bdc65e8a6a81430de420e83448137045c591409188120cc2001ca431b9e2c3c02f8afb02222c2c0488a331b56193400180b5163d000e5218091146636ac3268d9f00062a4c589899115de32dc573821100be2bec050809b0a0a12dc3754a9380062c4c65b8a9315cd000e4c88dcf161e017c57d8dbd00052a4e6e78b0f00be2bec7178aff0e222c6c70f8d7c816b227440a8ae31b9e2c3c36c86dd016a)) (q (ReplayFast.packedGroup 6 0x492a993cbd318aa226c628532586fa0c8292dc83124b5067e0cf80b101054c8e1dd90d887870f0c1e08b6ea64346f4192531f885a233c6c3525b82ae496c31c92bea63b4c74616888b17a54c7643f887d178d10d60468434a637004c0078b17247b004491e50d9977630b45d08bd31886314486c8b66a5c3004c00892e0a63330b42eb8c0ea62f4a2422d531591723c520abc83102ad4c4e8518322a4c320145c04b83986e20245c1445b986e200462a4157906a209c0ab9261258e1b5422d882d254a129c2579313086a02146c1924ea6274c149275311987a1e546234d83a37a360a982c37900120c7277cd305100a3be2987c805162d15ce2cd8572a61b176c2e88bd6911b223462c8c5511023142245c535091612c2965cbb30f2a2eda6a5cd4b0c1d32865c88ca116ad49968de832282af209c930882d0862116c16782d5258e1b540ab84a7095e02142d480c7018a0fb4159806e82af055c32a9261105a10c416c842d258e0fd4948873f0e8a4b2c9869264a4cf499c960889517a94c3665c80d91b0e21dc5fb930d17c6173c604530d989a218451989210b723022965c2d9085a19dc9658cb924c93ade3fe8eb6a617030c05853099c0e0d220abd261104e055a983c7f918953f1e7e38a48a42348445f452618116398c95b4157905a10b49638431011a0b64731860f02ae02bc9308cb9249d4a761dd83ae82af10c40468e630c1e4a7436a815702de0c8c927530597fa202c5c2530390062ffa980c08d08554bfe731848b010d4bc6978860ea5fb3af46d68866a5f70de455352f9918633d297bc6870026003c77552f58b8a170c65b80ff09ae00fa979c5a919724534063810489f313e497652f1a53a16a2977cd8724fd4b169629010a5db122426f5259a4b22f3c44b8c28a5d70e4c18f4ed59dd63b52974c00f00354b9e2f08c02a5cb48f45174883910630a2971cc53185e226462b52e1801e283296fc8070ffa30da446c88d18ae21ec627529d815a4a7296ecc5117a6227c61652dba4d63164628888718594b664168c4ca5af01ac03683f0a5ab3164628888917a54af60f882b288b7116c95e801105aa01fc96886d503b543d661f8b6317ca2e745a190f51815223643c888ca5a720145c152bd834e067c95e860ea5a320c496352cf85e22f22966c80918654b2e20c833d2593233c40e52c7904e4afa962cf4515ed4b0e14081daa58321ec9334adf95be312a95fcc331002312a95ec8311cc54aee430885f24ee1e5493c5257900a35927ebd2571fae30e295cc8ed23594ade0d3819f0c1d4ad621484270021116e41a92a7105a116c25684a90116023421a84310b524acc413927ea5674a8406781f100dd4a760b6815688b7022c41a808d105a10d421892a708b61b5425792a1104e4a4e418924ea517491c9454c5f98be2f9c60685d5185527de4fb85c2a48f20149235283a506315c94e8c58a2ef2dfc40287ff18a9116e0458835011a20b421a843100320054259806b00da14d429d81570c1e20c4413857122ee0a24949845b18961d4c893821f03da076a22dc45b11862072958cb7910fa2e1a957c7fb18654a6680e9298a55b04d409b817301a94aae6128bb317962df48008b3ea55344d45ad52a79062209c952cc4b10062fda951c831104e4982950d1bd253f0de418e529d911e30ba94dc831253331243fe8bf6a4b720c4413925aa52f200461952898ff24a2222dc45f08b61fca941d2972506315294bc879110630b288ac38f21513dae88a8f6aa52b20145bf527fa24e49fa949cc330ff63122948cc4b251f1fe44018bfaa51b315c3fc8c58a51731543ff8b84a5131fec61c528798ae4a163fd8c3aa50721f461551ab872a46aa940c395063949fe61c927d90122e1293dcc59181e1984616525da4ba301293ccc250cc2301a93bcc531816198461452758dda2f8c2608c08a4e73d148d6527189822f8a937cc3f09822f92936cc3b10122e1a935d26918a621f4614526990f6224c617526798a621fc5e7526596fe2014931c80b17f9498662587f91891497e6068661185549763308c22a4b7495c6255259912a224c5e352579002200c5f95255a4aa495c59a85d917e1495e2e685d3167549566018bed0bca2cda929cc3524a3201c5fc524f96fe49364028c4aa4973154924c7fd17f9491e3fc8b82a07f40fc6288c55113230b2922c7ff16fd490e70e86bea4831fe458b523f9016291291ec801139548ee16c8432a47320c462552378c7616a24b3c73512cd48d64028b86a46704e4766804aa46307ec1c68324835b06b4353818f024148be340867d23ef00448fb5073918e41ca916c53b0a821b1a915c41908f948a63d387a9196d445688a8bd110fe315a913c06f237a46fa912c5412379488e32b85d70b69488637c87010e6608c290fc0fd0b9525562488e1689d738a44ad87d712aa13aa90ecc5b019a16a42a08645213e486e0fb8324a433170c2e284dd01ee32da6cdcd9b08a5485e4158b9aa42b1ccc37d4f21827a3c824fcc89b06e63d8239ec4d50e79049609290028edb01744fc876ca4271cc4750521196ce47165a38c511db630b2777c22f069a47142e08eeea41f20244e5520d8fc21b6a905c5ab15960342904c6110b4d481e35785a6a40b3f842d491d101a121c68ff91c5084e21c48ef8700a20f1eac883520389b6) (ReplayFast.packedGroup 6 0x4ce2a00c56d0ae21c029ffd2c3045600429fec27d03b54fee61993f990122dfa9fbcc3f10f6311299dd33b16cd459e8b38b9ca7eb2f2c2018b98a77b4ef45fc53f3a7122e42069c83501a54fc61e69114a7df2e6c2018bcca7db2e6c4988bcca7d7004411492c2a7d32e3c4018ba0a6074c0c62c52c3a5860042069c82701a54f9e5fb880718653b5e0468ed6a7cb310c61c8c5116ce2f4c5d08de58f2a3792834d06918b14f8e1178344a7c320c496c53df901230d2069c0d310624afa069c82701a54f766d690eca1b32d3479f8b8a81a74a8c3a3872f0e7e1b5441693d3095e034c2d290d9252537165dd8c4318a22d9c5c28ba1269208443ca8c7b06a637129ecc80517022df45a58b2b16d608443ca93d586be10246e28c7aa75320145dd5321a67e3a1286cc70321b20e4499050d98c5e4b6c4678d87120e20741a7883127520c8c30383b90b86171486c84b701b241a498893d5169e2ecc5d28b890422100c74153d5a6223a2c51993479b4e4d1a9d4d2db275143d691a8c588c1b2f946058b811686177487a40d3a5264f4c25792a30daa034c1c891bd0639034e9e992a30e8a1cbc39f86d5105a034c30693d510621d1439785a9229a033c9ec8d4b0d161a1c80184e10b8d4f6639f8745095e4f6c8a6872f24ce1d1c9ec93a8a7b71654045856325e14f662d480cf229a1cbc39f92670e8e1b548478817176a0c741dc8c4727af2f345cd8c3d1e2e2d829eac0d3254620b436a873f0e5e1d149e9860d0e8e19344188e63011615a42af85c324ce16a48a680cf038a1afc9d4cc4b20d24c449d992d4a0d32ef46228c5316d22f5484c8ba28c1b35c41bf8321019a031c4188d87119e18349ce93a902091836418860d0c9a398c2e19068a7a720c495253d1902e0e2c8474d4b9a9617129d9d3b314714f3e72c93cd872249fa6b6cd6d16d94f2e61893c990122df29e3c80118614f164008c34a78720045d84d65900a35929e0cbcb07ee2e629dfcbbb25cf20145b652dda4b24b727a5cf4b17b24b9c5f65323a6462f4a9decc510c4630a27e9c2111fa631ea9c7c7f924714e363ca8e14a07339bc9c6896e9cdf084473743c387864e3c5b6489ba072226a9ddcf451c294ee68088fa310b94ede5c393b596da40445b753b391da4ec65da8c4b184e2f345b08af716814ebe7af8d7aa69f4d3c83c85df17b14eb603e8cb706954eae2b684e0a75319dc9788e630ace170a9d3c80516f94e9670e86c0815f02bc01d4faf9f5e2ef29d1cbbb175e188c5d453a197660ff45e5539d834a4e729cfc4031749497e92f8c56a73b0674307535ba6ee217296ad35b1c2a2eec96a8baea73705fc03753998196472a9cbc27b05f30be41594fa39f462f3a9cac37b06394e4e612844717b94e466038d59167d4e0e9c18c08852f1f7414b87d6a6572cd45aa8f5d178139467288c0d17f6174c5a24e51a6562fb42ef8b3487632f2c7288b5e84e70ec413983aea71f0f145d2538d991a393a9c5cbab17222f0c1fb8ca0a7132e3402a8b989e373c6c584538797722d946208c4f17a242645cf5385979e0fdc5ce537ba6f62e3a967d2cf16b94e0e6ac8b40a703085c0738afea50b4a143fd9340a6ff02ac01d537d8ff62fca9bdc3f717814de65d88c7b172d4dde9ba8795173a3b745db537597663b745cc537390022dea9b8c21d03b54dbe0f581daa6db02243e1536b83ee0c729b4c801172d4d9e4028b78a6cb2004611536383e2076c1518322a6c32e942018b88a6bf171c0558eeaa6bb379488d535b97aa2f0c68c8bc6a6b3303c621805517d14d5e68193559812309c99e844aa6a70d1c1a2803b045232da9a8cda110cd4d3e59b85db16654d3699e8860a69730ac5a285e517f54d169a28860a6932eec2048ba0a20704e4555910302694d1e79b8b9aa68b2e6c2048bb489fb13f435e53438c1e1afc0ca92f0a6832ec41fe8bc8a67f2eec1fe8bd2a67b2ed41fe8bcca67707945c2533985f61fca99bc3f717914cd668a8b7881a720d4069533387220c7a998c73f0e9612ca44dcc5111362f4a447c88f17a2225c615488f911e22445e3531f834632da069c83101a54a465c38b8116fa2dc49488b74a5ab293c5d54d659aca2e120abc8ad1aad034e0ab860701a54a6694c929b185222245e3529b910e222c5e75299985e314c44f8bd4a4b72ffc4058b868c6b313c4438c2a88af37646d9433d8c6a01ba069d25b0daa055c2a0833d002e1284253882d104e115c94d872f0e8e034c77c5267a4ce4b52069c3f522ee034c216837f1af63db479188772532200c5f48c0f188631449488c58a5332f5c5fc8bed17fe2fd4948c4c11d09115e19e882724b6129c39f929081a7115c8de80d3071e0c728bbc17b02fa0c8a19ed25b0daa055c2a092990c5e169431c882d22ee0cf498f842d08ae493a98fc6d5249e4c1498f4435811610d250fc37b06410cf631c85a50daa0cf4216845725150cf631c85a50daa4a2c8ca83210c160c8c19d833d01620a8c0ed9331143d45de4168157253218e42d2925b0daa1cfc8bb933308ae10b2999c6390b4a31249459331a32a18e4190832306760cf415181db0c161fe40588a2ea65f2eac0718b2ea65b46f49185299a4b61b5494c8156a65717ac2e88b36a533150494c532997f22fc444f8bc0a64f4c9c947d039189e22545e8524ba51e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ebc5d18b69297a2baaa87c1fb272a11ac136550daa1a1c5c3878b62aa1b2f943888b52aa172e847378b66aa1323146a2550790623132a82c1fb2729540e0fa9132aa0322b440d54ff83f60e5489954fd873a2082a7dd4eb06b62caaa7cc1f5193953de51f8f4508954dee9bd8b8f17822cd41ad8bf117da2f045c78b3515d653d66df8cf29e73231479c54f386fe206a679c35b19e541a69339068a9e31b1435e817729df065c0e254ed90563022a75c35106aa2cc2a74ca2b11da32f2a6ecbc126f653745c754e7912e2f32a72c831184d538e156806ea9c30e7440f54df9b4e52922becb691e6e2d32220c1b51dc626244ed8a3315e6114c22086ad21c63a2c1de83bf057a15f464254dd86b62baaa6dc71716b9536661a94d790122e02a6acc25113e2f2aa69cb6f113e2de2a68cb7b16963a3c5b754cf900e272a004c8270011531e07f8a5298fb31f44ff87dca96f3d1451f54a9916e361a9edd3db268500260049419906230f28abc3f522ad4de61a9836b16592a2e54590eca52732dc00792ac80130024949536d81a6169a0c5c3f703154c8e9918bbaa54731443ca8c58a10b30d43ca8c3a9557022c9b64009905a4f4c00494410b4e2aac95180090e8e52dc9e99441286e4b6c4188c4b232a0a3c1c894c68c1307f484286de801320b49518609072a4f4ca5b88310f12034ca1b85a7103a18dc8ca8009119d18264168608a60b369ca544609a7a64a8ca5b8aab0e0620c43c480d3286e169c2d580c7260a0e4496d8c4b0c6e4c148de91950c120c740f892e5091e12dca1786e7191a28d4400937918754c16a0c8c4c95574f4c951837f1556510414791950b4d2aae95193d3296e20b41bf88310f12034ca1b93052376316c2d385ab1b0e2aac31b88cf2566294ca66810526a6170aa66c0890836532e119908aa60b20c43c480d3286e1d4c2d38d870c6e465446781f7260953261088b60a5d3004497454c7988e525ea4b8bb4a14b429437354c5a6fe2a9aa61c2a705520c8aa60cbf111262fe2a45c00f291502de0ee80b6a97f30c44008c42a1e327d41af80e321e152de41894b6a97b36fc7375103819a0e5c88154739b5a0cda743ce8701c60d7ca3989c6a977173c2ee8b349253130449454b9836a048aa5bcc4b25461cfc94b54b5802e040aa47cbbb17d22d9c5e9948f174152ce4fa8973294952c644e8bca801300249b54e97878234e474b8844a95f1e1c0f986dea95b07f436f54ab976e2d3c69c8ba4a93b52745da54a9a94a2ed2a53cbcf173a39bc5b154a5987a2f345cd8e6f16c1528e6048c8b1681528661381b51681527e0fd8a1ea93b0fdc5cd530181164c02a4dc1f7272952665e783bb1701525e73993d6a92b15bc2b5848f010d1efe04580890f7d524e6468db4a9230e34a24548d8332068c09b50b9801e004485c89ca8f675234620441f8f66107c43a548f898240e2664cbf5285a3322a46ce6f173d522e0088013139552265d98bab00aa2e9a215c08b011a1ec42158874a90f03cc01d45f19466369c58745eb8be217ac5f8548596f217c4595548385a6076411a54819b422492a3fc2ad05520992a3ed085232951d68a680cd18b651d48ca547b985a17c45a3522598b645349129114a71b31445e9938d177551e60b98175063d51de4008c0ea8eb4214069547392e60cda512c013144951c604c80950d5951be04c809316021304279546ba86e51aaa36c3d326d551ae62d8e7c8b0f26d42c354698f3e131c37346a99e8a40422c3cc730b0e06bc35452bd84fe4af24bfcc8d12fd519e04a809708a53f460078fd0a8cb036408e535386f2134426691f5158e4d4aa31c20f0f421ba2a30c037006a1baa812c2eb204946061509180a8bf22ec42a545d81b234faa2dc0d9024148069008b350be62f5aa2cd1f5068d0a3e036828ea36f46dc96b9394a8af0dcc1ba8b28a8ab38a4a29cc47184e3d643eb418ba53a35f40c580a718ed51466d08db4a89f2edc63d8b9ca89b34e45b04aff81ba2bfaa25cb470be250d2a24c1fb211a1b7a078c0f10075511e3698777226114a60648324831f00144db85288313063c0c45023841e408a0c4c189024114a627884f30a521622a22c1b11909510e317914ca8831b44069543f90c221748b3879527e950f6988885ea823504462b543b97d22f5c3118bdca8732fa42608c0ea44f108c21080109ecf0e3c9134631801e3d9a19ec631067950de31785a6a86b20543fc8b6706ee2d1a4aec1fd26250bde47e895d05ed50ce15683f2a75b3b8c7d744cb89964eb2a18cbf10b062f5aa17d311189950b65aa8211171d49c693886eca85700fc01d85c8a853309c44f8bcca84f4f146285425a4c2314223dc47b102e11d2a10cc59100230ea9bed3651859220e5d38b5317c22e347378bbe9103220444152dfa5be4df45fd40d3904e034c41894212549508e1c8831ca843129c95f541f8ae21f02a0ed2711c05506e5ca8623171d5066619880127c909e61e7827900dd505e98e8c59185e225c5ea54158b9e174c599541397be2fcc2f48b3ca66f0dec18f43d187a21afa664cb8f19922cd217cd337176109e613c82f8a8232e7c2018bd0a81f2f244988b9698cf319c1ae836116a150365bc940b9012308aa04cb8110162fe2a03ce55088d501639f927e91cb23944cf5403a622217299cc7b31162) (ReplayFast.packedGroup 6 0x2edca7ad4f5197958ae6f186aaaa232eec5e98c2d17422d1c5c29511181d58a64028b6e98fb13042c18c7cac4f43c44e9546d872a51b2b12d0f11fa1588e5e58b3117862efc5a890f11715588661288971795523ea478c42ac3f30f45f18b9b18122d848788b40ac3b1e24069561ba916055c2714edb8bb21c4476d5619894e3d92878c4c11c9e0844878511f8f72447ab0bc4df1935585664e8f6503fe01b42585613844e0e245898e90ac2322dc40c5519a7d254644018bd3181e33cc5a3560f974e2edc3948b4e948f291c5e0560d97a62d9c5f48c2d217e2d1a506c07d007e4134506560b872e2a8ab04d4790391581e5f8932b17f14ae65df8b5325722ccab02c8c31999580e6d39588ac034bdc5e655ff94ba0042afec72f27f557ee5e98403174157e62da8b90abef15b42b886f8abeb0b4416686faabe71acc40c42d785a60b5c37d55f18d5e2062af7cc05172e3af459e55ed89ba170aaf5d367185957a61cd8aa2abcf2f547b08b68abcb326c03f8c970df5578e16e87c0807b00f401f86fca857004c008942aabc30bc454555df8dfa1be416d87c0abb7200c58b4fb78cc2249c7db4c9b8dfa2c4437c456b8e76137c64d95da8acf15ac2b386f8abbb1bec2b786fcabb7137c01e86fc994b0e5c65255d98ac21b12914d2290ee21d72aebd5c5168d57563888d38a92731146298bd517462e1c5b483c505e20844545409d988631646288ba1013a2d9c951896f0e22524aae9cb8b11122e72523cbc31716291c59855d18422536e3ca8fb49337266c5ef94db1861573e271948aab9b038c59855cb80323d92ae4c8011775571eae186d90a7201baae2c8011679570e36e82af0db12c0e6078c4317d22d1c5b38b03174157060fe8322ab7f0e74766557d85f61064abe4a7d94fa2b3458a8c84ab7b29d45628b0d190956ee2a2878eab7303e41c595811ebd56de1088b50ab6b3164a8595b39b5a3b82575caeb177956c65d78bc7172a39bc5ad550b9776542c5e955af8e9a538204ecc43170a2f4c5b3809d17411fde3fb87ed05a20c12ad6c101196d02e605c8122ab5756ac5eb85e5166556ae2f085ef166956a65f888031859569e5958805168d56963c586d8ab472b5c5d047d58bca06d435587d508a5165e28285030a76165aad0c3331e6e4e7a9bbd3771d124d84432559f97822cd41ad8b8eab3b1d1c1ca953eab33566465c559b974e44345a7559980fe35c2acbc07d04d55436a868c3f16be1ca45f0559588063ed2ac9c389142956463a78818a8b7516c2e5558f979a309ca508f590d5556363738c3ca5ef309c6238be3168242fc5b046878d0e1a2c00892f6ab170d441ac8b4aab130d441995587a8aa28d2ac2c1f90dc155de9f79576ab0707e436d558180fe0d22abfc03b007a0d22abec47d08ee05d40e355279016549aabdc39b1da14a060fd9280aaf322a47355577a6222192abac42301f635c2077c0bf01de02c2ab9c3950e9e09aaab8c06b00d21e3aab7c06903fa327aab6ca3312424e0c5cd556b90062f4aab4c3972acf428c89b831f03fa032403755658dbe034c36d510b8e1e442aab1cf4b00be49521ffc80518850ba61ff82e908a5558642e8c58aabf160caaf4fb78cc23edaaafc2ef0fb9557626286e69db7130476d555b8e7e4012aacd0051895555e4af87d6aaab1f6471c845485770aec3e98c73030e1aaaaa9c1b30d4d10fe5198a0313b610fc35541af835e1aaa21fc865087e1f72aa8c037006600d485353818e9e5382200c3511b4e248420090ed06664e042da554f8e96207a91ec00f002648f2aa6c745104151dea3b8c04aa974da45d05549a7862eeaaa3c747212d55163a38d12aa8720045e4554190622dfaa9fc1fb2a0654f61368269059a08d2a9dc80317d954aea958ba8aa73209c467553791da46b45955535967a2e5ca99cd591b0a33caa47d48f181d54c6102908a8c4b189461d54fd8e9a53f2a97c70f088d54b6608887b181539c66c28ebc8feb1fd473887eeaa57200c5dd5527801e004ca9349fb801e004c00889faaa530e7450a552780222912a89d5131821549629f8596888310dc22052bb90ae4aea96ad31d25a93a8e0808ea2a17f17bc85f54c7802a531a97bc68b25ed3bbe2138eee9bbf17cc6ef46ef8e561bba80ac8892029543e3de8d8ea43b0e4c90e542f8f8e50ba49fc003127d34ae1ea8d2a800317cc000503d912640f274bc8951d2d4b5642b92d4a7a30de4a874a8b86a22a2a494c5d512514b1643e92c4a2c70e149e8512186b2448285fc89f22c53f062f090be898f131c7e042f7812e0bda9a1c62f26853bbe3de8eee9bbf1cac6ef46ef8be61bba8e8c17b23a148ce7689232a173004c85c54638e16518a6f0c71b1bc1059643e8164aa47173c02a542f8dc650ba49fc2b1127d45d62a29174a32717548c94fab845e3eaa9d6c3a5275953ee21b94fa883f22c420f55218c72169a526c41914994d3e406934ea583215c960522f8cfe48ba89ec5a52279000e15880028427320c4788c730426234aa8fc095012e1152a8ec7750db5084e3cc82130dd11e5e3cb8c72aa372f745df8b71147e2cca495c3fd1c2a24ac94e5391a7222e62a8ccbed17822cd46798b8eaa2f537c5195515900e30ea760c7f71d82164aa89cbc31116300aa69d4d3170154468008dbf1d792bae5ea8c2f1692)) (q (ReplayFast.packedGroup 6 0x12241b7803f011a45ec7eac8290861218e3a7873b20f61d1cb6880ff10c6170c832806b0c8e03442d448638e8e1d3c413873b20f65b4408096d5102e1c0c45b88b9114221dcb6486550d2e023443188490b51250651f940a90c703fc06c804901660344035806909660c2400c882904060994102882512824c445e68fd510c62cfa7ead33d1fa9218e9d08c2516fa2ecc43196d79e8a40024a0cc5317aa30bc5f58b49170e17bc2c18367036a2502b6ad5911032207486587470e760e541c496d3ad8e5b4483dd07b0b895b46b6596cf81160694b66c36f0b855b2e80181030b52005c32384b2ad931d341d456c78b56482c0558017204317149d585c68e7b038c2ec8a7284ab44646608c79015603f481086971e0a15c412a873ca08f1d8c82344639ba2118c7af56c58f16597c03756c3933e23a48c956c183fa01bab5fc1d51e655aee3bd8e20aaa72f541dd90012bce4e045a44dd3896e3522499c4bb097e31d2171c8c31ba506de30c9552830b160c7ff86ab030a2b9c0db893319061d9417187de96472c8c60f8c2d0c262ff2b5bd5ab17ba17a459d548d89f6012a928c73b103509461c590ab1e4603348c4881f04a209841a28467291a04e26aecd5d0d92509a6aecc470cae35744838877114222e46298bcf2d7628cc49096b724a25af685580cd10a6427c25485aead7740444198bb6ad731cecb094d5da7022f941c5881f120e44043818877114230fc9378c531aba270c4948c8d07ea54c43754d5d87164e045f291930baa30fc53980d91ab95ade1bf869d00962f942ea8a7301b235c409b948da91a58220a6cd391bf63a2a04dc60f029a054404d822b00795ad62b3851aa88b113422782e528893a560378d511d2925365fe8c0f183e184c4a6469990023052349c693105a1a62b59c1fb25bd0b6e16d82349d233a441138b12ad630b941fc9034a3df15942b886c4943b2874892c4ad15952876067806917d646145a4919117aa5abc5d1835b2d620c8c94081f516d2010c2d486110c8a3f848ca8171185e44942f781b51596129c36a86d7143a206405888cf01b2048448c891d13b61a9c35686551e1215d42e180fd096e457462291ef23be57d43f856b1819e01a46b956af819e0dfc4528321063e1b540be85aea24b033c034806b10ee505c84f8645224946461c88efea30b56fc02590c7819e0e5c8c881388c4b124436490c70c4a1b7a863c4910d92431c31286d8a18f077421b869d104e311438187450e7e2fac62992990b060bc4b5a8bff2d5e4614b5b96b10d4a1ab432a81b516925acc7b6894917460d6486356b18e7e314c21b869d25321d145f5870313ba38a4b58910cad6f1a746088f091f815ad60fe86450b4d5ace21b869d2532314c62d8bff230a36cc32a85c31eda12dc8ae8ba2a30b2ffc3099184ad632094a1756af97d62ffc2f385e90bc2315c5a48c2f072e3472a15c5c501ee50aa4a0c11d1fbe1aaa32fcbff0b4e510440f44c397aa1a742d892a717fe308478486131be220a4a0b4219843225044a388d700f6197c26185b4ad5b20b45d656ab900a2ddab54d4410b4e4a9a440c88125c5061e0c3818506655a6e86f87dd0a9a5a6ab53cbc1112a2fe2b52cbbb176e22545d256a386b62d12b50c1fd0db54ba600992e8ad3f1ccc84b4ff3830605847f9569d96a20ddc598569b85e208347f98452ad3358a45e9556baad62f02b4bc8032ce5295e5fe8ba9171e2fe45aa83c11526295c42256958e7634da698c22d1a62205c1a25693925e4a72b48c77f0fe15a3e39686f8ad1b2f2c5f0910d16bd17ae24885a28bc717ac59a85e31675441e1029106a5574f0495555b1ab623092b45cb952cae0ccaa15c00f28555a260ec8230ad0f003cabf4d9ba1be366a150c2a1050d5a1610b86e8ad07089c90a5681806e00cc2dd8ab885f30be45cb567f8e4a1c9e3938b52acd706d45994c37acd62cd238cc719189e30d438f8be48e331c6461b8be6acaf2ebc5ca83f7178d1c6638c9656acfb327c0fc806e98cb0d74632567b877a320ab3cc72f1935413682692e0941b003c0088a0cacef59745f096758e3e30c2b39cba926f62ff2b38cb292a662d32780cf01179150c6a188bf8aa4730945f88bdd2a46300a022c045026159be3b08b84acdb30d46118b3d16ba4b3c54d8bc899a72ebc5978cd3174957beaf78b7aa2fb000c8be566b836a0d6c53b4ecb8ff2303c5a38ecb174159a69d38c42abdf2e5c17c95eea9732e5459694b91715599e3f882cb03ad59960fe8f92acc73d8c3f8545b927231ca274c4b709d2516ab30c4a72b85592eb258b84acbf07cc36d565d8e0e1c4c5ef4325819a0c92b2dc39322d159666168bbb17a640045c255c7a3be1be2731c5671cc61b64ab895c6acaf1c945ef4c378e3630dab2acc5116ce34e45e956539c724312b28cbbf171a43145a9564f972a39b45e3564da5a63152b25cbbb253a2f4a390c71f0e422d4ab24c8a524fd5446a888bd2ac8f06d459e5455a8aa28a2b22c8a91e4958b6628962d179d590eb068c3884d7089c135564186ca2ca2b1fc1c902e605dc2d4563d96e220245ef563b90122cf2b1ccda924fd58de7e8911b1e2e3ecab1ac0c10b5551f68a680cd072e51f41cb8c5b01a6207ab19c4c1085d58c64028b2aac5f550c5e9551197762e841fb9510ac5b2d0c5ce8c291816) (ReplayFast.packedGroup 6 0x3c3a7ddd3b325a9372600c8f32986f4ecc43047838032122486a4781916a21543c184450f02033c2d68fbb003212ca261cc370986209c4128dc89f73268c7c84faf97822e3c59a8bff175246a45f74dc997ee184c60c4c37996a130c523c825184d26ee5a38bd317422ff462c8c1f036a179432d861b9b9223ba2d1c62329ba2cd2267ca3312424e0a261c09b1fad0f6e5c591471741052e26f91cd011a052a1eacfaf275a4d820e5cba510fe2eea0aacad3180103be5c984031789026e39a809b03ea3e3c077968f0fc22062077c4b718d22304077414b8f5a47b2077c09b03ea3e3c3be877b0e6a540c1cb837f193e45dc52e801919c221dc45487e11c360764077814b15c503be8bb80ef0297033c2d440ef8dba124464e83db01de56a492a8155254e4c4c0a58b231e1202cc1ea83f510c228cc51b89bb123a248447385a32bf2291c61b861a82ab59cca9595191b4e28cc401927b1dc103be92a8c59185e2e8c6088b4909865a5a04dc735114a026c07784db013603bc2448e1718d21cd436c87e11c3608c404482050f161b7445a88a9096e133c7dc88c119c241041a78397062a0c640e592a71e96192c981817f02760552077c7352d1e5b2c07744cf8942133c70b80ee9f73026c39a956f14d6129c7c5cacb00dd3d8e2d68003063d186e59b8c031b6e2f0a0aac1550c362e4c5ac8bc517b62ce42018e868c3719a42da89bf138e24844bb8973146617fc7b18f8b171e186c5d04f8b880624c419b887f1f153d8e5e9861b17810556a9d8c0e820f4eb4198409b8e6a026c40c40efa1a65a3a04dc8c1115222d404d8735007a5514ab78ce1020e022c044815502924c2c07780d9034603ec11886fb0dfa1e4c3d287e109be0a1c13a83d52ce6598c820834f27d24c0c96a8a331b4e248479b8fb9175505560838089011622a445a809b0e6a00f4aa2956f0f1601bc36c84ab0a6a137c7c386fd046255d40aa8836820f026c39a803d2a8a55bc67081511ec6041c3c5806f0db212ac9768e7523cf02341824f638df657743d7800e82a35a3c3d69678820f1cd401e80c300d622a445a809b2a8a1bdc6a6837f072e08c4083808d05ae02c40a781510a3220dc07ec76f0eb9026e39a803d12b24adc07e8c9b001e579458884d52bea0b5c7b1875f0ef61e2c3b7877d2d6a32cc3fa887711521cd465980c309aa2c447d58205122a3384820834f23ce036429885c107aa20dc91b809b0c224fa4981956b08060cdc4b589711b4e288c6ee898928ce54ac9cf8ad917d22d1c61695ab1f8e11029cfc3c11089487e7458a331b4e0cdc19c939e87ab0f541db51e7816217140a886969ec71fc43f788c11ec503f639a89592a8a55bc670808901fa0c1490f8d5326163f8c7b191e6a56f1cd401e86fb0dfa1ebc8ef80fd1aa64c2c3c592b6a617052498552b78e6a580c820521f81fa1bdc118921f034e35c20aac0fb02aa35c405892b70186150403756cb9cd61f8484b566390322304b3156c990322304548937cacc71e9461356039f1e25640fa8319007a3fdc64d800f09aa1ebcafa96629fef03f47fb85c4ab1b20145b855858cfe1af2ac1d07b06de022c801558187163db47af80f918de15b41959580aaff3164951885caaef088c8b9419582ea06540e4540ba14612a462d53779dc220cc9f64e379262100c6bed603146525065ca865b17250d2e62c8c2d168e2e845c28bd31776093451f42c3820606942e14255a4fe0346b6a884901a109364c28d031312369c7708f772b41034671b834b29c25b54450881f071222dc4a0825500920d3c68988b910ee5b242d385a9104e093475d848909ba12cc035806d01a20b0c32a869701120c2413382051052209462693ed146628e46d388ed1afa337c198840917493aee2e385c3034a5b2a126c24d26ee3aec259537780d601b40688015040538de1a596d51c6e12bc25393770b52502c0fc81ef00de0314775540b908e1b6a9bbc645109e560a4a0c34b103e0e24a7096d5128238dc256907b109216a4955d6cf200538de1a596d50b4e1914427958492830d2ca708d13103e0e24b6a88a1116e22e443b96c92aee171c2e284b70caa20944148c4d26ee28cc51c8d9f11da502c9d692ab12822dec71b8b80a8172edc5d8892517652506a059377147223b49d692ab12822f2471b8bce9afb35f45ca557781b20d2ca708d13103e0e24b69834f2daa22dc45c88a110ee5b24412882910c64c44abb8e8b9d164d8442f5577946628e46d388ed2aa75b74ad08d7d96d62cb45c58a3f1711218e6298bd5185e2e1c5d18bbd1f5e35f46df955286975b5445b88b911425b243a3874f102e1cec431921d2aee03e47b68c6f20f615b4565952121661a5c6e8832b04b20d2aabbc7031172228443b957f0c8a169c83d80d9104a3134b6d931112de369c6468a332aee19542e184b72b1955fe45088b910ee55fc2e385c301b219544128c4d2aee28cc6d396daadbb2de45e38b9508065622b6dcb7f17364fbcac48bccada3034ca90557f80da4194abf4863adaa218cabfc8490b4d502e5a48b3f167a2d0c59793ad1c6d218e39d96d5102e1d3c3a3907b2da2218ca05864510a64daaa05d6d5114222e43a788170e7641ec07f81012816170c45b85a9019e55fc84f96d9a6d601baabfc5430946034c414957f0d2e45ec0468e78a817))) (q (q (ReplayFast.packedGroup 6 0x100c41791f6a52713f44fd80130022003c7758a4b0baa177451289d3040e22ac8fb88170022004c007803d022e231408888b7162e21dc8ad8397073a446c5038fd10422100c1e295e089fb1f1c71d82070022004c007803f00724a4c27e88170a06165cb0884ad263513f610380130022003c7d092e5104638ec10388271e3a045cac88fd1002600440078fa11396206465b803f0b8e292c8fb869b0f2a13f451285d913a63c54791935d022113f631f84fd0b4d4a4e1038ed1287538ee10380110026003c01f8039196e01f45228abf149617342e785d3144a27ec4e9909d003638ec09b92930352070cacc95730222446c9538ca51fa20bc458391f706b219a4444840312623d142294e3b8022003c0098207148a2afc52585d31c75590e3348db0a13b1d2c84e543ba8764c6a71dc9d3072e38ea55fc013001e004477542078022003c0098eeb0c620044007801314962afc2e885df148a274c103914d0c7e490271fc6b11c7d56d6517943b904a4b82302c5a70c0a123a762cec510394ade25b8e4e9d270e54820434b97a62e845dd8ee11eee33aa11dc23b254e0a56a0b8c2d164626ea11dcc2d256e2e841a58e9328761cd48208295047616a2a1dc6e316ce16c45e98b4706b631642018c2d15b22a2462888cf235a206478e8ce913121c0c5f496430bde160c3318f0e86970d2c964c39505924b221a5cc2d256e2f4c5a38ba106b64eb41a553bd8e7e556c750907aa75b20cc6255119898239544924ec5903e1d344674e939886312ca0b8c2d106656d44189518947716ac220c5410b510a5661692b7103e2d1c308941718b22f4c5d08441052a011c1cf8a3b0b56026c2a084b318f236e432a8575275a3b9a220c735069e2d1c5d08e4d072a2f4c5c284411966206414a8d33185a21dc2d48c59069606d43088ec517d217bc41a8e929d8b330463c80d90caa38da749cc59183e546430d44419c9a1cd4220429597421cd411d8395170a39345e98975046e0d3c5a387c716422b6465989591a6630b4a0b8b1718b206d40c08403069620d460f951911de38dc5198a37147203646d388e711da3304762845317d20a5475782f50bde3f2c749434ba82e0d2a220cd3318d24adc4608c2c847708ec06393bc847734cc5d08c5916ce0d3c5a380b316422b6454493bd047632d46708c2d282e2f4c95b81b522322fa42f780430246246448e8d03088223bc5dd8835183d4ef61cf93a39186206295bc69d250f303c61bd417186d328e0d28ca302093fee29d85410d85364622280cf2095188e4c28d0310c24a1a2d1c5970aca14122cfc6e3274655ac4d1891d0b623644a0b872f1df24bfc48a88cf1e3a5a54a1d95ab0b464ef42c18bfd256e2d1c5b3859f1ff5168ead5862314ca2ad45e08bf90b46567c59a898d036a50c45aa88e71f961ca4787556b97fe188c62c51ed8fea55ac8f656e781ee03ccaff803aadcb17040d28c9aa19f0fd4a984139872e431c06695a9026a04e445c90ceac130e5c6e88f5f0332582242dc5830e3a42fc7c889a9134623b450191ad10b64432b71c801183d5b866a48ff59fea1bf2b6fcd0318f5390e02385069c8331ac26d82270e665774b418e43007a383472095acace3222c5d583311b4e28cc2254f89adc259c4b6f85d316aa2fd47c48bf8adbf2cfcb6f8b28adc32d5c6038f89181559c67079671167e5b7e7c48b428d8b1af436296db82ee0712b6aced1225a141a7e4cbeb0bde314c2c181b50e0631145b4837100863e44b3989a90c22184c4918fc917fd5b2e1c48eccad932c144168b24ad87198432b8ba3105a2e4ab5ac5a90b5612bc32856978bda20527aacf55146d38b65cc8ba3110e1e54716567bad863b6ab39c2f10e1e160c02181b50d5a276c4ee83cb134638a46b784f30dca442ab31c7950e1e31c2b01c6691c2557e6a20943698e331c422355a9a18e51f462d914d2aeb1504328556b8b2601b4182553b80d21942a95c3bf2cf5546662c865b183d537632d8c18a94352845e64c37986e2d1aa0dc8010b722cf40718b96a75b37644985361816e048a985cbc7172a2cec6798bae986f2f4c61b8ba0a5ff1cd4452823aa5ab2bdc5d852b7968e2d9c6168bd31a222fa273fcbc716b639fc59d51a996722f145ac8e7f86e239fa8a3cef718b143566018c0f0c2e300211dc7351a2608ea6c8d41b1741352e4008ba0986f316493d8a5c952317c44a14a5d8be224c211dc7351a6608ea261cb4716ce30b45e98ba1183e2fa460781b50e7a010c071906c847718442618a91196a026c39a8ce1282e41041a7839721aa30dc5a38b6717a62e8462c81b5047628ec2d485a70166031c0678eeb223229745f4902f12b22c5c2f780431a96048c60f89191a0623ba11dcc59036a100c93d8c0f1b221764071844b130a246451984530242369c11d8336986f435482083970e6a338465a8a91282e185c8a38c371e1230845c98c0116722f1407785f110c130de86a914720820e5c39a8ce1196a2a44418883507aa505c6268c090cc230da76ad2ff1daa020c41a92f0a28f18442619041072e1cd46708cb5013628ec2d485a7018e033c775911914ba434481784b312b201b429d95ff060a1fc43d28ee51a9720d43458d4aa1ab1cd404d96c8a1a728cc6d38f369e1f010c0da891d1b4e268c090919b09e63e447f380db0906) (ReplayFast.packedGroup 6 0x32dc00e8a072b32446c01e8111107200bc7e884fd23ee100c55f8a4b0022003c00983c500361c0c3978745022e443c4fd402f803a281c01e83c5002600440078039072a565c3a392e4803b0074512802f116e4c3a017c4fd23ee00f40888011001e004c1e2801b196e01f42638fd1005e28f482482071d7e0d32103ca3d06ca006c1788a3911da40544e2834d07ea320487c402f807a04442638fd106ca00440078013078a006c1788abf149613f48fb801d040e260c0178403209215ac40c870311c22c1c3348a7b2c8601dc5198a35147203a44908e2911da5a6c2da48e1801e0044009801d144a206491f95f9241d21beae8811690cb08447da44c7898e446c27e91f70022003c00983c5003641242b590cb13a515ae27e91f7007a04442018abf1496081c0098011001e038c75e89711b4e24145198a7f18f626b441a89c4898f0e249494499828206ac1fd866b01c25a4c47d42bb9cbe1bb201ec01d144a00f431681859a4a2afc52581172c361d143a38d9721de27ec7e89627223500f600e8a25118a206455f8a4b23ee007451288c50022003c00983c5003600fc86b90491b2a0d3c1cc838507363f4488d89d301c600f44fd90f1022e59e4ae7407794fe19a47a4403d8e063c7408b82110a5e1ba200ec07713f61a741e280110026003c01f80390b2e004c008800f00ee27ec3a2801d247a00b200ec07713f600440078013078a006c8fb803d022e1e5434e800f0022004c1e2807713f600f408b803f007200743818596807b1ce401e401d957e292c8fb866110ba28cc6cf8abf14965574330807713f600440078013040e260c00e8cb700fa21742638a33124216e43748c91147a32e4503920f0d3a0f140088013001e00fc01c87450b2d01de55f8a4b0022003c00983c5003601dc08b870f09fa47dc3ca940680ef0044007801309ca2afc03b856b139101de008800f002600fc03e8077209a47da03bc077008600440078013078a006c01f967913961c6c2c18abf1496081c4c1801d005e1984824818505763e4424c8d19146a28dc71488e7052e1f747ff86ab05ce403215dc6610e36160c4cf895b1346340c4ee8a0310ca3ffc14b8f8d0fba1f5c64182ba830b19c44cf89ce80ef0044009800f078a006c01f967913961c6c2c18abf1496081c4c1801d0c5a47dc3309049030a01dc33884bd13ae27fc4cf8de11ffe3f2c88682971e21061655f8a4b0cc20612316c013141906160088013001e21bc01f9679078a006c824885d0022003c00983c50036272c38d8583157e292c1038983003a00bc5198a35146e248471488e7221a0a5c7c687d71ffe1a940c290b911c229fc4e8862c90df00440078013007e59e4a6746339a36452a271c65b1bb605921e2c0130022003c77580110026003c01f803910de27ec84e8a250e96349c08883c52236292c51791b10a0647dc27189ad2c7e18cc4188ed48c67004c008800f007232dc2d281311522274a271c0130022003c517886f13f61d2c01c803f0a0612b44e5909d144a349c08891b123ee292c31983c5223623bc51989210e7a138c4e94a2f94960044009800f148a00fc01c886f13f64274512874b1a4e04441e2911b040e14142ba92a71a662c1c8fb8613111634f447746338022004c007803f007221bc4fd909d144a1d2c6938111078a446c10391b11dd614148fb8a4b0aea100c4458661270218cc4e9486f802600440078a2f291621bc4e98e3b2b7e272271dcfd510de274c007801100263bac525803f145e522c0a8811709820f1488d8d2702224b848fb8403042240e472789c513ea25cc8768a0718b612bcab4486f8022004c007803f145e522c0a881171dd6292c1e2911b10de5892517c3c52236003c00880131dd6292c97489d310de3f4487881170e6a00fc71d486fa5c247dc6938111078a446c10380130022003c4378a2f104e2c1c3349533216921be3a692e123ee349c08883c522362a4451288c110420e5443752e98d924ba445a8b172b5e003c00880131faa3bac1e28039220621ba974c00f0022004c7ea8eeb0d920f1401c94fd09c7440c27152e180260044007802d1002522c8fec73f1a6547e632b8df09fab004c008800f148a533c27280110026003c5228d272a4e281c39f94ff2bb61cfc45a877b0db212c429d806d0fed349e03e80130022003c01c8fd50e9a349a7eacfd1078a446c46180130022003c7758f151496274c17189fb18d243c408b4e3b9f0e4b821e2ccb70026004403e800f1972281c1e28fcf241d0f161e284fd90564b821e2c00f0022004c65b807d1972281c4028a2f1faa0d32103c20709fa0f144e98397140e003c008801323fa20144128a2e89fb0f144e980130022003c71d95b4878b0f14974800f0022004c1038eeb149600fc01c85dd0bb227ec84e8a24878b003c0088013040e3bac52584fd13f60f148fc85d50bba28944e988b7162e38ee71d80130022003c01c8cb7026a0334437529380260044b4351f9878a207410343c5a52613f44fd87c71c76004c008800f1dd6292c2ea85dd144a274c1e28a2f0c7e412c2d3812b245a47e21e2d293040e13f44fd800f0022004c7758a4b0bba274c1ce8397140e00fc1e281172cf2483a1e2ca07040e13f44fd800f0022004c7758a4b0bba274c78a8111078a22547e882f11e46446c10896371516)) (q (ReplayFast.packedGroup 6 0x430a907c8251831482e51988eea4032f9444f8bbea3ef257c3525155913e45528e9cb8116562de4a698b6f22aa2dc28bacc2f17aa4a6462991558b06045a8a5c63b254d446e0b8806ea1df35dc2d48d0d018b031404150b9aafe310a85acc4517aa2e8c5b48e6f177942865ff8bf117de50c40b24ef386fe294c04481a3299527bea3c81c68a2f1cbc272823700961ca46cf90a1185e3e1485a83911aae27bc5ca84630a2e08141a4834508ce47d418e831f03ea1b549bf84d71dda170a28bc72f0722531c6128c2f1f0a309c3769447096e3bcc0fa86d5299a020c24785170b86145434b4ef39af63bcc95049ef984a1ca44f750b5a14230bc7c2872f184a1ca46cf83cb0f8e2f1c17890b51b6a2e5285acbc709ca08dc02596091b0e0dfc59d80e503ba26e418e50a18e5e139411b804b0e520f2c0ab8bc721422e54b048d8706fe2cec02183711ade08144368344a14308dc6d383272b6220cc61347b99062392c3ae41eba3d62f5200ec1eb003a4dba16fc00f045646743dc82de93c31a044f0507984563bc437d4e5189b6360e2e1867d1935318e2598c63010509f6036827d21460eda64dc5c72dca170a4ccd34f181a2d142ee8be68587326c1618a6b0e5a55bc03792131f4e39f2161cd83168a326c9098e7d17ce3e9c83c8d7700da07f416189990b561b7436f946b018e42d24cccd83168a326c9098be720f20b0c73e8fa71aee07f403684a721423f5482682a505560ac489880c71ca2020c69681db045a08841d1810311662662850cc9b094e360c5a2921317ce41e41618e7d1f4e35dc0fe806d0e66510487742c39936484c73e8fa71aee07f40368831106642b47c9969f05861b6a6c1cc9b21421cc43998e7d269e3e9c6bb806d03fa42e441888331f260b0e25382c3018e360c7fb83210746056c8aa42c3810609fc1614d779fc235da85cd0b919364284398934f1cfa1ccc03681fd0dbe034c25390efa1de412c932931306420c8c41b83a3054634b419f81db10e143be0368c9b1cfa031c2d280830586076413b90ef09ba1654887c00f21f31a042e281970d7d43be2e187010cfe507a85ccc9b21421cc49a786d10da641342d3946b018e45d42a290b5854a0b0c0419203091e170c2b4851c8587076c11686f50586171a850cc9b242639f49a78fa71faa42b482680c71ca219fc69685c3240613740fa91d30dba01b42d285950d7e1af40cb88b3038941362d4917d22e93f5636d86d903fa12bc0374fa7819e19042d44e519936484c73e8e51010607d4a8186dd095e1f0437c86fb09ba08b4110822b001e16541d1868124ca06f42d286be8f833bc4a0f87c10ade170a728c019094e3f5264dcfa71ca241342e385c3034a326c96f45e38bc64d2a64dc731193542761578200993757dc64d50818e6645a2826ce5109aa3e9e9008b4517f617a45f347919f4e3d243c887771fad1e468268fa7071a0c7484682af0f2141367d38f4907be4132827cc3b1846196c60a504da15a3f5a824c22103b54036035806907be032491887909fab480c37c94952bbd3f4637d95dd0f813e9e1f08f49071a0c74b59873b010b22e46a24083810602127a4c0871e83150c2a285a6810f0e3477f91bd2db102160438085001d3a9e62b8b45183a2e7c5dc8c0d0cd23a9c76e4dbf97aa2e8c412883318b22ef4083cf031b7e041a3d6c7af0f5a003a788d0590b953bae3348c1e9dab2ecc5e58b9919e62cfa75fc8ad199939ee8d08c0e9cbf208c93f4e41967a1c745944e3b98461c745ad4e2b98721c745b34e0b900a314214fc29f060d37864118f5a9b2b0df47af4067ab0a34b433f86410202019a69ec5a70b5212a4693c0cf00dd34663fc8a2499c708147da4125915e34b433f86c1032e0492079c9590b86171407980f72bfe480a668c8af0cfe21d265bce7b0965325e270836f002e482a640d04f211d2c5e6c28a7e960f51e40e24abfadb61af2525c77b0aa129160ea8230947b03646964a2f819a412a512d01317a5283653d8a0799c629fa493c669124e29ea4fdd14d18b6150485049d397aa20b45e249d1ad0639041138c6b192e068c1a4468f8d1e1a3400749cb87121d1c74849c99b5a3a2a163c85d058e21824abc7472a0109ce4ab88d7028609ca3c0c3170f0127164128b9a935b20245b549838e52346c4ad8d6f19a213c247dc66926ed1ae63a28ed1095a3e8489685070d723f0a470cb9d172e1c145cc47c98f921f3422a44298852003a437cc05179254d45d8463187223482316c08d086517261bf831e8ad746b459e44fd8bb237c2263cb3f187e30946918be0878b135439c8c7904b33c142cb42078da614a20c2c0e51f4e3e4208bc1b50bde1ab2088c9152c1233ec07c8259291a172203ec043031d00fe1b08f40807b084450b8c8d0e2a1ba2017c7131c56382a016c2ab0611007614f826680271e4c3ae40119132094a007c011001e004c00d86312102490200dc0130022003c1e2801b003a00b401791f6805b00b401c801d0022003c00983c50036208c58b8893030a2892016c0130022003c00e83c50036044444a802c807300e431691f680730044009800f003a0f1400d802f90f656d200ec011001e004cada84fd23ee00f40888cb7003a281cacc911b080600440078013078a006c01f8839005e3f441ac923d00725b844374039a47a) (ReplayFast.packedGroup 6 0x3f5c18a809b2d4e2fe45aa8bc121462ea41ac8a93131226146d38d031cda081471a87930f6a38545ff4315a54e2fbc5fa8b55020e2f5c4128ef902c2122c8de8bc121462ea41dc8fd717fa299457e8ab510562ffc18a8bf90e7e32cc48a8bf11f5e2cd218ac3fd10fe1c5c7428795097638545198a31146a367c4978e2920660ebcaea90070ece3c82083c8251fae1d140838ed102c2209477c848b21462ea47eb831514ae1b6c3af859e820f209477c8161091646f45e08fd721462ea42508b550f9e2cd41b8874517fa2514452881917fe0f545c7887711822fe41788a931d4a041a250c3951da1122e4128fd71df255145aa84a1104a3f5c258848b0e8a25147018833175117c62f8885e9d4b2e3ca1694da9c071284258848b104a3be47eb87452a122f045fe83c1114a0e945c7959f17fe21fc40c88c117f23c5c1788a93020f2fd40838985040a340c71a87931d1512c64128fd71df205841cb8f432d820c72245c833175244ac25090a117f22f5c4128ef91fae4a045aa8729166a058475281dd1c06122c2584ea597fa21ec7eb8ef91d4a1cbc6bf9509178135fe43d872906e20bc41e083fd1afe237a752c72917ea1e5486b8bc111be324c70a4e03904a2ff443d8ef91fae4a045aa831d0dbe1b741bf83910ebe1cbc5e08ea50299122e00c84a121422fe45eb88251df23f5c9408b550e522cd40218bfd0912122c18e837f07222e3c5e09121285a2fd439796e08917122c8508bf9104a2f5c5aa87291fae3be436b86d51c062294b704e0390622fbc5eb88251fae3be45fa8ee30f2a57cc70185c317d942864128fd7135f1cfc65944a1904a3f5c5fe8ef902c22fc44d781fd03f601bc5aa84a1254e3d0c5f78b35106620ac8c78ba917fe2f047d7c65b258912864128ef902c23f5c4d781fd00de3d0c25081fb17e220cc5d4859f1f5e56ac6a68b5517f22f5c3949431104a2ff4a6092a717ea20ac5ff90a10f2a555a7d7c8251da23f5a4cbcd850e7912860b088251df23f5c4d78bfd0ebe20fc4cb883303fa01bc0fa86d91e8653045fc81fb16aa2ea425084b10106030c18f837f07222e3c5e0937b1e2e2fd426a96e089432cd42488bf917e220c42508bd7286256ac3948faf1f21265e4128bfd02c23be47eb89af03fa01bc0fd8b5510021c0c3a292a728622f5c57e8bf90ece29940af876900ba265c5f88f43166a56ac0218eb51f5f256c4ee882b21413d0e1cb91be935f2fc44128fd717fa3be452b89af10661d7c41f86db0dbe034c18e834f06fe0e441cb882b1f5d295e3b78f42935f20cc5d488251fae3be418e859f86fe0e442cf430788f211fc16783068b3f2ff45e083c1171e0e94a608bf917e20e541cb8b5514ae581c9bd8f17135e26245fa882d0b3d42de52b8bc09d2b4434573cdfb1c2927c639d94e08c9737ec42e44aba16e45520b0c82502c1060e3a28e9482c33f5c3bb816109561d1436c41619fae3be43bb954716aa2ff49a592a717de2fd455a8bd70e2e192c763873f17f24d3c5f88b23286253044158bff0f2a196c42e89f1238628cc5188a35146e367c4bb8e2911ce1ba42ff910d22163de415c816103062b9a9a7cfd726963be43bb95470c963b1c39f8bf917ae4d3c89546858d0a003a9a7cbf516aa1c5c5fe8ef9254e2fbc3ca887b1b422fb486b8bc12636217c5198d9f0dd20814a16837f19f635ea98dcef907ea100c9f4837f275d192e7eb934b17ea4d3c39f8bf90c961e54895c82b17fd192e7eb934f0e7e2fe436a8ef903ea07749a58bf50eee551c5aa8bd70e2e2ff49538bef105620cc5ff8ba910f636845f6912b0b32435c5e083fd1d0a12dc247931a8b33192c2a38599011a15949aec1d70eb944ae9a58bf5254e2fbc5eb8fd71df21ddcaa38b550e2e20ac5ff934f0e7e2fe45fe887b1b422fb441981f503ba1424289864d26362fc4591865b0bfa44ac42e531b97fa21ec5d4806d00d6435c1f88bc126be0c7c1e083fd05e24c6a6d0c4471b42430a9a7cfd71df24d2c3bb86d9193214d4771cbf52a8e20ac4198bff17524d7440f8819114a0d3c1c888771dc62e3ca168fb49c071304334934f1c054d764158bff10661e4c3ca875d2cce2fe29a7c91529754d2e4128ef91fae1ddc39795470db21b6c5aa84ab03ba026c5fc8bd70e522ff4415883317fe2ea443d897b17820f0417883fd1a9a4c6e1a78397089a2cd44c483cb01c925ee1c88d4c92130ebc301890912f54c3e2f78f90a5d32014972c82518b14b8646088c518a645445ea47a9903e20743a588ce8177048409180a501751e9eaee86fd1e664bb4ae5429d8f4e1ea4007411187163d7c67d829d02214b7e45b8f228c5b022c3164c8f991e36d2569c5b50b76195c5695293819605f42d44ef7872e033409a486389ba57dc2e1465f8c22197c77b45a3811602342184309970e1f1c34e830917d6218c39c960b09aa011c2d186f886132e1c18489150e5e5452184c5e10b0613943e3869d25322f540248b4922aa276c4ee83cb134638a4a8a8b8717aa1f1c397925b16d25a7c1ca81fb0f0e09b4afa8308a4b70bc43948e5d0ebe0612920c8271e113d367a6919290c71d3c40f8da9170e49045ff91bb17461d3c40c88b917aa0d4445a887701a23044b08839d1692038c4148862a48316746d4925aa47f2fa44008bdea47b3a7402452318f2a)))) (q (q (q (ReplayFast.packedGroup 6 0x241c43b80eb254a05fc9f4820721ae42246168b232606115ea8c8f52840f0ee448388770e8e2d9c3978c4317a63c5c0c1c833177505fe48383971ba203e423196090d6e1712075c685100603249d680c9254a0e5c48388770e5e4a9c06486851006310c5f482950f8e03ac0bf86df03fa07d4415831f1e864c0c05f806f0106144c2cc848f118a12dc990417f840e42b2075c6d50639032641480c901d605fc3978747094a4a9c0258907117222dc4509609104a18920bfc8a5019202140758915009220a414a87c708ae206c43b88a102fe1e1c184882703050c260fd90cc83072094b088309184d05fe48a80eb010a115c40d88a1009220a44129611254e567431240eb819220a414a87c70e8a1f3c7689611069e0e44896837f072a214443b88a1254e165c12c84b709a220943ea80d90b8a1a5c0d0819b0e8a1e1c0c1884b1092211c075817e8fab0f5414a87c70d0a3134988943d146628dc51c8da71b3e239c47695b12b422cb44a08b9917161f54373425984b2170a2cbc7451b7213547f185650b2d115e95380c9094a14a434296112d6e20a44128851114221dc1ca834f052a1894b7084db2406137464e884706321b647fb84910d2e171406c8309178e2cec5ee8b5b2d16010c4c1896e86130f5414a86851016306430983090cb64fb422b92b91471214625288188da71ca474a4625852a1f1c94c86852a1a309c62693110da6184c3124529803253e2252c0c910520a543e3872f0e8a129400c8063069e0e441bf8825104614a41ea8c4d138a2f34444943d1466369c19980d90b8a171c33e84e0894b1cbc3a384a506fe20941c88829052a1f1c41183d5189a2f344448850894b34742524db3975e2e945978b4f174e341cb394917a7ae2ed2369c2950f8e215c94c83d5122d129625286d2922f0a543e38685262250f45198a35146e369c6cf8e2911ce56c4441968d1b6637846da89408da71d1c3a2872f0e0620a414a8823104a14a41f088b9063a077436988550c2239fc5a48c4517d62da45d1804306be50bc6da8211122d39fe14a8e7f1f93221c6134e7f852a1f1c9888e7f16762e545d78b5b226a4f5273fd2a7052a1a14a6e8be308af115c9a24de1852a1a145af8b5916a6196c7a94529904a208c39792a70e8e20a414a87c725320f542948851a87a4c1451944a58e5e1d1c52980d9094a361a312cbad178a2f6c74a8b588a534a643a387450e5e14a2252c82510461cbc95387470e8a1c0c0648829052a1f1c43b88b910960c7c05984a50a532d245b48c21185e2f543128fc8894b1a14b5b82950f8e4c4425286550b8612dc294891f1232323468186e7274250f2294ce7f0cb646a2252c2950f8e4c4434296b7269a28cc51a8a37123a38a44738e7f23525a343098f530d4e097eb358bbe819314a41bf80c900c6097c39787471de6294c0828d870156214212fc8a50a510326294837f04be540c6f080c9017e354404187870db212940374de186fe53cc428c84b063d097e414825f1bc214a41bf956319ee1cbc3a392a710a242864258d869e971ba4b46485190ae3c2414a87c725320c740fa8a5301b220949a68a33124216e4884452990a20e5c690852910a21f3c6f0885704be0a543e3929917862f1c5df86850cc2215c41483d5089628dc47382951b66184c4138bc48a53378442b882907aa097c14a87c725321a1429492a725763c245198a371b4e248447390a10e8a1d1c7a593f32a4652244418db30c262d647378c16a1432454428452990a20e5c6f0885704be20a414a872f2c161a8ca818f4b104a14a4b7084b72482215c3e392991dc228cc49085b518113ebe3c98d4890a3097c6f08829104e209461388571e12495414a88872ada4d12294c1fb2d3e354442885289be3227c6f84f899046313212fc823104a097c62645a18b42047a12fc82504be3022771cc9311bd097e45b881d2c22097c82886690e8a1cbcaa2882510520a543e3834f06fe0e5c4e28bb51f12588a12fc745116e0e441f0831d0da6097c42a4eb791123852752c7471a6d31b694d8bcf18da404214ac685052a200c4ddcc510c8720946234295852a1a144038fd70857209461942958d0a200c3fe864318aa10ac85d868510063be43fe8c550e7e3384342880308561ff462a91b10d0a200c4dd842b1df21ff462a92a70f9e0a524ddc68510063be43fe8c550feb1cfc452442b8d0a200c77c87fd18aa4a9c39f842b10ee230446188a9185a2c8c452868510063be43fe8c55122a26ea245c929181d10ae342880317d23be43fe8c550136310c953873f09164fa43518b47009256745b380430e2e43c41af8c0f1966463c14a842b12de20bca85442b8422346c64682471b6a0b843c987f50d1a20bc21546438d0a1ff44128e031891097e1f0864304be07f493286df063a0e3c89e4e03916a10ea635ca331b4e1eca5fdc6110bfd28b65168a7a8187030c04147878f0e5a82342c1071d6e20945fb46838d061a125f7c2050f4d29961bf93088f6b1ca4886459f896e31aa258c3971a99041e5fd810717ed122e77c8fd70e7e53ca18ad155036a17dc355416191721dca083c8251df23f5caa2810717ae05844128ef90916428c5d491bd1fae2d5418a872f013612c49f4837f226607744158bf917822ff45ff8d7f22b62cd2258c8251df2058424591bd17fa) (ReplayFast.packedGroup 6 0x412a6f8c96f1b4e32345198e4f19ae309c5ac88ef16a137862e185c71d76069480185aa9b9722d478a83a90e961cd47018e532da536f67018d7b9af610aa6c6c809169535ee41293f89a2f20245b84ca587aa2eac6018b372a262dd45e18b912dae24c261bd1a716e92c8e2048c8a95c72f141fe8bac816302c40414a65abde20245ba8b6f19e62caa07dc65b184d00ee07d803a92bf2e6c5e68c2711de30624a6cc070cd2305a475d075182921465a5880916b9202e5b5875790122e5a354cb8716562dbc5bb8b6d16ea2dac2bcc6692a6515c639c84d518f215c464d43098b8e1d5c4d08d2d0d5230e445b881d187630d425b8d530b8a1954184904b0c7e38742d3922d20c90c265ef94130612361c7304309967a2f241b8804305e22e5c1cf940f08060c3c5198da7134613cc873857906111aa659e8c35187630cc5e4837105e2171432a883317624d041e086a908991f9e86d806b02ee36f2361c0892af91ad61a38d8d032e27ba23ec41d068a1ad4341887523c61ec45888233037a075423e92a11af61f9c31e86c28d6b10741a182fb083e1e1c7f784770cfe1ad40ba86b12672328c3c5909d1c0d1f564158b608f0f0bec915468598a62edc60d8c0b0cd24042312ce79086217ae35f808b0b2916ee31f945e8b433fd437c459987fa263c7a290348b2f23ac8aa44ab836a0d6c25540bf817e38c2294c6571be1129686e895f0f690d2e1af8864816b1a143fe80b506963122250c3e1117e21521a5c0b5104a492a05ac0b51fae20941a544159e3221ba1a5c0b527cd0c260218889161a2b145198a390796369c47688df048e466c14c81e9041a516a14acf552021081e41493b4821f2dd47868661105a2e1a075c0e306be35646c28f36816b1a1440580b520563be2064c8a11f4102d607587cf0d0a200c064820716ce03ac3a28295016a3b441a7839106fe20645e993e910ee043c4a2930308060c2406c91171b4e28cc42f87930f2a3f8c621430988060a5434288030612369c519886110be19543ca8dcb18850c262018cdf191208146558c42821f03ac3a280b5103221dc0648ed106fe4fa4342880307222f4c1a78207008e2d1c5b382950f8e30b42cb82590bca06d462192a7096e1c441088b230dd627b44f989f51a2e239c21289730d5a35bc19a8575021e17acb6a40b581921a144018b47040e2d9c0758745052a1f1c60785d3016a2f4c1848c2d25ba06d41a594f3119e20b460f894d0cae276c4f1892111da16e48ab91ac86970a543e392dd0d0a200c6168bd3168e303c2e993e9186e20b460f8b2323f10c26342880301922f4c2e980eb0e8a22944a293e92606383c33492a7183d0aa625b8fae816b03243428803168e03ac1c88063016a2314aa640b5819203ac3a283912a021a144018c0f052a1f1c61692db24f6032407587450722540498184370d0a174c401820716ce0aa49f480b5146624842da85b9096e03645298d711a9247d43db8c4a816b03ac3a280c9052a1a14401844b10ba0fd43c98795211635c4621822f21fa03ec05a42a98d0a174c4018ad916420a540718d5906be271c490897314663cdc8738c8b066a217420a82050f2638246214207894203aeaa282a909621a1440180c917d20aa41038c0f01d614a45a388a50d0a200c5b38043052a1ca42e793e92dc2038c1af84b70b76270c4e3895b1246168427842a98d0a200c0648207181e03ac5f48c43055253cc9f486a3168e0124878959d16cd0aa63428803254e307c62185cf052a21dcb019303115630b459186571f81081e07580c90d0a200c5f482950f8e2454024820717a60d2c2528b67072a07eca9f826d06120aa49ca44a5852a1a144018c430e1e4a9c48a8b47046e16642528951128a239c6168b2322a90d2e10386850192200c075891500920a543e3845716ce48e41a54457872a07ecb4f826d05560c221a5c685100603241038bd317d203ac48a8b470bd20a543e3834b128a30b496e8b230b0645544ed89dd0796268c714925a86971a1440180c9040e2f4c0758915168e0dc45f482950e5208dc29487c72606499c40f837f2dc2136c64e81dd11be25246818c7f275a0d2a103c6850192200c5f480eb122a2d1c2f482950f8e0e4486b9501185a4b6c98182071886115c59195191ef2276c4eb89a31a0621743c98d4915c612dc0fd92110e522d9a22bc0c927a5081e953845681d70324342880317d203ac10380c90e061a14401872f0e8e3c4c25245998d0a200c5a3837100860a5446f8d6f03ba08141088a6527d112963428803168e2d9c9538c43052a1f1c98192a308ae435c5e99267094a1ba46da820527d2422c1bf8d7b07ea0774771885e894b1a144018c43254e115c86b84a488af4c0c14a87c70d0a200c6168b2325b6115a252cc8d146a27d421286851006310c14a87c725464c0c5b38bd324ce237c42f81dd2635081e34280c910062fa40758b470bd21d1c5b3872f18861c0c14a87c7181e43c426093e906fe018c52980d90b76270c6468c4b088e05fe41592a281d71a1440180c90e5e4a9c60f874716ce310c3818be9052a1f1c0758c0f0b9e13040bf89c3124232344ed84470dd6393c951820527d232948458c2d1646107486e8bd282ff1a1440192a7183e37f40f19303194a30b2075c74700961cbc95380c90d0a200c6218be9052a)) (q (ReplayFast.packedGroup 6 0x2d1c8788be8a6434e449c485b900aa038c599531b8c8243ba984cd0716622d441af8b8aa13342645c85305975e2e545e38b3b2a66300a84ccc0f180e2eac5ab909917854ab641592aca60759445d352e183ea076a96cca9316514ae63348b9108062f0a569c92115a54ab685680b5232202d485687750ede3e9c952c8cf10321b445655281987e2ecc60b8b5f167e2f2c61282f10b31494e32d8c16a4a32d6c32d8b58a4972cec32d8b38a4834b845a4523d98b22eec5d08c0f16ce03ac5a3520388fe480c23c4ee39886542c6d68ee2a45755ac6174dbd9b7a2e9a72ac795185a303c5f48e552a5d48465de8ba7175e598c5d54ffbaa06030c18f4b1183de4dc2234d2e9170d092e2d295c1232902ae90891bd07ba0d141a18469059a470434191e122f6092c43a8ffb10561efc588949501560c82908c34508ee0b3418e824b239d04462d8869d0cae044493b5203859e473a8fdc4a3091d02fe05f80b498bb03e41c5804b298e582495645cd819648da05fc9bb017e4982088c82d183502fe06685ab022217347aa80bf18b9318e863806e98bb03341cb9189215231740fb808309464a4c03740bf802a005cb1a80bf229a07ec2a08c629eab03341cb804b218e316c7059103095e42a4a7183209c17470c48345cd8b9a382c62d8b809c170e2c7aa8d211c153d567aa8f2323f64b7c70551fb8c86233a7aacf231142382a2e6c38b103e480c36a8685170217347054685819a4c922e6c5cd0716207c9019441183630fc08891fb18163c8c43b832717ca22e47aa88a1179e464c4908a3310521a12901c5cd02220e2c40f8f23186a1d4ca1388b704a2535a8fdc0f920f50446088839b1da2311c4129426a22320b44558c1b0c2e30a2088c111222220143e78b80a2234f140884fb7a81642a26aed475254d04465e785cd18a23574605938116c63edc5c08907122a20a443b88a1116e04446298c29173a0d6488886550cb6002460d4fb798a20c3c7db9409101230d43a284ad11b944466298c3f173a459ca1f8fd79b5a32227dbc30f1f4253626aecc511f6e35745c04fb78f9e241cb5e92529abb16c49ef8bcf0b9a30fc3a28fa12b7e017c064961110ee2d8c5ce916718a649dc10893dd10c117367eb8c0b240635748888c51116e30a42ea85cd17ca2fe47db8809186a47e671184ad109e354406585aea22320e48fc4fb7ac162e026aecd5d240622dc8fc4d5d9f6e30a405a8b81072e582c7eb8c0b13e251f46a6804b183630d46ae91029f6f480c7db88b91c153ede4048c350e5e2f3c901887723f6314c7eb8d4d07162e747db8c292c22382a7dbcd4d069e302c7db82052222337a7dbc72f1c6a1bf43c984b71f6d480e6748c35103a0e5ca6b51fba3f6208c62851fb907247ec6749426a3f722848fccc51100a2e041cb8d4d284d3f5e8ee91211fad47be4508818a3bb1ce42b84fd79fae241c897804b016a470e1cb914d027246fe35d8df49faf3f5c1cd8d211a9a49fa7ebcb811fae35349ef4fd7958e2e047eb8ce927bd3f5e5c088171fae306c402882718a146a626d8c9a9faf2f3c62985f510ee2e745c0835110c6201462888b7104a30a432d88ef1fae28cc06c8da70b8a337c34b820501123f428abc01909b65b82890c82b188d2b1e1c58f6d18de455c5639120a2af31bc26e8f6d034e56e2895d5e52bba57dc1a091dca243480c2e08e0ca21b069caf250fd81a24002866ced1219a209c92750cda54e207ca2085a7232a209c416881d21661cfc46788770e064b641ee81fd2622342c21c86df00121d7c32a9587268942ce95395f9258d427606690c0a0eb309c61e8be318e230224fbc62f0cee538468989f6a003206440f8399119d11861f2846123c11bfe3d686fe84071cec1c482029c6338c45968b6b06ce2e2a7fbcb6f08062e1a6b4cb952d862e42531d12f24fd009e07b80268ae315c46b4420394c60f9415382029feb137caef4fd798a62e7471b8b809f93171485981309f8357d41334c5d872a31721f5c179055a0c6c1f54faf873a49424cbcc091682265ca514de38d56378c6ac4f55875230a496f8b9c9ea71e54aca4f438dc62dbc5a58b871f7a3c6620188649e1b022c0de868121b53be69fb8c429dc74e346214abf8fce47bc2b28abe9da71f9c0cc90da9d773aec598964116553aee75d836b06ce2d4275dcb6f06e22d2a3f3d0db0fce071274ad0011e7e2ca2730cc5117a62d1c616915517d11b068fd86c0830b160c17887b514060f2c4d181849c6353eca758b6e9c071d1ca70959d072a48f26f8c0d10169372e4128fc9188d36f659785ef175d22d64128bb48753380c6bd88b51b0e0ea26c6c4c11c7a01523c0cb590cd22da21d4cdbd0f020ea439a8d17904a30f23c0c82517360ea4412874b17c6345c41188291b1a0f541d487350e961d343c096232212341c260842f165240e45974d8d916a355a3c0c3a90e6a380c45a8d17016a20944118829104e1d2c3a687031b9620746f083d5069e1e0425b8df119122d8268bce3107521cd49e480b51c6226b41d48e310e9a36341d4874b1c62345c1d4874b0e6a380cb698e61165639fe8788b749cc32024718ce0907521d2c39a874d1c062d745ef8c3117e62e5c59e96d321e23012704c59d0169381e1a383451da600541194dbd916a241c6de478187521d2c701863f0f02) (ReplayFast.packedGroup 6 0x7d40414081816a215c3818c4f288a2f9c38c870f0e5231045b292d32876359c04094131d2215bc799838725da123434487591fa2578c717834ca87750ec5cf840928d612dca3a8c48a913597c0605475981a20944188c1d0cd229ec51989210b6a2664b2d928aa8d750ec20486fd0df208143c98fb5069e45a462488252c994b4e627944517ce1c6462487030e1e31043948b650eb6209462a911f2352171c2e284db23be0684058808325a546a68d491f12b8d46a604591a91b9d1d6e0f782210db61d6c0ed545f834a47c2a22c7031d42511201dc03b28b7052405854459892209498b543b977220cc624541398821c0c39480810df94e1e2ca85610cfa170a996d0f927fd4c86616858318a14a3e3978f571849084ea308212a43f0dc4a22518d913e557a6d9cdbd1b650936193824c9b37227c6cd4c5d958e3172652c85719490536444814c89874c24261443f911610fa72ace5518b129961d28a64a1930c9c90f485b910e216a806ce312aa53d4e44f959a91bf543446f4e958b624c826f1c5d91bc5331e4448f52931f227c74a45999116166214ac88b052912ae44f84aa894b227c25241bf913e06fa440c70f198d1ed69479386805f176c01747919d261e420aec88b131d00462f6801082a7227c3da40c7901a2202041c0c70105053e0a780828293052404140ff82a6020a06ac0ff010502f605e80828183030404140ad815a020a051c0a30105005e00b80d482b3005c0ac4015802a0572648c01502b1040e00a8102820b00540824109802a042246fcb5f167e2f8461f88df1795226e5b386ef17d11b061b890c8837f0dc4b39417f98a22d9c5e988df17d105ce5a38b671bbe2fa2020cb4316622ca479f8b2e807b00f402090b9106242b43bb87750ede1d7c56584ad10562fa462a889b18a2310c38692a311960114616864b026737ec67f40458c8216a40b986c080831dd485c90ad016a01047d3928a808302d43b78775217250b46288c43215a1ddc3af8045185a31543868acb092212b45f4858319fe17b450189a31b5613d440a813300824a2c1a781bf1be901163b7877502fd00f63ba876f217250b43ba876f18a2310c4188c1f2172303c3bb90ad007a01145078d03246220ac62c4045981e31545a385df0e1a46349249435008a2f4a099cc550e1a4924a1a8045a516033c996403d8eea1dbc62890b918aa310c3868831183e42b4a09903f185a4ab498c943b28b606fc924803d102a4a2c1b0900c807b303c6218b211512283c47481e319b629cc9ac84c501b2324450c88e7142e346c38680cb095a011409881330b5e2d9c020834f0c2200f412387d10d49516ea1d877521723154a09931910624ab43b7903f18a2310c38690ad17a60d7440a8a0f11d24d6489280b4a8771dd45d0941321721dbc3ba943b0ebe42b4418903f185a20ac6288c5518861c34951864b146a02d49458e290196527cb2a543b8eea42e462a941326321dbc81f8c0f1062307c62190ad037e0e0c05a80cb10563164951807701b204caa09c779282642b2a16c82b111940368068b669297032c320894aa8274e6405a53e99836307c43d8c20a55b307c6168657181d42e629480b48c97546485c45298c961d1c95690ad0ede481429494e12d8e5b2c83d882b21fa19042d4958320061a042e145298c9656fc29453d598b2395462145298c9648143a392ad106242b43bb87750ede14a49ea96cb128a499c9f393e908d114a632596cb0a51502eac68be8a8132ddc4028c1ea80f195c2c190e10d56185c9d750d59836308460b8bdb2cc63002294c64b240a4ab441887750ede14a41cc8e7712ae4b6c40293e68a534ab43ba95eb0ede1dd441892ad284a4b743259205106654441e18529172243545ec8b3717862eac1fb84aa8a5358c4b148ad729ea2eb46de8b2f0c2e14a29f4d1a1281650fc5198921264258c42ee958ca7cf314462c8c43183e2fa45a38c0f254b1774b0152058e8e3a82325c0b526f6501c3b787750eee42b441580b527ce4f5c3af950d1066192c62192a3271a37ecb2a464b8ede1ddc85688311056192c05a92a51066501c3ba93e727ae4ab43bc940926364fa49025409a3425024a05c6692d55481600a86410b5256042e1920502e6158435f53e98c961dbc3bb90ad105602d495288330c82501c3ba93e727ae4ab432a940927d2169c340867d0dae41ec8ce833f03b55026a8691a1259628cc6cf880516fa3ef42238b70a59721749dc92caa54b501c3b78775215a20ac95280b4a80f42b432580b5070a4fa29fbcc43183e4a8c5f493f39b42303a9f4cacb0da2207a9f3c87725b6499c7d093d4a7bb02fc5a14f7d96662cec9258f7ca7af1dd441592ad21e94f4e5ac95d1182d192e05a937b0ede1ddc85693d327aa20ac95688310eea1d7c32553d5918a19040e0905e8c97543496d93d518a231646218c1f25462fa43258c2ca7ab4b6ca869235100a2e045bb8fbd16e22de4325c65b0c9633fa9e9c77510561dbc95693d3279220147fb53d3a4ce0274a4993d31f462f2c5b78b5117160d4c43253d395ae562c4028f4316f94f26afd8c589fef3fdc5b553b597322d7c5e590c517654ebe6168bd3036a2d1a9c8c8ad19e94e2667f8d39177d4dee3a28ea0a6e32f745ed8b33171a2efc30b936f8bb214a29a7c0cb02614d2e5b39325981e))) (q (q (ReplayFast.packedGroup 6 0x1cbc7048ba91dee15fc6cb8ba51ada2cbc65a8bb70c2228d47e18ba70bba17c26b6cef70afe03248ad92df0e5e55222bfcef71ada22dc5dd92e71dee35b445588b7019238245d48cb50afe3e9c812872f2826398c8e1d39d106d409677b8d6d140f22dcaa4462b996a36e22bfce0917523bdc6b688b7177615fc35c93c28aff2eac5c48ef71ada23145d280c91c122ea48978b4f06b232d45db82f111560f545de88b7177621dc34e8a5915e22e9c7aa960f165e4cbc02185dd140e2eb483094370166124408f891f123a256c4c48f9121be40942bf862a940f281c47d4d6d971203247048ba91dee32d43088f1d103220745d387030e760d3c5a78d6d1eaa435c597918d17564cbc2ee85a70922010c7d385a9211e02cc2ba8f7f9efe047a8c6d0d70b4e3e9c8478fb38a764e1a6b6c0c919d235b27a9c7291cb93bde77b948c9ea320c43c44ef7975e185c755cbad10622ed2332c9211d5616d2331c825119d114627287c7175e0324331879b08a21994b078f53176227fc5048d0311ce3f345c48ef71b7a0e2c6a64ef78f36198c6818fcd1712221c06486711f962eac0da8ac7165d19965a7879b0cc61394064871b1ea642fc4ff8b2f1a063f345c48ac7175617543384451975e198c2c184e5110e215c3e380c90e7627c487e8b2f1b7a2eac0da867108a106be33281ae91631c6c2c182ef231a1f7c3ce88fd208d17c61b880431a36260c7a8915089c7032406a8101045a1bec8f88bb4819302d4a4a8bb30be203246cb83851f9e2ebc7688bb729162e9c6de8583272233d46908bbd10ee2eec3ca949309c62eb20e5c74504e903260e588b1116e2eec06492e6861709fc15981db059a0c2a064d495039622c44558bbd10ee17c44d78bb701922ecc1bf86b9114a5abc5d3804b2bf22eb477b8bab238635dc03681fd051e4e1c6858321094e41ec15185a5010604040ed8b0704521afc33e8fb29def13043349231254a28cc59789211dee03642df48b19162334ea228bbc9163072ca4a85f1103257e45d68fa1174e3c8c597881d1b0e2ecc4d78bb7174a22245da92a517565b1c25784a70daa41ec022806f137a0cfc3fac27f03b5072e5d285f1292a334c3fa85f106fe5254a498bb7175e22c40e58bbb0192012c5d38b4f17662eb430b95a9165e36f40df41cb8be20324a4a83a9104e072c4118bbc99a7334c97388231775484625389bc9e3306a46e84cd3974a03245a78f19176e0bc45b68365176622c45d38717175e3b5c2f89495177a1e549d28f531776233c50583c31e4623b46694f1987524efa4dec0d520f522c62f880c9292a017c2568745008e141c2818561116236ca2f8c0c9292a2ecc2f88bb724223c649de89bd1da212b43a2912d299b141c28185611b67549413a49bd974a2ebc76b8b4f17120d643888211174e3d546d98dbd165e184402181b51ade25444de85a8a77b17c45db80c9169e3c645d282f117120d649088bb30e220844a4a86b9174e3d5459780431ade25246818bb5104a5a944158dbf0f2a3a2a78cd21121ae525490883911da22e9c2f88bb7175e160c78c8dbd02ae2ef44438d2129262eec5d6865b02ca37649ad5211a92a4dec9de8baf176603245a78b890be22edc5b69445177a33545d28f19165e0d4c3888211174e48446de85832d8e124483d94cb9f220364875899ea77b2ecc0648b4f171217c45db8b6d288a2ef466a8ba51e322cbca4a88c51f422e9c8788bab2d8e3c3483d900320964ea278cd495291641bc5d74cd58f2a222478c45f1a92a1cfc69994950be212b445845f181922d3c5c494cf16da17c44618ba506b223045d783d5177a2ecc1089495174e3d546de8b2f2ce2010c0da8bb5277a036466a83368be310eca4a40c9a99a0e545b680c9175603449d440c9a99653341ca8b6d073a2cbc1cc8ba517662e24a4a8747299e2edc0648baf128a2ef41ea88890f2a17c2064ced7152206d45de882d175a195c27e8de30c2e160c5dd80c9174d533e1d493a8a99b3b34a4a54cbad965252a63c6171bd145164549144a983048409180d9016652ee83d85aa9bd3195c6f49192a88b20ac5da4ed7912e227ca224e799dae39e470354a387123b12a4ad3c3291b22d45dd5445a88a2eeaa45d48b0e7e460aa45d48b176e0e6c5d99089291a3b440259211262a382c9df549390624332908cbbd110e2e9c34e8bab242217545dd9603104e2eb2a46c39b1d9a4f0c98a8bbaa91738245d454898e1e3682a3ad47d254d4e9621b882703962ebc45b863f1e46207440c8fa10b4e412c36884af22c721540bc91631c87165404585632749072e5d68bb3176e2d3c38882f10f2a072c21b9475146a38a43ee8f530aea1d1402f84ad1c853c661b28f18a8eb196c96551d5ad5a2ef26dccda9008e1ace78e8db90e72135412c86b30b8522c6aad8bb4887b0c0c458841d068651d421e819723a951d620e838108ed19ce2038672a8d71e74202885e99f3199467c4f2981b229ca0e5c43703963ca4444944587522edaa1dc71d05e2330c86f8d9b11fa411c72e5413a15a3f529cecdeb0cee18bc9ce92f0a5a7032c6a886d9095e129ca44806ea3531b6c7ea81fd019e16a43249195106d289e399911f0eb646a2510ca271442369c6818c7b1a5e0ce2824c1ef209138be2a1878e8103020462b882b18911a267a49096891b) (ReplayFast.packedGroup 6 0x207c1a796111a4a11743624017ab7e012c00b8877116e231440b853f01f2253a53bc2a5076d253e397845d013a20143f3cb6f16fa2dacac58f428d632dbc5be8b4b16d6562c2b7c211198d14fe4a785c4802f1cbcadf804b103a3c541a7856f0b8a171c33e836f09c2006429f8017025616562d580b4802f3c8c397845d02621b1c0bd80170c7e1b1229fc5950a7e01b4643456f903a04a435886550add1ac640e80d9069e3c8c78a872f2b7e02fc22e87e71052499c358845d1e2a02fcadf872f1e46036440e87e710520d3c455909b128b499ca1f8a331b4e0cd419984032b6e4fd2455c80517411f9e22e881d069e004c1ea86c5104a31349888867146628e46d388ed1e6e2dacae990d88d8b499c04e88050d632df47a18b6a88bb22ac9bc89af128a20743a2845d0d8a34b409486b08d8b53b49bc88ab08ba3c8c674882b120e20741cd89450e8e1d145b08c3d16fe1b14414924c8d8b2e6c5f184c1179a40e4009445d91564de44d789450e8a117435886c5272220ac3a38ce92c3d1ac633f856f8b86576486d445d8d8a20ac9bc9391128a1d1c3a288ab103a33a422e81bd0d6221d4b0f85c30b8a15bc9d246b191564de440e86c503524e44415834f128a1d1c3a28ce90caa19fc35880b50b5202cc60487e717c22cfc5cc85dd14ee41ac6ac47e797c62d845a090f117351b164159379128a1d144558ce9135e4ea433f882f0d8a3b4c3df8abe8d8b19fc9bc89450e8a22ac4d78b0b0b861f9c2b086c4a75322ac9bc8ce9187a4de44a2874716c230249bc89450e8a22ac40e8be3168243c45cd837f0f332dfc411924c8f2f1e643cb531f85ba4c7a9d2d4b509c14de68ec880126014cbe4118c4aa603208c78952e796d639fe5b88b2b1cfe2d2a769c87526023b4a8fcc1bd001d22565ae8bc9259e22545498e390fb147664118c3910564a5a8eacc990b293d861b88f60a1834de4595835f16d53d3e7a787a69acf081471a4d5f8e76359a541cd390fcb37ec86146c38e6a230c1c286c3083a357c1a28e07046621d408287e5150540be2489208904323044104eb1a90e3f22203c4071d61409633e8df896171a045854f0f86fa42a277bc38b06fe5b1a76bc81f114a0e2cb634a4d81a650da2acc2c904a90c0e1c68303083a29342ac83cd068a06f48ec4eab87ea517453f434186821c026ebc67d0d02003a6dec043043536ce07f83b69af35974b3a4d75810e29341c08d3f22f6040406a800f09ae35d26b6d27f1aab0dfc8204d2b875249fa669cdad11fd32b631e85a8976f136c26e96e6975b3d5405a44398832106c0074417819a3c8c86388c12181070646391bd08f211dc0e0830100dd0f36341887485430f346958379082e35e41a2819d076e0b4c0ec82a1087106765d6819d19212eb6057819d02b115664598cac80a7014c3cf855888931e7c2244ba78cde101c4304ba5916e3c725b6c38b15452d3e39c8dd71e3913561c489d084b33c7426a88c504b2011c52cc3992201281e4618ce88027004c05a48b5a2aa134e2f889dc826b1cbc25685030a0e134c6d940c9a3f23c72009c01316da22d49d440138192004c09a857f93e2051eb058f54826b22d4064814717764f0c3978271026a1de45da44e39bf634e209ac135028e03245dd93c30e5e09c422886dd095e3e9c0374451863207f436b84419fc216ba138c6db1faa07f40fa931a828f04d41c88ba5072a44b41a78013171203240a38bb70752026caa44147965e2ebc0da8ed7169e138c06487c705e209c45d583c5174e583c6de804322aa276c4f1891d079623b409081471add09c6548936f23a904d640e80c9026a44bc5a7413581922a8c09a8dbd175e2e9c8208bb7165e138c3948271114222b45dd8ba505e2165c6a68d5484e3004c0648aa3174e41045db827111723534aa44271977a2e241af8729175e160c06486e314b22aa45d283d5152246b422882019e1e262209ac0c91a9a281c40e401389c603241bf904115462edc6b6849101ea04d4067912f1b0e35345a7960f10ee40bc1008d0b0772212c5dd8d55108a28a45da8e29105620c45de8bad04e2365c96b83f1295644c41518012840303241bf8d6d1a9a361c43b8aa3208244bcb078b4f114a03d42488bb709c6080415780d3175a281c1388cd2840335b409a8d8710ee03241bf8aa3208244bcb078b4f1a9a22942d280cf01ea12445db84e300de453c100854309460d145d480d310da2eb45de8271116e15fc41b4271965e2e9c5d78dbd0b06196c7c881c984e23de209ac0c91ada0dfc190831f055a2a8c8978d4d0402006422084b281eb0dfc55189f11e46033434290ab009604d415690c71bea03d4037846d039222dc96b4e6386fe0d1465c81a31c3d2ea61bf822d175135b6064837f1b0e35345d885a7109257223fad4371fc220dc0f887f497530d1465c861d834604122bfc8a50e5e1ce42d3902f0b52361c455837f1b2e020c25990d1045a14ec1a28cb921f210c416a91f10eb9138e0648e0917523bdc2bf96b9169e32d430888b5177618744008bab1762169c3978d0d242612bc4318d83270e138c87c95e50c3f3eac1a6461d9c122ea477b857f1b2e2eec0648cb52d4a2e945db8a5915e22aa44008bb10e5e25145de8d6d28d619cc75586110c3e187486187930f3638d4639822d19060a2c8774d6d8192)) (q (ReplayFast.packedGroup 6 0x30cc025869d275242749fc53a99832196cb004e71a7ba306c6148e7118154e969ee8c1b1852302c5c08e71973a39c439e5379ac7e0304098525996ee2cac5b5873d1b0a322a920cc4d1046431a919cbe5187e363460546b58d6a3ecc20d89eea32f177453f51858bba28328bcc45d1899403e2f786571ffe403a863d1790e5e4afa84ec397218e42728bcd1792622312c6238be3257e1d1c8e9882d08ba465c6138c3d00962d845e68ee5240e2d044028b7f016a0e5c8c2909ca40f17bc0df51d3a85e31128cbcc47189630f4a178de782ae4a52031c06303ea472468580b31b0e24fc091886b0dbe247c2e1849112b6379a8c6c80506fe2e028bcc745257d45d6526881ea2af4a8c62151238b86171c34094b4a21f1cbc8ab50eb8e5e1b6286cd17517d541ae2c18164a0cf19f40074fb387c2480c18e4f438cd64c9a769c72f0e8a5b1a756c8e723a53a7e19081fd1ae60c7a4e9c6570cc2274a335c83924ce117492c46678cce19ac4804e979d3e48c26f9c4ad0e8a53326f5c37f114a524c3a94de58982177477e4d6381c612dc19ccd63067132b67b286dd0db207543f08e34948319141f38a40993b354458fc0cf07d2448a55fcd1917a1238e6ef88e30ddd290632281fd13d20c8a510c4a70dbd27a632281fd0c9235442d286de93cb2d345c6815317152726674886b0b891fa634b819b026202d43978a6b269e5b140604201840240ac9454201873e2d2c3f489c904022e1a4e4cb2b16de2a8c5b8964517020bc43949645170211745bc882d16ee353440e8b7b11422e143b086170b2d1fd62c18de28fd302d45a58b6b16fa0e7c5b7958b0fea1fa45bd881f103a1d2c5c08de5170e22846f947e996d62d2c5b7958b073e1fd45be821116562dc48788b752d8e41ec40f881d01b21d4c3f488c11152034c5bc8b871fee2ddc4a7d47311dd1fd65be821116563b445b88717008643c45ba96c7103e41ec39f80d917021b1e6b790eb129108061cf82010fce0ea4724927e84030e7c5958b6b16de562c42b8ff71696294455086e315462dc42328b79152217bc3638d4d208226845c0879b235a160c10044659a9a119440e46c7873e2cac42b8ff716de2d2c3fa86c71702222442f8a35147238a447691ad16f2353440e8b7b29a222dcb3747f596d62dbcac588571fee2d2c5be87f5170a0ea43f347f596d6084443f8fb48fcf2dbc42b8b8111121f9a363c39f20811b160f983ed106e42b4185401d8092040c045836f0e5e35341cf822100391aee0fc8266885b00b42168465916e49fa216c0f708ca170c2e38681085a0c248018cac885b11942e18681005a365c21686b6892f45b424b935e8d6f03dc2d385a91c3a1b1c916938688cb2064833881d103200b407b86b7091244f483290d100d648b429d908f08ca215493f46b7805a169c216c63f24fd00b607b845d005a206440e918d1b0e0e5431e8fe10c7e1d4c184906509b61bd42d5808306324ff43fa43098b86171c340808fa00652d425985aa805b3e9c07b8049005a170c2e3867d0d021abc903800f0b52400c1bf88a5011e1d4c11793e3263e1c02047c22316360b3c13281f703da01bc25180d4805b22dc43b90d708ba12dc01688a5103e344c1a7808f061220cc45b92be8613552c00983d520d23b8cb17923f284e0f041268e852769023e016881f1ca2137404785a70b5212cc18c80830a7608d683c910e811f394468989a1103e0d3c45288b710ee3e9c86b80f708ba184431786af0c7a3f842e284b301b206742d583170632020c816832b04fa004c1ea87f5106e0814185875f284258bca1395d72a960cdc510896f273e346c5f4916116cd00b645b8fa701ee012422e88170612481c2d594370b4e17147f0819d005a2c2c04787532bda136c37a800f085a020c21087f4811f4daca3f8223043e4bd2016d4370c7a392c7d385c5033a03647f088b708ba205c43b90d7009240b40458089065610b43a995d709c251b40fb8019002608d413286b70f8600b4047875c8d6f552ca1093112c5e0d6c4e48f36885b3f8445b845d09b61bd4041827d0fe90c2638188b710ee435c07b845d09224194244806d0c7a14ec2a185a9149a020c29f86550cfa1a042e084e12b321cec37a830d085a20cc9618adf03ba0c2436789e513d2340c21293ed08ba2fac9208b6886130c245ae442d885a0b7c41b453f9f4e435c2e294ef0d7d03de07b8907072e245405a914d18b6033435d86af0c7a48cc83285c2867b2d84094c359191103de07b88b7103a02d445b904b0c7e04ac3638fb30b4d03de93f8017817e1174adf80171a4a584440f881922b6499c1a7853f1b06394426e91d5067a04a430886af1fc2171407b9487001e597c0f9822b0ebe4ffc71a80130f261adc5b88b6f16962e143948e968253584422e881f1ca2360c26e834f22b63494adf85a90252032c06086811aee003cb2f81f304561d7c9ff8e3500261e4c35b8b7116de2d2c5c3872902991ade1ea8013100a31645e98b671742093479f433d802e207cadf915b0a7e39446c184dd23aa0cf440c96111a4a012c22e9615193a2a5c0f981d5061a38d436290f92bca0b7c41b81290d6e170409891791d5a05e41db41298b8a04a435f46c5993a07cc8cb8a410b8a2c7c36c931f05be56ea19ec6771bd604a409386bf20c20cf452095c28a7f) (ReplayFast.packedGroup 6 0x2bac626882508d2335e1c888ce95d7353404d8e57073d092e4f584af094e072425b8b6916922e8c1af922f227a092c1d4933118b2206440f88c3073e026c50e8c452d6a20d4575424ba27a18442488beb1692010c61785ef18a63134394882509e231644ad89dd100a43645c383911d3d07264f5922f185e2fac5a485ef16d2170c2e38655034a400c2d485ab0c2212441258c53189a1ca42c188251f224b6c0e4424b8b8e170c0d290030b5612bc2d494b516d22d245d1835f245e0ea4998815118b2206440f8c4511860e7c5758a1d2146092cb5a49eb99ae27ac2e185c720c706948018a3a93d7335c5b489eb16922e8c1af8beb008648bc83194450b4e191ca10546d9cae394cb635445896e30bc5f58b490bde12442a084f10b5226a44ad80b32b06248c4ee811f024603640da85c517aa195472b8c53288a3132831cc4d106220948a34cd7811e335c30890630b4d023e2e185c7034a023a66bcb6913d62d245d1835f17d6010c9178c2f0bde12dc96b8c53189a160c279899f1352256c654892313ba335c26d84b30b5602cc08f80d90b8a1954a22cf79104a4b6a96bc3a9284148be29f8c53075226bca10509b8b1e51b2834c3a921e940761d4909a8d8b1e4c71a453f989a209462c9235292e1b144628bd510ee1f1c62692e518762094a228beb16d21ca4a4e81f50db61b7c397881723920c7405983b902f2407425780cd0b4a20cc6bb8b4920d209fc021837125c208141148d6f12a2346c6ee898b2bce0fd46b880d9023e17746089387245e14fa80ec019203a20cc96b54978d8a4b9461d9497293a02d450e82711aee205c0fe8e9f0dbe129c041549d989a4b9461d90ad143a02d2a4bc46918991b16626882518b21b146c392348d8b51145f592e5187602d46748c450d8a31344128c5916d21ca46df8b491eaa48d26dfcc110bba525a362d2e5187602d43e38c4d104a3164a2286c51b7e435c91a46c5903257e440e8ce9104a365c77b8d8710662c2c25384af137a1adc02286c51fc136fe5b48ce9188a2e8c108881d069e1f1c6268bd524ce0bc46df549798222e8c07184c10422429a972cc4d10024b92a4ac1f103b55116a22948b989a2094a105473892250daa36c63d211d51760418322a88b31349eb81cb016950be35c80b4a8530c3c4028dc4a80f3bc43e153ff90022d723f2c7e50fb94fe640287e68d370234044869aa2f323143b950dd9f42153cabd88ce8a9f3e8476888cf073211fe0238df287cb1d14256881f025b04b42d540e181c2037463a42d191720e441f0847708fe06642a781c684d7357c1f282d104d5431e9df8a088f9b4efc4c647c9811a4bb209ac13522f2199605a87cd0cca1f247c4d213252d1f363e68c4a8ccb1e646048f891046312c6138be30f26311c3e4924d1f1220b48638bcd1832175432b861721ba19944ed47f5985a2fa45d092ad168e4ebc3fa53c38baa501a9dfc37100861ca40da85ef0b06377466588e702463e448aa8ce58166339265fc7290df21bec25b8205197d493609a90c724994ea636e81d51ec94cbe1cd881e8f3304d48638799249b20644568c4ca3a7239c7f1cbcd17c6309c8aa8b408f33431c3cc881e9f1304d46264ee59dca2d9c5ac8b5316b62d341e0861707ee12aa772cb9b065f0bc41fb832f1b4e262489c91ad185932fe2798cbf1add39ce11594868f3304d48638c4d0f320e5c5bf91ef24991e6609a8c4d0f322d046238135189a1174a148c27179a0dfc1ca8b6105e239cc81a882f293939ce5a08135189a1174613882d179a1f246238793131a239c3e68c4b1dca20048aa8c331fc62f8a3e6c1351f111f26623813523a64cbc623813523a611746138893218e4efc3e4881f21120e741c594968f93311c5a0813523a620b422e8ee50f92309c3e68bcd22aa2f8c44990c71ce620145bf8da9114a245a3e6c135188e474c86387cc8f93311c09a91d3218e1f243e6cd4725291f26623813523a61174613882d13b2288c4008c3313c623b45a088931dca431c5e694a1100a2dfc9d487cd277e39cc3e48a9b069e45a45b053bf988e04d441791d2a753224c422882f1ce54bde32b84fca58352dc0ae495f90ee351496042358b4a08d40414135988e04d462588011866257c09a8c4b262212c494a495f816a431c988895f184e207c1a78d25179a2d0409a8c4b0f2620044028c3316fe1ae41bf83951c6a2f8c5cd8b61040a1ca40218cdf1b5f36bc6b752cd906a004a4afc13518964a544af8bcd218e359e1c8881e9a1f1ca417687691a1d257e34e813510ae431c21b84d3919e206209ad311218e1e4c41393a9179a02d4b088c271ace2d044af8d5f218e209c9d48bcd016a4c44b088c271ace2d044af8c190cb6011c26988a516fe04d496644d396c22d046138bcd11124c445f192f70bde30cc269958e92bf215c4af8b9b27de28e454888ed181246b487e8b609acf209c60c9311218e5844613865b27522f343c9881f069e0e2c1cb8b9b16fe20246198d671b614ea6863924191722062863d0c724824ea45e693110e5e4ef6619863127f14ed62ee80eaa0db41b453f53a9a482311c4449311016a431c4138c190e5e30cc39c93a9184e22dc216881d18120d3c3348829002620248088b7f14660e5c6c38da716822c8c5cd53a9a4824c4439d8437016a431c41387390e5e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4028804d009e1f6c53e4f2591863c927c3c4db224509ce44b887f04e522d61f094228fb745fc4128b211f0e1f6c6b388b48fb7209459087db116b1fe458e47db904a2c8403a807300e20144026804f10f21f6c4128b211f0e45fc91a8b1916122bd411b92b915f2012c91792d715fa427457088b50c2e20c458252d7904a200c59052b9a4264a4e4018afca46b01d4039807100a20134027809b10f32004ade47db9f0e45fc65a8b190fb621e438e8729161a50bc57c48799f0e32d458c8af522fe209443c8b21246a547c1e0889190662bc243ccb2110f22bd47a18891112e2c7465a8b0890f321dc6a28b1d10f2487a936c80516413e1e4128b211c97201457445358ede40143d288310eba14d47258f86a46b45fc04b80931312262c1e58e29048e34bc82a522ba45656f2917cb090bc217bc57e95a915c145fe027805100e201cc03a804d22fe56f4412922b90022c8290fc82b1649144626d87010b86517c2e34285850a14443ae517f8e5e2c7441291478ff22c82886cc1b1bfa302a87acc1f1bfa303a86cc06f1fc2370a234c6d90db612bc0f781f9263601ba0d9c46921ea22dc62c81b321b2344c91a50d988d243d445b90d9036543d60d9881d10320e543a3926c9c4f23043a68818984307bc0fc90ee88d306cc6268c21225e11a2610c0b51f2e31346298c2f0366311487a8c1125ca30ec3a38529240a1b6c36c8beb03de07e424884a7095e2064387806f1c4e21dc062895b0b5227749f08645184143d605a8f97036643f406890d98e8e5082834c39d019a42a48a6947d0b564a4caba4f9783660ea462c82c924693b363a391689b13233cb4a4c21985e30848a390e09b031e2c3bf939898eb1d7c36d47b19f2e3122265c0d50161107e56a8a8518e90e0e1c1841d083e21d43d884ca93ab57dc8864939984a224c61f467587323b32280c30f21822d341aa8b28893b0d546c0449594ae29f2205c89310f609ce592845d1611073e2d28e9e831f127c06a418998b6169c2d58acb008e020c03784cd0a01059e520917e82c712b452080658b5a033c6a88d8910a9016e3958815143623b45078d03142e346c0218ddd02c6332c02d805902ce217c4308189243e0b145078c7f142e346c021872b00b6016417b8c7311fa001403d818f1322091c49c89b3133a251c0e786e500ca07a410d8495164612720b3c72b102a283c6818a171a3628444978043081a0ff420584091fb2001403d818f05ee27544a38991048e086c0e786e5098212ec42e82730ce9058e0b181670245407675b8c9322a13ece9ec8dc49d030ab40bc806e951b2174546885e880b518c3d084051d013b66a3b88eb0cd25b8a76bd37d209e2004a8c4e6787c23ecc18e89ef0112473a705c8c51e3936fe60d865b18512ffe5a18bcf173a33cc6054aff8cd23022546d2b901dd21965a88b8b17963e8c43247c38f864d7250ecb6316862e740758c0a93d71d14b08458d9b9e516a0d9d22f0366522c2c68c4d016a1d1486e877504e916360d9948b0e8a40745c380b5095a3b4450e912d0f16141c733858d2d8127a62ec89db13c6248447681e3001a29ccb588afe8a0314f4280465f8a7a347a0dfc105298906ce4f48b8716d248bc0d9865f037e522c1c88b4917d630bc6a68c11188a1c5c6df8fcf18a63134b3d8831184106fe4f48b870cbe2d249178c2f17d606cc60885d516d22f540da8f5b18b2505ca4581bf188a531ca838c20837f026c3978c53189a06fc50e941293d34ba46264663a77e254232fcc4d0cbe02d47aa846884a7094ca0b465f816a012c917865f213a41a4917865f1e46198c626465fa2b633dc32f872f2841197e79188c322b61d4c67b8c59071648d42cbc0cd1d3d072643b81c91e2a094e1d49298836706cc125cf5b18b106ce02581b31c122ffc7059234824f049c83d41c990ee3c54a0b41b3836602d20dfc2f10e5230bc2f78c59245606fc2cb8c450ec230ec39788b483672da45f58b49008648bc61785ef039206cc2e385c301b219541258bd5036a170448e89db04a60ea4a0b86a727c2451a129cc2f18a64a64129424b8b86171c080859d19ea0e1497c88b910ee207c62c824b1a9a5082125d22f185e2fac62985830e06313432a85ef16d21d4c9eb865f10661a944ed880513462e1c7c88deb09221a5c76c86df011a15a49ae41b383922da45f58b49008648bc61785ef096e06cc248824b188a41ec38b80d909e226a449185c117aa33d41c292f91172207c62c8753095e1b5495092348b8306d41b88120849707240d98491096e2da45a4922f04962fac0218c2f0bde314c6268729106213c4412895b18b2451c4ee880121b230ec264c3851a9906ce91785a7159606cc6268831104a316432888010a8a43ac61d424b8752355487a41b383922d2476b96c703664b5c3a941b39dee207443b8beb16d2311438b8ed70b4e184456585ab096e010c9178c2f0bde2c945468add0e7e27a41478c53189a37ac62c806f0b064f5c610852109e61b7c4ad89a303ea27745018ef314a63de43568d0f0b82197432c81b319064bd415a8c7283932d245f58b6917460d7c4f581c9096e5114622821104962b2c264873f2b4913265b48c450e2e010c9178c2f0bde314c626858327ae13cc36f89a903ba1322125d4450392092cac185a8a88b27ac9178ce91a9a) (ReplayFast.packedGroup 6 0x1c0c1d386eb13e624141ce8aa1047e2b5401995510b7e176432b8a99157a0e5c6ae440b910e21721d3c23f15aa1c0c01a80370e7e1d1456883a71582239420543a7847e2b543a28ab10e7e2b443a38703006a00cc01b845d0a7e1e5437689f3120a0e9c55a95f9082f2af433485be88172ac42ea8f1e874f16c42e79680873b2024562423f847e1ffc550423f8e0600d40198037214e08fc139c7fb158908fe2e88ab50bbe2a642ed8ab102b312b462d41198bfe0e9c43040b9844e47841bd8b1281334c345ec85e717d9025e5e38c2916b64aa46b74095821e2de2049cc1b0752307203aceeb181d01ce2ec88f280e330b460f8bd317422d1c9b78c0e80a31a3c90c404f9bee36a491f401f809a007c0188c84809b013c026805100e201cc03a84171642025c58292a702b2024c57c904310f1024e04b8b050d062c7405c92a702b250dc248906101660e7420b8b2104e62c040388073009e01d40268051156e04645728093012a026426085dd09da26a4491811b01c6102a0acc683163a02e404b841716425b241ce8273160208fc0388073009e01d40268051156e04645728b0914fa176478d8afd13ae2c546818a4f0f2a2c647268af507fa224204bc39d082e2c841398b01047e01c4039804f00ea013402880b9156e1a0c58e811915ca025404c8097161229f46f186170bb22bb46f491bb15f1025e3418b1d08ba2c94570811915ca025c58c8821072a056204bc683163a11745928417164204645728e4b012d2b863418b1d02322b94381874d1955102e57696cb10f10e765708417164209cc580823f00e201cc0278075009a014405c8ab70d062c7408c8ae5012a102c1ce8b2508ba4e045848af90baa531a1cec40b0d062c7408c8ae5073a025c58c874d103d025e20b8b2100e201cc0278075009a014405c8ab70d062c744008097161a1c3c5744cab812e2c62574ced115f1102e3418b1d160a51d40accae9082e49b204bc273160208fc0388073009e01d4026805101722adc04b809902b109ce3418b1d02322b941398df1164109ce08c8ae50d062c747258683163a0464572807500e601c4028804d009e02d440f80d10e8e48aa11fc07100e6013c03a804d00a209cc11f8b2084e71a0c58e811904e62b9205cc683163a046457280b919562c84139c27308162bd47268b18995702e443b91230d062c7408c8ae50752353c58c888915e902e605c9073164102e608c8ae50d062c7405c910095fb025404c8a7d1d72112a05cd12302322b943418b1d0e76025c0498095069e0e541ce839907122ba45708af515da100c2298989123a369c58790ed16020814b0880d119562c2457e95ab0171448e08c8ae50d062c7439d8b2520e647bc5905073a0e61a0c58e811915ca392e1ca8e4aa0e71a0c58e811922022b9282ac74904ea02d2092c1250b51374631e907295e329042d684af213e0c8a53ec6570cc25b22459c37b14f90f36459841d2aee0f3253ec74922d11e1e066918903ee472a08cc119163a1a0e20b914688fb0f8494f438386f211f41c1868303861e1a537c82502691f6e025909d1eaa22e46c344ef9eda37440cd963e82330464590841780e201cc0278075009a014411fc82514f904660388073009e01d402680510fb62adc08c8b190e222014574823f1602105c27780b510021ae458644ef963220e458484ef160a20b4953880121ba2c32277c40b012e025404c86170cae29bc3af8761161a072c9494417847e2c044028ae902322c64205807100e6013c03a804d00a21f6c55b8711107208dc04a8af909de2c2420b9663298e5b22277c07100e6013c03a804d00a22adc26080970126026422e8b250f2a41543f28a03160a268c9539437092213ba11fc80515d2046458c840b00e201cc0278075009a01443ed8ab70e22025c049823f07962bc4891845d21ae2c9457a87951002415458689ff1da2340c07b885f15c20fd4201837115da54c41235123847e0f2c57889a3100a2ba408c8b19081601c4039804f00ea013402887db156e1c4441c8237012602648918b250f2a200482a8b0d13fe3b446818af9082e217427986551c31448e584880515d2046458c840b00e201cc0278075009a01443ed8ab70e2220e411b80970132215cb6486172246105ca3889dd1c5212543ee5123847e0f2c578807100e6013c03a804d00a23b4443c4af1900a2ba40388073009e01d402680510fb62adc08c8b190e22025c049834f06fe091c1088aec892b20ac09a441795f2012c917423f82322c64205807100e6013c03a804d00a21f6c55b8711012e026450187dd026a1e5490f41598f2a1f9208cce4b02322bd48c7804f00a201c40398075009a21e208cc237086e20145748119069e0dc41ac8ae115da553c0258417252504664028ae904e61f6c11b81192a3e519c1dc83c107ea2bc40ac8aed080620bc59241599a1617248458d7103aa08cc779937f05a60edc41a816d02b104664028ae900e201cc0278075009a01443ed8ab7012e024c4c483cb02321c0c3858b0d092a22940ee8aed042208fa24ac07100e6013c03a804d00a212527d4c37f226504664d183cb123a2ba40388073009e01d402680510fb62adc04b8093012a3ea412381dd040a0844576837f19720c8406c80b302322b84aa780cd19f62be457e8b010b9e51ba3edc07500e6)) (q (ReplayFast.packedGroup 6 0x27c454e872909aa2b0433090171e3d13561398065159208fc54c89f1153a1ca401a8031006641bc55684d50e5e35348ad834f0d8e2a9226ac39d04e60cdc56e823f153241bc556888903ca2ae401992df1052209c1ea8a0d157908fe19b8add04e61f1c05a81e5157201945648031006600dc11f86690cc22af4560943720c21244059836709e226a4491811f069e45d46a688271ea10d9e13987030e52584454e84d515b108fe0f28ab904e6139401980370b7a270c68d895b06ce2a842768ac11e3e1c6c11f8ac489db09cc0328ac9006a00c486b8aad225e2a741b8857086cf00dc0f28ab9006616f44e18d1b04e601945648035006223cc55284ed1582365c55696b906ce2a742b8c7291add13b601b81e515720cdc56e80330b7a248451989c312b609cc27280651592221c78f871b0e522b1454e8dc12d050cde13984e503ca2ae40328ac9006200cc01b882d08ba2af456088790baa16dc4e189c712b6248c78f871b0e522b1454e823f2b7e44745508a99155a0d9c7b7427395a20ea456c832f07522b640328ac9013617420f2c065159200d40188033006e09cc56283371e3a2ac40f28a9909da2ab42b88a9d0e460dc43cc8ab50bd2126c27889a9124610942e08d6f158232d4568479989da2ab40f28a990ae22a741b8806515920cdc78e8ab104e62b143918035006231a4568842d1ade198c560457180ca2b2419b873b103113b60328ac9066e353c54e83371aae2a842768cf5154913b6139806515920cdc78e8ab1158a1c8c0f28a9906d6415c4a48c7f006a00cc19a41e580ca2b2419b8f1d156209cc5628035006200cc5638907154a2a847d78a9d06a61c8c0f2916e866f0cdc2768827157913b60328ac909da477455844ed866e22e455688a115ba0ea456884ed158209cc5628065159200d4018871b0ae22a6456389f1154a2a741ac88ef192635ba2b8c33711422b742768ac10cb622e455683a915a209cc56290bf100e2a740688ab4873b0e7456242598e7257a412c44ed916e0cde19b8ad889ab0194564912f0ba10cde139832f90022b12139c06515921cbc197827315822c2c6c1912b1f561bec1a691f1159909ce276832f070a2ab41bf8aa100ca2b245638a9909aa2a743978571156200c401985ef0b82247c2f8827315a10cbe0328ac919d20194564872f065e2b64b088ac10f322af4552803310ee228445c8add155a0cdc32d8e3715410cbe55285d1107213b41a78065159200d4019809b072e0e441ca8ad11e862a645568a9d066e2b7422e882f065e2aa219bc4ed072a2a740328ac901362b441c88aad05e20e5c54c834f006a00c40198403066e25bc6d38d1b131235bc81a8729158218ac5584799954a13b41a7806515921cbc01a8033105a2b744138ad911ca026c1c8879912be20d486448e5904e174456c4799813620c43cc44ed80ca3534564423f80ca2b24018803701362b443948583153a25542764163952e1d72032c065047e00d4018803310322074381834f28c227d42128973066a2a941c2837f07122ab45508a9d1ade415c39f8ad080cb08fc018803715aa02d43fc87ff0ff62b645508ac51482058c8a68ab115321c4c2f9946113e6332c278849100c9179e1c68d010e8607ec1ef8c9e8a5f14bc375423f847e2b641d3c825159908fe11f85e684e70ea42d9423f847e2b141d3827315ba08fc562803510021e540a28ad9191a22e44148a35155a3adc5544273847e2b14450839c847f08fc550827315ba173e45085b284e708fc55085b3047e2a841398a9d006a00c401b83a911722b4455687950e220d943768c951add08fe1398a9d006a00dc11f8ad90752228445c882915a22b745568aa90f2a1c444b68eb6847f09cc54e80350062173c56e88a9115a2b445568711047e2a641b88d6f129232a4a30423f84e62a744548ad10e2222b422e8ac1047e2ae401b87cf1562012c09c9609156a2a942f0915d133e3c7a2e7c273153a21dc11f8ab9006a00c401b85cf158223044628ad1155a1e5438886ed13ea32342128a351ade217c1b8835907ea2a646ca8aa48b9f1b8c2e78abd254e51f454c88e52d52205ca2091952cca4332472c0350066207c452834f07222a945568403066e369c4c48aef159a224641980128b9f21dc01a80330cb6173c40f88a5069e0e445528aad0806253a2e7c035006e1c0c39f8ad10f2a37fa2d9c80515b109ce11f8ab91be22b64aa285d0847f00cc01b85cf157a09cc2d98add112221e422e85bf158224844ed823f10ee22844548ad915a2185c6d28711100a2ac454e8da9154108fe448823f1031224656a86830b66208c56e47079f8a07e432245b384e62b342d98ad50e1a1c4c3838ad115622b143b78e21016916ce01b85cf157a00cc33485bf138632342d98ad107522b6440085cf157a00cc01b86690b7e270c64685b315a20ea456c8acd04e61b8c56290b9016a20140e58aa11562551c38b8a9c84e7173c55e8035006600dc1398ad510f238f42df48798cd2195c0d9845d158109ce3fe8ab52aa2176c5588273047e3a82341c7f915b1179e3fc8ad48ba3201455045cf90622b322d9c035006e16ca29fc661082f00cc01b85be874f2b441d4839d90022b6211fc037006a1c0c1d38ac50dd627cc482823f15aa00cc1ce8ac108ba2b744008ad9104e105a1cec037006a) (ReplayFast.packedGroup 6 0xabc1038611113a28cc32b869d0d7a1ffc41280c313be2dfa061c825086e1ffc40680b510aa20a441188d1276e19e452584a7269a02d47108beb16d20dcc6f68a0f11d216d402a84b7188a5a3c7c7872d0f5e1eb40fa8fd50dfa030c01d823093bf354458f80b4840f227451989db055e195c35e86a7036a081c4148b2f2022208c5a44207913a276c32b86a7035227342ff813b0ffe277c21b8a331046081c5c349df816a29040b380cd095e2bc484f81fd2735226644c8dcd0bda277a35ec7fb085519ee0da83751b7638ca157c2af104e157a33cc0b51482169a2afd20f055d146e5208c9c855f1fe49c78c1e804b1494012421d905a20c46269043054a0abca1b84a705620c8c041883103b601b4a21831d08e619ec33c800f043a54341148677040a19541a793110a36500c5198da71b3e328419892711731146ea2182af054a0ac40369043106220b42538323063a020c97084730cf619e4007822907aa1fe41c88c4888e718bc56c851b0abe022c35e86bf08e6387256cc62f27b52b5609a8c488dc31df43704ad181c6377a4b6c349068e08144b6487180763eaa0cfcc2b181a497c32b882d183905266b5831280ff137426d887309ba136c03f819f2bca1cbc399814901aa521c1dace9f0b560e8c25786d524c9052626d807f033e02c41da81490b5a05c4305815a829301fc26e84db095e0524438419f9b9e067a03fc4dd00fd21ce041807f8656003c03f82d525c121c603781fd09b60c84191931315e2499415182b12d3e3f54ab2872f0dea1bc49b187b9106e21c443983a3159b521c2e24149816205bc0a483230daa5792564c0e3178e2f742019184958b2f245488c2295831e546ed8f78957b21dc7cf92da9573437405a4ab59daa301a2b8c57117b125b61fa896c8c1b2dd45b890f116550aee11b934b0366543415d82372a1a18343ca895e95633ecc0094aad8cd21e045ed90f116712aa614982f6954b30d41d48c3895431e6430e4a9d91121e5410883591d0633b47eb8fcc953330c45e48b5d19aa2dea53ecb570f022d2c5948b531d7a36146f248218e9a0e5441049e9a1e22f7a4e9d0b9249d27463f388050139107e5ab841f16b22d7c5b18b29254a2d4a01bc03716b921665f08c07182e2cfc07185dd00ed0aee0d993e91df2107c10881b32a5a21ec33493dd17ca49bc2ee8e8710b20aea4b6d3510dd1257e10891ae8ed745ac42e441f96c621ec5b3404d809a107a02dc04d0ed500c6018804d00b5199e018804d0ccd255602689e881c300c402680e0929f00c4026900e8f2f00c40268796916300c402688b092670134018943a882700c4026841292030134a9548fd809a411a0f0c04d0062078247cc031009a24ca10cc031009a086203ec031009a01f247bc031009a3fca47ac0311b35100602684008427013410942f3809a0bca3b6c04d0ed90bbe018804d05dd0bde01882f6831701340c54587806201342c348f380620134790419180620642478c04d00624242472c031009a40f2310c04d0c41236e018804d1fb115ee018857a91af00c446b48d38062236a442c03111a521e6018804d18e5201e018804d12011e66026803111f90016018804d00091c8e018804d11ed01ee018804d00f51c8602688f880bb013402e46c7809a23d2341c04d1905187602688f08ba7013457d45d1809a31da2e7c2af226116f65488b2a8b6f0d7c9ff45b3978e274c5e14571977e2a44599453f8e7e13b63c58fd4888f1c5c22344d5900a2d2a20bc7211ee62d721d3c75d0a6e1ee21cec3490c3a0d121c0c88518990d9e69385a8866f3f8469e432fa7ba2d8c60d85dd0cd203aa165d20117b90a7e5ca8b8b113e225c5ce83a9174109ce61294b11881090e95a8344847f340c63f8ee121690796a6e934480e70b2c14f406580e60f740324073816a03347b384a90b55019688a80b4806f20045b3403180622b541d38682806b07f40e786de80670e044e84031806223a40f28ab9006600dc01a8add105a2af443c85be806b00d4560803111d2079429f8ab8806b0194564823f15621ce4b088ad9065e0194564823f1562484c0f28ab900ca2b2411f8ab10e72584456c803111d22ad4b4085d31532582c2e8403180ca2b2411f8ab10e7200c45568d2500622ab40328ac9047e2ac401a88ad1e3900d60188aad00ca2b2411f8ab1006a2a841c88aa2806b00c455681e515722b0456e866100ca2b2411f8ab10e7200d401b8f1d05c64cbc45c8b4f153201cc5524031923208fc55881e51572019456480350066090c5528273158200c454c960b15420d4419a8da714663c742e7894315b900c60188033036a0d6c2ec812084e7090c4a48065159208fc5588739006a00c4b088ad9100a2a84b058cb51b52341c5688a9d016a35bc35c871d1589090e48c8065159208fc558873903ca2ae401880332376456c54e88a515322a841218ac10bb21702121c23f156201945648ba50b6508fe0f28ab900ca2b2401a8031016a09cc11f85d50bba2b0454c906f06ce27c45568a9d05e20cdc4a48d6f04860d941ac81dd15421a14552433783ca2ae411f85dd153202d40328ac90baa2b048378aad066e2b7401a8c7f082e19a455e947d1542461c552838b25be35341ce441791d2079420b8ab8847f079455c833715ba09cc2728065159200cc01b823f1532))) (q (q (ReplayFast.packedGroup 6 0x165c0668d8106fa0e3c7f08ba117a607f47c793130646310c5dd83b92a1640e41fb8a9512d6369c2a982e5125e26241d788f7089d001e3fc80c316ce0da45f4880d2516142405a8c51000e1e4c0c181e50be62d1c8a680cd1fc20c8c15882a30eba312a0f2c80d01864a2c3fc87fb187202d42ca84a7095e1244284836917d22d9c62880070306155c54482af03ca02cc066808302e62d1ca1a81cd01b2010c1bb8a171a36256c1628ff9096e121c2e380e1181d07963fc880d251602d4190931324ca0c8c1a78bbb17a60ee46f681e505e2285c50d8d1b12b623b486289f917420fe43428807168e15740218ff904361b946b74595901a1fe43fd80c318720da42848be916ce314400381830dbe02d494585d70b29120e06187f906d22fa4021834f0aae203494587fb016a16743e882f109ea13cc68c8483004a0de44c98ba10f320b0487245d78bae30e20c1c7f90ff630e4406928b016a07740fe81f51fc245345a385f300860ddc7198a171a36256c4c887d115cd001e06187f918a22d9c1b48be90ff630e4406928b0a1202d4003818303ba07f40fa8fe1229a2d1c2f9804306ee38cc50b8d1b12b626443e98ae789ea13cc24884b70b5a3cb404141838ebe1fe43fd80c3187202d436f84af101a030c94587f90ff630e405a83690ebe1b7c2488b6717d2060c8de92a124ca44545d08efb01662d1c0b985f31c6603640718a17181e256c2e38a9f896e3fe20c1c0c30ff231445b38bd305e20dcc3fd8c39016a20341b4875f17d24a2c36d8755030637b416180cd0d0a4c4c1918ba117760ee454f89851896340c4158e8b2519060e06187f9101a283c6818c4b10564a3470a818282bf24ec36340078ff2030c1b487fb1872203494580b51896001c0af86df1f2642b47f080cf0b59057e3fc87fb18722fa4406928b016a12bc4198bbb10564a340af92a117422ba46828c7a82bf2f4c5739654800f030c3fc8c4b18a22d9c1b48be90ff630e4544880d2516142405a81dd03fa07d47f0914d168e17cc44d9435142e38a44ad96550fb21f5c17685750a46152c5788491095e129c7fc91bd00de020c051848702be4524003820917412bc605a85ad019e42b42a3806e95d31fe45b38361101a4a2c3fd8c39016a12bc6288e33168e0334191926526260ee45e996552ca62eea572c5f30e63316c5a3436986d21fe43fd80c3187202d439889819d4202d2398c731007b00f462545df83f62d9a2ebc0cf215a312a1b4c7f90ff6030c61c80b5095a203494583690bae177c393c0cf295a01ba2efd0190169175e03680b5095a388481f84a19fc2169a1b4c7f9018602d43fd8c391c46310c406928b06d22d9c38a84ad055e1424250806b00da175c0fa8189181e1c9c0668083168e3cb42ef84b7286a35dc5078c2d11d2488a393c7f9016a1fec80c8c388baf1fe405a87fb187212b436f44a18ff21fec0618c39016a12b436f87f9016a1fec61c880d251612b40fe8f8a86d307ec3a48fc483cb0fec0a08feb13f1030e3ff80b50d7a030c0f284ad0cf234245bc41e58d7a02d41038679095e427c4c088770d7a081c05a851b1482209406181e50942309a0f2c823104a313405a82070d7a146c33c84af213e20940f280c3055e0da42dd8c2686d302d4809851b0cf212bc84f8981104620344688a2f0bae28cc6d5836928ae2b9440a872717c90da60fd969f272a0da2572d457102a37b43928b628baf02d428d8823101a19e4257909f130223445179013104a129c2488be30bae1e4c988969f16c2515c3958ded142e256c7d3806f03fa2bc41d080831a6a12dc7fc8b408baf217432a90c3016a404c70a8a41105219e45d58e8b175e12bc2d493871616490a266c0b500da098e0358d7683cb1af43ff902b101a02d4520914d1a1a169c2d48ec913320b0c25780cf0106427c6a8806f1faa07d42dd8755063a4e1c9ca826321f20acc816827720cd030e35e87ff0a1202d434e80c30bae17b40f28ec916e229048a641e5816a1ffc2568fc30b56191452094af290a2dd406084cd1e59030e3ff80c3055e1af40f2902a95bb17ec1d743eb87d61b7a0f2c0b503ca277a4c0c0b5091b29044c041e5816a29042fa8877105219e424884ad095e129c41288232212453457288bd091a021c1bc8be315ba285c507895b1a062ba4392858309ea07945a4804316d107962fa81e495d307946294add891a0d3c56e8ae895cb02d4520914d1096208c412851b105221dc34e880d20262344525945715ca283c6818aed989a196c9a64ae5901a02d440a87031faa1b6c0678ffb03ea0e8c2c68ad115ca37b47df4ae597c21c545a94ad192b21eb46c7800e81871a7435e82af0a1202d432b80c3124236ac2da84b71e5a081c56888770cf212b42578ae5086e22f42468add010e3f941a78ae99bda2d8a572c80d15a2212c4118825016a146c4148877202623445258ae5069e42a4a2b4ae5816a2b8640a87032351146e28d80b495bb02d4246834f071a19e440a84ad2cfd2b4605a89df9482169c257909f1303277c42a448d816a0f844c0848d06391bf63a08fc481871af415786571466030c68c8207016a29041f08823104a277c42a88290cf221dc25684af094e021c88a85a90166020c959934517d62da45a48ad11745030e35e80b50186081c84f84af0cf1081e3ff902a8187) (ReplayFast.packedGroup 6 0x2d406685f518a24c840528655255a16ac2488a86814b030c3fc8007185a0da45f4880d251602d444c86112299000e01880c30ff20da45f480070ff630e4406928b055e02d400180a518a20bfc008cbd3185a17b45a393af06ea205450c88e722aa17dc00840a581861fe41578369000e00c40018bd3064e2fa461685ed0ff630e4544880d25161ffc05a859d02422d9c1b98815142e283c50c8a1b1a36256c4748ddd11ce23b413182c70b620bfc5a393af0086170409180b3014a03b47fc84f50aa613a429186550d1e04940db82b512162434363879905820a62076c0b50b3a124424280250b5a264c3088911035a03b217fc0cd06fa3a7a163cbe9185a17b42fa8c0f255a4d6491187ab096e5a3a131c0c30ff20da45f48007185a17b401882af00062f4c05a880d25161fec61c812116ce0dcc40a8a1911ce377450788e91a0617d43ff859d251a54645d382c702ba350c42e8bbb07ea155c3cc890b024a0df405a8f5f2ace29ac9ac4125985a2d1c9d78043036e02ea090c74301530dec8b44003901a4a2c3fc8c2d0ff630e405a83791dfe02ac2578003293e0c840ee812101524a340928b472896226c50782051a060d141fa8d42824b316c05a4121901a4a2c3fc87fb187202d41bc8eff0156000c25785ad0c220c840ee949f16ce2fa461685f518a20484a8c889906ee1cc2090c0a1040a226c39840abad824a82001c0b50ff21fec61c880d251603340598c2d17d2148425780ab264204841a180d902e607ec9ca86df0006169a090c7f918a21fec61c880d251610dc19385f5251a048474c9491106d04863fc880d251602d40668b4701662fa42f68a890ff616745b381732896010c50b8a0f1c52256c6818fdb1d6a45046a18995031a236c20940ab80da1fe4406928b016a03345a387fb187202cc1bc8eff0f163bd42a881dd11c62d9a054c0b506f23bfc3c580a1293e45248e48067237a16b4535853d267208ca033c0b5095e46f4ae0806e80631fe40618007101a3c4c941400781861fe41b48be90ff630e4406928b016a001c43b880f102200c45b38067015612bc253812104c602cc06680cf01062d1c03781cd008602a460781251ed646f417f40a98ff2030c5a38ba101c602a408f4125816a04949c3958485ff203494587f90ff630e444683010f164af46254263824216a405a4121a51602d42578ba116ce2fa42d28fe122fa07f4989926517763dac5e993271f1e310ca4790390cfe3862055c1e501861fe43fd8c39101a4a2c05a8fe103fa3e52054c91b123231fc47480a880cf001c43b80c30ff21fec61c880d251602d4033888d264e0de420e80ab08ee0f7413191bc80cf2034061928b0ff2001c0188b67101e0da43fd8c390a1202d403382ff06f23bfc03784af02410bfe40687f90186001c7898f6a830702d40c185ac80cf4a2c43b8be9016a01b403481fd0efe1a149508f8f168e3dac62180430dbe1244ab7806705fe1fcca6185a5211d0bfe5f485750b1613d44cf88e905b6334443a865526b10b6e213842880cf2d1c05a87930fc6019c10dcbe9181e50e422383291ff100c61b487f90ff6030c61c880d251602d40fd803106f61a1450f91690e661d0c4469327285a0d0c8b983cd083a1fac3df80831aea387a018c80d01864a2c3fc87fb18720da405a803d1fc2086c01884af06cd086e3fc87fb1872203494580b5264e021c1c684af2892312a01ec06900da4a2c0fd8877016a021c3c3932700921d0c3c582ff1f1e597c13382db0fdd001e06187f906d22fa43fd8c39101a4a2c15780b5000e07ec01e84af094e021c5e98787168e01242f98375102a2844507892f1a0631fc474821b181e3e9c6bb8357293e0c8c98994c317420ee45dd911307ee33ac10283af01b2099c2fd8d2d0e661d0c9ad928c86af030c3fc880d251602d404387fb187207ec041835707f212e4970827f189512e605a82572826312a1fcd13726d6444c102947e8437030c3fc880d251602d40438bd3168e0dd41b480490ff630e40fd821b0166033c041806f039a02a41abd39506f60b9610f947e815316c406187f906d22fa45a385f315120abc5d08ecb01c617ec84184b90152234c333421b83f6527c9898ba119e62eea01ec80d01864a2c3fc87fb1872001c0fd86df01861fe4406928b0ff630e40038e17007a02d20f2c5a7016900c60fd87430db9001e06187f90ff630e4406928b0a12001c018818320ee02d43fc880d25161fec61c85ad295a3f82090c77d0c7a04820c1c0b5019e1e2c36f81fd1fc201bc090c58f0a8d00c600387f901862d9c1b48be90ff630e4406928b016a12442538183006202cc06680cf010605cc5a394350f1607d406c8a171f1e256c6218ff919e250e2018c00703062034061928b0ff21fec61c80b5095e12443e3836900962d9c34e8be915121ffc0f28b47286a010c1bb8a171432256c6ee8f911ff2148c2a58589136a086c989926517762f4c172828b0efe1a0c7c780310362310c9468121147a50e2172d1cb0169086e3fc87fb187202d4406821b251507963fc87fb1872203494580b503ca086e0fe91ca83cb1fe45b3880d251602d43429313064649945d0835717760ee45e98ded07ee283c50d8c7f11da33ac882844e83072034061928b0ff21fec61c80b5095e2d9c34e836917d2204c2f98b47229a)) (q (ReplayFast.packedGroup 6 0x56fcb5c8675021a26bc0f3cd330475043605a8509000631545c2921317d219d45e98d4d069e5ae45d08ce910ee56fc5a38f1318b2233c9e4810d181e038c2ee842f141a38dc25b8c1f0caa3cb48308831106a1334239410d816a000c62a867519d256fc43b8d4d069e484c6288f13119e11a4b5c93c918b201245d08b47046e1b2437189f71f62307c677892f021a20cc56a95711f6a35dc10281ad85561aea086cbd3170a2eec126964b07760eb465785fb1c6e36c408681e7062506362d887f4824b303c071835518b249ec6ac89c7124225cc519833510ba0814362411d84423722008c007170a1c0c05a8ce91a9a21dc00889af1cae34cc5359213185a2f4c62c804b195a129c05280c32d1e1bec1028f2b01be0474037822d17420e7c8c385cd1b4e482c60f411d98b22f4c4d78c2d170a02d42d481ff1dea46540b881772a3203b45d0839f1c6e03649a740ed867e02c206fc0692d220a9c64f40c3816a33a465684a7242629ac69989af1a9a1f843d787ad0f4a3e3c0618f3303aa29140ff833f0b5201a4058860b0ca1030e54b80b50b520cac06181ff1b9e01a42e2868b0ca1030e05a965f00de35cc8ca8171076e20da052c0b519d232b4253921317d229ac6998e57135e21dc6a68b67170a00c47c780670f5a02943d3832b0186597c0378a8f01960e7a061c0b526fe03041a68aea814b1e4c0598c59185a02d40ea86f726fe03042e38b47275e49ec2f789a71cb62172033cf8f2d1e1bec0ea81ff26fe0a9cb488e750d2a1712018cce9016a1e2c3f080cb018a1bec1168aea80232d9c05a8c510e52484c5f440078e0602d404d8c51225e2d9c3948ea117d1000e40687f90ff6030c9458c3906d22fa4001872b0e4a1c4c5b38c51188607ec7cc400381861fe41b48be90ff630e4406928b055e02d40038031014a019c06780ed16ce000cb4f878b1e92004462840038ff2030c0768b6700ce02cc1578007185a02945a3800317420da45f485ed00620d8c40a8a0f1432377468187fb1872203494585f51886047406f8124823b2d1c616811d275e179c789864a824b1fe40618003174202945a3836306d22fa40038c2d0bda00c440a8a17191a283c63f81ad00ce1fec61c8a89101a4a2c28480b501b6063409285570dcd06b67599684831b1fe40618003174202945a380db00ce0da45f48007185a17b40188363102a283c6818a17191a256c3fd8c391512203494582af0a1202d403d89fd024a1bac373832d0ba2350c2428e250f45049625b812481db019c05980c30ff20da45f48007185a17b40188003174202945a38363102a28646ee8a0f18fe285c646895b1a361fec61c8a89101a4a2c1578509016a010c6ef82990246037c06d81b501da310c7278c89096e408c092cf2d11f2073404140ed81be1fe46168be90bda0d8c40a8a0f11d21cf46818a1712b61fec61c880d0dc60494076832d1a864a32092c7f917d2010c11b85ed06c620545078c7f142e256c68d889b048e3abc149800505ee26742c18fe680cf0abc06187f9000e30b40528b4700062e841b48be90bda00c41b18815141e23a439e8a1911ce377463f8d03142e256c68d8a890ff620340338125036e3da41318b67008606346218299035a0ad444d82471d5e0a4c55041ad98fe06b4160818701be17e448142b5841a08140218c39151202d42ce80ed0f324a344c9885d1d6a1e4c70d93208533154c2a584f284c71fe43fd8c39101a4a2c05a81fb071a2f4c50986110b5a12bc9898bbb06460fdc1dc867a831b030c3fc836917d2001c61685ed0062000c5d080a5168e0d8c40a8a191bba283c63f8a17191a256c68d880d046e010c1088c891b6a0e8c2bb889b066a091c0c69023090610dc554412580ce030c3fc82af000e30b40528b4700062e841b48be90bda00c41b18815141e23a439e8c0f143623b450c88e71bba31fc50b8c8d12b61fec61c880d251617d432a85550bee1974a8c81251886098c5b382111c9e391419a426380922d1c6168be903f60e345e993af1cc2045c3a184e90dd6081413382e108aa0ee4191412597d24a2c417812516ce0e347309107222504966078b47174208dc1d180ed066a0cc406c83f50b96478c25b91c481db1b8c6168205041a03b2033c0c30ff20abc0038c2d014a2d1c0018ba106d22fa42f6803106c6205450788e90e7a28644738ddd142e256c68d87fb1872203494585f50ffe0c840ee81fb11362d9c1028211041a264462180670aaa1974a8c80ed800a26747f393210f56386a033c0b5064207ec5b38b47185a2a242fa859d036e3da40338bd3024a0bac48686c680cf02d419080ed0b5a12bc25380670daa46f47fd40ed985a1844352932114d63bfc32840a58ff2030c0018ba10ff630e4406928b016a0334052834f06c2177c19040a5800e0abc2fa80c30ff20da407692ad181e203494580b5019a00c45f48c2d0bda1fec61c8509102a2844507897711d229cc91180a501b212dc68c8f2d071e3bfc8e48067016216b409d8bfa814b030c3fc836917d2001c61685ed0062205450788e91a060abc2fa80ed00062e843fd8c39101a23bc94682c7014903b6406928b016a03343fc87fb187216ac8a684af094e3a7c328839322ee05dc02581f5290e04c2052c80d01861fe40038c2d055e0da45f485ed0062205450b895b2516) (ReplayFast.packedGroup 6 0x16a20b7c4db1e5900f600380df248e1c0c05a803d04ba26040b7425d819a0e4c0fd832082df000c06f8be7000e491c05a803d019a1c0c5b287290e2e313c6208a6b2ade05bc0fa91cb04ba1b642538f6709fa233411e886b159913f63fb8ec123ce164a12ec00301be2f9c5b2872920fa313a0b7cbe716ca1c5c62087290f62313a01ec00301be001c9238703016a00f45b2801117ce1ca438b8c4f188229acab7806f019e020419092650745020692380b514d655bc03780cf0b5202d40fa82f7094e1b5c535956f00de033c0e7864102e20e8c058823d12b2373c2d0859323be1eb417d87f0807b001c06f92470e0602d40fd8cd9000e037c92381fb00062d145cf87030a1202d4024803d1c2e0b0c34484af17a209746068081078e55bc64f93130646421c0b78bb907720fdca998cf30caa25ac307892f15ba3072040c0df000e000c040425da48e02d4381868904ba02067a1808084bb02d470b84a7095e5a7c0fd83c712ea55bc64f876f12b24c4c144800f2092163201ec00301be2f9c003924703f61c0c05a8c412a7e1c3c1c68c4f078e0974447803d239509760019247016a07ec62783c704ba0f2630885a884bb000c923953f071a2f4405a81fb189e09741e3931317722e7c1fb834f09fa3c0c1708267040a0cc41e4896a89fb2ee4923838d17a2261c511939f0ebe15421e4ca2318ea4e7a1e3c0b5019e327a12ec4af0dc1037e06f9545000e037c33a8703057a097217ac897152213f45c38617105a2dda15ed5bf100a2cac5b789af16f206d444b87c714a208dc40f96cb1a660d3c5b58ff71f2e2a445ba82bd1b4e445c06c85c50caa24c451b8a3911ce23b4229844f1d5e0f1c1e48841036a3b9c35385230a9617bc3418586857b225c4c48a3308a6113c203885f0ab60af41e3807b12c20bd212ec0b501be56fc0038805165619d45b7870300063d0c5c0825d08ba06cc40f96cb069e2dac7fb82c116ea15747f095f103f2171406c83332052369c5b88a330e1e217c5be8a2715a915765c095bf0e063f0c61085a900922dc43878b7d10c614f46ea82251f8114f62e291d120e10b060018b0f1b4e28cc53d885f16ee20c456a425d900a02d4381853d170e2e04adf881f2d9615745b884ad0b4e449412e82c08abb20145bc882d16ee185c5958b6f22aa278c476882f2669153eadf8b2b036a2dd408792f70d4e2dac4ed91bb12422dc48c985b50b3e2df229ec857200113b65bc8b751702043c2c18d591242276c5198165149e2ddc418866489d356fc1cc8ed100921dcc89793d12b3912e605a83910cca3bfca09448397b21ca4605445599c258145a58b7916ea2cac5b590c125ce043c0718d5916fa271c3d389730f9510a659f8c171732185c97b43cd924228cc9bb436986d22f72175cbbf0e522f3a11ec0b50db21b6c25381f51e6616843e48a4481bf1c0c4c080df08ba06cc4d780b50e06349440f834f103221dc003880500060bac16384af094e22941cb827108a20f3411e8b51169a100c2148ad50f1e3ed415882a5040a0c8c97080828853109c05a423d816a1c0c40f827108a2229422e81b3135e34941a7881910ee000c3949167179e2e742098013047a2b54213cfa7282508f65ce944f1f6a28e411e88ed1e05104e20980b4879b02d45998b5317ca2e345df82f108060f34209d313019e020ca09806f15aa338c9fe43cd977e004c7818989049a369c6798bd881bf1c0c40f834f103221dc00388050022037c16388a5072e0e44467832906fa0f341fcc82b17c50f3641687290b062d445948b59169a06d42f786170d5a278c476882f197a004a1bec82d10ee2d0c60d8bcf173a444497b8c0b105e004c43583f7197a1714723898886532f745ad87291851037e0038011100a037c04d832917ba2d6c1b4c71718490ca605a8007100a004417584a701be1c0c40c8877118634cc452881f072e026c05a8f97069e14fc06785a922ee452c0b881f5016203641b38a3306524fd46a08c1686531c0c40f834f114a0e5c1b38a33103221dc19489711bba0d5c1b4925112622d421b4c71704222f6c0658bbe86531c0c452881f069e206443b8329068620cc4a093ec86cf24746d3832d06860d5e5968b8d17163dc45a64343866a445cadb432da7ea0ccc5cc43298026220cad0857d0e2e2e6206fc0b50e0634cc7cb881911860bac25384af103e2d2c5bc8b7116de1c5c5be80c101865a3c37d8f2b01be01bc102834f016a16a431d817116ee032c5b5822d01d9032e4778dad19bd030640c88c316de2dc45bc8b4b016a34cc7cb84a7095e207c1a7887700623e3c03387930f5a03040ea81f30f4e01bc19580cb151e2baa060c0b3016a03049bf8b2b036a17bc02181231232340c42e86550b8a043a175c703103e206417582f716962dc4656871716f90bde05a8acb09d90bae38180b50dba0b1c18c85aa858f2d2c5b88729170100463818980800f1c0c0018c55000e310c00882c716ce1c5c3888c51016a2fa42569558858f1c0c6218011016a56fcb65867503ce3144387920517d10b062a7882d0ca1097625685450a7a09747e241e7903223040f342b5905e004a149d3ad267d098e090959c802349fc61c87050e16509c1648b66800f000c62a800724fe1c0c89788a5103e38ac1cb8391284e32d40f340078006315438180070022)))) (q (q (q (ReplayFast.packedGroup 6 0xbca383c7490c9235443834393819a19144298392862b160c18a46e58f2a2a0a346c68d1bf11b8610880ca830702d47e181830eaa1b6236bc06d2a751b3e7bd86cb90122dba362cbdf1792227c8628e3902a51aee6bd927e8d6302d40fe86d508810e4e1c9921a8d53020c2d4428980da209414443b5876a02d234ac1b328ee004c34a8801168e2fa493d85dd24791a5659e8b5d172e2f7c92e93b48d172cec598889f27b909ae1358b94847320045ef8bc916ba2cf405a842d0471199e933845d25b9197605a8c2d26424efc50489511cba1b2c8a8454ba84e21dc05a8801167a2d745e4803d1b7210b45ef823998464efc2c18a09131a397441f966c807b20045cb8b3d28ee148c22e803c80e351dc61c8b4717422f4c5b3807108ba06cc03a8a5c80e32d1c5d080e317a6307c5448007185a01c495693af0bb21cf430c8de3137e271c2ba854b13ce248c4b985070b820cd44788491047223f4367461b872e0e4489788a5060a079a291c801167a148c5ae441590021052305c8cf29e64a1a2ffc8050291167e2cf80b48bef02340449616818749fc05280c28bbf02d4909804b0d3a201430b8e5716e22dbc0878b750baa225c2da85b9096e03646a487930f5606cc42e8a3711ce1a9c0d481b51656030409842bd857a079a2ebd5bf100a19d468a45bd89aa2d9a2cfd2130f4d165632d859383664b6c42e4589970220245524587958a2cf22bec81901a2207c45c839e8ad717645a0455d8222302a235c58323ee33fa215cb371786348c5ec43e3a61230a45ee964f16762f1c5ad80431b5d09ae5cb8b8b173a2cb45a68d69217e2e320b0cb23066229245988b391652081410690c505e21bec1de879311ea1f920a4c57d16dd04b647985fe802312bc1f14007800600447938006802300440038703016a04b428d8829104a208c8d4412d8022001c38180b5025a05247d08fc3109e1c1a0a4c007002204b40b080b52b7e034438196110752052421581b304a6161c009855d0eea04d44138e151e1228cc51c8da711da546c13596cb194a17542b5426b816a001c3819611085606cc2c38013002204b40b095bf04a605241d4855d0eea04d470a8a3911da546c51b88e7146224bc51989211b4e03444138f09009211ac2c4838904d6131a2aec55d016a001c3818011025a212436d86d903f207bc25784a700de03142d445898e1e015460545879052001a2becb6b0b7a2dd22b5cb3b18062e5407196dc8abb1c0c40c446b9e12094c0d9801307aa32943549305201a0ca4a8d929d02aa17e4870442b9046001a194cb81270a39c20a4c161016a56fc06887032c220ea45988bc7179e2f0c2d98bbf0bde1c3c5e58149104606ca0a4d5bf16624a6c4e58e311716038c6ac89c7124225cc51983351a5e2172096c0070e06490405a80070e0658441d48011025a011c6f982c702920baa020c01307fa28fc02041498752209409a8ebb016a58448f788190366094c41488471092004c36d85a903ba02cc70a83bb02910bae1758b50825b001c3819611075200448ad80bf103e47bc1a781b304a610ac2d8812d2a1a0ca441286610f4e04d49f68205146a38a44f28db10ad62d42096c0b5075212b40968df28857001c008855d016a1c0cb0883a908d610ac05f8b5107ca15ae3948bbe8abb1c0c05a91ef03660ea405f915b058e0324358446b817e1c0c8ad8b4d0e520f945c6442b800e1c0cb0891ef04a606cc40f834f075202fc201842b09ca1ca4a868b57104a209c431813524a23ed471b820501b23f4476f85c48857001c1d48703016a58440088f2f07cb0f946f94011800e000c0088b8308d610aa2a8c829002511ae05a87032c220ea44048b8116f21c6c38e8b71169646ec9c080d123de39dc5b58b2b186e06cc5488b6e81bf03349754011800e004400380031e4d004641c8703016a0ea44149611010a004c008881901a2207c48a88771142268478088a5069e06cc6dc83fd11c2093401d8aa5184615ac5ae403b80761c74557403b96c61c2c61f4011802220a40098703010a58441d491ef103e344c45281b3072e3c0406f803b1c824f7206fcb570e3a302a01dc03b185204442ec8a1c80771c7471d8a911699004638180852c2220e45528c0523de207c68988a518760e5c7208ac5172d001e381800700224c5c93f8d13007500f643b80df119e20b456d403b900200ec5cb931724fe2d7401e8391072e2cf42358c3513423d0c3888c311b7251dc291882d08ba2b6c06f4523a8ee3d0c4008c3517922e5c98b8c3b161e369c4c48a331526503c009883511d511ae400927f262e00f41cb8b3d07222f241a78b5d00762e5c38183051862266c10890bb2362308c61d8cdf1b4e4afc4c4883325a90c164008397167a0e445e4912d16ba2e5c97f8cb51846225c06f8c05103222a461d830518f2330432a81a51e0a4b149668696860b20041c88397167a4bfc65a8bc91846225c40c88a9187606d45ef85ef060a3054827861a860b20c494b40df98462f2456292f7036620b460a403d8e06207a01dd31724fe1c0c4524011800e1c0c06f9247007a02a400380df248e00f4381800316ca00445f387290e2e313c62080b514d655bc03780cf05ee129c2918f8f03ea00ec56896170f5a0234b4791cd1cea1fb4182846b2291148e05a8a6b2ade01bc06786d722ee) (ReplayFast.packedGroup 6 0x5fc17980b5000e0a0c09a830d284a4f745e78be506fe361c0d38e9f036a010c2f78d4d119e0364059811b187e21ac48f897f0b850a0e0bf897d01f220ac41988310366233c6748d872812196c141430d92fa493c09a80f912fa05fc03182f30cce02d41bf8d871a9a073c467828f10d656ec2e184b706190bceb6585bd1b0e1f54467406382fe25f407c96cb05e6361c467882b16c205fc4be82f31b0e233c4158c27016a0bcc6c3817f12fa233c43585c3096e20ac09a837f01f2169c45286d11a9a16a468680830cce001c18693dd179e2f940da8371008617bc031430d96822f8c0038583008617bc0c290a517950bce05a85a7092216a4059817f12fa03e4b6580070b7a509475d95eb05e6171406c940b0b06569c02185ef1efd0bce4be817f2bd602d407c96cb284a16f42d38667000e1954179882b10d604d440c86d1252a2f345f48b47030b17bc0c242f392fa05fc05a80f90b4e06cc4678ce91032510414182dd9066493a141c97d281205fcaf580f92d9616f433392cb05e628dc40286171d5905fe4be80b501f25b2c284845d135e03dc6cb8b0b0366199c4c085a90b4e343470e84af270e1afc32a867d0cee003c30f8013106e21cc0bf82d905aa0b7471a90b90eb905fea1285bd001e001c05a849700d20314186822905060b7c0ed92cb03ba28cc1e5817f100a58c45b78d7f16e105fe0bf8b4690e70dfc04188731fdd187e007842105020dfc7f780828503003c2108fed092e03140bc8281076d125e24b90710c3e13824c0c0f912fa1adc05a89af1b2e117407b8fe10c821abc317863d0b8a260441b924f13230dfc0fe9136930302d4b65877913020dfc01a49818ef220cc05a907107da16ac25380d503e60c2a35bc0b51616365c4d780f708ba33a46c38819103a1adcb6395f91fc2129c36a907b137a0cfc9fe81db04fe20da4bec0b5075233dc4be863f116e2c2c35b497d904606cc41480130752209409a8cf701f25b2c94c891b16c2248e5e680071d6e0bc451a8e290fba3d64613491b8752190a07cc0b501f220e41d488251052208c0688cf7085a04d400981b300964a64277850d06fe361c425831d03ba311c486c01317c6243459d8bc7203a2d6a486cb610da62f32286c851281a58f436586d30b1103e605a927f06fe22946c381a702022434a13802d12362fa407c94bf0ea61434435886d22f62c6c97a450d816a361c43b85090366233c0438d7507ea11647429337235612dc8fd808281f3312c05a800724fe069c07c8b471872361c43b94272d7200dc32e8bd3272230b42f793210b6220cc4188013183e54642868a33146e268c4738f91205e3de2286c1b3006e1b8c2f7942724fe0dfc003859320a6438c430855710f200141fa897d133a422c7f3822d12b653144ee84811ed2143248dd27f016a24340169427034e03e46c38877000e200459e8bdf184617bc2c189112d7200dc11c8043272206cc61988331062004c60a904f02ca276c4ec89dd13ae268c4bb8e291a060a647c88ffd1fb6343c87185252b792446400942710ee52fc8ec82f590022f7c0d982f5106230ca486c0b524fe069c06c8d87114a1cd44858e53059222a401b804b036613bc1798801167a2f7c6118bc9008617bc1b885c1123a262457788911865069e2e28cb91ae2171c0d38d8a85e702d45a38be9185a2f4c9d780430bde0dc4a6089191a06312c41988310026057460f42979b3e38a40a2829705e6442a485c8c11b0d240e43e86611252433c6c648f79252531c1ea8835172523c65a38c4317d2303c95691288a9f201430b854f16dd23be06a8a5291c7020c7798e1e91c35b3c83d48db8e8a260244cc9e311da32f44488b60911f1504832808e904316a42d380b328ca41ea17ac8011846413c56d8ac0821f20145b78b2b16ea043c17a45878b0e1cfc4d789810092098c5948b6716be2d445ab8b5b16a6225c54881b50bb206cca63882d16b1161e193927f28ee00dc410957903664a1c400858691070b8c41e8853231e52fc59e89e928ed214e3068b7c907b230c05a82e3107920fe05a8b4717a6310c17188c317d243c4607883d9ca651b440c927f095e129c9984813979a084400381351b6a27d44b9835f066a038c06c880513e6239c41f883d16fe302486b85c51026309c32a8f7917c520fe00381351b6a367c501880516fe435c409945283a307440f448139be602d2408c327042244d459f8a91180d203e93f839f1c911ffe4e881b28fef4fcc62147f596de2a0c5ba47f3990e1fbe1cb859689530e5c40f84a909fe318a3f6c80b0fce202454c47eb901230c23f1c6550b8649da365c6cb17911f4e009934107fa1b2a0dfc1bf19711f2e2f7842a8aa7176474a42bf967e30941d48a371472239c47691ad16be03446d48c0724f217642634057800e28cc5188d9f125e1ba437383ad075e154c24382bf03a6050c0a0887912fa235c02b850c8f932aac21847bf97b6195c5ee47b1987e2e745b18c8f294d1ebe6239299002606cc09a87af191a28d442e885f1d6e2b8c32d8bc68f5f06cc94c9281002604d437386e9096e08142e185c70caa06949dc86971466168c6d3908b29491eb62cc8c26837f422c73181a3037d1e8eb5e89068efb42bc6044775a726300a3a1c6972d991cc606883a913d637cc1f280468e2727945ce42f38572)) (q (ReplayFast.packedGroup 6 0x16c4003843721ae0e446ab8d4d103e3a7c05982ab00860bdc1968c2d22ae310c99085ef042242946e390f685ef010c07c80b51d3e02cc40f8d4d06be027403180310a1230a461f85ef042243dc06c85c520f6171c2b682f7188e022441994470f861b7a196c32d002620cc4098c3c865b0d7c1d2840905ea19943ca8f8310624a3c2f793d30cb605946ec937485eb1024021835f000e3ed463d92a9042208345198f570bde369c4d190e705323f9c65d880685570d7c04e804900c62fa45f28f3b102608443ca88331f6a0a26204801281f3013c04e8063006202d407c842d096e0a2440e8877055606cc17a8631006e552caeb923f26fa509c00382f9062b0d7c02185ef09e6267c4d18d0318fe280c186801310662b7c09a87d6861b3b747bb8f3685f3509c990858326c90bd615581b3016a0a2440e88770062027407c84b700c610b40278007119e26e4412882910920c7409a8e8b0b4e07745198491134624349ee8b6318522f942f78ff8855702d4144881d10ee0aac031842d009e027401880071046055c01b94270a960bd2144c0b500c610b4027809d000e0e441448823006e509c333823905eb2fa461c8b470cba2f4a144c391016a018c216804f013a00c400392990512509c11c823a851302d4031842d104a309c003803100c6027402780b5085a0d3c1c881b32532209409a882900260f547458a351c520bd41028a3711ce28cc6d3882701f20aac26e84db0e263cdc06c85c50caa1a5c0448fd105f20c6404181db051212cc2d386111fc64f745f285ef18d90bd67da871307c50aae018809d01f212dc05a8063085a013c0038753103e0d3c1c8811b104a209c41488230f5d013e04e8063006202d400380d10556551489783951a2603e421694bf103a12dc43b82f92b06169c308804f105620bc0ab8adf026a004c37389ed13e6288c4738e6110024e7c5e4404f816a027401882ab225e551407c8d1305f2560c2d38611072a207443b80d1297e018c2169427061e06cc0278ec52bae4df417a8087158218dca8c42f785ee15b481642f9816a16a444785aa85ef02d4270836f296a169c2e2886b1bdd0aae05a80d1013a0124031803124fe1d1c33a82f708ba27dc234893f05f220dcab88d7703f2570c15282ab04ce129c112907b11c214c491d83b6844b218c110822520b2003c6e785c485f31d1c23490ad21721de43ac931b0442485217bc063016a034493f86750cce1d1c40c940b013a569ca128031000e57ac80085ef0b0620b4415882f10d6502409a85c3096e13ac4c589dd0bae0c545e9409d80c602d407b809d01a256fc15ed06924fd027603180bf01ee00c405a8f55013a49fc428940d2c7a20944148823262a04d400981b303921b4c365409d816a00c47aa806301ee001c04e931521120e6c0d992db1a9a0a0e16e82498b7a004ca148b6b1f7a3f4c5be409d816a00c47aa806301ee02744128829104604d400983d50366072442f8a331b4e52940bbcce90e5e04c642480a5a5a616a204ec0a50ffe02744179256814b02d4284816f19d2233c4348051139239cc71a409d970a0274417932280c700c405a83a900c656bc0258f5524fe16f44d7873f23fa57ac40f932f03660d3c1248ba117a6029462186e124725022052c0b5075249fc39f932f135e56bc0798959014a5b942d4813102ee3f22124c063075202d401895af1eaa49fc39f881f069e47f40d98819265e26bcaf585bd009614244028b6b16de05fc0b78cad01e6256406096e50fd217347e4417f96fa1b84aa0940880c70ea4018883d00c60b243a682bd24fd018e1d4883d00624c24031927f01f212dc08d90410e6a186a08dc0372a96001ca5f82110dd627d44b98331023620bc41992972791046ea85880105f103e605a85c7011e418c2e1406380620ea441e9309016a26bc39f91fd15d6094c0d9880f0a7e0bdc06792370922129c83d88e10b521d0c06c81030c2245dc2a480a303ba018c5a68b5b16a249441b38a331261018e984806700c62e345ee8bdb177e1b845f0406796622cec5968b3f0dc22ce2031d309000e010c0318b95255245ba031c0432612001c1b385ef13b633e4031891f1232346c4ad8c7f048a3fe419684870ba60d0c52a4063a6120d5c2e08f3d22dd00c607c96cb009625f40bf811b00c63f3c39f91fd04a6229440f85bd1d7657aca0595a7008617bc1418491006241ec06c80670b825a62033c04323fa06cc39f8007123e246468d895b1a063fe427a84b70aea170c32a885d0f26274c3f886db05c207741244031816a1cfc40f8283094e12bc45296cb15a22564080832b151e326c2e28e0d0dee0684058803100cd0a0e05a873f10322294b658cad1ded046e05a84ef1e2a0e2c231406382fe25f405a80f92d96001c0319391070a06cc55e8d4d103e046c14185bd2816569cb63849128825024179858328490bce2f78f91133e256c68189dd02ca192a141c0b5070a207c28481a71d3e033c08081c7015612bc2d385450dbe07d418d80d51e5a135c8fa800f21160b3423d411b816a0e1440f8d4d27222af40d996cb17ba57ac6148b5b1f06145c0d38e9f019e28cc08081c70156217c03684af07ea169c845854523821b7c18d847a80c705fc4be80f900c61844179811b17ba57ac61488a51b0e145c46789db10563f8a08dc0f912fa) (ReplayFast.packedGroup 6 0x4365e186e1181220c460040f9806202740278063100203e42b8866102c25514086930901360494b118587102231844e34161958a575a086c0072a8a4c240868b2916624f74155840312862d0459f8a33147220cc418872f1b4e23b40b08012821b175433083cd1ab103e659d8c0315925394609409d900200c402780630722027407c9545021a2cec5ee8c0316b6038c2ee835f21e2309439795030972168403b84b7182610bc41a8288821b55144008031021a2cdc5ec8c0b16ae17bc2c1817f13b628cc0b28c01106220d409a8c7b002505fe0218007016a16744d18f9105320096242852513560092086c3910cc2043451989211a9a04962a98e950baa2cca086ca4f11fe224492640f99002509caeb947726fa49745ef85830bba506c49089db146605945278c151062493204ec391061e39348c79041110600da031c85700c6200443e887f013a4b6c129918f1845027643b90d71032406c333406390ee018c86b881917a6199c39a874d1605018e43b885725b630b41298e6b111633845b38735107d013e93f804f00c621dc674406380c6569c93f804f0e5e502c42b8031013a2e1460785dd024a26bc2328d25021a0e7a04ec0632b4e49fc027872f281600c44028b750bba0274af584ed021e393422a409d90ae26bc6928ff705822dba031d27f009e1cbc42b80310a1202d4adf932f103e33a43d3834f10ee08149d484a7013a20145ba8ff716de3ed419887931b4e352451991cd25da250c53d95f72bd6018ca04409da4fe02d4027872f2b7e00c43d393a9094e08149978ce910ee207c1a788570a124f246078bd31f6a0cc43c98da71a9228cc8e692ed12864664afb8c2d00c720d49a1404fa81649fc42b803100c626bc39f95eb009e56fc997881f0b7a094c1a7809d100a4f242458c42813b05fc5b7404fa4fe26bcaf5940b0062569c027924f0bde16f44188e4d28124a1c129854e80c7502c93f88570062509403195bf2b4e0b740098409013a2e1443d9290813b20141aa8c432c66303a031c8570062001c2de87ff009e41bc96d8282809f214c4029325188500c600380b50062018c04e804f01f207ac2de94252b4e502c86095a3046a5b1c83d849101b20b7400982f5068606cc77c8f3710f64a8c64743439056493a17ad5a30b7a010ca128007049206cc22e882b2bd604d42f7858309ea267c6548db52cd108d6ad185bd2b4e010c860927f284a001c3978d4d19d2218c1cf88771936349445684b72bd606cc2f7858309e6267c6818c7f061a004c41a8833281204d42ca41eb81f2027401880b5104a15f4afe8823036603e404e8063006202d4b63907b11c2400c8258dcb016a00c404e80f90afa013c03187532d8e41ec47090030b52212487d884d209642c44148823104e1d0c21a847b05c2207406c81b3002620940038c4703d60d3c11a9347140508d609a8f590fb907ae05a8031013a03e4b63907b11c2400c825804f00c615f43a98823036620a40098825026a16c45ca8b3b17ba0bd45ad40f9813a00c405a80f903d6209441488231482146c33c85a923521cbc17b41eb80c607ac43b8d570ccd07ae027809d00c600c4003823503661174415882f02ae04d400981eb184e1ec41a1837d074a532438943a5a9be280a1bec007016a2cfc5af8be11796431cb464343800e0cb44b794a4865b38a46468f4a83d700c404e804f046a06cc0ab9309105e004c031882b08ba20b407c800719d221a44358e350b8a081406c83e3065a0cd46d3898903d60df462841eb865a4c240f58ee525b22d1a196d309165a2e747728b8a846b03e4364830f009e02740318031016a001c2848235165a2e845c68b4d173a010c1968fa721ae35dc9848b8b051601b40fe938706862e640b7872f10c609c4a0995c30ebe413409a814d0b4a020c996801286872e2c5ce8a55000e1e540af8e8b10be20cc9f7415f85e228cc51a8a390796367c71488ed22a240cc69c909303d2149c0af432d973a2cb442b80b5000e2e542c185ef090e2e643ca90a5096e171c2e18655034a2b0480183c8846b215c07c804f013a018c0188235065a121c5ad8b6316a62ca442b80b516be0d0c1c8881f074a169c1478611232a4944560434396a62d8c5ad858316522d9c05a88cf16a2206444c83a52412045a196c063009e08d45b18b5310ae03e404e8031016a3e9c86b8d7726120cb45a8806d08064e1c209834316be205c742836719e108d607c804f013a018c018823527ba138c86b93091662100c209856f167d104e05a8fa71aee07f40368857000614240b7872f2826104c8e144e390ae0aac59f84879a9a335c67442aba7ba215c00387951b6a323451a8c7b0b26004c41a924a846b215c07c809d00c600c405a82ab065a08d44678ce910320e9456585a70b560c6436f85450ca220d43038008874b02d4a2086d520f6238480185a922ee5ad211ac0f900c602d42848fa71aee01b40fe9387074a05bc397886304e2504cae1823520990e9603180b501f23e9c6bb806d270e07f4018809d10ae0aac196835f009e001c1a1881706ce171483d86552cca1b7c6238bcd287e04d43af84e286cf215c06c89450caa53c21a1c0b51f4e35dc13894132b860bdc826432d816a353440e8e9f119e033c6bb828f05ef4aac83d42ab86be215c07c804f013a01240318031016a))) (q (q (ReplayFast.packedGroup 6 0xea405a8d97116e18fc825881d0b4e0e243a984cd0da2458a0afc10d013a01841d488251052209c031804f10ae00c40038f0916fe33dc08ac809002604d442b8253277228cc51c8d9f11da1dd45e68c330e8e0102086c09d00c220a400983a9104a04d44138063009e215c01880072c22339c7848b7f04a64ee45198a371472367c47388ed0eea2f34a8d8c470efa28fc49585f91671027602796b9009e01844128827105202740098063021a2ca44288b4b16b62d6439792c119ce2d42086c04f00c22094414809d00260ea409a885727f61cbc673891b04a6248a04ec6e300260ea409a88391b2e22dcb0896b919d21b3c2c4885116fe3adc7a2901480c3018c0278031000e142405a95a7281649fc04e872f2c2616f43d382052752124403087931a9212dc976808b2bee04544028b750bba3fe44cf88e90b6a37f43309409021a57aa08ac857000e142405a8c0f0bba3fe44cf88e90b6a43d493d810d906a18bc9784061892249fc39796130b7a569c003810d181e2e142ee80611b2e26bc5e98c510cce17c44c58a35202a2174009883500e9018660785dd10ae49ec08a8fcf264201842c9411586d6010c42b93af04a62174519891d0796269c1888244821b124493f872f2c2616f4ad38007100a2dd42ee810d2bd6293c5198a39134624844768f910b0650947e785df16de502457b92cc821b569c2ee927f0e5e584c2de80431b2e26bc5b78ebb0cce2e044c18a351d6e430c00988352811027693f940b00c6569c02788570062001c04e810d10ee564c2de8115100a21fc9588d9716dd045642b80b5181e310c2ee9129043601d4a39927a821b0274a0580632b4e215c01880070a1202d40868c0f18861fdc89494090caa49ec830862f1fda183a086c09d24fe502c03195a70062001c28480b5100a2dd45be8c711b4244a4af594090caa26bc41a84cd15b1027693f940b00c6569c02788570062142408688051f7a2dfc4d7883125620274a04410d8f2649fc42b915718961dbc52b96cb02c502763c9927f100a2dd47de8b7f0bba26bc3b78a571f9e1d74af5854f152d018e02788570062001c791915b10ee018ca05927f0e7e1cbc04e8831281204347de880522ad04363fb8805234236845be409d809e456c031927f0e5e1cfca058f2310ee0e2c0188007026a433494a87f72811018e0278f2310ee215c01883a9104a209c4148cf7116e02fc09a8f090026217451c88ed021a2dfc5e6901516c1013e42b8031016a018c04e804f075220944138135262a4a640af81151519057e7aa812ba29a0e4c48341159466369c0278063262a20a40098825022a529435d817701690456031804f021b2094adf93fa809f027403180b5009e03e68348f54813b018c05a8085013a013e02795a2813b1e1c7aa4085816a0ea431f88b72096169c40e812b245a417a031c031000e02d404e80851722300c0318827106220d4a1b9477009e05fc00994412a8a26bc86b827116ae302c5e1875f0299018e0188085221200c404280f9016a02746018b9128ee013c4d780631f4e435c6058a8d02fe1e54a09872f180d03e605a809d006202146018bd917222cdc0038a3314720f2c6d389a311da44246079477009e20044029545135e018c7d390d716ae4c246058d771786010c17890e70516100c8a88453222e466c66f81e9022a083449b82990f31021604e8031021a057c11a80f9075220944148085026a004c5ee8bdb081222dc334881d10ce0d3c51982839b4e2c8a07cc23502be043442b8031009e018c07c90d7051228cc546817f10660f54141880123310a260718da712422c3c5df919717890a0e86b80e310ae20dc14188eb10de17745ef4283816a435c7d388572a8a26bca0993090e5e2514556894c81f3043404e80f8846b057c086809d0062209c4188835009e018c11a80f981f230b211ac01321ae05fc7458a331b4e2c8c1a79309103e1d1c963417f826a26bc95f415f821a027401880b516662cec042804f2bae3e9c86b9545135e35dc5988b2926124f740af88311681057e2018031000e02d459c8a9d2c862cfc102872f2cc23cca042c825168220a400983a9104a04d441380030bba0214707817f0cd2024a042c829002610241d48825026a209c05a808502be412c05981eb116e43ec36541eb8bba038c42b8d21069e0e6459189711bba241408f8d5900861e020afc85716f23c2497e40859052004c1d48825026a209c003815f21ae22e41688391116a021412d8e6682bf17745e2815f0cd244a45e5417f961e36b475b415f978a19a489780eb16a1043604e8031171a2e544e280b5165a17745d0954b2b4655144d78fa721ae2d345ce8d770cce2e2c984828b021a2e6439785f1282628d409a8a8d106a3a2a086cb8b100a200452a80070f2a057c54688311735027642b809d021a2cb45c685d9138a2e84aa595a310fa05fc5ce918f01362e2c5cc81b511ed05feaa28b4d0cc202d4b318b9917361cbc4199413002646449628b8a821b0434797810d013a1a7407c8be8821b0274330869d00621754086804f00c603e45a38d59124228cc47f93ad002504362ea8661075220944148135002610242678866813b00c45c8809d2212013a04ec031234600c45ec8b91166e1a7405a8839013a51dc5e195451a0e100c5ab810d180e026c60587cd2359) (ReplayFast.packedGroup 6 0x44e05a803126f601c43a594270e7252fc93f804f02ae06cc3ca83911dfe435c6ab8da9000e3b5c2c98a331b3e1ba43738205096e119c88a929f008e044c32f8650822732e484581a3016a34f42d392f303e2063a088c0b5106e1e24004860726d9013e01880710e9602d49bd927f1b52001c088882d08ba20ac41781350026044c1bf804f229a42ac36b908682272b7c0af9426809f0444417882b022600c405a937b24fe36a440e886d02c234f4843831d229e422c0278c4a82c302d4018937b00e21d2c088882b15be04d422e882d0cce1ce4a5f927f1b52001c36b85a70b52127c04181f1063a0ee415181db040a1ba44fa8d9f11da280cb3688012ca90446089803100e21d2c33380b526f6509c39c94bf24fe36a401b8007036658bc08d95d706e215bcaa5837f0f520cdc0368111040a06fa08dc0b52156241c0668397137223648e54113816a00c49bd927f0236044caeb83971f6e27ea08dc03100e21d2c05a937b284e49fc6d48007105620bc346813515be004c08d815faa96312c40088948237361c0d382db10d63a8c8454113806201c43a58667016a4deca138739297e49fc6d48037000e14240d9962f06e215bcaa5837f034e1ea40808337204a003c0368111040a422c98f842105aa4e7441b85cf0eb904463ca86e913ea32342128a350d8238540ee9137002501c601880b526f649fc6d48819114a207c1a78397225a0e4403891dd023612dc2e385c30a0a3c1443581a52be61a5c80186070b5101c605a803126f649fc40f8391225a0e5c1a7881910ee22946d4804f03ce509c91c8070809f51dcaa58801007a42ec8d88161036500c602781b3104600c41a140f98732255a031c89308d501865c68b3317b22f74a7a8bbe8063013c0d9882f1056208c22e882d006202d40ab806101f2018c08891fd0cce58b4604818d26e2013c0d9845d1056309c02781b302ae02d422e882300c203e44168031105e20ac031811123fa199cb16818d0026044cb1183c1122d044e2ea804f0366208c018882f016a117403080f902ae20b44158063022247f4b168667026a001c3978ce9047a21a43af86f919fe12dc5698a0282234df4a3b923f0baa10542614063816a03e41649545225e04d4333962d297e4df4a3b923f15be2202030c04f036620ac411845d105a00c400380b506fe361c4548869026a01846af82511d9a23c448895d680c30dfc02781b31b0e21b41a380d92116081441588a9026a21dc4528157105e004c411845d105a00c400380b500964274030872f1d3e23c406788e3039a07d468583f10562018c5308b3317b22f743df8be116a62efc5ed89550bb206d427b4063800e018c59b8c0317862d5c0c28c0a80c7001c03185d50222299c1be4111822248ca031cb3b184a17745334061800e14243a9937d28ee509c91f803715be575c11686f50b0617549c494c5091e280c2488fb8809f00c428480b510ae013c030837f00c63554b5c815f0e5e044c4128827105204d407a8ba9154e02cc0418e630dea123c251881d19ee427c43b88b71a163c240ee885d121a28cc61493dd17ca302c5b18bcf123a1754688411380c6057c397804f2d72012c0308d5506fe00c428480b5247e044c6cb881d02c62ea455380831cc61bd424785a5094605dc0bf83471c3e328c2f5417f809e01841bf80b50062018cb5c804b02be1cbc91f81131b2e20740b18ba9154e05dc04185091cc61bd424784a30b4a08bc6aa8667006e509ca3b8857000e189441a8833026a312c56f8801182a2a0c5e441779c3a06640cb834682c746fc8a641138e5e51dc1bf8857016a4df433081131e463c3c84e846d1be9044e397947726fa17546aa82f925b65ae401b837f000e142405a8ba92bae2a9c02180831cc6081437a848f0922128c7c8881d133e26a44ad88cf11d210944ee92a10b721aac0ee81130489057e02788a500c1018e027806100c6229204ec6550c1e3c22031c04f00c20dfc018800700c602740af873f28ee4df4a5f8661247e1a7c2ea89211b1a28cc102908b07ea218443b881c82bf02740318031000e057c418813520ea312a0afc09d10ae018c96d8061009e00c400380b50b3a057c36487ef2a8a4f9c20f81630aae3e1486a802502ee2f943ca8be082ef02d43f7885725b605dc2f782f3251e160c4818c0a82ef2cdc9ee9663167d058e42b8031013a018c96d80b500c2001c0af87ef27ce3c242c98a33146e367c473877521aa185c0b18c0717c23d5c2ea8e6882c728cc6cf804f00c20dfc01880070dd208148458cb91cc60e741fa937f0b920ee41d980570025057e42b92db28ee4df4a1394bf247e4fdc3ca8c70813b018c02780610062365c4858667021a0274a1394bf0f2a057a04ec061016a1fbcaa2809c82bf215c00380b528ee1d4ca5f923f27ee3b643c391292b89043641890b2813b02d40308fa7009e242c6cb806306fe215c01885090ea637ac74f8d7700da26440fe828f106e342c89884a7039e0a8c041875d1de22aaca0385650f92381c9214063809e01841bf8d1d00c2013c05a806304a21f6a031c03110ae209c784882900260ea44128135009e01841bf8007016a018c12993b91466367c5e68c4707fa0afc37482051972398c1ce937f21421722031c3a906fe11f445c82d104b61ad2030c04f00c6018404e810d02be)) (q (ReplayFast.packedGroup 6 0x24c43b879502aa2d641788cd50e2231f45c98bdb016a017c23f415582aa5b2c5c941619b3e54ba0aac119116e30046098a912b7e2ce208cc80d02322f140c181b3031e0c9c20181c719d2305c0b08093037e22243ca8df11d4a217c0aa8d7d16ed05860b08183036604645e28c1f10fe33a460b818f038e2ce41ad84030f2a217c5198da719122d647529408838f071c6748c16838f54a408c81830366063c0df8c1f100a241c5bb41bf8dc62f145ac8359101a024c444811b0aa1063e0c78199a41e307a0c7cb931b0e5aaa08cc119030720ac60c41198232058621d8c1a8233355c78a818316ee1dcc3e3816103662d646cb8b9306a603f400981190235060e0c18cf51725060e3b987c71826483c60f8b7716b22ce41b58161182e1c441088fa121aa2f6c05a88191da641ec2c185ef0922532a0b0c72f1a8a483ca04411b88124f4a08cd05127d103f64198c18818f58ac34f4081811a02243494071a5c6031c31a405b84e653541d48c3e80af5afc36d40318f2a5222003c72d0a69000e05a8003000e00c45428c49104a20ac419883118aa4a2c98b8c5717723074400880502362d140388bd11ed60ff41e080811346015c16180fd202228c4511892f075e0eb409e85f9273e1d7c29382911c465a7c363805b17ce2d9449d81d11afd03f66248831183a20ac62b859d0caa15543348025181a331463c8a2717ce170c54f8b6480af000c0188c4910662ee44158c5700e22f441fe88251ed620c460e93172516142405a8c4102322e7c02b815d1c2a404453d8c2b0f2a19546068c4f161633147d38d770b861dbc710922903fa5994151827f06de135ca2e4057800600c462488331772209462a807117a20f044158c5707fa20c460e93170a1228c402b892f0f261e541d68c4f04de03f208cc119000600c462488331772209462a807117a20f044158c5707fa3dac08d8b4510623074542835b19e639b4ad090e7181a085c06c80db198a40445188a3900ae24bc4768557075e0eb422685d110f204f4146850b0d0502060018031189220cc5dc882518aa01c45e883c11056315c1fe8f6b106230744bc80808233000c0188c4910662ee44128c5500e22f441e0882b18ae0ff47b58831183a25ac6d3892f010328cc1d785fb202101c6001803102362d146248831183a20cc5dc882b18ae209498b928b18aa001c28480b5030a2d940408c4102c22e7c204821102fe25ac4b78da7125e25dc6468a331b6a1bac3c98795096e313c3b78e2100e21d74606826f0b860eb432a8841107604620b0c08102c202d40018031189220949459317030a14241bc8eff215a02ac257863d030502060b080b5000600c4624882525164c5c04083791dfe02ac0368d768103000c0188c491056209498b80b502c2484c040888d2516046c1618185106220cc7538fa71aee504c856806d03fa59941ee83b5270e4e5c2d289e1031b419c8164161800600c405a8c49104a4a2c98b818516ca046c5a28831183a20cc5dc882b18ae315461592831e0e196c0b08b9f08123b745198a371b4e2484473873d181a0d7c0bf8333188203646608be701023de46274185a92212bc043417f86be32220b0c031000631244158c5710623074615865b104a4a0c08d883317724c5c9458509016a0de477f9413215a02ac03684af28921b7c0fa802b068a0d241fa841b1f4a21840e392290eba23243c991f1240631041dc80568057194c3ae86f30055046e00180311892209498b928b016a057c001803102363124412931702c21cb4620876f016a4a2c12e8b65019a20cc5dc882b18ae14245e88f6b07fa05fc8a691cb0d6218f42cb918b06460d3c5cf82a304221d743c98fb482ff000c0188c4910662ee44158c5717a2209408d931702c21cb405a928b04ba2d944188c1d1856057417f8c6a82c300c40018c49104a4c5c08d80b50ede3884945825d019a20aca09956f00d6472c7b388cd09f9046e0018031016a3124412928b262e09745b280cd106230744198bb91056315c62a8c4f0236504c035806923963d9c6158bd102ba28e44768a9305fe2e7a08dc0030062312441280b525164c5c08d8bd102bf0e3c2cb411b800600c4624882b104a223462780b525164c5c12e8b65106230744198bb918ae31541fe83c105e2046c615815d147223b4226834f0b2d046e0018031189220cc5dc882518aa0f044158c5707fa4a2c05a80cd262e14248a691cb0d62165c8be83230d0a0d3c1518b9f089a1d744c287932dbd044e7fe892d036d04466c885ba810300c498b928b0006315405a8a6b0e5a021c8de956f222a01bc067926522920202038c00300622d945cf8b45262e4a2c62a80b517ce43c46208a6b0e5a02041e39264809f06d41b885c123b6048a018c04f075220946238031016a4dec0278825277a2f3408880b500624dec02788251052004c41181b3277a0ea44138071023604d400388891d6e0bc451a8e290fba15d40898c190f5a2d02089c8b70c7e3e9c8474111806202d49bd804f104a20a441181b300e236a45b0407180264ef41d4813510721b2c2c48eb7146628e46d388ed022221448dd8070822340545bf4071901602d4068938114c9013e05a803126f6001c93f8da9006e01c439c874b297e509c027815721ae06cc3ca81111dae044c2c994512a95044641888350221) (ReplayFast.packedGroup 6 0x4cbc1c28391275a0c12188c8db17d24c8478992db185a314400e867516ce1ca462c872f090e35344318c9b265e0e1425b8b47060a20cc2f78835026a5464185c4eb146a2172182cc2d168e17bc5d0881f069e3c4c96d8c5116ce1ca462c80131562218c64d84b7238a0a964cf8d0318fe0c3200ecc5111b62fa47898c5917a6199c00e8c2d119e2064674874722ae2d9c3698177a75a2eea00ec6671e26316400e872f0e8e05dc9d68ee282ef00743a3872f11b603dc0bb81f324223b4a0f9cfa706fe35dc47784a7051d05de5e988db01ee2d1c00e874716ce0dc462882f10e5e310c3338f1318b205dc7d381f51aee342c036899107724cfc89f938c82ef07cc585801d0e8e2d9c78988db01ee199c5e98c5118b22e1476984af0daa4e1c15285a902ee1afc32a867d208a4fac5dd42a5803a236c07b8ed30daa1b443a395f91e263f849d683ed061620da0f9c01d11b6205c35b401d91b603dc3338bd318a23c4c62c881f10320c1400c801d16160e241bf8b67170a07cc32a86af0cfa16a41409045002507ce40f837f161603dc2e285c3067e0c4477b8c97095e15840f98fe100de38048e541f383e6597c15281da862357b437d853d23e21f040f991ca803b0c1446d80f7045617142e181030116065c8ea86bf1fc2570cb2f801d0b4a45f2115c819103e1abc33e86810236003c16b822b25c22c441cf430591b603dc40c881f00920c14357867d0d0216a468690ef001e020c9af80c509c257d44ea8497073e07e41128266860b207c2e2830507120dfcb0c80d4860b170c2e280d90cce207c1a78bd31e2631645d093c9060a39446e7937f23be16a48e582d70c7a19041888a331b4e56245c2917d04e10c4642f8c4b0f2642b43dc43059e2631648ab8d3b10bd0bf690980b485f31e2c71042f78e8a34941718ab885a70b4cb44423383aa08ca0a5cebf115211743d589671b1e47b426c814a85eb010c2e042dd820652d4a6242cd90562b7a160cb67170a4cec1b5824482f701bc8de817b063d09463978250857f13fc2d742b58aba30a2077c4ad01dd0ac61e082b485571cd47498299a082026c182410f9072043caf54291984a096c603428d96b6096c5ab427384e60a3441581b2851b215c4188f0884e7309c604825b8cc2195c0d9882d0125094641a8008847b20b4049865729d908d683f939e84370e3c19241ff9f0607fc6df421798ae2fac6228b4916d22e8c10886ee83ff1e5492941e989ae3a6a0e8c0b319b907361c380f10691071ea5e8cbc833303d47aa40e585e2198c0724191880e3d1466141838bca126c42d411b8b4e0bdc2d4409383321a6404980b482330e4476888c311721d1c0fd94e100924f44136953f05fa385c84b87911c5d03f67ed8dfb20a5024e08c8093178a22e460f8c1910665aac08c8093178a231460988c3117222b486e8c1f01fa1cbc86a88171d3e033c3f78b390366305c3a38bdb183621dc009811b172602ac0d3883700da1ddc25781010dbe169c0fa86110a6e2b0401586552116106497a411b96b20d7c08d40fd8232024c5e288b9103e0e44a0440efab861b6428380ef19321e3a077c6d90a0e140c3bb900a8127024c0c181b28193017cb65804b09de3172049c0c918361cfc07e8093183e2454b5540c981fa03245ac819101de0d945bb87ef0169064604980fd183e1e540e38c1681df024c0648b59086e046442b87c7119e073460b81911b3e03f443b80ef00be2f6c07b84471801073607e8093183e071e25896aa832328cc60c811910ee385444840fd81922d640498c1f023221dc5368b3906e203f44608c1b05e2071c60b87110f2a0734a35885f10ba074468d83cb1316280c84995d50fba401c3b386830321074659c80c916b2046421b80fd038e236c5ed80431182306c60b8795012621dc0e6885f07ea0dc40778711183e35bc102908b2d55073608c8877086e024c0648b5916720dc407e88c11836071c0778c170f2a1c441788c1f14da28cc51a8a390796367c71488ed2066575480390930ece1c8449e88050232230460d86c916ee07a41bf91511da22f6a077cb9301de4f4a0e3c0b501fa353439780c9086e071c1cf84271831071e6a68093183e0dfcb5540fd8126307c42b84370232233c07e809b2d55054639f921301363e3c54b8007106e054402b822d10c62b449138a8e82a3026c7c78a9703fe0ab41538151084636ca0a8c73f02a22b4473a40fd81262ce4a048c17086e04640498857119e1cfc60988a5172603245ac81c71b4e39bc07e41c781922d641b88093183e262457780fd81fa004a0dfc1fb0e8e0e54134826d059a115c85e8d0b2a790326b6588db2b7e01240498c1f100a2ddc897959c81270324049874703f6547460c4093823221dc21b80c910522b8c45b8c13037e30042258a3911da004c406809316b246b459c87cf17b6055436941bf819220a40098119116e203404988771be22d640df8bdb02aa1b4c60941bf816a29047e140c9823222dc609880d01262ddc0648df116b205540c78bdb02a6282c47690150aa1063e39880b482ab0ea453740c9875229bc0aa8c1718020324adf872f023222dc6098b391522584c5c940c982aa305c42b8119116e3c2460983a9101a024c43b8b5910ba28d4714815317b602d46f980c9008d055608c88b718022ddc60983a9101a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55746cb80e1185a176403b413f803a043461c813f21ae49f209fcf1318b2007409f923f021a01d4051804716ce48e461c8c5118861c148ab8c2d0c9628cc6cf8b271b6a051425b8ba1040a171c2e18cf5020249fc34b856308ce2b0c68f85c92566035209fc0a316ce3c4c91c8c4318a201d45a3801d18b213949f3842d185a4c8476b8324821b028c91c8075003a3c4c08684e527ce1d4c21684d2821b028c5b38f13003a30e462c8c4324722f4c2028c5105e2024c382915700ea2d1c5448163164e40cc0868c0f1db248c43f286e528d2557451c852d01c201dc2ec858513661e64442813f0356064a0b1cc591886101462882f10e0a455c6468d9f146a280c325866d174e3a3c3ee87990ec6416a086cf1318b2007403a8b4701462d9c5e9837118a20bc491c80931872310c3829157151212dc2e1865510ba28d451c8e2911da3a3c3ee876515be1d8c2a6883300264cfc2cc90df00bb161402e89b681470074b1c80a3247201d400e8f1327ce10b4a51823a814708dc78992390126007461c8c5118861c148ab8075168e3164544843707323a745f493e7085a30b49908ed70c962b045198a350c32185414b4075803a01d405182bc81873db46378655096e520442e40a39e2601d44f890cb10ee53843a687032702316407b810d27ed01d6014816318863c4c06180a31e4621dc1c5801d18b251f40668685154e07c40ea8cfb1972422c607807501b20fd48cc8a33124216fca1c87a9095211020b1c0c301463c8c1c5915b1e261ce439a804b119e058c01440c38146456c00e80c30e7249fc9f881988187028c6cb8c2d25f2456c3818f23071600747898c591886455c93f947d019a42a4a8c8aa708ce329c4b640a396ce007461c8f1318b22e840618c430422028c8378f15185a21dc4618c51028a323451a864b28fa49f2051c0c3014600747898c5900523d543a593e4818700740a3927e8147207c1cb8029a4fe00767898c5911b6007460780a317a600a40bb872f135e31443338d4d069e077c258915b2b7e2e143d38ba127922d9c10282f12c862a2c60f83bb0185077e0bb8029014626bc3338c510e5e2f4c00e8c0f11b62fa47898c59168e17740ef8b670be2262c51a82a9114a2e1480a8bbb106a20cc049813521850aa60bb8029135e314400e8c0f11b62fa45a385dd01462f4c39781df16ce17c451a86671e264f2491c919883bf007460788db17d22d1c2ee81770052353405189af0cce3c4c62c838917424f240718a0d05e505de46d801d188650e401480a31e2631645f493ad267e26bc62886671d0900a69d688db003a05dc62194391e26028c1549287168e303c5f48c2d0baa505c014927b17a63164009933f20220db451c80d911da5964054837f2a06294a0bbc17701460aa49d78f13003a2d1c60788db17d230b42ea941724f62f4c62c883500264cfc8088a371472239c47686a70d56596497f932082ef028c15493af003a303c46d8be9185a1754789941724f6316404981771bd21a9c0ef8c4282ef3c4c04980a305524ebc00e9287168e303c46d8be9185a17540148bd318b205dc054860b06fe540c97f8b6714a60dc402180d920d905de789809318b2028c5e98c2d055205dc5a342a980520aa48ad8ba085533c4c051802917a6316420182bb055253845b342bb9e26028ca0b8029185a007460788db17d2316435188cf013624a462142a981462f4c1ac8237064e00a4616801d11b63c4c62c82a9188633a43d388cf195a08143c180cb0bee307c7a78a450b9a327a154c0a317a60d647898c59060a30b2051c01d11b63c4c1548c43057600a40518fcf1c9a230c5d08b6710360e6c99242bb8552310c7898c59003a48e403a88db22f22d9c188873f1b2e41bc86b82bb17410c468bc8b67118a0aa4621801d11b63ce4666932517410aa63978d25140e007460788db17d230b42ea867516ce13245d0872f1e2648e40498c5918a24b6c394932f168e1cf407189c300ee256c3c98dd32389077e4ed89d71242340c6fe82a92185030e41a8bba814739546284029803a236c789873f0e5e4f54628401d803a077c72b801d03be030c39f80a303ce00a456840a3803a077c04d8b8524c600740ef80c30e7e25640518f1303ce326c56884db02020cac0a88e0d069a1e2c0628870818700740ef809b11b6028c39f8cb3185a3c4c62c8ac7103e395c5d0834f17a6009c04980cb040a030c70d4027958e443c72b873f12b2026c0258cb3004e326caff8bb726f258520efc0a316ce007439f8cb3185a3c4c62c8c4303be207c8c1834f07162f4c5d083058dc20bce6258831183d077e00e873f27462d1c00e873f17a6079c91c801d0e7e32cc6168f1318b2024c4528177970a4b040bb40a3803a1cfcad78e4d2372079a00ec0b518a2236c5f48f1318b22a2400e867516ce1ca417990d71a4a365c07b88c5170a3b4c39795f9174243045a38f0d094e41ec62191570126084402180d9020645bc19a80a303be25bc6d38d1b191a28cc1238c4b0dda0b9c41988f9269219bc43342f398a2236c5f4801d0cea2d9c394804b1e26316461692db26420c446218305275a0cdc5a382f30b4e184456095190caa0942179c4910da2034c1798092866f3c4c96d8c591e2a56a41cd84631b890c96049872905e640bc560430591b62fa400e8675103e) (ReplayFast.packedGroup 6 0xb6c26e83410b9504fe1589542823f017c5df411d90662dfa08ac37f11de3bcc452883303d210e434b908b0b86193401540e18366028c9ad40d7978e505c808408583ca007440e88190752209404280d701c22f3206bc0d722760c5c25a86d110a9038600e88290752206441280850022208c0d98703104e024c08e830f20e2047c070872f20f63c2408a411f803a20a40098823036600441d48c2925824f7208ec01d1052004c1d48825026a00444119299036602cc40e834f023a30a49ee8b8117ca17bc0da8e15072a28cc5b1891d1349047600e881d1032209407086d110aa0c5c5bf40e1803a0ea440c8825010a208c009881d01c2215418b916d196d03860d9801d075204d440c8703103a00443af854321a241948b68d87072a3784135814d18122d6c5488b28810b05e442a86d10f19004600e83a9116e03840428011086e02d431f85a70b520396640853b1c85004600e8829003a03841d490130022039421680b481cb365cb08872f01ca02d2086c33312d2047a072c0850c7e046a008c01d01c2004c809810d21ae11744138093010a06cc08e801116f62cf45ef8c05172e0d5459180e30bba2c5a008c45d104e024c1d48825026a06cc0429179024630243348b9b0812219c51980110a022dfa008c45d0366209c049866922f202146d389211d2a5054664863f01ca00442d341238e5e349208ec01d1b2e404a086c6c908ba20940d98013010a0ea405a842d0c7e365c2d480b317c6209c6048b9b03d62d02072c8b72c2218fc42a86d10b4d038600e882501c252a4b08874527f50386b08874501c218c46bd40e188ba2e94b08874f03660ea44148825002604d45e68c472a2e3ada051c259119e3c7200ec01d016901d608e81b880531e741068fb4803b0074070802900ea0b8c3a581e6803b0384051802900ea00745f480e50236048c0f3874d003a2fa4072807501c200a4051811b024604345b34123918651b44478818821b03845d080a31886084403a8b4706be2fa4072811b003a3c4c62c8bd30476337c31e896f0612323495b40e581c22e840518c4300ea2d1c60780e521e22d9a072c0e1005201d4726874d03cd038600e802901c230b4485927e81c300a403a8b47003a03942f780e117d1039634e8f130052039497c941681cb0394789810d24725462086c075168e00a40868c0f25f22f4c34e8f1329462d9c1b893af0146316409f88610246312a09fca33146e24744738ea91041048e01492f91e26048c62c410d9e26316401492f9021a275c68182930895048e419933e821b01d45a3802925f22f4c34e8f1329462d9c1b880a31886007461c870b275e316433085b10d4e18440728be92872010c4518919133e048c0e88ff881cb00a400e80e18e965922051c029003a028c6b68ba081470c9c05180290e6a01d40f340a39cae00a600e8f1300524b6c09f92668053007478980a301c200a439d900123ba10b2014c0e1014601d400e8f13008e00a4359842d04762f4c628801d1c562d9c03a8b4718723c4c5f4842d185a233c0728d87267500a607080a300520e1440f810d23e61bd41a2410d9e26007403a80a301c200a40c98385103e33d45a38047021a2fa42168c2d0bde4c846288e2b1872170c2e381a5034e34c406a81df001e1a5c11786050a2258720efcb670086500477682050922367416041a788320d04101843883270e14023810d085a069c08089ef0326170c0ef8419068247d4101c7b7283d077e08081930b8646441c2881f19ea4f8c698800f01aa3bb425192a1237a01bc153847a832747cc7d5908a8053007407080a300ea011c086842d185a2fa49908c511c562d9c5a38f1318b22e84014839102ee12dc18a41778b86171c0d282dc821b382c1e240e1803a0384086813fa1ae49fa08ec72312690436628801d021a38ac5b38f1318b2303c0518075168e30e4544880d17a60dc409f802917520dfc5538aa30166020c5f48e63008617741028d6f129225441e58d030ce23774501867328d6047c091879901b206c447e83472caa0fd408e8ad4827f312c60788331e264f245d08bd300ea2d1c0098cf31b4e28cc08ec83123310436051801d14c503867898c59181e028c03a8b47003a30b42ec80e116ce1cec09f8d4f07323a74024811d02ee2e840718193106620d409a810c83272e8439d8f1318b2004c9a488ff06da28cc25b8da7067105de1cc873b08c2080a09fc0751e26233c8a1928681c33c4c93d80a318a201d400e8c39046e03844678f1d2c190386789927b181e20340708ad5106204fa0a2ccd31e6d04fe051880d1e263164607927b01c22b54628879b0f3a1e4c11b8075168e30b42ec801d18722a240498691027e2e841c28aa317d24c840a290f514e612dc06c8d3524fe4beca2c808302c714548eb8572828b1c744e189211c52276c4a78765207504fe6078f13046e01d45a38c2d0bb249ec19388332479043603b809281c301d45a380e11742038c61685d913823c4cab040e198a2007461c871d00ea2d1c6168f1318b2028c544838515462fa499080e110ba314461c871d185a28d47148cff10622b7a070c5d90126430c3f28e11146e0bb417388e7129d028e6288075168e007461c8f1318b22a2462191570e0a48e404980a316ce043409f8c0f24623a5c519820f0422082c6cf8ba128d2)) (q (ReplayFast.packedGroup 6 0xbd2076c73f05e500e616e8839016a0b6c909872f2c2620cc26482bb1aaa00e43d3822d2752129c0a8878b018a053c0769040807302d4397883314d60964b09803915a205bc5478151045a1dfc49f80ff04390aee41c88cf29e64a5201cc735103e108c210833b057600e2179c8a505db20cc94a42e7952e50cc1db42dd900a0b6c08e80b506fe0b747f090ef2392033c6bb42dd80da264216dc833252d008e2ea870f1c090086010802306250b5e0098bb8858306cc62b42bd8b02407a15dc4dd0dfd06ee1bc8344830f061c0dd40938126157c60e42a190660a82158c379087211d44f7819728b10aa66b086a8854f070c6e891bd22290a7e0258d9285271d24750426b988a20b460b421d843a0eda12cc5670a39087616b82868307540c0418f6282630e348b4404580d60112077c68904ba46d2027c7fb172d00b614b9369005a2dac07788aa805b485c5d180ef174200b412c887d21ae2e52016c131053e00b405a937b171a2cb40278b910bba2e642608b4d0e2e010c0c18b9d0e7e26bc6708b951ad22e2c98481b51146275c48c899f0d4e52e46728ff8830704c401680b501de485c9bd8b8d165a013c5c885dd17462e845cc87c72c06598c0498b952bf220d47d38271043a35da027c02d242e2e8c0778ba117320a7c5a6813103061cfc5ce82bd0f2a2e6c419804f17164c2474583db07aa0bc489f404f816a00b45cd8529030609ac0778ba10e7e2e7415e8131242e4dec08d8611171a2e8c5cc8b2d0722435c01a8b95232a013a135c0ef1742060c39f8b9d057a00b4098829f242e2e8c55888331735060e07795a3016a00b4098937b030241ec06c811b227a207c1a7881910ee0e440c1917d2d41060e5c5861102620a7c05a921726f62e345d18b2d1fc246545ca8941036a17bc1ab8fdf0d4d060640f96c70b560c6436e40ef816a04c414f80470302208c0774181907200441d48df281df20e40088b9502622cb45c685ef07522e745d18887016a00b45cc80ef02362e446b48e1281df20e40088b9507522e745d18887005a02d45cc8131165a184431c804f92822b02016c29f169a04c4596829317160aec5c682a9173a00b43978b97009e2e3c401801103062e52027c02d0e5e0aec154829304d610b4153402d85520aec13582b101160b040278b8f01de2e54340802d1aa63e9c13891d5032e504c6bb904d0d7e1694ae140ef809e2e3c15d8b8d053e2d341548b9d05262e2c0988b2d0d3a4efc077898d17362e848d6883323de0f52027c2a9173a0a7c5a68131165a0aec5c68043052609645c5826b0b620ac40c08a55100617a45d0801110522e545c482db123e262c4ee804f1eba455448983bd0c410b6e15d8b8d05522e744018011172a160c0988b2d0bd20a4c5c5829f169a0bc439480431c52346c4ad85f119fa454427a86cd172d0b0614f813105260e7c40f42bb85260a7c0988739103e0e7c15d83a905322e8215dc13105260a7c39c826b103e36e41cf4293857622e45d0829315ad0aee15d8ce9172d0aee14989ac84d70aec0088839196a2e7415e826b21ae568a15dc2971072552c4018b8f05761f1c077872f17362b5c8c8941285770a7c5ce83a90e6a2e8414c95a285630aa45ce82b105760af643d8893174611745ca42bb974200444118b95110e2e8a158c2b116d6201414b42b185620a4e1c88d4d05250ac6154829f02620ac40088803171e0aec1358f87085a07443978d4d001e0e7c7d38271282611448269079010509ae15d8b8d00222e741358131165a2e442ee845d00222e8c41c829f169a2e2c15e8b9311f628d42f8954a857b04c414f801110062e3c5a68b2d008620e422e8b8b05e24c24a1b8491106a260c1ed83d51316113215dc01110062e3c098829f15460e7c35c936885630aa4153c0ef052d060e0c182a681df2e5414f813126122e2c5ce8047169a2cb441c8803171e4da439780ef171a010c2f78583197e1e4c86389e485530ea45d082ab0752568a14fc29f052d0a9e90b8ba2853f20e4aa5954515ad0a4e690954a82630a4c1538b6b053e2e2c09888171a42568a153c0b50fde0a9c7aa87a32a950a9e05a87ef172e0a4c8a683931a950a7e1498131102e02d414f87470e9a3a748808b97173a2e345cc820b172a20045d088a101a22e8c88c8b90853f10dc1498131102e02d43ab8ed10e7e35345ce8b9904162e5445588a117461e544f289ff1a0638b404994412a4104c605a8131103d0a4e1498297938a2e82149c90715ad09ae397936884b32e2c14f801108ba21fc5d14131872e568c0988397101504c6098881882cf12bc0b3423ba8ae5a72106cc250f9e1fbc9538be117ea305c2f088030c26196c621882907522ecc61f85830529082e4028010839702d45e5820b167e208c22e8c25105a305c62186170395082e3f78b7d10460ffa0e5c45d184a310c4018bf5039617bc5f08f3b1d41072e22e8c25036a30fc4018bf503961ab48aa928f1d422f820e5cc3f10062fd44ed89dd0796268c714880516fa30f422e8c252172072caa38be116be160c92d420386060e0a0fcc741095a16440f5850703f2011a0f5cfe11f8507061bc858f0b1610e40e041e78e8e14a423441e58a62373c8ef95e505ae0eda0efcaff27d9074633e95ec8373201410041a79dde1a3a0bcc7bb0f7a003c8f491fe829b) (ReplayFast.packedGroup 6 0x30cc3f78b40815f200400e401785b620cc00b9296815b20cc09a801d03660d6c9be408b81a20c5a00cc8030649005e05a80ad0032129c6868acb01161fbcadf8f650e8a1cfc00b80f3105202ba079c06d1e821fca057d5bf0fde01fc419801d0ca220b4a8390cd073603ca045c0ad1a1a184425385ab159620cc01c916d105220bc29f88350366024c045902d0caa3bb434b90d70cce05ac9f6408b815a129c03f8acb0b5645b49bd8181106a20a4686801910660224195808b0b8a354c0d0810281170224045883526f62b2c29f88290b5620cc01c8531032e069405781038ca21b5c7a082870dbe0c6c1db40af9fc2436c40b828e815b01fc01c80ad26f602bc7018f552042040c04581a509c2170a079c07f00724fe2057c82905da0072056c0ad00fe20cc01c80af01b2521c9bf8dcf203216ac2d480f300d218ec324817d0c8200744178743011a0a1c1db83f50866464433a81091032117c40f4109807206cc419802d0e7e04d4935885f1466369c5bf8501066503ce057937f147601bc4ae80af26fe28ec41a85ab290e036401c80f302121c0c39f86d50da220a400e96b5037201fc01c8833026a00b44628279103a375c1a785c3096e30f45b082110f89042640f857d073e3494b5a40f39066034417a40af80fe17142e3856d26f61382056c07f01e602b40579019297503ce0b68835033a32440d085c480ff00e405a81ef00fe03cc3af810904e2484c39790eb0db612bc2538a9700ae066c1db814f2cbe193c88d85a8829f04240f7807f01e61d7c13880b50e5e1b6c54b8039242643ac253805703360edc4148819106a053c0ba419b90c60cacaf24175833a02b42e296b50d5e16a202bc0570f4e17dc118416b9462043e4bb8258821320cc084929705b50426079875f00fe02d439790eb0db612bc74082ad079e0f6417985a881e720cc41781b303ca20a400e883501e649ac09a836a81e720bc1d481ef016a09c4909804b0e5e079403f80391cae04244318aeb19362edc07989d50d2e066c0d0934f05ce327a084c0b504e21cbc0f7807f0072395c6348cad094e0ea400e882f2426012c0f287a70bee0b4c1188a4500ae327c3f08d4909be022c3168109021e4d3c0b58175076d043e01c810f005909c6419807f27f508ae893801083cb20d40498039005a11740d98833016a32d409a882900fe07bc0f292130e5e048c6a68667073e005c05f87a7151a08145198da70456461c5e6422b96960b1c3fa41e5802201fc893414790662f3203fc0b5106620a400e8345028e01fc1a641478ebe4a5c397827080ff17d401c802d068a11740d981ef016a051c86b9309105232d4333883303ca4fb45198a311b4e25dc19f82590c2208ac03f827d0e5e343418a8f3284fb0cfc4198829068a435c65a866708ba06cc01c802d03ca4fb451a8e290bea28c44bb82590c2208ac13e8a331b4e2f341be8b0f27b90df601c834508ba06cc41981ef105232d486b81350cce07949f68a351c522f3419f89a1289908ae4198829016a0d1486b8cb50cce11740d9803927da28e44768a33124200740f78147045610b41be8bc316622efc2ee941a845702d41a290d7196a117401c81ef028e20cc686872f0d5257dc1158ff486fb00e4016834508ba06cc20181ef016a051c86b9309105232d4333837d07721134a1382f1006d0df601c834508ba02d486b8cb5085a1a6c6cc8833283e0df40d090f30b510df605a81ef00720edc16985a70df61c04a0084f883cb17d41a2845d036602d401c81ef028e20cc32a866903ca28d4714827d0c56302213ec829068a435c65a8667106604d40f7807f17862d5c60584831a7101fe05a8345196a00e40f781470b8a170c2168fa70a621cbc6bb807f04e20f4c53b41e580720d1422e81b3105202d486b8cb50cce20cc09a81ef028e011c546885f0d663e1c2e295ed0b860fd47d3842d0a6235dc39783d304fa07921a2c829003a20cc1a2882f072206cc792813524d620d41b5c093184e0d6e32d82dd1e690d563af92970e5e3f521a2c833184e0d141a6c83501250d16414882f003a00e4a0b81b31066196c9f6834385ba28c219fc829106600747c480b486772ca439e8b56867309cc7748c02860720bc16041efa25e29644148303105e477405a873b13e220cc01c804903de32d42168f87044a11a47a08337835a1e3a0f7c0b50e762064467855914d6256441a8975159e006c253967d018a08840f7920d24290316062858c811f28ec2d584b30912023a12fc6a50d4e160c12f43038e76206441480b513e200e4718873b106600b443b833708ba32d40d98135106a2a345198da70606484c23480492ae235dc0d68315840a0c52181c82906050cde01c802d13e220a4087801c864b20cc5fb431996ea0c5e402801c862b337c19a95cd17850c4e2a285370eb90c465b78b7102a62d2a182cb751e9a2dc2181d127003900e641a803885eb4a5400e4039905e00e2179c17d07e500e601c82db90520072150cb5717b2054c605403b803a0ea401d8aa518621c445ae403980720a84176416d82da05c42d4403980720b6a16ec9770577185c12cc0030bf903b62ea85ef166d00e6419883905ba00e405a80ed21ba08760d98093184e196c30b8839119e3c8c98e9403146e239c7f18c4682df24744028b6f16962cac5b880ff8bde))) (q (q (ReplayFast.packedGroup 6 0x56fc3a38011107211740d99437208612bc0248831026a3ed4102833708d100d6008883902fa00dc0cb8035100a02cca1284d516fe20c4178845d036616c400b801300220f041fe809314f628e4476844d069e353494840b3806a005c009845d0366065c1fe803702fa03dc07993dd17ca069402185dd016600b4452872f2bf249bc493809281674f742ee845d0366005c009832f01c64184059810c81ef1fbc2d880f7084e2d8207bc011107211740d9872f2bf2107a079c7ef08ba06cc00b801300220f041fe82f101e6229439795f9012629ec51c88ed089a0dc45998031167d03ce00b801300220f0422e81b307fa1b2401690c5131226146d38d0319e629ec05780f2806b00dc0be80f7006a024cafc8199114a2d5c0ce8c0a81ef00440be880516ea03dc75d817516fd00d62fa8017002600440cb83c108ba06cc1fe803702fa1fbc0d08035114a2d5c6058b370e5e0bc41b88c07089a1e549dd41a1806e1fbc2fa801708ba05f40088839261206840dc8c0a834300dc3f7930902fa06745ab817516c1067600b801308ba06cc0168fa7006e1fbc9848011032e0f0440690c51e2e26141268c071a061cbc75b941315a9065e01b86c902fa005c008883908ba06cc5df8bcf16a20674049880516de1fbc59881a11786065c98481b982ea20da0d0c017002619a401885dd1ef603ac452802c833b00dc00895f9100a2dbc7d3941317990666afc881f286e12bc3178d0d20c2005c07b8677106211ca0cbc0112c5200d607b80111072117400b8fa71aee01b49c38035106d00de0089543033a065c0be89a1085a005c0098011107211740d983fd034206e4049819924fe0dfc07a8ba9154e020c7318205234a29ec5198037247e575c1e59160833306e404980170026117400881b3032e06740d083fd02fa10b441c802d234a201453d93731466066414495d683731174008817d085a20e44188789100a29348ba9373114a0e5c29141978022550c0be8011107200dc00b8011069e207c3a9883906b20dc4016927f01ea575a0bec0111072005c46d817d032e58bc9ff835906e200b4aeb86851e1e033484a82ad095216ba0d2d3dd06e22d8a0cbc011107211740d988db032e2a8cb1780170026509c0d0c3c107fa4ffc40082f11862113484293ba832f065c46d819da78a00420cbc45d002e05f41bf802d072e236c0098011107206cc0ce91a5100200dc0cb8bc8833b005c009817d06fe00b446d8011107211740d9824d2c5e2a4c9ff419790022a4c59e8283131105f646d822a82eb05d4008883908ba06cc21680f702fa3e9c6bb806d270e00d4a099665005a1cbc83d811b06ce205c0e740359f4e35dc0fe8b0b06fe22946a69447160e07cc01a827f03b61afc1148dd682fb005c009845d0366004440283c316962dc45b7963117020b1c02182f107fa11344c489850796340c6b78eb7040a1e4c71a8fbc82eb004441c89af118205b4977802c82db230440e8e27135e42ec65a801110720c9c08e863d224e3d5418484b7297e20e400b8013100200dc91f90391791019e1d4832700ce0d3c984881f1eaa5012033c253075200740d98327100a019c7aa8b4b16de2de437080af9062024a033c3a9003a005c402824d064e080408d8611015e2ca403395d7229614fa057c7c7002e004c20480af178e2efc5a885ef0e2e08440bf80431f6a25bc4b887a10f3e346c4738245048e33e455440af875200741938017002632f45ad836917ba44d4ad8937d008625bc3198a56807320ac01c8c09015e2f8a093c81d1032432c1ca811d0e8e223cb6340af815e39641cc8b60815f02bc0688b60823b16a42d38127023502be057845d105a024c3338bcd023a309a0a3c4bb11e5047600e8617003a04d400b801316c205b49cf814714561c3c476811c82db00741938adf1c064a520a3c01700264e7c5148a2b1c5223b467f811d997a4f72057cd330e9a2d8201cc0390caa20ac08e88ad181208442e285c310320adc06c84b70e060cd4057896f026a3f7208ec82b007219541088237064e005c0098c090b8a170c06c84b7015e04d4a8694b30dd902be1088237115247f415b899b0a5d00e6415803900ff208c00e4039807211746134039807201fc5a09089179902b640280f316fd01fe00b8013105a024c73782dd12d500e600b8013038e379c5e64019808640da00bc01710520c5a00bc0171066006486b8b7e802f005c419801916fe0ea400e8833231e4a5a00cc0af028d005e0578833179a20a4417816d10660474767801703f602b49638092802f007400c8391103e005c00e8273106620bc0d9839127e200e47689296807320cc09a801700fe00e40168753219a107c42c950d12bd05b6414882f25b502be0578103086e20bc129410388ba004443f81b2815f040c41480ae82d700740a7c823058104a616e89bf2325040e406830302060b6a084c429180d040e401883317ee20cc6198437007200b42018103146220cc4028109146604a45bf88351b4e00e40168403002e01fc41987ef2a8a1ae419e8858825310dc01c802d0806040c4028a33029e369c01c802d080610dc00b807f16fa2de409481492b7e2d2a0a7c039002e20cc0168c09184e2a440794109802e20cc4068ad5186626bc1398c2705ba0d32081c07f0072005c419943d27da30cc4d7827281e7) (ReplayFast.packedGroup 6 0x3e0c95d82f10e2228d451c8e2911da57543ee844d21be0a6c29683c10ed9025e0f98d4d006206845ad819703e63b445ee804303de06cc5e38371002e004c61281ff06d230a47c1819d1d6e40745bc8a3303ba0f2c28b8fa9012d07ce00b801300622f1c0f781b307fa094c0cb81a116b60dc45388c2303e63094385840503fe30a47c182f11d6e28cc51a8a391b3e38a447689252baa1f7422990df11fa15340d5879883ff00c41d487a9006907ce018904103de207452388ce83df00c48f241e58e5e3ccc73187a683732a9c4718a52834300c40d081b903c9079e01880d11d89079605a80d126f906e60d080311be21d1c68995ea8343065c0858031034206e41d4801d03ce3a740f2804904c64d9a0f3c1b907520074018839526cd079601881b9038f0ea49be41b9806206e40e3807f071220144008b791d9a308a0e3c1b9071200c40e3937d119e28520e3d051034206cc0188253037230a46128c03032e4a948dd8bdc837306840188c03032e042c00b96572616369c51981b90366094c95d41b9832e042c00b803118064c2c4b88905005a01fc402833916f236a45ee41a1806247940188c03032e042c00b80130366068400e827301ae28cc6d3880526162de46aa8d88834300c460181b3002e094c0cb810b104a4d545198da72d724c2a03ac9891466437c229855b174e01d20ced0150f2a3d1475b41978062291c0cb801c8333456c0188017213a0334342804b0b92425415f419780622cec4018bf1100a2de43f7936482eb00c40ba818196f205b46134175806205d41488b5f17c22df459f817d032e30fa0bec7c7113e42fc0e58c3082eb05d44118e7a82eb05d40be818127ba2cac0cbc3a9062d060641680932326270c4ad84c10baa06d40c0801d075254345b1804309e620947ac41818baa225ca63417d97ca0ea4a054175905a024c32b889f1046007430b8f4d281505be416809300622f1c5a88bcb177e2dbc5e18805232600744e183a91142256c5e78f231db62cc20b5c82b10460bd20b4c80500fd027e01a8031013e051e12988230ccd027e1bf80352a1a00c400b8013028e2d8c5e781a527ba2f940da85ef008605a40d983fd15e60ee468581dd013e28cc70a92cb287a20c40ff4169806a44840a3c37f028e47ac01a8031103a404c467414786fe012c018960901e6005c009814716a62ca42c185ef036a1f540d987951c2a28dc47386ab0caa4944004881e828f012c018960901e600d4a868017002620340868b33149205a41608823003a12544068017002605a4160882d01260bc48858a031402367c4bb9033002e004c2c18617046a000c3b387690dce051c30041698f2a1b4a086c2f1002e004c40691ad15360ff41e0816a81e700d40258031002e004c5e58c2516be30fca6a8be10b060bc4079816f02ea2df4b04810d167e276c5018371235a06d42f7811715365ac47a983fb07fa457c29984c702d209ac32c8ab682eb00c4a6a8b5f184a2f2c00b801307760d947ae83b11e322cfa0b7c031006a30fca6a8c252a1a26244c58e292d1a04d40868b7d02db2014412801c821b0f2c48e80f317c22d7c0188c25179600d4025960906fe2cfc46f8371036a17bc021936081e700c401a8c3f29aa203407982c1039630c4081c80100fd03ce5af8bcb005a0d6400b8013278200d461f82f1006253546128067202a40d45be8b3f041a1d4c48a4067802e093201ac04b0062005c00983a9003a200c01a873f00ce2f2cb108c2517ea207c8fe834f036603cc016824d100a32f45be95a9167d03ce45293a680cf00d439f83a90062040c0798067114a57aa033c031020603cc01a80b523fa00b40338c26820700d41d4801d016a47f439f881f006220145b7837f005a019c5e640f3806a0ea400e80b523fa1cfc40f803101e6456c1cb802d00ce4a52079c017002600d41d4801d016a47f40d9873f103e0d3c018818120f603640798b2915de26245b0891d100a019c1ab88a5169503ce1d4801d016a00d439f818120f6036400b91fd0366206443b881f069e00c407995a706fe00b403380f7849a4ec2079c0170026071c57b802d131222940b74035816a0ea4a5f83a91a5600d440e88a90366012c01895a9002e004c00e9297106202ce4008bc918462d7459e904f258900d669583a9003a16c4018837f005a00e403392968063005c22e80111072200c01888770206199c5e08cb5135e389c85d880517962d445df881d16de0d3c1cb837f005a0f54644962312de046c646863d1c9e12dc1844031816a005c009801108ba06cc0188cb5135e23047138819103a0d3c01a890b072e00b41ea816d006e369c5198e890caa002440088ea806f005c009802d21d23cdc7ce938a806b00c400889af224d00c600b8013002211740d98035006200dc07996cb0e8e56fc0168e31016609344028b6f1e060b84149804901ee3e1c2348225035a099c7f08c2081ef00d40188037002203cc40281e716fd03ce01a8031006e08aa059d1a1002100de00888391b5255142169476806300d401b954525a2005c0098011107211740d98035006e5514897962f1b5248fc04980b30bba4f744008031186102ce1fe8a7b1466248441c923f22ca4f1a01bc22b006a11740d98011002e5b2cadf802d07aa38c401b809314f628cc6d3880519162caa01bd6cb005a)) (q (ReplayFast.packedGroup 6 0x361c45288770e061d2c0f988a1003a2b7c30b813f108a28ac47688012cd907ce04d813506fe17d401e80970062005c0d9865b259628cc6cf86e90dce081425b8cb92116168c0d186970b8604140dc41ef81362fda0cbcda901362d842fa81ef075246c40cb41ef805a00f404d813503e607bc6da8711284d07ce04d803d002e52cc00941ef90720ea409a803b1b69026e04d80b4838f591c5e441a1812e00c400b801d04e602cc41680932362185c333962d213206660cc89cd04b106660168097002e004c6d38921156a0cec39e8e6f166102ce018827304a600da04dc0b326f6026c0598da9105620944188197832e0072059c825016505f63ca92cb146628dc0b088e70f962cda059c031016620ac12940b3905602ca0aac09717962d7c5f08c3f02fa2cfa0a9c0970c2e00c4139814b17ca2ccc5df8b5304be409c086414b812e185c7a694c7179e06d49ee40b38062052c05992c9007a00c4139809b1b0e00da0a5c0b3002e026c01e8031103a361c1a78395105600d40d9825307aa2194418814b012502ce43b882b0062233c04d80b302a63b12059c09b106200740d98017002600c40a9881f0e7e02ca01bc1b3002e0f54984803682a706cc00b803d00620d3c1ca837f006a0f541398037ab6600da04dc82b0135042e0668397103e00c484e801709fe42a419090950b5d026e04d8825072e00c4762409b813620940cc80b481370e5c412809b2a9e2eb204dc031119e241a042c017002609bc8c083ad07720c7201ec03d02aa026c01e83a9006202146f8872f122a36e4413810b104606cc12980d7812e024c32d95ab0062005c009885d146e239c06b86131efa097c63640d781ae2fe2085c72f002e209440c8823108e46a2042c03d0752190c04280b481af2f045eb86d316a9021601e8825002e004c01e8085114206cc43b809b01a20ea407a8db91342025c01888270126196c0568a0313fe268c68183ef16a22efc42485830b4e12449878b30815b26845f185830fba58049674085813600f41d4801701ea36e441c8031002620946c3802d011e021441186110366094c63d91d3146d026e01e880d029e005c04d803d225e2d5c0568b3701ea02d2056cbc3012e0ea4605801700260bc42cc9050807b026c04b8031002e004c00e8803007a02b45ec8bed178609cc07a80d7112e0f0459b8c0b0bde10ac4f188ed1eba44bc5ab40ad807a02b408587030e761cbc025803102a658240d0415382161cbc39d8703015a00f40188153119e241c0d0c667003a08e4a1341978366005c00980310165054e01e810b0e76012c39780ad0cce007440180970062005c41680930c2e054c84e80bf17e61d8485b4153803a20b4049810b0e5e1cec38180ad0cce00f40a9814b04722f3a0a9c10b0e761cbc38180ad003a152c40e410b914a344c48a80ad021620b4049881f23d6052e984801d012e185c0168667002e004c1e08003029632f45948a9312c5052e00b80131312261c6d3897719d63ddc2fe410b8062134a056c01d1d261cd46aa8298807b582c39c803d1b72052c40f403dac160074401809b17da36a45518f1d2426035c1bf803c813702d404d92d10159026e056882d0366005c07a85b1006244bc04d8831026a209c7dd40ad802e03d42d880970062004c04980ad021600b406b8153225e484c412801d0cce58b403093c313b6278c49088ed0e7a0cec5498b3082a7042c056801701ea16c4018882b104a233cb4a8f1d0d29042e056801701ea00c4009837f1aaa5ae44158825036600744679159016502b600b80ad01eb03d42bf40ad812e15ac04980970062005c009880d015a042cb5c837f1aaa2a8c09a815316621a2c9ee8b2916661b4c25282c10c2e01fa0a9c135012e065c5e48b5d186a2f7c8638152832f025c12d80312c01042e00b809704b600b40098b412a662f32056c093012e096c2d8809b242604d4056802d2706024c04b825b0b62005c009880d138e24844b989db14662ffc20582c110460074333861704bd02b604d81350e5e1b2404b825b101a53cc43b810b1ae20364539807712420b044ed8823003a185c05686a7036a2f32085c877002e0fd443681b30b46249c25b95de81af052c82040978062005c0098bc7032e042c0d08b5b012e035c61481c7180607bc1bf802d2616369c4c48a9303fd071e0e381ef806206020e3c0d7038e07cc33341c7901a071c0f782c0838f025c1bf802d038e07fe00e81f38062291a0e3c017002600c40d08b5b178e035c61482f1032e0dc4126913881af00c40d083a9003a200c5f880d7038e00d49bd937c838f00c41d480972bd6052e1d4801d06fe0aaa06bc0310752025c0cb810b002e300c13981c71466035c8d8814b17ba0dfc2ee9304829700c41d48273038e28cc06b91b1012e06840cb810b178e0e7c0ba87350295035e01880170026035c0d941c78062300c1d48017012e065c0858da726160dfcaf54097806207cc04b81c71851025e04b803103de094c0d9801700262f1c1fe81ff04e621820ffc1a103e600c471d8bc716b6005c00981ef03660bc4611809718060ff4129819706e2042c5198a390796369c4768809261611345bc83b90b92342c0ee8241040a32e4731839d26fd07ce0f781b30062025c00b8013178e0ff4129819703422d6c1b88a710d9235346128e491852) (ReplayFast.packedGroup 6 0xec02f92911e7e2d7c5a98b57051a1e54011403b802e004c013803107fa4aec51a8e29146225dc5198d9f00061c0c01b8097186e21449e5825b05e241143ca87d914a22dec7c6955d20661d7c3b2803b2da2024a01dc8f30c05003601380bf006e025c0188bcb16de2f0c2d98805003a22840d987950046047c365400b81ae00dc076800b001a05bc9bd86ca801b009c5e78bcb012e096c0d980c10f2a4dec0118bbe8017035c01380370062005c009803b29a6002c0d980c107fa4dec948400b81da025c01b803b165617640da802717022d2c06b8b7d0e2200c4a698a5104b63aec00b8013105a024c0ba811326f62dec03f8989131a0f2c4908d9f11ce336c00681e30b7214ac26280dd0426174c005407f85e2025c00b801315360f0403f403b812e03b412d803701ae03dc0ba803b26f6214207bc027012e00c400b80130366094c9dc8f45008100ee07680371d76035c013882d012605d49bd963b27be025c44f801700260eec12d8037036a176401e84991b46044c4c4898d0796248440288e72796336c0f1803b0a5613142dc80dd03c2174c36040ed81ae009c01b8017002620346038b7517862d5c605819d058205d49bd91a681af009c01b80970062005c04d81b304a6035c076872f22b61e9c9d4849101ee2dd459b8bd917862d5c60587cd008103de04b80b3002e06cc0188253004e00dc07b8b6f16622efc5a882eb179e20142c18f91003a267c412935681ef025c12d8027006e00c400b8013202228cc51c89a311da0104a8d8b4b058e2cac8048b8081db035c00b8013013606cc01882530dc6009c01b809724fe268441c80c122b602fc61b825b10a21f4c28686cf2c7a411417888610f36160c2ea8a5116f628d451b8e2911ce1f7c7ff81af0ec622c2060c037018249fa06bc09b004e00dc0188b6d1e3a484c46780c1907230dc00b8013036600c41298027006e025c12d88510fa61624365904510c249cc595409b9056208c04d40b380ae02cc59b409b806e0bd202bc5d501ad00f644f8f5c806b2d2c5b88b2b1702431c1884027806a009c4548c68804f00d439a83a9003a005c0098037012e00c40d98253007a49fc05a8003100a16f49098b6f07fa026c016820118d20d6465684a70182015c0138fb10b52024c4bb809f8c22196c2fe4057a4261e9c02b82050f16032c2e68092813700dc1d4801d0062005c009803d100a2dbc2de80b524fe06cc01a8735012e026c8ad8273258a569a04dc73510320ea400b8cad15a2066c2538089020217147068687018a05443b88836807b00d4b5c803513e200c412981b3002e0ea400e80370136025a01ac0170752007401b8097006200f40d98253006a56bc02d809b805a38c404d824d100a345204dc0370bfe025a02dc031294500d602d8031007a02d41d4801d006e49fc40285bd16fa026c1398ea10069026e01b8b6f0062094c0d98097002e004c9db92c51466369c40f8e6f1565016e1d48037280900f61d4801d006e47f48934037806e00f405a87a3021500f605a803700624274025812b20d100de04d80970062005c00980f7006e0e5401e805b026a054c9638093013e02d4068881f003a199c1668703179a185ca2a939e813f079c05a405b859200da01ec0370592016c04d803d0212005c0d98037021a4d3451b88e71466248407b8097006204d45e6813f0126054c0768be116662f7c5ec87090bb2027a076c0ed181245942634153806e0e5407b80490e8e540c0df413f872a3b34963410d806209ca084c05b01ee026c04b8031105a024c5e68823003a09cc30b82dd13b22d040da86a70bb202ce2f78bd8813f096ca0e405b806e03dc04d803d012e00c443b8e6b1a6e04d433382cb0d161c0c5e6805b113e302c15a912880c320b4049403781ee026c01e8097006e00740308035013e20b405994e7021a04245e5410d8062025c01e80f7006e00740308035016600b404f882d0126185c05a8273033200e2059c061013e22a46c3409f806e00c401e80f700c200d4139809b002e06cc12993b32699018601b801d0136025c0188017002604d433380610366233c04f80b3103a361c1a7802d07aa3ed45e6824d042232f459440b3806200dc03088cf007a005c00e809b01ee02cc1bf821d29e639e4004409f813600f461e406181ee00f4018806101e60a440aa4061806e007404b882d0126185c01e8803013603dc5fb866700c20dfc0868bcf27ba2f945b181a5036a010c2f78de91816027c40f89890ea6247446a8e9e821b00dc00e80970c2e03dc01e809b0062043409f809f23a6263209fcbcd17b22d5c9038b36821b00dc00e80970c2e199c07b85b104b6054c7a680d78bb22cca030c01d012e20b404986170cce00c400b8013005a00e42d8825b00c23d34b1640379046005c086802d2612026c413809301ee00f41d48135012e00c40d9825307aa311c32d8fb5179a035c9408037047e084408d89d716522d4c3089154821b209c1d4803d0062005c6c38877114206cc94080970136209c0498d87114206cc32d887701ee00f41d48135002e004c80993b9146628d451c89211c5223b404f8b610542464c623810d166503de46d803d013630f407b80931c1204fa07bc09b007a00c400b882d104e06cc1298da90f520d3c1bf802d01ee068209fc09b012e00c40cb8da903de)))) (q (q (q (ReplayFast.packedGroup 6 0x28e403c80a716ae0504490892f12ee23b41d685fd195e26c40e986a1006b100410c401b816a00340058027006e025c0188017002620b40498329003600d49098ce910ee228400e83c304e6185c16e898713b24c0c87091a0806b00dc010c16902062dea00dc01b004e00dc00680170026002c018882d00fe0ca200dc027006e005c00580310dc6208c6b2801c801b02d401b801b16de022c00d91eb001600b401b801b16de2d441a9800d1796005c04b80310366094c1ea88051f62007400186cb0d9e25dc67480510afa029404f8092801b003400d8bbf004e2f3c01b8b6f0b62002c01680970062005c00986e30e1e00e440281b304a600747d18f8101a228d45a882110659006e00685b1001600b4013803100361b8c01c802101a2233c0934021802e004c005802d003600342d886e3007206cc018825307ee00dc01380972b161f9c0338fb107760104677892f017e00847c08cc72ca228cc7428da7097e12ec0c5401b801a006c01a80f32b7e017a01ac035003600340058037006233a439788631936136c402801d01a215f446e80a5009616943228649109e597c7584051804e00c44169538806b006c0068027006e00c4a698b8116e22df4674872f006a2d2c0288027012e005c0098825114204d436981b280a300dc3978035001608044318c9b09b6066c67480270062233c02889c9011257d4a4382df16fd00d6006803716e2009c5c0800b005a005c00983f7012e00c406889f121fa0074595882d01260f0c30b84aa8037006c01b8b7b10020074412803716fd006e01b801b10a200dc12a401b804e4f7c005802d06a2005c00983bb07ee00340138097101a227c79f8989130a369c6818809061a1b1424a82c0801b00dc05a800d01a21d3c750927e801b02d4006800b004e00dc018801b103e47bc1cf83e524fd006e00680370e8a397a006c00b004e00dc0d9800d00361ce43a291270fda162200dc031006e002c0d9800d004e206440f88cf073e063c05f91dd0fd9003605a802700621d3c87e400b9c12002c0138037012e00c400b8013001a006c01a8b7326522f045fa83bb158e5ae48ee8b352b564cac5aa8bd7286226244c583cb134638a492d8e64806b002c01a80ad034e05e42e185c5029a21d426e84db020203547618fab0486205ca8740ad806a006c0068027006e00c403fd4d503964f2a01ac01b001a002c0138031006a017c8ad80c9071601fc0f3875280bf00dc5be80270062201400e80d1008e03cc6f993ca806b00c40138037006a00744678ce9224d00d60058027158e5ae402386b30062094c0d98327006e025c00b8013104e209409a805f0e5e353443195df096e02b401a8b6e815b025c0d980930cb600c41298027015a2cc45df82eb1e6217bc18540ad8062094c0d98027012e005c00980411e8a0fba02fc0930cb602b44ff8d0307de2f3200dc00d004e00dc04b801700262f3c61f93dd1702006c0d994252582414200dc00b004e069c2e185c510461374080801d003646348e3400d801a00dc061805f16e5030e005803701a25b2c93f405f82d200341c4800b006e009c04b8031002e004c0d9825303ce2fe45b98bc1254e1e5404992c1166a03240618bf2801b002c01b800d09ca1b8c01380970062005c009804b013606cc12980b509de5b1c83d80d900be1e540638b6f100a404c00e40c787fa00d470a8f45131d017e0138037012e005c0098bcf27ba2e045b18a3f21fe03fa006c037016a003402f927e80ff002c018915b09de13ec637405f804e002c01b80312d9603240238df3281500360058027006e005c00980d1001a1cc40b58b71177e2f945a9819d0365003600580d11072208c0058027006e025c0188017002606cc12985890d9621443e98795033a217c5bd8a39018654da005c0b5004e00dc04b8031001646ecb5c805f001a2dbc5ba8b81012a2dc42ea870f0b06016c0d98fbd02c210fa02dc097006e009c5c0858316ea1754018809529a62dbc41680930296031c00e81b51142432c595400d8016009c01b8097001a21dc335959300b6227c365405b804e00dc2c4400d80be002c8dd8027006e025c01880170026203400680bf179e4f74a4c8be518160ad40598023058220b4049942502962284ac9858880470ff47a3400d802e004c02f800b2d7246ec0138037012e00c400690cb29c256fc38180230366233c41380931e164ee45198a351242367c7148ccf00b6464cb1e405b8f2a2f0c5ec8c05125611247c68141027a22c2011c00b001a432c02f882d01262284011400d80be002c8dd8037012e02cc02d800d2b2601fc61b963d0b06031c40481c680ff08f404b405b80be002cb5c91bb00b6414400b80130366009c04b865b02fa2ccc9608bbe80bf002cb5c8027006e00c461f8b7d29aa002c8dd8027101a00ecb5c805f0582072c3f5405f802e004c04b8bcb180e2cfc9d094f68077009c04b8031002e004c86589f12b7e2f2c53c8291180e2f8461885830baa00340d988cf07fa4ee414a8827146a28dc0498e2911ce249c30a8619035e12f4458400d91420c5a005c02701ae002c7918877001a20b404988a1003a008c0e593c68047025c00e8617006209cc01380bf006e49fc402805f0609003606b800b1e46003443b8027017e456c01b80970062005c00981b3119e0ff495d8a3911da) (ReplayFast.packedGroup 6 0x6cc00588c5001a139400b8013103a3c5440c8d97023a0e64b63863d111e129c9988fb310f6498200dc01b0042082c5bf4021984e006e049800d09ca002c00b8013003611740d9820b16ea2df483786691b2e2cac0168e770bba10240758a7c803705b45bc400d816a002c006801b05c600840d98023004e014402090d70c62489496d804700ae017c03b908b1ae2019c08093530b86311c418805a80ef01440059225008e355c21c84591bf213442b193330b8e347c56192b326fd019e00587950722207c381908b1ae2081408093530b8619548d7405f8082002c31882e321ae437401394be80b71a5c04685630466347c95040578016010417180270c62435c86e801d278e06cc00b8013005a102400582e3008218c486b90dd244a575c00e92db00a2015c9ff87950695015e0d98017002600b4204800b05c601041c8881f0e0618c486b90dd244a575c96d805116c608440bf896f1b4e323451986eb01c212dc3f140418082002c17b927e80a3002c1cc8e9c8083002c41287312779009e0058e0b1e3a22e405140238042442400582f728ed00860058157115a3e84010401b87f2002c0d9801b17ba008c72983910c622f9440f801d25b6009c5f0923f0f2a00dc42e8a3112ee00ec15d80928077002c1c89492806f195432d82510125009e00580231ca6006c3188487247d008e5b888051e5e007200dc02300150036005800d00362f74011c01121ae563200dc00b0036484c78e8aa311724f3200dc00b00360e449bd802308ba5032011c00b05c6006c1c2801707220e6c1cc80130366008c00893d910f64f12011ca4726f9006e0058ed1103a3484462937c801b16c4005869d001a0e1400d82e31da22a8c67b8cf5272221dc0d98027012600dc01180be806f16c434e80270126002c67b83851da23a74551939119ea21dc93f81b3003a0b8cae281b90bb20e740ea81d92542342c0368459068e03640828077155604d41898d3c804f002c67b83851da2005c74e8aa319ea49fc40f947d001206e40408e07073a075422c8d0a804700741ad8795297d006e79783f90366006c0118057003a002c00683851e4a2f94449825b100a2dc401389bf1462112c5f183f5106235c47948092804f0b74013403180160e1477f8f250e5e07940558fa91faa08bc25791cf1ec614e40c1831b1e5a13641584023802e03d4a05401ba47e0fe400e800b001a3f3c5f28893003654345a98be114c206cc3ca8a4f146628c451a8d9f12ee38a4aae9033057a401c0118027812620c45f1402384b6005c00986170259006e00e800b001a0e1491f8ecd2b1900362d8800b001a4c5400e880500362dc47aa825d247d006e005932f262a00743a7957b224e440c06684ff0b550036016800b002e004c406800d0036008c41388251a420d3c0138409029d009e049802d0b62265a011c00b05c600b49bd93cf003a1a7400b801303664b6caeb80e30b6e051200dc02d001a005c009825b101a2d4c02b8b3301d60fe4160400d802e004c12d869d001639341cc8e9d00ae2ccc071800d012620b4413950725b610244e08860801b002c72683991d3a2f9400b801314e62484519800d0366221c47f400d80160e6474e80f902062f7a005c031004e051c011800d1786006c598800b005a038c01b80310b662dbc00b8013101a127404d82c0803700340118bc3004e2f3c01b8b6f0036025c01880410366094c402801d27022efc2ea88270076580c04940418036010445090ca8083008c01b831716dd00d601c8c068047203401182c102d20102011c0411012008c005802d012e009c94d804106a2005c00983bb07ee006c11b800d0062301461a925d14ea2b1447f81451b622cf45198a31147203a40738921125e23b41d689b103a64e045ef85d504321e540b04023804600340864023801600dc00b80230036003401895bf1949008e005802d012e009c94d804106a2005c00983bb07ee006c11b800d0062203412d802311fe05149ee8a33146228e403c80e901ce36c4497880511da26c41d6801d03a656fc028803500ae1c1c7e14035924200d2028c8ff147223b41a883bb136228cc490814501ce03a41fb92550069010600d800b005a00dc02894fb008256fc5bd4051801600b401b800d002e004c1fb801b012e01445bd805b036656fc0a4405b806e00345ba801b0016025c41695bf24b10106005802d006e00345ba80271702006c04b94fb27022dc402d80410365016e01b801b27022dc4006805a80a300dc0068b75001600b400b801307ee006c04b880d00a20b04416925927022dc402dc9f100b62df2028c00b006e00345ba80271702006c04b814927022dc4020d11913e22df200dc00d006e005c005802d004e025c0188013003606cc12983d50082030461b88510d9602fc12d88ff06b20bc40149045146a28e40c88a5116f638a4476871d218a437c1de857b22e224ca020c0170026006c0d9800b001a0f540188253005a009c01b809700822dbc5e18b5111fe0d4c51988651b4e1cbc04882050b3d010600d81b3016a003401b800b005a009c018958b00822e0404a87e71b62484c3978bee808300340058027006e00c400b8013100a007441380930652005c00983bb006e002c016958b0036000c0d9800d07aa00c41298097101a196c0ae80cb1c6e41144848a331462)) (q (ReplayFast.packedGroup 6 0x139400583911a9a005c07a8157006a44bc0c9808f019e05dc26d8083103e1bd40d98013005a1024004881d10ee3b74518892f010a076c0f8806f1e8246549b64009806a02d400580110722005c0098655008e015440e881f0b8617140ab863110ee06cc32d8037012651f4004912f09b61bd40c98831298a00b409a8789081231ec0698a310b4e24bc8ca80852929011e008800b21ae010461280470c624df202ac00b0022435c1394047801625ec0084041806a002c00880b521ae0e4400684e5002e004c3718041046e017c3a9807900ae215c96d80470caa09cc01b85c3001230a47c185170c9a3a7c51980cf1f02217c01683f50156422c41b806d095e1ddc8cf802a808f011c01a800b0022435c0068055185217bc00880b5006a00342728041046e1b8c02f8753002e015c03c800b21ae215c96d83911d3e033c02d8793026a019c4eb8d0310c24d6c1fa80ab211601b425786530626169a033c035001a139402082370dc6017c3a980b500b604d429480570f3e1e843c98079003a004401d80930016435c02a8c290c2e2a0400b885725b60e4474f80cf008e189c0db86a719f206a43cc861d051601bc25785a70dbe0c4c18d807303ae0b5423d405b806a00342728041046e1b8c02f875300f20074008803b0126002c86b80551852015c42b92db06b5015601a800d09ca010411b86e300be1d4c00880550076024c03c800b21ae015c42b92db003a011c3ca885d1466145c30b8ac080ab00d400684e5008208dc371805f0ea601e4005801121ae015c42b92db00aa007402380430e2e005c0098c0b14d2300c3ca85830bde016a02bc00b00220e444068e590581015601a800d09ca010402387170016004486b880d0b6217741398057058243c402a802d138602844158c8d040a125493a40578016004405a90d70b6200d400684e5008208dc371805f0ea601e413984c1008e177402180570e2e0e4400b885725b6228c4cf84f1092201fc0338a332576500c9ad83f50a520d1c36f81f511c5019e006803509ca010411b86e300be1d4c03c801d00ee598c2d884c1008e177438b806680ff003402385dd0082010c26087170016004405a90d70b6200d427282370dc6017c3a98079003a09cc03b96631146267c27884910722005c00986090b5a46541978903005901e605a8011001622e41f0848c80ef1b8c005801121ae00d47c18c2910ae16c400680410e2e49a4139876a80cf248482e910d106204d202fc00b1ace004202dc85d01fa28cc51a8a37134638a44738577200e2392023c047006a1b8c02f81b327ba002c00890d700ae2cec4438795003a019c1ad809280af010411b86e3006a02d4008800d09ca002c99787ef0ea501060058011016a435c1c8800d09ca016c0208d570c62207c02b8077019a04e451d804b04c246f410d40778022002c59480512bad019e05a801128fa00ecaeb40418dc6016c02f8041036600d49ee800b002202d486b800d00ce21dc45c8e130baa2cec3f7937c80cf002c6ab801080bf002c0ab801080b7002c00883911cb21b8c01a800b0022435c1c8800d09ca06cc0208047003a4b6c40f805b0ea62d8c5ad803b1582185c049405b801600441c886e30366011c40e803521ae4b6c00e8041001a04649be92d10126185c560942680af00440058b5728ee01463a384e8808f002c31880108083002c00883911a4219540d9800b0022435c1c88017103e002476b954524a100e6071836c806b002c7298011802202d2013c3391675008e412882b25b5004600880231af60072011d1270023004400684e50016005c009872f02464cbc01188771172230c456801d0366009c6a690fd10c60d3c1c29425193600b425b88052bd658c45a582c70b0617bc02182a509e5009e008800b0e5e048c997802310ee22e400e88ad0366009c264802c804f09cc008800d002e004c76e8a331b4e24844028b7516f22cac2ea8d631df9008e6748011802220c4008882705e9006e4438ac0802302d440680230582208c00e93a70036004434e880d00460b040059089003a009c01c8035005a393400684e5100a39fa01cc01111264982013c0930022007430b801b0d3a09cc006800b101a008c1609089004e00d49d392611e9a468201ac00b1d7e45143614027901a008c160801b001a13940168035003600b40498011003a185c34e82730016203401182c1211200342728125124220144ed966921c218349308e4d1695008e00d8011001a005c0098023005a1024013801d100a21f45ba892916f9009e00b8013004600b4204801b0126004434e800d09ca002c1d48825262a4e9409a80b3110e2164b018c088047024c008865b003600340058cf719ea4be400e88770c2e4e9c18c8f4d24c1006e005802319ee00749d380930022002c0118cf7003a185c67a887725f2006c0d9865b001a009cad38ac12849009e0d9800b19ea21dc67b801d25f2024c05f879506b5008e008869d003606cc005801700464c549978f150392007438188c3100a39dc1244023802e004400d81b3005a024c32d800d09ca002c00996c7023641ec470854101b252d425986750046007443e883d27b1008e00b80130812002c1d488251a4204d41a790d310cd008668b801c803716c400684e5001620ac9c8802d007230f2008c01b030202d4008883908ba) (ReplayFast.packedGroup 6 0x3f645d80fc82d30124018826c82c7087c8bd834904ca068c1678430809f013c0064161804e487408f404f86ba013a08fc11f18ce017a0adc22d0739055e0d882ee82ab0f8488a41439a8641420a0c0cf2d3e1ccc70b84af094e01bc0418221035904f63878141027a050c34186c70f2e085446984bb0dcd054e6eb942a82a320ac009414fa15a004a0a6c7110e1a01ca0a5d245002505260418fa725c209dc6bb4147a7c656b41a341458e020d0469a8ff11e2104567b681270b522c2c68685c31c3a13842c586be8213042433e8dd70d0219fc09385a90b4e34341b7814526be08a408992c303ea0a02010cc5b094e316c8a68541022a45dc0b881f5004101e618f832303f601e20a2cc6f27563db209fc4a70db102f605e8fc30109026606082ff013104e6b3f8b630e562f9209ac82310564c1a096d2af002503de07b8b46825715a40864127824e252c17c412783f207ac3bf86fc824b19542e141239046009208fcc6500ae0d64039411d8fb214b43ee411b99f60b646ca411990fa0d6a077c73301dd04562fa8650822717d441b40158bea0052087c5f50a3d04362fa8518821717d40ad40938c6e024a084c6770125041631780928053103c01440e5a27a0392081c8870da504060519654811302249aa40ef815203ba07fc89d0cf503f6035909a81f34e1c2cd40f79136011a07ac173008d03ce051938c81db2b9402340eb911606ba073c0e7087903a6924804681cf22bc10140e18e661d6a06fd47b008d03763238dc281af1de4b5040d589ca35e2069d319008d03468d9801281971fec5e440c98e1a1ba2010d48700410026004819e818f002410b404d80120132061c0090e3103060048998817f002416140bd8012178a059c0090c4502b600487b2814b0024a0840a380124c9a050c0091119027e004845a813700249414071801201c204bc0090f69025600483a0811f002462f408b80123daa044c0091f3502160048e7c8103002455d407f80123c9a03cc009074501de00488ca80e700245b24067801230aa031c0091509017e0048bd080b70024468405780122e7a02ac009189d014600488c8808f002462a404180122f9a01dc009181900e60048b44806f00243aa403580123102018c0090ea100b60049316804f00248da8b9f2d462f42012c0092515008e62587f90025008605e80b0803b477c910401780124a2c090928880270024624401198b6150406f9189243a428c84a400d80122afa005c00911960392004c80d0072002441582c08013008c016800b016a00e44128011002e008407a8037001200d486b800d0026215c20492db10c228cc49080270062008c0168035001600e4412801121ae215c96d8009002e004c2048861146e239c5198921003a0094049800d0c2e1cf46d293dc8063008c0168035001602d401c88250022435c42b92db0012005c009840910c228dc473801d004a024c01080f5006e00342728c03181602cc8354023801602d401c88250042004400b80f5006e435c00684e52d7200c4a3b8025012600e4412801d0076185c0048023021e26fa011c011016a005c01080f5006e0034272803b0166008c3c98ba900160e4401c96b921ae00c45538083004a20ac34881b3012600d46fe8a7f096e03640b19458807700e401080b50022005c07a80370016435c00684e52d7200c4412937c804702d40088021002e03d401b800b00725ae486b800d09ca00c4412937d004a024c0058039104a0074008882b036600d486b802306b500e6010801100765a5401d8041002202d400b802101ea00dc00684e5007202cc01a8135004a024c00489a1008e007456f861700c6311a023c011016a005c01080f5006a002c86b83911cce0b4201dc039006a04d40128093001621dc45c88ad00760072020c039006a04d4012809300220084005839100f21cbc8ac801d1a8e21dc01dc35b036500e6008800b21ae309a012c0110016435ca728831004a00d462340258016209c00e882d016a003427295070022005c01080f5006e00d486b8025007220c48c8813506aa5ae40188c051342281201cc025001a160c00880b5002e008407a803709ca02cc01a800b104e435c41692db2a0e00241c88013005a102476e8a35106204d461980510e5e540c2d084b709d61ca45ab8039165100964188827003a1d84006871b105a541c01b8035026a28146044021804200ec04940218082008402093c7008200dc603800b002202d486b8c25001a175401a8c3f0b0600242ce84e50d921fbc0288079167e54345af801d008624e430b90e113b627644d189771f22273c01285fc80770104a0c4037802200dc023803b25a1011e0208035006e30fc0058011016a435c6128631003a055c0d98391103a21dc004800d09ca005c0498617187a01540238c5b159e2cfc7a08f7913ae340c40093751862014436f81f50229015601b800b002202d43188391103e00d486b800d09ca01b403483dd0dae453408d80ab29361d4a023c00b00220e44023854102f5011e0058011016a18c400e8041006e16a4067806f095e4f1a01bc00b002202d40ab81b30722207443b8631103e002401a800d09ca005c00980f51a9a44bc0c9802d011e05dc2048edd019e1bc426d86f51462020c497808503b607c40378f41006e20dc18990310eb900de05a8011001a))) (q (q (ReplayFast.packedGroup 6 0x2ac257863d233e16b42a380830a1e1b7c21c831b08f211dc0de800e827300941bc8eff05f1047601284af094e1b5408e4093804a0de477f80ab095e024c2d34069804a0de403483df28f25414183412f804a3e9c6bb806d01560f740fe88c70f160c0451082b3290649940a487271bae327c2d2896523f20f42096c0250bce0de477f80ab0f1601b4257919f11de04fc080851303d200ac21c81ba82470614012411d8106499208dc15f004904560498dc281130094044868482270c3c0124111883a454a084c40d021100ce0198fad053d02f63fe80bc821b031c53d91a280fb01f4021820f058a1bb2006c5a7095e34342d481150cfa00341b7810d0ede0a743ae919d26bd043e802805c821319bc430400d801a0422010c00d004103de00680f68203003408940df801a037a011c00d0045005e00680168017003400540ed801a03b207fc00d22ad03d600680f481a7003406940fd801a040207dc00d291d03e6006950a81e7003407940a3801a028a078c00d236d03a6006927a81c70034074402d801a00b2050c00d0141027e006809e8137003404d40dd801a4d6206ac00d2691032e0069288818f003499f4025801a0092045c00d011501de006807680a300340284047801a011a061c00d168d02f60068bfc8173003462140b3801a30b2054c00d17d1027600683f080ff00345b3400f85f6003a02ecc4b001b209404e80b5001a04b44ef88bd002602d4006805d00fe229c4ef86bc80ff048c02ecf5b00ba081c05a8155001901c612e80b480bb02d402e86bd001a081c23e837914823bfc0fa82a9015501ae21c814680bb02d40358efb0d7a0174038820713be290405e882510524144423807f146636ac40a870304ea04e203fc07100fd01ae35e806b013b20940a54089823608cc67d407f81f64d12035c00d07c234a202ec0b5001a209445f86bd13be491202dc37b2101003600680b480631e9470d402f823a01743ee400d80fe20949228823104a004c006882507022f3200ac057058200e416b85790075003600a909f0c8e45344118015213e037400a800d20a22094018802f010a01fc84f8647019603545078d0307ae01aa017c01507d20f9c86c8015213e03f400a909f0c8e032c1eb807f00b64a14017405b802a427c32380cb018600341f483d700fe00c441285a7161614ec0e28c4d0d7e195404e402f802a427c32380cb018614841dc807f0062030440a8a0f1432286c6818ddd11da3f1c828802f011202a402d8bd514f62f0a02dc44d00b6113a054c815141e340c2ad948a81132cdc53d8b4880b706ac0ab402f98a629ec605400d9046209400a909f01ba016c00a83d707aa427c32380cb077201fc0189051005e02a404480b3001902a6042881502e2283c6818d4317d603fc5ea408997d61c7c61d405b802a427c04480fd00b502261f483e721b1016e00a909f0c8e412c2d3884b01c90056412882300b601fc00a8d09255d016e00a8161091a5aec02d4015904a0054520812c80d72bb4613402f985e02cc5e34015904a208c626802f1e1e00540429051105201fc018808900d61dec570905110520054054406b9e1e021403580a9102901ae38184172cba0dec05c806b17c102a65078d0301f64d32044cf0f010a01fc01880a9102a283c6818c27267a050a00ac015105200bc787807f0062044482580a9019e2c2c2d381c501ca211c04486bf0caa375c063809d1899031ea828d0d23520524041822d006d02765da809d146636ac097409da0222f32044c53b01f100568288829005e3c3c03f80310182038c2d480cf018e11146268f0f018216a406785a70112343425791a90106043c3818015102a02745078d03269902260608089146636ac06ac81501aa1c0c05c841681c700bc78780c120a220a403f80310222031e0548815141e340c0638c4c81531c0c06180a90271031e604933d14f500be03f8031179a03c4414914d009203040638ba316922fac6088bbd01c633cc0178973188a286c6f6948b16d2050403c40c781e24534060905100fe00c4063848d00f2211c0678fd50e06058a063c0f1018e4534060905100fe00c408880c302c720545078d0303bd0586957807e81e303c4063412f902a1fec59e85f317bd03c603f914d255e169c82580cf022234346bb8d511faa12bc0fe8095063a03e412b90f902920632063c07f229a2f3401880c71052414462680b3810a309c1ea8d430cb628cc5188a37016624746d3897711ce3f1c3fd8259167a2f7c5cb81c7176218547e58e6d21ce113c2298901057221e206ad6771029031e042807f006220a424683d500b61dec8288a4b00f2025406781dd1faa1c0c3968815018e283c6818c7f1a8656c2065d09f07ae1e1425783eb0b5900c6411807f006208ec0b6864702c20d3c41480dd00920aa40f6816280d71c0c74880d4806305b4323803102c20d3c34280cd1e1e01ac0f685ad094603c40588195025e093c0e6406b82da01fc0b3800d06e61fec5ae4031945e01fc11d803103f605cc1ba80ca806305b4035806d069e058403f823b21b201240b7816b14be35dc024803102d209a411190bc82e701fc11d81fb02e31fec59e416f82c23c3c41280d082db01fc0b0834f213e3c3c18f831d019e01bc0fb823a82d718fc1a788bb02d6427c18f8855019e11120b5c63f229a) (ReplayFast.packedGroup 6 0x19a00cc00105ae018c016812d025e046c02b80670136006401c407b80021dbc0658e2100e6111c0204063800202bc0094019800200b4059807306be00d4108843705821f1c20483311f6a25bc6d380130f3e1e8468d8a330ede438c710807b0082258438b801880230044066405d8002018a023c04700031fe4000883300b9016e04a8d76804b016c01240d1a33e0092067c727004901e603c8024819b4534012402180420092008c0110049032e2218024818f06ec01240c385fe009205fc25d004902f6b328024815702ac01240bb9166009205bc189004902ce2f380248153073c01240a181ae009204ed4130049020e041802481334b8401240959f4e0092049d69f0049024605f8024811b51240124089a4ca0092043d313004901fe04a802480eb4d8c0124071a11a0092035d0970049019677f8024809f385c012404986f2009201fc0cf004900be1918024802f07f4012400583f60092001c37b004900060008003002e001441580d0800b005c000802f0009005e01f8001002e00b43fc811b01c500fe05a8025007e00b412e812300022e6c1b18b40807f02d40128003005e039c000834f02223bfc04380cb1166013a017c0b5004a097406540038002000c00280b5004a0004001802f004e0d3c01681fb293e22cca8280f11442033c024808305ca0272001c0b50006000401f801680b30744035403f8236032a019c08d0f6e0a12018c025038637d2001c0b5004a000c00080ef0059000e05a80030066000401887870049000e05a802d0066000c0a0803e806700cc064802c80670004017803300631fe40184033804a000c0288033005a541403491bd016a013e2578f41027d00ce01288b3005900be01280710059000e019802f0066000400187f900fe0d8414b4031852e0d8c0614003800600c4016403380060004019834f000a009439b822716264782019c0b5004a000c000834f1dfe00b453580aa802f1fe403f83770185000e0018017005f02d40128001004e319c12e804e802f000c0008017000b1fe4512837300fd000e00087f90006030c1bb836300fe005c14b4003804a1fe40008003052e0d8403f85e70059000e0128003054e02d2001c7f900ca02d40128017015202cc2f680891e1e03a48de802d0006037404984af137e169c4bb8cb080031fe498080010ff200bc07980a080031fe498087f9291a00bc12580f9137602f40548725005a00cc14b80d5028e00048d185db1459000601280a90e4a092c0008a331b4e36ac79b8e330286205406c80b5018603b412e914d0b8a012c71f4001804a02a439288611a86217c32a80b300ba1e4c0008e33102a02d406181d101da03340a991cb0b8612bc3bc827b0f710006089855b20a60424002899d0e4624d4487885f0f2621e46a180a9142e283c50c8a1b1b56346c4ad8c7f1bba23b40488f3712a6081425b921500fe012c1048059144a0bc403a89f9077a000202cc0250226036405985b10e4a0eac3718437026e030c05f804301b63fe47ba88d70fa2124c0008059017500ce012802d0ff203e44dd80bd01521c94125948d005e1b8c193805b00fe0abc0198a25018e02dc1788725141e340c829855b0212350c03d8947013102de0128ded016a0bfc05f4099942e36ac68d8dbd00e900ce012824b0066468c04c8669102a283c68188e91d562182019c02500b601fc054824b016e47cc07a8a331b5637b40a18033017d03d61fa885f1a861e4c0a280b2816f00941bc8d3f0376365406c820501ea02dc07b40f98ff200bc079c02d000e017206fc2fd005902f63fc802d005e484c05e40c9804a1ccc09840bb830e02ea037c025095e46f425380cf010601bc0fa92bd063a11c4237905e80fb0094b3284a0806300943968130800f1cb403e80070ca600c2005c025229a16a400585a6817320ac050407daade0092032c0650049014e0ac8024805f04d4017403f8ff20172017c025005a00fc04587f90172523412580c700a603fc4dd80f30e1a296c5198a35147202d46cf8dab1c5223b406486e701be26ec3868a25075601fc07e8a4313f20bc4107829b0a9a139c1df88f5005d014e3fc824b007e2894a4680b9011600b415780b500fa02a40298297020201fc07c80fb2072369c25b8a33024a3b82080c025005a1fe40804053804a1f1c090805300fd01f605a8741095a043a029c0250e2a092c04580531c660bfc0614053804a1c54512948d142e283c68d895b191a340c029810d021240440ae82ff0caa170c06184b70be601f2080c44300b9034e01282ff03f622cca4f800b0dbd00fe05a80250ff202e401f89bb0e1a03fc050824b291a00b4069829701aa3e047da8a33042236ac03f80df852609740548e330185034e01687f904960abc01f80a101fe02e44dd870d01a6050408040d38166196c42e8a331b56037c40a403f816a00943fc802d0bce01fc05c803f025e049c153800f234602a406190f1052d00fe01287f9005a179c03f82af0496523405c809b0166196c0698297007e36b476e40d3804a1fe412582af0166196c04d80b9005a179c03f8715025a034c09c88151ab6037206fc11b01bd051e057805c8287026cb4b80b2828300941bc8eff028202aa09bc02503860e3c09b4141895e01b43bb90d9027f00947ea86df03f600da007c025118e0de40e08eff0f16)) (q (ReplayFast.packedGroup 5 0x3949cf808705ad003e02380070002010400180570036017c0518067003e018430b800f005d007e0038001004200d438780030036028c16080a50f2a04cc42f40098002011c003800300360024008c833012d00263af802d000a02fc82a86df001220ac023800700020174010802d095e01043b387690006015c00d80a3006a0b04052879510be28cc5188d9f125e002c08285a500f2021c1dc82d7027a3a32004c001005a1d7c00286df092201ac38190550082006c00180bf004e00e403380851056001c0008021008e006c02f81b50b061d9c3b4800300ae028c01a82c1014a1e5442f8a33146e28e44d188e711da13d408b80eb1f960ba4314801e80070004009882b016a000400182d71066004a001c0470042000401a82c10f2a00b400d805f07820ff475b8023147223b400480c3007200dc039800300e2004201bc0070002008402f80a31ec10046003800301a602a404640098042000402382c1006a1e5400d805f1d6e28dc4738023001201040338583020601cc0578011010a0592004c00102a20022017c82f05ad002605a8009005a00042568013017a025486c4009816a001c01080470002019c01a82c10f2a00b400d805f014602ec0298073029a00e417881b506e2002408c955507820d3416b4009800e0004010804700a600e403984ad00ce017c051875f0026034405e80b70076293c51b8a3911ce23b400488430079006e00080131056000400980070002027c01780350082018c02a803701420b0405a8001008e008408d805b0072019c32d86170035019602480650139015609180b4805f00040098001005e027c05a84ad00f900be0108047000200d4160879500ce046405a8001013e12b408a9019019e2b2c0a74021800e000402a400d9006041a003c001002600340168833000d0036000815100190026000800900ce00e40408db6801f011ca74939e801b00040098833016a000416b802d058200d4010800f00be022c70a8a331b4e367c011807b0076000402f8063005a0b040658073015a00640068b0b0539003e000800f0025008600082d700c600b4160803500261dbc0658e2100e60104007805f01160ff4010803b098229ec4938a330182369c06180ac804300041608013001e017c01680cb00e61dbc3c982d700c6006402d806d002e2884006807f05461d743dc8020801b00b43b7805b002e28847c9806d1c42018c585800d0b4a00bc15183a70eba008609585c28033011c00080670042196c9628038801f0004016876f1c42018c1608035003200ec04d80010ede388402080cb00e6046c007803921e2015a04dc001008e00ec33480410252) (q (ReplayFast.packedGroup 4 0xc02f811f07820bc454980291fd226244c3898504de369c4978d03233633ac66f8e8d0ab6104406c82050276029c4018099009a041c24080830161000e00580b50006001c01692130236016c0368017017a1de4044913d00dd002e00380470002002402b82c105ae02e403380af0cb60d0c76e4009808e00040068047004200040038003001e0b5c004801100ee0b0402f83fd078202bc002807300821ca401680b9018600e40218371006e26244c283cb1a0635bc53d82050076016c0058045017a16942888b0b021601d42654011800a003c004804b016a000c024802d0062019402c815b023a01f2007c00700020b5c028800f00be02d40108001008e019c00480410b060b0405786170cb60044047829480230004057802d000a0064039400f800e00b403480b5005a02ac03690ad000a027425780d1001e10e42d380c70a6e00aa007c00300da00ca004c0df0005001641580030002011c01687330126001476390ad0012021c01f800c801302d40008003015e00b404980c900be42b402780250e6602fc2538091002a447c07080c50eb20072001c0b50002004c00380470002000c00d80111056008400380470002002401680bf00720a4c00780050006006c02f80a3006a0b0403b80a50f2a217c5188a230016016c308863d017a) (ReplayFast.packedGroup 0 0x8c419882b000e0084023800105ae00b4002807301720b0400480570812))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  intro h53 h58 h108 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u58 (R u57 Z2951 57) 58),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z3827,Z894,Z894⟩,⟨Z1540,Z4123,Z1540,Z1540⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u71 Z303 71),Z3269,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3931,Z1041,Z1041⟩,Z1640,Z2415⟩,⟨⟨Z519,Z3385,Z519,Z519⟩,⟨Z1204,Z3995,Z1204,Z1204⟩,(R Z1847 u108 108),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z686,Z3610,Z686,Z686⟩,⟨Z1406,Z4059,Z1406,Z1406⟩,Z2025,Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3104 u108 108) u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z3873,Z928,Z928⟩,⟨Z1571,Z4139,Z1571,Z1571⟩,Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3291,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z3947,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1722,Z2448⟩,⟨⟨Z552,Z3437,Z552,Z552⟩,⟨(R (R Z1319 u89 89) u122 122),Z4011,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1905,Z2662⟩,⟨⟨(R u71 Z727 71),Z3653,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1423,Z4075,Z1423,Z1423⟩,(R u58 Z2137 58),Z2824⟩⟩,⟨⟨⟨Z141,(R u58 Z3177 58),Z141,Z141⟩,⟨Z973,Z3899,Z973,Z973⟩,⟨Z1597,Z4155,Z1597,Z1597⟩,Z2368⟩,⟨⟨Z451,Z3307,Z451,Z451⟩,⟨(R u7 Z1124 7),Z3963,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1754,(R Z2484 u108 108)⟩,⟨⟨Z596,Z3500,Z596,Z596⟩,⟨Z1365,(R Z4027 u53 53),Z1365,Z1365⟩,(R u70 Z1949 70),Z2685⟩,⟨⟨Z781,Z3719,Z781,Z781⟩,⟨Z1485,Z4091,Z1485,Z1485⟩,Z2214,Z2856⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3234 u59 59) u61 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z993,Z3915,Z993,Z993⟩,Z1622,Z2388⟩,⟨⟨Z481,Z3327,Z481,Z481⟩,⟨Z1163,Z3979,Z1163,Z1163⟩,Z1795,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3550,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1384,(R Z4043 u53 53),Z1384,Z1384⟩,(R u71 Z1991 71),Z2764⟩,⟨⟨Z856,Z3763,Z856,Z856⟩,⟨Z1520,Z4107,Z1520,Z1520⟩,Z2234,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u58 (R u57 Z2955 57) 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z3831,Z900,Z900⟩,⟨Z1547,(R Z4127 u53 53),Z1547,Z1547⟩,(R u125 Z2310 125)⟩,⟨⟨(R u71 Z311 71),Z3273,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z3935,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),Z2420⟩,⟨⟨Z526,Z3403,Z526,Z526⟩,⟨Z1213,Z3999,Z1213,Z1213⟩,Z1852,Z2650⟩,⟨⟨(R u7 Z695 7),Z3616,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1410,Z4063,Z1410,Z1410⟩,Z2035,Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 (R u121 Z3138 121) 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,Z3877,Z935,Z935⟩,⟨Z1579,Z4143,Z1579,Z1579⟩,Z2345⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3295,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1097 70),Z3951,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1730,Z2459⟩,⟨⟨Z559,Z3446,Z559,Z559⟩,⟨Z1328,Z4015,Z1328,Z1328⟩,(R u6 Z1918 6),Z2666⟩,⟨⟨Z739,Z3660,Z739,Z739⟩,⟨Z1436,Z4079,Z1436,Z1436⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2836⟩⟩,⟨⟨⟨Z189,(R u125 Z3187 125),Z189,Z189⟩,⟨Z977,Z3903,Z977,Z977⟩,⟨Z1607,(R Z4159 u53 53),Z1607,Z1607⟩,Z2374⟩,⟨⟨Z459,Z3311,Z459,Z459⟩,⟨Z1132,Z3967,Z1132,Z1132⟩,Z1768,Z2541⟩,⟨⟨Z607,Z3508,Z607,Z607⟩,⟨(R (R Z1372 u89 89) u123 123),Z4031,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1958,Z2689⟩,⟨⟨Z789,Z3733,Z789,Z789⟩,⟨Z1497,Z4095,Z1497,Z1497⟩,(R (R Z2221 u108 108) u123 123),Z2861⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 Z3239 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z3919,Z1001,Z1001⟩,Z1627,Z2394⟩,⟨⟨Z493,Z3335,Z493,Z493⟩,⟨Z1172,Z3983,Z1172,Z1172⟩,Z1806,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3572,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1388,Z4047,Z1388,Z1388⟩,(R u71 Z1999 71),Z2768⟩,⟨⟨Z870,Z3783,Z870,Z870⟩,⟨Z1526,Z4111,Z1526,Z1526⟩,Z2238,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u58 Z3065 58),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z3859,Z907,Z907⟩,⟨Z1553,Z4131,Z1553,Z1553⟩,Z2329⟩,⟨⟨Z315,Z3277,Z315,Z315⟩,⟨(R u6 Z1067 6),Z3939,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2429⟩,⟨⟨Z532,Z3422,Z532,Z532⟩,⟨(R u58 Z1289 58),Z4003,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z1881,Z2654⟩,⟨⟨(R u7 Z706 7),Z3620,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1414,Z4067,Z1414,Z1414⟩,Z2054,Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 (R u121 Z3148 121) 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z3882,Z945,Z945⟩,⟨Z1584,Z4147,Z1584,Z1584⟩,Z2357⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3299,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1103 70),Z3955,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1741,Z2465⟩,⟨⟨(R Z575 u108 108),Z3469,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4019,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1924 6),Z2676⟩,⟨⟨Z751,Z3680,Z751,Z751⟩,⟨(R (R Z1453 u25 25) u61 61),Z4083,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2170,Z2840⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3199,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3907,Z981,Z981⟩,⟨Z1611,Z4163,Z1611,Z1611⟩,Z2379⟩,⟨⟨Z468,Z3315,Z468,Z468⟩,⟨(R u71 Z1146 71),Z3971,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1777,Z2579⟩,⟨⟨Z613,Z3514,Z613,Z613⟩,⟨Z1376,Z4035,Z1376,Z1376⟩,(R u7 Z1968 7),Z2694⟩,⟨⟨(R u1 Z798 1),Z3746,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1510,Z4099,Z1510,Z1510⟩,Z2226,Z2869⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u125 Z3252 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z3923,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1631,Z2399⟩,⟨⟨Z503,Z3372,Z503,Z503⟩,⟨Z1181,Z3987,Z1181,Z1181⟩,Z1823,Z2626⟩,⟨⟨(R u70 Z668 70),Z3578,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1392,Z4051,Z1392,Z1392⟩,(R u71 Z2004 71),Z2782⟩,⟨⟨Z876,Z3789,Z876,Z876⟩,⟨Z1531,Z4115,Z1531,Z1531⟩,Z2242,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z3863,Z921,Z921⟩,⟨Z1565,(R Z4135 u53 53),Z1565,Z1565⟩,Z2333⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3281,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z3943,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1705,Z2433⟩,⟨⟨Z548,Z3432,Z548,Z548⟩,⟨Z1309,Z4007,Z1309,Z1309⟩,(R Z1900 u69 69),Z2658⟩,⟨⟨(R u71 Z720 71),Z3645,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1419,Z4071,Z1419,Z1419⟩,Z2062,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3158,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z954,Z3886,Z954,Z954⟩,⟨Z1589,Z4151,Z1589,Z1589⟩,Z2361⟩,⟨⟨Z437,Z3303,Z437,Z437⟩,⟨(R u7 Z1116 7),Z3959,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,Z2475⟩,⟨⟨(R Z579 u108 108),Z3489,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4023,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1941 70),Z2681⟩,⟨⟨Z761,Z3708,Z761,Z761⟩,⟨Z1481,Z4087,Z1481,Z1481⟩,(R (R Z2193 u41 41) u59 59),Z2845⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3220,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z987,Z3911,Z987,Z987⟩,⟨Z1617,Z4167,Z1617,Z1617⟩,Z2384⟩,⟨⟨Z474,Z3320,Z474,Z474⟩,⟨(R u71 Z1153 71),Z3975,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3522,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1380,Z4039,Z1380,Z1380⟩,(R u7 Z1976 7),(R u125 Z2728 125)⟩,⟨⟨(R u65 Z830 65),Z3759,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1516,Z4103,Z1516,Z1516⟩,Z2230,Z2881⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3265,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z3927,Z1032,Z1032⟩,Z1636,Z2410⟩,⟨⟨Z510,Z3378,Z510,Z510⟩,⟨Z1191,Z3991,Z1191,Z1191⟩,Z1828,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3593,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1402,Z4055,Z1402,Z1402⟩,Z2017,Z2786⟩,⟨⟨Z884,Z3817,Z884,Z884⟩,⟨Z1536,Z4119,Z1536,Z1536⟩,Z2285,(R u58 (R u57 Z2947 57) 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u58 (R u57 Z2952 57) 58),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z3828,Z896,Z896⟩,⟨Z1541,Z4124,Z1541,Z1541⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u71 Z308 71),Z3270,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3932,Z1043,Z1043⟩,(R u1 Z1644 1),Z2416⟩,⟨⟨Z521,Z3386,Z521,Z521⟩,⟨Z1207,Z3996,Z1207,Z1207⟩,(R Z1849 u108 108),Z2647⟩,⟨⟨(R u7 Z688 7),Z3613,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1407,Z4060,Z1407,Z1407⟩,Z2028,Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3132 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,Z3874,Z929,Z929⟩,⟨Z1572,Z4140,Z1572,Z1572⟩,Z2341⟩,⟨⟨Z368,Z3292,Z368,Z368⟩,⟨(R u70 Z1091 70),Z3948,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,Z2453⟩,⟨⟨Z553,Z3439,Z553,Z553⟩,⟨(R (R Z1320 u89 89) u122 122),Z4012,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1909 6),Z2663⟩,⟨⟨(R u71 Z729 71),Z3654,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1426,Z4076,Z1426,Z1426⟩,(R Z2139 u41 41),(R Z2830 u53 53)⟩⟩,⟨⟨⟨Z161,Z3178,Z161,Z161⟩,⟨Z974,Z3900,Z974,Z974⟩,⟨Z1598,Z4156,Z1598,Z1598⟩,Z2369⟩,⟨⟨Z453,Z3308,Z453,Z453⟩,⟨(R u7 Z1127 7),Z3964,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1757,Z2485⟩,⟨⟨Z599,Z3501,Z599,Z599⟩,⟨(R Z1369 u89 89),Z4028,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1950 70),Z2686⟩,⟨⟨Z784,Z3721,Z784,Z784⟩,⟨Z1488,Z4092,Z1488,Z1488⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2857⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3235 u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z995,Z3916,Z995,Z995⟩,Z1623,Z2390⟩,⟨⟨Z484,Z3328,Z484,Z484⟩,⟨Z1167,Z3980,Z1167,Z1167⟩,Z1798,Z2594⟩,⟨⟨(R u6 Z647 6),Z3563,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1385,Z4044,Z1385,Z1385⟩,(R u71 Z1993 71),Z2765⟩,⟨⟨Z858,Z3764,Z858,Z858⟩,⟨Z1522,(R Z4108 u53 53),Z1522,Z1522⟩,Z2235,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u58 (R u57 Z2956 57) 58),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3832,Z902,Z902⟩,⟨Z1549,Z4128,Z1549,Z1549⟩,(R u125 Z2312 125)⟩,⟨⟨(R u71 Z312 71),Z3274,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z3936,Z1057,Z1057⟩,(R u65 Z1673 65),Z2421⟩,⟨⟨Z527,Z3412,Z527,Z527⟩,⟨Z1214,Z4000,Z1214,Z1214⟩,Z1857,Z2651⟩,⟨⟨(R u7 Z697 7),Z3617,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1411,Z4064,Z1411,Z1411⟩,Z2045,Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 (R u121 Z3142 121) 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3879,Z937,Z937⟩,⟨Z1581,Z4144,Z1581,Z1581⟩,Z2351⟩,⟨⟨(R u65 Z396 65),Z3296,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z3952,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,Z2460⟩,⟨⟨Z565,Z3460,Z565,Z565⟩,⟨Z1330,Z4016,Z1330,Z1330⟩,(R u6 Z1920 6),Z2667⟩,⟨⟨Z745,Z3661,Z745,Z745⟩,⟨Z1442,Z4080,Z1442,Z1442⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2837⟩⟩,⟨⟨⟨Z190,(R u125 Z3188 125),Z190,Z190⟩,⟨Z978,Z3904,Z978,Z978⟩,⟨Z1608,(R Z4160 u53 53),Z1608,Z1608⟩,Z2376⟩,⟨⟨Z460,Z3312,Z460,Z460⟩,⟨(R u71 Z1139 71),Z3968,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1772,(R u58 Z2559 58)⟩,⟨⟨Z609,Z3509,Z609,Z609⟩,⟨(R Z1373 u123 123),Z4032,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1962 7),Z2690⟩,⟨⟨Z790,Z3735,Z790,Z790⟩,⟨Z1505,Z4096,Z1505,Z1505⟩,(R (R Z2222 u105 105) u123 123),Z2862⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 Z3240 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z3920,Z1002,Z1002⟩,Z1628,Z2395⟩,⟨⟨Z495,Z3337,Z495,Z495⟩,⟨Z1174,Z3984,Z1174,Z1174⟩,Z1820,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3574,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1389,Z4048,Z1389,Z1389⟩,(R u71 Z2000 71),(R Z2776 u53 53)⟩,⟨⟨Z872,Z3784,Z872,Z872⟩,⟨Z1528,Z4112,Z1528,Z1528⟩,Z2239,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u58 Z3068 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3860,Z911,Z911⟩,⟨Z1555,Z4132,Z1555,Z1555⟩,Z2330⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3278,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z3940,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1695,Z2430⟩,⟨⟨Z533,Z3424,Z533,Z533⟩,⟨(R Z1290 u25 25),Z4004,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1884,Z2655⟩,⟨⟨Z709,Z3632,Z709,Z709⟩,⟨Z1415,Z4068,Z1415,Z1415⟩,Z2059,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 (R u121 Z3149 121) 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3883,Z947,Z947⟩,⟨Z1585,(R Z4148 u53 53),Z1585,Z1585⟩,Z2358⟩,⟨⟨Z421,Z3300,Z421,Z421⟩,⟨Z1105,Z3956,Z1105,Z1105⟩,Z1742,Z2469⟩,⟨⟨(R Z576 u108 108),Z3470,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4020,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨Z752,Z3689,Z752,Z752⟩,⟨(R u125 Z1458 125),Z4084,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2177,Z2841⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3200,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,Z3908,Z984,Z984⟩,⟨Z1612,Z4164,Z1612,Z1612⟩,Z2380⟩,⟨⟨Z469,Z3317,Z469,Z469⟩,⟨(R u71 Z1148 71),Z3972,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1778,Z2580⟩,⟨⟨Z618,Z3515,Z618,Z618⟩,⟨Z1377,Z4036,Z1377,Z1377⟩,(R u7 Z1971 7),Z2696⟩,⟨⟨(R u1 Z804 1),Z3756,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1512,Z4100,Z1512,Z1512⟩,Z2227,Z2875⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 Z3253 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3924,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1632,Z2401⟩,⟨⟨Z504,Z3373,Z504,Z504⟩,⟨Z1184,Z3988,Z1184,Z1184⟩,Z1824,Z2627⟩,⟨⟨(R u70 Z670 70),Z3579,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1393,Z4052,Z1393,Z1393⟩,Z2005,Z2783⟩,⟨⟨Z878,Z3791,Z878,Z878⟩,⟨Z1533,Z4116,Z1533,Z1533⟩,Z2243,Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3100 u122 122) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z3864,Z924,Z924⟩,⟨Z1566,Z4136,Z1566,Z1566⟩,Z2335⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3282,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z3944,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,Z2434⟩,⟨⟨Z549,Z3433,Z549,Z549⟩,⟨Z1312,Z4008,Z1312,Z1312⟩,(R Z1901 u69 69),Z2659⟩,⟨⟨(R u71 Z721 71),Z3647,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1420,(R Z4072 u53 53),Z1420,Z1420⟩,Z2063,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u58 Z3171 58),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z957,Z3895,Z957,Z957⟩,⟨Z1590,Z4152,Z1590,Z1590⟩,Z2362⟩,⟨⟨Z446,Z3304,Z446,Z446⟩,⟨(R u7 Z1118 7),Z3960,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,Z2477⟩,⟨⟨Z580,Z3491,Z580,Z580⟩,⟨Z1353,Z4024,Z1353,Z1353⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨Z763,Z3710,Z763,Z763⟩,⟨Z1482,Z4088,Z1482,Z1482⟩,(R (R Z2194 u41 41) u59 59),Z2849⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3231,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z990,Z3912,Z990,Z990⟩,Z1618,Z2385⟩,⟨⟨Z477,Z3321,Z477,Z477⟩,⟨(R u71 Z1155 71),Z3976,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1786,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z630 u69 69),Z3540,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1381,Z4040,Z1381,Z1381⟩,(R u7 Z1978 7),(R u125 Z2735 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3760,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1517,Z4104,Z1517,Z1517⟩,Z2231,Z2883⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3266,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3928,Z1034,Z1034⟩,Z1637,Z2412⟩,⟨⟨Z512,Z3380,Z512,Z512⟩,⟨Z1198,Z3992,Z1198,Z1198⟩,Z1835,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3595,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1403,Z4056,Z1403,Z1403⟩,Z2019,Z2790⟩,⟨⟨Z886,Z3823,Z886,Z886⟩,⟨Z1537,Z4120,Z1537,Z1537⟩,Z2291,(R u58 (R u57 Z2948 57) 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u58 (R u57 Z2953 57) 58),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,Z3829,Z898,Z898⟩,⟨Z1543,Z4125,Z1543,Z1543⟩,Z2304⟩,⟨⟨(R u71 Z309 71),Z3271,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z3933,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),Z2418⟩,⟨⟨Z522,Z3388,Z522,Z522⟩,⟨Z1210,Z3997,Z1210,Z1210⟩,(R Z1850 u108 108),Z2648⟩,⟨⟨(R u7 Z691 7),Z3614,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1408,Z4061,Z1408,Z1408⟩,Z2033,Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 (R u121 Z3136 121) 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z3875,Z931,Z931⟩,⟨Z1573,Z4141,Z1573,Z1573⟩,Z2342⟩,⟨⟨(R u1 Z370 1),Z3293,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z3949,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,Z2456⟩,⟨⟨Z554,Z3441,Z554,Z554⟩,⟨(R Z1321 u122 122),Z4013,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1912 6),Z2664⟩,⟨⟨(R u71 Z730 71),Z3656,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1428,Z4077,Z1428,Z1428⟩,Z2161,Z2833⟩⟩,⟨⟨⟨Z187,(R Z3182 u61 61),Z187,Z187⟩,⟨Z975,Z3901,Z975,Z975⟩,⟨Z1601,Z4157,Z1601,Z1601⟩,Z2371⟩,⟨⟨Z454,Z3309,Z454,Z454⟩,⟨(R u7 Z1129 7),Z3965,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,(R Z2486 u108 108)⟩,⟨⟨(R Z601 u5 5),Z3503,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4029,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1951 70),Z2687⟩,⟨⟨Z786,Z3722,Z786,Z786⟩,⟨Z1494,Z4093,Z1494,Z1494⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2858⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3236 u59 59),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z3917,Z998,Z998⟩,Z1625,Z2392⟩,⟨⟨Z487,Z3331,Z487,Z487⟩,⟨Z1168,Z3981,Z1168,Z1168⟩,Z1799,Z2613⟩,⟨⟨(R u6 Z648 6),Z3564,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1386,Z4045,Z1386,Z1386⟩,(R u71 Z1994 71),Z2766⟩,⟨⟨Z860,Z3775,Z860,Z860⟩,⟨Z1523,Z4109,Z1523,Z1523⟩,Z2236,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3052,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z3854,Z903,Z903⟩,⟨Z1550,Z4129,Z1550,Z1550⟩,(R u125 Z2316 125)⟩,⟨⟨(R u71 Z313 71),Z3275,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z3937,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2425⟩,⟨⟨Z528,Z3415,Z528,Z528⟩,⟨Z1215,Z4001,Z1215,Z1215⟩,(R (R Z1875 u5 5) u53 53),Z2652⟩,⟨⟨(R u7 Z703 7),Z3618,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1412,Z4065,Z1412,Z1412⟩,Z2049,Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 (R u121 Z3143 121) 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z3880,Z939,Z939⟩,⟨Z1582,Z4145,Z1582,Z1582⟩,Z2354⟩,⟨⟨(R u65 Z399 65),Z3297,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z3953,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1733,Z2461⟩,⟨⟨Z567,Z3462,Z567,Z567⟩,⟨Z1339,Z4017,Z1339,Z1339⟩,(R u6 Z1921 6),Z2674⟩,⟨⟨Z746,Z3663,Z746,Z746⟩,⟨(R (R Z1450 u25 25) u61 61),Z4081,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R (R Z2168 u105 105) u122 122),Z2838⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 Z3194 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z3905,Z979,Z979⟩,⟨Z1609,(R Z4161 u53 53),Z1609,Z1609⟩,Z2377⟩,⟨⟨Z463,Z3313,Z463,Z463⟩,⟨(R u71 Z1142 71),(R Z3969 u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1774,Z2560⟩,⟨⟨Z610,Z3510,Z610,Z610⟩,⟨(R (R Z1374 u89 89) u123 123),Z4033,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2691⟩,⟨⟨Z792,Z3737,Z792,Z792⟩,⟨Z1508,(R Z4097 u53 53),Z1508,Z1508⟩,Z2224,Z2863⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 Z3241 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z3921,Z1003,Z1003⟩,Z1629,Z2396⟩,⟨⟨Z500,Z3339,Z500,Z500⟩,⟨Z1176,Z3985,Z1176,Z1176⟩,Z1821,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3575,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1390,Z4049,Z1390,Z1390⟩,(R u71 Z2002 71),(R Z2778 u53 53)⟩,⟨⟨Z873,Z3786,Z873,Z873⟩,⟨Z1529,Z4113,Z1529,Z1529⟩,Z2240,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3077 u59 59),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z3861,Z913,Z913⟩,⟨Z1558,Z4133,Z1558,Z1558⟩,Z2331⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3279,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z3941,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1696,Z2431⟩,⟨⟨Z534,Z3425,Z534,Z534⟩,⟨Z1306,(R Z4005 u53 53),Z1306,Z1306⟩,Z1890,Z2656⟩,⟨⟨(R u71 Z714 71),Z3633,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1416,Z4069,Z1416,Z1416⟩,Z2060,Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 (R u121 Z3150 121) 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z3884,Z950,Z950⟩,⟨Z1586,Z4149,Z1586,Z1586⟩,Z2359⟩,⟨⟨Z425,Z3301,Z425,Z425⟩,⟨Z1110,Z3957,Z1110,Z1110⟩,Z1743,Z2470⟩,⟨⟨(R Z577 u108 108),Z3472,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4021,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1938 70),Z2678⟩,⟨⟨Z758,Z3690,Z758,Z758⟩,⟨(R u125 Z1470 125),(R Z4085 u53 53),(R u125 Z1470 125),(R u125 Z1470 125)⟩,(R (R Z2191 u41 41) u59 59),Z2843⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3210 u122 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z985,Z3909,Z985,Z985⟩,⟨Z1613,Z4165,Z1613,Z1613⟩,Z2382⟩,⟨⟨Z472,Z3318,Z472,Z472⟩,⟨(R u71 Z1150 71),Z3973,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1780,Z2583⟩,⟨⟨Z619,Z3517,Z619,Z619⟩,⟨Z1378,Z4037,Z1378,Z1378⟩,(R u7 Z1973 7),Z2698⟩,⟨⟨(R u65 Z821 65),Z3757,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1513,Z4101,Z1513,Z1513⟩,Z2228,Z2878⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3262 u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1029 u5 5) u53 53),Z3925,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1634,Z2404⟩,⟨⟨Z506,Z3375,Z506,Z506⟩,⟨Z1186,Z3989,Z1186,Z1186⟩,Z1825,Z2630⟩,⟨⟨(R u70 Z673 70),Z3589,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1394,Z4053,Z1394,Z1394⟩,Z2011,Z2784⟩,⟨⟨Z880,Z3792,Z880,Z880⟩,⟨Z1534,Z4117,Z1534,Z1534⟩,Z2276,Z2910⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3101 u108 108) u122 122) u123 123),Z35,Z35⟩,⟨Z925,Z3866,Z925,Z925⟩,⟨Z1567,Z4137,Z1567,Z1567⟩,Z2337⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3283,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1084,Z3945,Z1084,Z1084⟩,Z1718,Z2435⟩,⟨⟨Z550,Z3434,Z550,Z550⟩,⟨(R (R Z1317 u89 89) u122 122),Z4009,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1902 u69 69),Z2660⟩,⟨⟨(R u71 Z723 71),Z3651,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1421,Z4073,Z1421,Z1421⟩,Z2117,Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u58 Z3175 58),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z3896,Z958,Z958⟩,⟨Z1591,(R Z4153 u53 53),Z1591,Z1591⟩,Z2366⟩,⟨⟨Z448,Z3305,Z448,Z448⟩,⟨(R u7 Z1120 7),Z3961,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,(R Z2482 u108 108)⟩,⟨⟨Z590,Z3495,Z590,Z590⟩,⟨Z1354,Z4025,Z1354,Z1354⟩,(R u70 Z1946 70),Z2683⟩,⟨⟨Z775,Z3716,Z775,Z775⟩,⟨Z1483,Z4089,Z1483,Z1483⟩,(R Z2195 u59 59),Z2850⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3232 u59 59) u61 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z991,Z3913,Z991,Z991⟩,Z1619,Z2386⟩,⟨⟨Z478,Z3322,Z478,Z478⟩,⟨(R u71 Z1156 71),Z3977,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1789,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3545,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1382,Z4041,Z1382,Z1382⟩,Z1979,(R Z2749 u113 113)⟩,⟨⟨Z845,Z3761,Z845,Z845⟩,⟨Z1518,Z4105,Z1518,Z1518⟩,Z2232,Z2884⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3267,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,(R Z3929 u53 53),Z1035,Z1035⟩,Z1638,Z2413⟩,⟨⟨Z513,Z3382,Z513,Z513⟩,⟨Z1200,Z3993,Z1200,Z1200⟩,Z1837,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3596,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1404,Z4057,Z1404,Z1404⟩,Z2022,Z2791⟩,⟨⟨Z889,Z3824,Z889,Z889⟩,⟨Z1538,Z4121,Z1538,Z1538⟩,(R (R Z2297 u41 41) u61 61),(R u58 (R u57 Z2949 57) 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u58 (R u57 Z2954 57) 58),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z899,Z3830,Z899,Z899⟩,⟨Z1544,Z4126,Z1544,Z1544⟩,(R u125 Z2305 125)⟩,⟨⟨(R u71 Z310 71),Z3272,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z3934,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨Z525,Z3390,Z525,Z525⟩,⟨Z1212,Z3998,Z1212,Z1212⟩,(R Z1851 u108 108),Z2649⟩,⟨⟨(R u7 Z694 7),Z3615,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1409,Z4062,Z1409,Z1409⟩,Z2034,Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 (R u121 Z3137 121) 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,Z3876,Z933,Z933⟩,⟨Z1578,(R Z4142 u53 53),Z1578,Z1578⟩,Z2343⟩,⟨⟨(R u1 Z379 1),Z3294,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z3950,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,Z2458⟩,⟨⟨Z556,Z3443,Z556,Z556⟩,⟨Z1322,Z4014,Z1322,Z1322⟩,(R u6 Z1915 6),Z2665⟩,⟨⟨(R u71 Z732 71),Z3658,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1431,Z4078,Z1431,Z1431⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2835⟩⟩,⟨⟨⟨Z188,(R u125 Z3186 125),Z188,Z188⟩,⟨Z976,Z3902,Z976,Z976⟩,⟨Z1603,(R Z4158 u53 53),Z1603,Z1603⟩,Z2372⟩,⟨⟨Z457,Z3310,Z457,Z457⟩,⟨(R u7 Z1130 7),Z3966,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,(R Z2487 u108 108)⟩,⟨⟨(R Z602 u5 5),Z3505,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4030,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1952,Z2688⟩,⟨⟨Z787,Z3724,Z787,Z787⟩,⟨Z1496,Z4094,Z1496,Z1496⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2859⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3237 u59 59) u61 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,Z3918,Z1000,Z1000⟩,Z1626,Z2393⟩,⟨⟨Z490,Z3333,Z490,Z490⟩,⟨Z1170,Z3982,Z1170,Z1170⟩,Z1804,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3568,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1387,Z4046,Z1387,Z1387⟩,(R u71 Z1997 71),Z2767⟩,⟨⟨Z868,Z3776,Z868,Z868⟩,⟨Z1525,Z4110,Z1525,Z1525⟩,Z2237,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u58 Z3064 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z3858,Z905,Z905⟩,⟨Z1552,Z4130,Z1552,Z1552⟩,(R Z2324 u105 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3276,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z3938,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1687 u105 105) u113 113),Z2427⟩,⟨⟨Z529,Z3417,Z529,Z529⟩,⟨Z1269,Z4002,Z1269,Z1269⟩,Z1879,Z2653⟩,⟨⟨(R u7 Z704 7),Z3619,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1413,Z4066,Z1413,Z1413⟩,Z2051,Z2803⟩⟩,⟨⟨⟨Z88,(R u125 (R u121 Z3144 121) 125),Z88,Z88⟩,⟨Z942,Z3881,Z942,Z942⟩,⟨Z1583,Z4146,Z1583,Z1583⟩,Z2356⟩,⟨⟨(R u65 Z405 65),Z3298,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z3954,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1736,Z2464⟩,⟨⟨Z574,Z3467,Z574,Z574⟩,⟨(R Z1343 u25 25),Z4018,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨Z749,Z3670,Z749,Z749⟩,⟨(R (R Z1451 u25 25) u61 61),Z4082,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R (R Z2169 u108 108) u122 122),Z2839⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3198,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z3906,Z980,Z980⟩,⟨Z1610,Z4162,Z1610,Z1610⟩,Z2378⟩,⟨⟨Z466,Z3314,Z466,Z466⟩,⟨(R u71 Z1144 71),(R Z3970 u53 53),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1775,(R Z2564 u49 49)⟩,⟨⟨Z612,Z3512,Z612,Z612⟩,⟨Z1375,Z4034,Z1375,Z1375⟩,(R u7 Z1967 7),Z2693⟩,⟨⟨(R u1 Z795 1),Z3739,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1509,Z4098,Z1509,Z1509⟩,Z2225,Z2866⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3247,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z3922,Z1004,Z1004⟩,Z1630,Z2398⟩,⟨⟨Z501,Z3341,Z501,Z501⟩,⟨Z1178,Z3986,Z1178,Z1178⟩,Z1822,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3577,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1391,Z4050,Z1391,Z1391⟩,(R u71 Z2003 71),Z2780⟩,⟨⟨Z875,Z3787,Z875,Z875⟩,⟨Z1530,Z4114,Z1530,Z1530⟩,Z2241,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z3862,Z916,Z916⟩,⟨Z1561,Z4134,Z1561,Z1561⟩,Z2332⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3280,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z3942,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1704,Z2432⟩,⟨⟨Z537,Z3427,Z537,Z537⟩,⟨Z1307,(R Z4006 u53 53),Z1307,Z1307⟩,Z1895,Z2657⟩,⟨⟨(R u71 Z717 71),Z3641,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1417,Z4070,Z1417,Z1417⟩,Z2061,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 Z3155 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3885,Z951,Z951⟩,⟨Z1587,Z4150,Z1587,Z1587⟩,Z2360⟩,⟨⟨Z434,Z3302,Z434,Z434⟩,⟨(R u7 Z1113 7),Z3958,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2471⟩,⟨⟨(R Z578 u108 108),Z3488,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1347 u59 59),Z4022,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1940 70),Z2680⟩,⟨⟨Z760,Z3696,Z760,Z760⟩,⟨(R Z1475 u89 89),Z4086,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2192 u41 41),Z2844⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3211,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z986,Z3910,Z986,Z986⟩,⟨Z1614,Z4166,Z1614,Z1614⟩,Z2383⟩,⟨⟨Z473,Z3319,Z473,Z473⟩,⟨(R u71 Z1152 71),Z3974,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,Z2586⟩,⟨⟨(R Z627 u69 69),Z3519,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1379,Z4038,Z1379,Z1379⟩,(R u7 Z1974 7),Z2699⟩,⟨⟨(R u65 Z824 65),Z3758,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1514,Z4102,Z1514,Z1514⟩,Z2229,Z2880⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3264,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1031,Z3926,Z1031,Z1031⟩,Z1635,Z2409⟩,⟨⟨Z507,Z3376,Z507,Z507⟩,⟨Z1187,Z3990,Z1187,Z1187⟩,Z1826,Z2639⟩,⟨⟨(R u70 Z674 70),Z3591,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1395,Z4054,Z1395,Z1395⟩,Z2016,Z2785⟩,⟨⟨Z882,Z3816,Z882,Z882⟩,⟨Z1535,(R Z4118 u53 53),Z1535,Z1535⟩,Z2278,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z3868,Z926,Z926⟩,⟨Z1569,Z4138,Z1569,Z1569⟩,Z2339⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3284,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z3946,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1721,Z2444⟩,⟨⟨Z551,Z3436,Z551,Z551⟩,⟨(R (R Z1318 u89 89) u122 122),Z4010,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1903 u69 69),Z2661⟩,⟨⟨(R u71 Z726 71),Z3652,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1422,Z4074,Z1422,Z1422⟩,Z2135,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u58 Z3176 58),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3897,Z972,Z972⟩,⟨Z1595,Z4154,Z1595,Z1595⟩,Z2367⟩,⟨⟨Z450,Z3306,Z450,Z450⟩,⟨(R u7 Z1122 7),Z3962,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,(R Z2483 u108 108)⟩,⟨⟨Z593,Z3498,Z593,Z593⟩,⟨Z1356,Z4026,Z1356,Z1356⟩,(R u70 Z1947 70),Z2684⟩,⟨⟨Z777,Z3718,Z777,Z777⟩,⟨Z1484,Z4090,Z1484,Z1484⟩,(R (R Z2196 u41 41) u59 59),Z2855⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3233 u59 59) u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z3914,Z992,Z992⟩,Z1620,Z2387⟩,⟨⟨Z480,Z3324,Z480,Z480⟩,⟨Z1158,Z3978,Z1158,Z1158⟩,Z1794,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z633,Z3546,Z633,Z633⟩,⟨Z1383,Z4042,Z1383,Z1383⟩,(R u71 Z1988 71),Z2753⟩,⟨⟨Z847,Z3762,Z847,Z847⟩,⟨Z1519,Z4106,Z1519,Z1519⟩,Z2233,Z2885⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3268,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,(R Z3930 u53 53),Z1037,Z1037⟩,Z1639,Z2414⟩,⟨⟨Z516,Z3384,Z516,Z516⟩,⟨Z1202,Z3994,Z1202,Z1202⟩,Z1841,(R Z2645 u123 123)⟩,⟨⟨Z682,Z3598,Z682,Z682⟩,⟨Z1405,(R Z4058 u53 53),Z1405,Z1405⟩,Z2023,Z2792⟩,⟨⟨Z892,Z3826,Z892,Z892⟩,⟨Z1539,Z4122,Z1539,Z1539⟩,(R (R Z2299 u41 41) u61 61),(R u58 (R u57 Z2950 57) 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
