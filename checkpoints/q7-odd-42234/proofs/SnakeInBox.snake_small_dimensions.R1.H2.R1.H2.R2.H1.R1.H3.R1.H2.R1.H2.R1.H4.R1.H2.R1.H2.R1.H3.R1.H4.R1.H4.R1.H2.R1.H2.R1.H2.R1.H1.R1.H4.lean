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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3522875) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104984289445) (lf 117659958689846) (lf 128104984289445) (lf 128104984289445)) (lf 127008023109831) (lf 132506789404873)) (node (node (lf 401425) (lf 3539313) (lf 401425) (lf 401425)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (lf 16040714439) (lf 140203907735727)) (node (node (lf 6789122479188201341064) (lf 139271) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 1558297154224209946) (lf 68726792364093)) (node (node (lf 8264866511433774596240) (lf 15435874321) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371810785588751548590) (lf 12987084341976450695200) (lf 3219847))) (node (node (node (lf 1122437) (lf 3424585) (lf 1122437) (lf 1122437)) (node (lf 3288703013) (lf 125356808634426) (lf 3288703013) (lf 3288703013)) (lf 15638012101) (lf 9150666052579047833768)) (node (node (lf 29138736029715) (lf 3359103) (lf 29138736029715) (lf 29138736029715)) (node (lf 1396149973103861782) (lf 126459138850916) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 8855446076609772716176) (lf 111225898279995991999184976)) (node (node (lf 4093911069) (lf 13422362631) (lf 4093911069) (lf 4093911069)) (lf 68723839311931) (lf 139103053766869) (lf 141304358887615)) (node (node (lf 99517145063587) (lf 105563317338136) (lf 99517145063587) (lf 99517145063587)) (lf 141300197728433) (lf 130307497435301) (lf 3162383))) (node (node (node (lf 7379454313395251101828) (lf 3424599) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154468903) (lf 136352327729216) (lf 3154468903) (lf 3154468903)) (lf 5436448843) (lf 132507057873069)) (node (node (lf 30238247673875) (lf 12080021509) (lf 30238247673875) (lf 30238247673875)) (node (lf 66524279136309) (lf 138554572243056) (lf 66524279136309) (lf 66524279136309)) (lf 1540282755446259734) (lf 9445818464106941382832)) (node (node (lf 6375612447) (lf 16107044871) (lf 6375612447) (lf 6375612447)) (lf 139101174472861) (lf 69825498701915) (lf 70926889525345)) (node (node (lf 56628003282983) (lf 105564391079976) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715075) (lf 131407143297191) (lf 3408153))) (node (node (node (lf 647185) (lf 3375461) (lf 647185) (lf 647185)) (node (lf 35737416622121) (lf 123159530176596) (lf 35737416622121) (lf 35737416622121)) (lf 15906611405) (lf 69826572574823)) (node (node (lf 7895918115861830975622) (lf 15033171973) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719541) (lf 16711852233) (lf 17249018041)) (node (node (lf 35736342749209) (lf 12482723857) (lf 35736342749209) (lf 35736342749209)) (lf 69823216705583) (lf 123710025162911) (lf 141304224751841)) (node (node (lf 8486322024707295297670) (lf 109963242962996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 47833655337027) (lf 57731273269289) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 126456051843126) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120453641) (lf 136905372803301)) (node (node (lf 1450129) (lf 3424633) (lf 1450129) (lf 1450129)) (node (lf 103916265447573) (lf 15705260122) (lf 103916265447573) (lf 103916265447573)) (lf 53331750412361) (lf 140203773452495)) (node (node (lf 50031738707987) (lf 10200743943) (lf 50031738707987) (lf 50031738707987)) (lf 9150449853405433495704) (lf 53332555817037) (lf 16980484285)) (node (node (lf 2617548835) (lf 16107044881) (lf 2617548835) (lf 2617548835)) (lf 35738356162593) (lf 15101321425) (lf 3416479))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (node (lf 11611234469) (lf 136351925076026) (lf 11611234469) (lf 11611234469)) (lf 50033081278531) (lf 15906726059)) (node (node (lf 83418980840616371454885892) (lf 3473791) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015777091751) (lf 138553766936676) (lf 105015777091751) (lf 105015777091751)) (lf 1531274456545656852) (lf 111225898279994892218925104)) (node (node (lf 12684861595) (lf 14362001415) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 123709890928797) (lf 70927023841393)) (node (node (lf 125906229436579) (lf 119856968712216) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933595480224) (lf 129757741613220) (lf 3293455))) (node (node (node (lf 630789) (lf 3391835) (lf 630789) (lf 630789)) (node (lf 11879702699) (lf 117661166649416) (lf 11879702699) (lf 11879702699)) (lf 7315529805) (lf 139104127639757)) (node (node (lf 47832447000599) (lf 12482723845) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772715033) (lf 139654889193596) (lf 31339772715033) (lf 31339772715033)) (lf 122060220711062) (lf 991317)) (node (node (lf 6375858207) (lf 16912449543) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401632412) (lf 53332690001951) (lf 70926621089857)) (node (node (lf 88859811084653856798556166) (lf 119858042454056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97926681115943859833552900) (lf 1071984270166769830) (lf 3522841))) (node (node (node (lf 1433745) (lf 3506535) (lf 1433745) (lf 1433745)) (node (lf 62125695672361) (lf 131955623329876) (lf 62125695672361) (lf 62125695672361)) (lf 6375989323) (lf 69826572574767)) (node (node (lf 31338296188951) (lf 15435874309) (lf 31338296188951) (lf 31338296188951)) (lf 106115288719529) (lf 16711950489) (lf 2072811)) (node (node (lf 53328528777241) (lf 13422362641) (lf 53328528777241) (lf 53328528777241)) (lf 96111964126363120197550110) (lf 122610245099679) (lf 141304224555201)) (node (node (lf 89464347826477860678582308) (lf 123157382692916) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687899719) (lf 66527500738633) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (lf 12101532526851584983048) (lf 136904835899561)) (node (node (lf 1812111379) (lf 3539321) (lf 1812111379) (lf 1812111379)) (node (lf 103366442524820) (lf 139652607492186) (lf 103366442524820) (lf 103366442524820)) (lf 62128917192781) (lf 9372022478413690945710)) (node (node (lf 102814874558611) (lf 12080021511) (lf 102814874558611) (lf 102814874558611)) (lf 1414164371881811994) (lf 53332555767885) (lf 1720445434923434078)) (node (node (lf 11476967587) (lf 16912449553) (lf 11476967587) (lf 11476967587)) (lf 96718788228421268288176160) (lf 17248821457) (lf 3547567))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 15906250925) (lf 116561118134336) (lf 15906250925) (lf 15906250925)) (lf 120410416455883) (lf 62129722662989)) (node (node (lf 117108525670547) (lf 1089543) (lf 117108525670547) (lf 117108525670547)) (node (lf 104465954168982) (lf 136354877866086) (lf 104465954168982) (lf 104465954168982)) (lf 121510330671253) (lf 132507192074417)) (node (node (lf 14832378013) (lf 15033171975) (lf 14832378013) (lf 14832378013)) (lf 106115557187741) (lf 139103053717661) (lf 70927023808609)) (node (node (lf 125906229502117) (lf 15704719384) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 1612349146718330950) (lf 3178773))) (node (node (node (lf 1417361) (lf 3318163) (lf 1417361) (lf 1417361)) (node (lf 11745452199) (lf 126457259802696) (lf 11745452199) (lf 11745452199)) (lf 13758980293) (lf 139104396091597)) (node (node (lf 84023517546408279781031942) (lf 13422362629) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953542169) (lf 14430150809) (lf 1024053)) (node (node (lf 12819112095) (lf 10200743953) (lf 12819112095) (lf 12819112095)) (lf 35738356244527) (lf 69825364451415) (lf 141304359002305)) (node (node (lf 100617059377319) (lf 15704850472) (lf 100617059377319) (lf 100617059377319)) (lf 125907840311491) (lf 66527500755045) (lf 3211553))) (node (node (node (lf 1695879) (lf 3285391) (lf 1695879) (lf 1695879)) (node (lf 106114751783081) (lf 119861129461846) (lf 106114751783081) (lf 106114751783081)) (lf 7449862223) (lf 13503584176538181550126)) (node (node (lf 10330428900450345598984) (lf 16107044869) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614297241) (lf 1117015867253129368) (lf 2089179)) (node (node (lf 87046200935750735069642768) (lf 14362001425) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372719) (lf 8265145767599913156766) (lf 141303419248833)) (node (node (lf 89464347826477860678565896) (lf 131953475846196) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 98531217821735768159698950) (lf 66528037642281) (lf 3359031)))) (node (node (node (node (lf 73733) (lf 3342661) (lf 73733) (lf 73733)) (node (lf 1053937981860438178) (lf 116560715481146) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14027399367) (lf 136904835670185)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 131956428636256) (lf 1499191) (lf 1499191)) (lf 132506252353741) (lf 70926084202577)) (node (node (lf 837756402579759250) (lf 12482723847) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 68725987057693) (lf 14093889002892771967038)) (node (node (lf 55528088969251) (lf 92369177608216) (lf 55528088969251) (lf 55528088969251)) (lf 106115691389089) (lf 59930162274341) (lf 3244301))) (node (node (node (lf 1630343) (lf 3424597) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 125357211287616) (lf 1433647) (lf 1433647)) (lf 129206509461699) (lf 13429734148748914294828)) (node (node (lf 117110136348821) (lf 10200743941) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 16644915320) (lf 1515577) (lf 1515577)) (lf 188022797295686) (lf 9445818464107210014928)) (node (node (lf 8117414157133615939732) (lf 15435874311) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138605) (lf 9298167940976811278492) (lf 70927023611969)) (node (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 1612349146650951718) (lf 3162391))) (node (node (node (lf 1679533) (lf 3473761) (lf 1679533) (lf 1679533)) (node (lf 16040452263) (lf 138551887888456) (lf 16040452263) (lf 16040452263)) (lf 14832771277) (lf 9298240007368016167116)) (node (node (lf 100615985488019) (lf 14362001413) (lf 100615985488019) (lf 100615985488019)) (lf 35737953443865) (lf 16711868569) (lf 2039929)) (node (node (lf 14966579351) (lf 12080021521) (lf 14966579351) (lf 14966579351)) (lf 35738356211743) (lf 69825364418591) (lf 141304358904033)) (node (node (lf 127005875298467) (lf 139649252048936) (lf 127005875298467) (lf 127005875298467)) (lf 125908377247941) (lf 62129454243913) (lf 3211559))) (node (node (node (lf 927837191354318982) (lf 3441009) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132504104607913) (lf 15705227350) (lf 132504104607913) (lf 132504104607913)) (lf 16040730831) (lf 140203907735783)) (node (node (lf 12416393367) (lf 16912449541) (lf 12416393367) (lf 12416393367)) (lf 101716973658265) (lf 51133398212635) (lf 1794235)) (node (node (lf 123705863954589) (lf 15033171985) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866551) (lf 1843297) (lf 9482770504547611443392)) (node (node (lf 128104447402149) (lf 102266795671606) (lf 128104447402149) (lf 128104447402149)) (lf 127008023060679) (lf 136904835916005) (lf 3506487))))) (node (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 119858981978166) (lf 128105521160357) (lf 128105521160357)) (lf 7896134315035445444742) (lf 132506789404841)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (node (lf 3557072917) (lf 123159932829786) (lf 3557072917) (lf 3557072917)) (lf 16040845519) (lf 140203773485287)) (node (node (lf 1269787) (lf 1187847) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 999920078253801626) (lf 14020102025498287898684)) (node (node (lf 8265006124671624773776) (lf 15436226662) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371810785588751548574) (lf 106390194929471084095471648) (lf 3227907))) (node (node (node (lf 1220741) (lf 3457353) (lf 1220741) (lf 1220741)) (node (lf 7315267629) (lf 126456320278586) (lf 7315267629) (lf 7315267629)) (lf 15638077641) (lf 16040960235)) (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (node (lf 1396146674501730326) (lf 15705342052) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1744981) (lf 111225898279995991999184944)) (node (node (lf 6241394717) (lf 13422878792) (lf 6241394717) (lf 6241394717)) (lf 33539064504365) (lf 121510733455517) (lf 1153061708313116862)) (node (node (lf 125905424130211) (lf 109961363914776) (lf 125905424130211) (lf 125905424130211)) (lf 7121298999747529801888) (lf 129757943210180) (lf 3211535))) (node (node (node (lf 237585) (lf 3473751) (lf 237585) (lf 237585)) (node (lf 4228243495) (lf 138551351017536) (lf 4228243495) (lf 4228243495)) (lf 5167996997) (lf 139104127639781)) (node (node (lf 47830433718291) (lf 12080685108) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737953558569) (lf 139654083887216) (lf 35737953558569) (lf 35737953558569)) (lf 1540282755446259734) (lf 9445818463007429755056)) (node (node (lf 4228112411) (lf 16107233392) (lf 4228112411) (lf 4228112411)) (lf 139100905971885) (lf 53332690034719) (lf 70926889525313)) (node (node (lf 56628540153895) (lf 109962437656616) (lf 56628540153895) (lf 56628540153895)) (lf 46734412161093) (lf 130857454854342) (lf 3424537))) (node (node (node (lf 647199) (lf 3359079) (lf 647199) (lf 647199)) (node (lf 62125695688745) (lf 125358553464916) (lf 62125695688745) (lf 62125695688745)) (lf 8707854109071898132676) (lf 62129856897103)) (node (node (lf 7896026205551489900678) (lf 15033475168) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107974313) (lf 14295834777) (lf 16712016057)) (node (node (lf 53328528793625) (lf 12483436602) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705567) (lf 140202833862863) (lf 141304224751809)) (node (node (lf 1384489) (lf 116560312827956) (lf 1384489) (lf 1384489)) (lf 56629748359235) (lf 66528037642341) (lf 3424553)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 15704965174) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12101532530700077023300) (lf 132506789388489)) (node (node (lf 1712273) (lf 3449251) (lf 1712273) (lf 1712273)) (node (lf 101716973625493) (lf 131956025983066) (lf 101716973625493) (lf 101716973625493)) (lf 62128917192783) (lf 8855513644349823500462)) (node (node (lf 10404368998033204142098) (lf 10201653272) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9150449853405299277976) (lf 68725987057755) (lf 141304224653501)) (node (node (lf 2885984291) (lf 16107315312) (lf 2885984291) (lf 2885984291)) (lf 35737953509409) (lf 15101305041) (lf 3449251))) (node (node (node (lf 73735) (lf 3195211) (lf 73735) (lf 73735)) (node (lf 12684992683) (lf 138550948364346) (lf 12684992683) (lf 12684992683)) (lf 1486230763086635074) (lf 1071986469458493610)) (node (node (lf 83418980840616371656237060) (lf 3506559) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101717107859607) (lf 139653278580836) (lf 101717107859607) (lf 101717107859607)) (lf 14832804037) (lf 141303419363565)) (node (node (lf 14832345243) (lf 14362402902) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 139103322218701) (lf 70927023841377)) (node (node (lf 99517413531813) (lf 123155503644696) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933327044768) (lf 1062977070777794724) (lf 3326223))) (node (node (node (lf 368669) (lf 3440987) (lf 368669) (lf 368669)) (node (lf 11879702695) (lf 119860189937736) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 139104396091621)) (node (node (lf 47832446984211) (lf 12483338298) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136297) (lf 15101255893) (lf 991285)) (node (node (lf 86441664369572614550798358) (lf 16912539772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9298023808193998979228) (lf 69825498701903) (lf 70926620958785)) (node (node (lf 88859811120685952352403462) (lf 123156577386536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 112713432342723) (lf 130857387475110) (lf 3162395))) (node (node (node (lf 1695889) (lf 3539303) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 136353669906516) (lf 62126769446957) (lf 62126769446957)) (lf 7449731147) (lf 69826438291535)) (node (node (lf 84626873552489231146975240) (lf 15436128358) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136902151184567) (lf 16711753881) (lf 2072795)) (node (node (lf 53330676293661) (lf 13422960712) (lf 53330676293661) (lf 53330676293661)) (lf 96114251527134608856825886) (lf 140202699579599) (lf 141303956250849)) (node (node (lf 89464347790445215167578120) (lf 125356405981236) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 47834057990211) (lf 66527500738601) (lf 3178801)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 32438747504683) (lf 139650191573046) (lf 32438747504683) (lf 32438747504683)) (lf 12101532530700077023240) (lf 128108474212521)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 101167217803412) (lf 125359358771296) (lf 101167217803412) (lf 101167217803412)) (lf 62128917192777) (lf 1974385)) (node (node (lf 120407060603027) (lf 12080701492) (lf 120407060603027) (lf 120407060603027)) (lf 1414164371814563866) (lf 68725987057749) (lf 1720445434923434046)) (node (node (lf 11476983971) (lf 16912621692) (lf 11476983971) (lf 11476983971)) (lf 96718788228421268019740704) (lf 15101206689) (lf 3383707))) (node (node (node (lf 1122439) (lf 3342673) (lf 1122439) (lf 1122439)) (node (lf 12684992677) (lf 117660629778496) (lf 12684992677) (lf 12684992677)) (lf 129206509478091) (lf 62129722662957)) (node (node (lf 117110136283283) (lf 1187845) (lf 117110136283283) (lf 117110136283283)) (node (lf 101167352037526) (lf 138553901154406) (lf 101167352037526) (lf 101167352037526)) (lf 120960574849172) (lf 141303419363505)) (node (node (lf 12684861589) (lf 15033491552) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 9298167940976811344076) (lf 70927023808577)) (node (node (lf 6641602578041397330052) (lf 131951596797976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033746499) (lf 1612349146718330918) (lf 3195157))) (node (node (node (lf 1679505) (lf 3375457) (lf 1679505) (lf 1679505)) (node (lf 12819226795) (lf 15705112648) (lf 12819226795) (lf 12819226795)) (lf 14832738507) (lf 139104396091565)) (node (node (lf 100615582834835) (lf 13422862408) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023605) (lf 16711950551) (lf 827477)) (node (node (lf 10671579287) (lf 10201735192) (lf 10671579287) (lf 10671579287)) (lf 35738356244511) (lf 52232909938719) (lf 141304358969585)) (node (node (lf 127005338443943) (lf 131952670539816) (lf 127005338443943) (lf 127005338443943)) (lf 125908377182403) (lf 57731273498697) (lf 3277089))) (node (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (node (lf 132504104607919) (lf 123159664394326) (lf 132504104607919) (lf 132504104607919)) (lf 14027448523) (lf 132507192090855)) (node (node (lf 10330428900450345582600) (lf 16107217008) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 106115288703145) (lf 1117015867118911640) (lf 2089147)) (node (node (lf 87046201075363972919820304) (lf 14362484822) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691372703) (lf 9371954918371161194654) (lf 9482770506747171700960)) (node (node (lf 97318121824421) (lf 136351522422836) (lf 97318121824421) (lf 97318121824421)) (lf 113812943986883) (lf 62129453998121) (lf 3408183)))) (node (node (node (node (lf 172037) (lf 3342663) (lf 172037) (lf 172037)) (node (lf 1053944579064430763) (lf 117660227125306) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107132035271) (lf 9150666052579048063176)) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 136354475212896) (lf 31339772698647) (lf 31339772698647)) (lf 8265082710607389065360) (lf 62129856716849)) (node (node (lf 981871590655615122) (lf 12483354682) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 105181121517887267174711324) (lf 1720444884026638398)) (node (node (lf 55528357437477) (lf 98966247473176) (lf 55528357437477) (lf 55528357437477)) (lf 141300197744817) (lf 13134568226422339960868) (lf 3260685))) (node (node (node (lf 40134926082057) (lf 3473749) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719399) (lf 126456722931776) (lf 3288719399) (lf 3288719399)) (lf 981897982156300482) (lf 13429788191944442740780)) (node (node (lf 6641530511650192507012) (lf 10201636888) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558581) (lf 16913350780) (lf 35737953558581) (lf 35737953558581)) (lf 1540282755446259734) (lf 9445818464107210014896)) (node (node (lf 1302559) (lf 15436144742) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 9298154428528259072156) (lf 70926889590897)) (node (node (lf 30239321546787) (lf 98967321215016) (lf 30239321546787) (lf 30239321546787)) (lf 111063963566275) (lf 131407277777095) (lf 3211543))) (node (node (node (lf 918828892453732484) (lf 3490145) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 16040583343) (lf 139651399532616) (lf 16040583343) (lf 16040583343)) (lf 15906513101) (lf 9298240007368016167084)) (node (node (lf 118208171532435) (lf 14362386518) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023593) (lf 15101239497) (lf 8658034745)) (node (node (lf 14966841503) (lf 12080783412) (lf 14966841503) (lf 14966841503)) (lf 69823350956087) (lf 123710025195679) (lf 141304358904001)) (node (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (lf 7822338331541218279556) (lf 62129454243881) (lf 3227943))) (node (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 7084346957107568115856) (lf 131955757547606) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13893198023) (lf 132507192058063)) (node (node (lf 10805780629) (lf 16912523388) (lf 10805780629) (lf 10805780629)) (lf 136901614280873) (lf 52232909840411) (lf 1144052859522465978)) (node (node (lf 123708011454623) (lf 15033573472) (lf 123708011454623) (lf 123708011454623)) (lf 140200551833775) (lf 53332689952801) (lf 3162371)) (node (node (lf 101716705222823) (lf 105565330604086) (lf 101716705222823) (lf 101716705222823)) (lf 118211393151171) (lf 128108608659657) (lf 3522871))))) (node (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 6789194545579406164104) (lf 123157516910646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489772093574) (lf 136904835915977)) (node (node (lf 1187977) (lf 3375481) (lf 1187977) (lf 1187977)) (node (lf 11363464596172608667668) (lf 125358956118106) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8781650092566125297862) (lf 131407411994831)) (node (node (lf 50031738724379) (lf 1105937) (lf 50031738724379) (lf 50031738724379)) (lf 7084382990303170461848) (lf 1810525) (lf 17249050861)) (node (node (lf 8265006124671490523280) (lf 1916945) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9371810785588751483038) (lf 12987084341976450596896) (lf 3326211))) (node (node (node (lf 1351813) (lf 3490121) (lf 1351813) (lf 1351813)) (node (lf 4094009381) (lf 15704997946) (lf 4094009381) (lf 4094009381)) (lf 8560226109437932765320) (lf 131407546245291)) (node (node (lf 46731190542357) (lf 3408255) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437260579666835849238) (lf 131956697071716) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 51132995510293) (lf 111225898279995991998988336)) (node (node (lf 6241361941) (lf 14227767303) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 123709890928845) (lf 2105473)) (node (node (lf 99517413499043) (lf 116558433779736) (lf 99517413499043) (lf 99517413499043)) (lf 9445602264933595545776) (lf 129757943210148) (lf 3244303))) (node (node (node (lf 368657) (lf 3490135) (lf 368657) (lf 368657)) (node (lf 7449468967) (lf 139650862661696) (lf 7449468967) (lf 7449468967)) (lf 7315497035) (lf 130307900350669)) (node (node (lf 30238650343447) (lf 12214255621) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 138555109113976) (lf 35737953558553) (lf 35737953558553)) (lf 14967038151) (lf 1024121)) (node (node (lf 4228112407) (lf 16643981319) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 53332690001999) (lf 70926889394241)) (node (node (lf 56628540137507) (lf 116559507521576) (lf 56628540137507) (lf 56628540137507)) (lf 55530505183301) (lf 130857454854310) (lf 3473689))) (node (node (node (lf 9961593105864873607174) (lf 3424615) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62126769446959) (lf 126458065109076) (lf 62126769446959) (lf 62126769446959)) (lf 5436465227) (lf 62129856897071)) (node (node (lf 7896026205551422750854) (lf 15301640197) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974297) (lf 16711852185) (lf 140754200363192)) (node (node (lf 53330676293663) (lf 12885426193) (lf 53330676293663) (lf 53330676293663)) (lf 69823216672815) (lf 140202833862815) (lf 141304224686305)) (node (node (lf 26940786663433) (lf 117659824472116) (lf 26940786663433) (lf 26940786663433)) (lf 47834058006599) (lf 62129454227529) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 131953610063926) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12101424440460528091144) (lf 132506789388457)) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 136354072559706) (lf 103915996881045) (lf 103915996881045)) (lf 53331750395977) (lf 9372026984762365821102)) (node (node (lf 87421711769747) (lf 11274616839) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 53332555816989) (lf 1153060608667254972)) (node (node (lf 2886000675) (lf 16643981329) (lf 2886000675) (lf 2886000675)) (lf 96718788228421268288241712) (lf 17248821469) (lf 3482023))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (node (lf 11879686309) (lf 139650460008506) (lf 11879686309) (lf 11879686309)) (lf 1486237360290627659) (lf 1941613)) (node (node (lf 99516071190675) (lf 3539327) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 15705358438) (lf 105015642742935) (lf 105015642742935)) (lf 14832803989) (lf 132507192107217)) (node (node (lf 10805813397) (lf 14630469639) (lf 10805813397) (lf 10805813397)) (lf 106115557187765) (lf 139103322218653) (lf 70927023841345)) (node (node (lf 125905692598437) (lf 125354526933016) (lf 125905692598437) (lf 125905692598437)) (lf 9445602263833815416992) (lf 1892455) (lf 3391763))) (node (node (node (lf 9887797121271134814212) (lf 3490139) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819243183) (lf 123158724870216) (lf 12819243183) (lf 12819243183)) (lf 7315497029) (lf 132507057823949)) (node (node (lf 47832447049751) (lf 12885426181) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136281) (lf 14430150857) (lf 1024101)) (node (node (lf 10805829787) (lf 17046683655) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 69825498701855) (lf 70926084087873)) (node (node (lf 100616656707747) (lf 125355600674856) (lf 100616656707747) (lf 100616656707747)) (lf 125907571876035) (lf 1908841) (lf 3195163))) (node (node (node (lf 1302663) (lf 3309933) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 138552693194836) (lf 62126769446953) (lf 62126769446953)) (lf 6375989319) (lf 69826438291503)) (node (node (lf 10330428900450345598996) (lf 1916933) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101717107875993) (lf 1117015867253227720) (lf 2072763)) (node (node (lf 53330676293657) (lf 14227767313) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405495) (lf 140202699579551) (lf 141303956250817)) (node (node (lf 89464347826474012186542088) (lf 126455917625396) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687883331) (lf 57731139051561) (lf 3309873)))) (node (node (node (node (lf 873787397950718084) (lf 3178821) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 105565599039546) (lf 102815948431523) (lf 102815948431523)) (lf 12101532530700077006856) (lf 136905372803273)) (node (node (lf 1234000593027235859) (lf 3219847) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 103366241058964) (lf 126458870415456) (lf 103366241058964) (lf 103366241058964)) (lf 101553901350691461298487312) (lf 70926084202605)) (node (node (lf 102815008776339) (lf 12214255623) (lf 102815008776339) (lf 102815008776339)) (lf 12819341499) (lf 53332555767837) (lf 1720445434923302974)) (node (node (lf 93469629776035) (lf 17046683665) (lf 93469629776035) (lf 93469629776035)) (lf 96718788228420168508112928) (lf 9445746397716005126304) (lf 3178765))) (node (node (node (lf 1237127) (lf 3375445) (lf 1237127) (lf 1237127)) (node (lf 15906218149) (lf 119859653066816) (lf 15906218149) (lf 15906218149)) (lf 120410282221763) (lf 68727060930637)) (node (node (lf 99516339658901) (lf 1089553) (lf 99516339658901) (lf 99516339658901)) (node (lf 855785096552431766) (lf 139653412798566) (lf 855785096552431766) (lf 855785096552431766)) (lf 1761367) (lf 132507057856689)) (node (node (lf 14832345237) (lf 15301640199) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 8265136760400524181660) (lf 70927023743073)) (node (node (lf 8412490009117514285188) (lf 136349643374616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13356277955) (lf 1612345848116068390) (lf 3227925))) (node (node (node (lf 1417373) (lf 3408225) (lf 1417373) (lf 1417373)) (node (lf 16040452267) (lf 131954818023496) (lf 16040452267) (lf 16040452267)) (lf 15906480331) (lf 139104127590605)) (node (node (lf 100615985504407) (lf 14227767301) (lf 100615985504407) (lf 100615985504407)) (lf 31339638497305) (lf 15101255833) (lf 827445)) (node (node (lf 12819095707) (lf 11274616849) (lf 12819095707) (lf 12819095707)) (lf 69823350956091) (lf 69825364451359) (lf 141304358969569)) (node (node (lf 127005875314855) (lf 136350717116456) (lf 127005875314855) (lf 127005875314855)) (lf 125907840344261) (lf 57731273498665) (lf 3195173))) (node (node (node (lf 1695903) (lf 3342703) (lf 1695903) (lf 1695903)) (node (lf 132503030833321) (lf 125358687682646) (lf 132503030833321) (lf 132503030833321)) (lf 14027448519) (lf 132507192090831)) (node (node (lf 10268893333) (lf 16643981317) (lf 10268893333) (lf 10268893333)) (lf 106115288703129) (lf 1794139) (lf 1925339)) (node (node (lf 88521357631641) (lf 14630469649) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117047) (lf 9371954918370892693662) (lf 9482770506747171569856)) (node (node (lf 101716168335525) (lf 138550545711156) (lf 101716168335525) (lf 101716168335525)) (lf 127007083520195) (lf 66527500509225) (lf 3424567)))) (node (node (node (node (lf 303109) (lf 3375433) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (lf 15638012103) (lf 8855486620552901755048)) (node (node (lf 84672462880915) (lf 3506557) (lf 84672462880915) (lf 84672462880915)) (node (lf 34638307581975) (lf 138553498501216) (lf 34638307581975) (lf 34638307581975)) (lf 8855446076609906966672) (lf 62129722499121)) (node (node (lf 1286173) (lf 12885426183) (lf 1286173) (lf 1286173)) (lf 35738222026797) (lf 123709890977949) (lf 17249067247)) (node (node (lf 55528894308389) (lf 100065759117336) (lf 55528894308389) (lf 55528894308389)) (lf 106115557171377) (lf 130307766132901) (lf 3293453))) (node (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4228259887) (lf 15705047104) (lf 4228259887) (lf 4228259887)) (lf 1053955576194228418) (lf 132507057873125)) (node (node (lf 7822122132367603810436) (lf 11274616837) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772813353) (lf 17047568510) (lf 31339772813353) (lf 31339772813353)) (lf 188022797295638) (lf 8892402629997261095088)) (node (node (lf 2214846487) (lf 1916935) (lf 2214846487) (lf 2214846487)) (lf 139101174472885) (lf 1826911) (lf 70926889590881)) (node (node (lf 56627600613411) (lf 100066832859176) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 131407277777063) (lf 3277079))) (node (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 117661971955796) (lf 1450033) (lf 1450033)) (lf 14832738501) (lf 9298240007368015970476)) (node (node (lf 118209782145171) (lf 14630469637) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023577) (lf 16711950549) (lf 1693423836756508728)) (node (node (lf 8191210140627843104918) (lf 12214255633) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956063) (lf 123710025162959) (lf 141304358772929)) (node (node (lf 6715398561535624495238) (lf 102266661453876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8412634141899923931268) (lf 66527500755017) (lf 3309863))) (node (node (node (lf 139273) (lf 3482023) (lf 139273) (lf 139273)) (node (lf 8855234388183685070992) (lf 136353804124246) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16040714443) (lf 132507192058031)) (node (node (lf 10268876937) (lf 17046683653) (lf 10268876937) (lf 10268876937)) (lf 136901614280857) (lf 1558297154291458122) (lf 2072701)) (node (node (lf 123708011454621) (lf 15301640209) (lf 123708011454621) (lf 123708011454621)) (lf 140200551833759) (lf 70925010214945) (lf 3187075)) (node (node (lf 128104984289447) (lf 109963377180726) (lf 128104984289447) (lf 128104984289447)) (lf 127007486173379) (lf 128108608659625) (lf 3391803))))) (node (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 125356540198966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1646665) (lf 136904835915945)) (node (node (lf 1319057) (lf 3408249) (lf 1319057) (lf 1319057)) (node (lf 103916265447589) (lf 126458467762266) (lf 103916265447589) (lf 103916265447589)) (lf 1712209) (lf 131407411994799)) (node (node (lf 50031738740763) (lf 1187975) (lf 50031738740763) (lf 50031738740763)) (lf 9150449853405433594024) (lf 53332555817045) (lf 17249050813)) (node (node (lf 1335331) (lf 1917073) (lf 1335331) (lf 1335331)) (lf 1581121) (lf 12987084341976316379168) (lf 3350935))) (node (node (node (lf 1613957) (lf 3539273) (lf 1613957) (lf 1613957)) (node (lf 7315365933) (lf 131953878499386) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 15906726091)) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (node (lf 1396149973036613654) (lf 136354743648356) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 5704818709) (lf 111225898279995991730552880)) (node (node (lf 10537361557) (lf 14228185172) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 139103322218709) (lf 70927023841401)) (node (node (lf 125905692565667) (lf 117657945423896) (lf 125905692565667) (lf 125905692565667)) (lf 9445602264933595545760) (lf 127558718357668) (lf 3260687))) (node (node (node (lf 630801) (lf 3539287) (lf 630801) (lf 630801)) (node (lf 7449600047) (lf 116561655005256) (lf 7449600047) (lf 7449600047)) (lf 6241787981) (lf 130307900350637)) (node (node (lf 47830836387863) (lf 12214902838) (lf 47830836387863) (lf 47830836387863)) (node (lf 66524816023607) (lf 139654620758136) (lf 66524816023607) (lf 66524816023607)) (lf 14430036119) (lf 991333)) (node (node (lf 6375596055) (lf 16644104312) (lf 6375596055) (lf 6375596055)) (lf 7084401006900703232156) (lf 69825498701911) (lf 70926621089889)) (node (node (lf 56628540203047) (lf 117659019165736) (lf 56628540203047) (lf 56628540203047)) (lf 55531042054213) (lf 127558852591782) (lf 3490073))) (node (node (node (lf 1302673) (lf 3457383) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 15705210964) (lf 35737416605737) (lf 35737416605737)) (lf 5302214727) (lf 69826572574799)) (node (node (lf 1253401) (lf 15301910628) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 16711950537) (lf 2089213)) (node (node (lf 35736342732825) (lf 12886089792) (lf 35736342732825) (lf 35736342732825)) (lf 69823216672799) (lf 122610245099727) (lf 141304224686273)) (node (node (lf 57727112241161) (lf 119858847760436) (lf 57727112241161) (lf 57727112241161)) (lf 56630151028807) (lf 62129454227497) (lf 3506473)))) (node (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 136351656640566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 99135754491495030974873608) (lf 136904835899593)) (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (node (lf 103366442524836) (lf 138553095848026) (lf 103366442524836) (lf 103366442524836)) (lf 62127843418185) (lf 9372026984762097385646)) (node (node (lf 102815008792731) (lf 11275395112) (lf 102815008792731) (lf 102815008792731)) (lf 1414164371881812010) (lf 68725718605909) (lf 2089087)) (node (node (lf 11208532131) (lf 16644186232) (lf 11208532131) (lf 11208532131)) (lf 96718788228421268288241696) (lf 15101304993) (lf 3514795))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 12685025453) (lf 109964048269376) (lf 12685025453) (lf 12685025453)) (lf 113813212455107) (lf 68727060930661)) (node (node (lf 99516339626131) (lf 1105925) (lf 99516339626131) (lf 99516339626131)) (node (lf 104465954168998) (lf 131956831289446) (lf 104465954168998) (lf 104465954168998)) (lf 14295802005) (lf 132507192107185)) (node (node (lf 12684894365) (lf 14630838362) (lf 12684894365) (lf 12684894365)) (lf 106115557187757) (lf 139103053717709) (lf 70927023808625)) (node (node (lf 125906229469349) (lf 126454038577176) (lf 125906229469349) (lf 125906229469349)) (lf 4765294659) (lf 61029808136231) (lf 3424531))) (node (node (node (lf 1286289) (lf 3277149) (lf 1286289) (lf 1286289)) (node (lf 16040468655) (lf 125357748158536) (lf 16040468655) (lf 16040468655)) (lf 14027432139) (lf 132507057823917)) (node (node (lf 84022336846697872777953286) (lf 12885991488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953542185) (lf 16711868629) (lf 1024085)) (node (node (lf 10805829783) (lf 17046757502) (lf 10805829783) (lf 10805829783)) (lf 35738356244535) (lf 52232909938767) (lf 141304359002361)) (node (node (lf 127004935774371) (lf 126455112319016) (lf 127004935774371) (lf 127004935774371)) (lf 117111747289283) (lf 62129454243941) (lf 3359007))) (node (node (node (lf 1433735) (lf 3342701) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 139652204838996) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7449731143) (lf 13503584177088541343790)) (node (node (lf 10330428896601853558792) (lf 1917061) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614297257) (lf 1008923978503880856) (lf 2089195)) (node (node (lf 87045020344130017658339344) (lf 14228267092) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405471) (lf 9371954918371161194702) (lf 141303956119745)) (node (node (lf 89464347826477860678582280) (lf 15704948788) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630687948871) (lf 66528037642313) (lf 3391797)))) (node (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 837765199746654370) (lf 109963645616186) (lf 837765199746654370) (lf 837765199746654370)) (lf 13490512069) (lf 136905372803241)) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 846777897163456660) (lf 15705309280) (lf 846777897163456660) (lf 846777897163456660)) (lf 132506252353743) (lf 62129856946225)) (node (node (lf 120407194820755) (lf 12214919222) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844155546) (lf 68725987057741) (lf 14093889002892771967038)) (node (node (lf 1351717) (lf 17046839422) (lf 1351717) (lf 1351717)) (lf 141300197744829) (lf 1876069) (lf 3195149))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (node (lf 15906349229) (lf 123158187999296) (lf 15906349229) (lf 15906349229)) (lf 129206375243971) (lf 68727060930605)) (node (node (lf 117110136316053) (lf 1187973) (lf 117110136316053) (lf 117110136316053)) (node (lf 104465886920854) (lf 16108044400) (lf 104465886920854) (lf 104465886920854)) (lf 52232641372183) (lf 141303419314385)) (node (node (lf 14832607389) (lf 15301927012) (lf 14832607389) (lf 14832607389)) (lf 139100906021045) (lf 9298167940976811344028) (lf 70927023743041)) (node (node (lf 8412526040113556504708) (lf 138548666662936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713411) (lf 13208364209916567142438) (lf 3277077))) (node (node (node (lf 1679517) (lf 3440993) (lf 1679517) (lf 1679517)) (node (lf 12819226791) (lf 136352864600136) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 139104127590573)) (node (node (lf 118209782161559) (lf 14228168788) (lf 118209782161559) (lf 118209782161559)) (lf 66524279119913) (lf 16711868617) (lf 696373)) (node (node (lf 12819095703) (lf 11275477032) (lf 12819095703) (lf 12819095703)) (lf 35738356211759) (lf 69825364418639) (lf 141304358969537)) (node (node (lf 127005338427555) (lf 138549740404776) (lf 127005338427555) (lf 127005338427555)) (lf 125908377215173) (lf 66528037642343) (lf 3227941))) (node (node (node (lf 1695919) (lf 3375473) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 126458199326806) (lf 132504104607917) (lf 132504104607917)) (lf 14966989007) (lf 132507192090799)) (node (node (lf 10805780631) (lf 16644087928) (lf 10805780631) (lf 10805780631)) (lf 136902151184565) (lf 52233044189259) (lf 1925307)) (node (node (lf 106113677910173) (lf 14630920282) (lf 106113677910173) (lf 106113677910173)) (lf 105015911309471) (lf 9371950412022486253726) (lf 9482770506746634698944)) (node (node (lf 92919941079177) (lf 139650057355316) (lf 92919941079177) (lf 92919941079177)) (lf 127007486189767) (lf 132506789404901) (lf 3473719)))) (node (node (node (node (lf 565253) (lf 3408201) (lf 565253) (lf 565253)) (node (lf 7315234859) (lf 123157785346106) (lf 7315234859) (lf 7315234859)) (lf 14027399365) (lf 9150634525732254580904)) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 1396149973103861798) (lf 139653010145376) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8855446076609906933904) (lf 62129454063665)) (node (node (lf 2214830107) (lf 12886007872) (lf 2214830107) (lf 2214830107)) (lf 35738222026781) (lf 121510733455565) (lf 17249067199)) (node (node (lf 88255274414894044026257412) (lf 102264782405656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557105825) (lf 128108474179749) (lf 3326221))) (node (node (node (lf 7379382255801213173892) (lf 3408215) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449485359) (lf 131954281152576) (lf 7449485359) (lf 7449485359)) (lf 1679437) (lf 132507057873101)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 136355548954736) (lf 31339772813337) (lf 31339772813337)) (lf 188022327394326) (lf 9445818464107209818288)) (node (node (lf 4228128799) (lf 1917063) (lf 4228128799) (lf 4228128799)) (lf 139101174472877) (lf 53332690034775) (lf 70926889590849)) (node (node (lf 30239724216359) (lf 102265856147496) (lf 30239724216359) (lf 30239724216359)) (lf 46734143692867) (lf 128108608413863) (lf 3375385))) (node (node (node (lf 385041) (lf 3539297) (lf 385041) (lf 385041)) (node (lf 62125695688749) (lf 119860995244116) (lf 62125695688749) (lf 62125695688749)) (lf 15906480325) (lf 1957999)) (node (node (lf 118209782210711) (lf 14630821978) (lf 118209782210711) (lf 118209782210711)) (lf 66524279021593) (lf 15101239449) (lf 17249018089)) (node (node (lf 1318945) (lf 12215001142) (lf 1318945) (lf 1318945)) (lf 69823216705591) (lf 140202833862871) (lf 141304224751857)) (node (node (lf 8486285992611741450374) (lf 105565196386356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630279) (lf 66527500754985) (lf 3375401))) (node (node (node (lf 270353) (lf 3506545) (lf 270353) (lf 270353)) (node (lf 8855301943827497320592) (lf 138552827412566) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14966972615) (lf 140203907735759)) (node (node (lf 12416393365) (lf 17046741118) (lf 12416393365) (lf 12416393365)) (lf 136902151184553) (lf 1558297154291458074) (lf 8389500989)) (node (node (lf 7084274890716363292816) (lf 15302008932) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7084410014100092207262) (lf 12987084341976450695248) (lf 3195139)) (node (node (lf 101716705222821) (lf 116560447045686) (lf 101716705222821) (lf 101716705222821)) (lf 127008023044291) (lf 136905372803303) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c6c4744b4d8e4a007c00d874f0ea62c7647c88f10a26124c5d084a896371c9441a88f10ebe2f1241ac01f0032124c2ec8661176610522bec8d9017e007c00d8019178e134c26784d711c22354468857d069a20d4466816d163a03cc5ae88fc906b2cbc41b8789106a23145b18b1a965f007c00d8bca963b0d341ad8ba5118915f626b88d1099e235426988e10afa23f45e788cd003e006c5e688dd095220dc3c48835169a231241acb1d0fc3207c3f0801f003a00642e68b8703da105445e8493170115f626988e1099e235426b88d1179e233400f801b003220d45e688dd0afa12a441b8789103e10542e68b1c906b134c47084cf11aa135c468801f003600645e688dd095220d441b87930f12228440f87150a7a15ec597840c979b007c00d801917992d763e08789106e12a42898b5c97a31b4c4724bcf803e006c00c816d179b03cc3e08789106e2f2e25488dd8a26141c46e88f8979319ac3884bc78e4a236405f801f003600645e488cd0ede1d8c3b688e111f223c426784d711aa23442898493095220dc3c4881f10aa10345e3857e97931c9446c80bf003e006c00c84d3099e135c47088d511a205b407987c10f861f143c4878b0f1a20dc42b88230952144c47c875f11e2124c2c2840d178f14f45974bc58d9e23e25e1cb770f7d2f06326805a977f22440f687e98f221fa25dec63d0d7916e633085b88fc7222c3f14bbb87ae168a5cbc651172d2cc61ba8b3e96471d8c5984b1396462322430c2b9003e006416882d9118222f457c81d50dca23a42e6861911a221841f48b1310d12ee63728b590b9a186430b88e911a223c41f48bb78cc216c25dac235036921862e681b903aa186447488d107d216d22cdc2b901ce20740f588c105aa22f45da86e483d7218440e87df003e007400c8af916c606e41b886e50b9a2ed445e81eb160623a430285f90bfe234447288f1082a1a742cd4b03915e007c00c80170b5a077c007818f051e0a4c19d80bd09c22c0a5dac5cd003e00645ac8619160623a25d9cb330e252ec633085cf0b652ebe1f484b8975b0db41584b6b83aa17125b3c01f003a006457c82e703721b942e68b6b03da2d9c4684b7396e62d8a5d5c5470e292d861a68b6316c12ea61fc85c2974f1c445cecb2910a50a1600e801b003203cc1428b9d0f812e965b18b989747095c03c4ba19072161c5cfc78b10ad2dae00e80190b9a18645b54b9d91321fba5c3c01f003217345c38b9b882a124c4784b998dae23025cbc65300b52e5656e87de9727223c3e3c85d0f8d2e46453878b0fea0a7a5c7c7f1171b228c4034b8b8f1622223e5c8930f952e26444888b10152e1e2ff861711d2070c45e4b85853e2312238c71508e21c4a46ec6eb11b91f361ad829e8f471504032810b0f4622543e64b7d85d60dd447e8547116622bc1b8837300f2005c1cb86d10d9a1b3c25c88c111ca23541ef8b7c97070f3c5bc4b818c2e23c25bfc2eb0ec61b944598017067a2be414783ad031e07e4116827d0c1206d25bec291051e02cc05c81b10352005402d8b7b87a62de621783ba96ef1e4c450871496eb0cf417083a696e722bc00b8af905ce095c37284dd11aa1b4c47285f90c22077c007818f051e0a4c1a280bc96e31d8447c8b6f8d9e137446a4b6d851a16a25b5c1ed11792da63f2838d0f1a20325b3c411117a0fa40ea88e896cb2b9c2d94b6385ce0ac25b0c6d111812d7e3c687e496bb1b9c47c4b5b8cae016a5acc60716af0bfc3724b558322086244bc899112d2d4e2fc85c295ff184457f4b5185de2d225a7c2eb115e005c57c8b3f04ae077c007818f051e0a4c19d84cf01792ba657488a0969b134c470816d119a2d2e175837505612d260ea82b2968f1d5c5a2c2f70dc92d0e3988b418a821c5259fc2e105612cf613c83ac9677197c2e24b3985e60a3a59bc2ff04f2083259ac33f00b52cce594881c96631b4447c4b2f87be1322596c72f0cc21b743898b2b910a2ca645188a0964f06bc1474b2587ae169a591c6ed11f12c6626e8b188fb7220c3ed4b218ec62c7e17586e4963b1b9417b8b1b899e230458cc6d711a92c5e57c88c1003a006c142831b119a0bac1594b1596221f9a589c41116231e3c4124b0f8d8a2c3647c86e911d92c2e25c8b098e362c1e420888b114d2c1617b876d0dc92c0e46883e908212c061ef85c695ff1b544724afd8a0a13f257dc33d07592be617382b295ef228c4314af587b212bc14a833b0672016a579c5a70b4a117c327805a95e3169c2d2845f07b52bb62408aec95df073c30385c695db096c03c4aeb90c62ba645187de95cf21f44334ae581920a82571c1c3053d2b862d485a30c2206ca3cbc7a30f0301343c087968ef71dec0004adf800201343bd88930f292b7645187f095b7218c2d84ad986be1c4a0e2c1c5038e2b5600080650efe22543d14acd8f460192565c8a311090b4e0ea85c685830b4c51f89fb15aa0b0416582cd057227044d086c70d9228e456c8a3085a70b4c5068aaf058e1b742e68acb0bba1b242d18a5507ae2b32169cad505720b1c16d82dd05a6276c4de899d0d8e1b2450389ff15b306bc56bc0b705252b5636e85cd1596175c2f786c90b4629941eb8a5095a706bc2d34ad193f62b3e16d89bc959b29942eb8a6885830b0416389de95972b2c55085d715492b2e2e885e3155d) (ReplayFast.packedGroup 6 0x25ba5f1c78d11092f8606484bc97bf1b2c4c74bdd8d92263a5edc6d712b52f6613686a297af0bbc59a481f8e72207a5eac2fb0dc92f4e0ec85ca97a307642e34bcf82da1a7a5e6c6ed0dd6258c4bb881186aa2d023c8c79110212f2e2a38710978f05b401d82d901e52f1624987410d512ee6173828e976b124c3504bb38e9a124c3544ba58cbe16ca5d0c3c107c210425cdc0c9069e0a825ccc5bd056d2e1e28283bd09652e162ff875f0dc91fc63f888a30f7d2e0604f82928147240c459807b0146029456f4b7f8cbe170a3bfc8950efd2df60b683948f2f1e5c0324b73844a08841ca4b7181920a8a56dc8a315b52dbe0b2835907251e5617d820e8efb1e54026477b8efa1dea38bc73706aa1c5a59ac1d504190d061a08b3496cf116c22b85a296c319f40eb85c496bb0ba415748bd880222f25a8c45d07b52d3e1ff8b4d0b86132433e867b01be01e25a6c01307fe170c2e3867d03b92c3e5878b4d1386179c5274b4d8be617944e64b3d8cfa1b02597c97309a625ea591ca5b0bda2aaa587cb0f15492c764c58735132d2c6e2d388e696330b5401d80f2962f2a04589c4cf14dd2c3e52a85ed13a52c0e5818a510bda273a581c5d30baa270a57fc33d05212bae1fb85c291fb19e42e148f18c021712411c87d104522f633d85c290c718b42d148618372172a41ac53f0b011e4e0dc829e87170d7c5d5437985fa1b9214dc8f506f20e2c15c80e9117202fc00f80190dca173427284eb09d2136446a88d111c2236436b86d31182239430485f911e223a424983e9082a20743c988630b6a06e414d8860900706e415946a58f2620f425c438b86f223d436f872501d222e405f801f0032139427584e909b2235446888e111b21b5c36786d3118223e4472875f0e9e1d8c47888fd119a124c40188350a8e2eac47488a10f2620744298877082a10342c285f307be0e2c45e85c3035e197c35285a486f323d41bc88c101d222e436b84e511a91a9631686a4903f151c3c5c35b0e290de640f878b06f123762a38bab10772c1c25c4837911621023f0caeb03d91e2e40f80e9117202fc00f80190e4a139427584e90dbe235446888e10d9e23e43af874f0ec623c447e88cd0926151c4018715106a228445388e90f261e2c40e87f5082a10342f983df117a171c0dc81d517090de607488b905fa1b9405f84e509d613a446a88d111c20de4597478d914620f23c4cb9f0afd0de641b883b0f121e343f083791189218657c88c4903f03a445c84d911b1200e1a6835b16c623123f7c26d03e10da603283690fcb1e9c43888028f8b06bc30685a481d303a458788f48f570fa42d84787835e183431e85a48b370bcc59e457d865a0a3a25bc0650f0e1eaa1bcc7e510462d9a0f5c71907261a6c2c240e98afa032446280bf03d60ae40748379096e230416a88bd15fe1b9225bc0bf0afa032446281eb057203a41bc8861119a166c3c988a110c6039c00b8b6315f21b941b8837511fa2ee425b88e10f8a23e419e8b7f051e163c0c7870d0b3a2ed23e2c0bf0afa032446281eb057203a41bc8861119a166c3c980e7114212dc5b788e0896f2d8c1ba88fd06e60dc41a688b30af22eac39588f9067a2dfc148812d03010de625b83788d3f124c2c244b78e4a2d8c57c834d096e23343b787630eae1db447088f911fa23c42a38bab11421e4c42985850b02124c28988d109c2235225bc25703721b7c15c80e7070e0b6445e81d511d21a7c4708761096e23e234fc387069a1b7c39284b711f21d7c3a788f111fa19842a38bab106a228445388d10f261e2c270880710a6219446a85850b661b4c34f88e507220c6459344b7916622bc00b86cf0d9a235447284e1035e00fc149828f041e12bc05c822f0b56016c326827e86f323041688b2311990a1643188a3103907ae05f857d019223141bc8285119a07ac46084b71632238225bc2eb0dca17345d688c9003e006436b86d511aa239427086090bf2234447888e909260fa420a881d103e1e4c3c488630fde16d40dc8b1683d715f406488c5017e0de414288cd05d61b942e6801900361f14079815f01ce007459f8af903d60d341ba837103721e4c47e8b7f10c62ee447c88bd03da1f9c3c78825160623a42ff860511e2234439484b68f8b007c00c87c50f1a1f944118b6711821b9436b86d50b9a235447284e109ba18244688b9b11c10a16073828502da238426e88d517322dcc5e242858036006407987c50f1a1f944118b6711820a1446e831b162512de00f80190fbe1f9c3c9878f1142209438a84b708210de61bc8b7111c12376193828486f31c9446286e106f205b446687630eae23e447e86d111822cfc1a68bab114e1e2c4208b7c86f31c9400d801901e61efc3c988a106f223343b1875711f223f45b08baa86f3006400d80f30f861e2c40587bf0f2622841588725069a0e3c5d588fd0e9e0de447c8321119115f646c80bf0afa03a458d84cf11aa2e6415c86e50b9a2c7446684d711a2133c46a84d311c2039c00f801b0032237425488370f12207c20a849311e2185c2ff88bd169e0b244624b1d899e235415c82d9117a1b943088bd09637134c26784d711c223544688b1d119a0b141688b1b118a23041a68b62963b1c9400f801b0ec61db458e4b1b89a6238426788d509ae23445a688fd058a0b6446288bd16a2)) (q (ReplayFast.packedGroup 6 0x204a019c8b5100900860108032805322c40144017802e2002020c021008100f6010803c807f008401f400d801a01e2005c00b00f100260048078802b250c00a490b92560052483c9270029241648f8014915f245c00a48a39296005244cc933002922564a380149127253c00a488b927e0052441c923002921c6489801490bb242c00a485192760052426c937002921264878014908b246c00a482b925e0052409c90700292016482801480df01bc00a406d80da005201cc039002900de01b8014806700cc00a402980520052400c8af002901c60388014806b00d400a404d900a0132000c8050001019642880648f3721c43cd478590e21e123c1c8830f051f5e44187d68f6b220c3da47fd912a20aa3eac8950fa91ece44a87b28f73224c3dc479f91161e7a04ac89901291f3e44c88488f9322643fe414b9146052a3d7c81310011eb640987c88f53217442647a790ba21120a5c7cf029502563d680948f3f1ebc04a40658f5201923cdc7a700c901363cf804c8f331e6402647858f360132000c78500011e0e3c1800095eb009c57a436b8cc20daa5f5c2c317d52d3e0068b4e969b00345a641c5805e07121f8c039190d09be040826e82df01fc0b7417380fe05ca0b8c07f02e102a600d80a8833f00740cf40d1805a0342067c02d019d072601781c8839700bc0e543c980620fc200fc01f079102ae00d80aa892b020c24a4c7d85ee15f263bc2f319252bee3b18afa977b022c63b4b518bee2ef2250c02716a1127e045849e880700e4201440580721012020c0330081127604584a08937022c24d427d8116127205dc023017502f601180bc84f7022413e417f811209ea043c08702fd00f6019803c830b021c0c2403f806600fa0c0c08703012bb601c8aec81c300d407040e3806a038a0eec03703b9039601a80e487b7009c1ed427f811209fa0c1c0870305078601b81e083bf00dc0ef43dd804e0f720dbc025036d06d601281b4836700940d94c6d88a231b263dcc7d18f5331632285a4998705b4168838e99831aec23c86c2997f0afc5724cbd973a1612580c1b9160132ee17f8c968c830f542d5463f8c7e190402d47a18f42019265cc5630e4532de3628a6c996b104c20a83af079132ce1238245053d32c62a687148f3b0134428879c995f154425c4cad8a16297a609c5930d8521f6394849318262f2a43dc87b10fa2162655c0c9057e0a8c5f784c09043222c41084128eff1dfc0004ca9847a08ec14f4817912a205a653c6d113c532961ef85c2994703244d24ca1960e2f8264fc66114c93276007809b062e1bdc10c47e583720a8a1b5c6630cca01943f2836a99371efc0784c998c2e1b9264bc6110dc931be63789e29083222c42084bc992b10e41dd4c93835e15f25e0c3d50b45196e3278bc08cb3196402c865a992307541574c8f86be0c4261ecad90e262e361aa89fa8707032461e8c8c87030e0c0398380907b2e3441e4c8d819212fa645c8670e2521962db88651116229c3894c8981de03b40b689cb00762932643c40308ea120435e4c85862e1bdc12a8218990714c4297805a990314ac296805a98ff0a4c1478133017931f637886f9145931ee54886f3143931e6512832114792bc657880270b4d31de22d849a98eb0b0c639c34f053d31c630b8bd4974700dc5d14c6f8dae1b5453147a191261e82636c3b7087931ae54684e114951ef603280cf0f4e21c43de4c6984da1aa2633c6c318cb18f44c34bbd811602243398bbc9073222c41c4c63906e12e25cfc8a70f87222c3e1486790ce22a2412cb9f1049315662a853a98c31be44b14c5f8d9e25ba62ecbed12dd316e44588208ff7204c3fd4c5987be02fc2644c578a42303a62ac6f5130d314e573884298a331244064c4f8d9a264a626c5f90b89312e5f186dc989321f443d4c478926102a622c5fb177530ee6058c17097130d63058bba965f192c04580890ebe2b2e30486c28a772b2c2bc853b165e30d44c74be7835e17f42d3458d86aa1c4a29dcacb1876263c26e896f17ce30ec4c78053009e2b2c26e853b09ce25ac274895312de16344bb86d712b62bec4b38c2f0aa230fc4af82e70dca18242fc898b13061cdc621c66107d2310641d8710987f03241628be106b630f65f782a095f7022404382f715f530ee61a8aca8f4b1e940324c3987d212fa61bc5f70b4520a64498829085530d636286c91326149c4b74acb809e014c61585389143228456586dc98670fa4618c4b91086219e43e88670b6130be3738996985b17d436e4c2b8dd2261a614cb9d0b01309e1af871517f60a82612c16d0e961604444c8890db9216e42e885a98470f4c2ddc5a30b760eea610c6d11325307e270896a983b05b45f08c1b982e16023c4c4930f12210260cc7570112021c1ba82eb0755305e3c68852982b2fe42db4c138d42304645088a310ed303e3628992981b1b144c74c0b8e8e2ffa3c7c78f10b5302616e84d112a50c1e18380b70611301e2ff86c0980b197c3884c0382da1602600c1c30b652ffe249857e97fb1cdc1ad8b910f152fee45387f591161fd25fcc8a717ef222c4324bf58d9225ba5f9c35f0e352fc602788b701ae037405e478f97661e3c43f4bef908a2e7e42e87f891132e7c4444bed8d9e264a5f5c5cd0bf218244c1898b03862fa613681ee97cf1b4c4bf4be58dae) (q (ReplayFast.packedGroup 6 0x235a70fc6c51125387631e88ee9c37170c70cc5c70cfa077270bc20b041e092c13f4e158f3a03ba487c26d121d384e26e8e118d9e235a707c6d1112538363c48bae9c171b544264e098dae235a703c62f0029381606482a10ff21e9c5f04e039b6e0e3a700c6ef11dd37fe39c8547129537f63a68bfe8c8f191c322805a9bf702dc1484df9897e37de62985b49beb0fa42f0803b0b6a0a142094df3838603241f485e100763234421884716be1eb43fd81ef01e20e241524daf9b5e104a1f7c3ed07de2b526f8c343068a016a6f7c0c9137137b63688ac89bd70c8466e4de9835e1692195c32b02ce0e526f3c1af0c8e191414782930266016a445c97b00160024445446d85ce0aba0a4c0310f0211b40a48acc9bcb0a8412182a287c30f8425f4de383aa0bbc1054d798eda35e26f0c59d0b3e118a6efc00b001a00d26eec6730b89376e31e8ab8986f0f6461b4dd9810601f420a89689baf18f455d4db3877a36ca6eac55114e9310633383e51881374e078879d8f5a211a31cc79d0c71371e1678dc69ba32fdc3d545618e221984556455d8ac215746a94dcf98921a826e6c08301021a9a1b0c3610cd21c4a5adc65516b5372e37486eb151137263218025004e16a26e3c3551b8e341438a4dc7863634926e2c2d91b09370e2498bff091a161428c8da4878309a435442458faa17d401d8c87018210440cf83c10efd08fe11f824503dd37060f781ed044209ba6dfc2d902da0e4a6dec1bd0b6536ee3d980a8995b0d546564db98dd227ba6dbc79110bd35760cb8d5c9b6b0f8425c412582d604942c04db3813e12ca6d8c23d03dd33b631b8cec979318d435048678cd60f9c4338bc890db09a431b86a28917020c245463990da18e26d7c78d103936b61aa8cff863633fa6d5c6e9147936a61aa87149b4f16146958da582c61e5a6d1c4931a95368631e85a29b3b14346ce4d9f86aa330e18d8cc28247124c5ff81230b09367608284fe9b3717cc6a54d99807610426cbc16f0f361f4a223c585088e16026cac1db0b95364e18887c91011364601d83c988260f2420a4ce3806200ac67189209b1f28bc3b38a54975317ec5d44d3b9a762b326c6cae70b6d362e3348cee9b130d8c1b08acc9b0f12241f284129b0b0d546c1c321195b05b41c7490192b60024006800b109920b62898cac800310ac416804d120200026c0c145027e03c26bfc00b102535f600588829af71f24188448d8a2e12326bcc609163d35de3e88acd02de35d624485849ae7133c27289a68037006c00c80e901dd35c61eb85aa9adf024c25e4d6d8bba273a6b5c9f10cc227b26b4c5470979359e5a983ff15e135965c887129ac7064c10b4d61948a0d3c5094d5f80fa02040f84d5d877a16a26adc95309b225ca6acc6611475355e30486e49aab03244cc4d53801a002401b4d51957618f46a44d4f9576353632385a89a9700ec20a4d498bee16926a3c63109221a826a2c0c9136d350e0e18bfc9a8319cc2e147af8f5e22b269fc5f90c1234f654a8661153134ee28a85110f0134e63308ad89a6f14442464d3597fe26ca1e4c3af079134ce4c089390f2d34c62fa8a4e9a5f05b40784d2d838206f456a4d2b8a121236246857e9a53169c2d182350365349e5b3849a9a4b09b41c64d2381ae0ac20e5c1f103de06240e54d2184da242a68fc6e91579347651782eb13f9346e55b849314a534662fc860919fa124c5574d1790b615fa68ac6611a272e9c5ff4d11877a065c2d34d0f83ba3436009818f15e1342e3c484b89a132c1c3884d079756330c682c7911159340e30485a49a030d7c5714cff84da0b3c1c64cfd8bf2183c5284cfb86be0a8267cc8a50e2133de240840299eb1ba45294cf38c96168a678c3d3077533be13186a699db0d8c1b0879699d71ba455c4ce98bfe1b92673c0bf056133960848ade99c7124c2094ce1810601fc2c24cdf952629d429f8a8492ef25dc00680090016200266ec26d120920a6414881499b71bbc55d42f185e21b9266cc16f0f0a1f4a66bc001103533564f3853f13c9333e6678cd11506334e2a88a7299a315042a38a70999f2a7c540853f1521333654d850b1519332e1a783210719122e248848b0f2d332605c833b0521331e06484c09927324c4de82df1339324e16682cb1331321e16f803b03e12f3654f850b15212ede32d805b07b216a25c6c6010b85253e54b850b1511252e4a7894a965b0d541af89fa929f1c544a38b8c929728543c589f8926724cc55b494786be1c524a1c4930076104a2b9c02500460a4a2b7c57300ea15ba49fc15901c124ee5f782a2808302140204937926e26f41628998926f0b64161899c926718bc551492f9526142c542492b8da2276a493c9a90192280a491c8010a16222a48bc00f122d247e01c80370b95241e0c889069237281c17889ac922f02cc489c293052208cc0da490f869e0b0c1c6490b82da0b641ca4907845206ca482c34f0586070c14f8b8f0719160e2c1887b0d5123ee39c8bcc91d7175c59648df8e562f2a45bc5cf176d00564798014915f236c48548a391ae241a44cc8cf1209225646388ae912723ec451488b91c62262441c8f7112921c647f889290bb23bc445485191a6220a426c8c310e1212645d885c908b23ac428482b91ce2132409c8bf1091201646588449003237c4154079916e) (ReplayFast.packedGroup 6 0xb643f74e7598562fb2431c3bd10c50ca6194838c9ce71bac4bb42d38bfa0b4a738cbdb12dd39be36b89009cdb0d6c5724e6b8526025c63f453b84460e32290c5210a7539a657388a911bd399e0b68c289ccb1b444804e638d9624021b2c3650cd21c62730c78d0aad397e0dc85c69cbb262c5a8cb51130d315e62b853a9cb70d3438a4b5586da0b8402a8e59024e04b418b83a30dee09245aa828e9cb30b841484e578c2e395617786e49ca71cbc38848018566200415844a1826a128400880bc9c9b0a4c14781331c993946147833386660cd402d4e4f85260a3c2d285a70266117c726c23700b521d625b88749c8f1ea44554e3988c204dc02d4e378e1a38c625985a10529388e3018e2183a6171270fc75716b138764af800b0012003444a4e139c22290c3998ac89c231c9c39f8a449c17290c5158c73142138262e285c307ea076401c486186be2b6414f865f10c121264a9800b001a00244244e0585760a7a288c4910a22066a28ac16b0a2a1602700c15701c137c66f3829f0542070c06489ae920b26ec4f689db13e2277c4ee89e904da1d344824de795c629da135c26b0f2d000e0018df08abb000c2ae4ddf8006377a5adc00316b5191e00186469bc7000c6f34d538006354a5dbc003176d01be001806e80db000c0364035800600d2038c00300e100de00180368073000c01c491f8006247a641c0031905196e001865a9903000c640463f800618fa63fc00318fd2e5e0018b968683000c1a04af380062bca570c00315c1016e001805a9b93117c1ee4c538aa21c4258dc45108752b7e117827e91ff04a408c48f38452085a471c00311c50e6619e839911e523de09683a891e704b414848ef8dd22172473c6830b95238e32f8661123e211246dc291052a0bec0da48d78a8e30fa0cdc5470afd06660cd819915bd15ce06480ec804f054c07040238a7e12e2003c0c70aa612f2002c267033607a2001c003000e001401188e71c16000c00380050ae6008c473802705ce388a469c14f0755200e05f8802919f154425e48cb817e0d3415848c78aa21c52461c53f097915ce01188e7000a000c00385731c1522fe1f48df891771d8c37248b58c0e378a458c1d519220814441c24d04fd02960ef807301c1008e0528022909b314c25f480184ae077a011c0050006001c40088f7004638e2012c25903bd008e0138023004a0b9c1494805912e2022400c007000a000c42e8dc91c3d0d9e121823b071902966e488ee804f0d9c479880111ce009c70e88be804f001c0018005004e211440088e7100a231c05288831c8e38c442686dd110a2b7457140279002239c1b388f3004e00942fb85a6909b001c0028003014a220c42688cf0e7e1ccc71b88929003001c0028003014a388a3d1cbef097d0d9e7238007000a000c0528883109a233c3a48b1b0dba0d9c47188c71c12230c402888515ba0a84011802505260a5418c88910f220e3413688bf05f2212406488af099638821b3c007000a000c0528883109a233c3a488051c8e38244618023004a2c6c14982950dba0c644488791071a0e3c136816d117e0be445d40a5800e000c0028e091186008c012829305fa2124723884d119e231c70088ff06b6384444980a511b638142a886eb1001029670488c30046009414a8003000a001c7088893066e232c463884d119e0d6c14982fd10920bec40983191c8e22d445884cf09a6135c46b88e311a61ce40b6803b195a202c40488070f861fd43e48b2901e203cc14f8367062211c438a80c1014a06fc3d14e11800e000c0028e13115e133c7084e139c9a151c70988e29c9b2134467872d118e0d6c0038003000a38244618023004a0a4c17e8849052a0c64723878b114e22b441b8791071e05b447184d317c2236a725c7451c931b9c44948058006001c00288c7109a233c1a7880506b61bcc47f4e479c12230c15c85729c8309b471dc4930d4d38a6110838c9c13382445d8007000a000c36b88a309ca38a2707c6030b890d6615d8359019a0a825c4cb89071d155e2ab83e5097138260038005000638a40018005000e383c00380050006391c42688cf1c82238c4638007000a000c36b88a31c12200429f8c3f1c6f1b9c47f484d909a000c00280071c6e1bb44494e37800a000c0038025109a38ec47b8c7d1c6d391607787f10545390e0e183e9195538ee4268023004a1b2c461832d052938c601380250b9a169a1b3c3670542051c38a4e2f86ce389606282a09c3b387401380250c1a16aa704c02700461484259484d800e00140018e2f112638940018005000e38bc4498e3b11fe231c718884d1c86238c70482bf1c8a391e45786d7099e228a704c003000a001c71788931c62213445d84e51c113916465835f0a8e3812721c0050006001c718884d1c831b5c0038005000613744514e2f800e00140018e37000e00140018e2f1c8138ee0018005000e1b9c4498e3b1c831b144414e3f837224ea71ec7fb054538ee0018007000a38bc71cce0f1099389644180050006001c7188e249c6f1b444264e35819a12f258dc5cd004e00942f18b1a9c670fa46464e2f804600947174e318046009419e82949c5f0bdc1494e2d849e09ea658c363196138ae29f8bfe82430e4c090838c9c531b2c4414c418aae3102713c53f1bf93896365884c9c471b1c4414e218d92)))) (q (q (ReplayFast.packedGroup 6 0x25ec249890300f622cc39a85470cc22b6c4298877103a048c2c286a70d42104c205826304da09a4226803b03ca1e042db8d7715ce04fc454871889db39d4051840700d2019c03586d909da13c462b8e9b1cc513ce4c38c4f12fe18b43218c1887871b9c60742d78a8e035e2608b071755028e627897f0146262c304860d0bee263c4ab814107860ae416b82df0596256c4a9895f01ae15ec2d4818f10010f0e051898b0282313c4bf8609131e17dc4c1860d12ae173403483c312b616a40d481df09e6315433184b317e9198e05b8bf48af7035c17282b289e7313c4bf81410b52065c4c78953007615ec0e184f312bd15ee0a0808b011207b43ef8b5f15ee223436e8725174a1afa279c9530076263c73a897b18aa101c2bd89670e9605b4604888f0f8e03cc04f84b309e515ee01d8e7512f60b8415982af017e0d341ba89970e621b744468885111e2d7c4118b290f8e07b4389871501e216bc2bd84128787028c4c58c4f12fe18245ef40bb801e02ea0a0cc4f18c9028e2e68c4f12fe3a0c4c786110bf2133c4b780a31016215c43c8bdb099e25bc4c18957189e25fc73a897b00d205044af8beb05ce136460f81a903be20041578bf1069a0a4418c83c312ce1d3469241419cea25ec267896f189e25fc249890300f622cc0e184d912a60b2401d866312ce2bec4c981490e8218d431b85130c5a2ffc2c385a9028205a40cb878103da1f9c588841307ce2b343328cee8cc70b2473a897b120601ec459874d04da05b463486a716de161c74986630cca34ea051ce83131e133c627897f0c2239c40518beb92de255c25a8d5b05b2259c1e1cafb17d9028e2e68e83131e313c4bf86110bf212d42678e7118b61f8c3e18e7512f625bc4c1895709262fac4af8d5b05ce136401d8d4b07860efc60f8197035207c40f6880104d206f405f80a301dd307e63f8e6b001e20025f5cc4f12fe17e44c1861112ae17340e184d912a600ec5f581ed12ce065c57d85a9132618b40a44c198292264a604c6dd18122fd2603c54b0cce394a5cfcc2b132505260a48c5e9673182458248758642243a0a4c6c5131e05243cac06b00d2019c7328085989e25fc3088089010a06bc3ca4821835e2ce20a4cc4f12fe255c0a48821130621d44c785f11cb921d64ab81491042260c627897f09c225ac2f98e5c889739d44bd872b09c2255c034806700d61394267895312e60b640b6854710ea07645cf84030b86197c38888ab115a216c3c885811b0a112a5cfc957189e25fc270896b12a600ec4b98c551cea25ec033801107a6038469484b316c6027c1a680f3173e2eaa43ac4cf09ca313c4bf84e100ce01ac2e384030022004c1e980e115f234a2410c5df0bc2307c4c7414982923032225c50b18c10cae37c89768293255c627897f0dfa39d44bd806900a2014c2728953099e25cc19589830bf2112c1ef85c70b86197c41083d30292257c0ee818f0b4a188c32e8875132e151c5b9cca111bd0526627897f0bf2170c32f85c7037239d44bd84e112d613944a9803b09462f4403c808d0292265c3958ea30a8e237c4c588a7115622b46bc87c30fc6216c3c8896702da0b6436880f30b0207b45b98c06829321d460c898b12ce0b640a44821989e25fc4ab832b130617e422583df0b86197c2e384cf12e613844b586fd1cea25ec034805100a6168c2d3818f03ba20844c5865d10fa1a0c4cb444b92ae0cac4c18c4f12fe112c72e4b3b83722cea410cc4f12fe17e42d184e512a601a4033806b1af2259c41086ab0dca0b9c732482185b239d44bd816d189e25fc2fc85a7032e13844b5803b18aa17140dc81ed09661f9c04f87c701e5112e4ab832b1306313c4bf85f9099e25cc73a897b09c225ac2728953007601a4033806b0e82124c209881d18b62ca443c8c690d42259c32f8b530b8a100c008801307a603840ee8d2916c630641a68bab132d0cae26789731cea25ec270896b09ca254c01d83e90896262c24988210655112e627897f09c225ac267897307d213944a9808b0112182422589670eda35e437286c112be0ae432f81c3019216dc71e886a8897313c4bf860909c225ac272895318aa022c044844b132e1d4c633444b9cea25ec16c816d07d200ec2a38db2865739d44bd84930e8221e435086610487261c3778996829339d44bd84930e8200ec03d88b302da09b4634887910fe22043f18c5b10b61e440f781f11a96104c2c38585072a0e4c1958243044a112c0a44ea39cea25ec270896b10fa3a7a630cc6112ed3a8607880c91d3f133c4b94e9d832206d274dc0b709653a660e682ae9d2f1bbc4c34c079cea25ec03d88b30a2e14643c287b7015121d63a98c068ce321d43384e9586ea2d72478c67911e12e561518b9503d936ce35287bf103a03cc6d984108b3317b401d82d902da09b4249858510ae21643f18c5b189207c46a5859917653a4e1118227072935d62a58d749d2315043884c4f9856313a747c18f03693a36319877c9d171fec3e648419082229a744c7390a821e2a0f5c35b0e72211c41b879110ae229c0f54e8790a61612742cdd1114d3a0e6158c0e9d0315445d74e759cea25bc615899309ba3032135c26504d53196632897e980f022c0448679180d39fe2fc86e49cfb1a9440e4e7b817e2d8a2acc0c70ab212f273cc1a9052939de2f987ef8076) (ReplayFast.packedGroup 6 0x2b6e23d83b908752b2e30385c4932f01cc03b8403132700440704087825a021a4c7c5f70b89262e2fd85c4930f2e745d5448f891e0f14205498384ee0eb24bfc15b0b2925ee06d806c854f0d7c153497384b60aba4b7c15902b60ac24b5c1d116b9122e0b2848a92cf076c2e2490593be2774190890492c7289c3178a2092bf0b141a7884492b7174c2e78a5492af013c0048dde92a720b4530850f1505247e0e882ae9207013c005800d0012224a47dc15715d9066612c8067809e019a074c0e9033114de1c38dfe8a670b1473644f38bf213ca122c53300ae14da0ccc02d0489007600e819891e70b0c6f943ef80620fba474c02f1a5922ce39c8dc491331ce465648758e8a3612422c7451b05148603f8d9689e72ea46b3444b91d234ca1e1c2dd18490d2e3a188748657193461b42438e72367a0f5c5f5190d079633e8e22832309446b14141832223ca051c04f0016002400688448113013c0058009001a2262042caeb0109009e04d8026810b013c004800d0016247a035c9d503aa2ac2034c04f1745019e0058d5280a706cc2d4404f80d601a403380531202013c4b58e83131e13845f2407b87ae12ca029c8b3189e25fc027896b0c1e014c4b38afb0281014e042895700f6014c161895e80f7013c4b5807b0112259c57d80a280f707944c785cd1cea25ec627897f009e25ac305898b0e8e1b744428b29078601ea0a4c2e106ea0aba03dcc4f12fe013c4b585fb130639d44bd860b1316265c330807b029225cc46f8b9e83cb263c027896b189e25fc0f28242828305044c94149809e13344b5408b86be0a7a044c0890292264c0f5808b12dd07ae0448bdc83cb0f5c5fa4149811230320a0c1490c5a013c4b58c4f12fe168c36783d712dd0226044804f12d613844b7814112e613ac4a98bed189e25fc4af8e7512f62cbc4c58c2f019205b42a381eb1ad1050602784d712d5028e2708c5c8113014c4c78089181e022e627897f009e25ac1eb8e7512f6263c3a583870a4213cc2d185cd0c26182c74d86dd12ae262c4a9889104da05b43c8839506321c3437387788113014c03dcbf5131d014e627897f009e25ac73a897b09c2183c04282e712de1b944ab84d709d61c944b9895302da014c42b885f106e1e443678993165e1d3c4c5899704da35a44658dbe80f3003c0d48c7e80a739d44bd806900ce01ac02985810a26141c739899280a739d44bd85470146265a027cc4f12fe39d44bd808b011201a4033806b00f2259c027814100a6264c3a2807b131e182448185a50d7a1d4c0cb865f132e0794195895f0696256c04282e712ae112c0b682d9007613b44058857114e361446f896312e6133c37c8977105a1e562a0858089db1f0c3f180f1100607b2225c07b131e014c4c9895309ca317a1a5c05318410cae029899300d2019c0358e6500a6264c62f807912ce01ec4c7808512ae0b0c19588a70f8639d44bd84e512a605b401d8ea08657014c4c9807b131e013c0a089030ea6265c044808b189e25fc30486bd0cbe39d44bd807912ce1d14034806700d6163438889630a820caa0f2c07b131e014c4c986d112b602144ab85e11306313c4bf8b51009d01ee60780539cea25ec03c8967189e25fc0278b2f131e1d2c0a0806900ce01ac37386eb0dda265c4bb89630a8236a44538b8b00a617342fa89571bd2398a029ce7512f601e44b3874b009e0504627897f0dba1b2c16d895b0f8a255a027c07912ce39d44bd898b1d2e265c0298e83131e013c4c185d90cc201ec4c988fb114e2fdc3d58e9e80f73a5c4cb8e83131e013c4c1898b0cc239d44bd807912ce1d34034806700d6261c37a86f712ee258c2a0850b0e2e0146455885b17fd013e627897f00f6014c1e98e9700f2101c73a806900d6013c3bb86e90d1a0792027c04f09e6313c4bf80530bf2169462a807b07a63a5c4cb807912ce101c034806b0e1a133c4c9840309da171c3ca844b03b9013e2798c4f12fe014c2fc85a500f60f4c74b8079080e39d40348051009e01ac56d8acb0dca1a3414386e906952b6e38387769597313c4bf806b03cb2d4c267840280a73a5c4cb84f31cea25ec03c896713161d34249807b080e014c4b783db1cea25ec034806700d6261c0f286f50cbe25dc2a08507174e15fa03cc4f31166313c4bf808b011201e4304876d0d8501e603c89868d1f2ccc6a540799d2e01ac0348079132e260c4c586611cea25ec2498b1d00ce1bd437489771326150438888ab10b6199203cc07b00a6101c34783db189e25fc459806900a201ac2fc85a500f2003c37b8acb042e1bd432f843b0c552b2e56586e9132501e6627897f0bf201e426784ec959739d44bd898b09263a5c58e807b00a6101c34783db132e22cc034806700d61bd44bb850b099e25cc46f8b9d03351a3e2798c4f12fe01ec1e9896f11661a3c3b18bec8d1f004c74b8c4f12fe22cc03d806900a201ac481898703ca1a3c2fc86e50b4a0bdc5ac81b283cb0edc009806900a207943154903989e25fc0458089159522ce741898e8ccb1504285857e8cc700ec16c81f089db01ac009818f0806171a226c18f0b8d01ee03d8243989e25fc27985a283cb1bdc10b40a39cea25ec034806700d6079203dc4ed131e028c4b98c4f12fe17e44c185cd0c12262c308807b12ad079629f86f112ed01ee12183e91cea)) (q (ReplayFast.packedGroup 6 0x24144fa4f559eaa3d5c54c8737146d3d5e39a8739147d3d5654f8ac30e9a291278bcabf0e6a2a6a760cec11e2d3d4e5238a6914ba29bc5328bf587d22fd27a8c135026e0a527a7c2e305253d3650d80c9133d3d2e6bb8e109e933d24772cbdd157e1d0c5204eb19dca3ac27a4ca43158a1d245604f4785ca0a4a7a2c15702aa02740364325864a0c844ef4f439aee0a427a0cf41153a1ce45214f418e5a1cac51b4f3f80163a8278fc00d00163c7a79ecedf1e593cee19982949e731b444f84f37954e1b544f94f2d954e1b345624afb955a198455b449d9e5a1b4457d4485893a121239dc73b15922b143978ac09e6b288c3308a269bcf28046f389c69e0f35dc14a4ec19d823c1c3a18a44996f1b2465b4f33815e0272735ce6b05653cc63628aba8037006c45c4e5d9cba2962797c31b06213cb653686d713e93cae3678a6e9beb070c6fa4f29997e2fec38d4f2785c2244a785cf0b1b513c961da84029d733ae451f874515313c8e3988a989e432b0c54f8747158d3c7e004885c8e771cec5638729157d3bfe04c8efe9e3b2b04521874d15393c6e7628ac915821cd454e4f1980ae01641a44f1795922b0439b8a428e771c9c39d4f158da227ca789c4c508053c4637a8f0c9e1f1b545514f0d8dd63c12785cd0511653c2627688a69e0f1ca4760493392662aea782caa30d9a2aea75bc7150e263b3c3308ed0973f3adc5cf8aa89e071e4469d4f0182b605542814eff824e0462775c6f51d693b867708ead8da23ab276cced9158e3bac5644efd93d21cac4fb4efb8d8e2a8a77cc6cf15753bde60689ca9deb1bd43758ef395763bc63678a669d7f1bd43758ebe9ddf35dc776c2e1051d3bae39e8a9e9dd31b345514edf8d8a3b7a76ccee91db22b12774c7270e622a72597c2f51bf5113e2278b2e9dcf1b444f74ed598ce3b52772c6c50d9e29aa771cac70d8a2b22770cac50d9627d276fc6c715513b765638edb8d8e2aaa76cc72b15353b5e17d828e9dab2aa436a89f49da72b2453f854715393aee75d8a749da32a542a38a769d9f2b0c53d854715313b362db8a5307d229e2765cd051a753b261f48a529d8f03244d84ec59d862b0c3958a989d871ca43a08a9e9d832b0c3968a3e9d7f2aec3628ab89d7b29f42a38a9a9d77151c5494eb98e861d0451b4eb78d9a1b3c5314eb593de3ace3688aba9d632b14757c6c914d93ab636289f29d572f7c5608ac50e8e2a72754c6cb13dd3a9e20f845707b53a9636289029d471b5c4514ea18d9a20aa74fc6f5157523f62ff88fc9d2f1b444fb4e11835e0bcc14b414782c616040a380f0844b002c11246758cea19dc4ab444f9c2229043968ac687970f2c212844f07753a4e02d8d771af93a0e2e185cb0bfa077273ac0db099139ce0d18af09ce30ef45f348639892208c35088630815122e24583929cdb1bbc5054e658bfa1712672c10519c9398e3a482db1a4921be12b81dc8c770134437863a9cbb275c729c9b71582250c54e4e518daa20aa707c6791c1d393e1ff80389c7317f42e3440188020dcc1b88e388e771cec56142258012003443841f1844a099c0f84e4d86e601a4170837112ae0aca71cc00b197138a6343868512ad388e33d867d12ad384e36086b9046205fa6ffc65b0d7937ce3778a969bc719e43ad87229bbf0b8c6484cb987fe10040048038915f0034004800b115d1a260ed80670d1232e26e2c42f090a115c1dd4db3841a082c116827e923f0b8c48f4b9385be00ec36e8b9301dd2efe16f803b177e1b726cfc22d04f5365e23a84029b0b05fc1f84d8383520a4a6bfc24b04f535f605a82909aef0cec19c805a9ad30b8c6324d679ace2684163899c9acf0b7416689fa9ac726c416e8a3c9ab708ac10d4d3b8e9a34ea6a9c1a30b4d2d765ae87109a7709b46df4d33913234147444d2d8daa29d267bc6cd14e933be2e28cf70b8d32b66418a7e99171b444f24c87835216a2641c6e914f10cc60ec81cd0c410cbe198832f00b50c1e1478307052914ee1f485511495089e113853a844b08947144c81858606ec3e64c678d9a1b444f5404f809e38e2632c04f1c9931860278e5098bf013c7274003809e000a2aec04f0ab92d6e0278b5a8c8f013c3234c5d809e378a5dbc04f176d002e027800a8013013c004400d809e003262bc04f1905196e027865a98ab013c640463f809e18fa5a7c04f169d2e5e0278b968683013c1a04af5809e2bd2579c04f15e500f6027803c807f013c01f4aed809e2bb202dc04f00b51806300867b07ee1722627ca8f118e2b2261bc04f00ce0024006800b00721722291c04f0a46147c02d4c2f8a7e2eba615c2dd0db9309611981b69843013c0068d7c9833013c641865c981f013c0d78de90b4e117c7264c0d940a070c54a4c0984da07bc3f1880b06952fd633085d919150cce027833297e304dc1a44bed846e08d414b4beb809e181421284eb00792f96027800d1afd23ee02782b30b8e23ec2e24bdf97be1cec39e8a9897bf2a6c3a08abe97bb1cec39f8a3e97b70d6c1af8a4318fa28aa244c3e70912104a5d3c25903b92e9625984db07b92e8e02785250a52016a5cfc6d314d92dbe0078af905ce025c4894b5d97f216ca5a8c73716670d6c38c425384a6085a597ce1315892c7650a873314512bee36789e295ef21a43d38547175d2bae0e185e10b69) (q (ReplayFast.packedGroup 6 0xb145308a5d146227fc4d28845171f2e3c5cd509585ce1b925cdc2c5173530963778a78982709e4106820f031e30940db83ad046a304a849c2bb057e268244fc89f0f22257a846ca311f1642344ff5091947a1d1454b508f8dea2a5a828c09905220a4c78c90508133026409380bca11b0b14422508b8da6281a844c5e11399421e54a874d147542164ef874d13d1420e369882a9d7f1bac75f508181ba200283fcd05048541f65378a610e7228c283dc6f5155939ee1a68e7aa0f30af416a899ca0c32b043308ac8a0b32a943308aaa97db06c45f685a89fcf1fd482c4ebf9d7e3f3c83086f109c23f9a83bc07306e641d60ef846c9fcf1bd426e85cd099e3f9a6f5c9cb140a37ac51b50738d9e228a838cf8d122541be116822f052941b6530874114d12e060cb8b80a0d72a843668ab29c7b21ac16480c91c79418637a9060a0d32fec1525039991a03241649039108d419e0c78036a0cb0fa446e506382da03ca830cabb1d7e18247744f759eea2862822ca2b14b2275c52190451421417e3a58a3aa0bb06c42d4505b944e26fc5ec8a14a0b328945568a3d141631d44e8505794f22b944d85055952e05b44d85053835e3d3a828c2330252016a827c9ff209b1b5c4ed504b947e0c6c4f85049890211f41dd80708d1701d4039868aa08f0bcc80d4e078012002c703882a9e870bcc7a1504587d23e6a4c0c981206340c44b441a58966244c14981a50a45410e5218a9d142229fc82189b68cff288c50d8baf142d0dfe03a80770cfe0dfc391504382da15ca820c17d0b29403602a900ca07f229c3fa8532840b08cc1178204a07b04b40978290a0771b3453f50398ff60a9281bc653067e1c32445c00d111540d64b683c71bb140ce041807f0b0d40c6041807d12e20fa4209502f85c6283a2cdc77102f6166a816c2d9113140ae03f808107252f960048be48383070433685b28653099c1944e9d84523a72814c7650e19409e05f8b3ea04b02fc07850239c9a0ac2810cd691e323e9280fc2db05ba266280ec0b30965406e0d78c5d0b51034e0698034a03316743228c64a02f02d414b500d81724032050c0a111d136c60e08db0a02b031c5c94dcf8926373a809cafb0e253fb67f68ac6a023296452385131499403e52c83e914fd403629184b29d270bd47494c2180123082805c6dd0d8a275c16f89b68fd712cc05b84f084df1e843f5826ea0131b24563500785ee244a596cb2d1ac140165308493148d400e57d8abca00327140e189fe9fff1b5c4f44fc79f8e2b027fecf3915813fee5648ff98d9a2aaa7fbcf8115393c8e50b89c314a227f463a8a2e8e5f1cbc791411982323bfc47f805511b5156e3b5855a9feb0bdc1474ec99d9230c27f9ca050a2627fa7f8cf4115922a7c3a28a449fdf0b8c1484b7193fe2dc44d247318e622b1c520873915351cc67f787330e6228da7f7ca9f0e9629127f6ca0f06b629027f5ca390f16281a7f4c8570b012b4656882c70596270223bc47709061afa7f3caad157a294c53c8a9715f63d8657b87aa8eb72bec38846818d021d6c7b04215842a06527f2caa31fc71b544f74fe193de3f7e36b8a669f7f3efc5344fdd9f3228027edca0b0f1628f207fc29501fe0a3a7ecc9ff0d9e2842795cf2b15913bae3758eea9faf299c3698aa2881f00ec2074f899f1203827eac1db055d3bae77586f51e093bae3758eea97230b241af8b9115b13f4e3688a2a9dd73bac75f859f1f9e12bc37182929fa312bc1494fcf8dea3bca7d9cfb311593f365508fcb8daa27b27e4c6cd15413f1e3668aa49f8b1b3451049058da224127e1ca2b1f831b444ee4f1d9d723c727c9cf9314fd3efe56085131531261e54d8a7d130e066a7deca9b14ae2b1c53e8ebd17563eee5838bae9f3b1b1474f4f9b98ea3e6c3fb4c75838631d2192c3251f3a27725eec0d512ad1d265ee87489f7336a46ac87109f6f27dc7dac9dd1b52277a7d9c791144a2aec54b8a3d13a222cc4d84fb18da227b204dc09b00693ebe588887e9ac335845164fad9456287c2898a189f57288c1aa8a3a9f1305647c44fa786b6285275ecebd158d3e260a985028ab7156c7d385029efb3e243884f599efa16345158f59143d3ea609c805a9f4f05342ca4d599ab228fa7d2c2e3051d3e8e54a87ab14993e8653b8be1135d3e3e7c78a7884471a9c11186a09f3f26944e28d2114613e761938a149f372b9c5754de794362804519834f1bcd3e664fe8baf141123de09988f69f2f33844bc4f95945227545588abf148237ac5074f9394e6144c52e4f91947e0d3c5064f8b9f1627fa7c7cbe113610fbe0e380cb07dd3b6e76d86c71ed13e3604b80349f170d3c5184f899f1219845068947144d3e26511894714113e1e0d5828e9f0b1b345034f838da227a27c0c6cd152531b623e8c6c9eff28541ad89f89efb29145198bcb146d3dee53f8ab3175e29627bccb291eef29e454b8f6317553dd61af89fe9ee7341444c4f719ec61c527b7cb291ed73dac38a4f6d94560d7c5084f6b94160d7c5124f6994420d5451c4f67991e28927b2ca2b06aa290a7b1ca2506aa28f27b0c2730d7d3d7e57d8713115231243538ab69ebb0bdc148474995821d245214f5b8e7a2a74562874b14851cf639e8a410e8a2a6a39ec73d0e7e28da5fac9f713e227b44f08bf513c93d6646f8a1a920b) (ReplayFast.packedGroup 6 0xf9c8cf4bb389260f945d9919fa33e16128d9d00514d146c654a8a4d175e29ca8d7c1db11e12df650f899f16fa28526a9c6131aa546b62fd91428ae705b41628572a3571b1453f89b717c228428d4cfb11565469e1fa83baa0c728144ce906313f5469635e824984920502812c1b11a9910261ef84092049468e0208100834f069c2d251a18ba21774527519f82ca09aa61dcab314fe29641f48c3aa33b0be4607519b953a28ac5218cc313e946662f78a4e954f179455351979582275c5ec8a42a32b28bc4fe890f138545f678a8ac498772b0454e8a7f187629622f5c5e90bd6270a875c09f22fa43aa8c9c16d135946461dc85c2a31f100c2e1518d8ea633a28c0cac1230228fa6d9c1d51b65462e60b8cc6a313278436a8a4ea30f0fa41c151858da2266a8c1d0eb148546064d98a0d153229ec5138b8f971e257a8bfcc170b0945f63668a93135a281c51087f114e9411651d89a1146628bc4e08e2113f538f68228ab29287176c4a14e2187d2388261bc5ff186d388657581c31c791a1e3438e20a2f7100c8a9517995e234a40d9805907b545de0ea82ef11f632428baca17144e17cc4df4c378cf230da8b9ca4313ae296454e8599136d2176033803911ce21728b8d03d03053e7e5308f9f14d13c0e51789c31e06268a8b7c3fd0b8545b63b68b1ea2d71fd488d5169a23e28f28b3d1110dc9459623f84830b85458e127824b0b89095612882550b892dc65b88a5ca2c33e0c54e425b84b61a328afc0370072171a8aec3f717d5456e3b18b58a2b3171c2e182590d19455e36789029667151c41d8b32a2a7171c0cc85c295df181c2018aef22a511ee23e847b0b8545562e284810b8d454e20180370b8d19d633a863f0c5545168a289b6a2a3176c5ec514f946627ec5f089a0a113070c3308d6496072c0c8448a4e9827185c60984e9007d42268448aa0a29b004c694514b8522016c8a4c12d0759451e8a185a308aa016a8a2c6cd1359450e2d382350b4523ce53f8ab314b226dc4eb88f3142145060d88294a22b09cc1b89114a27f23b449e89850f2d2396472893512fa1e5a64cc2ff0eda326289ecbfb129544ee50f8a37140a31d44e550ad945642b452151398d861ae4127817ea26f037c4ab5135814e03ca899ca610d9e2a72898c99b0da226da897c92b1421416e359820c9bd7416c35084931bd62a727d3c2a119f63e9a896ca31134a0b144ff512b8c220bec8735085a10a28c2034c06915f13ffe7ff8a60a253285c72089be80d301a45b150afa15e2abc4e785f314a1449e1ad8d64a24b0bbc64b51239156216c8905025a04a1322890ca3d152e415468d8584a23f2a5c55b8a53136216644e8511d85760b0c4dd511b85760a8288cc03b014e391288bc035006e0aca88ac3ab074a04bc0c050599556416446f51138e6a2ada888c30109dd433e36b90ce9daf06bc76b510f8ea631c2886cff10e21442e1bb80d916c544263268bc08cbb015c02a865ca20f144c60e510580aa06c45795103914e20dc7c78a0aa203184484f4c618666318414881b1016a016a87fc5a91dd6169271dc5d91c7509961ab8265072543f624990fc9667151c59950fd84d61a9a1f6c3ed0b61250e1f48942a1f7294c2f089d0a1f318246d050f790f61a82628c6a318a20e5211ec23d0d3a2b3409f8584a1eb05a42c04389914e21e442b83890b0938160b2858487131c641c486a687df00c4016802f1bf10d6615d87f5106e0d6470282a107de12e279fc009001a3cfa81dd03b14e943ce7c28a10a1e32c1c4a350ef9f8a28aa876c6111bd143ae3668a38a1d31bd44f750e7835e4294872c20f0416092c0f047f182da0b145cd87f10ae5438e73d8714a1c3032449d50df8d9e2972869d0d3143143763758ac8a1b726b450390d997c22fbc5cd5045a08a29fa86bc1b908d943562ec87aa98270bfc6094cbf97de32fa5dec6c1177a1aea869c6cf1455433e004800d219d2146004800d00162142868c303192d433e00588a2a19b186472a50b9a1722a02865c9ab0e7226e2864c45b04f942ce518874514c13ade3878eb69eb33d047ac5081801e42025dfc5f5177d144639a85109b5b1cdc6d650038d26400a5aac33516a9370e3a08dc298271dc46094f598e1e3d6284ec2e121653c2e3958f0a98130b0c60445998e9a1662137c08104dd40562fa9014972717d45c94e07801a381a0e0c5d50381123e2f2848e8ccb1cac3324537861a14da801c5ad200530662308c18965b0c345965037870e4272789c767206d25ae1b8896a96370b8457f44a188fe3c4a1dbc4b1094108de1db8b1a809f08dc02750c780fe02041ca50c58c861692861ca4d145e278412189a28f5f0d542c687af1e5d1906385864100053e867d08a08a183297451889a5173627fa85fc0f5100142f63698aaaa1771b0c660849aa17328cc39c8a72a16f27a44ef873913ed42163698a388f9742144f8410b8f96042a651cca314b942d6530872b14dd42ce0d78fa521630e8410750afa15e17842ec89d2a15f29542ed89c2a15b284463a89d6a1571dbc5a24f7594ca297453789a513fe3dd452389c520020fa481c50a98dea2af2853c1af1f4942960d48c5ea1472c1c1c550a18eae1b9284fc1af05f6317a84ed093058a266a84dc1a915e14266089809ca12f090c6828baa9f173e2c4ff8a31134a))))) (q (q (q (ReplayFast.packedGroup 6 0x196c02d85a307aa11442018d410b8e077488581170df5044e06d85ff22be44048828b0502aa10ec089865b00b6168c1ea8f2507e21af603b817e887717148aa867d001105568e7867b237d044e2ff915f015e015c3a9875f01b644042e0815505ce0bf40ee80e300ee095404e8111022610ec37d815d8c7a18aa0aac5c1015e015c3a9875f220217fc8828b0505220ccc0948bf1013a0554275808501c6095c7ea41558806128403b847b0a0605fc37d863d07e1036e2ff915f117a055406d9153001206641fc916302ba196c05784d3177a1b84263829102520272262c3210e050e0619a831682bb1af435d876b1a4d036e2ff88bd22024414582807301b605fc5a784d3030a2ea46938dfe82ab17fc8af8b050b8a171c32f86790cfa32e406d8af909a6061432d85a302ba0ef40aa4185821a3cca0aec5ff0b460fe445e84d9220244145828d2722721d7c06d84cf0dc213141ed8057030a057408a905082ab036c26c834d0702133c0aa86ed1dea02742698ff112a644cc04f8f2b0f2b1c4c45388ab1072216c2548a3114be26940b68794969f036c2e081dd222e39d206ac6730bfe168c636867d0cf637a488283b5079a0f4400685c70082016c0ee82e7207a03546118b4f01be445e0ad8b6281ab03548fe5069a39e19ec2ff85c7033247fc6a0910514e641a450282e7212a07645c286ab0b4631b488b83cd07a2308c020805b02eb03540ba91fd816a040288bca9d05ce445c06c8b6323fa12bc7a24c2398460f34277411781b2045c5b1809d1e0202bc22e805aa0d3473c33c8a9f0bfe47fc4e58b05146e171c0dc867d0cbe0a641ad82c303ba06a48528d4905fa192c4d58ff1019241a438951ff98e21aac6f451fd8d9e29828fdc5c50d7a458c0ee51f98da227820c1cac920c21c420a6c1d11d2904be097814d030547de14c91f592961bdc7ed516b8f160d6c8b588a6a23728142a08a02987b30f47bf87129f4f446c7d389db133a27ec12189f8a23727a451b8a0506b6446a7c3cf8700b547ce37683849987341466151f18192230a746c6311d1938ce41b8e32a3df20743c68c2ea3db21148f5c1b100b543d686c8a129bdf004c3e8c18f19dd0f9e3258c3487c70f7c5a94357894613946f78b1684bf0f8c1f38ad482df143487a413d8926048c2c2813d0a4205bc3e887810c66097c35440058a92032c3c187a506ae06fc130800502421e624a9c953151e2a742838a6ca3d3181c37250998c0e45da5a4c0bf16912f665ec8c11187910f623d843c95db2dac169837315d938de1fa83cd08492f0602d8b5b178115d65368a7f151e141c41a45718d9a2a12138c5710de215d20e9c1d304e208326c2ca8b1532230c53d41e184b207821e5c3f50795324664881d511f531ee2fd85a2908b13844224871a2c61af2422ce23148a13944dc8a5b0172015c26e84cf153e05b46c28c7b1426414c17389d9052221c416c803b00060ccc5488ccf159228b4285858110ae217c3e1879101e239ec4224c7b9c4613746c28c7b2131361605c805500ae1c947f8800318ae38da63dc4e51372128c58b80c91c46291416284dd153e05b452d84f510e20bec4ec803b01e21efc56e8b9b18f521c6375900d1dd6137454f84a3162e388c52284e5137202e414986e50b421ddc4388d84a133137454f84a3162e133c7118a4509ca26e405c8057199e1f6460e8ac90a0a000c71b86e10521388e17b8cc89b0b2eec55a8055213121c625a8a5b0c1202e459c8a4502da47a42d18de90b4a0f4c4ec81a910e20b6401d8d851426032407887bf15ba1e345cd88c318f536163048de91672015417382910252027406c917b1c4601dc6c28b52a3d32ce4522816d096a15e405c862d0c962b247f891e90b4240345488ccf0a161f642c08a1310aa0b9c44b829106321c0a8f4c0b900ae3cec5168c6505ce2e3c509509994b60fa42d18de90b4a0ef41ec83d313b206a402d88710bc202e427289b902da0b6401d8411103a209c3c687ad185e03c454880bf2131107e8f385a300ee093c20f86b8a3cf168c66086c3083f107c693500994b629bc375874d201217cc24991e710ae216462d8c49081639041ef865f16a62ad43749002a3cf124c3a6857917fe161c667816d09b226e23ecc579096a2a44667850b183915165228579096a3bd45378a91199e141c60e86ed1fe10fae04f8c7b01da1e7446141c983921f643ee877f00ca15141f584b8a3cb1bc450e51e38da2279a8f0c5510a82286c2658a1ea3bf133c77a472f8e5e3c828eec13f027a0a828edca310e8629a28ecc2c51369475e0d885a4a3ab17f46f451d393820b7c4d051d18d9e46da402ca6d143227fc53489c506420d2c4028702a18300348bd4ca38c0e2f523d1ca5d143227fc65187a32181473e2fb85c2a39b28ec5288e41139d472e0dc8e0ea27744ec54a51c9831e0782245c1210915471e0d786411f4908a61148218838f071c2d951c583aa39928e1c031005a12fc49451998bde38d62f889c2954f05b44d145738ae626922f1c5e3157e2a942f48a548bc7178c5538a568bc7178c8cc45498a9238d2567c2c7159d470618e8780a37f17e48a948e791ce3c7a42ec009001621723dec02d0f7946f654a85dd149946ee8d08a51237317a455051b7943246d67c58a6ca33f266486c89bc8a2b14542498d371c76) (ReplayFast.packedGroup 6 0x35428287091fe2010414480131c3606d41ef83b507fa016411a84b30936027c8fd865f0ce61e7446d8a4314222b245998a7e91b7139426784e10f3a1b6428588db199e1f6246dc4e50a1f133c37c8abd087b3ecc7ac428999de3a3c0c7822d046a0fc470d410f8d5a138426780410bfe0a24370810f051a08cc4898e8f02f3004c677410f8bfe2c1406a85050d5a1c2427284cf05121b8402089170526027c28780b9063213843ce850b021e236c8af853d199e2d8437c86f51ab63c641a48195087a319411781b90a060fc408185c3157a197c2a38179146628041628d728f3b28dc5028a9f135629cc49b908f01922a0c467879d1911043e2ff80131c360ff41dc85050d5a0a243708293160a035438484e5099e027c287831909c2142c46d853d199e140c37a86f902063c64632849b23f6197c55e85471eb2280408788a491b7133c2728ff109461b643ec86f90dea14b446d8a4514262c5c3f8c9b90fe228b246dcfb30e291f665488a03135228d404c82c50fb1143e4db8a4314222b24162850e85131ab427080d5008217fc58286e50512249c46d8dc900260ed470d48db91b6016483790ba924f1ab428284b291b744e422b90bb22c605fa384c0410bfe2c145c2875f09c20f741a182890e12000c89c845709650f763af870d0ca62e5c32880b90966236c00983dc8fb331ac5488a71135228d44e4892700761ce45bb816d19351ab635685730dd61ba43ec4b0b98b6352a478ca3113fe26945378a191a66297a3ecca670f47141c54446ad81aa15cc2e0c6e9152d162e4db8a4314222b24547816d0a8230a474445898a2642344d2455b906e229c8fb440f946e281486c8a1e878f229c41b8f8e81ab01042ff8b050ed613a4269909517aa1b9427384dd057203540098e1b07be16242ad86ed0dd61ba429687a3151229e455e8e1b07be15446578837114e1c6c32f85c5037207741e3848716790f1e421884710461fec14f8a07137a27f44ce85ed078e103a2c4c76b0bfe19e42e281dd04ae2cf42c487228ae701045cf455b808213745cf444d914e1fd482b40d58bfe1dac2738bd509a62c1407280d5089a17fc3b5909517aa2c1426984e70a8b386c072c4031b2e01dc07240d58bfe1dac5ea909501aa386a087c7c91ecd03562ff8d410b86171c33d819903720354087417982f214b66b08b2d1efd05e655e8a0b053e1fcc3fa87c9114e323c61e8175942a1cb4515410f808217fc3b584dd160a13a45ea86e5001e043c5cf4135924e29c2087c10f052a0d0c0018113893244e2087c289017b02f409a870c81ab19e432f85ff0ed61b9415c84dd212a134c2748041160a1ab45cf86ed172e14b40bc85950a7a035406dca4514262a044dc90d9145903565128b2d0e36229c3fa811314150266501835b146901062ff8041002606a404c84e709ba2bc204cc0db239e19e42ff8041214a0b9c00981a91a92043c325863d0cbe193421e8af305fa0ae47a885a722022c147f89069013212bc4228f3b1f6630f204ccff101aa05d404f80990a1e151429e850319a1151688688a70f8620dc8a786cf13fe15cc52e450f9fe228445ed8ed31786410a0bac2951e760c648db8c3d115a1e443678b4e821f133c26b8af081b7036c2ff80410352169c8808b6100262c1420b8af1099e365c20180e58cf6384a06dc0410bfe1b8485240d595922a7c5098a81137215148e840418bfe036c008810f0ed6143c07282e722ee03545a9898f1c120ffc1da83fd03b613bc02085a3218205d432d40d5821e1dac06d86ab01a9039606d855b07fe036c2ad83b501c9156e2ff91cf23fe2ea2072c10f0ed617fc06d851d0a1e13bc0088b0517ce168c32d86ab016a263c0ee807301ca1f6228ec3cd07ea2f9c5d4450f821e036c2ff910506560f4c02d85a301721b84152c4b3009e0a42087c0db0bfe2c1484a8bd50dca0de45a68ba907be0ed41fa83fd0b4e168c145864b0cb6193408784dd096640346938505167a384c32f86791fe247b46678711114e22ac41b885b097204e64d38a73180628ca087c0db0bfe2f5484a8ba90dca0ed42d385a30cb6192c14390f907fa0ee41fa83df169a0de488284ef0272171433c867d0d5a43042878f2b021e0a92287c51d0ab50a9654781858d9e297a087c65f09ea1bec0878c85069a29e42a88b0a8273036c2ff8bd5212a2ea41fa8379169a13bc37283b50b4e168c32d864b050e0a2c1ef82b9160a06e40ee85c104ae2cf42c4858b0b261c8c09c81031dea3cac0c282a51406272451a89a906b640e2152c551097220fc42388370f9e1fec45384ff11e20a944ff850f14210a961ad878b054a1cb46a248f19486143c5184185a1be29fa089cb2d053d036e2ff910101b6044c84a8ba911e21384273841719e60612478cd9708062cf40ee9154830b17fc8af9101022642545d486e505720de406d9105160a13bc884805b082e0fdc20c85a7050e2cf400481dd1c2623c432f8185017e055c64e8f2b1fb23d6445387f519f6434a59ed16316792ea670c91ce969f26dc4eb8a43205a28aa3ecc2fd09d645c48d1443b9592291454f8a1315021f644dc41178e2a229c4528837112e12e43818a7e8227036c2ff915f2202044c03a8073022e061406c81dd0b8a171c3558403082e168a08bc11300e601d43a9875f01b617fc8af9101220a)) (q (ReplayFast.packedGroup 6 0x2e1644986e91e3d2dfe17d80aa96ef3fc454e89530b152cf637b8aba916f0fa457b88b6965b06e4677479fa392083a2c4ca7f04573fc4115445d88ae11742ca4513900e2ca438a8edc894b16b47d68b2318b61f0c25a879f1fe2127401b84d90eee135c65190110a263efc2498a6d16ee26dc4eb84a51b35144e28988d5124a28c45348589225a2694407816d2366271442d8d750be60ca2591ca6f0a262b2223dcbbd08f6384a589c34d21ad249e5a988ff974e171a46dc8db138e29dc6a18a7a91b730fc8cf89af1a8626ca3f8ca5b15862ad44ec862105b218fc2ad8a810a0e2c4a3cec9750de22652384c5470a7e284c3788a028d5b345c455463fa3de250a2adc26d0bb2124c01d816d0b0e215c42c87e318b631245f484130b5e38ea28bc6610bb21282287c5511885128673487aa88f7126c02c817e887705b450a40ab80822e140558b9e863f0c7c8e0435795921504547411f8a822a2208cd055147902ae5c280d500823fdc05584e50bfe133c5c2918d01aa01045828119199e3b4c27a8cf70a8e291450989b90a2e1c2208cc0ab099e13942ff86e50e4a2e148c6803701aa010458281190456047c7fc422b86ae26da08fc5ff160a035401b918d0dca1c9427284cf01560464020811f0b0208ac453883707d71b3425e89ad0192281a115c94b175608ac37c8098845708ac74483ea823f01042ff8b0510a62ca43668fea82332a045198a0102722e743c540ab924e2e1406a80411fee1b642ff8281160a010406a8037231a2e14372872509ca138426781190156333c21d8a751466271c6b98a4902720b6401d816d0bda047a21dc5ff160a01045c291830db217fc1408b050082035401b918d170a1b9439284e509c2133c08c80ab199e10ec23d858102da451223dc85710a61f0c41b8b290e2a0d342368b6303b202fc48988cf013e2f0a21dc9d9164626e452d82d902da00ec2c0811f90ae1f0c2768b8101e502ae21d8ff7199e128c3ec80ab1466280409c8b9d1d1102ae667822b126e0a2423d883709720f7c25088a511561f3c42d84fd09fe16042bf8441023e05b4055899c89432dfc886447b90ae229c2c0881f07d705b44ce422b934227ec2ad8be0834b28dc50289ab1736287a08cc4e50bfe1b943928b85231a03540208b050456046432f867b0cfa19cc0d2801307d600321abca4306ae28421f5c917099e1384489809f095a1be431f852d0f3a0fac7d98712834b1384267891722be33bc0ec8def05261be487588da8233245c26784e1023217142e190670942100c147807505261be447f84ad0a05046626780130b8617141da83fd08f609c448b81a5095a1be408c850288f7245c267807303ba18fc25681a48457133c27085ff0456464423d918e845713942ff8b85231a0354582867304550fae5228a130fe22a02115c65f0a1d00de06a80410bfe2c1428283eb05ce46345c286ad09ca133c5968917167a08ac37c86f50c7e00dc32f8abd099e10f201bc5c50b8607641dc803696ef26dc4eb8a9d14862f1c52c463f9f123c045b1422b87d60b9c02086ad165a245c59e85ff099e13842728b85231a03545828ccf169e2ddc5d488fb06ee076401b891301721bec6a086730c7e0ee43158e9d032208ac1474ba9a12a1c94173846d16c6076405f8913013e2ea43df8b290f1a1c442608bdb8cbe32925d4cbc3179a142c4db89d71752290a5e6ca3713962ea44d54bc3935228d44e48ba985b232225bbcbcd15912d3e5398a7f0a1629c259ec3eb05ce01043568b2d122e17fc26784e501c201a4159867b03b245bc01b4b2d87d6249e2ff917687d7010408782fb170a0fac2b9c4cf173d0fae08782fb170a0fac27285728f3f3fcc50843eb821e0bec5c2804121e617fc582804101aa043c88782fb170a31c43928ff707d6249c596879f1486142c37c8a34965b26dc28586f91351249e53f850b0df229c23cfc3570a16235c28bc6f915210d5e5648ed306ad0fae2ff8b0500820354087910f05f62e147fb83eb1f2646dc7d68513136e290c76990d887d717fc63882fb170a443c0208b0509c200fc1f5851715922a044dc8709971e28b228bd1450a2e172646b8a1a8a2f40ec40f8bfb17350fae39289a1148a28cc50a854701920e2c45387f5106e0a9c66381b907be416c2e44357a07e1e2a087c50501aa01042ff8b050d5a1c2408786f1231a138415c82fd099e0a241ab8a37140a26ac53983eb108e1fec5cd86f3143d0fae64683df11f90d5e378850b0ae10a264db89d7153a290c5088a8f14b229fc0b691f1007603246e9410f8bfe2c1406a85050d5a1c247f8804109ca133c270810f0512236c7fb84e109ca128c28b8a451426276458b89b914b60d5c49b816d007603c43df8add17360fac14a45178a16133c2728517134227ec4e08a33146a0b2406485470df2252c50a88a70fea33ea28bc50b099e139449b8517140226f44ce8a030a8e3c2c37c89f88a2f145c28c84e1099e13942518281015633da194c03b02da1f0c3fa8c5b01e232042098d4b1b2203041d78cd681570d6c40f8547114e22ac45687c30fea20dc42d87910036338429989991212268c64083291b6a1e643da87830156032c6b7879e91b73fc44db89d7153a290c5088ac91da629fc52c8bdb02da0b1401d80c916ee326a144c6ad099e138427285ff160a) (q (ReplayFast.packedGroup 6 0x166e179828f03420a440598dfb00e2117c5f38455234e0eec01f83df07fa393c0e980090b36196437788af168a13748bb87250dee1bd46678ffb2076238c4d58a05143e43c466348e3897220dc45387151eda1b341f58a0721462882457c07108be2f9c79e459b85e602ac2cd84f080e30bcc6648d771f0d01be038806f0011228e56389b5151a283c5148a7d0aa232844a3489585e60a447a1804f08be12ca197c32f06de0ea23cfc61709ca395c01f879f0419224e33e867b001115762ae84c89117154454743f787ee2e3243bca23147628245cd89ae90bb1d5c58f4851991629fa427ca930bce272a424c6e71a3d20ee1728d228e633d6c3738730905702e402d48138d8a1d0a3acc1b91ac9157e3ac855f0e451e5632587c48f0b063c0ee47439b56290a38cc8c7160e233a34fc5511076231a34cca450de228d234ac613233915b62b6856b001115ce17786111921146e016802f05462452123c711048e1c52247c2f5067a0e9a22bc61121410f963748a0a878b1b544ed423d8be62d7c4118be916021042112c6950d2e0e52111c37d001104f653a8a3921b62882051c2e70521022655a8a8714ca2a5457d85070f29019e4d78aaf152a2f3c528406385ee0b9c15c86ed229e211c3fd89a113f628cc0648a1519f61b9c06d4033942e29244d190d913f900863318d5d1a95005e0b68586802b0b2c680400d8bba312c61c400b8e8e1a7a004c00b0012003400a8c2111de3a9200ac00d0016002422b8015002e008403182248043005c0058009001a115c00a895700ce00844808033112a2e9c1114021878a04f405180170e4a002c004800d08ae00545ea80210bb62f92019c299078a224c457813d0146005c392800b0012003422b8015050200cc372823d17ca022418088491c421b9c428890309ce1d044454089802e002c004800d08ae005404483050e9a31b211ec0170e4a0034005800908ae005465d80890e9a08f444543c58b9a00844808017001600240068457002a1b9c481874111161374751423d89ba433a111c0890e863922010c95700d2387444988af027a028c00b8725001600240068457002a23bc4818741111613a426e84e71092228c42880c900420fa45f284bf038637d442186991b1904f609e851b044904f6005800d0012005c22b801500c71ca45c2403983863592010c95700d2002c004800d0042328c89590828067002c004800d1ca100a646785511a11005e005800d0012005c44584dd11463c7c3749156802f00a400b885100160034004803309c200e445180890eae2d14737403980521bc44bb800b001a002400b885109c2228c28384eb1092224c457853f12ae019c60e8572806700340058009002e214430780291e7e3922014c01710a2002c004800d08ae00541128033014619844498225002e214445785470e22229c41b84eb005221245f08e1c806718148af402992ae019c57c8901001600340048c36802f224c457800b0012003422b8015002e028c2ec8bc7044a19847b040178016002400684071126005c5778812802f002c004800d0072019c00b88e70449005e031803b001600240068457002a00e48df882b0bca124c44988af0066005c014854711c604f411e8d4b078a2f2c45488ab1892216c11186a7024616141318da4847b151c2f28493103a208c62d8b2910b221e438c81230446351c35386a10f0208f209ece61103a361a031c00b001a002422b8015007246fc41585e50926224c4578033002e146c112854711c604f40318e6107ca214c43b881d091e048c6ba8e410446336209ec893115e151c09e451b801a217209ec00b001a00244918039237e115c00a88e30e22002c004800d08ae005441585e50926224c4578033002e00a445388a9115620dc624885b1c82088c6a386a1024615fc09e8e070f0a233c427851a9247002c004800d007246fc841489380160034004892311de224a5d3c2eb06ea0ad2491c00b0012003426790728ae72e9c44a44579246115c42884e117523874457800b001a002422b885109ce15cc044888b114613ac42488d7044a1bc44bb85070a7e392c60e492388ae135c428445788ae133c4578c231092248c11284570ae602245d48e1d11ae3192611c4e508ad248e006800b0012392437889770012002c0068457099e22bc2b980891752387426e84e51116248c4248745166f14fc60e4457801a002c00488a32106101c005800d0012228c2b990cf1202182484f91570c121d7c32585a307b6115c02c91388ae7308c2b98b05166e22bc26786e709392cde2b98b051202002c0068009166e214461bc4e11d452cde61185731752387461b80a300ce0034005800900422cdc5f2876d1c42212418086e48ae7019c006800b0012008459b8be5175238746118c370146070c37889770b9a18544288573115e0fa42da8df910d203243d38849185e31b6274888a8ae7308c30486e70ae5308e006800b001223bc4818c230c123a82611c067001a002c0048021166e308c5828900966f185c59b4c23844a433c6118c6589ba222a611c4e110a2139442480090016003426788af17ca2ea470e80390a8e390c05185ff1a823c7a5d4c957001a002c033800915f224045d48d791ca12ea65d48bc78dde3c7a5d4c009001600344ab806715f22404368889323e60ada5d3caf91cdd) (ReplayFast.packedGroup 6 0x17e4493446f8dea297c1de881914d21ba45368729148e27142f989a500762e7c24e859f08de249c5a990950cbe134c3b78a5d1462314c16c823d115111be37a8a5f148e2994330866308dd20663748b9f093a18f43e280d50c121dac84a86ef09a61bdc7ba43f98dd22e7c536849d0282298441681b1035e016c4e283f91dea23c452f89a50dee1bbc59c8a1914de28c437fc5411e15035e2a380bf01ad0fe61fc86e9093a2e7c41681af0dfe183c2fc88188dff1ba424e8141173e20b40d8805b11e20fe40d481af0dee28642528291207a02bc37f88190dca13bc72786ef124e2d4c3bb86851c5a39341d14819938a29a452385f323661ba4536906d1dea29943778a6f1246198487b46ff8dd22e7c24e81a900da06bc01e89a5138a29840a083cd04fa135c77a8a651206297c80089ff059227fc4d28a5d16e211e65f791f084fb38dc1fa827d08f22d4a1fcc1410dd212745cf882d14da18b437f88190dee06c402d81a90b4623c48368a69035e271450c88d507b601b4057829105ce0bdc4ff8a311f16337453283f9124d23564d283bd14d21bd41e68a47236617cc6348d4a90331ba45368141093a2e7c41681b100b606bc4e286cd0b9a183c77a91b3148e25b4534863511aa047431b804d103223c44d2803b196a31a641188590dde248a478c2fd1af920b653086e9173e29b424e8c65105a1bdc31686ff0b4a16a4775828f05720b9c17b82fd0dde23c2632c63d1a0520b637b8a190dd2127414784a585ce0bdc2524805874e09ee1d6824d04f512965368a31064227fc186906d14d2298417d82fd138a20147cf8f8b19ba20b44058a650de21292625ce41186330442c64bf998221c42585ce0312fd050637481408817183c5e04141973e19140a083d50c1e168a0a0cb9f14da102c77a8a5f14ca291c0a08cc50c1229a45858a6112a641b43778a6f16cf19842a08d1296172e7c205849d0c8a43b40a08cc50c1229a45238b0b048915962b28008961729944e285e114da3bd452f86610e522ba63ff846f89a629720a0cb9f08162994237860914d2050433082458dde29ba0a0cb9f08de1824534859f093a102c532864521da271452385e114da3bd452f86ef0dee29bc39487ff14ba2ba4269824508c6127c03b8479028218aa574c40b14ca3bd452f8a47173e127432290ed138a17843778a6f08de18245348a6d0e521ffc52e842709a629844a9854109fa391c38847ff8f562fe4629446f973e1274205864514da168c5b3845114ca43b44e28a470bc23bd452f86ef0dee29bc50c846f0cc6297426c89a509a6298485a85411e161c4451888ab1672216c491466387d21544618446f8dde29bc37b865f0cc218ac8d28a6888171ba424e8b9f0c8a17e487685a30b4a27141de83d507a2065c0d4806d081601045348a470be617e453686ef0dea1bdc5378a5f14321ca42378a31064209b41aa86630dca1ffc3bb466385720bf41c689a510161f8c33147ff89a613a452e89a5118e2ba4331446f808229a452385f30bf20bdc5a282910ede02b48028923134a2c2c42b440b8dd22e7c24e864521da27140208a690bf2168c1ea8a470be60ef42d28a6d087e23544b6892506320a1c37287250dde1bd437b8a6f14be286478c876f14c2254c80289230a82215c42a885318b6225c3e78b2908161c0c6ce87110e2a11bc67647a9862214043d487fe98731b443748ac8849303c4079808f015108de35c86bb092e08dc124862a986f45542e38cef1e4a4532611c013001e419c2de85a497a317e48b3468d801e2f4470484810d190e1603a8077070909fe13f84d714b509fe26c8493080e1a4c2bc8f55148a00fc4dc897f10ae21643f18c5b189242f44fb8a450d2617e461089d923aa0bec0d78657041e458c13f4c2184da17cc634862d00412f963758cce9797128c68f8f2a978f1e246174b09957a12f457d8b08975329643668a4e974f135c01f4b8d8cc2314a5c2c6e915112c0652a874d145d2bbe43d857e92ff1d344bf4acb93e2266c4f487cb13be27844bfc493002d25de4f08baf13c902c6058806c92af385425e418383062aca491ca6f14c2297c8d986649207168c17390a5035e2404400909501c201b426784c707761c143138ef292030b9c400807302ae41d2477c5f303c61f8c2fc86e309b2133c4d5803b11de28dc16c87ef17d2065c60f8ef691df13644d585f903c61fd43f1869311c6281477b82c9152e07b40cb8c7d143e0a7c1af86ef153d238e26c86e3099e01e42fc8ef50dbe420460f9077100201b40d8859f098e0eec47388ef06ea238a477c46d1afe0eaa473d03d0301238e1b68e4d06e210e42178d9f0df6000c8a548af8ee2410244ac3d71aa519662d285a303620f6402d46498bfa303a2cdc54114c1117e5558a930a822a1222dc1cf0329081e2e291550d19074e5018507140901be179807108be115422d846117ce40740378649067a0a3c6fd81a100da469c1dd803f07fa393c10381d30012166c3f586258ec62d122cdc76902f625fc1d342078c0e2a8c3638cea80df01c422f8461203a2f9c179806f039e06840ca82070cb218945658f3c840f180c13c820680df01bc038845f17ce115403691a7112a02dc146803f1e7a0bcc30390b1168901be038845f17ce0bcc148828f01660684036859b0c0e3cf2036c06d00dd)))) (q (q (ReplayFast.packedGroup 6 0xf3439640ad81f60b9c07e90a501fe02d40568b5b00da195c2d183d100b503fe17390950e0e0a4207ec0fb09d62124387803306fe1a4c07e8f5505ce1bb437f85cd0bf2184477a8ccf01fe360c40080bf0dd23dc457d88a7115222ac62d883717ee312442d89812362470c25e8a3d239a236452485150b6103fe3768033109203ec07e84eb0bf2184477a870f199e17341bf86931eaa1ba47b88afb114e22a407a883717ee312457c91b1037216cc8e640fd85ce0cf43b18b1f163632ec14785f90c1e06a485f84ee81f70dfc3498b7105fa03f419e87630c4a184414880ff01f606c413d848e81fb03f45b884eb10921c3c019837f0d263d545198a37145e1bfc2a3870f0dda14b45d588ab10b60dfc5ff85070dd628d207ec8490e1e1bb4296803306fe1a4c7aa86ff12963bd475b8ccf114e22ac3fa883710b603f430786111fba46c433f8f2317fe141c4e48c75150d03f601988490e1e0dfc3498f550dda14b475b88a91892229c41b87f51dea333c5b882fd09d61ba48d88afb16d206bc86890e701fa0a5c38590ec96d30dfc34990af1e4647346198a7892972dc417e88490e1e00cc376837f0bf20de485286e916d2249c1ef8be50e1e1a4c7aa894b114e20dc25c8a7896ef197c5a94b718066212437686eb0dd22a5c3878ccf06fe1cd48818f6a96d306bc8ea8b5b0e16405a584c74d1839236e4df89c1139214fc8cf484d8dce2af2253c3e9109900ce37386e900662af21dbc4a701dd00ce3748a7922021ba437386ed06fe1a4c01985f91b9615441db8b6909d201e446d8801017e3d8c58448db89d200cc1db8dcb0aa2183c2fc91010dd21bb41bf869307ca2894822893711b52da601983b71b96154430785f922021ba4376837f0d260ae417382fd07ca289446d9044876f183c3b082f7067a0a3c2ce83b70e19018e39b858c80671d8437486e70dd61bb42749095168a1b94273852d006615445444033a2021bb41bf80630e6e00cc38a88a70fea20dc1bf8c4310ee12e41ef8b530b8e249c12c878500262bc2574c61117a929be3e180f292773d5c51f8e671b510dfe37f837f0d9e1ad6560852b8dd22ada1bfc37f0a5515ae19e8b970d6a4524148452b8dfe1b4c5cf83db8dd22a8a1bfc6ff0d9e1b242958ac506fe139c37f86cf093a1b245628609160a0f6c7ec86ff0d9e2a741bf849d0d922b140208ef5151e2acc521856b09d6443c26b89b7126e275c53f81c30b17032449d91f08ad71bfc36783db06fe1b245628ef509d62dda1edc6ff0d9e2a741bf849d0d922b1477a8a8f0c1235e484a84eb1486135c3928753136e29fc7698f2b02da15d442b8853106e2ca487188ce86ff1bfc367849d0d922b140208ab31dea182452c837f0e4a1dac3b68753153a254c795835707b6440417390a514862acc4eb85e118be065c40080bf0ad629fc26c89b702da00ec16c84ed89da3fa22b5c3e920ca37e41a681b9055d0f6e79586ff0d9e290c3648ac51fb2162c1ad84d920ca29fa1bfc6ff0d9e296424e86c9158a01045598ef50c120f6c7ec8379136e00fc89589d70076178471082c914fe134c59c8b7706fe1fdc37990ac86ff070c5af8ae703de300412e865f177a15ac379837e8a5714ac37f86d71b71107e20f822d02fd14ae37f86c90dd229ac55c43b7867a14ac62a81b11e0e16a414782f5076d29ae3ca864b16721d7c3049105106a479c20f817e91e3141427f482d816a20b241ac76518aa44e43868499000520b6172829090332284463472d815e01b232bc65723ad1bfe0a08cb70dd2299a2b2c3df1c71158e2b185648d2b34a4372830509d6249c8bc83fd1e49198e0dc8c36894b0b9c735446f8be63902169c3df05a50506535814114cd0fe605f802881430b5407880ef02c602821edc49d173e09163049094846f1d8c65d41418dd212745cf910107b6291c0a086e9093a09141998a191aee2e7c4e282370bf201041fc8fd905ce425462f81970dde29a45188a6d14de1ddc46a84e913490fe6374849d028209146bb8a6d173e08dc02091db14d22714518833314320b0c1a5880b100e1fd45948c730372313432f86830b1a29ba11bcef514be2714374849d028209146bb8a310666286453682370dde29bc26984d914c21bfc4d2423787b6291c4e28a650bc21bbc52e8ef514be29941ed8a470dd212740a082451aee28c41998a19173e29b4537872d06aa1ffc8328f530cbe298431e90f90c121dac11b8c6487b70504374849d173e09146bb833314320f6c4e2860f14620c6453684eb134a139c53083f909ae1b9452e846f0ea63bd45378ccf1e1511be4d28a3114c205b453690b31f3e1ddc40786f110b6297c4a9883487f30504374849d048a0ccc50c8b9f050e31942d2862d09490f6e87681af1ad21a5426b84e7236909161fc83db09ce09121edc6e9173e12740a082fd11e247ac14742458dee286412283f9103229a452386e9093a2e7c76b89c50be626940a0882d032e198c23783da905b29b43948b9f093a20b42fc88d5215628c246ac7290be60b64136832106aa2da43f7482d8be63bd45328a5f0cc22ba2331c6e914da1ca424e8b9f1dae271414785a90b4e0b9c17b862d0bf228c464f8bd888df004c1fc881914d2291c374849d173e3b5c4e285f3134a00ec53683b508de0a3c17382f713fe28c4604900114ca) (ReplayFast.packedGroup 6 0xdfc3498f1d0dfe1b3c54e8a43136e29fc7ec822b0de22a3c4a98b3684f7139c04440ff87be2dda03cc0330dfe1b3c4db808905ee01e427380330112183c17b90a10dfe1b3c53f837f0d262a7478d8ed30066022430782f721423cac1c386ff0d9e03f44eb80ff1fb209ec4538837097212f41ef80bf10022d8c5a98e4d0d0a2aea13dc0890c1e00cc1bf86ff0d9e2eac388834d0cbe19842368b631566076c70480d9010903fe37f86cf129226441bf80c917c20b2442388370ff6229c67d8e2f15ca0a8c388836b0372197c4c58ab281fb0224307909e8113440404440af994600fc277876f07a1022601986ff0d9e3a7c13d872501fe1bfc01986cf14b2022453f80af01fa0dfc547827f09d22a744a9853f1c56215c4298837165212e446183df017e249c5a98b63069a1c84627427f8dfe1b3c0198a8f04f61c9452c837f13ae17cc07f808914fe02bc07e89b704fe0b9c62f84ef032e1d543b78f2b14861fbc3ef8b290f1a313c73d88ce84ff1bfc36789d700760dfc2f98fd9124e032416483df097e210c42388230f5a0edc208427b8dfe1b3c01989d701fe29640448a7f015e03f41bf90950dca0de45a28fd9124e0ae44db8a4307be0324646803b1086211c11e87ad076d03fe37f86cf0066022453f80af14b22acc07f90951fb20de44db803f1c4244ac4eb40ff8dfe1b3c77a8a8f15660dfc392850f1e561d5454e89530a7e3832044c0af00661bfc3678a5906fe1a4c26c803f0112290c07f827f13ae0bec0d790e7041e09ec1178fa484ff0dfc37f86cf1566176477a84d9136e09fc3f384d310b62a744a9897e81ff022437f80330d9e02bc26c803f06fe1a4c1e889d71d3e03fa1e8c2fb035e4754107823104f503fe37f86cf006602245218a5909b226dc1bf869309a62a7478e8953092625fc42b88590fc6316c6248c2081131bfc01986cf14b202bc26c837f0d260bdc26990a1153a3c6c7958089156603fc4a9835717fe215c4298c5b16521c4432f8b5309e60f7c0d78e5d0be6275a07fc0331f9d022677a8088815f00cc37f86cf14b202bc01986ff0d9e17e466d80fe84ff1bfc36789b705b200ec1bf87ef17d2065c0dc81c3094a3f6207fc6ff0d9e2acc77a84d301133cac1bf86930dfe1b3c54e89531e360222057c6ff00661b3c52c80af136e18444eb85f9156617341bf869314fe38841f48fd905ce01e440080bf097e210c5738abb0f5602f63779060815f1bfc36780330bf23bd4547861113ae2acc2e68a5906fe1a4c26c8a7f07d202bc421883715ce215c3d585b515d641840dc8fd909d211b454e895306ea389c52140af8dfe1b3c77a8a8f004613a454e408986ae3452028c6f7145500ce019805109b202ba028c0ff00660dfc34984d9007e189402882e7011206bc7d2834304f502260448ef500a242543a7872505ce00cc31280ff01fa136437f84d30dd2317c8408801120602fc1de87070522027c05e88a710721f0c2548bcd0a0e2f0a05eca9706fe1bfc5448507017a27648048a44817b15042b0408980a242543a7872505ce00cc31280ff09b21bfc26986ed0dd20dfc36b91770dd61c1c38282910b46027c1de8089017a0d345b184c70b86197c1e88a890a0e3a4413f43d1946e2a7c0318a1e817b2a5c1bf86ff0dae2a242838b4104fd022645388a9107212a43d18a37135629344e582d9007608f2028c0330c4a03fc26c803f0dda0dfc34980890dca1c943a780bd0cae09ec375805084f706bc70b40518dd2134c0288a96817b00cc26c80ff0c4a0224372874f007e1bb437484d31dea44ac05e40ff89ae00ca028c52d06fe1bfc36b8a890a0e09fc2a08fdb00a23c0c4564089806602bc26b80fd0dd21bac17d84d30dda0dfc349808905161b9c7aa80bd124e131c727809d02062a5c37f8a890a0e2f2c2a08fdb1c8e13fa07dc5f3189502f61bf86931eaa1bfc8578a97157a2bec05e850701f5022601980af09ae03f437486eb05f60ae426986ed0b4a2bc42d38655077a0ed4001892706fe1a4c8578a970dfe1b9c14a8f550a5a2af404f9013017a022445385070fea280c57189c881fb004c84d40af815e1b8c03c40af8bf2184405782e70dd20bdc376837f0d261b9c2968abd147a1cdc07e40af8066134c05740bd86fe1a4c3878f550a5a03fa057c0bd015d03fe1bf869315f6404c45388a911561fd45fb8c4910b644ec79191cd17fe03fc600911a815f184430785f90b9a1bb41bf86e70dd202bc19e8763051e065c2ce870d0a0a09ec4dc8ab514b62764509803b0592400c60081c30fc109ee1bf827b04fb1cd454b427b86fe1a4c57d827b1356281450f89cb181a2e4213dcef506fe047c529805180a23daa07fc37f139e27245b389c2815f1ba437385f91dea1844376837f0d263d5429680af01fb404c7f388a6817b00cc2fc8ef50c22183c2e686ed06fe1a4c8408801183e01b42cf86e70dd2238c2638f550776109c0578afb017a28dc50f8a4d1396018c47788a6817b0dfc3498afb0dfe02f407dca1d146a292c62589c8817b141c2a08f711c8e13f2057cf550c22183c2fc80ae816b0a3405e40af93722a4454f87f1148902b65538a2e806700cc05680af0c1e13ba057c0fb05ce02b403c803306fe1a4c84a84ef238e317c01e81b10816015c1a28291016a02bc2d0806d04fa240a05ac5a30816)) (q (ReplayFast.packedGroup 6 0x12f45d780c91345240e49b89a113820b244fd48ff943e281451b89ab21b229ca46dc6ef11b523be52a8a4d1492268c5178b0913f9238e8ca8a1691b71bdc32380331c4600cc37a86470c8618f446d82e7203213743bb86e491b73b04422862d0a5a13743bb8ae909c2139485788db099e3adc8c088a7115219843fa8c491bd63c8a46dcaaf14462a1c4e789af14762a54136840a916b26ac2a089a891332a2c4e48a911352287451a88d5149521ee5648a2b142229fc4eb8079136d09361d6824d074d21265918a9e88bb198454e8a7f14b22bdc86a439f945a285c50f851714350666852872d0521021600486850109025e4248d7706720abc598839f049635fc2b18ddf1d3207cc391845d0dde1a2c0cc9049012e0a4a424c2af074a092c14781f31b3d1f6625a85790a7e1f64767424d849a367a41cc5511f76231a3ecc6f115151d7e05b8f468d2b2fec57142f18bf20bc486885f909d613941bc86951a1a30da384c61705fe1db413c84e10f3e01dc5de46c191962eaa33fca97155a294c2508a7887372cd41cd8dde8aaf181c177855681eb03d44ce89db05a227ea30ac9df06b627da2b5ca050e1228022abc8b5166a08b40db41fb8b8a07ec3604347826608cc146834687132adc55e8a79155a294c68d8afb0a8e17646e883888a6b0c0c8f4447994f226c423c90568953161460b8be087bb1984893427d8b5a277c4dd89f71ad60d6c01c42618c2239ca0ffcac1148626dc54e897f14b10086249826d08de21e43f18c5b004103d681b909313bd02d626c8ba722550296374827d156d001637481ff1fca098405282eb0ebe1bac002861703fe2c6c1ee833d0ad61c345dc84a90a6a3a3c57c8b6f01ea02d2052c2610b1e1bac00286150bfe185c2e680a5096a1b9c26c867f0dda0b9c84084cf09a62c5c63f8a47138a28c450c89a514c241f42ab819706aa00ec16c816d1e121c5233fc0a50b1e07fc2678c6e814b1bb405284a58dd22892052c03303fe19fc207826109ca1bac00285ff0c2e17340ff82e7122e137437386e9094a333c0dc80a5031e2ee41498319013e1f643908a788fb3273c4d78a3b152a2ad401d82d9113205b4537880a8e430fa46fb8bae8cff001430a8cf484c309842cdc4e50065098613080050bfe11363748aac84c31ba450580050dd21854529826100661b9c37683dd0a5a00142ff86150c2e0f148228c83126e0fa41c189991f36267a1eec0050c2a07fc17b833d07ba2bfa1e2c4cf006509862cd80050bfe3f2c019859b078a00142cd8617089a001430a859b04c2133c33f899b0e1738844f2467f8daa166e2c780050c2a17fc30b81ff139a293c5508a63140e26b42678e2114e9163e25180328ab30ac4157893f001e077a254c58f0951155e2cd8a5e8a6b016402a85351e2502d658d856b016a31fa1eec4ad07b914de4e189c7175e273a207c40f07b5113636a89ba881f1ba47f142618daa2782002c75f0dce1bac37686e90dca0ae401984cf09ba13940028b571cae2124505852d089a19fa087c52d143629cc4d390b913ca28cc5008cc30f15001637586e70ebe00cc26784dd199e139427086e505721ba437681ff0db2098417382f7027a156453c8005081e26aa002c10f000a236a087ca2d137243d452240058a5a00144fd899d13fa27e40b687390a6e41944558a0910b6043c2c04005800a28544cf8e89160e47c2002c079117224244a889a3134217b48658e89114e22ac45687e30fea20dc42d8791054232042ab8db51a5600122accccf0fb22a0a130c6eb0dce1d7c01984cf09ba333c27286e50dda07fc13082eb1092156436a89cd144229d45038079135915664dd89e513b6277403c899a84c31d7c01984e509ba138426786e50dda1bac37381ff10920c1414c826113d63da43858d050e41098666786d51376256448888c113ce27944f489dd13be42dc4cd89e11f6a102c01d85ed114e2294455826104ce316c41b87cf10b6361c2ac8d9d1a561e5a3f8c6d714bd1fbe69689e48fcf0d7c57247e1941628944e8807913611e8e03a80730d211e3e51a835514391c865498a7514721ce45d5470b9526288448d82431471027604e806c8dff138401946e393ca27a466a89df21b2266a356c541152d036685c8138806b036401a467f941628f454b8e891511195e6ea8a84873b26ec36a89cc83ff19fc32b86090c9616942d1875f0dd229ac37281ff083e0e7438684ab1fc119fe32b86090c96169411685a30ebe137462a870d14d61b940ff839d036644e40098ea68caf192c304875f23ce167626e80328aeb27dc4cd89df13ce27744f289db0ac3154486c441fa3ce107c2d2451580e64452279c2b116ea053c47344a998aa0cfc4c140a5814a2002252c46d1c022be224ec5272051123e47f85c288170d544088d051b7d0ede3c7897e858b05b41628b0a86ff14fc584427b9c4e21ec23740338dfe1b24019827b15710dae19e87690e1909ee01986e91d6100ce0198b9f0dd209ea13fccdf027909ee0198fd684571ab46d440fd8dda3ed2044c9e519aa151c37889f680f303241648be117de33ea019c6ff0dae00cc6dc849c80670224275808909ae00cc37f86cf136e03f44eb80890c1e0dfc3498a7f00f2290c13d8a9d1e3a05b411590950eee1bc454785750a7e215c42f88370f2212f473d8d3a8457) (q (ReplayFast.packedGroup 6 0x344473b439f8a8230a42dd4175806630245118627137e1dac0ba84dd1af2287c2708a271316267c2678997142d0b3e3078bba856f30ac516417589ba28543b58c09143e0adc27082cf02ea182484a84e50ea610ec4cf4175943e13840ba8a2b1446289c31486f1099e0e7a314ca27143e13840ba8a2b0c4e285c4df8a23143a142c272855b133d05d631380050dd605d43738a2c859f0b3c7e086e714550b3e50a8627137e2dbc513826d13ba0b3c51184e1142e178450f82b7145a19843148bbd1456220419284e50f222df25b7c0051f85265e50d89970c7e47923b5ca230c4e26fc4fc84cf09c2286c50b84e51c42267a313c6270eab133c50d462798aa1d5417d89dd0606267c17f8a1513f21dac5138627056e235c0b68a2d0de2287429f84a90926138450b476b800a3f4a3aacc551446138450b8c6d0e4a133c50d87550ea61db43b58a2d0a5a419450f4755899e286c636872509c2285c5118c5513f2289c5b78a1f0eaa1dbc2748a2d133e198461e8e33114d2dbe2bc8a2718da1c9460484e118aa12d463786f108ae1d3c50e84e516dd31be25a8a27132e288a636cc971811315660484e1224a139426e84cf142e1c944cf8a1b18aa10ee26e8a1f099e286c5118a17181228943748a2b0dea0e7c50e8a2718d235e421d4c698a16306a62aca1f1812449439282ef14461bc422b8c4b0e9e28745138b69182e30ba625c7531cad306e29f8c1b185d30ae3778a24856f1d143a682b68b9317244cf4c099f8a2c762528a2a856f0adc515498b89ca262a4cbca2d0e6a285c2bc8a1b073e28ac28786eb1439262e2c78a188c531bac0ba862789ba287a0baca1d1446289c4df85db0cc205d41c385bb115231242708bbc8b7715045834481a3ca28b222dc1d900690ee605f88c282eb0e1c0ba8b1d0e6e0ade0028a2684b7191c32c41a38346116a035c06b158e1bbc55c420780de37a2042c1a900d901ae019870f0b9a2afc0428a570bc617642f98ab113aa189c3148b6b00d63024648848119de0bb479283b90b76188c103825b132e0ada314cc2b141e0d7c31483df157229f437a869f151918a6615835f0b8e170c0dc865f1aca0ae46078ab90dd245f2313cabf010a295c2f18c2b157217cc4ea85cd0dd21bd45628a8d09962a6c666854117fe1b4442989f31652303c4a3902e861b068c0e785a50c520652042c085099a29f2042cab90dea1ba4562870f0b9a30ac1868abf096a312c1eb84e30b4e228c0428ab10bb627540d78f14810b2eec31186470c4e0f5c37491a71316259c77081d9010a02e4627c035021b043404e4c4b95721ba479e4c2b94521bdc55c4c1585da3242604cab10b9a17cc03585c697f32a742498ac097cb17e468c8a9497b339dc4bf89ca979b1d3487e448b8e9a122a087c70f021d0a26481828888bb11745644bcb8e6a34525e1c0f51f4d2cce39c8b32977b1d348944917896a245a1eec73707b9102e39c840a84571ce411542c58e9a0b1213dc74d04f51476009851c8ab71d342ad4b0b8e8a441a408cee51f291cbe5858eaa84c3004c130446f8e72204208dc74d08dd02ce36c872e80db02cc0364111822201b2086c10d00d9045608a806c81bb0374036408d811a01b2008c0110235003e007811a81c3003c0704ba793ae2efc52c455b85b2156a5c6c9b713ae2e4c52c4749936626844cc8cff133d02f632180bd148618f45a08ac50e922e345608ab30bae1bd426884cb136e2a7416e8bc30db92e466088bb4817b2e3401984cb171a00cc31e864316822ddc5608ab30c8e191431680bd153a2b142eb84d1099a2ef452c8dcf111902f631e864301792e36321863d16822ddc321863d15822acc37a8a8f168229fc322864717222e9c4428b29171a1bbc5644ba7958a26dc2eb8c2b1d5e402c5d38a429787221459486ef03052ef656285d71d5e402c5d3cee101723d2a5cfc4e300652e463218b670c7a2acc56080330dde2b24271845c96ef1bbc39d4b6789be00ca5abca8f153a14fc53f4b4191b600ca0c1c35703052c2e3928cbb1e39236e26784e511b52606564845d1565236e26e8a5f09c2184446d86f50c8618f45ab91250e4a260442e8b0916822c2c5454b4196822d9a4c0ca5f16ae449439286f709c2236c37a86430c7a18b47fe916110a22dc429f898116d22dd68fc8a589303215c42a8837112e3dec285898096af138446d86f50c8618f45ab8f1d1ffa45844288b6f16e3279c3688a8e96df14fc48b883710ae2da44a58a5896d314fc2498e2b0b0a142c4c14b5794be138437a86430c7a0bfc22b8f1b16ae2a645b3ca83152a2934539850f153d2d5e31e86430dea297c27082ff08ae3c6c58488db16832c2c591ca8b15222a1c525851714e12c2e36889f113ee27b44f0850f13c924fe50e893f133d2c265608ac915662a3c52c850f14fd2c1e3888fb91e692bde5598a8f20c229643ff8a7e954f137478d4a6f8b3626ca535c9a3135622d469a4a63939242245434a5f8066138431e84dd0dde236c37a86430c5a42bc78d8a6315822b245598a8f20c2296452f8a9c94c73c6c8578e970da227c44f38d6b13c227a452fc54117f22ed24d2cc5307d2305230ac61513b5260e54e8a4302da26da4c0c3250e0523ce4798a429297293452589a313fa28bc49fc50b06fd246e53f89b71c42296248bcfa11f32) (ReplayFast.packedGroup 6 0x29e42a391f11ed62a2463b8f0c91db26c409d8abb130a23b449e86670cd2294c2f9803b16aa208c62d8879178a21646e1854714392f162f982690c6e2f125aacd1b14a6181457d865f194a104a3f0c57902761c3c30283870eee1f844f790951416235c50ec3c514f11f86759813b95f6197c3f08a3d0066137454b859b136228742be86050dd61f8401984dd152e166c544854109c227444d88a3d0e6e2bec529911f154604ec8904a1d9416235c51147e18c0a18944f78fdf0c0a1d8c58f870f15f622ec1808b590dd613742678ccf0fc229e2302cb5515f600cc50e8605147a1d8c27286eb151217e45518607078a29e42a88bd105d613742798fe297a329e427287e18dda1f825decdd3119d18160198605173b137454b460596aa2bec30383870066287437586050bf22a8c2bc84e5151215048b44b7d94de2a2c54c8b7d14f52e0e5378a8b153229ec4f88b7d941a32fc8f8447993de27445448a0b057a11e25b7c9e71336276c8f88bef15c92d5655e86e7143913ce27989f906e6239a5a5c7411617167454b4acb8a7e048c6d34a1d943a17e47824a27946a142c5214a1d95f62adc51286f1143928968018ab4943b3c1450e8ab7155a184454480330b3a2a5c4e88a5309ca26c431f8a23899e29e250ec60f1e0928668308ab2942f17e42d14a15892619924fcc33d049a0a3a4eec5531e911a6629f85470d31154e2ce8eb88a9f153c2a987a4854f397c15344b198ae0d0c258493f96b60d1605c83451c6124664098a4090072e4c4018bbe8963315c0d884b1052914c61e985a88963315c0d8853116b612c42d448d3937a27f408d89fa80a7016432a80528c2b18546dc8ee08c2b0c144ed89df223a26ec48c861513ca24fc46989f6927f266c4ef893f13c200ec378859d231a279c4f489f102da17cc26789e30a0e2b2c42b885f0f861f8c3c880f117d20a7469d461593b6277c4cd893f13c21854378859d231a279c4f489f10f9614fc0b68963892612a230ac99b13b6277c06489f70c2a258c38c8997a1d2279a4b1c7250e6e33a44f8493f8c0a138437289e309ae139c4f289e911ae02244fb8b0b0e9e27d248cc03313da138426787e891a7266c4ed89df0b3a27a446b83c513c909f64ef870f13e21cdc13e41ad835a082213ec9df13da276c88e827c91931b4450848838dce2aea413c6e719b51fa64ed870b93c2266c38589ba8eab17e433c8e0f16a607d479285a68d630b6469245c9a0f2266c16489da83af30dc2e4807700e6075c8bd91bf076a34a22e4cd0f186d163e0dc8c4c8afb181c5b545599822314a28ac5ff0eda0bac28a837516960abc2ac81df0e46038435888d28ac70b946fd454b89ce304a252c34d204e233a240c2ad0b950dfe01d81ca822b045418b436da34246e2174c07112d60ba459f8e9901be037400483fb17050d7635d8cc10d2109de76a822985ce02aa0c9cbfb071505f61b883730011054e3b88d77074e0e940be827700b5026e2b18722801f0cb45aa82e106da2eb4157800f062e09440c982290af9003e04d8153001d026e04d815300210ca647d82ae856f15541ae8714852f1db45e8406980d200ca0bac97f027708f442c406980d227742528fd280d3139426e813b05ee285403489f902ea0a5c5138005008243ba14bc99f143e163c3aa88d706fe120209dc99f00d227e42c78175015613845138a1709ba287c15b91e9099e26fc50d8f4d052e285409d837f23c90a5e0ba84e1142e47a44df803b00d227e416484cf143639fc5108a1f01560ca43788a1d23e2211c3d686cd01e203bc515815f013e0cf412682968653285c5138a1f0926163c51687350336151c87788530dd23dba15bc17509c2285c0558a2709ba287c249899f00d227e42c78725056e26fc30384cf14360ca451685c90336151c50a885710a61d8c41b8b291456331c5ed88de8653163c0ba86f11c3e28741bf8a14856f05d426e8a1f0156289c4cf806913f20adc378874f0eae28ac50a893f0ea90ade03489f903c61c940ba84e1142e02ac5138a1f0926163c516813b0ec643bc2fc84cf214a123c50d83df0336151c8c5413b945a27e416485f3143e124c0ba85ad1192246450a852d11ae34ec2a58329101501a603484af02ea0b9c27084e5007e267c03480ab0b1e0a44149823309ba133c440813b0c0e328c6ef8b350736220a09dca17144e287c249819704660ef44df9175036a352c1ec8827104635dc3f4885917b22852034c4e502ea0b9c2708a170156289c14c858f12c224644cf84dd099e287c50d8963110212cc04f806d131607544df806916c602fc4c9813b056e00ec39a854717fe215c42987c3165239840778bab048e0b641b4406982ea0b9c0558a270b1e0d34156806906fa0dcc5168a151eae2eac5ce897e80d305d403483fd077610e4512498b85ce0abc57c81571325220617381d91101258e0ba82e709c2285c0558a2709ba287c24984cf1436163c256829105260c6409b82330a46315c50e8a2b0a7e1d042bf8855112e1c0c4b18a250bf2096a440c2af15f21dae0ab80e08b1f163c50c84dd0ed517265168a1f09ca133c2e4476b963a287c2858a1d0dea2892314c8370c4f329425c45bb831e06ca2a6c6e90eed152e50f854b09261cd427284cf133e286c0b68e611d0d10ee2a68e04847b0b6401d8b5f047a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63c0ef89011f1a094418b86f9024e0042075c6d10866017402f804500c2010c02380d50896202c407885b01d617844b484e712f21bf403f808318f213842c386f112a530e61738c5e81d7316c3f187c312b2017402f804500c2010c02380d50896020403e807f1abe07bc0cb81b9038625741738af9052602fc04f80eb12a213ac2bd903081ab018402f805d008e010c02280d5227d304e3b68ce890930f4c307480d932200144c444338e8a21221e6c74d109105d619e8ff481ab078c61c86e91322313421980d5182605d40408083168e2034855898918f2215c42c8c5b18921aa4316862f12fa0f3450b83bd1bb131e64bc89951f2e151c637c3c512e1304e6098c7913190356374899101aa05d6362898c81ab1ba44c8806100be01740238043008a1cfc06a86e91322313461c880d131225e44b28c6f12d231ec4b684e512a205d428586f512e931ee37486cf132131e63748991189a20344c485f312d231be2708c6d8d9e25b2406c06100be01740238043008a010439fc6cd11c90356626896501aa2624406873f0be6139c4b4480d85b213a44a8473f989a03544c4896518721ba42198991101a431c19087278dee2582219c991086625944ee873f0e8a263406a897888671c945a2898d0e4e10ca62ac6d113213136374899115b71b444ac44518c7a368433986f50c56114456d8d40901b30e4040807d101620343f18c4903de2cec6e64c3d92d2137481a4c39808a011c02e805f00c2010c61c88e50dd21b344c844338dde265210bc217086618aa61cc5f9131a304e3748bef8d8a26425ceca8b195e29ea58bca8f195e29fa2a6c7610dc911e601983b789ba2fbc4fb8b9d17de27dc54f803309ca26e46098a4502da2fac2708a5b099e0edc56184930a9a0bbc50984790dd637b22a6cb17076e2af4609854d23d12fbe60983b7162e2dfc5f78ca298270edc58b86070066304c4fb82071695304e58b83b705fe181c45d8dec962f2c5c55e86e9076e0bfc60989f71ff630a63088c0e962f347c0198a9f09462c5c2708a5b17d613944dc8a4502da2ad46148ac898571ddc6514c27957218f487f4bdd8c5a16925ecc2af141d2db654a8741155d2d5651a8d791405297e15f8c2693f31d04424c59d12f1183e2588e9a88b70f5c25884b301722d6c5b6870c88333f545ee82b0826708cc099805a882f0cf44fc828f11ce0f560398d9e879b183c17b90a5082e297c2d285a303620f541e68d771092016a20bc60f05ee429420c892707ea105c5ec8c7a8833183c17b8c5f036242ac5aa8c7b08b61064864868516a52d5630782f7214a0f541e68d7700b61cb40514a91936628fc5068b9b14f525ee2a88a78807327044fd8a3b1ab200e2422c9d31366283403c8a7a821b25ec08643b78dfe0eda31fc0e120e10ede60989f713b216741e2859b076e2d2c4dc8a5b153e18fc2fc8abd108a13ba31fca81156a17845aa8d7915862af431f86f515210ede60989f70b3626e42ce8a9f14b60f1454089d9148a05b468f8ac91fe22d2c1db8ab5185331a48548a90876f01042fc8ac3157a0edc422c84504b5304e61c8abc97d72fac7f84c09962a30da5f7c54d15792fae0028f5497b7347c5644bd98c8a191c6bb88498e5a3d721dbc26d0be62a7c56488490ab60edc55a862f155617e40ba4bd182da0b640784b9d800a37b25c3c65f18992d565408a1301920fa40e18df896972af43748ffa8ab315643534b358ede32ea56ac0c701862b521ccc76305ee0cf41d283ad02a20e640c0424f8afa2cd41278db29623209443f4963904a203a4a7c0771e491a5e2ce811888b70bac5f5915d07ea05f47ea82af0562116c00441198066138408c46298a7e2a22302c6f121b904661e28a790d2e1b9c55d8a9714a6197c55b811902761a5c3788605147a2a2429f850b1c4e18a442b484d953a29645088b57136e260c4b1482585b200ec2f9816d09261f1c588885b01e6352c4bf847f813e2e1a112c5f30b8617141ef81b9044911e65408ccf095104ee1e2813b0c0a11e455e9111214111e608c84791c3e1a5a23cc605023213941e28ab70276197c4268b530b8a0f7c0dc894f05720bac17b88250eae2c54792847f0e460d3423c8a73140a26ac81c89ca88f30bac32f85c516a60bdc58a8f250eae11fc391834d0de2139423c4b158b4e063c694482594b62a5c4dc89d91502284c24985f30076032415188250825253e302894e944b2aac5a389ea909b04ec4268f04929f04ec8508abc910728f45298a9712fe26c234bc13b157908962098b1517d1046655b813b144a220c2cd8ab7136204ec51286f10b3a253c08c8a97044a28f44bf8a5309c23bc2112c13b156e2894302822482332adc09d8a250c0a0464112cb471dcd046655b813b144a167454b86f110aa225c3668aa310be1e444d88741129e181451e81190da227bc5a5869716aa31e4112890b0572303c4e84b55956e04ec3798a2496971d0438186f318f12bc605f810301391f8683f846e82772adc3f0813b09ca299a09dc13b1df11f8601987e1173923b637c80688fc304ec55d8ee713621f8451e813b15762bec302865f0dfe346c47689d1169619945448f0d17ce2d4c0d783b5040e2bc25a5c9b10fc228f457d86050dfe00fc5a282f711da27441cd8a0b02762aec5a5885710a620dc5948033099e) (ReplayFast.packedGroup 6 0x1dea2e8c02b00222b322e7c02b00221e922dcc01100561e8225bc02b002212da2a6c02b00221e6a032c02b00220192026c0110099152e00887988a6b00443c0451b80221df2273c01111d1071600881c48987235c4cd44bb946e1a6451942798eda1c2417f82790cee13843cf444b8c12196c32c44338bc21eaa206c6d113750fbe2f58d3113990f36159876b055d0df63998abc824f2e8c4158ba4823f29bc4e98a8b01c3154403c40af96022932041c73117d61bbc3738abb0e622fac377909080ff2be4236837d01c1018650289fb0e9a1d145068005142100c654a905f156100be08f8f6a805b1b344eb402b805625140418126805700cc01584e1124100ae019802b09ca2422015c02b129a00cc1e28929005a151c03f402d878a24a40578407005a00c42608843104600bc488859d1262338c2f283cd126900be01883c5125200cc0178cab122a018403fc4dd1261018601883c5125200ac4a6802d098220dc4538843104602bc203806112721cd467185e50be624d44868c05238900ae0578033080e0f144948061127200ac01680310de21674496893100fe12ec421884710461eb467185e50be624d448683cd09ca387c4888909123a0b4469740af928200144a483ef000a25240308939008202ba1f7c6cd12690f360308939005600c402089410be6124c4868e7108190c0e483862a81ab0bcc593860d035e0cec579406180c22524041c6e91279018603080d481031bdc034406180c20f144944061805a00c4041892d01022534181807f0b3a130c498883710ae0184392874f0ea61d5c4a48941123a142c5ff892109d6300c484406186060fbc03089350b9e174c2ea89411242243463884e112221b5c4924061810624b40168031060601fc26188470ff61eb4040894d0b3a24c41f7806100560f3448685e1124213ac2708909124a1b5c5e88911168e24721e6c6e50572449428d4303928a049c04086e7129902061f7893d010225142eb85dd0ba2250449089350c7a30d401940818062020c496802d0aa2130c4218ae70102250400289490d9a020c496802d00621544261884315ce02044a08005129224f41f785ad126a2d0401986d1059e244449090ed0bc2243203fc53f00fd049e362894881ab1b144a240af8da22442041c6f51279020601780310b7101fe2ce893080fb1cd438840618b9a0fba02fc1d51bbe0b8c47d405d811227a2023ca8b000a2a32022c88b14fd010e56c856b0e210066008801900561e5a008c07f12ea1cfc4c68ef509ba1cfc4c6807d00fe25d477a812713221e7405789710106017402f804500c2010c023844b002225544bc897d1f2e0c0c42989851652237c32f866113121c244b283550e4d01fe0938991015e25c4041805d00be01140308043008e01f4225873f131a01fc04089790a16306c37f8968815f1cfc1e2898c8107017402f804500c2010c023808301aa2642041c73f131a00444aa843313f225944c482ff0c2e02044bc872b21422652040c73f0b3a263203ec73f131a00444aa860700fa1c945ea80810106264421989f912ca262459a854a810701f439283cd0e7e26340088955000a2d644c4873712c9020603e83cd0e1e00444aa873f131a181c4bc8beb0e560bfc45d899080fb0f3400889550a6a25c42a6895900fa25e4181834d1bbe25744c2835f0e4d01f639f898d002225542a6895916fe2624303853500fa2644040806100be017402380430106011427484e709ba02bc4b488e50c5e179461e8faf0d51153603e8c548a6b01f44c8873f131a133c636407d879a00444aa873f131a181c03e854d117625e44b286ed12c20d54637830380fe020c4be8cbd175501f61e6801112aa1cfc4c6808100fa01fc15c82fb06060bfc177895912a225944ae835b0726202c3e187f50a6625c4267913512d90f3600889550e7e2634303807f010626542ce8979079a1a0c4c8874f0a6a1b944a882ef00662574267897112fa12a2341c79d0e7e26344ca859d12f2142c3418033101a25944ca83cd0e7e26342ce89790f3a00444aa84e5099e25444b88b370afa2572341c06100be01740238043008a1a0a406c9950e7e26340088e1f12a91a0e341913e879b1cfc4c6859d12f200444aa83cd1c3e25921e6c73f131a0f343a2880c97df184c5dd803295b712c425983d900060a524bec53f0a8e1e72407c2e3101d05360d7858281371d741ba814d0135203e3098c0e802300444c6873f824e2fba2c1c33d1dd909463748696802300444c8812780ba017c02280610086011c06ac6e9227d004602e805f008a0184021804701aa112c00889890bb6049c4b8825109ce26244bc858312ea138477a458393f2020403f80830a1614fc2c1862d0c5e25f41678c6c84a3049c4b88011131227e402e805f008a0184021804701aa112c03f89690b3a25e428b8c690f39049e2698011131227e402e805f008a0184021804701aa112c2ed808312f2049c4ca86611b9a21fc42d866523be25d2093c979002226244fc805d00be01140308043008e035422585db0102020c387879d0a1640cc42c8c490d4e03ae377869680232b6c008896516720114023805d00be0184021873e8023004416c895109ca31b2008c6d112b210cc06a81e301d6431c815831906420d344b0801112ba0d6c379899480232ee4051846d16c6)) (q (ReplayFast.packedGroup 6 0xf5c8058885111e1e3442d80230b0a0f7c24384250bf602f605e8aba88371b1436c8ee10d8e2aa401982e11992106a150c6c5136e29fc3638aa90db23b840198a1123560b3406488470f4e1eb43fd888f05461b742e684b3013e03bc2d381e7028706bc4eb4091893e13d401786c5006613345ab8a7f09c62a743a383530d8e2aa436c8ee1084e141423084ad009e14e408e812b0286384472c8c930121050e3628a9d0d8e2aa436c8ee10066260c2c08857106e0a5401188c303520daa048c6c5005e26dc53f86c715521b64770849f0d9600cc2518e1113ae396450891ab019220fc42388370f4e1f3c3d687fb10ae223c27f82a11bca0a8c2bf86dd0286079c23280ef0ba202446dd474786a61b14363802f155200cc36c84db1bae3aaa2e1c0b90837191c55d43538d8a1b1c0178aa90db2106c1a9441d8172417402d441b806630d426d8eaa86a71b1401780330d8e2aa436c8ee1093e109c20d85c303520d4c0368bbb083a33c21a9c6c50db23b8401986c715520d4c1eb84f50b8606a42668a7f188a2acc4eb85df0966141429284e3153a2d5c8058887110a1f3c3c684ff0046230c081836a8b871b1401986c715520f5c2d4441b8d8a1b1c0178aa900660f5c24f84270b521b1401986c71552311455986d91dc20d4c4eb85df07ae06c40d4805b099a02e453f84b309b6138c0958a9d201622143c6802311860dae1ef80bf19e202721a9c1af0c2635c207ec353020e364c731402f8d96109c01987bd005e03f41eb82c109b627a2160c80d083503f63de8427006619f4406841b07b2000c1a287250f7a19f4019880d09621ba401780fd06d62a5a07ec6e70dd22af4019867d0f7a109c406841b07b2000c374802f093e03f424e8a9681fb00cc6d5880d08360f6400183450dce1b643bc84df01fa229c5c582c1203e170c36e8e3514a90b060d791d51f4a0b022e1d01f0dba30b42f789d281fb00cc40686e70db2106c1ec8003068a1de426f8dab0dd20f4c1de8a5301fa197c57d91d513a2407c2fa8c2d111a2214411878d0b86016c0d88adb060e01b45e983df1b3226c22e1c4df07a61e7c26581970b3e33bc2e181b907be2efc65789a681fb1c440198dab0b1a1bb48f0402f8d9603f4213849f0f7a00bc6dc472d89f60c421a3c3470b5100be019802f0e5a0d16019808589621d1a017c03309ea1c9440686ed08360ef41eb83d907a61ba43738c8309a221943b3808500e20b845298345111a22144118b2910ee17bc2498415005e26e401d89d8805f13d40174877805e2b0a1a2c08505720d1443b48658066134438386e70dd2203437687250af21b646d587790f2a407c43288851652222e55e85411ee122264ec846f137d219636c80330dba173432c85a5017206640d48309021a116c4328c2d1ad9219652885df1385116e45e889312ce002207ec5790f7a127c36c8427006612d429f80fd0fea20dc5c584b907be33c433e845b101a1c9420d83d707b221941c38767010a0d140388d8f057221de61689d290cb1b6422d87070dce00cc40686ed0e4a36ac3bc879510ca0ae46fd901e90cb1b6401986dd0b9a169427881a90ac6123c7918c2d0a6d20364068032868b00cc2588085068a0ae4179841b0dba0f5c8cc445b806612c422d87eb07b2000c3a3c3450e190216019833d15fe021414740fd884e1ef42bc80fd102619f425a86d9006612c419e834508360f5c59784f081fb1ef4213803301fa19f4396c00307b2195420d467d8d9636e207ec49f01fa14143a588a70a7e15e43de86cb084e1ba433e834513dd19f637483870d961b64019870d0dda1b9c3bc8fb708361e541e98f71006630d452d89d905b630b4442878d09722ebc1ef8ab5239e35242fb867d112606a432c85c70e5a313c0ee434596b60d1401940fd8e96229c42b849f0a7e1ef42c0816d01fa1bb44cf8da90dce26e207ec74b10ae14fc2c0815f109613fc08186cb0e8e0e1c45386e701fa27da3a3c0330962183c05b83d915b6000c0d88fa8846b1d1c4448c0a802708d400981b48f7b1b1c1ed46b782da0b745c486dc893f1ef4375882a883700cc25884b3017219642d481b103520a3402d806d0e1a118c67886b70836164423a849e90572e143de480d896224fa3dec6c51f3a2a3a3d2ca7f09962a7200fc443003d1e8634b8ab88f3f02e456d45ab8c9a16aa28dca9b14fa3af429f86f11519042e0b581650216146a3cec0c9146e0d6c38c479b9472235c549479990ee29da3cbc9e513c238844cd4783844209ba34acaa5000a2aa229dc5b90a350f7629d89c703860b0c1ee453b8e6e1e0c39b866103860b0c432853b0d2a2d423c1c9c91072270a3c0ce21149d18e64e386391392273c4e9850f138500b601689cc8eff29dc54389af019200a23bec1c316b91dee74287108c73274c39489d68023004431c454f80223362015c02b0022153a3b5c02b00222b5239fc02b00222b2a1b4c02b00220da218fc011063d028600880a08e670044746425f8056004412f4671802200ac33841c9805600440e4448b8056122a393c01100562eca384c0110f790d6600883588daf00ac0088bcc8c77004431d426b80560044135426f805609ba354c02b0022339200ec02b0022007234cc02b0022370a341c02b00223622290c02b0a4119de015877e8bd700ac3c145d58056) (q (ReplayFast.packedGroup 6 0x34c5ab8cf1187616fc32c40bda3d63bba04dc0330d8a1b1c55486d91dc202dc04f8a9d14b210fc1ec809b17f202f45988375017e2e340d78fa50b52013c17487ea817b1b1456086c715521b647708387053213d477180bd18ee411c37d40bd8d8a1b647708033016e26dc04f8a5911f21b1c25189d7171a402c01d888d110a31244118b291b1632d46038b43102e051434183688137016436286d91dc200cc05b89b70d8e2aa404f82e11992196c5db87c5032e200c4eb409780660b84664865b0292414c72c8d83009a35dc259832b08b21a040ef404d80660f646bb914100b500ae362802f00021b6466d8ed8800300bc36280910d8e2aa436c803300021b6c04d804d005612bc770803307a60f6450889d714b2132c53f80971e0e35dc0cb859f165e26dc01d8e2101922acc5968b94812f00cc26583d30e4a3b847a484df061223cc6c185f70a8900ae015802f0d8a1b1c55486d91dc200cc5d181b11a9d00ae362802f0136275c36d802f0af20ebc3628a110122296401984df096626dc04f803b019203bc72287c10f7e06ec56e878d0055013600087250af200bc362809114b21b64770804d0e763d241708b3102920dd405f81b9012e0eac0bd8689075e22fc559404d8db200bc77086c50002026c4eb80910d8e2aa42138033017a03f41708cc900b60f6402640fd8db21b14017800119b6113a028c03300a212ca05ecee10e4a296401980590362193c3af8eef1a9226dc2278ab3007616a41de80bd01fa1afc257906e81fb29642438497082a20743c680fd0abe1c8c29e8f7a81fb0dec11140bd936e00cc32f84cb14b229fc8078433050a366204dc0910d8a1b1c0178aa90db23b8401981af017a0b8c3af8f4f181e17f4306873b1e922ddc5988e9501360dd4198868b00da0ba44c940bd8db200bc77086c50d8e2aa40d78091093e00cc50880bd09be26dc0c480fd07b2016c03880b914860a542658f3b063229fc515811d21b20d3c0d3c7f309f635ea0c4c6c50d8e2aa436c8ee100663d2403882f307b2406c55d40bd80aa016477081af0e4a00cc03884df1e9200fc306865b04ea35240d3820903c21aea000c579005e1b143638aa90db23b840198001017a0f641e980711486137c4db82dd0dba221c4428add0f1a1e9401786c50db23b840198071148626dc16e8091007e1b1c55481af023a027c05c806d00b6061c0158fa505c602560e68204805712d401786c5012229644db88f9093e28448d580c909f637941f080950bd600aa08ec1af20a63cec5088b9b145502f636c802f1dc21b143638aa9000206bc2d4802f0d8a1b6477086c7155200045f380bd006503f60d7860d0b4d001e02784b2800300bc36286c715521b6477084270002001c0288dd700661b1436c8ee10d8e2aa4259905d1745013632685250099014601980b90cb616a40d88ba300b6013624c8462800f00cc25780010db200bc77086c50d8e2aa401983d9077a1a4c04889d70af2296424f8b67136e402c01d82df111a22144488b5f10461e343c88d4b1b3211042328495105e20c441987b300a23cec7838a2b1486001c3278d491566132c807400791f200cc265805b14fe0474003804d0b720d440f840518d8a1b1c554803307a60f644eb8a590db23b8436584a3032e06c40d48ba703d6132c02d808d047629fc08e80a9202a16e2000c02f0d8a1b1c554803303120f641de8427012229644eb8ac100020144235849f095e1b1436c8ee100660a4c79d8f07052a0ae45158a43063230b407e826d111a22445af88230f22243c7318a1106a21d7c2e789b70fb600ec6cc81cb0b5e2fa20c4c427005e1b140488a5913ae2b0400080510db23b840198189185a402c15c8ad683131b6436286c7005e2aa4048842714b2275c560800100a216a40198ee1111a22144478b5f10462b743c687c705420a4c26f802f0af20ebc15c80330d8a024452c846b1582275c363849f0d9626dc01d823f06a607ac0f78189000e17443ea819f043a2e8c25943af8d8a1e940194353805e1b140488a5900760ae423586d91dc21b1c01984a30d3609b420a841310260ebc00f82e1102a28442dc8d811c490a862e18aa880a31b143638aa90db23b840198197036206a45d184df136e00ec16f86dd111a2d7c41181eb0d360a82000c02f0d8a2b044eb809114b21b1c55486d91dc2109c019800100a2065c0d881a91746137c4db803b05be1b744468b5f104607ac34e82a1882a104c1de83df096633c403640518db200bc77086c50d8e2aa4019862d0b522bd401786c513ae290c16d809114b230b401786c50db222145948abb0dde3b8c2c6805080031b1401786c715521b6477080331576000415085a91a9a191c5d180b909650a8636286c715521b64770803307b21bdc51586ef1dc60d4c7778a1105422cac56c4353948630c48cb4001805e1b1455d8ac113ae024452c86c7155223e436c8ee1084e00cc0cb81b103522e8c26f89b7174e402c4468c491046465c35186a104d2121c220846506a60ef41ec83d31b3235dc02d806d011a0ecc08e8e59000206ec5084353806612cc05c864708c6016a150c6c513ae0b2c36e40918066136c01786c5153a1d1c1a986c7155200cc1eb86d91dc2127c27a84cd09c629fc5ab80910542203c4eb841b130610942f88ac1096602e432d4425807a) (ReplayFast.packedGroup 6 0x2b0400589d70be6008e2708a58801706bc17d8fd117cd000636c86c50d8e00bc7708aa90122296400085f50bde17744eb8ac1156606bc6a84001805e1b140488a590d8e2aa436c8ee1093e00cc000802b0016008c05c804d13ae023c8ea865b00de0344560408f8d8a00bc02689d70046027c24f8001001626dc0478a1100560b3436e8885111e1f1c59486c715521b6477084f5156603b4062809681db26dc54e80ed1306035466d8182812f1b14017808f1422002c4db82cd0122296401586dd111a2b9c4428add027e008c3638aa911f21b6477084270066030408e809708d616c209fccb3038d0476362802f011e284400589b70182008c0488a5900022a7401582cd0dba2214594888d15ce208c3638aa911f21b64770849f084e00cc0328873012e16d42d8829d038a2d0c1d88c470cdd025e1ef8096809b008c04f802f0d8a024452c8001153a00ac0478a11001626dc16686dd111e1f1c4428add111a2b9c4118b5f0d8e2aa447c86d91dc2127c213803300762e4c0a180f3018a03040b6804d15662bac57183df1b62025e678825f030e01b2026c0c50d8a2a7452c82cd0dba22143c691f11652223441186c715521b642d68097009a0a745a18ee2812f1b1452c803b03c60b3436e888515ba22344118b5f174e07bc6548221096e09bc40d84931b21008e24f802f0d8a000454e800b136e023c508809114b200ac16686dd110a1e348f8888f10b61f1c56e8b29111a208c5af88f90d8e1b64011809702de34ac09f89d7007604745598143028e05145d381ef1952088429d414795ba051c6c091dd018a13e40a54145837e06e401d8aa911f200cc251804d0b723b8c40a8711196a197c4c78bf88287119c2328412827f1b143638aa90db23b8401981af05e6290c1e1850509660f6479d8a2b052a0d3c18c86b6823b00bc362809114b2000454e802b011e284400589b7059a1b7444787c7110a2b744468ae710462d7c36c81e30076070c5718c01061212245d382a303de05146d88353070e1e0a04bc023005e1b1424f8001153a002c4db808f1422024452c802b059a1b74442878d23e229fc4488791111e216c3e38add111a2b9c41186c715521b6477084f50a7a11a427b854306ae025c559811d13ae070c5758c590545047601f89b7153a29640d782f31486260c0ff80170c1a10242da81b9041209741ca83190529025e52c8ee10de6025c4eb82f303fe472c705409794fe26dc50881e306120134151829f017e0d342648de307be394a026c5ad037206fc0264023805e1b1424f8001153a002c4db808f1422024452c802b059a1b74442878d23e2223c42d87c7111a208c5af86c715521b6477084f50d960a4c0cb81af174e275c0dc81c3037e07ac559802308d2150c1ab804d896e206c6c88bf90cf2263a011c033052606bc4eb89b7153a23e427a84a302de34ac0118a43023a099c3da854a804700cc149802309660f641e9804d0b3e35dc0cc4023953a14142bf8bf90656332429c400b8d8a00bc0478a110d8e2aa436c8ee1006602dc00582b90596050c149400b8002127c27a802f0d8a025c5ab8a7f0db23b8401980b700562a743638aa9084e1b7444388850f9e1e344618023001602fc1ef881319e20bd46648d83009a0274259810311e1002e01786c50122000454e802b0dba22143c68b29093e025c0478a110d8e2aa436c8e891dc60624005409789a200ca005c02f0d8a000424f803309ea2b0400584d116ad002e01786c500022a7424f808f1422024452c802b0dba22145948e89111e216c3c68add111a312447c8033046a002c695850d02ca134453f8c2f0046119c36b8cb30ce1023e015802f0d8a024452c8001153a1b1c55486d91dc2127c27a84270066025c521808f1582034405b875f09a2414c0cb8b5713ae0b6c13686dd046a2234442850518922d7c3c684b3023607a47bd859f167503465218a9d136e260c16e86dd111e216c4bf84f70015023e01786c5084e127c04880010056025c521829914b22a743638aa911f21b6477086cb0066128c07e89d705b61b744468885111e22445af88230f1a1f1c42d8791027e062425a84d1136e260c01d8bd101e6027c04780d11b3210542338409088214f42b6811d02de08e43d887b50a9616e46c081f081a300cc25183bd0762007c25988150a0a1ee40a380d083132a7427a8a7f16ae3dec011867907be473a09fc02f0d8a024452c8001153a00ac213849f012e290c01986d91dc21b1c55480fd13ae0b6c36e888f10b61f1c442878d165213d436584a31dc60d5c15b824708de2d0c3888a2b069a11ac2dc87b1023a0b940198d2318c20cac7bd411d953a26dc4c1803b02de092207ec60d01370b8c60740978db23b843628a9d0d8e2aa427a8033070e0b8466480bd07b2026c8298e5905260cb40cb8a2b0966141407e832b012e3b8c1ab811d136e402c5d3888503722ca4157834d1685047652c8ab310ce00cc07384d114fe3dec3ff8c1b20ca20fc336813f0f9e367429040fd8db23b8436286c7155200cc1708cc9017a026c1ec8d83096611842828e59065a28ac149819720a6275c14c8a59153a13d45608bf901fa3b8c1ab823518160b7c42b885510b2214c4db88370f9e312459484d109fe362c6038cb114fe042438488c281fb0b846648b31029206e45d389b709a2)))) (q (q (ReplayFast.packedGroup 6 0x6bc00089b5141e17342138033007e06b45f3820707b229040d18a7d038e07348828af31e760a545f8812914520c641a790d9173614f43f985030f921cb454641c7806a00ac00081c683473ab401985cd040e068c0e3c9dd00d5068e0198be707a60f648ea81af039a07948828af30c7a22f479d821b0012068c08641ad800200d452b802b1d5a06bc50785cd00662ac487385d905720bcc55f8a41038e073479d8a29069e461c53e81ad09961cf20d6c001141e295c5588ead21ce0ae41798a41006606bc55f81c7039a3cec514834f230e29f40d681eb89962a6a0d6c001148200cc55f81c71d5a073479d8a29141e15e40d6895f1012225c5ee84c4839b00cc05c8af2838f0f642d541ad984e333201ac035220200ac01a81ad0066139436889df1336071c26e89e90e8a05b427084cf13c2279404481e113b6312c1db81cd0b02142c4cb41e18e8a235c60e89f70a161bc44f341cd90ae214c41b8b29175e237c4f6865f2389071e0198035005606b426e89dd00661b444ef89e9038e27dc37889e70a160f140e5c03309ca266c0b689e501122cdc2c089db10ae138441b89e1185e12e416989ec838f27a4272899b13be1c3c267877713ca449446b89da835b00cc27286d10b9a0bfc64c8b3509c2133c22b8479023a27844f8899b0bb227b40d689db023327a44f289f10112124c5f0883710ae229c33288df13ce1bd408c41ad85fe324208ec4e509c200fc65d800b213a44aa01ac02b0da21734213803309c2137426784e5006a045c09f90af009a05140bc811d138d05e65a3847905ee42945a280330a8e237c4538837097212f41ef80bf19e2249c0368b3f072e39620a2c03305ee0464664825a823b29242f98a7a822f2c148b689bb13d227944cd89db0b921fa404480c917c227b44238c370ff61f9201ac03309ba138401586d1006a277408b874513d2272c020811c806b00cc27284cf09ba138401586d1000200d41db81ad027e01340a2817902dd051685786d1009a04fc37885cd1386274c4e389c9028a2da429f909510ae20dc38e862682f31bc401984e5099e137427085cd02f24254379871f00d22d8c19080bf038e17cc4d98d8502da00ec16c8dd2838f00cc4d18c6b14aa2924461883d1a4105e60bc85f3129629220bcc9b314f62a2c0bc8a0c835b1bc401984cf09c21b442e68753022e06b44dd89e10bc227b461b8679162a473c1e980e4835b139426784dd09c217340209095035a272c4cc89c7139205e44de41ad835a04740e385e1134631ac0bc89fc838f26bc5438a0902f3142c59b4117945e277c0e389c0806b00cc27284cf09ba138401586d10002045c0bc8035145e277c0e3c5e1008228ea01ac0330da2138426e84cf09ca05e42e681c713d227844f2899b0c2a02242f0816d1e1627b40348c370df22c540ec89e707a612bc01a850b07be160460b8cae838f173402081ad023a151c0c48917038b20dc45391f48313010401982e7214a2404400899300da0624148411d823a29320d6ca490bc229da0c4c2e70082200405f80330a8e12f441b88a71b5201a40c3c335089505e64e089cb1376270c4cc89c7008205b44e78c6913921bd487d41178e1e00cc27284cf09ba138436885cd027e01343bb9095022e27044cc89bd11ae271a08bc5cd0066138426790af0da2013426e870f0eee42540a5811702df28bc2f98a3e829700cc2d185a507a606a4677848f129e1e1208bc5cd0066137438787770dca1b44270804d212a42bc09f84cf0c5a052c2d3816f03520a2c08c848f09661bdc37a83df0a0a01a42968ccf0642045a0a5c03309ca173436884e1009a13743878777212a240c26783d907a612bc2d08f3b029617cc8c0416f8066137438787770dca425427284cf09c2169c8a1828b0966141460c85230dee333c034918101f623ba0a5c0331346270c52a89fd145e09b41ad814b1e7602e4036825b00b61e843ac8214829728bc01980691996202c26787f5173629220a3c6ef14a5051637885f3092627044cc89c9137a05b4285858710be1e44379895f00d104fe52689cb0be62a6208ec5e1152903b67448bfb0f9901364dd89e10be627c2015c001158a00ac559804d0066138426e84cf09ca296401f8a7f201e26dc2f085d913ae2b0464c8a43011e27d416880d1142216241c1834f0de601a2068cc9914fe2a746258ac91fe2419459e8f64811f03f4895404d80662aa42e9802280570004562803300563b5455484e114b217b42f289d716fe3f1a015c001158a173401589f5011e0132062c2310359025e25a884c811f00cc27289b709c213742678a7f011e2b043979177142202443788e1f1099024653f80c9057e2b247698be1108e20dc3fd88a705461c440dc8b86811f00fc64c808f0b122f5c2be86b31cad023e8c687530cf21d548e7847503f501be0e78178809b00ac4fa85cd0066275c27084dd099e139452c8c370be62c5456083d907a612bc0268b5302aa19e4769803503b2063c611858910f62bcc35586af02ee0cba01ac155124e3d1401a8d79189e0ac432d86e1083d01364eb803309c2296427289b70076133c53f84dd153a0f7c2018077009a07746bc8a4301ca1c94370875315923b4c25c8847106e1eb445386c117a101360dc8a7f153a07645088cab0a8e18145ab402f85560272015c0330082) (ReplayFast.packedGroup 6 0x454d8a57084e00cc67880a907be29f428d8d0a849f1b544ef423f88f240ec034823f0d9a3b4c43d423f935a27345038ebb00f108e64d589a10e9a29ba11ac59d1e39025e01984cf2076139426e84e10de22d1c04b82318d9a09fa111c777212a1622110c6d103c908261048032843700cc27085790da2142c10d89df011227943a284b907be2d4c32f867908f21c44455885b0b0208760b684e51335086e01984e5099e045a10ac40d13ad08262708c36840b11e478d871083ff27c436a869483f71e6c4d641f18fb229ea0f7c49315de2ed20f3c9a714662f3c52441bf8fce0a7c45c89a1135226640dc81bf121e09b42e2831d0cbe122c2ac41e583e2277a0ccc6a909fd03d60198d7707b2169c021c28d096500d601980b7165e12cc1ec8d768057000401a8ceb005500d601a802b0b9a109c0198043101a0b041ec83d3000619641a286e10331010e01984e103f601a40f780330056173426e8035008608dc0f28beb08f203d427284cf000a1ba43758697199e1c4445388a5115622b43fa88370f92216c3c890c30dc2079c0ff8c9100cd07fe2ec8baf14f507ee376802a83e3276c26189e483df00cc01584dd006a010c11b81e517d611e407a84e5099e001437586e9224a333c7ed88a7114a22ac45687f50f92216c3c886ed03cf333c5f5847900d214b4087857511fe2f0c0b790c31e5e04d427c8e2a83cb1b9c01541c78dc6276a0b7c9f11f222df207ac2370066133c2e684dd000a28dc51f8a33097628bc2ec8a3b01ea1b9c23c413f819238fc5f040f5806613944d08f570ae603d44fd80c917c2211c41b87fb114e0a8c59d8710808700cc01585cd09ba001401a816f070e1bac59084e50dd222ec27084cf0d2e0ae4857813f186e06e437680690dce11e466788450e6a010c45387f5011634742f989bc82df00cc01585cd09ba001401a859b09c242bc09f804d0dd21a5c375812902de39fc26787250e9e11e46678711115a1e44376819580d20d54121874882df00143748697006613742708305099e30dc58a81d905560f4c25786ed0dce0274034847917d6040c3d7412982de270201ac02b000200d479b812907b5058e3768068825300cc00286d513e2179427089e0806b00ac01a802b000233aa01ac033099e1734312803309ba001401a84e109ca256c587803f05f62f543a784790252058c2f28a99147e29ec55788d7049e28320b1ca4d145e292452888d7049e27f2094c9a30bca29ba01ac03514e902363cd8a06806b17343128a390066137454986fd0d2a1d343768069000a13842728a4f161e26b42498bd502da1d3c5558547197a36a2015c5cd006600ac36680351e7a3b540468a07025213845ea84cf09ca293c26e903b135a058c64c910f0f362aaa0b1c6cd15261c9479e86d1154a124c0ca8a250a8e31045f084a9106e058c42b88a7091a19941b2842d0ffa17420cac725032a1ddc378892e82531b340468a071e7a3b544e6812905ee0bf44d681c7161e277426b903b03ca1bc42ce892f0329079681d89dd0d9a2a9451c8a071e7a2aac29987f51016229c1a58feb00d21be432b41c79daa3cf4094808d0066068c2708b0283471b3417e89ad05ee28e45038033006e13745498745032a133c53a4195952628e43cd8b3708f21bc454241298066138458180ab161d023679e8ed50066133c270903b011a2c0c1148b0e811b1b3401985cd09c2293c272803f135a137484a872505ce01ac55285d915420e6c127406b8d9a2a4c5bf8c99221e2a8451c8aab02da41946348f690df22a1201ac02b0b9a00d4756808d013600ac01a8ead011a17340008427006627540358a570be6178455f8ab10656441402d80b9032a132c5d184b307a633bc0ec81db189e45ec449849722ca473c457817f07e216841498295025200ba0cac0330656441402d80b903460f4c0ca8d490352313c22d917b112601dc8e78d9707e21ae40bf83a11cb1065601983d30656441402d80b90b4218f43af8f3b09e2116c0398c4f043607640ca41a380660cac882805b0172169c2d184b30352013c41684f108b6313c054c3ff19e101ae000803500563ab42e6803309b602a405c8bbb0cb62f7c03540a9800200d4019802b1d5a173427189b509b6133428d8a7d07ae023425980a9036206a429181a30b4506b642b8855106e1f3c25e8af109fd068e282800115363ab42138033009e118472c853914821cf4095816d0b02215c41b84b906d612f2054c03307ae12cc6b8804f0529023601580351d5a00cc046816909c602a20b4c0b705f206bc14940a9800200d452b802b1d5a00cc04685cd13aa178455880a909a2052a077d13921761af424d40a9800200d452b89d50be6376c55f408d800200d4507802b1d5a1b442e68033136a068c4ea808d14ae17cc2f08abf15620cac882805b0172027c1498f070611027e75680330656441402d80b90352027c1e985a10152132c0a540a989e222f4247849b021a32e44498870813f00cc195910500b602e42598529025613c45a6848f098e0272046c2c9000223d42e684270066128c1eb84cd09b629f454d851b01922f8442387ad0ff62b941518de5038606ec0f38ab11b0203c407791ad0b4e469c0b4809f035212cc046852301522a343d885b9085217520d1c02b006a3ab42e68033035e2c9401580351d5a)) (q (ReplayFast.packedGroup 6 0x216c13f8a3d156e09045298baf03cd046600282e70b061d8c1cc820109e5034606886e90b3a294c09f811901a2001437486970dda1bac2cd80810e1e0f140158ccf13de1b540a18285156e05145398c33152905163b182eb000a1ba434b802b006601f439a8493115222ac624885b176a1a9c2c2862d04ba057c1d68341067e0f6457085a9031e0f320a1c6d500d21a5c3878beb1f72229c4568bf70f2209fc51e8aa30c22065209fc11901a21bb403480050dd21a5c375859b01021c3c1e2802b006613745908ccf13de2fac7dc88a7115622b45fb885b0f2209fc51e90c3156e37f412187af09f226a208cc0812132020406886eb0dda1674034859b023226641ce89bb139627242fc87e11642270208cc08101a21ba4376859d00d2001434b870f1fca17e4590836517d60da2068c59b01020f14015803322622dd476a80d10bf245dc10a8c3703722c541de813f0cbe2d4c1ef81430da227946cc881d0f1a12e42a3811882871c3c015803314fe366440e878d028612e209fc3bd1daa17e48bb8215226200ac019813f13ea13743878ed3028a35e45fc868f0409051616a803b0e1e260c5f58711114e1f0c3f18b19050607b209fc3bd1daa17e48bb8215226200ac36889e50b3a458446f88a7115a316c41b87911a96124c7fe8d790436277c5b888b311d903460688b750e1e0f140158033027e29fc5598c3302871374769413f81a22dd41e2802b00661b444f289ed0942046626e916081a3020438783c5084e00cc06886d113de137437a8efd02322dc2068c65f1daa1c3c50c8abb0c7a319406883028233197c76a80330da235ac4f784dd0c7a31946bc862b22c2072c48340818b360f14019808102321374539411981020f1408c81430066137408c8081027e2a720a1c6e913621bb403480050dd21a5c3758001028630fc0a28551008d050e376806906be001437486970dd600cc0a184dd0e1e27a46678f2882870014019814309ba1d8c1cc82f702ea18941008416828b14cc5fd8062828700cc26e8a3682330204048c59d140902063878081012226744fe83e5142243cc897872b0232283459c804113f628240b68344823344044de85470066145c5048a0b0bf21bdc12d80691c463c2c4fd40918102151c2bc83c50286024408c813f136e2f8441b88a707162cf403441438a8e001437486ed0d2e01a41af83c70e3502061e28a010102320c0484081878a32b41e28a491402269c2bc80330dfa020481d8a33220224dc1ad89c7028629dc0208a7b12c634ea0a1ca3304de29e437a8a70827f0f14040809102321b3409f8547028a44040a189030082245c82281fb05a23a2c42341458f3645120a1c02b2202240c0a18999134229bc1d0835b103e26c44d788a7115a1bdc37a85f90fea1e440df80688287151c0e28be0827f26ac539879d211e2a0a040c6cd078a024408c82f7027e09e488080811356293453989cb01920b247108a950bf242940a2848f00520f7c54183830df20e52040d1010d9a0f1404089a7149229ec4e384930286215c453866514e21bd437c869715b201a20a1c03b005600cc2518c5b1a96050c00fc3b1088620a400f4081a202109c2a38081114e20dc48b85f9028a05e2040c8df0716020409d42798d9a3f1c81d8ff71d76293c24983eb106e215c453866511be2a1437a813a827f0bdc1408c99167202ac196802c82331c3c08c86cd0e56167478d8beb16722a4a08cc03309ba1c943878f1b17d631c458289d70bfe0ba2048c70f078a00cc76a82790bf2166c89880910e4a39fc26e82b922c23c6c5f5872b193229fc769813f186d02462cd91311daa09e438783c5023227d42ce80908233166c8988ed504f217e45ba83c50da216748b081190112326408b42798e1e00cc1b584e500663b5426e9161078a0bf475a82150dea09e45b8858917d6072a1b5cb750e1e0f140198ffd09ca44c41b5806906be0ecc4fa872917e90ece36882bf1566461c53f42fd85fa1b4448d8ab2875f1bbc75a43a194de1c3c015866118022b9c4548ad9040a01a437c88b4872b0d7c034437b9f8e2fe42498f808307352c40e882316522164332818286d71bdc75a4369947a00ac031826d115231243538d1b152d0d96002852a86a71cac1a8c54720ca2c4c3904345a0ca31a429686f914050cd65598a5914fe2d5c61940d18066137455980d114b1072e368850b0396277a198cab314b229fc5ab8720865f037440041e180da24044c940898da2277c4cd89e5011207820fdc1fb0066137437f803f011e26644eb89cf1382271c4e589c30e8a235c0b6847918d21bc44e441fb853200cc76a903b005a137488784790b121b340fd432d806613841e282fd167241ac4d6878120750bf63cb89ec85d300cc4db8ab309c2296471082d3899e29fa0cfc1c300561a5c600886b0ff60b2415180c91439062e0c5819e85a30a640e18c0d135e235c53b42c18daa2a82127c24f14710a860348f6906aa093a120c0051156216c26784e11da2019a024c02b114e22945fb87c90b6616c4187831108ce0ecc120818d0212041c2e887fd0cee0124215429d949614fc5264285954229d466f8c33149d055e236898b02ae18fa13fcfa314e509d64698a0c84df070c07640518066136c02886210b45099e1f480331c422bac4da88690f4e30bc26f8a9a84bf) (q (ReplayFast.packedGroup 6 0x840008ab90dd23cf404b80330c7a30d477081690dde096c882805709be3a4c3ba80ee812f0004010803315721ba47708f3d0dea2a3437b8a290dde2b1c5628abf0e76025c12d805700aa137c7498a9b199a29042378355114a225c08b862d1776134452b8493130d025e000802115721bbc374873b157e00cc7708f3d02d202dc37a8a8d012e2904597803505ea35dc2828d830a4a13442718a9b14fa146c52b862104be06b45ff40978002008455c86ef0dd22afc0198ee11e7a05a44ea80e70dea2a3437b8a29158e2b1447a8355064209b45b38a9b0a8211bc45388a5115a20dc44b87c90f9e1e4408b83111b3a0d2c04b84450c6e042429a87bb09a2033c4618a7c80a700cc02b83d900a602ee05d84b2813f008479e8ee100022b14019832b0bee01c46bb9105165e016c05c8f071cb2027a09bc0010042275450789b51e7a3b84562803314ae3884558832b0bee027c0e68f06822f0e1c3988ccd0989025e01083870e62000454d803302ca041c1c983911e5e0ae418c8dfb13e5008601984e10041009e30481168043009c23c86e700420eba03fc2ff08ad008601384790de61bbc373859d0de20f1401580212202443c7fb8ba91f8e24cc34b813f066a42643038ca30e4a025a010c02708f21bbc1e2802114f100b63a98244804300b4173803309ca009c23c86e70b3a1bc41e2802b004202ac3a990950a2a18247fb8ba9228a41ac07a833103722be403f81e1122503d6366892f14722a143a2816d1835008601384790dde167437880210c522a5a010c02708f21bbc01984e513a200844d840818e8207ba010c02708f21bbc3738abb0056009c23c86ef0d2e16745298c33155a2a5c366803b005a0b9c01384790de200ac0108aa5151617e473f850b10ba30e43928a3f032e0b640b684ec8043009c23c86ef0d2e1b9c2ce86f1078a00ac01984930e82008409f86a103de17e443f850b10ba209451a40218e821a5c3168933004217e442e8a3c805b00cc272802708f21bbc373859d0de200ac0408b4701ea00b44fe89a3053a270c5d48cfd17c22ce40e188430d2e2d92016c0f5004e11e40408b470dde1b9c2ce83c5005600b42b590f3167217e434b8c33141100b607a808105ee00cc272802708f21bbc373859d0de20f1401581371fee00b48a28e2120d6304c34b8fc712662aec09fc6cd0e82337c49781ee826f009c23c8b4700661394377802b167217e434b8aad1d8e129c3d540f5804e11e40408b470066139437786e7078a269c500903b138e2ce42fc819f14ed020601984e5004e11e437980690dce167437883c50512240c04080d1026e0c8407a89a7140229cc4e38b4f12be0d3c40582c50fea29ec0208df081eb04dc1e2802708f2167437980690066139437386f10512034404086ef01ea280c502856b00c22674285816d18d2160450488590082312434b8274826f0f1401384790b3a1bcc034803309ca1b9c378828901a20204377802b146e12ec8228a27008217e40a58697046a460431681ee81eb0f1401384790b3a1bcc034803309ca1b9c37882890dde0c841a780f5150606940d388fe81eb01a401984e5171e26c2068c9fd134629245268b8f145d02061188288804f04dc013808101a20f1407a4087810e05440a782b081eb00cc27285f921320b9c21380331102244c036898b0b7e12bc1dd4027810204dc84c80d104520b9c38783c50066139484a888109ba04fc3bb8cc902860e5c15880bf004e05148038659009e03d20a2c02b084e00cc25684af00da03d40ab83bb20762ea48a2802d07be12f41bd803b1b5d050e440909904520b9c21380331eba3bb4257806d0776262c1fe81db204639340048d9f029e0e8a09fc08101a24254392803309ba0f1409b84e5110208a4173870f084e1ba437586250e0e1a5c66782910e2212bc03688a711560eec41b885b07be2e7425c81e714e504de04080d10e1e0f14019813f09ca425426e8725026e001437486eb0dda1894667806922463ee209bc08101a204fc84a87250066137427282e70e1e0f140158143214a04dc880890110021ddc4c98f8d199202f4148865908c203d209bc08101a20b9c09f802b078a00cc26e90950e4a050c85284e50e1e109c8b680fd0896015c05c880105220ccc05f8027026e01a40ab8175028a29245268189145d05d65598a95135e273c7858a3a82af14f42818cce828b00cc26e84e5028a269c5398a3314fe3c2c4e34145a12a1c9425e8721106e06e44538e5b08d9050e81d8ff720d60d445d4413f8102034417383c5005600cc09f859d0286182430b903b1fee41ac2a38ba90e4206e457c84e502ad050e2ce813f078a00ac0a186f50d2e19fc55d41438b3a1c3c09f8f1b01a202041e2802b0066128c0a1859722022c2431c814508d634fc591801f02ea29543308a5082eb00cc272870f1e3605d40c18be509260d4c53d4175934e29bc28b89ae828b1c3c1e2859d027e3c6c019802b028613945848ccf040a229c4558bf710b609fc591850b028a29dc68c819a828b229c5fb808101a20b9c1e2802b0b6606e42368af913160f341a68f8d01460c6418a804900d1050e3878f1b20763fdc7e3906b17522bdc33084a0827f00cc26e803309ca0f1438786eb199e1bb403480050dd21a5c04080d1005600cc08c8beb1f72229c455883717ee) (ReplayFast.packedGroup 6 0xf1453f8ac905d62c7c6bc87250ede05945768b6b03aa197c1fc82b482cb011c2cd8ac10dfe29644eb85f3153a2fe466d8ac9078a29fc4db84ef00762aec0b28179077a105440e8b290f1a231c46588c282f317e450b84b30c8e02e460441658bf212ac2568a17009e028c604416388ba2b020aec3c50dfe336c30485f913022b020abc1b9019244620a8c9f50fc205420aaca9d12a60d5c5ff4151967a28aa0a5c65b186905160c781de81cb21743a9859d0cf223f44b3847b07fa03920a1c03b17a104de0f88a98826b02ac02081a281131bf40449160822b2a540828a768213042408a86ef08f1045638786f5199d042654b8a79020b151c29f84790de2011a078c6f1008e14fc61240cf958e296c55a89b913b2284c0e18bbe81670fec64a409985da034c1594097841608b41064047821215c4023803280e7362c6088360808f025c36f8097008e28d43b1876d0eae1dbc2708a83151e11e439284e50dc2133c5388b2300e604748528a8904b61bdc19d80b900d2028c5018135124e0d7c1ef82d680e7025c0238a350ec62dc2023c047016611e2023c047151e01cc272818480e700cc26e8047151e1c3c1c380970eee01cc02091e28043182427080411a92241c00886fb0132133c01040998082352448381b3046608b404c837702290266304815508b60fc2039c033008e26a45b88a87070e025c023870f0eee1824541816d0132272416c80cf140602644e480f10fea31d403940f18132272416c8047151e202c43a807380e601a2067ca8713921c3c36c82e7099e42944008c6b14e2333c05f803b07d203c435287be81330e1c37f809904c2033c4f381af026e00fc082813f835e184417d820b041e092c1e88adf1772439209bc0cf13ce06bc023870f070e025c2748777020b319454440cf8fe202663088047151e0e1c04b872509ca26a404c809b099e13744f38a7115060c9c68380730f1d026637f84e5007e011c54786d113ce002c89540478132011c30881af218a2a22023c0970e4a0e1c376878f0ec22a0c1e28a71175622b43c880690db2011c4e48d3b135213ac52580cf01f502661e28098819f00141284099800a09440678a870e1e025c3b08ccf14e2279c54186d9008e04142b983871406026415d8b511666229c1ef87f50f2638e2082c70f012e1d846678a830db2011c39289c90e2222a4624811b0209033e06789e6820b1bfc52540cf8db2011c3308a710e1e025c3b08ccf1506033c453807c819f027c63587f0813f2fdc86a4097813e26a408280b308f2025c51a83c514e2235c2ce8a82813f025c04f80cf150d027e2758a4b21a2272404b8a35016611e4082835b0bc2027c54786d113ce0de426c860907ba2a2a04fc5ad146a272416186d9008e1cdc04f8162820b0414084cb85151d04161e28a03224a041405986ff012e478c1738e7f16462a0c54484e909ba307c0cb86f71131041637e8609212a2dc2067c4d905e1025e04b80b38dde2a2204bc0cf1516182458289e7012e033c54586090dca0c044d4838716aa02cc5438cbb1392292c0198e21099e29c2067c0b3150e32ec4e486ff149600cc27289a909ba133c5418a71199e0fa473e8942816717e45a28b8516e1027e1af8a62812f13843f840738dee2a22028c493009345fc5d7403580ee01cc13840319e4202cc78b402b8062421c0028aae80431f442d240118bee1142000c0330002008447a8ab90dd21bbc37b86f5158a3b8479e8ac714522a3436686d1006a26d40158a41089e0d54190804900a236a445288970f920c44187810509f213143168445043e31148ea854b0022295c4ea87d703162352028cab90dea2a343778ac70aa2014453e40498002008455c86f714521bbc563802b14820d54374844f0dea2a340198ab1009211bc463810915350126000802115721bdc51486e9158a00ac52083210dde2b1c1aa86f5151a3cf421388a500921f2432f8661061e2afc108815c80a315040f5402b8002008401a89b515721bdc51486ef158e1ba479e8ee1005600cc07789d5012e027c5588051141e0d7c06787f715ce30043308abf0c7a30d409b8109899629f2028c09f012e00cc000802115721ba47708f3d01de109c1708cc90c8e02f41ec852500a1027e04b80330002008455c86e91dc23cf4077842709b6027c08482e11992096c32380bd07b214942d484b31bc20a3408bc5910b260932084c00100422ae437786e90066025c26d809f0e7600d437a86f70996228a04bc001004200cc55c86e91dc23cf407789d5006a26d437a8a8d0dee28a43778ac7158a2a6c76c8ccd0a82025c507835f128e229c45587f5106e216c8f88a7d019e2ac42668a57013e2ffc55f40efa08e0f6403840cf85922b8a04bc02100022ae43778ac70dea2a3454d85410dd23b6401a86f714523cf4770842700660b84664825b0c8e02f402c83d9203616a40d48025055e0acc1a6837304a61c540c086750c561dcc32f8e29049a2ac418c8048804b064431585bd004900d6000802115721bd454686ef158e1ba479e8ee1005600cc0b489d5012e18f461a8a57019e17dc55880ef165e00d417a833917462a6c76c84d10a8229f47de872104ce0d340dc8bd881df00cc26f800100422ae437b8a290dde2b1c52083550dd2113c04b8f3d019e17dc55880330c7a30d42688fbc819f))))) (q (q (q (ReplayFast.packedGroup 6 0x36c50480b500a232640ae84e1141a28044fe81710a16145c0c0804680a3036c270859b133a057450085790ad627ec0b68061141227f40c1800500a228320c1c15d140228244fe859b007e02d4508850b008e1bc45098517141a185c89782fb21ce43ca05ac3e5142224ac1f28183142202d47c241838b3626740c189fb02da01842bc80db0ad628042c08857106e138448b418387ca28442bc80db0b3632640ae84e1141a15ac50089fd122e1d043c441818de2284a0aec4cf01b727fc826815d13fa27fc77a8a030d9e16740e9818113f6060c502859b133a05b40308a11000a2f5437684d70e9e0e7c2b580da82bb27fc3678183142205743a78bd5209d060e308908a830327fc367859d140a284417f88bb1cda18644fe8617141a18445038a091426057445b84cf140105c61f28a1080c31674030415d942627fc3678a11000a28342ce8a0514123bd40e9911b179500d633c898f10de077401a8de282ab0f64307415389be1cc20a8d01f23a504960198a3b09ca26bc373859d152a1bc45438ab30a162acc2ce8a9502da1b3c53281250b02050e2678108824b2abc3678a6510ae21643f18c5b18921b444f68aad0b3a2a545a082cf21da29444e784931841044e1708499092e05f40a940f39c422a8206bc97b1fb5031e02c8112806f17e426980370ede2c7a061c6f713dd029e0148a78814328dc7f88da8812f1db46ab406f9652231c53c4037966a17e426e81d6803b0074019402382a205c200ec4e114b2133c00e8a1100462acc27289b714fe00dc71089d6806f007403784e519b6326426e8588803b007426e8a9c803b15e40118ab319b601bc27289b7006e2aa456488f9003a1c947f88e5722da138417589d7099e173452c900f14fe3b4c01d86a50f7e20745d08489012e210c57381c10b6a06e40de83cd0ed602844fa8af9131641c204bc4b914fd007616980371552008c5598cdb00de13944db8ac911f212d42a384e114b2403c2e98867003a290c64c82eb13ae00ec35287bf103a2e8463188a717560d3415880bf0982210c57385b50372028423689f4803b008c55980371552138452c85d319b62b242a38867096a403c272803f00de26dc47c801d13ae185c04b81b9014d025e17784b5079a025c10581b715f211b41a680d6814f008c55980371552138452c85d319b62b242a38720803b05b42e9854705b200ec35288530fbe1efc40e8447028603cc5d080c3018e0494273801d03d9008e01b8aa902aa275c05385ed004505560378c9921320552053c06f006e029c13b8a10814f01bc2ff829902aa2c1405389f482ab13742728cdb099e1622053c0371552067427289b7059201bc2ff84e1099e296453f803b0192029c5ca406f99b62a9c267806e82a315343e9406f89ba336c5648a7f02a213944db8037153a05544eb860702ba2d64270803f00de060450880c90306055e37b86f90d2e055a0c1ca110c0e336c56480691eda0e2c16b88a707be1fd4153418185fe181c1cd855682bb139466d87771caa16220aaccdb1da62b0427280371552078c0aa84e122e5055666d8ed314fe1b640aa87a10dea05720b2c19319f505760a886d919b62b2453f8ed302aa1e8456086670cd2197c0f184e5136e2a7401b8aa911f2011c2b7815d14220bac2708a5917f2059458b88c307be02fc5e98ed51e4e408c03681798872371424241658bce210c41b8c4910ae1cfc31983c082bb336c0f184e51da60a6437b887a82af00a40234155958200dc55485e709ca26dc54e8cdb159223e42708a5917f205543888ac11552179c54e88a918922ed437a893282ab011c6298559188222ac134826310b61cfa0a8c4e11d3e336c2678b08814f2aec0dc8ddc806f167401b4045906e2eba01bcb3d0dfe0f1401b8ab3201e336c022859b0b1226dc53f8a9d1fe205747698a43159201a47b28da905ae22b405f87912336026c17390a5100100de05380450b36260c66d83c5136e1bfc52c8a9d1fe23b4c5218ac90df201a47b28da9115622b442d87910b0216148cd803717f1029e022859b13060f1453f86ff14b22a7466d8ff11da62b2402380a71836160407f8ab2814f336c02380450b36260c1e28589136e29fc37f8a5902ba290c56480a70136088c17390a5006e275c40082d9007602fc5de40a799b6011c564804514862a742cd8151136d01161e286ff19b60554559804502ba058c6bc8c990eda28444eb86e50602246a022c04509ba29b2022c15519b6055c3048a190dfe29645598b3513ae17841e2900f1d3e2b240228a7f175e210c41b8ae7114e1c6c2db834d0372070c50882eb09d211b415a89b713ea00ec05382d5017e255a0abcb3513ae1dbc0aa8ab3078a1bfc2748b1f123628420aac3c514fe1bfc52c85f902ca28440bc89d702aa137485584e914da27d461b85c902ae26da0aac17913ae059450885f91d3e011c1e28a7f0dfe2a740aa8b05052e139461b85c9136e06e42c54155878a29fc37f8a59153a05e44eb81651422336c74f804715922b0478d85f301fe055427289b723e2032442180291046197c1f18e5282f3059450885f919b63a7c0238ac9078a29fc37f8a5919322cd45608f1b153a03fc0aa84e5023a26dc4fa91f1057e032442380290ff6197c2c782a281ff215c4298837165232bc07f8c5282cb17e466d8e9f008e) (ReplayFast.packedGroup 6 0x6de3668a39152627344d6845f1e1506ce007806900a237c467d8d551bcd067e1aa88c7114e20dc37e8ba91d023f220c5c6f5008d030e3778a22804f1b9c00e402180763702007c00f0dda05da007c59d001e1bdc01089ef000a007437b8b391dd10086010819e801f008437b8a3d0dda1bcc0d986f7018631f400781af03163c34023400f8de61bfc37c86f7078a009c00e810908f21d6c455885b0d9e1a5c00780511246139431c877f215e1df20d9c6ed0de63c6a0d6c01d034f1b9c0a74157822220fc61740218db2055c01086cf0dee299c26e800f078a1bdc0288a79152e235c0d1c4e51361067600286cd0039062e37b8697003a11e40cd8ff682771f3c01740278dee1bcc23c859d0dda007437c80271d8a1a5c0ce40278066133c019818b004e001400e859d09ca003c044c08900a1009e002801d034600cc01a859d0276139426786d1004d068e37b818b1fc9067e37b8a3c83171674376801d0dee062c37982f708f2304c34b8ec50df206760238a97033715040888cf8832718b477485f90cb1062e37b8a970316063e37c804683171bb4379801d001e3fc423c86f70a823f6c0c4c1111149061e4cc91f1138d060e0848be114e504ee36c813b02af1bcc0a7413b8dee00cc09d800b1e1a011c376801d09ba133c0848b7f0d2e181c5ea872509ca003c0288711114a044453989ab0192055a09dc03309ca060c8ad8b591932387c39284cf08f21be437b801d0d2e011c53c800f027601420c1c3c5030502c6058810c815b15fc2c084930159060e01984dd001e014401984e50dda022400e418185e20c1473f41778da2007209dc02901924612007c6f9001d04e6773801c80d700748a2903b00d62ea2007c6f3001d03d67fb9145207641ac07a8ba8801f003c010c6ed0039003e010800f03050086010817682231f3c05dc50b005f000427e40218dee16740108033005e1384053c479008e2a5c2a0850b0dfa13947a0875b1156216c4418ab6805f00bc07e8182805f00cc26780330c121394010818305ce429440081e1030e0a42010c59d0dfa011c23c803302ee00d42fc84e522ee1bdc0538f41027608a41e28109186e076458a83d3004218b4327865b0162044454b802f013a142c05f818101760c64381889b113a20dc42d88cf027104ee37e8777212a3b9a053c033006a1bdc23c82eb18262eb409d84cf1d8a02fc05341838dee3b9a0bbc6f71dd105ce2ec8c3282d701a4514414f88f22b1a099c8891381042e318863302d6042c3998313031a1752098c491179104b617082ae825747740b94047808e20ac546400f8dee003a071c3f316f501ee170817d0746239c0a79022809f00d4019403d8d9e007201ac5fb1776001c01a864307ae2f9c0c44035800e22541eb8be70bf613848d68bbb006a306403d804f007902ee05d8316809f17ec1eb8007006a169c1fa819303ee38e201ec0b117823b8201ac00707ae2f9c2fd818a800f17ec27083d70b4e2eec01e864b000e06a47704007800e00f42fd84cd09b6138427183d71a522eec32d80b90966013c1488309006a04ac806863d0c9646b405d851d013a1bec071836f0701001e2fd8bbb007a196c1eb8183025a001c33c91af1a52473c1fb800901720fd4627412d8bf62eec01e863d0cb6192c1eb91ad0306001c69480b9201a12cc37d812b01760e0415483771126263a05dc2550431001e2fd8bbb007a196c27184e107ae169c0d481d916c20c2c4c78601001205f40bb86ab0d5e23dc00383a8807b17ec271803d09c20f5c8d685a71776064c05d86550c862d6c62b84b3017202c4099812d0dce04c40c1868d06161c148b18371075104c62fd84cd09c22eec05d8b5b07ae46b462b84b30172190c27184db00621bb43758ea9114502ee2fd84e3007a064c27084db07ae46b42d38bbb017606a40c786ef04b6188c3b980b90966013c098812b052202742e282ab10de35fc1d483088327136c1eb85fb177638dc8d384732191063e2fd83d70b4e06a48d68bbb183219742599147234e01b205dc5fb09c60f5c8d685a7177616ec694818f1832197405d418f8bf62eec31185c483172eec325818989c23b820c2d0a500da0a920c1c5fb06520f5c8d685fb0b4e2eec0ea81d90b76138c01e82a5017201b41e5805a83030ab447d415d85e6303a06dc20702d2359a05acadb012312bc2d440618d8e281a028c1711f0a01444ed8091119101467368a130122284401980510e5602d2028c59b00a2018401984e113fa26741e28a0114120fa44de85e10076036c506860909ba2c14502856b13f6240c0b686a510a61efc40e858120c611fc6cc40db80c200cc0488e6d09c227f41e28a01142628445048517016b1374502409180661384373859d140a27f40028a0d14261cd401980611412133c500856b188501860308a0d016a036c3a0809081b728442ce86e7140a1cd450940b5806613844fe80b513b61b440b840b582e2018450680b5099e280426e856b140a124c2cd899d05ee01444de85f3007623147c285f9214a2d1c2478a1307be104c40e882318b62ca4730885910f2091c5e28698816b16740308171140a01442cd890313f628344de899d0d9e27fc7c285f909c227f401d8493044a197c58888d280c300145088135000a44ba028c1710dfa43cc36789ff00a2002c49540518122)) (q (ReplayFast.packedGroup 6 0x5b460d83c514f5023e005801d008a142c37f8041011e0f1451e8a49138e156c4d3408f8016007411a86ff096a023a005c00b00821bfc0038005008a16742678a3d0dce2fac1c4400b8082001434b86eb0dfe16740054041808200ca056d1931471028e051884b005d028e0288045001e01a43fa88370f32061c8f88c75134100a62ce810917d600a2020c4e10dd2010204fc661160e229c455809f10b6079a020c59d00821bbc5f540418dde0102050c0451476273c5288aaf03a626ba047c0450a161674084807d14aa268c51789c3015a36dc0d6407d808a142c5e38c69147e05b45374041803a133c03e800f00d2001c23c804115d2460c81d819f031501f61e287250dde001c2ce87770b3600fc020806b811e01aa020c01d0b3a04240038479001e01a42cd804502ea00a437a8047008211bc0998a33145e17841a94041803a0114023800708f2003c034859d021205d445687911156216c45388370a1603646178537134622cc517402988f2003c2968903227a06ca005c6e708f22fac02280470a82167400780690e2222ac42d800b0a0e29ac056893a8017002c5344007800e00ca005ca31148e03ec4e24007899e002c36c81a7000e002c01489c70082166c4d34041946601140028a7b001e01a4136840b1b9500a6019800b19461d3c23c8005000e011427284e100521bac66840299466011453d874d001e01a40f388531652251c38b80510cbe15f2005c007008a16740078069003a1b3c01483c514ba28cc08484e501421d1419089a714f6079c42f87910d9a348453a800b138d00a626b801d0d9e001c2708a5c800f00cc0148f11000d00a600386f108f2003c27284b50b3a002c02086f50d2e1bac21e4007801e139425a80450b3a01a4023802900fa014405080a30016001c374801d046a46040688b6910ae217c41b879123e2061c1a589a0814701f4014800f09ca12d42ce86ef0dd21ddc651823e80fb00a400784e50b3a01a4173822921321bbc3748479003a1ddc73f81b68053139402380450b3a003c03486d9005201f484c822909c21a5c05189a1047229bc4cc89a301f609ec0a7850b004d028e34b8045014628e44e68aa5149e2c4408d40a3808a04142ce916880fb003c022810500a201a44d890d9147900a60238045020a12d40058041000e1a5c01480511f1e011c0228105096a003c03486d9108e20dc3fd8857114e2a4403e814f0dce007411a850b015900a602086970bf2011408286d9212a1c940518b63017e230c0148837029e215c373801d0a16068c2c0816d1479028e392800f069a1c7c23c83850d3e0f7c8ac40a1814602aa022c59d001e01a451b81eb01ce07bc4e5804501422a640f88a73026a0b9c02881a50fea202c1a58120826b16740df4121803a16742e040a1878a0282051c005003a0b9c09a40a18b3a01140f580e7001e042405082e711fd02862ce8005003a1b3c53081090146229c05084e1008a07bc0f580e7146e0c140eb80e58bfe0392050c59d001e01a40508478814716745398005001e01140f580e70fea06941739160808b167402280a303f62a62051c3c50b3a08345f58479001e01a451b83550146042438a40a383de01142ce884f146e272c0078069041a11e41368a93078a29cc1aa8beb03d60b6407388a7115a1f8c3fa87910daa06941c689e90632028c5dc819703d206e457c898b079a3e32022c20d08f216741e2800f00d228dc1aa8beb03d607bc4e582d911c2165c1088a95008a2a6469e8eb704da176c45488ad18921e448a886a7071a04841138449064218ea022c59d04222a541068479078a29cc5f58a37001e01a4002801d0d9e04245308da909c2229c0228a4c842316741088a99000a02ac8b042119cfe17e410684790b3a0f140078a3717d607bc4e581eb0d261ddc37f86e9149a3ddc11e88a883e3167426781f0841b16746f942078bf233bc4c58c36840b244c0f0880083e3298436785c1003907be1e281eb01ce16740f781f1000a00743678a6109c2081401f808f1f0508162ce81f103f700147fb41f18b3a07c40fd802705de1b4436689e918522a4a0fdc1f105de16740fd8ff70eee325a0fdcdcb03de003c03484790b3a28dc1aa8beb1d6e229c5fb81f105de2a6454a8a730a1e293430c84e1219a3ffc38c80bf15f206e45d88a93164e06bc32041f183d6039c007859d14e606943fc87a7030601420f7c59d1be6167453981eb01ce003c034847903de007408480a1114e1fd436881a513d208a461541ef8b3a29cc23c800f00d228dc1aa8beb03d6039c37486eb1eee011c45387f5034a0bbc5a487188047202c4538121072611c415b802283db36b43308d0500c507ae2ce85c1003a16744d586cf09ca29820ebc59d039a06fe4f481bf152d07362ce81cd022a273c52889ed135e074c0ee8aae83a71a4c3a68599024a2a820e6c1cd0dce21420e6c1cd03a6075c537899b03bb00140bb41d78de2011c617884310460fa40b681d7003a001485789d30076104c3748d1a83af1d1463441d394aa00145ba41cd8de2011c29f874d0dce00742858bc716e9072e37880470b3a28dc4e08a3b145e277c51986d1185e00744218005104628fc272894313410716368802683832fac3738234835b09b400780690db234ec4858355064206b20dfc6d10dd200720dec6cd004d) (q (ReplayFast.packedGroup 6 0x1a436c8a5f0082053a01cc03d0072139451840398056014402283c5007a28cc00780690b3a00e45f58479071622ac42d800b147e001c4ef88a509d628bc24984bb0b0a048c3e488a7106e14b407388cd0a221524620854f0a420c8c109830e807300f401c80490e9e13948689084809300f4003817713bd00f636c8049029e071401e4049809201361e280a0809300ac003800f00920f142ce859b021d01260158051008a002c7ab803d0576003c034831b069e00e40f186d9020a01ac1c5816514de229414d8bfd0f920c3c0c6838b115a1e4415d831b06ce229c41b8165019603341a7804c807b00e41e2802b00a2002c00380450b3a003c03489f100ba00f415c903700ce13ac4f589e1192e139424989e30d9e00743a784790dd608ac2838046807b00ac0288007078a27942ce805d001627c43e5800f00d20d3c01c8045009227ac01e84791f6e07945fe88a709d606e441b8977097215944f6403d800e0f144f28039005601143788b6f09ca43444f1874f0079019e0158051000e40dc00380668093001c1e289e5005601440078069069e011436c8049029e1bc45b780678da613944f140498056014400383c513ca167402e800b13e21f2c460800f00d20d3c02281e51f6a2ff40b284eb114e229445488ab0196278441b87c91892216c2498dfd0bca36d4091858509ca278c28388dd1a6e042c3934039878a012401c859b00cd00e60078069009211e401583c50a5a16745f580510016001c022807d13be28cc4e0838b057a229c01c87f50bf2022c0dc820880fb012423c8033078a001c01580510016167488e807d13e2017413e8bfd006a17e4331407d878a00ac00580070b3a003c03486d1003a1bac023816f001e01a418d80070056014488e8049000211e41e2852d0b3a2fac02286d90a8211bc076916b1b8e1ea445388a5115a0a6c04989c7020e20dc3e48791061e0d9c0c6804d86b20722024c033078a00ac0058007008a167400780690de2011c0b78049009a00d40c087250e9e007419281090a160444404885511c638ac645404d800e07140de89ea809301340058007078a003c034802b0b3a1bc4024816e809b002c003800f005616742d686e7120a0072024d087024a3f32015c033099e00cc00384e1011200ac4f08045000e002c4f8849313ca167402e87cb13be0874024402b809a002c003804500561c942a9912500fa1d34127407d8016001c0ff402b81120134270800b000e01142ce800f00d21b640158a3f14de412c52a8a7b026e01ac0a786f1008e3ff403e874f224a07fa035c3551a0d00ae2728089009a13840038045005601ac892808f0fde462424980490daa02b2047c0f1008900ae044804d213213840158dcb001e01a423c800b008a150404f89a30fc228ba044c04d2132002c003859d155e27b4843804d00161b6427290990112053c09282c08113003c0348045147629dc4d78fab212d01ae3a78176809b13940268007011201ac04784e10395023e0058a3f1476011408284790cc213840b98a2e80d7013400580070b3a003c034806b0f96023c23c835509c22fd2035c04501120414003804d00d6002c022859d001e01a423c8beb1f7234140ca408f800e01340354089809a002c003800f00d21b6453b89e51466271c53d81ed029e01ae27081d6809b002c00380450b3a003c020847917d6138403585f909ca30dc58a83bd009a27944d38a491466271c53d896303290136022800f08f216745f5800b000e01344ef89a1145e27040948a3f0da2124c6a5801d103a1ba47bc404d808a041400580070b3a003c0348da9114e22b462d8791032a430c4dd804d1336368c4f8406b80821394033c0071daa1bf43f7800f00d211e42ce8beb0016001c0228105073a0a840ff824f1b8e1c54765899a80831bbc3738007027100b63a68d208017001400e86cf000e329c005802d09c2133c0208c4b01c90106002801d0b3a133c2728007011100b60038005003a16740078069005a1b444ef8215006611e402284cf09ca04247859130805b001400e86cf000e329c005909909ca11e4002802d0039002e0028033001600aa016c4cf000e0884022402b8b3a2fac23c8007001e0074034804509c2133c36889df13da27844f2835520c9002e01980070b3a003c03486f109c21d4c26784e50016395c0ee81c68017001c02281cb09ca0732003c03309ca0f1400586ff007e001c2ce802b005a0014035402d80560104003808f001e11e400580a11ee222ac42d88a7106e1bfc022859d0d2e28f40518047014e019c5288a4f1492256c016406794f23a0403340a780160bec37f803f0c22429409f40a385f630a478640a18b3a0422047c02b008201142ce86f1008e28f4373801d0212142c0888855180626c2016c1051d9100ae00586ff0082001c022859d0e4a31c45ea8697046a02bc2e68a3d00561d3453d8137186500a63788046801716740228007001600741e28029011e1bc4023850b0066042405180c28053001c37f8029078a002c00e808f0de2167401680f4811f002c2ce83c502120104007847917d63ecc7b8402980160074367804114ce133c2ce800b011e1ddc003801d0d9e010437f8a670052029c75f9094811f1bfc003859d011e0f1408a80a0811f002c00e80450de2011c28586ff046a023c51f8a6f14aa) (ReplayFast.packedGroup 6 0x11402485e1000e009c01984dd0db212d4084806b029e38845d78051108605243778ae7037203ac766406b800e009c01984dd096a00140058407008a078c2d680670c3a01f408483e9009200ec2cd85e105ee003c3878f1b0d4a207420883bd00fe01ac4538eb70eb63df41a688db056216a40d481e080d7002c0028407008a078c2d680670c3a01f400e80730a2e12d41f485e100d501fe0058049008a00ec1f485e1000e009c01984dd096a001420381e30b5a019c30e807d003a042403985170d4a207420883bd05ee003c0348bed0966148c08f835300a101f60198027000e1d8c03cc33d010901ce2d6803309ba001469e8a990e1e12d400580450bc23b0c084877a80cf002c02285e10b5a00140038027006613745a38b45099e11e4392810900ce01cc69e877a80e7002c0338007004e00cc26e8625003a133c0848b470b5a2d143928479008a1784002800f0a2e01cc45383531ef901ce005806707d2001c0138033099e2d1c23c80450bc20014035c8371ba22e7437a869680cf001c013803309ba189400e84cf02122d1c5a2872508f20114005804900761784002805d801e01a453d88d914e61984249871100e6229c45488ab18b6312442d848910da1a62024c06b00ba11e42cd85ad0dd60124033804680d70014005805d08f229bc01984dd0b3626ac00e8517078a269a022c033008a35cc022805d08f20014537803309ba002c03580470dd6139400e8517135501ae022806780ba11e40028a6f0066137400584e513561cd4287405d80160014537803309ba1bc402384e50dce133c4d58d73003a04243a0850b178d01160198045018600cc2d6804501ce11e402484cf0066009c00389c72076014e308811c80930014003802700661374005800f00d21ba4312839900ba133c2e6825d00a229ec539835f09261cd47af404581ce001c013803309ba0bdc005800f00d212d41f4804908f201141a6835f00a211b415881b9017e12fc41b88a700ba0424002803309ba3c6c23c800b18862a6402985d30e41017600380270066137408c862480a711e42d68005000e009c01984dd0016007478d851720b21d6c07789d28093002c01984dd096a1b9c00e8109175e20fc37880470f9e02ec003803309ba1b9c4e5807f1fed011600584b5000a00cc26e8049153201140848c42808b1c3c002803309ba0112024c70f000a00cc26e800b20ca01160528f1a8083032416b4005800e009c17b80ab000a2ce483580070066009c2678005167240ec0208007004e2c142e6803309ba133c08482f70156002c272876d18e22ce40228051040a0f340dc8720808b001c0198027099e137400284e50eda31c459c800f053208fa020c007004e0bdc0558033001613943b68c71160a2ce426784dd0a2a0144020819d135a03cc4e64041818600ca013c027006500f60c189aa806f1ba43778f1a804f009c01b840f003900de6338027899e001c0138763007a002c203803722c2001c0138763003a322c01e80070016009c3928763003a1d5c23c876d0da23ff424989ef0dea011c07f8664804f002c203803d000e00dc2fc84e5099e39fc15c8b1f00a232ec61b81b90082011402980490da2009c66740538016101c01e8007006e17e427284cf1cfe0ae458f8051001e32ec61b81b9008a01a436c808b038a053a024c00f00d21fd436888a7003a001437486e70d2e2fcc23c404593ca01744cd90e117c1010637586f5027100f601e86f5007a1bac09c403d80661b6401e814f0dce00747d884cf026a15e436c803d029e001c272801d0082012402280511932002c20386d10e15012609a87411e7101060238135003a142c26785790212002c36c803d029e139402080451f623ce45e38c8a808b001c42e8c4b0a29010636c803d029e030c2678051008e04d400e850b0af2042400384e50016101c48b88370da2215c8d48e2b0f2e3ce464c89ba807b133c09a800b001e01a401e805106be010400e86d10e56279483289ec8083003c034803d00a20d7c2678047026a15e400580050dd213945c186970e6a1dfc2878a78807b04d401e80050dd2444c003803d0dd227bc02082371e1d0106003803d0dd2001402381350a821d6c4548c49114a1f3c59085cd0d2e1d8c272800b080e18740008ab709fa2ed4282862d0e1a014c1a0403d800e0bac267801d007a025c76a403d826a002c7d88f390a2e322a015c44d0039002e01984e10016133c524400b801613842ce8a4c8017138467a814708f200ac00e800700160bac6098a550e82041436889e1007a20fc4528bab14a60d3437a8b630772011a01ec111007900e600382eb1992304c2fc8207017a30e432c81db07b2367c1528455030a0a3467883fd00f500ae5d48147003a001c0058d7914aa1d0401590af1386294446884790cc2237c45388a511522fdc3e78c4907da36f4098886d007200f602386f514a500e6082800f00d2142c0cc402b803a001c00582eb175230a48fc400b89ca1384028800b001e01a408286d91386268c03c8147029d002e0078069020a15e40038c9909c2268c064800b008e1bc437590a91e360d7c42087148017001c64c84e114aa003c03488c3106e229c00584790e6a0e2a005c00709c201fc0de8a4e800f167400581c1007a0f145198039134200ac02880c9000e167425d89df001e)))) (q (q (ReplayFast.packedGroup 6 0xd547b98baa8073000c19b865507b20d1c25940138eca12740428653172e194405c8127052a3fbc0094005811e00140a88043007219540d780b480af0ac448f80df00123a6403684af098e2de201ec5cd1922039a01cc05b05ba001a002c0430a5e00e400282b90ebe02dc2b1803d034212cc1e780d3013a04bc08081f7013100f6021808f02aa001c16d86c7139900e626f808f02a200e40d7808305ba033a01cc04300b20ae4002808f02a2136c01f8057007222c401e8655016900f601f803d00c2082c0e88ade8107023c0a881af00b71b1c4d64057800a158c37480d88087023c00282b90006158c148828f0172016c0d581508073149c15c87650072000c148870d01722e5a01cc52709be1b9c3748dcb0eca001415c805700b2126432884db0e1a132c0218039027604dc04340398eca1c343738139010e00e4348825912e500e635c86bf040200e2030c03f007a083a002c2b9005613440b9800500c201f4035804d02d6020c1a7811d029e1c646e5411d80c204fa041c02b017e137c041811d034d0186003816700c105be0308006823b0ae40158173023a137c26880b702ce05bc030806b019a1e2c45287c902d60a440bac3190006323c297810309660f3c14981a1013905ce19b8dfa80c30b1c030416f819e01f208ec11d15a201f20b3c02b1b5605a408e416583b20f320a9c16704d5051e19e8b2e82872d0c6e540c5817247542fe8be707b20f4c02d806d039e031209fc6ef001504ce2ed85d7010104c6754800a81ef3f5489b82b0818f172c2408bd31b2a1572043c49700ee1d9438686e70dda000c1a18385010e031c0bf803902661afa043c49700ee0b8c15782b101ee0d7423b81f9010d03de171849703fa07cc09880879e9e165407b808682770a4c043859512de045209cc343050e04e43018e8f079a06d209ccc91106904de03b84970cf61afc35c822f0c0605fa09ac5f708b504ce210847d08c504c624b84830d7104a61488295035e0222085c3d30b45010e1ec8043176d04260858109001104968cc89d30bea2952091c6e70dde3cc2090cefb001503ee07d89b6823f1b9c013411d959e01ac1618080823715ec12b883a82331cac0cd40db8bfa036a08ac4f50aed044627a86fa808f147c023410f886a011a085c569008d04262b38046820f10c402340db8136036a082c2c304dd03fe3a586b681f72e9c02e40f5971a0172079c739087503c6757805c81db0b8481140eb8bfa0c32073c40706d903968de807e81b3358c00540d18a06011a067c6c7147100160028152819b001428d40cb800a033a061c0050bc502ee0028512815f00147f640ab800a3d22053c0050fd50296002873a8147001479640a1800a3b62018c0050061027e0028810812f00141834093800a113a047c00519d502260028308810300144ea407f800a2a6a03ec005148101ce002877880d700145074069800a2afa033c0050ee501760028ac480a7001452b4051800a13c2026c00514f9012600289b4808b00143104041800a2ac201ec0050c3500e6002861e806f001479e402b800a359c50791d91481009e0028ee0803f2aec362800a803b32e4741400f800a3b8407e8ede8017001455c40079232001636c8041000a1bbc0a74005800e014401980410dd2003c27283c5009a001426e80690e1e0d7c78d8715114e20dc01e801f000e0144002803300821ba426e870f1e360134007806906be1c54455885b114e20dc00e802b008e002c28591f117fe29ba00fc00700a2001401980410dd213743878f1b009a003c034835f0e2a22ac42d801d0056011c1e2800b14e6285453d400780660104374801f004e13941e284dd0016101c84c8039207600ac02380410dd20074022850b009a001c09d883e800f009c019801f09ca0f140058407006e197c440800705ee010484c84dd0072244c036802b0dde15bc23c8047000a32bc46783df017e05e481140458082007c019802709ca0f1426e800b080e426401c86e91fed00de0198027003e13941e2804121321374005840700721ba47fb802b008e00cc02086e9003a1bbc23c800509ba00dc0cd4041803e009c0208ca30082011400584071616001434b802b008e01345878049003a24cc2858081156d0126013803309ca001400384dd05ee105c1cc40419616001434b802b008e001c39287630eae010400e40459616001434b802b008e009c00f800705ee01f42fc8e7f003a2d1c3928041833611e2015c03309ba423c37a802b000a2ada015c0070dd6007437880330016101c8548027003e13941e2800509ba00ac02086f51c461a5c0c99099007229d4587887c808300ac0058493004e00cc007801f09ca0f1400280070dd613743788f1b2152013417b806900a20d7c4a388a90dea1a5c55180530bf2429424783df10c617cc4e38041133100ae37a86eb003a18bc00585e50de242a41e280050d2e21f453c401f803e0124023401f808a00ac0228fc9008a0f1453b8007004e00cc26e8a95001600145578493009a128c203859709ca014c03e89af215e273c00e803b16da142c715885710aa316c3e78d4b1b0e007c27e4049a0f6011601984dd028600cc26780050016101c02281e30b5a019c30e807d00661374039870f1e3601ac00e80490076178402e407380d600cc36c80c3029d01ae002800b080e) (q (ReplayFast.packedGroup 6 0x132c26d84df001232b403780831c4205c200ac0270d8a00dc06a802f093e2f6c58e8079012601cc2a080e502e200545fd894681cb009c3628bdb093e01cc2a0809300f200dc06a802f0bbe02cc07286dd17c6023a077c18b0035039e01382e1199202f41ec864509b6009c32c85a9035e0112003c02707b2011c2598bbb190e108c003806c8013009c3b882e10226332432d80bd07b2149464384b308c601b421785a902fa0a341d383a502f60022072c02705c233240a540cf804e0f641e9859f019d038e01382e11992196c05e83d9008e30d405340df804e0b8402a833b207a429c40240dd804e0b8466480dd099a011412d80c281bb035c06140b3804e03541708cc9017a196c02c83d9190e0cbc08580c3086e02cc012817d0259035e0778026819f01b4783405b804e016c3af40cb8502009a062c363018901ee364807a8193368400d40c58aaa1c52001c00301f5030e0018110803f000c00f400f8006003a05dc00302c502d600187a4815b000c50c40ab800603d2054c0031c79029600180aa8147000c81040a180063b4a04ec00301e100de00180368133000c05240978006028a049c0030141023e0018f7a811b000c7b6408980063b7a043c0031ec9009e0018026810b000c04940678006019a02ec00300b9020e00189b680f7000c536407980062aca039c003153901be0018a5880bf000c1a4402f8006275a004c2730011006e55d80038dd2017c01980030242006c3b3802e80c305ec1b983aa805f002c0198003005e01843a8801b0f79018608f802f9a3e00bc33e8033028e000a018c169006500be01980310f7a00bc001867d067a053458d858305c2006c66481a90e0a196405e806d007a200402284cd01c6264c1ea807a807b00d402880a9085e00e60be80f6806300cc01c8c930f7a00bc018867d00361ba43768dcb0e0a00f44538b8b0dba17345dd8124807b00c401e40398f7a00e402fc6e90261016e08d81450af5010e0be8418807b1ab47b5403980060cf4410402f8066000c37487690f7a3aa400dc0790005004e17186488007000c019400d8ce6263a003c10f08c5000e04786e91d521b9c374800b00061ba41be8a3c800b01ac0a7804902d6158402640038dce001c3748005011e0034001852f0072006c27184d1005e00f402188850f1a2ca417283371b9602b41a6805b0026017c5408da91435017e67388c280b72a7c1aa8a1e8087025c36e85cd182a0fba01ec6e9001a0cdc29680030a5e006c271808f09a200bc05b8039000a372c55e8087114e229441b8b8b0f921b741f786c705f22a4c53a8a071442230c05f8174805f137c00dc6e7000e006c0068003005e13342978039066e0c6404780050d8e2d2c4d68a9314ea010c510402f801a00bc6e586e9000a006c04780030a5e00e4030888516520cdc02f401b89b600bc00680030a5e00e419b8319011e001400d86e90eca372c32884990996016c442889116521e4476d803d0105016e00184990ca2372c3b280970dba04e409b83ef05c604ea01ec38d071e09740af86c30d7e165424181150f46056c0ac8b9880370034001852f00720cdc04784cb1db60034001852f0072030c21f8319011e001436e8885111e224459487c70f22006c6e5803d00de01cc02d8083948a231c519405b871a016c1c740738dba22145948471169501be4d388c71371016e0b08152807b2b0c4638a7a805f1b9c374800d000614bc01c808f00e601bc039800d066e14b4001852f00720c6404780051b9600f402d8083005e001a02dc6dd00b622145948b4301fe2912041ca5b0bd22aaa037c4cd00dd01ce0068337000614bc01c808f1b96132c3638b4b14ea154409e400d8dd21b9c03984db001901ce0068083010a0f9c039406f8d8e2d2c4d6808d14e90036374800d0962048202fc88b152d00f654f802f146d004e29f85411501003637486e7157a003404480131b961bb4047800500de00f4325805f0dba173400085a30cb2169408584af0352043406e8135013a039408185410a02391c7b8405f9b961bb40448098807b00f404c86dc807b17341f791a105c6017c01e8a508133221459486ad1ee101be047800500de1b744428b29152e3d8c0a140898996004e006856300260142030c6dd012e173402f83ee802700346e586ed011e0014009806f0dba22145948061157901be2e680c301360492030ca791ec6231a006c08f000a28f404c80610dda137c01f806f142626e452d8a81145a03245cd800d0ff62ad44488c2d16962764062812880df026403084df1b96023c002806f010a04a438280b90cb2173405a406f8132018426f86ed0a5a372c0478005017612745cb86510ca602e4093829109660a541da808903ea080c2e3809700de221205dc0c3016b1b744428b2901ad02b64428b29157a021e5a188c714e5018603080839df6023a030c09900c202dc42482911cf2372c07c809d02062af40438cd301050266265808f09a228f400280610dda372c55e802f952e14b45a18541114e229445580bb0f861fd43e7885b00361b1c01789ad149e281c0568a210a1235d46398e2f071e0e4c18f823b0ba1025e8dd86dc810f1504041cfdb114a1f3c000850080c3023c00286ed010a14b4039864b1b961e5409480970172065c32c85cd0bee1b74065888516522b745a1913a8087) (ReplayFast.packedGroup 6 0x6c2718049010201fc03e80a5099a013446f88ab115a216c3c880510e0200b2003c00100161bbc000800b00120174000804500d6009c020800700a617640a78661012e02640328081038601a44d2804c80d30004003804100a6009c0a780330002006c02e84cb00fe15042858bca808b000400580090002001c04b8065008a00cc017c015005e012a032c0d70065001e00384db0065001e02e801b000201040a7866100fe0464019805d00360004003806b00fe01040a7866109c60124266804d019a2dca003c0090002019c04b80df00ae00cc0008097000e1914005405d80120004034400d8d9e0502004c0010016002401b86f700190026000813f0011014600080cd00fe300c02440218036227c26240098002002c37b8033000205ac0138037029e0104005863d186a014c004807d010a0d54010883900990086000814f0016002403e803700da02040b580270996006c000807f09a2150478580488013000401b863d186a009c0a780410042013402880010c7a30d4029806d0102137c00480491c4201aa028c001003601342a8805302ae01fa010c00102d6009c01b80b309961344035807f0126008402440278002062c0054021800200dc0288081059201040e18387029e1a4c1af829f1aca1fdc3fa800b0cd619b45af88a70c7a32c461a806500a61fb42f0802080370174000c6c500021bdc00d40138026009a037cc87004d01b63c3802680c304b4013405f95a6009a02dc169004d015e05e802680ab203c013405181aa009a025c25b004d011e8ea802680874064013403f814e009a01ecf3b004d00ee62e8026806337a4013402f9992009a011cbe7004d00561708026802302e4013400f835e009a001c2e3004d00060018001001e004437780d88023003c00180150045003e0188003001e009c018800100060ae401b86c5005e027405b8d83004e134427180b71662052400880ad01a60f640728453077616fc0ef8077080900c60198027006200dc0b480d70006282c16689b0806300cc0138001002a000c15c83751d32052459880710112414c407809b00da07f402b805113261d7403040158066009c0b480888003000c00080230066009c0018001006200ac15c8037035e414c40790a7014614c405c803f00da025402f4001800200ca008c027017a015474940018022000c00780270022000400182b9016e2e7c26f808909a20a4c6c181b10d8a00bc05d80791d26005402183d901860a9401ac0770d0a085a00ac027007a0f6474940118066009c008800301b600da008c033006a005400184df002100d60198037002a000407380a8802b005407a8036802b000c018801500231b140084015806200d40288027006e429c6bb905312d6005403a8eff0066005400080dd008e041c08480d0806b009c40780368063009c0188036800300ec01a803b00060004362802f805e0b2c0b8401182e20b3404140018002004401b403b8002000c01d82b90046009c30181d511f6377a01dc033004e000400182b9199200dc19580bc801f1b1401782df01050006000800f006b00cc013800300562b440b4816e801f0004001800f00471b143a182db005d000600186c50002020c16f82cd005e003c0b84001804e1b14001800102e20b2c01780d5006d00065b386c5173e00cc013800f00b6158c0508d77006e000404780e307b220fc05387cf15f90056013913701d9000e362882700061b1400a807b0131000e36288270d8a2c7400a8bdb01ee1ad401a806f0bde00dc0018171011a03bc01188191959008e03785ef17b6228403785ef0dba032c2388361018a12dc40d854d0fa61edc389865f0ba22d0c037888d110a223c4488b8b16be208c56e87c70f22022c67d886103720f7c732802f037600ec3a1826d0046398c18e80e88077032c03984b50bde2c342d6838709aa020c01d80c11b320f2433b869b077e03a402580f08007009c01b86c501ee1ad401a806f0bde2f6c58e80150b5a0a64009802f093e000c3a18087185a09b42f7888516520d8423880c5168601943ee888d17162d7c1bf80228007009c5ed8003195a154436e888516521e3425287148007009c009802f00de2f6c00184010156229c5c58c2c81570d343898b430cbe031c0394003804e0b8459f812d107602fc0dc80ab1702000a07bc6c5002a01ee01b800d0035013e0278036806b1b1401b8015006a01ea07ac0270bfa0572078c12b049102d60138c870b4616a48128ba3096601b420e828b051a10dc05a40e5804e12cc2cf8af4816b045c6f0403d804e00a403382e101be02f402384b3016e00f40364011804e17dc0ae400d8bee02d40088191001903263778098816b441401340ad804e0bd405b829303623324749865907b20a9200ac123002902a6362801a802b0054362807917b6021c05488eb0d6902a63628bdb002a1d0c03c8037093e00cc06480e502e202b401780a9020a12d405a40ad804e00dc36280ac81cb009c07e80e5005d0326019860b07ae0322072c5df17b6021436e80870e862c744428b2908de231c05a40ad8f0e006a048c027035e0244829401580661b1403c80150d6a175c04c8bdb163a02b40b888a11a7102b601b86c517b6127c00a8099015a01e435a85d701ca039c06140e580e615044508710802b00cc01386c5006e03540178079002a))) (q (ReplayFast.packedGroup 4 0x1f43238023002617f402d83d3000a1a1c07580b10c460072001c0330002002c004801b0002000c003802b0dde01740048001002e00dc02d80490062008401380528043006c004800100a6000c035800700fa029403f803b0052142c010802c80770024000805d008217640018007014a053c057866117221c4a018c61307ae017a00bc001003600240018007002e00ae37b809e802f18b401b805b17de005c3778009000201740298049004f000c0358007014a01040a780af0cc21c4c4538e330033132c0264017800200dc316800f0b520ef401885cd17de014c003800300b600ac024807f0dde0024000805d0036001c03e816d092618d431b800300d60294020814f015e198438988a7115622b462d885b0f22105400b80f31aea099428c80188007000400586ef00660004001816b0dee002a001c01b00ba0004020814f0cc200dc003807d06420d54031801f115a1e4401384df00920114040800300760242022c0090002017403e80a50d61009e02e80010036053c0208661000e01f403188ab10b6007c013805300fe124c332818a804f000409f8026805b1bcc0b540278066136c019800900ba006c000807f0082053c3308037000e01f4052805509c60204099804904da05b416c802702323144190818f02d5009e004800100ba) (q (ReplayFast.packedGroup 3 0x38400c40078012006c000800300d6053c0b580c900fe062c2a08189128d000e00d8001001a006c0008009000e05ac001814f00fa0d54190818b000a020406484df009201144038b29118e0062001c0070066000c0048015006e001426f802f0996059402180cf0169001e004800102d6019c003800b00fa0174000801b00fe001c0298493029e062c28585410455002e004803701be00cc001803700ae01643238015000a012c1ec806f001600e40be803f00c2114c012400b8006016401a4007809e000a002c6ef0006000400d80370bfa011c0078cc50c8e001401e80110019001601980010006062c01b804701ea) (ReplayFast.packedGroup 0 0x7c37b86ef0002053c0b5800300d6001c0c580330002001404084df0092)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3596,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z990,Z4067,Z990,Z990⟩,Z1789,Z2679⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3832,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1269,Z4131,Z1269,Z1269⟩,(R u71 Z2003 71),Z2841⟩,⟨⟨Z574,Z3939,Z574,Z574⟩,Z1420,(R (R Z2302 u41 41) u61 61),Z3178⟩,⟨⟨Z787,Z4003,Z787,Z787⟩,Z1582,(R Z2458 u44 44),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3654,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1069 6),Z4083,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u108 Z1839 108),Z2698⟩,⟨⟨Z424,Z3880,Z424,Z424⟩,⟨(R (R Z1345 u25 25) u59 59),Z4147,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2063,Z2880⟩,⟨⟨(R u6 Z647 6),Z3955,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1485,Z2361,Z3246⟩,⟨⟨Z873,Z4019,Z873,Z873⟩,Z1628,Z2586,Z3382⟩⟩,⟨⟨⟨Z190,Z3719,Z190,Z190⟩,⟨(R u7 Z1122 7),Z4099,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1909 6),Z2783⟩,⟨⟨Z477,Z3907,Z477,Z477⟩,⟨Z1379,Z4163,Z1379,Z1379⟩,(R (R Z2195 u44 44) u59 59),Z2910⟩,⟨⟨(R u7 Z695 7),Z3971,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1523,Z2385,Z3278⟩,⟨⟨Z905,Z4035,Z905,Z905⟩,Z1696,Z2639,Z3433⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3775,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1168,Z4115,Z1168,Z1168⟩,(R u70 Z1951 70),Z2811⟩,⟨⟨Z522,Z3923,Z522,Z522⟩,Z1402,(R u108 Z2263 108),(R u108 Z3097 108)⟩,⟨⟨Z745,Z3987,Z745,Z745⟩,Z1549,Z2415,Z3302⟩,⟨⟨Z950,Z4051,Z950,Z950⟩,Z1748,Z2657,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,Z4071,Z1000,Z1000⟩,Z1806,Z2684⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3860,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1307,(R Z4135 u53 53),Z1307,Z1307⟩,Z2016,Z2849⟩,⟨⟨Z599,Z3943,Z599,Z599⟩,Z1426,Z2331,(R u125 Z3193 125)⟩,⟨⟨(R u1 Z795 1),Z4007,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1595,(R u108 Z2466 108),Z3331⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,⟨(R u70 Z1089 70),Z4087,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1863,(R u125 Z2735 125)⟩,⟨⟨Z446,Z3884,Z446,Z446⟩,⟨Z1353,Z4151,Z1353,Z1353⟩,(R (R Z2139 u41 41) u44 44),Z2885⟩,⟨⟨(R u70 Z667 70),Z3959,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1496,Z2368,Z3266⟩,⟨⟨Z880,Z4023,Z880,Z880⟩,Z1637,(R (R Z2592 u113 113) u122 122),Z3388⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3735,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u71 Z1139 71),Z4103,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1921 6),Z2787⟩,⟨⟨Z484,Z3911,Z484,Z484⟩,⟨Z1383,Z4167,Z1383,Z1383⟩,(R (R Z2222 u105 105) u123 123),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u7 Z706 7),Z3975,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1531,Z2389,Z3282⟩,⟨⟨Z921,Z4039,Z921,Z921⟩,Z1718,(R Z2645 u123 123),Z3439⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3791,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1176,Z4119,Z1176,Z1176⟩,(R u7 Z1973 7),Z2815⟩,⟨⟨Z533,Z3927,Z533,Z533⟩,Z1406,(R u108 Z2268 108),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z752,Z3991,Z752,Z752⟩,Z1555,Z2421,Z3306⟩,⟨⟨Z973,Z4055,Z973,Z973⟩,Z1754,Z2661,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z4075,Z1004,Z1004⟩,(R Z1823 u44 44),Z2688⟩,⟨⟨(R u1 Z373 1),Z3864,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4139,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2025,Z2858⟩,⟨⟨Z612,Z3947,Z612,Z612⟩,(R (R Z1451 u25 25) u61 61),Z2340,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u65 Z824 65),Z4011,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1611,(R u108 Z2478 108),Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1099 70),Z4091,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1880,Z2765⟩,⟨⟨Z454,Z3897,Z454,Z454⟩,⟨(R (R Z1371 u89 89) u123 123),Z4155,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2161,Z2892⟩,⟨⟨(R u70 Z674 70),Z3963,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1510,Z2374,Z3270⟩,⟨⟨Z889,(R Z4027 u53 53),Z889,Z889⟩,(R u1 Z1647 1),(R (R Z2615 u49 49) u59 59),Z3412⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3756,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1148 71),Z4107,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1938 70),Z2793⟩,⟨⟨Z500,Z3915,Z500,Z500⟩,Z1387,(R u108 Z2253 108),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u71 Z720 71),Z3979,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1536,Z2394,Z3294⟩,⟨⟨Z929,(R Z4043 u53 53),Z929,Z929⟩,Z1725,Z2649,Z3470⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3823,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1194,Z4123,Z1194,Z1194⟩,(R u7 Z1978 7),(R Z2832 u53 53)⟩,⟨⟨(R Z552 u44 44),Z3931,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1411,(R u108 Z2274 108),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z761,Z3995,Z761,Z761⟩,Z1565,Z2430,Z3310⟩,⟨⟨Z977,Z4059,Z977,Z977⟩,Z1772,Z2665,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3641,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1053 u69 69),Z4079,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u108 Z1830 108),Z2693⟩,⟨⟨(R u65 Z399 65),Z3875,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1322,Z4143,Z1322,Z1322⟩,Z2051,Z2867⟩,⟨⟨(R Z627 u69 69),Z3951,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1481,Z2345,(R Z3236 u59 59)⟩,⟨⟨Z849,Z4015,Z849,Z849⟩,Z1619,Z2560,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,Z4095,Z1110,Z1110⟩,Z1890,(R Z2776 u53 53)⟩,⟨⟨Z466,Z3903,Z466,Z466⟩,⟨Z1375,(R Z4159 u53 53),Z1375,Z1375⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2906⟩,⟨⟨Z682,Z3967,Z682,Z682⟩,Z1518,Z2379,Z3274⟩,⟨⟨Z898,Z4031,Z898,Z898⟩,(R u65 Z1679 65),(R (R Z2620 u49 49) u59 59),Z3422⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3761,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1155 71),Z4111,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1946 70),Z2800⟩,⟨⟨Z512,Z3919,Z512,Z512⟩,Z1392,(R u108 Z2259 108),Z3052⟩,⟨⟨(R u71 Z730 71),Z3983,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1540,Z2401,Z3298⟩,⟨⟨Z939,Z4047,Z939,Z939⟩,Z1736,Z2653,Z3500⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3828,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1207,(R Z4127 u53 53),Z1207,Z1207⟩,(R u71 Z1994 71),Z2837⟩,⟨⟨(R u108 Z563 108),Z3935,(R u108 Z563 108),(R u108 Z563 108)⟩,Z1415,Z2285,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z769,Z3999,Z769,Z769⟩,Z1573,Z2435,Z3315⟩,⟨⟨Z981,Z4063,Z981,Z981⟩,Z1780,Z2675,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z4068,Z992,Z992⟩,Z1794,Z2680⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3854,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u58 Z1289 58),Z4132,(R u58 Z1289 58),(R u58 Z1289 58)⟩,(R u71 Z2004 71),Z2843⟩,⟨⟨Z580,Z3940,Z580,Z580⟩,Z1421,(R Z2324 u105 105),(R Z3182 u61 61)⟩,⟨⟨Z789,Z4004,Z789,Z789⟩,Z1583,Z2459,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3656,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1073 6),Z4084,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u108 Z1842 108),(R u125 Z2728 125)⟩,⟨⟨Z425,Z3881,Z425,Z425⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4148 u53 53),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2117,Z2881⟩,⟨⟨(R u6 Z648 6),Z3956,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1486,Z2362,(R Z3262 u123 123)⟩,⟨⟨Z875,Z4020,Z875,Z875⟩,Z1634,(R (R Z2588 u113 113) u122 122),Z3384⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3721,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1127 7),Z4100,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1912 6),Z2784⟩,⟨⟨Z478,Z3908,Z478,Z478⟩,⟨Z1380,Z4164,Z1380,Z1380⟩,(R (R Z2196 u41 41) u59 59),Z2911⟩,⟨⟨(R u7 Z700 7),Z3972,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1525,Z2386,Z3279⟩,⟨⟨Z907,Z4036,Z907,Z907⟩,Z1704,(R (R Z2641 u113 113) u123 123),Z3434⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3784,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1170,Z4116,Z1170,Z1170⟩,Z1952,Z2812⟩,⟨⟨Z525,Z3924,Z525,Z525⟩,Z1403,(R u108 Z2264 108),(R u108 Z3098 108)⟩,⟨⟨Z746,Z3988,Z746,Z746⟩,Z1550,Z2416,Z3303⟩,⟨⟨Z951,Z4052,Z951,Z951⟩,Z1749,Z2658,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,(R Z4072 u53 53),Z1001,Z1001⟩,(R Z1820 u44 44),Z2685⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3861,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1309,Z4136,Z1309,Z1309⟩,Z2019,Z2855⟩,⟨⟨(R Z602 u5 5),Z3944,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1427,Z2332,Z3199⟩,⟨⟨(R u1 Z798 1),Z4008,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1604,(R u108 Z2472 108),Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3663,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1091 70),Z4088,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1875 u5 5) u53 53),(R Z2749 u113 113)⟩,⟨⟨Z447,Z3885,Z447,Z447⟩,⟨Z1356,Z4152,Z1356,Z1356⟩,(R u108 Z2154 108),Z2887⟩,⟨⟨(R u70 Z668 70),Z3960,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1497,Z2369,Z3267⟩,⟨⟨Z882,Z4024,Z882,Z882⟩,Z1638,(R Z2593 u122 122),Z3390⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3737,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1142 71),Z4104,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1923 6),Z2790⟩,⟨⟨Z490,Z3912,Z490,Z490⟩,Z1384,(R u108 Z2250 108),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z709,Z3976,Z709,Z709⟩,Z1533,Z2390,Z3283⟩,⟨⟨Z924,Z4040,Z924,Z924⟩,Z1720,(R (R Z2646 u113 113) u123 123),Z3441⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3792,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1178,Z4120,Z1178,Z1178⟩,(R u7 Z1974 7),Z2823⟩,⟨⟨Z548,Z3928,Z548,Z548⟩,Z1408,(R u108 Z2269 108),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z755,Z3992,Z755,Z755⟩,Z1558,Z2425,Z3307⟩,⟨⟨Z974,Z4056,Z974,Z974⟩,Z1757,Z2662,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1006,Z4076,Z1006,Z1006⟩,(R Z1824 u44 44),Z2689⟩,⟨⟨(R u1 Z379 1),Z3866,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4140,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2028,Z2859⟩,⟨⟨Z613,Z3948,Z613,Z613⟩,(R (R Z1454 u25 25) u61 61),Z2341,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4012,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1612,(R u108 Z2479 108),Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3696,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1100 70),Z4092,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1881,Z2766⟩,⟨⟨Z457,Z3900,Z457,Z457⟩,⟨(R (R Z1372 u89 89) u123 123),Z4156,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R (R Z2168 u105 105) u122 122),Z2894⟩,⟨⟨(R u70 Z676 70),Z3964,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,Z2376,Z3271⟩,⟨⟨Z892,Z4028,Z892,Z892⟩,(R u1 Z1653 1),(R (R Z2616 u49 49) u59 59),Z3413⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3758,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1150 71),(R Z4108 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1940 70),Z2794⟩,⟨⟨Z503,Z3916,Z503,Z503⟩,Z1388,(R u108 Z2255 108),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u71 Z723 71),Z3980,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1537,Z2395,Z3295⟩,⟨⟨Z931,Z4044,Z931,Z931⟩,Z1727,Z2650,Z3472⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3824,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1198,Z4124,Z1198,Z1198⟩,(R u71 Z1988 71),Z2833⟩,⟨⟨(R Z553 u44 44),Z3932,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1412,(R u108 Z2275 108),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z763,Z3996,Z763,Z763⟩,Z1566,Z2431,Z3311⟩,⟨⟨Z978,Z4060,Z978,Z978⟩,Z1773,Z2666,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3651,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1054 u69 69),Z4080,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1831,Z2694⟩,⟨⟨(R u65 Z405 65),Z3876,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1330,Z4144,Z1330,Z1330⟩,Z2059,Z2869⟩,⟨⟨(R Z628 u69 69),Z3952,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1482,Z2354,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z858,Z4016,Z858,Z858⟩,Z1622,(R Z2564 u49 49),Z3376⟩⟩,⟨⟨⟨Z161,Z3712,Z161,Z161⟩,⟨(R u7 Z1116 7),Z4096,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1900 u69 69),(R Z2778 u53 53)⟩,⟨⟨Z468,Z3904,Z468,Z468⟩,⟨Z1376,(R Z4160 u53 53),Z1376,Z1376⟩,(R (R Z2192 u41 41) u44 44),Z2907⟩,⟨⟨Z686,Z3968,Z686,Z686⟩,Z1519,Z2380,Z3275⟩,⟨⟨Z900,Z4032,Z900,Z900⟩,(R (R Z1687 u105 105) u113 113),Z2626,Z3424⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3762,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1156 71),Z4112,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1947 70),Z2801⟩,⟨⟨Z513,Z3920,Z513,Z513⟩,Z1393,(R u108 Z2260 108),(R u58 Z3065 58)⟩,⟨⟨(R u71 Z732 71),Z3984,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1541,Z2412,Z3299⟩,⟨⟨Z942,Z4048,Z942,Z942⟩,Z1741,Z2654,Z3501⟩⟩,⟨⟨⟨Z315,Z3829,Z315,Z315⟩,⟨Z1210,Z4128,Z1210,Z1210⟩,(R u71 Z1997 71),Z2838⟩,⟨⟨(R u108 Z566 108),Z3936,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1416,Z2291,(R u125 Z3155 125)⟩,⟨⟨Z775,Z4000,Z775,Z775⟩,Z1578,Z2444,Z3317⟩,⟨⟨Z982,Z4064,Z982,Z982⟩,Z1783,Z2676,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,Z4069,Z998,Z998⟩,Z1797,Z2681⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3858,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1290 u25 25),Z4133,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z2005,Z2844⟩,⟨⟨Z590,Z3941,Z590,Z590⟩,Z1422,Z2329,(R u125 Z3186 125)⟩,⟨⟨Z791,(R Z4005 u53 53),Z791,Z791⟩,Z1584,(R Z2460 u44 44),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3658,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1074 6),(R Z4085 u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1848,Z2730⟩,⟨⟨Z434,Z3882,Z434,Z434⟩,⟨(R Z1347 u59 59),Z4149,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2135,Z2883⟩,⟨⟨(R u6 Z651 6),Z3957,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,Z2366,Z3264⟩,⟨⟨Z876,Z4021,Z876,Z876⟩,Z1635,(R (R Z2589 u113 113) u122 122),Z3385⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3722,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1129 7),Z4101,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1915 6),Z2785⟩,⟨⟨Z480,Z3909,Z480,Z480⟩,⟨Z1381,Z4165,Z1381,Z1381⟩,(R u108 Z2201 108),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u7 Z703 7),Z3973,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1526,Z2387,Z3280⟩,⟨⟨Z913,Z4037,Z913,Z913⟩,Z1705,(R (R Z2642 u113 113) u123 123),Z3436⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3787,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1172,Z4117,Z1172,Z1172⟩,(R u7 Z1962 7),Z2813⟩,⟨⟨Z526,Z3925,Z526,Z526⟩,Z1404,(R u108 Z2265 108),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z749,Z3989,Z749,Z749⟩,Z1552,Z2418,Z3304⟩,⟨⟨Z957,Z4053,Z957,Z957⟩,Z1751,Z2659,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,Z4073,Z1002,Z1002⟩,(R Z1821 u44 44),Z2686⟩,⟨⟨Z368,Z3862,Z368,Z368⟩,⟨Z1312,Z4137,Z1312,Z1312⟩,Z2022,Z2856⟩,⟨⟨Z607,Z3945,Z607,Z607⟩,Z1428,Z2333,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z804 1),Z4009,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1609,(R u108 Z2473 108),Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1095 70),Z4089,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1876 u5 5) u53 53),Z2753⟩,⟨⟨Z450,Z3886,Z450,Z450⟩,⟨Z1365,(R Z4153 u53 53),Z1365,Z1365⟩,(R u108 Z2156 108),Z2888⟩,⟨⟨(R u70 Z670 70),Z3961,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1508,Z2371,Z3268⟩,⟨⟨Z884,Z4025,Z884,Z884⟩,Z1639,Z2594,Z3403⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3739,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1144 71),Z4105,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1924 6),Z2791⟩,⟨⟨Z493,Z3913,Z493,Z493⟩,Z1385,(R u108 Z2251 108),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u71 Z714 71),Z3977,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,Z2392,Z3284⟩,⟨⟨Z926,Z4041,Z926,Z926⟩,Z1722,Z2647,Z3443⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3816,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1181,Z4121,Z1181,Z1181⟩,(R u7 Z1976 7),Z2824⟩,⟨⟨(R Z550 u44 44),(R Z3929 u53 53),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1409,(R u108 Z2270 108),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z758,Z3993,Z758,Z758⟩,Z1561,Z2427,Z3308⟩,⟨⟨Z975,Z4057,Z975,Z975⟩,Z1760,Z2663,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3632,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1035,Z4077,Z1035,Z1035⟩,(R Z1825 u44 44),Z2690⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3868,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4141,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2035,Z2861⟩,⟨⟨Z618,Z3949,Z618,Z618⟩,(R u125 Z1458 125),Z2342,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4013,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1613,Z2485,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3707,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1102 70),Z4093,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1883,Z2767⟩,⟨⟨Z459,Z3901,Z459,Z459⟩,⟨(R Z1373 u123 123),Z4157,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2170,Z2898⟩,⟨⟨(R u70 Z677 70),Z3965,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,Z2377,Z3272⟩,⟨⟨Z894,Z4029,Z894,Z894⟩,(R u65 Z1670 65),(R (R Z2618 u49 49) u59 59),Z3415⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3759,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1152 71),Z4109,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1941 70),Z2796⟩,⟨⟨Z506,Z3917,Z506,Z506⟩,Z1389,(R u108 Z2256 108),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u71 Z726 71),Z3981,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1538,Z2398,Z3296⟩,⟨⟨Z933,Z4045,Z933,Z933⟩,Z1731,Z2651,Z3489⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3825,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1202,Z4125,Z1202,Z1202⟩,(R u71 Z1991 71),Z2835⟩,⟨⟨(R u108 Z557 108),Z3933,(R u108 Z557 108),(R u108 Z557 108)⟩,Z1413,Z2276,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z766,Z3997,Z766,Z766⟩,Z1567,Z2433,Z3313⟩,⟨⟨Z979,Z4061,Z979,Z979⟩,Z1775,Z2667,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3652,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1057,Z4081,Z1057,Z1057⟩,(R u108 Z1833 108),Z2696⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3878,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1339,Z4145,Z1339,Z1339⟩,Z2061,Z2875⟩,⟨⟨Z633,Z3953,Z633,Z633⟩,Z1483,Z2359,(R u125 Z3239 125)⟩,⟨⟨Z860,Z4017,Z860,Z860⟩,Z1624,Z2580,Z3378⟩⟩,⟨⟨⟨Z188,Z3716,Z188,Z188⟩,⟨(R u7 Z1118 7),(R Z4097 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1901 u69 69),Z2780⟩,⟨⟨Z469,Z3905,Z469,Z469⟩,⟨Z1377,(R Z4161 u53 53),Z1377,Z1377⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2908⟩,⟨⟨(R u7 Z691 7),(R Z3969 u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1520,Z2382,Z3276⟩,⟨⟨Z902,Z4033,Z902,Z902⟩,Z1693,Z2627,Z3427⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3763,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1163,Z4113,Z1163,Z1163⟩,(R u70 Z1949 70),Z2803⟩,⟨⟨Z516,Z3921,Z516,Z516⟩,Z1394,(R u108 Z2261 108),(R (R Z3077 u44 44) u59 59)⟩,⟨⟨Z735,Z3985,Z735,Z735⟩,Z1544,Z2413,Z3300⟩,⟨⟨Z945,Z4049,Z945,Z945⟩,Z1742,Z2655,Z3505⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3830,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1212,Z4129,Z1212,Z1212⟩,(R u71 Z2000 71),Z2839⟩,⟨⟨(R u108 Z568 108),Z3937,(R u108 Z568 108),(R u108 Z568 108)⟩,Z1417,(R (R Z2297 u41 41) u61 61),Z3158⟩,⟨⟨Z781,Z4001,Z781,Z781⟩,Z1579,Z2455,Z3318⟩,⟨⟨Z984,Z4065,Z984,Z984⟩,Z1784,Z2677,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z4070,Z999,Z999⟩,Z1799,Z2682⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3859,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1306,Z4134,Z1306,Z1306⟩,Z2011,Z2845⟩,⟨⟨Z596,Z3942,Z596,Z596⟩,Z1423,Z2330,(R u125 Z3188 125)⟩,⟨⟨Z792,(R Z4006 u53 53),Z792,Z792⟩,Z1587,(R Z2461 u44 44),Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3660,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1077 6),Z4086,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,(R u125 Z2734 125)⟩,⟨⟨Z437,Z3883,Z437,Z437⟩,⟨(R (R Z1348 u25 25) u59 59),Z4150,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u58 Z2137 58),Z2884⟩,⟨⟨(R u70 Z664 70),Z3958,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1494,Z2367,Z3265⟩,⟨⟨Z878,Z4022,Z878,Z878⟩,Z1636,(R (R Z2591 u113 113) u122 122),Z3386⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3724,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1130 7),Z4102,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1920 6),Z2786⟩,⟨⟨Z481,Z3910,Z481,Z481⟩,⟨Z1382,Z4166,Z1382,Z1382⟩,(R u108 Z2205 108),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u7 Z704 7),Z3974,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1528,Z2388,Z3281⟩,⟨⟨Z916,Z4038,Z916,Z916⟩,Z1707,(R (R Z2644 u113 113) u123 123),Z3437⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3789,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1174,(R Z4118 u53 53),Z1174,Z1174⟩,(R u7 Z1971 7),Z2814⟩,⟨⟨Z527,Z3926,Z527,Z527⟩,Z1405,(R u108 Z2266 108),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z751,Z3990,Z751,Z751⟩,Z1553,Z2419,Z3305⟩,⟨⟨Z961,Z4054,Z961,Z961⟩,Z1752,Z2660,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z4074,Z1003,Z1003⟩,Z1822,Z2687⟩,⟨⟨(R u1 Z370 1),Z3863,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4138,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2023,Z2857⟩,⟨⟨Z609,Z3946,Z609,Z609⟩,(R (R Z1450 u25 25) u61 61),Z2335,Z3211⟩,⟨⟨(R u65 Z821 65),Z4010,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1610,(R u108 Z2474 108),Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1097 70),Z4090,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1879,Z2764⟩,⟨⟨Z453,Z3896,Z453,Z453⟩,⟨(R (R Z1370 u89 89) u123 123),Z4154,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u108 Z2158 108),Z2889⟩,⟨⟨(R u70 Z673 70),Z3962,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1509,Z2372,Z3269⟩,⟨⟨Z886,Z4026,Z886,Z886⟩,(R u1 Z1644 1),Z2613,Z3405⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3746,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1146 71),Z4106,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1935 70),Z2792⟩,⟨⟨Z495,Z3914,Z495,Z495⟩,Z1386,(R u108 Z2252 108),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u71 Z717 71),Z3978,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1535,Z2393,Z3291⟩,⟨⟨Z928,Z4042,Z928,Z928⟩,Z1724,Z2648,Z3460⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3817,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1187,Z4122,Z1187,Z1187⟩,(R u7 Z1977 7),(R Z2830 u53 53)⟩,⟨⟨(R Z551 u44 44),(R Z3930 u53 53),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1410,(R u108 Z2271 108),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z760,Z3994,Z760,Z760⟩,Z1563,Z2429,Z3309⟩,⟨⟨Z976,(R Z4058 u53 53),Z976,Z976⟩,Z1763,Z2664,Z3564⟩⟩⟩,⟨⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨(R Z1051 u69 69),Z4078,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u108 Z1827 108),Z2691⟩,⟨⟨(R u65 Z396 65),Z3874,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1321 u122 122),(R Z4142 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2045,Z2863⟩,⟨⟨Z619,Z3950,Z619,Z619⟩,(R Z1475 u89 89),Z2343,(R Z3235 u61 61)⟩,⟨⟨Z845,Z4014,Z845,Z845⟩,Z1617,Z2541,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1103 70),Z4094,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1884,Z2768⟩,⟨⟨Z463,Z3902,Z463,Z463⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4158 u53 53),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2188,Z2902⟩,⟨⟨(R u70 Z679 70),Z3966,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1514,Z2378,Z3273⟩,⟨⟨Z896,Z4030,Z896,Z896⟩,(R u65 Z1673 65),(R Z2619 u59 59),Z3417⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3760,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1153 71),Z4110,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),Z2797⟩,⟨⟨Z510,Z3918,Z510,Z510⟩,Z1390,(R u108 Z2257 108),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u71 Z729 71),Z3982,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1539,Z2399,Z3297⟩,⟨⟨Z937,Z4046,Z937,Z937⟩,Z1733,Z2652,Z3491⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3826,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1204,Z4126,Z1204,Z1204⟩,(R u71 Z1993 71),Z2836⟩,⟨⟨(R u108 Z560 108),Z3934,(R u108 Z560 108),(R u108 Z560 108)⟩,Z1414,Z2278,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z768,Z3998,Z768,Z768⟩,Z1572,Z2434,Z3314⟩,⟨⟨Z980,Z4062,Z980,Z980⟩,Z1778,Z2674,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3653,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1067 6),Z4082,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u108 Z1836 108),Z2697⟩,⟨⟨Z421,Z3879,Z421,Z421⟩,⟨(R (R Z1344 u25 25) u59 59),Z4146,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2062,Z2878⟩,⟨⟨(R u6 Z635 6),Z3954,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1484,Z2360,(R u125 Z3241 125)⟩,⟨⟨Z870,Z4018,Z870,Z870⟩,Z1627,Z2583,Z3380⟩⟩,⟨⟨⟨Z189,Z3718,Z189,Z189⟩,⟨(R u7 Z1120 7),Z4098,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1905,Z2782⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,⟨Z1378,Z4162,Z1378,Z1378⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2909⟩,⟨⟨(R u7 Z694 7),(R Z3970 u53 53),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1522,Z2383,Z3277⟩,⟨⟨Z903,Z4034,Z903,Z903⟩,Z1695,Z2630,Z3432⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3764,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1167,Z4114,Z1167,Z1167⟩,(R u70 Z1950 70),Z2806⟩,⟨⟨Z519,Z3922,Z519,Z519⟩,Z1395,(R u108 Z2262 108),(R u108 Z3095 108)⟩,⟨⟨Z739,Z3986,Z739,Z739⟩,Z1547,Z2414,Z3301⟩,⟨⟨Z947,Z4050,Z947,Z947⟩,Z1746,Z2656,Z3508⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3831,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1213,Z4130,Z1213,Z1213⟩,(R u71 Z2002 71),Z2840⟩,⟨⟨(R u108 Z569 108),Z3938,(R u108 Z569 108),(R u108 Z569 108)⟩,Z1419,(R (R Z2299 u41 41) u61 61),(R u58 Z3176 58)⟩,⟨⟨Z786,Z4002,Z786,Z786⟩,Z1581,(R Z2456 u44 44),Z3319⟩,⟨⟨Z988,Z4066,Z988,Z988⟩,Z1786,Z2678,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
