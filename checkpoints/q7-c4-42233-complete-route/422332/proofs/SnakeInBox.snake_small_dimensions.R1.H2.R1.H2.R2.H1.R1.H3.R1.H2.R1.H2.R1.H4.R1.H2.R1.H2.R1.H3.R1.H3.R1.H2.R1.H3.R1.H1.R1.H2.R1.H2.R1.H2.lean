import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s1529854 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001415) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 778319) (lf 2089175)) (node (node (lf 663569) (lf 109962437656616) (lf 663569) (lf 663569)) (lf 66524816023607) (lf 14564384921) (lf 70926621089889)) (node (node (lf 50029859676187) (lf 138552827412566) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472861) (lf 123710025195679) (lf 3178789)) (node (lf 123708011454617) (lf 13356277955) (lf 16712016103) (lf 3539313))) (node (node (node (lf 1613957) (lf 10200743953) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 123709085573321) (lf 17249018041)) (node (node (lf 99516071190675) (lf 126455917625396) (lf 99516071190675) (lf 99516071190675)) (lf 101717107974297) (lf 6376104027) (lf 141304224686273)) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (lf 69823350956063) (lf 106390194929471084095471648) (lf 3440955)) (node (lf 11611185315) (lf 56630687899719) (lf 9150666052579047833768) (lf 3408255))) (node (node (node (lf 237585) (lf 14630469649) (lf 237585) (lf 237585)) (lf 132503030833321) (lf 14497120404) (lf 139104060407996)) (node (node (lf 47830836371475) (lf 105565599039546) (lf 47830836371475) (lf 47830836371475)) (lf 9150449853405433594024) (lf 15101305051) (lf 3482023)) (node (lf 8117414157133615939732) (lf 140200551866527) (lf 9445746397715736690848) (lf 3178833)) (node (lf 100616656707747) (lf 99135754527523827993837576) (lf 1144045712428351662) (lf 12885991488))) (node (node (node (lf 385055) (lf 100065759117336) (lf 385055) (lf 385055)) (lf 1396149973103861798) (lf 14967038151) (lf 70927023841401)) (node (node (lf 84628054144109948558278664) (lf 136352327729216) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35738221977645) (lf 53332690034775) (lf 3358995)) (node (lf 12819095703) (lf 141300197744829) (lf 196819494158374) (lf 3490145)) (node (lf 128105521160359) (lf 745539) (lf 141303419314353) (lf 1187847)))) (node (node (node (node (lf 1204359) (lf 15033171975) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 16040730831) (lf 1761463)) (node (node (lf 1712273) (lf 126455112319016) (lf 1712273) (lf 1712273)) (lf 35737953542185) (lf 15101272265) (lf 141304359002361)) (node (node (lf 10404368998033204142098) (lf 131956025983066) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9298023808194401697964) (lf 140202699612375) (lf 3457321)) (node (lf 1335331) (lf 13490495683) (lf 132506789404873) (lf 3424633))) (node (node (node (lf 581639) (lf 12080021521) (lf 581639) (lf 581639)) (lf 62125695688745) (lf 132506252353741) (lf 141303956185305)) (node (node (lf 99516339658901) (lf 139650057355316) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297241) (lf 122610379350171) (lf 141303956119745)) (node (node (lf 6241394717) (lf 138555109113976) (lf 6241394717) (lf 6241394717)) (lf 69823216705583) (lf 141302345490653) (lf 3408193)) (node (lf 12148088997) (lf 118210990497987) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 9887797121271134814212) (lf 15435874321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8855301943827497320592) (lf 52232775721031) (lf 210015311880286)) (node (node (lf 87421443301523) (lf 123157785346106) (lf 87421443301523) (lf 87421443301523)) (lf 1414164371881811994) (lf 14832853149) (lf 3178761)) (node (lf 4228128799) (lf 9371810785588751483038) (lf 15637979301) (lf 3408215)) (node (lf 127005338427555) (lf 128107668906183) (lf 1657395039200673840) (lf 14362386518))) (node (node (node (lf 1695889) (lf 117657945423896) (lf 1695889) (lf 1695889)) (lf 1396149973036613654) (lf 66526963769431) (lf 70927023808625)) (node (node (lf 84628054252200188107194376) (lf 119860189937736) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115557187757) (lf 53332690001951) (lf 3195157)) (node (lf 53330676293663) (lf 141300197728441) (lf 1908841) (lf 3408231)) (node (lf 8560118005452542083208) (lf 5436448837) (lf 8892402629997261095088) (lf 10201653272)))) (node (node (node (node (lf 873787397950718084) (lf 16107044871) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 62128917192783) (lf 8658034777)) (node (node (lf 1234000593027235859) (lf 139649252048936) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 66524279119913) (lf 14564270233) (lf 141304358969585)) (node (node (lf 120407060603027) (lf 126458870415456) (lf 120407060603027) (lf 120407060603027)) (lf 1564735) (lf 9371954918371161129118) (lf 3211569)) (node (lf 11141415075) (lf 13758963909) (lf 16175145129) (lf 3539321))) (node (node (node (lf 1630343) (lf 12482723857) (lf 1630343) (lf 1630343)) (lf 62126769446957) (lf 8855446076609906966672) (lf 8389369917)) (node (node (lf 6641530511650192507012) (lf 117659958689846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973658265) (lf 122060556427418) (lf 9482770504547611443392)) (node (lf 12684861595) (lf 106115691405487) (lf 123710025179297) (lf 3547567)) (node (lf 30239321546787) (lf 8486430125394151096454) (lf 1135039063399170220) (lf 1187973))) (node (node (node (lf 1286277) (lf 16643981329) (lf 1286277) (lf 1286277)) (lf 101716973625493) (lf 1540282755513507862) (lf 1720445434923302974)) (node (node (lf 6715326495144419672198) (lf 138550948364346) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104466222637210) (lf 16980386013) (lf 3244301)) (node (lf 6375858207) (lf 35738356162593) (lf 15570862244) (lf 3539287)) (node (lf 8486322024707295297670) (lf 8560226109437932765320) (lf 132507192107241) (lf 15435874309))) (node (node (node (lf 1433759) (lf 131951596797976) (lf 1433759) (lf 1433759)) (lf 855785096552431766) (lf 66526426882073) (lf 70927023743041)) (node (node (lf 119309428007061) (lf 136352864600136) (lf 119309428007061) (lf 119309428007061)) (lf 103916399665309) (lf 69825364451415) (lf 3424537)) (node (lf 53330676293657) (lf 9445602264933595545760) (lf 66527500755017) (lf 3539303)) (node (lf 483373) (lf 15906513101) (lf 1024121) (lf 12080701492)))) (node (node (node (node (lf 303109) (lf 16912449543) (lf 303109) (lf 303109)) (lf 12819243183) (lf 62128917192777) (lf 8120901689)) (node (node (lf 84672462880915) (lf 109963242962996) (lf 84672462880915) (lf 84672462880915)) (lf 66524816023577) (lf 136904298930329) (lf 141304224751857)) (node (node (lf 120409073901723) (lf 139653010145376) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956091) (lf 53332555735073) (lf 3473719)) (node (lf 95119098552483) (lf 47833655337027) (lf 136905372803273) (lf 3391869))) (node (node (node (lf 110512261243017) (lf 13422362641) (lf 110512261243017) (lf 110512261243017)) (lf 91882494649641645491191824) (lf 14564237461) (lf 141304224522429)) (node (node (lf 47830433718291) (lf 131953610063926) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184553) (lf 53332555817037) (lf 3219847)) (node (lf 14832378013) (lf 140200686117039) (lf 9445746397716005191888) (lf 3490121)) (node (lf 56628540153895) (lf 57729796874311) (lf 140203907735759) (lf 12080685108))) (node (node (node (lf 918828892453732484) (lf 17046683665) (lf 918828892453732484) (lf 918828892453732484)) (lf 101167217803412) (lf 14967054551) (lf 17114718431)) (node (node (lf 1253401) (lf 119859653066816) (lf 1253401) (lf 1253401)) (lf 35738222026805) (lf 16980353229) (lf 3211535)) (node (lf 14966595743) (lf 96718788228421268288241696) (lf 196819561537606) (lf 3375457)) (node (lf 89464347826477860678582308) (lf 6107537475) (lf 141303419347177) (lf 16644087928))) (node (node (node (lf 1187857) (lf 98967321215016) (lf 1187857) (lf 1187857)) (lf 31339772813337) (lf 66526426767385) (lf 70926889590849)) (node (node (lf 7969822186296669536392) (lf 123159664394326) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115557138605) (lf 69825364418591) (lf 3244315)) (node (lf 106113677910169) (lf 1597507) (lf 66528037642281) (lf 3441009)) (node (lf 1417261) (lf 1062970472298815684) (lf 2040039) (lf 12885426183))))) (node (node (node (node (node (lf 1204357) (lf 14362402902) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 6375989319) (lf 2089143)) (node (node (lf 1187977) (lf 117659019165736) (lf 1187977) (lf 1187977)) (lf 31339772715033) (lf 123709622509769) (lf 70926621089857)) (node (node (lf 50031738724379) (lf 139652339056726) (lf 50031738724379) (lf 50031738724379)) (lf 139100905971885) (lf 140202833862871) (lf 3195173)) (node (lf 7084274890716363292816) (lf 13289160899) (lf 15638257865) (lf 3252619))) (node (node (node (lf 73735) (lf 10201735192) (lf 73735) (lf 73735)) (lf 1071961176731410598) (lf 132506252353743) (lf 16712016089)) (node (node (lf 10268876947) (lf 131953475846196) (lf 10268876947) (lf 10268876947)) (lf 136901614297269) (lf 6241869851) (lf 141304224555201)) (node (node (lf 2214830107) (lf 136355548954736) (lf 2214830107) (lf 2214830107)) (lf 34638576148527) (lf 106390194929471083827036192) (lf 3522875)) (node (lf 12148056227) (lf 56630687883331) (lf 16980517101) (lf 3441023))) (node (node (node (lf 368657) (lf 14630920282) (lf 368657) (lf 368657)) (lf 132504104607917) (lf 14765555860) (lf 1153060608667254972)) (node (node (lf 47832446984211) (lf 109963645616186) (lf 47832446984211) (lf 47832446984211)) (lf 9150449853405433495704) (lf 139103322218715) (lf 3514795)) (node (lf 1302559) (lf 7084410014100092207262) (lf 9445746396616225063072) (lf 3211601)) (node (lf 127004935774371) (lf 99135754527527676485877768) (lf 1974385) (lf 13422362629))) (node (node (node (lf 9961593105864873607174) (lf 102264782405656) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1396149973103861782) (lf 999917878962077846) (lf 70927023841393)) (node (node (lf 84628054252200188107210772) (lf 138551351017536) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738221977629) (lf 69825498701915) (lf 3391763)) (node (lf 14966579351) (lf 106115691389105) (lf 15638257863) (lf 3514795)) (node (lf 128105521225897) (lf 1486237360290627650) (lf 132506789224625) (lf 1105937)))) (node (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 14966972615) (lf 1144050660230742198)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (lf 35737953542169) (lf 16711950553) (lf 141304359002353)) (node (node (lf 87421711769747) (lf 136354072559706) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808194401697948) (lf 140202699612367) (lf 3522857)) (node (lf 2617548835) (lf 13758931139) (lf 136904835915977) (lf 3449251))) (node (node (node (lf 1122439) (lf 12080783412) (lf 1122439) (lf 1122439)) (lf 62126769446959) (lf 132506252353737) (lf 141303956054201)) (node (node (lf 10537345173) (lf 102266795671606) (lf 10537345173) (lf 10537345173)) (lf 106115288703145) (lf 14899970267) (lf 141303419248833)) (node (node (lf 85837127663781805736280084) (lf 139654620758136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216705567) (lf 123710025212065) (lf 3440961)) (node (lf 12148121765) (lf 127007083520195) (lf 139104396091565) (lf 1105925))) (node (node (node (lf 1286289) (lf 15436226662) (lf 1286289) (lf 1286289)) (lf 1482805) (lf 48934106488855) (lf 210015311880254)) (node (node (lf 100615582834835) (lf 126456320278586) (lf 100615582834835) (lf 100615582834835)) (lf 105016045559963) (lf 139103053766861) (lf 3227913)) (node (lf 2080595991) (lf 9371810785588483047582) (lf 15906414757) (lf 3424599)) (node (lf 127005875298467) (lf 128107132035269) (lf 1657395039200477232) (lf 14630821978))) (node (node (node (lf 1302663) (lf 119856968712216) (lf 1302663) (lf 1302663)) (lf 12819308727) (lf 53332287348761) (lf 70927023808609)) (node (node (lf 119309428007063) (lf 123158724870216) (lf 119309428007063) (lf 119309428007063)) (lf 106115557187741) (lf 69825498701903) (lf 3277079)) (node (lf 35736342732825) (lf 141300197728433) (lf 66528037642343) (lf 3424615)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 9445818464107209818288) (lf 11274616839)))) (node (node (node (node (lf 1089541) (lf 16107233392) (lf 1089541) (lf 1089541)) (lf 516143) (lf 53331750395977) (lf 8658034745)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (lf 66524279119897) (lf 16711884953) (lf 141304358969569)) (node (node (lf 120409073885339) (lf 131956428636256) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244535) (lf 9371954918370892693662) (lf 3359031)) (node (lf 1351717) (lf 1646789) (lf 16712016073) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 12483436602) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446953) (lf 8855446076609906933904) (lf 1711438235534327868)) (node (node (lf 1237015) (lf 119858981978166) (lf 1237015) (lf 1237015)) (lf 136901614280873) (lf 14765744282) (lf 3162371)) (node (lf 14832345243) (lf 106115691405471) (lf 141302345490641) (lf 3375433)) (node (lf 56627600613411) (lf 8486466157489772093574) (lf 140203907735783) (lf 10201636888))) (node (node (node (lf 1417373) (lf 16644186232) (lf 1417373) (lf 1417373)) (lf 103915996881045) (lf 1540279456911376406) (lf 210015244501054)) (node (node (lf 7895918115861830975622) (lf 139650460008506) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12617998490) (lf 15101304989) (lf 3260685)) (node (lf 10805829787) (lf 70922862583841) (lf 15839297700) (lf 3391835)) (node (lf 1384489) (lf 8560262138234951729288) (lf 141303419363565) (lf 15436128358))) (node (node (node (lf 1695903) (lf 136349643374616) (lf 1695903) (lf 1695903)) (lf 1515577) (lf 66526963769417) (lf 70927023611969)) (node (node (lf 6789122479188201341064) (lf 138551887888456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021045) (lf 52232909938719) (lf 3473689)) (node (lf 87045020344130017658339344) (lf 9445602264933595480224) (lf 66527500754985) (lf 3285391)) (node (lf 483375) (lf 14832738501) (lf 991285) (lf 12214255623)))) (node (node (node (node (lf 1122437) (lf 16912539772) (lf 1122437) (lf 1122437)) (lf 16040468655) (lf 101553310987325458780586000) (lf 13872528070709319761976)) (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (lf 66524279021593) (lf 136903761928345) (lf 141304224751841)) (node (node (lf 120409073868947) (lf 131956831289446) (lf 120409073868947) (lf 120409073868947)) (lf 35738356211743) (lf 106390194929471084095537232) (lf 3506487)) (node (lf 99517145063587) (lf 56629748359235) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 6198790635083801870468) (lf 13422960712) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030849709) (lf 14832672917) (lf 140754468831452)) (node (node (lf 30238650343447) (lf 136351656640566) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184537) (lf 68725987057755) (lf 3227907)) (node (lf 12684861589) (lf 140200686117023) (lf 8302034753247350751392) (lf 3539273)) (node (lf 56628003266595) (lf 99135754527527676485877828) (lf 140203907735727) (lf 12214902838))) (node (node (node (lf 253969) (lf 17046839422) (lf 253969) (lf 253969)) (lf 103366241058964) (lf 122610110881943) (lf 17114587327)) (node (node (lf 18143619768329) (lf 123158187999296) (lf 18143619768329) (lf 18143619768329)) (lf 35738222026797) (lf 16980353181) (lf 3244303)) (node (lf 10671579287) (lf 96718788228421268019740704) (lf 196819561537574) (lf 3408225)) (node (lf 89464347826474012186542088) (lf 745549) (lf 141303419347153) (lf 16912449541))) (node (node (node (lf 139273) (lf 100066832859176) (lf 139273) (lf 139273)) (lf 66524279136309) (lf 15101272279) (lf 70926889525345)) (node (node (lf 7969822190145161576584) (lf 126458199326806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557138589) (lf 123710025195735) (lf 3277083)) (node (lf 123708011454623) (lf 4765294659) (lf 62129453998121) (lf 3457393)) (node (lf 401453) (lf 1695823) (lf 2040023) (lf 12886007872))))) (node (node (node (node (node (lf 1335429) (lf 14630469639) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 14027448519) (lf 1892567)) (node (node (lf 1319057) (lf 119858042454056) (lf 1319057) (lf 1319057)) (lf 66524279136297) (lf 123709622509721) (lf 70926620958785)) (node (node (lf 50031738740763) (lf 123159932829786) (lf 50031738740763) (lf 50031738740763)) (lf 139100905971869) (lf 140202833862815) (lf 3375401)) (node (lf 8264866511433774596240) (lf 1613893) (lf 15638257833) (lf 3375481))) (node (node (node (lf 188423) (lf 11274616849) (lf 188423) (lf 188423)) (lf 1450033) (lf 123709085556937) (lf 16712016057)) (node (node (lf 10537312403) (lf 136351522422836) (lf 10537312403) (lf 10537312403)) (lf 106115288719513) (lf 6376087579) (lf 141303956250849)) (node (node (lf 2214830101) (lf 138554572243056) (lf 2214830101) (lf 2214830101)) (lf 34638576148511) (lf 106390194929469984315408416) (lf 3350935)) (node (lf 99517413531813) (lf 56630687948871) (lf 16175177933) (lf 3473791))) (node (node (node (lf 630801) (lf 15033171985) (lf 630801) (lf 630801)) (lf 132504104607913) (lf 120960776175764) (lf 2089087)) (node (node (lf 47832447049751) (lf 117660227125306) (lf 47832447049751) (lf 47832447049751)) (lf 1531963) (lf 14832853197) (lf 3547567)) (node (lf 2214846491) (lf 9371810785588751548590) (lf 15906709701) (lf 3342673)) (node (lf 127005875314855) (lf 99135754527527676485861384) (lf 62129454063665) (lf 13422862408))) (node (node (node (lf 1302673) (lf 105563317338136) (lf 1302673) (lf 1302673)) (lf 1396146674501730326) (lf 1777753) (lf 70927023841377)) (node (node (lf 84628054252196339615170568) (lf 139650862661696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723839311901) (lf 53332690034719) (lf 3424531)) (node (lf 14966841503) (lf 141300197744825) (lf 15638257831) (lf 3539297)) (node (lf 6789194545579406164104) (lf 663629) (lf 9445818464107210014928) (lf 1187975)))) (node (node (node (node (lf 1597575) (lf 15435874311) (lf 1597575) (lf 1597575)) (lf 1062952877965025444) (lf 16040845519) (lf 2039929)) (node (node (lf 1812111379) (lf 136350717116456) (lf 1812111379) (lf 1812111379)) (lf 66524816023605) (lf 15101272217) (lf 141304359002337)) (node (node (lf 120407194837147) (lf 138553095848026) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401632412) (lf 140202699612319) (lf 3326251)) (node (lf 319523) (lf 1614019) (lf 16712081641) (lf 3473785))) (node (node (node (lf 1237127) (lf 12214255633) (lf 1237127) (lf 1237127)) (lf 35737416605737) (lf 8265082710607389065360) (lf 1153058409375531192)) (node (node (lf 12147957909) (lf 105565330604086) (lf 12147957909) (lf 12147957909)) (lf 106115288703129) (lf 122060556427418) (lf 9482770506747171700928)) (node (node (lf 10805813403) (lf 139654889193596) (lf 10805813403) (lf 10805813403)) (lf 69823216672799) (lf 123710025179345) (lf 3473729)) (node (lf 6641602578041397330052) (lf 127008023044291) (lf 16980484301) (lf 1187845))) (node (node (node (lf 1417361) (lf 16107044881) (lf 1417361) (lf 1417361)) (lf 4094074917) (lf 52232641372183) (lf 1720445434923302974)) (node (node (lf 118207768879251) (lf 131953878499386) (lf 118207768879251) (lf 118207768879251)) (lf 12752224443) (lf 139103053766813) (lf 3178765)) (node (lf 4228112411) (lf 9371806279240076607646) (lf 15839592644) (lf 3473751)) (node (lf 8486322021408760414342) (lf 128107668971721) (lf 13577380161131920359472) (lf 15033171973))) (node (node (node (lf 1433735) (lf 123155503644696) (lf 1433735) (lf 1433735)) (lf 12416639127) (lf 66526426882121) (lf 70927023808577)) (node (node (lf 119307817394325) (lf 126457259802696) (lf 119307817394325) (lf 119307817394325)) (lf 139101174472891) (lf 69825498701855) (lf 3375385)) (node (lf 53328528777241) (lf 7121298999747529801888) (lf 62129454243913) (lf 3457383)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 9445818464106941382832) (lf 11275395112)))) (node (node (node (node (lf 73733) (lf 16643981319) (lf 73733) (lf 73733)) (lf 4228243495) (lf 62127843418185) (lf 8121032793)) (node (node (lf 10403094675) (lf 102266661453876) (lf 10403094675) (lf 10403094675)) (lf 35737953443865) (lf 136904298930377) (lf 141304358904033)) (node (node (lf 102815008776339) (lf 136354475212896) (lf 102815008776339) (lf 102815008776339)) (lf 35738356244527) (lf 9371950412022486253726) (lf 3408183)) (node (lf 29139809902627) (lf 1679557) (lf 16712016041) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 12885426193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 91880723694654925561987088) (lf 14832836805) (lf 141304224653533)) (node (node (lf 17044108140563) (lf 123157516910646) (lf 17044108140563) (lf 17044108140563)) (lf 136901614280857) (lf 14899962010) (lf 3187075)) (node (lf 10805813397) (lf 140200686117051) (lf 123709890896033) (lf 3424585)) (node (lf 30239724216359) (lf 8486466157489704943750) (lf 132507192058063) (lf 11275378728))) (node (node (node (lf 1679517) (lf 16912449553) (lf 1679517) (lf 1679517)) (lf 103366442524836) (lf 12617996333166656798742) (lf 17249067231)) (node (node (lf 7896026205551489900678) (lf 109964048269376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12752216218) (lf 139103322218701) (lf 3326221)) (node (lf 10805829783) (lf 35738222010417) (lf 129757942939812) (lf 3440987)) (node (lf 57728185999399) (lf 8560262142083443769480) (lf 132507192107217) (lf 16107217008))) (node (node (node (lf 1695919) (lf 138548666662936) (lf 1695919) (lf 1695919)) (lf 35737953558581) (lf 53332287234073) (lf 70926889590897)) (node (node (lf 7969714099905612644488) (lf 139651399532616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021037) (lf 69825364451359) (lf 3490073)) (node (lf 87046200935750735069642768) (lf 9445602264933327044768) (lf 57731273269289) (lf 3375473)) (node (lf 483363) (lf 15906480325) (lf 1024053) (lf 12214919222)))) (node (node (node (node (lf 1220741) (lf 17046683655) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 101553901350691461298487312) (lf 17249018089)) (node (node (lf 29139004465171) (lf 119858847760436) (lf 29139004465171) (lf 29139004465171)) (lf 106115288719541) (lf 9150593986187843141784) (lf 141304224751809)) (node (node (lf 837756402579759250) (lf 136354877866086) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823350956087) (lf 106389051217826615441096736) (lf 3522871)) (node (lf 11342749859) (lf 47834058006599) (lf 132506789159081) (lf 3359103))) (node (node (node (lf 7379382255801213173892) (lf 14362001425) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607919) (lf 14765719748) (lf 140754468831420)) (node (node (lf 47830836387863) (lf 138550679928886) (lf 47830836387863) (lf 47830836387863)) (lf 136901614182553) (lf 53332555816989) (lf 3350935)) (node (lf 14832345237) (lf 140200551866551) (lf 9445746397716005191840) (lf 3162443)) (node (lf 56628540137507) (lf 99135164195684672269221896) (lf 1080995317645164718) (lf 12483338298))) (node (node (node (lf 385041) (lf 92369177608216) (lf 385041) (lf 385041)) (lf 846777897163456660) (lf 14564384967) (lf 1153061708313116862)) (node (node (lf 31338296188951) (lf 126456722931776) (lf 31338296188951) (lf 31338296188951)) (lf 35738222026781) (lf 9298167940976811278492) (lf 3260687)) (node (lf 12819095707) (lf 96718788228420168508112928) (lf 1612345848116068390) (lf 3440993)) (node (lf 89464347826477860678582280) (lf 6107553859) (lf 132507057660081) (lf 16912523388))) (node (node (node (lf 270353) (lf 102265856147496) (lf 270353) (lf 270353)) (lf 35737953558569) (lf 14564384969) (lf 70926889525313)) (node (node (lf 7969822190145161560200) (lf 131955757547606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139101174472885) (lf 123710025195727) (lf 3522845)) (node (lf 106113677893785) (lf 565315) (lf 66527500509225) (lf 3482023)) (node (lf 3288703013) (lf 663631) (lf 2039991) (lf 13422362631))))) (node (node (node (node (node (lf 1597573) (lf 14630838362) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 14966989007) (lf 1892535)) (node (node (lf 1450129) (lf 123156577386536) (lf 1450129) (lf 1450129)) (lf 66524279136281) (lf 119311441666201) (lf 70926084087873)) (node (node (lf 50031738707987) (lf 126458467762266) (lf 50031738707987) (lf 50031738707987)) (lf 7084401006900703232156) (lf 122610245099727) (lf 3424553)) (node (lf 8265006124671624773776) (lf 112713432342723) (lf 136905372803303) (lf 3408249))) (node (node (node (lf 319495) (lf 11275477032) (lf 319495) (lf 319495)) (lf 35737416622121) (lf 132505178579145) (lf 16711884985)) (node (node (lf 12147925139) (lf 138550545711156) (lf 12147925139) (lf 12147925139)) (lf 136902151184567) (lf 1558297154291458074) (lf 141303956250817)) (node (node (lf 4093911069) (lf 139654083887216) (lf 4093911069) (lf 4093911069)) (lf 69823216705591) (lf 123710025212113) (lf 3375425)) (node (lf 11611218085) (lf 113812943986883) (lf 16175177901) (lf 3506559))) (node (node (node (lf 368669) (lf 15033573472) (lf 368669) (lf 368669)) (lf 7084346957107568115856) (lf 1761367) (lf 70927023595583)) (node (node (lf 84022336846697872777953286) (lf 119859250413626) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4228358203) (lf 16980353243) (lf 3383707)) (node (lf 2214846487) (lf 9371810785588751548574) (lf 15906709669) (lf 3359063)) (node (lf 100617059360931) (lf 128107132035271) (lf 1657395039200673872) (lf 14362001413))) (node (node (node (lf 1433745) (lf 109961363914776) (lf 1433745) (lf 1433745)) (lf 11437260579666835849238) (lf 53332287348809) (lf 70927023841345)) (node (node (lf 84628054252200188107210760) (lf 117661166649416) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115557187765) (lf 69825498701911) (lf 3178773)) (node (lf 1318945) (lf 106115557171377) (lf 1071984270166769830) (lf 3359079)) (node (lf 8560081976655523119240) (lf 761933) (lf 9445818464107210014896) (lf 10200743943)))) (node (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (lf 401455) (lf 1712209) (lf 8658034793)) (node (node (lf 1812127763) (lf 138549740404776) (lf 1812127763) (lf 1812127763)) (lf 31339638497305) (lf 16711885001) (lf 141304359002305)) (node (node (lf 102814874558611) (lf 139652607492186) (lf 102814874558611) (lf 102814874558611)) (lf 9298023808193998979228) (lf 8265145767599913156766) (lf 3178801)) (node (lf 11208532131) (lf 13758963909) (lf 16175145161) (lf 3506553))) (node (node (node (lf 1368199) (lf 12215001142) (lf 1368199) (lf 1368199)) (lf 62125695672361) (lf 8855378520966094717072) (lf 2072701)) (node (node (lf 12147990677) (lf 109963377180726) (lf 12147990677) (lf 12147990677)) (lf 136902151184565) (lf 122060556427418) (lf 9482770506747171569856)) (node (lf 10537361557) (lf 106115691405495) (lf 141302345490649) (lf 3522881)) (node (lf 1368103) (lf 7896134315035445444742) (lf 16980484269) (lf 1089553))) (node (node (node (lf 1679505) (lf 16107315312) (lf 1679505) (lf 1679505)) (lf 103916265447589) (lf 1540282755513507910) (lf 1720445434923302974)) (node (node (lf 118209782161559) (lf 136351925076026) (lf 118209782161559) (lf 118209782161559)) (lf 104466222637210) (lf 15101305037) (lf 3195149)) (node (lf 4228112407) (lf 1581121) (lf 15839592612) (lf 3490135)) (node (lf 8486322024707362447494) (lf 7969930299079227113608) (lf 13577380161131920359472) (lf 15033475168))) (node (node (node (lf 1695879) (lf 126454038577176) (lf 1695879) (lf 1695879)) (lf 12819292327) (lf 48934106505241) (lf 70927023743073)) (node (node (lf 119307280490633) (lf 131954818023496) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665325) (lf 52232909938767) (lf 3408153)) (node (lf 53330676293661) (lf 9445602264933595545776) (lf 62129454243881) (lf 3506535)) (node (lf 3959791651) (lf 14832771277) (lf 9445818463007429755056) (lf 12080021511)))) (node (node (node (node (lf 172037) (lf 16644104312) (lf 172037) (lf 172037)) (lf 11879702695) (lf 62128917192781) (lf 8121032761)) (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (lf 66524816023593) (lf 123709622395033) (lf 141304358904001)) (node (node (lf 120407194820755) (lf 138553498501216) (lf 120407194820755) (lf 120407194820755)) (lf 35738356244511) (lf 1843297) (lf 3424567)) (node (lf 10773132750418740527108) (lf 1630279) (lf 15638012073) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 12886089792) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91882494582086001678942224) (lf 14832836757) (lf 141304224653501)) (node (node (lf 30238247673875) (lf 126456051843126) (lf 30238247673875) (lf 30238247673875)) (lf 106115288604825) (lf 1810525) (lf 3195139)) (node (lf 12684894365) (lf 140200686117047) (lf 141302345441489) (lf 3457353)) (node (lf 56628003282983) (lf 1646665) (lf 132507192058031) (lf 12080021509))) (node (node (node (lf 1679533) (lf 16912621692) (lf 1679533) (lf 1679533)) (lf 103366442524820) (lf 1540282755446259734) (lf 17249067199)) (node (node (lf 7896026205551422750854) (lf 117660629778496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1548349) (lf 139103322218653) (lf 3162383)) (node (lf 12819112095) (lf 96718788228421268288241712) (lf 1892455) (lf 3539291)) (node (lf 57727112241161) (lf 8560262142083443753096) (lf 132507192074449) (lf 16643981317))) (node (node (node (lf 927837191354318982) (lf 139648178307096) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772813353) (lf 66526963769369) (lf 70926889590881)) (node (node (lf 7969822190145161576596) (lf 119861129461846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100906021021) (lf 69825364418639) (lf 3522841)) (node (lf 123705863954589) (lf 9445602263833815416992) (lf 66528037642313) (lf 3408241)) (node (lf 1342104577880981538) (lf 15906611405) (lf 2089209) (lf 12483354682)))) (node (node (node (node (lf 1351813) (lf 17046757502) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 114912858317001) (lf 17249018073)) (node (node (lf 10182836931262867980292) (lf 123157382692916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101717107974313) (lf 1794139) (lf 141304224686305)) (node (node (lf 981871590655615122) (lf 138553901154406) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956079) (lf 106390194929471084095537184) (lf 3391803)) (node (lf 99517413499043) (lf 56630151028807) (lf 136904835670185) (lf 3383707))) (node (node (node (lf 7379454313395251101828) (lf 14362484822) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751766697) (lf 14765719700) (lf 140754468700348)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 7084382990303170461848) (lf 68725987057741) (lf 3449251)) (node (lf 14832607389) (lf 140200551866543) (lf 9445746397716005126304) (lf 3342667)) (node (lf 56628540203047) (lf 99135754491495030974873608) (lf 1144046262788145326) (lf 12885426181))) (node (node (node (lf 647185) (lf 98966247473176) (lf 647185) (lf 647185)) (lf 1499191) (lf 14564384919) (lf 2105473)) (node (node (lf 31337759301641) (lf 131954281152576) (lf 31337759301641) (lf 31337759301641)) (lf 68723839311931) (lf 1826911) (lf 3326223)) (node (lf 14966579355) (lf 106115691421881) (lf 1612345848116068390) (lf 3473761)) (node (lf 89464347826477860678565896) (lf 745551) (lf 141303419314385) (lf 17046741118))) (node (node (node (lf 401425) (lf 105564391079976) (lf 401425) (lf 401425)) (lf 35737953558553) (lf 16711885015) (lf 70926889394241)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 140202833862875) (lf 3277089)) (node (lf 123708011454621) (lf 581699) (lf 16175145191) (lf 3506545)) (node (lf 4094009381) (lf 647239) (lf 2089191) (lf 13422878792))))))
set_option maxRecDepth 524288 in
private def p1529854 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x346059846500ca1f941888335067a20dc41780d1107e0354270849308a2214c3a782810ec61c6c13140d1867a01943f2848108fe03444298097155a0bcc1694ab18ec61d82557c3cf10752ab62f9882a95571a4c5454aa9867a0b32544ca89154f021404182b509262a32552c17114b22a8e54e851e94c317dc42940d385020a64530882f1046032c05680d29543180c4174a9d941e1d62543ca8710ae2a2c2fb8a9c953f0abc5444a87950e01a403284c709a2143a4b6c96d03b52a76543806900ca144c2608514953717ec5454a87950e29c254cc419152f192454ac5c715271e74548c79f0ee92a1e3008a87151f17c442b4a8d815a03f2545c5f110a52a262fa882a950f01a403284c709a214424d8c681083211cc28d46c7846606e44d886c70eea1722542c0a704b5033e042808304e60a0414c882f1046033c24080fa95070b0405682c295031574360c76d0d821c641304a7f8b1a295a53ec089010e17b431a85e894f718244174a7982e2147a53bc82714eb06e42ad4a738832146a538c5fb10a529be3d187178f161c5a536c7a314d71e2c3b54a69864e194a152c0850106033c15280fa94cf021c0428273050225dc41b497b810e02144bd4a658e9e298e3b1871a94c3021404182730532297e07d8822866f021c0428273050e0cda35fc6bf0f11297611981dc81a7021404180650fca034c06b82a101f9296e507878494b302fc2284a578be6214a52ac0bf0d8e1d1c2284a5384661722528c6731431293e26384aa8d6b021c0418273050e1ad22c3c5690b0e29364f6884a93670c644d94a4b8d1618f2524c68b0c751cbe3d483590d8b1b143974a478bfa20ba522c4190b8d290e3438a418832173a0e2c087010607140f24a3f89be12aa51ec0bf14770c4c1314a398bf2212a389c7130f3e1bb2386c6890c751b6636c80628d7b1c341f186bd0e7d28de4fe83ba929f171c4a78774946b0acc0f64a33810e0214146827b066e20da518c2d906b128be3b680bf0d821c641324a2d835e156a4bcc089010e1a2c4bc46cd8d9a012235ac1eb038a20ba359c6b50d650cde417833706e91cf60f881f5094e040c08383e107b62552327c3190c9d0c2e3c9873c86130c2c0298308936f1a8451589a30b5226da515c63f0c7a136c4ee49a38602268a514c3f107da1532511ca23144f13542d6863a944726e431d863d09ae268a17fc2ff0b5a16bc5114a25909e19bc42d4a23899a0164180863e85ff18ec31e82ff0999255e23f8902899b13344ab40f7815a123407b4a218412016239bc77d0e6d287e19389e6943b081c02c4985930a15623cbc9970f2d25b64b6855a94371b1c3b3855c9433139c50bc31d0c99285627389e71427260c2274a118f161d2a507c79f0e8d283605781ab00b216b426c8640941706a42c8854e941316ac181863c940f15ac4f649af855626ba502c2f30599280e37b861b0d8a1e42500c2e704a91b7e03186bd0dbd27fe20c852293fb1d9c3cf873293f7139c32449f9823612d24fbc1b913a927d608d82d493e7169402c49f18f22076c385c6c50e151c1e3c5870693df0e4c2a649dd8b5227724c2c9850edd27b61d0855893d70e8422749e9867a0b3a4f3c4e70c99279632489e3932e1d624f0c21d00ed1afe35f875c93bf0e5c2ac49dd8b5601624edc9530e09276607489d78f1e1bd63b186f493ab192c4e9c7a30d7e1c5c13049d18e261e7c39349cf8d7e1e224e6c31d04c1272e18e864a93930e341c149c785fa18fa4e2c24506e9270e17982ce9383094c2a949bf92c615724dec39500b11c263608708937718fc31e84d909b626e62d78058936f136431d47998f361e624dac335129926ce271864c93631d9c2ad49af848a0dda4d6c66d0c9526ae15582549353130425749a7857209140f549a58b4617ba4d1c2ff00b1266e336899a93430e3421e499f8726134421e499d8cd2266e30d864b13331e144cbc79f0f3926560d48254929f1b1c4a749938ab225d43c249918c3617344c7c7890f161de24c6c3930aa1262e3c6861a93131a3c31d498787260f5a4c2c3c10d871b0c39c49838e961e2c3d1498189a2168c4bfc69f0c7525f627783a5089d25ee14e897692f316cc2f6497785fa0dda4bac79f0ecd25ce1ca843904b60bec4b8c2f900b107de10781f692df15442a783f50b4e01624b6c7670f3e1c124b5c0c5018625824b4c26112cf156c4b2c71912c71df43b64961837a06fc35bc6b70001257e3bc85c692bb046c257495b817e098a4acc1b904c1255e26580588db31b64367c0490d731ae436746b38d6600024aac00100921acc3c986cc92a71e7c38949518d8e0e844a7c7670ab1253617382ce92970c9c32543a7874e0e0a35bc0630d6e1e5436c49498db2018a4a3c19b04b1251605684409283251c46f88ad128224bc142828704e621fc4a28864928f251c45c891b0502186c2b485710a9a0e4c4774947928209cc140829705320a34449887b10c225160d48943815a09624a0c61b0ad215ac2bb854d072623b249fc5690ad615c42b988ef11160e4c49ec1a90aa124ee450856b114524ce499893092730a344564933926624e40d488ad052e21ea49cc933050a0a040d4887e926f119421e8393126b24d447c847311cd24d6234846d11d524ce1398255126324bc456828d112524be13d8281112d) (q (ReplayFast.packedGroup 6 0x20fc53e8a7095571e2c39a4a9b8982211a38ec7310e3929f65478a77898e012a539c43b01e9296e4b1874c8713022404187e500d20f541eb8389076929364cc8648948f2b643964a338bf620fa4efc46714e5270e2ac879d94da1922069c9cf0c35012e06988571536012a3a3c71d0e621ea432540d188f2186a025ca8701120344042804b009e034c26e854110ae1d1c3c4caab10b51d1e421883f150e022406880850096013c06984dd0a82215c27885f10bea214c41586a9154e20dc411874710761dae2c989868e8f11bc52345878ad215dc4c3883a81a703444218a87011202145268a7710a6161c32f80d3109e29f4568857f0b1e164434586a10ad2211c425883b104e216c41b847309c60a5c30d87890f0a1e2c3cf87a30e8e19343ce89eb107d034e53b8853066e034c41d89c310b629dc42980d1108612dc42389870ad2160c3b5884a9387161c32f8a7710a603444218a87011202140418ad50d1e211c41b8393130e0f3c2b48597072e209c14b8601107e1384234844f0ec3296c30d40d394ee214c2c3865f01a2210c5438089010a1d8456a868f108e20dc239860101a51d8653b88530b86161c31c8843096e1d8419b88468f3b0c7453d476190b6214c28b847309c62ad4358458794ee214c52680d110862a1c0448085096e1504423879d109e1a043b08987107615dc20c858710b6138c54b49878112020c4c3479d8112021c55947618ad21e7442585830b0a20ec4138089010a150442384730d02021c2c3885b09c626c43ae87610f161d8c3c487a70c36193413982970622270a3cec089010a150442386810b0e1dac42d4587811202142a0884701061804301883f105e13842348a330c361e142c3879f10761d1c1c983cf072e113a3b5c6810112020c27186490f461e743c5879f0ed61d644d8883b0726277c1e74adb8b9a2b663be877a94ef2b3c42780d110862a1c0448085010617dc2fc85fd0bf6216c425882f107e13c456d8541108e289432487a30f161cd43b58ad914ee0f5c41d8add8ada27b253bc5690b2a29da56cc38507262b6441d4adb8bee216c42185fb107e13c42fc884b159e213c32f86350c3a1a6c324854d108e1e8c1c283930f1620ec39a8ad98ada119c56bc3a108320eea526ca4d00ce01a42df85ff0b7925e62c189ee81a725e4042808915aa211c41f84e10b0e186c2f980d310552b56346854095a72a742274ad18d3e1502567c5a30112021c34c858d0bdd2b061c9883a949b168c06888430112021c0428083096e29342bf85b30a9a17bc42d865f0d321a8434f8853106e211c27183930876192441d87a30f3a11cc3c5879f0f121d6428f8171104603f4139861b0afa17cc41382b1105529362d180d1150e0224043808500ce01a42e0868b0a8217bc423858d10a62ab42d18089010e1a2c2f7858d10a6163c41d84730b22209c2b48a4b05fa20dc34282970c361e343be876d149a2b02566c1a90b0a154255ec3190c95034655e885309160342565c5f710b5291e5628a4695930e84563ca130c912b1605f827f14b20c74561ca6504c525de0438085055e25da55ec33701a126964d2856b109d299e131896b04c128ce1398a3314ce20aa36dc6db00c529362d98a4c95770e84229497b8afe15323a5c299050e0a4c41b882f12f620aa1dcc0b301e50cde2f884d110ad03462328843010a020c025804f108e137421b80d1066e03cc2408491092609cc41f883b10a613841dc885b12f2161c30d85f30d0a20ac15688368b0f1e143cf8747089e0e842ff884a8773124c4298481107e124441d866b096e119427086490f461e743c5879f0e961e243ac844f0c360ee428d4337908e119425b833710a6123c23f883b107e13842fb8abb0bf2119442583a1089e1d343be876d157a161c53e4abd80ce01a42e04abb90b613844278a250832279428d4aa1874226be227874d08bf1df43b68558866f211c22f885b066e1a143408837109e17cc41582fd0b46292a4d2c089010e15a44d2433788be216c4118435108e11940438085096e2af44278aa1135e11f441f84e1157617cc3c5882b0eba147c0b888370d1e0cdc17e861b06ee15e41558826954311945504abd88be2af442d4aa195422b06300883e95431e143cf874709c229645504abd8d16022404389af0b1e26924d7c60d0c02127222fc823086a211c23284b709c619ac22f847d10762af43c587890be620ac4f28087010a26c428f884f02e220dc35082fd06ee26bc1398827157f15f430d4abd8cd61e8c324445f908e19ac271860d1046119441f849d15761e2c3d1845e95770224041874b0f12113c1cb83d10ad2186c14d8597104d117e335836d89c61922068c46500ca1f9425b80b301a2216c2718abb1046117c41f80d50bfa114442987470e9e1e7c3b187590f4e0db255dc4e308ca1204249883f10a619ac55cc451156f1d3c3b187a70c910db604380850cd6279c28f85f3062205c4415883705fa0a741b64ab58cd6021c04286a1109e15dc4d8875d0ec21e2c3b187890f4e186c326827306220db2559c5a30bd5034625b80d11066117c55946bf8d7e186a35ac29b0d6a209a4bcc5690ae215dc4258979109d2ace41f84e1016611943f080790f5a11443a4879b0ea61cf24e1c375106d034603287e501a217dc301860110a6035c04b89c31559) (ReplayFast.packedGroup 6 0x2d462bf854e902f0c044d183f50966205c2214b4f969a0b22375c4c70c7e18ec52786eb027612cc40bc095102d1bae10584c70dd6110c1fa879300b12d3637187a89697106423a851a9693212440686d8968f06dc0d986b6897312e4209c4130a3528a6514842c8fa708cc3e94b458eaa1cf25a1c6c50f5128862a8854d0fda16b45104b4184660a241ab4b3f857618b259ec32704c52cee11485cc92ab041c4aa4b3988320f0a59bc08100fa148a421c843001a0024005871e966b08cc3e54b338e3a0982598cb31052e0a3443c4b3190fe0a4444b4b2f965e0a141488892965f21e413d887a965b2cb4597890509e223e2597c4e309ce23da596c919120613844874b2b922a12ec485441786260b7c1ab4411882e104436c4b29815e0bec12b4b27817e1152592cb2510f60a6c4304b25850e0a1442e4b23853600cc0ef4aed93e601641ca85529587102c1c14a2390e221bc11c8866933b058c06a481b880e10ca409c81b1025207e18c83271159206e326880b1585205e0af811c9027230450b88aa901f007c576480b864e1932403c0710a25200e00f801d04b11ffe53282648fef1fdc3fdc7fb08e611e443647fb91d611dc43347f7922a21cc23a88f08fd30e3c1e747e38fd21f8a01fc083007d1fd63fa887b04fe21723fac29504fa21823f8c0ab087d1fa63f488f908e221b23f6c441027a10f23f4c46908ee21a23f2c78b08d21eaa3f1c91511fe11ac43942a990be0aa444947dd862609f41ab47d382e20a541ae47cb862609f40dc826113a20d5a2e7c77b0b9d1f163518a228f6315ac4ce47af8cca27ea008c7d500211eae3e487e48f3f1f043f1479b8f761eaa3cac7dd0f3d1e2e3e7879a8f071f643ca47738fbe1e2a3b1c7c50f051d4e3dc87728e9f1ecc3b147318fa61d4a392c7b50e9d1c8e3de87308e3f1f2c39247038f621c8a03bc7af0e3d00ae00d802a8027004c381403f803600fa01dc01b007500f600d803c802b01ec00a403780f600da00ac023002900de0118036801b003403b400b801601da004c00900ed004640980108fcb200c00847e38ff600423d5c7f500211e7e40d80108f37202c0084795902e00423c5c81f00211e0e3ff80108ee71fc400847638fd200423a9c80f00211d3e3f680108e631fdc0084725900e0042391c7e500211c7e3f1801080db01b4008406b80d60042018c031002100be0178010805700ac00847038f560042037c06f002100b6016801080931c9402440638ee6018a35dc7730d7500063c180008d971e0c36546fd8f2a1c0a374c7950dd11b563c586d481231e6c04846f78f361d4a372c79b0e3d1b4e3cf86d282571cc409546e38e621c8a370c7310ded1b763b1874e82571bf409540918dc6024236ac6e501211b4e370809080c71b7403140498daa0122368c6d100911aee369804880031aec00049738cca2c224b5c02112e52586012896a8837009c4b042398cf62bba11bc66d1395065e03f823882eb01fc11b417380fa05ca04fc07d02e9005e00b809e803300640cb40358102106a00ac01500691076040841c806f005401b4b21855e2802580c2ab160125de34e897695d702245754433811210ca1dac03107690ebe01883ae876700c41d943b180620ec201fc02b007d10b6044842c88630224218442f811210ba058c01d0161091e0438246830702140c1403b805600ea01ec02b007907de0fd81f6830b02140c240d5805a03520e7c02f039d035e01680d68493021c1244187810a061a0e6c02f0399074601781d0835b007c0d64a91810a2a4258fc47114b12c760b8828b06b12c6e20684070bd92c662f384090bdd2c5e13c895a962b04b41b84b1389ce1c421c8c3910aa92c460af82ce8daf1b5c0314b0f881e148a276c4ed0c992c362f383f10bd91df611281ec8ef71dec3be875e96172a544fd47358efa1dec2e34711817e09e41328a6508a91ae63c58735078508d611a80490d721c42584c9fb160f2a4c2e44b0593062962548c153025a06123b3c5c715221d9a3cec79d0ab52c0e355842b0bd92c060d48a0095ff0e442a649f38b4e27ca57ec94b0c962b0e18c88ac868f02fc5618af8868b0d1c038834495f72a544a54af9817e11bc229445f88be192a57bc7a30c952bd626d84d900b12bce26a84d700b12bc602a8057060d2bbe20c856d0b8d2bb6010855095d70fc42164ae984fa2b9e189826095cb15d4540c1b91501278601789e095c70074010844095c3057425a4adf88fe10fa56ac81700ed2b462fb860111fd1e4e09884b28daf1e4c36b46eb803a008422140c780c6031c36e87730dd50e2602584c707111dae52d844e8713012c42b84c1108e0e243328aca8713012c2608847156617e4425838908ca123c41d83a10bee2b4442d438995961dac427804b156617e426088471096111c1c4883b0742119c568c4e7142627ea1c4c59907112abe11985ce8ed72acc2fc8ad110ae012c2608847109612dc3b54aa7909615a42b6838910751db60448083072e0e84557476b8cf617d4415876b154e20ec411846708320e842b6876d0ab12b462fc884b091e20ec2b68ab30742012c26088470832124c411846510ae19ec25b8add0edb1d9c3b6879f0efa1d64399874d0786114c06d852494c7123c3b546f18f161bc222fc45f0f491ce65318738956b098c4b285589567))) (q (q (ReplayFast.packedGroup 6 0x96412d861b05ae1e44362835706b208cc0b887b505621eca3dec007000a000c3e4878302f21f043dd801b0f720c4c39187bd17c91f26571801b0f72007400f862704b11ef600e801f05e6096a3a9c9690e61014600d87b904e6200a00dc1790f821eec3de87cf17f61f7c339831d0ea601443e487a90d8a006a3e4c7bb17be1f240bc87c117f61f7c3de8a510f9d01465ef87c90f7a1f3c5fd87df02f21f0402887ba8ea7001c002800317e61d4c60b40518e2e1e8c528401b8f761ef43a987b302f21f0413a8051003a006c13180b3146203d2590c0b316412eb619f82cc83fb07f41ab4a3182ce061c0ab815302f21f043dd8275000e0014001835914620b5c5d64be3890211025efc7530f6612045714bad859e1c8a27bc22106950c6e13a831b018a098a1cec4f7073a113a590c16701e928c613a831314611ef63a987b3000e001400187bd17c51d4e003800500062fcc0018005000e2f8c003800500062f7c0bc87c10ea61f3c3dd8007000a000c2358bff0e3e138456285f70fbd1d4e0018005000e30445f14179800e00140018c130fb2302c3ca8c1102f2000c002800718161e5460987d9180e1f7c3dd8021003a11043e780050006001c3a9847f0f551d4e23282ed0d3a18fc25b80050006001c00f8b210ea62eb460bc4930f652eb62738007000a000c13c80bf17fe1c7c22887490ea21c7413186f71759302e0028003000e007c0bc8c130fb22c84605471381ca1c4c1324c158d4e16643164c1382f2007400f85f30f720b9c12d4c018042007c2c8855497ff008400e8bf7898e110a5d6c4a7062203fc1674179800e00140018bf70f2a05e460047bd891a2eb20bcc003000a001c5fb8795180e1f7c3dd8bff0ea630443e7817904f21ef45efc7ab08fe2b8a0bcc7b3092605e23dec7bd064e139c5ef4179803a006c00182bb0bf603f407c817901ad30462458bac86bf09641af825a86fb0df41f14c0f8e3a0992606cbe30ea53006600878297bf11ac5ef4c01800a000c0038c00981717d43a94c09818a1142603cbfb0f72001c00280030bee1e0c003800500062ffc5f2480f8ad2203a602c50d0955300e0038005000617c43ca8c0197fe2fa25fdc007000600142fb8bf292d306e45fd896897ff007400f8bfd85fa096a5fdc27304ee2fe640187b897ef007400f85f10fb217d43dc82af04b12d5e18b8b5689db0cac2764bf589c2277a093c35b024e0d5a5f9c5f30f052fc6347863c97df08ac2e44bed97ca1e0a563c4f7158d2fae2708bdc97d317cc3a94be78e2e1e8c3264be58be21e523eec2330fb92f8e2fa879497c303f407c8155030d1cd628d87350ebd2f7e05f82630e361b7452c4b95972a0d62409c67309ce204a5eec68713bd2f6e23d843e97b30ad45ebc0ad04ad2f562298bd394b615725e4c9fd07850d460dc80bf074215d40198af90e9a1d4438486e10e3a0774073835104cd28861d183a50d6d26ee181830500b11ce62fc85fd0bf6240c310827314422f2439c8877057a0aec4dd88e4943b18f431d854f027e28724ddc921117e22440dc885b0fbe0e4c47a83a10aea15743b8871d1376098239ccbc9144217e449085fd117e17ec481862104e6216c3ef873911ca0e4c47a83a1068e26ee18988d313762f4617a82f715ea01641fa863a979f1bac263863f0c760bd417b83f500b11ce65108739072623d25e6c11309651ce62fd89030bf224841d08a21070a17f445f827305760ae443b8891017e11bc0dc85750066099439c83c0876b10ac1ea438187020ed25e5c42b0a8528865e486250c4e216c3ef8a20979317d44964b3585be2cd25e3c1a90a9d0b9611985790b9905ae172816b06b92f161318bc106361b5a0acc15903052f0e423800b00121e2a201c0290d9e100c0a889489783098c10a826487330e6422949bd887e110409f89bc92e32ca44b8403980720f4a5dfc5470a920fe25dec00b001a00b25ddc47908de23fa4bdc39512f50f16040807b078a20e25dcc2430bd52b1e1ce8ac6976f082c1834bb5898210fa5d9c4d70c7d2ec653589ec975f020403f85cc975302140448ab30a7d26e62d689b8950f2a1c5d44bad803a00842688444950f02140448a870a852eae268843e975302140448540974f103c2a14ba585ae0dc25d1c29105122382241c483133d2e862448b9f89822d8a5cec29502e20d6a5cdc1b30ab52e663748016972f2dec2214b7386322dca5cac6c50ec92e4e5c383ba97230e642274b8f87262e3623e843c9717120421f4b89898e10fa04fc4c716c5018e031809e93870e7c4e1422f845e1722208c08108212e1e5078732970b17e42fe88b696830b645a046ff8dfe12aa5c1c57f0b46153a5c0c4bd17012c7618c82d91639105620a85c69703040c2534b7f80660f025becb7b09651bfe0af84b282e705cc031c0630dfd2dee097809501612ce6014802316721ff25bcc32b065225225bbc5690afa27bc44c4b7585be2dce0b8835896e320ac004800d00161d4a5b7c14f0292039a5b6c00b0e492dae0058782897f1b941644413897e104a5b4c47f092621a25b3c3930aa92d9641c8b63872610f2047c08f08a12d8627b8ac696bf15d42af4817898e18ec31f881709552d7631f863d0b5e13325adc8e5062622fa5acc07b00fe077a5abc2d902d20d625aac00d001200ba5a9c0330789) (ReplayFast.packedGroup 6 0x9cc4138a631076208c01981710bea20ac151882f15be1bb44cb8a5114652b7e025884714c620ec23a838901d2039c04d80bf15be20fa5aec6a7167d2a9e17986409537119454d8c1a938f1a3c4e34a8f85fa215a3f0c7e100f21eb405d80b70d6d2a1e3bc8aae947f1a3c31f49db84ca276c0ed49a58372156c3b8871d13991e26311843c8e9719cc2718a168097012c41d8a3f038b298c429408597621e8a025c74b038a215c3c480850096022451f8853091614ec26f874b0d4a213c4d28a87107e19243d185f910962a9c5d84a8794e228fe0e28a8e945b13c44f5474b838a1d2c42b49a5838a215c32f874b950e122c545404b8982012a2c3c579104d13e61408266890b08ac5ae4483817a13e422841c58112021424285870cbe1a6c34f868d10a6071426f853b090611ec41f44838b0e1a6c429865f0d1a1a7c0e2885b00ce019403484f10906210a35ac31d12b5161e5438a2d10a6161c3a5848d1045161e51688530d6a216c2c38089010a121429f84df150e11942d1884f0cd219243d189cf184d1ad62ff86b5090a28b44298089010a14fc26f8a871096269460c8c24945b122c5434587890a18ea241c485147e0716351883710b607141888319090620ca242c4c30095120e2f98a051055071642d86a3106e213c04380830906208c32487a314d6273c242827305020a5c146882f104e20ac0d481ed038a07942b48a2d10951216242883f066e119424b861b0aee20ea242c4850be620ac0568baa89071a8c41b8299185220fc23d864d0f46273c2c3848301a220ea614c6a3106e0cdc2388a4d0532309e30d8577184b122441d4c238d1a18fa610c2e5046614641ae4c1f82360b4a54dc04b156611a454d4c1988da2a825d4c9630f4a1eba55cc11b096529f62f98b708d6b20fc2818ba8866f0cdc42586b508da307c41d4a5f8bea2dc235ac6b50ad2306455c80b3066e212c2c2882714be29f430d4a5f810a020c52f46b5984220ec60c833710962ae405986b5184a29f63c28997183229f46118648984b17c430d85f310ae15dc2be882b109e209c2d18bc68d6b021404186b4812703f407d809301ad2ae660c8a7d18462ae252fc2730536297a611c089010a137c273853b108d308619b884b183f160c4c346b584e603ec35a8822973f283c4f543378c8a111c044808500ca01a419b846908da211c41d8b9f0a2a012c29d4337866e111c60f89af07422b043b64c1f8aae022404180690ad215c41c0883a866f139c423808509be022419b853a983b12ac4214c1b815a10fa1c0c3d507020f5a60cc65f0cd62a1c4234c17853a095a609c6690c91304653a88aa9807096412a813b1805302e12a82f185de0bc402c4c0784b209542a7855102760fd4601c20b00b1300623f843c97ff0fdc09f805897f72fcc26b8a2b13ba2fe617a863c97e718fc31d82f713b92fa6221854b04b52f96417800b001200343cd4bdf89822f6a5e8cbcf11c619b44964bcf8cc219e44724ae791c6234457388bc823f029c057811e8e9f208c005800d00121d3a5e4c27504c102c609d80b0977b256447d4b5d84621b62001c003179d2d560018bd092e3000c4b849bb800626ea57ac003177926e600189b8943b000c50e49bd800626f2579c00316b92bb60018b54902f000c40b4ae380062bb2036c00300d901ae001806a805b000c016406f800601ba017c003005d00c600180309463000c57a49f3800627ca515c00315e528360018a2a93bb000c4ee49b7800626da17fc00305fd1f1600187c49347000c4d144cd800613324b7c00312dd0166001805892d31244058473588321cd2401c5690b8d1c0e268897e8b57000c38182fd0b56095450682568b57200c351878b0d1e1dcc34e87830cbe16ac00882fd04e60aac156829d06ca1c943a7879b0af211dc30d8785132e252c16687229007000c17e8703100626e431e480380061c0c0298af5138d16ae17e86a1100616ac31e48038d420bf4401863e901f04d41b9480380061c0c57a47df827206123ecc133023d1f56139825c8ca3106457d4321864219423e7c4e70a351f26346863a8f8306dc2ad47bd817e038a3ddc59b0c591ee627886488f6b175429f402189c2113a00fc0bd09e6114200ec4f108a1006e21185e4800f13c4326400589c21142001c007000a000c3da878317ca001c00280030f6a1e0c00e8021003e006c3ea85a30aa5006e00d86690c061f7a00ec01d0fb21ed62fe801a8f672f242ac4753854609620bcc7990e510076003800500061d4c392880f0f6600743c68ad918061f040bc8a5300210076010801d0c3611942204179800e00140018021003e05e42a947b384e60a445fc4753800e00140018be90036007400f8051853e096200dc007000a000c3e4878300361f5402887b5180205e62d18be480a3001c00180050ea61cc43de87bb0f921e0c571846500a2203c0bc861b0f0a254c4ac475380361f54010801f0afe15420bcc007000a000c3e48783101e006c3ea87bd02f21f043dd801f0cf21e542d18b510ea5006e571846500a2001c00280030f921e0c0bc87c10d06203c30d87b30f9e1eec00d87b90f7a1e144a98263003a007c12c825b05ae1e44362835704661ed4158874f017e11ec3d547b3800e001400187c90f0605e43e086830f7a2b8c232805100361ee400e801f101e)) (q (ReplayFast.packedGroup 6 0x265c06f89bf1469037e42980791076012c423858f109e1a0442d816b1465013642980791076013442d83930096211c0b5883f09ce19ac38680df009f293430d404d811220dc026804f01c6153453189bf0b6105ae2238ab300f22e3c41d40cf864e0982044c08910a601e40b540898e1a02243d189cf019e01e441d804b108e1a1430d839301bf15342a88a630352161c42740cf80f220ec02588470ad2164c42986850c35022638680791076012c42387e110a61a1406f80cf107e01e441d80890106038c1eb845d07a1038e03c8ac0819f28d4401804b108e1f844298685019e20bc386807910760e4c4c38a77088615342a884910136298c0d48823109e209c0b880bf0af2280c07148038096211c3f088530d0a1c3403c883b01bf15a42cb858f0c36209c06f884e8fc3033c41785fb107e012c42385f714a2216a386c07910760714025884708ee2a6c41140cf8bfa033c42940df8f1a08cc56c85c8819f012c42386850c061824519885a80f328d403c8a63019e216c53b8a48819f012c4238803106e01e456788530d0a298c06f80cf0f0a265c3868a770c820bcc55e88328e1b01e456787e087130c740dc8bc881bf01e4567885314c6019c03280690ad215f44138bc714f9033e0258847100620dc342847300f2298c30d85f3052e20ac505882680f301e40678803009628d453b863b14721ac203cc84f019e01e442b838910a615dc06f438987121c3206fc04b108e200c41b884f0d0e106423985ff1096171c3bc8a6b139e27b44af883e819f200c41b884f1472214c2bb896d019e037c2bb804b108e11cc20c8385107e17fc4258a07074228da4b6c84f1472214c2bb804b108e1064401883712da20fc067c0cf144928e62fb804b14c2211a401c04b108e200c51c8a5714c6298642784190bf620fc4b685f90ada212a52bc803071201e442b869d0c7528e62fb8803946a200c52b882b137f29dc4e3480394ae20ac42980df009a013c401854b14c6213c2d8857705fa289413982549007214c42d804b108e19ac52b882b08e617c442b82fd14ee190c350884f0aee200c3d189cf137e186c41382731329200e0258847100628ce4fd883e944b012c423847314c6213c20c86810b8e253e4c7861a8fc32ab442940df81be1534531884f129e214c2bb804b108e1a0420c87e1107e019c03280690b8e28e43bc494f94661f863f0884b0bf2253a4b6c84f0096211c42d8a251615253e025884701be1534531884f08321f8442588530d0215dc2ff8b0b10b51f8606f804b108e1534531884f083215b44f68a6b0ef2171c3408a611449037e2b487e1107e037c429858d0b02213c4258acb0742012c42384190cde253a06fc7e10ad2037c2c2857f109e209c033806500d229f40258847107e119c02588470d0201e442b896d0ef2273c4dfc61b04e60a5c14d883710460bf45eb496d8096291442340df8fc220fc3068569076e212c4b6884f0b4226fc4a8804b108e1a0420c883f0742119c04380830f0a1ccc30d83c304e617cc0f2882b035e250c5ea80df104526fe4b6860d076e1684033806500d206a453e496d8fc220fc42583a10096211c23385690b22298c413896d105e0a14538885b155a26fc30d86770d0a215c41b82fd149526fe0dc89bf0f1925b62b487e1107e212c2c8896d14e229ee301885a94e3012c42384670cd6139c30d8b9f0f0925b6413827305220a5c14d882b106e208c5eb85f1151d1f863f0884f0b1a1644429882712da0a1453d496d8fc2213c2bf884b0b22209c2b48a71105625b42238ab314ff02b4221496d94c6154c0c98823006625b40dc8a7a94e31f8453f884e94c7168c51a47e18fc229c24bbc83712ee28d23f0c56900ce019403487e11473273c53e804b108e1a04239895f106e186c1398447156610f424088230536209c0d4825505fa28d603c885692bf033c30d44eb89d6304a401c4471566262442d804b108e019c03280690c92138c26f8c1c8fc31de402588470d02106440147ad8af629123b6c2df0fb91ae61c6844280f317c4429807900d2019c0328a5f032b16540438083032911fe0568403856209620cac1a9146901e6545882700f2065451c43eb863a2f220cac5730aea214c0b5ca63107501e6545882700f228e423f883f0096211c531883b1512208c23a80330742065442784190d7205aa0cac55703290dee2af8215981e1dc20cac58d0112021c03380690bee187c5d840798096211c531883b104e2a24411847500f217e44258195109e16342fb85fb0c5a216c41f865f0d4e17f427383a1106e20bc50b8983164d0656025884714c620ec544882308ea00cc1c4841902d62aac5a983c3070a1db4600883e82d7012c42384190cf6257a03cc8271512208c531883b0096211c033806500d209cc10a858d0b02213c425867b083201e441b82af054e2dc4417895f0372012c423841908ea00cc3838717155607740ed826516a60f0c114819506f60e7c3f040798096211c20c867b08ea00cc03c87ad02d50856139804b108e298c41d88271512208c23a803300f21eb456f884f0cf6106454f883702d705c41198aaf0ef21dfc3c0870715562ac436281dd03be2d4c1e185250a460d741ad816b042a07fc1f5840295bf0224043806700d217dc56f88370d4e17e45d8c5c10bd92b7e42d804b108e) (ReplayFast.packedGroup 6 0x31e62fa8c779142226c44f88a9114622644258c6e98b3310462c4c75926a23c447f8467122931062fa8c4095e7315c4958af3125931ce44f8665115131c6496879d123d31be450889b15ba2262636c1910c06073a519ca33110d31ae4d1864098d32dcc633c29d04a9072e0e5819095e719dc48c43618c820d8431d423f80ea08fc2a485910afe2bca62bcc6518ae24a2632c6610cd6245a631c2ad17ad215e5e7885698c32cc430d4c5f91e60f5c4804c5d9256316e2f8892c98b324a42f988a698af199448a426f832209bc3054c458be622a211fc075047e17e42a48c4498ab06e43ce4c5191e631444924c53925a24042738916988b16546224c51925a240448b891f10962b72627c91b074223ba622c5fd188919ee33d89270cca244a33dc6630cf52bce0c8826f039d19ee33d89188acb249c33388de847f30f4039854909660e4c1ca82cb0226064402c856515e6056c106823f0b41313647f84e71229312e2f988a29893190431d82ed0d61311e2b28190988b073c0c84c43915e22e445b8239116931062f888a4987f26fc49289290d02245a61ec50b095530ee2f88a608837106c1304c3985e220ca0adc21d0695025e0ad809701ad2ece2c789ee84bb06a4155825c8f8b1a8c5d987c4845b002c1164c37898e2a3c31d879313712f3e5e788e10cce24aa1c3c38707052dd602c8b7316e930d61f98b7298671384234844e986312246134c2f8902306a616c481185602b421f83f3146226ec0d2825c985702b45f1481390260d6a614c68308e6253c521495582062552588c68b1621309e2c1884e931f106430d898f02d5309631f8301137114a629785290879308e4d18642983b19d44934c19843217aa116c009001a1dca0fec40d02ca088400541df83fa08b40ef4c0b91ca1a0c49345b38b661a5c32e4c07801a002400587aa88231a1403c42dd85ba1042601c6c9006d30061fb805897ff20dc23d8540849307ac0f4820104912fee02c839508792fce14d80330c36275c07249f1853600cc4f8861a97a312344bb843e973f068c12c4b9d83562aec2a94b9393ca14825bac0a904ad17862f085d904192dce17d82f900b12db62688c2296d70a7c55d4b5596aa2194140886096ab0a6414388ac82b3150c0ac8538962328345888b498c7a18ec26c89ba96471a1c5914b47833a1542591c23317392c7631f863b162316a44dd4b0b8bea226a57ac4d10f912bce0e581c10b410bae17582e900b12bb617b82f500b12b8e31f863b05ee26e256fc59713192b561ed86d8959f2b3c50682f514612b3e3458aac95970954541825a955f1a7c55741ff874213c447441fd83fe07f2560c27304b22cba025c04b17fd2aee0258c029567012c6054aaf80962fea556c04b17e52a7e0258c068007012c0014a9b80962d524ddc04b137526e602589b8943b012c50e49bd809626f2547c04b15e51bae02586ea902f012c40b4a8b80962b8a005c04b001500260258008801b012c0064a31809628c24f9c04b13e528ae0258a2a941b012c50649dd809627724dbc04b136d0bfe02582fe8f8b012c3e249a38096268a266c04b099925ae025896a92df012c4b7403b809600ea01ec04b0079016602580588fb30b4c166815d0fb12a2602584c9098a016253dc4e113d529de09b8bd694e30a64238861a94cf11b455d4971815a25c2531c20904b52986025800d16d5295e025850b0a1a2b5251cc4e115a128de02581a9178e15441fa8c02946b249c18e88de946722d40dc8910944b0c741314a218ada117a503c53d0a820fbc21742f180960bc24b8c04b17ae09644b88207140704fc18647b58416082412e45d38ba61ed24f1c04b001a2db24f0c2990c3526fe4df86750cee244a4dfc9150cf6248a4c3c6750cf2237a4bdc1651621114e5c9845292ef012c26784d300b125b623389ea846308c42e4495f8096002c004800d0e45216e189828114cd215e5e8892890a7012c2d18aff1439213e025839316c615342a887ed07ee082402c484b8ede1b7423384e713d5211e2738ac8907f06e45af47bb85721a9c3dd483b874211bc56e87e194b611522edc15b0fc114ee29e85db0a7520de09a81829067044c169482f850e224a415c9e313cd209e2ce85ee8193032403548238632225a409c1690821200e52d855a8fc3025c08e42e584fe0c4c172479f8096002457a476d8096002c00680090f29019e025806686a311bc1a84739869e204a35ac27f0d691c3633789fa8b0f012c097805886a309f41a844878052288222ec027168d0f5e2b88c18866f19cc5b942e58cfe2dd20b9c07d02e50a963e88b48838b19f43b641958b4a25ea0b5c68305c9038e3398b1c81bf15f4591408988f62eaa043c5f70e71020e025800b0012003439840798096002c004800d0f3d01a602589e080cf002c576404b80f220ec02581c480cb0bb431f404b80d2019c032804b14f901361c984428097012c02688530106209c0438297106d021e02688530096020c4138285105e29ec026885300f220ec0418827011220fc025829b1046124419b4083809609cc03c883b010e020c0d4859703d902260268853009601e441d8285053620bc4118487054901364bb8195104e012c2fe827d105d012e025808912ed012e0448837009a214c2b4870d0096211c03c883b0b1e213c340861b0f0a)))) (q (q (q (ReplayFast.packedGroup 6 0x25ac64840d3872630742b480d31977161462e89fb193717c462dc925123e24044798cb31935034e06981c5983a233c44689291256248c47088bb157a2d0c0e240d3983a316c2f888d111c6240444788f3157a0a5c23680d30f45196e4678cbb0cb520de5ef84fb08f620dc29e4c6f8a921bfc66b84b3047e31ba66bc3930c0e16823bfc6c30efd2d6e5ad88d299a7233c669808499ab17c448f4cd386322382668c31d1181333e626892a999b17c430d888f050a22f24fdc8cf197602121afc9fb157a23441af88c8980b050402c4b1581562f424afc07912be193c1164a8b853e095208ec11d0c761954255499391f62964437411d980a047427f84aa8bd70e844c9411d87261524259823f087e04742ff86010b4212742018c58879704c458a412d8be21db208ec3930b2200fc259823f087e152425585090a1612741e586030caa196404b85eb023a04c40968c6318b11efe1d0878d064b258c41f411d951608ec08e412d826204b412d82c101e50c8e164831306460c940fa87bf0ff21ada5dec8c51162235c1898bbc999722bc4f588b6999319dc3b6480f8276203a59bcb37108909ee13d829310c106660cc8190822f045c0354cc7834a09520c1c6ad0a7e054c0c1415f895612cc0af843e998b230418e88aa93f7239446b89fb11b5330e255815f09653306480891f13d623ca65fc4b31712057e0af823e997b21a4236886699770c9c45d4cb391a20c9c45e4ca791a223cc48f8929117a240443a832713da0a1c4b2895a991f23444a588bc990f234418c88e2983308f42f5411d801204720e5c2af04ad003e0e583f318321634007854908762fb42fb8581098e13042c98c7f8bf631ea60cc1cb098e10ec00783f30a922fb462c4bb98ea6245c494868511c51d4e3a988e10cfe24523a9c6770cf2236a32dc92b111a247463f88ba8bb7133417a8a8e8acb0bc416943b19152228c45088991936226a1afc7af11890d161a2835f122619c446d435f8cde19cc46f43459232249c34388e4844319b433488de801f003c0b281cb0a9213041c9843b098e08841a285810bf6144c137875318f90d1611081cb098e130400781650a920fcc1a2851300ea31f46588348868b08841a281cb0982131c21d8393001e15241f985070796323c0b28ca718310d1611081cb0982003c0b286050a26181c63e42218cb6003e0e5800f04410c262b28c86827b04f409f825a844315240e583f309820e4c264843b086a131c110830917721604659834518fa0d7c1d885db04dd32ce2c0867b072615241888cb304de176c1cb8cbb11e6247c4928a21125932ee65585f5114622845108898996731a46594bb9898e10ec1c9854907e62ee4647c5a118de2b841a24c7d80e631f2637c05118b12ee6263843b0a92181c6538344861308840e584c7087615242c68c5906120d7c1a24309898e10ec62c826b04b1088630182210c0217dc2ff81cb1512131c21d8393098215241f985690b420c24570c34318b12ad663788a2928323cc480891f15ba24921a1cb7304b90c2663a8c3f15c20c441a18219041a12d416b830901fe096413982b1128223fc478891d117621cc1d080bf156925064a087870be21b9416488d08443072c3018ae1098e10ec26085490b1a08841e58075194e0d0a110ca8904420ce45dc8c8e84432b841a182210432195c2f54cb992c629d217fc68f05fd32de48a89230d0e23824c3ccb7130e248c33e88e0996f238c4948683124932d6150825898330d243578221183132ce2fe8344995332a448b867311c532a6333866511b531f603a834c8bb7118c2ed84b4801f003c63e4c97922e11a44804bb98d2e16e45dc4c8f95c2002463ec4b50266057408e4bed85e2096a165c5f51145072e63e82cb039631f41888569071a12cc255811b0cb62fb42c685810b2a17f43b9c79b0f2a1dcc00887250e62198c63f4c81987a30ea63ecc8106c2320463e85490396323c1c68393072a32a42fe834d00ea01b46598cb50bf6325c2894cb58b0232442fd848b04dd32ce5b98a84996331a462c498591e2247444688ff10e60e840198984995f22f448f8a75111d32a663e8c810a9232a42594cad925a32ae2fa88a8995308fc653c35f18b130464658c1110f932962fa876c983b307449689290cd224925dec8b1177a220a651c911194322d453a8886993f2dcc12d4c8198fa323c1a2834900ea12ac640863b096608fc30485130a5e2e2264ec2c9119d320663e8c8f068a15242fe826b096608fc12c8c588acb1594640867d11c9326e1d08a20810b24ac47888ff123a02143254c9985b20b2264bc48b087e08fc2594c91992212b264acc851251324e45e88a7120221d458b8a6f0ca530ee61d876c992308fc21f4c8f8cb612aa646c2b104ad0f2e1e583ed085924e60048010925f24bc45d827511c124be4978938991719ac4894c89924e2464340892a983b30744958663124508fe04a823e8cf719ec49689250cde245a0e5c1cb18fa002c2a4821c990f24b4492867111c520ee479891f1202249443a883b117930763308c1c907702fc41d4c858bea229210ec21d0321320e19f83410015320633185648597190416584b298ff192c5368a7498fb05940ae84ac847f04bc08e41cb847e30f42a481ca84df163463d41cb80e601d41a681cb0bfa18241374c7b98a2) (ReplayFast.packedGroup 6 0x1e9432486530cbe2bcc42b8311098213f428082e7129a10f408d853106e6298266ac4df19aa317e2f88c5e99cf338426f858f0b222ef42b484fb15e6316461587f719ce2474446879d03723112673cc2b09be2934672c61b0be2223c14d887499c710f422180ad093933865de8c5909562a2466fc1ab0aa5065e36b870f032d33761038a88995f13042554c7f8cc232ba621c55912392ef600785f91885281e08c84b48c3b188c30e8a06903f207c5ad400f988617dc00745bd80e601c42de400f9886003c2608cdd098e164c5de8c7e99bb16346214cdb91c608dc45e4463806200b42314c43801e131c621496792ce24823f0c9ed07421f824b3c8e51122234c4b388be991719a46454cd98d02237a66bc0f50585334e23988f299a3124c60d4ca9855e0952653c40d0b7d31c617382cc86e708f41b94c0d995224b448c867f11c9302e110892b124619c447042218442302a423c847125623843398914908f211c336866b11b5211e48c868511c9034e45d831d11c1003e1c68ca70bee034c423865f0c76003c6068309059a0bae1ca82ea981b163465348478956329c4238c0c9097212c4f64c0d994e17dc0698ca7177a303426f85690a9216040c881af19a217d46384cd191521e744504c0d95723032666cc1d09fe30fa60cc5bb0d2e306265ecb070c9132ee0c881c90015329e0698bbd09660e54089805918b20bd43204ca39242224447a8903117e23941a8887695af246c331892093fb2b5c4fe8940946b28d445c4c6f91ba0c7445b4c5b85d20b32621cbbd18b130461738c62977b003c069839514470bc4166498b88b212aa415c11905a9201e03a880681a7034c4158629898e30dc314815e908f187431d482b81a6164c2c0858d0a9220ac4c5843b0982288c2fe85fb108d274e468891f111e229c45e8cb30372252c13b89d2974f17d4450887910be224c0dc8283064e274c4a548478cf632b462d8b0b0bea211c44c8467113d2cd62fa88d086bf19ec1af8c509447189412c4847961617d444c88a1108e227a4f3c46f0e25262e06986ff13150d7e4f3835f0f461e9438b8a6b15b22ef46518c111886207c4ad8a2293cf234c49089271122239459a88be931712cc11f8623087d20ae2fb80d2838b23442fa8894830b0dbc1b982bb0309034e06984c703890eee30188ba838b034c1f98549077615fc2c18585087613044c58ba713ce23c44918915083224ac4678c3f096e238418c87cf0c1207123e7c91518ea23fc41587ce974f262c1dd80d308760fcc2a48ba7193e31625d3c4c10b0615fc25b8605187e31742f88901124a245c47988e3190e139c4158bdc93cf327c64a498b8bfe0eee06983bb13161304579498b8776034c1f985490ad2262c2c78591087613045d388cf123a24ac4468c59193e238418c89e70c1222ec4b3c1b912ce2ba24f3c91511e224ac63a88ff199e279c4c189ea974f130462c8c5d0be2327c468888f122e23cc4718473052e186c3c28ae1932e2af24c5c3bb01a60fcc2a4898b119e24a449583930b4210ec260891518b20d0c02888e115fa096420182df0f5209cc43986c5066d262e1dd80d307e615241c985a1087613045708c5918ba17c4028891f124a238c48b88f3190e22f423982810f610eee06983f30a922e9c54483bb187e2ee46378b7318b10eee0698ba70726180463a8a8907e615241c2898b119e23c4494891d11fe0e841dd8591111a180c45d832511c231bc5b98c84864b2ba4192871895d306e457443bb923a23c41d089150ad2248c20c83bb0e6625d456e498b974e0e4c3008c750ad2262c2c887be98df090c10647bf8be2180c48f8901111e22f447987bf1999262e0698ba70726180421d83f3070a15a42d08ae118ea17c430188e3117a2b5c140873713152b5e48f8901124a245c56b88f2974f13040694837872a31aa08ecb431579034e08e80d30c76190416b865f174e233c49583950966268c07f883711c1315e53a8c458c1222ea5d3c11d01a618ec32082d70cbe0e5425989bb134603fc62285f3112a225c41bc319169e2af21ebc4fb0955034e08e83850ad21bfc069858f0afe164463783d7106e2bcc62e8cb1070a0f5c41b8af318ba17c4540ccaf14da323a1ebcc5d1502315c1eb89fa9503317465388cf11e2223448e88bb11fe27ec1d083270cbe215c5408ba704ee0a0c23288a5183621ca653cc5d18b217c44d58ca69963233c446891d117629d4536894a98df182408e80d30afe163c2a48569072a31bc6588af31976334c4954cbb98ba0f5e2f88917123e240447984e707ad2e9e48e88ff11e20e842ac876f0d8626141dd848d03022e9a637c5690a92163c2bf839518de3162648c5e306e931be634885718ba334c4d585f111c6247c48088f310ea17ac5384bdf997a2eec23888e69357123460d465180ce1e7c13840d38dfe0474637839301a6316432883950a9226ac668483789f611ec6484651983a15a43568cd10b0a317462c883719762f7c46788f1124622ec328891497bf30bc5aa87f70c3520de5ef80ad106d334630285a086cf09641b3825a99771e343c28ad9132e323c57e864b19a2310a069c393183a15a465d80d293572dcc4d540d387260e5406985490ad2335c49485f5114a330c64f4cd7983a317462c85f119ae240447984df08da19244cc8ccc99af)) (q (ReplayFast.packedGroup 6 0x44c2ed469581ee1a54360c68b0f251a5607b86950b1e16442b484ff0a1224d43df4695801e03dc29f85a31492292c26685d9840e154a29fc58f001e03dc36086010bb2197411fc5d10bae154c6708153898226a4221853f02a608fa2ecc00f01ee17642a986950c02163c670cc5919ab06ac5448ce28d8303dc30083110b1e16442f8891f111e23cc48083a10c0622f40dc82850d8220fa1bac4af0886057411f40f181da03c41ba45e185de1782658cae911752e764248b9d1071326e27f8cae98ff238c48b88bd120231fc43a4c81898612aa63fc1710f79317e257823f0885073e02981ce819b0cec286865c805b03340164c4d92c62b642ad82110b91205e0328816987b131c31f863b05e626ec1fa85e298731e8c38b86b48e5f1cbc3254c1f913e11dc42f4203840e080c0f24bff88620f3a5e1ca890879283661589dd186a318a4eec491183517860cf85e08f27131c506863b0f2627725dfc00d17852e96040807d0a49193e44a864f112d2e76040807b107a0e841e14b9785de331a599cc3900b12c1e4158a6093f701f403f835a93c700244f1497f884e0fe24b9c9bb0c8120ce01480270ab91ebe0b785248ee71a7c321465b957a08cc58343d780ae2e720fbc49116f903de0fb80f7001e08a21bec28710bd07de07b81f713720bdc4194229898e178a0c1c5a3098625fa07bcc5d07ae0df448e80f7124624a40c18c1d0452165c4788c9503520a7c028825505ae196c3b487990c6612dc661465b95ba0fa630488fe845303dc1be8923125224741eb88510fae307400785690b4222342fa88a517422a0448a88730c1223fc66785eb0f5e25cc3ce89af0f4608a40d98a110906114405c848687af0df407b8923030630742b483e90b2e23c4467891d1176252c3d28ad9125227ec11c891509820f5a1f4c37d01ee15a40c18c1d0cb50df60c180f7183a15a462c83e90be21dcc2cb81a900a223cc056887506fa034414c88e318d21314661437d8c120df23b9c5f101ee0fa462c8c1d001e15a42d08ba1122e2a043b98984950312444a2498590ea11dc67247738f0a265c324860918a5032e065802c8bd711944a287e287d3316407b8c1d0306003c2b485f1123e234445e894b0f4629ac4e7855b0372223c2cb8c9b11e630ac43a828701a10df648f88f30bd62402185c5db15122e5a0e7c0af19d103de0c18c59039e2bcc42b8c5d0cbe163c2c8800f0ad203dc48f892911a223cc185829d0c12240423689ed0ed21dbc37286dd1982130426f8647095e110c07f823f059205740a98ba48617223c48f8c7f117a32cc3b8828503722cca07bc5170b1e16442e18569093e198447880f70c120df41f4842f06150fa6478837d123a23fc4f6876f0dba0e721becbbb085e21ca185c8f1123a23fc4f6876f0d860e844468873130a00cc1e183e9083a1d04185837c8bc7330c22140f7919e223448e88bb14ea06e419387710e3a09841348273050602cc439818101ed073e0e78c5c8acb11b405e8bf2839f31640c1858f0b2215a40e7891f125223cc5408609120227b4236896318be1e346298ce5085f13044d541cf8306163c2c88569039e17c448e88f10c1223fc4f689630f4a192426f8caf1899073e2f88cb0801f151400741838aca07dc2a385450ad231640e78609085e165c2f1805507ee0fc43b9888d03060a7450041839256248c60e88e1046632f426f818318991dce60e8ba1088602b425587e319ca137c3c289970d5b192462e4183830612b22f1c2f1156609ac166442f8c1230742d08c5d16d60fdc21785e3095510be25584df0c921e8c53583338be225020e7cc590aca07dc2a385450ad210bc2cb8bbf0d5a0b9c62d8c1f06220ccc19881cf03221dcc1d3800c977f1ab41778aca885f31642b281f70a8e15142b485a1085e1ab62d883f7087a262c305442f96021ab460e8057173a0bbc5f6827305620b34169831102320d2c03a860b085e30ec5ff8bbf122a2474491892b125223c43258a93047130ee254845908792efe3568c1d17fe1fdc30d8785132e192c62e45e389be307449586490f461e945358ad919a9125e3d18a6b128217d455a41838d5a14e424b81828acb07dc2d289f30226159462c40d381a624aa2edca89095d088e25482d4839b176c0fb81cd067e0d0455c8c80839b2ef42a98c590346176c16682f103ee0b5408d8119187a180c2c881cd187616ec11185e3177d1af647983a11201176e5de855318b206ac54445338bb618ea0fbc1f7177a154c67086bd034e133431d8c490c820bdc02c84ab0a662efa35ec1f7177a154c67085a10d7a06842668ba1189133ae17b82f519d533865de81f70aa633840d084cd0c7619042ef82f719d70fe402c4ce18b2207dc5de86bd8aa61af40d682071887131c32046bd954e06ac266437385e20b3a0fbcc5d18b20dcc60e82c5177a15a424f85530352338426f86490f461e9453589cf15b233ac48e888d1246310c5cd8cbd0b8e07dc1fe83e506fe1af2675c373177a154c0d485a1035630742b48ba11512110c5c680ad126e3392674ca890885339e54484aa99ab2474478892312522b7411c88ff09f624524b4c44312d210f21d3c3a700dd2dd61568b7494c300245304501801600340048c0708da1d8a1b9cc5d19c2137c2c78bbd0ad2339c62c8cd5123a23c447f89ed12c6) (ReplayFast.packedGroup 6 0xc7445e4a1991b622d45e4889e9427139c5098a189a771a942cd8cb087031aa424a859f147a0e0265cc2ef05a51b1e18486c68713247c4968925117a0e2444787190ade32e269cc8ad0ce222e269bc31d13ed34d65b889e300f2020c4d28be4810f021c4544d33979a27ca258c1130961126615d8181093134c62a882090a990d46480891f11e621d44478351117933b60d5825a8ca322842fa891e86930d2432845ef91a233b44714389923e229c471888f071222f210dc5ef0bca086c1234ca19222221c2ba8ca09a5f06bc4ea4d2d93e61532695c5f511250fb61ea83d307da10c24b3c967124d092603382489a5333bc48d88890af623b2693c31d13a9349618e845e9a4709d413e887899d733ac3204d2184ea098a68fc9e50a4534762b789a49a372694445430f84160c3a363c6c71241346602a80530b61345e02981ab12dd1b1e4728927117e22442b786c69a2b0ad46894c918b2a3242689c2f11566095c0d580a900b134462a98bbd0a9d29062b68a408a330d6c28c85ca9a1f17d44924d0d8c9224b2685c419090a1732684c3a30ab1300e60180e69a0f15bc5294a8f8b92291c1ae41cd951e0734576476788322b742b687669a0b00a4012802717a9126624c8092842f165c51b41e983522a7c0f681e9042e0742681c55b017a02e422e4cbf94b2299431444cb899624022cfc2b90b3e18b2640c59b19010afe31685fd057d2f2e24a8bca985b240c33188fc870300ec1c04bf3810e18b2575ca65162d17b62f68aeb0bcd1efe15d849b18291606004800d00161d8a1f8c3f1086109be2c0826e899b13343df4b1d898e32fa513c47917e527c62be89f090a7163c4294a09856230b234fc69f141228ac58e47c58d461f1451389a28837098c06280c3083509be2c9826e8cb719f432d496588ce25925ffc02b17fd2d861d28b60935326a451e419780fe065a4d2c289134915962be856497e715f45f949f188f227c2614c57718511eb633787ac899b133461e4d01866231c267fc057144533f621d8cc28e730b1439c4a7b88ce29ea40fc2c5103d317e1a78c5e99d31a5c6744375898e10f211fc375047d24be125892e97bf18345ef404b8416012a67dc6cf0d9a25240dd86b299f301f403f835c837706ec2ad4cf7837e156a5a6c319157a2d3464c49679242259c2b7889099eb18dc1c889ba99e72c143864993932622da678c1ab0a9d2c662f78b19085933be67785750ada222a677c8ef0ade2202676c8bd15d2223a670c1a9151533662b78a74953f068c54f4cb189323202648c1a905662a7a642c499056a18b2640c2bd0c59317e13c827f10bd2f0e4b789f3040217ba5a1c91f124a23cc2b6891708321d9c4a042a3854628da59fc1a3032127464e88628947b1aa424c8b3e8c5309fc51e45bd83722f5213cc27504f221921afc20700b1054e0a9862906bd038e5a180e28a6708cc65e435f8a66054c2fd81530b26003c1af8c0f04dd0d7e0a985f702a6003c60785950b26317c2de85690bf62f0c13982af056a0d7a5e1c00f02a6188c1eb8bc28f6b06ac3da855297ff00c40378bfe98bf17f40a94c0f8982122c21e4939801624e250ac0bf181d26a635285990b3600fc15d8181093203ec2a0809302c232424b2c3a1142917462738b268b7b16340a9453f8742119c4d745338bee054a265c8d111e6223c4718ce11179054e527815286eb1a0c3428912847f336446d41cd8b5a132c31d415382a614fc0e64153839a164444680f702a6197c30088ff123a003c2c788f1074208fc301865d11760c441ba81b9107e2a243b885a70e3a154c13081ab05ff09dc45241cd82a630fc0a9865f01ee003c29985d10b7a19720a9c569019a0734491815305fe165c4788c851252247447f89ed14d61de411c8caf12290bfe0e6888d019a16840a9800f01ee15a4300891d11fe180c45d81b914ea1dc438e8c95150221cc05f828304c9054e0e680cd1902245449181530b2e23c420c891d0ad2321447f876713d9054e0e6888d01ee0bfc47088cf0ad2180c48e88bb02a6259453a49358e42326231ac5af0342154a266c4cd0c6a337a3dfc443039e26e434ac9c10c8101460d48050839b293c06681cd0d2a2e842d046958b2e073406680f70be2247c47986030c0222f44a089010ede0e8436e8c5915f210bc43a45d18982317a299c4c106e9073600780f70ad2180c2f888bd123e245c0e68597111e29d44b18c590f1a2a044c241cd819a17c448b88f308e6168448f80f70c0622f40078569190a24044a083a10ede258c62c86dd0f1a338c57c861b098a21d414080ad0686238a066c0cd039a1efc066c58f0a6623c448e80f7019a142447f83a109fe31d426f8591111a180c45d85d1107d175e2ae85d18ede1b744f5415399622472066c0f70d8214cc48e80f7001e233c2c788f10b22223449489a90c0622ec34a860111fe0e8419288e119d2298406685d10bae054c49a4ce98b760ce432e4ce187420c92642c60101ed26a6299892901ee003c2c780730c02317c26084c913e624d62a98cd519091a5607b8533123a233c2c788f10b22223434b88e10c0223fc1d08603064a22ea299c695126a073607b84ff0a1214cc2c7800f039a169c4f98a890fda110c055849c8a67168c29949358d2a1efe07b85db0f7e14ce34585328f7f07342edc5a713e6))) (q (q (ReplayFast.packedGroup 6 0x44c661450994b221ca261c2870c35112e35184c3102d0216284844b1252248c48e80850ada19744784085801e034c32a84fb17420212225c5eb001e142407b85e3125a22f4471891f19b60c74140856b0f46117c3d8871708ca2894225890109f6245c4278cd28cbb2e8432ac00f0d6230da2f5c5e31249142626f800f0bc624b449488bd11c619243d18a11139e142427d85e998b210bc19c45098502003c496831d13aa06bc3028917050224b44038901192e329c50985090c35179615882168bc7003c61b84c70d6214bc2948b1d0bb70e542598a47022603c22ddc8d1119a19f4460450d801a24e2031c1450246018a284c3970ad2159a208ca6108222efa27fc19d032113a60b8822506b51056492856b0ab50eae0c781d0824f049c40942e185c20d5a1d3c4e918110d0620a8d0a818f0a0430d878d0f0a258c4a98d0910b502c601280c68073124401c400f801e0e4c1a081cf0162003c4f98bb2868302c42fb86c118b10cfe0258a6284f724bc49888a483ef165c5a3415384f620bc42f40b18bee02c432f8c37199a32bc61f40b19936003c1c981f7016217fc0a98d3119cd088e2c18d30842b089410641f7816208544fc85ff0956003c1c98a89098a06ac17781f7175a088c5f6878b001a10dc5ff42158162003c2fb83931ab60852111c075001e0e4c1d38d310342165c6364215895e2574089896883ef0d0441540b1801e17dc284839303ee248c058833f150221cc1118a8911fe180c69888bb0b2e160c05f888d123a33640dc828304290cfe2fb81f70162088c2638c948447003c1c985e2816317dc28481f711fe245452b800f0726137c19f80b10bd62a0425488730886026c30188bb04460eac63888e0875705c413f87bc8447295437640b18bee07dc52b833f044617dc0fb8a57067e003c1c980b083ef003c1c9850909be17dc0fb8a89098e0eac2f58a810c0634c42b4859719ca1e145078338895312a465c8a88875713fc0fb433d879227220fbc00f0726110c0fb8cc2867317c44808875163e22f20fbc1f706720cd4638433983ee17fc28489370672003c5b184910726110c04d86030be22d54480891f10ea238c63f893f13ae29c219cc00f072613320fbc00f0726110c0fb8b62816327d421e844309222dec05840cd87560e0a007c00f195e17dc2ff800f019a197c5278c3f1772143419e83388a1b003c066865f149e17dc5dc8c3f0bfe143419cc1530672132454484c5048627cc58c450d8cbe293c2fb8bb9187e33a419a865d0b7220ac56940cd801e32bc066450b87422be2066c60101990cf62fb869719d20cd432e85b9160d0cce01983c112a21cca066c3330bee17fc19e8d5d019a0ce45448d1718b10cf60078a4e866718042ff83391512131c199800f02a6142c68b85f116850cce19c8a8906660cd467f850a86670ce42628a89099217dc19984350876142c1788cff19722fb412b8341067a025c0d28187007e335a285c33909ff17dc6ad43338bee0ce4263800f0bfe0ccc06684ff0bb633542aa44ff8bee3162199c5f706722a2426384c50bfe13fc19e8c5905e224cc63a8d310ad2186c3c68963066513fe2fb8a2318b10ce600784aa847706842a740f19372016432082070a9d003e2fb850b0a1a13fc39886c1001e1324262842d04762ee407889f3183108ee27f850b001e13142168a8909921cc42fb85ff0a1a033419c823b14c10ce639885ff0bee033427f850b001e13142168a8909921b0419c823b8b7608ec4f985e886731434285812c801f1cc436084ff0a1a142c2fb85e501e21cc436084ff0bee17945dc865f001e142c2dd89fd047a0ce46a28a4713e6203c22145e5801e1cc436084ff0a1a142c28485ff0bee033432a8a61145233f42598395085a17944f9854b0262096c62c46558e6217fc2fb80cd001e1b0428484ff18ea143428584df0bc633f42598395085a31642f88cc1123e23cc3b686dd0ae217943c789f30a96186c09887d48bcb16ec32a85e4801f1cc436084ff0a1a142c2fb87ab001e03c65698a56801f1cc436084ff0bee1eac5dc865f0a1614242ff89fd001e03c2569ccc9177d03c619a85f7047a110c21e80f109391eae2fb87310bfe03343d54a29888610f424e80ab1a5927f62dd8697047a17b23d5c6590caa1cc427f850b145234cc2f2478b99060b32398c5f70a1213fc63a85ff09be1cc425b84c7199a35742f8891f120223cc1d08ad28e6317dc28484ff0bfe1cc465b8ccd1ac20e1467e800f087e12746ae8c7518b21d8c69485f113f91d8e1588a368e6313fc28585090bfe17dc65b8ccd1ac2003c1c6839509662ae408980590e6206846418c5b0a9e0b34511830e8e6300443c587ab0ec61d9c3984d618bee32dc28484ff19c6316265bc655186d08fe11f8cb69abf2a6c31f4d5d91e223fc48a89230ece24726adc4c718b13566492888f14a6238a523c54517791f7652387dc95a7249448b890111e62b4c4d84d5782de0d626aaca890bc5024e6a880929aa70a2442e4d51830e04d409c843e9a9f17d444b4d4d8bea227a6a5c0a3088127464e882e49a9328bc4314d47945e278a6a2c5ed177a178a265c4cb123d350e0018374816302c41684c3d898e30f431f80030162110a6a0c875145f0e8441f81b9050628ba017c031005e01b42df85669a7f1c5c6904d3d91c6) (ReplayFast.packedGroup 6 0x29d43b786dd0926122c3a785d1177d0f562cd89a6876b26dc65240fb87aa17f41ea83b501f617dc11643b5876a1d3c281850d0012002c00683d50bf6301c01587bf093216042338bbe81f70f5407d83b50e9e0ad415e85890bf234d207dc3b50e9e140c28683d50b121194006800b001200ac3cf85f901f603e40568135030e34ec69a43b58a061434004800b001a11941ea85fb180e00c4015846f08d616041da8bbe8a07140c2c083d50b1200340058009005617f42fc85f70bf62f94041822d180e0e84233846f177e1d3c24c80790ce23492281c5cb07a90ed62cc83b48a032db4268820b0f91118e21287e887ab29840058009001a0f54008858908ca140423186050c12137c041860117ca08b42f885f318261e545b887a3035a29ac2c08a7508f21c94504874e8a0329840058009001a301c28087e508e21d3c53e852b13b90f5653084650a0618141ea45038a062984232800d0016002407b85270fca118c30085108a4f149c3a784790b1e1602293c5270a571344096452788ca298a281ca6108ca002c006800900561e7c3c185810a0211cc23c84630c0a2efc3a785030c12149c2958a63983629f2295c52b14e5149e21e84410a5214ac4bb852701f62ec4120824315051e0e232800b001a00240188a788b131194005800d001200c401585690f06020c5318a610ae21622531c783010615a4232800b001a0024018802b14c600442b6858894c7298c2c084650016003400480310ad229e601583d294c71e0c041800d001600242ba87250bf6301c233846f177e34ec3a74783801600340048a630bf21e0a531c0090016003401884650ad2181401583d30a0116262c083d387260f4a1eac00b001a0024018802b0a021f94215858907a925f651e86a916f60abc316495f80d601bc036866d0cf208b43ca83a38b4629220d6c99f073e01bc035806d072629e46038011177e2a041d1805500ae16b42f589790aa615a42cb8593010603dc4f181ad14c2210c2d58aa70d021f9427080790e460a5c531861b0f461e144af895315d210c6301879a874701bc035806d072629e46038011177e00c403b802b002610c45ff83d108ca123c24885690b06165c530874f010603dc4f186810536210c30d878d0f0a258c5078c33000a25f41d18d02950301bc035806d072628c469885af0b26154c53081ab14f929e65c6847d09b22ffa4cfc489133d29de5d0871e94c7273c508806b00de01b42348a7b0c3617c42c0856b0f2a0e7c2864a57955e1c8a52ac0090016003418e879b0bfa28a62f98a608757298403c8281001e08b418e8bbf0ce630dc26386b10b46190416b835902e21d3c6178a7c83db0eac0f64933920230344994a25986a11024d4c0af17d118762fd85fd147a06044d4849900e618722cfc6a9092a167a511c841001e2162509c56d13ad27f621e863b0c7e0fd44d149f989e22b224faca47181d058e0b180fa93af2ea44f6496987e613724aec48b1769254649684e3121924ce4998874927f236c45a886d0c522322499c8e3126622f249cc8f9120212ec47b4933925a314c499493798722942499cc39142d24be5c383c089ef0b4c166815d09ed216e18882cd103f2d6c40f8cc4905f22cc18e88d88c6721a447c8a7911ad091e03a82468a730b7c319442189fa108429c481789a2357a409ca17063a34fc3d1480f95fa331432547d5913e236c45a831d1a411ef666380588f6302fc23580048f57124c6a5450b9422142a3c5c733141e29ea3b6c1ab00b11cc665f88be873f168c5d9439b87360e7c35b46c18c7a18ec17a8a2a8d2f2f5c60d804b169119f61c784448cbb294c5498afc8cab234c46288ab1192225458988628bd701644dc8afe8a2702b407c450f8a1e003c28945e98ab6247207bc00f01ed074610f81d088131024206854089f732442e584fb0bc70abc59445cb8b26123c42744fb8bfa13ec266450985ae18ca27dc03f09ab02bc15a849314ee03f2266c5f90bf6328a261c69b0c7a18ec26a89ba87f7095c55980af041201621bec517088e243c59684bb15490cb627884e3118a11ec464422196da1f24094c13b137102160078085183a04a449589230cde19c448a844b11c104a60078085183a0884225809f99163222042c085013e04a445d4143948a248a094c00f1256248c26f86490f46284449487c5122a0d3c263837d08ca1334261856908ca003c495892309be19243d38ab10f4a2b643d18717122a23c42b68419123a146c29181290b96181440388ff194e050c10783fa8287050c19680c50a2609a420581af0acd0fee40a800f093a03640b983fb0dfe144a266c465001e24ac32487a515b21e8c50885c7083223c4261c47d0922142447f437d898e003c5c48b1d0966312409789b8813f027c0428925099a312a04fc08509be027c27d800f089624b432487a3142217a20a4c2ab146d051e0a4814704c5027e26f800f013e24b445e89170c921e8c3d289cf15b231641be856b0af215dc48f888f11e60e4c566437d948a23cc1c98a8110ea11dc261409f810a137c2f185f3099a224c04f86490aee185449d87a311322844613847d0922226c52c885e813f133444984df0c921e8c3d289cf15b217ac44c809f08ca12441be861a8bd7291444f45e3810a003c2f988a9099b131c17e84cd0c8212cc4dc854b04b6)) (q (ReplayFast.packedGroup 6 0x2c1440541ed8b36124c2fe803d03da07aa218c5b70b6a0022208c4f112190ed646588dd116e18a443743ab89122d8a15bc999157d0a9e2d18a0a849302b411bc48d175508b60038983003906b6012802704ca1fca096c4d10c7d047e15b89c481f711a428f40838d8226e426b82f70c7d01e627889ae80cf0abc354862c806319143498bf280570fcc50e401181562eda006c011001a0bcc0538a8504ae06ac3158a31087d00460068011154e0bcc50282d302ba188412b83fb023e0fd430f8374802710f421f83f50b0d004617984c70fb10036179863d0c7e26e409982d2801705c423a8524801300241168011054d00260098a61001219b403340098026298409680670012002c00680110106004c530802b13c60a5c03c8785132e00c203cc02b13c6004c53080fb001a002c0048abf035a1602018c64b063a181c3cd40118056278c0098a6101f6003400580090ae600c411683b500f20a5c336861b0f1a2b641d58411046e2efc24d87950492341c00844118026298401589e3076a01e414b857301f600c4116866d009d0eae0098a610056278c1da8079052e15cc07d8031133608b2018c01314c200c4096434983721e344b185730ab500c6018802b13c6004c530857301f600340058009076a01e414b861b0f1a1e144b1895306922ba439183ab19b22b3c28643ab801a002400580310056278c0098a610ae603ec1da8079052e186c1a4878d12c61a2c66c8010869300340058009086100c60188067876a01e2018c01314c200340058009069e19e434184110f2a1434268895e805700c41a4802b045a004c53080fb16e206a41d58be500ce17fc300847f0106301c3a780bf09d22b7c2c044e98ae21d845334067876a019a1d5c02b0c0608b21a4c02b045a0ed403c801314c200340058009050210c2033c07900262984006800b001219e420886830f2a1a7c2864031802628a2015c3b500f21e7c006800b00ce0024015879b00620c44138829f14aa2dc2124c31914ad00ae1da8079063a00ac3c28997002626b4530403180561e144cb801314c20ed44d680788057004c53083b500f219b4322800d001600242f8879500560a0401885f316e206a42e08b830b7d00ae005800d0012004c53083b500f219b407d85f10f2a0eac5df864500561e6c28183490c0e18240418aaf180e092407b8597108627e42c0403180160034004801314c203ec2f887950062019c30d85690ace06b404185710b010eae0098a61025a0ed411b801314c201e433680fb001a002c004802b00ce0eac3d187a9139e1b142898281063a186c2f9856916e206a423f81e709d21d3a289c01314c20ed4322800d001600243cd8503069217cc5b882f319c1140e0098a61053e29f21d5c01314c201e43368648846f004c5308079001a002c00484e709c6301c38f860917ca126c3ca82370026145c3d486c50755126e00985f114c1112e34089fe876b004c530800d001600242f885f30f2a16ac5b842a78bfe020a13bc2450b3a2c0a009c0fb001a002c00483b5002217ec60380130bf2020c2fb822d0cde19c43318bbf00f21e5413b859f0b0215b44f6876f0dba28b4225871e84ef002c006800913c6149c0058009001a0ed400885f9010615bc00985f7045a198c3ca866f177e19c403c85ab16e217ec603802b04be29d40dc827709321dc450a874e805f0ad428940138bee08b401780790bfa2f9418e801313c609f42fc89f70105004e0098b71005e0ed4006800b001200ac15985950491004e0098bbf054e1a6c65242a7801600240068527054e092c2fb822d005e097c4f1800b001200341da80110bf2020c2b78d34854f004c5df85fd17ca0a9c3a7859519610a9e2fb822d005e01e418e85fb180e1d1c58b40778ed6157a017c5f7005e004c5df86a90bf6301c0058009001a03ec1168077147a18b43a7827305720a9c4f18be5017e17e40418a2f03721604132871b0dba007453b43ed803a13c455b40778bf201dc2c9858080ef020c1168013177e17ec603800b0012003407d89f913ea1c7a017c01309162efa009c5f70bf6145c1168009001600341da85030b0200bc0418c0709ce03ec018802b002619242b487a307da284424d85fd0e9e29645f2402f8b1600ba009c5fb180e08b427386490f4629ac2fd8c071a12139c0058009001a03ec03b80130c922d843d18a1108a2156c4b085278bfa1e6a281c5fb180e002c004800d076a00442fc80830ada140c425822c8a07002c004800d076a00442fc80830bf6301c007884314f61d344b18adc87a7106454a43b5801a002c00483b50b0216640158031091e0f4a1dac3b50bfa00340058009005617ec293874f092614ac3928d3b0a0514ae293874f09260024005800d0bf6301c2fc8083074217f45f283b500f217dc116831d03720c9441f87230ee21c745e48b71128a0e5468a45278bf2020c2fd8c070bfa2f946a385f7045a0ed403c85fd17ca03ec006800b001202fc29387950d321e4c42184f1003a32fc50887230f462abc3a58bbe8a4f166c2fb822d076a01e42fe8be5126e2efc352848b0c5a0acc52f4503857a024a1dac5f70b1a0ed428185808a23143c25543b5876a2dc415786a7091e18b2281c067001a002c004802b07aa0ed45b885fb180e0abc353862d0bf2020c11689e30bfa2f9407d85750742) (ReplayFast.packedGroup 6 0x17dc2dd45b59196044443e88ab038a233444a85f711a63474460850b10c6172c4618a2f134d142e08884930f2a172c4d688c8838b27ac44a88cb022221f445585fb0b962314461802f1a9104464d385fd02220acc44a82bd10c60ae446088ab13d623342fb88d3103e19c42da41118bfa232c2e588c30caa197c2fd88c502221a4435386a511a6207c4b288c8822317ec46286550cbe172c46188cb0bfa22ac08888c90d261aa40e288d310c6203c28587a28223172c2fb8447119a044446546558b96230c2fe88ab0b2a232c31685fb0bee3244232848b0926231446988c910c600f41d089370caa23040d7811107aa23324f5c6991669278e25d89c589c22a8c53d49b389161eec3df89ad807e05524d3c5fb1189266e34d84d1091627f23cac795133316344c9c49316b91e5646688cb0bee172c2ddc5fb0223234c33788c30a2e2314088846711a227e411488c6838b071446388cb0b7623442ca87948b7718bc69d85bb119a17dc46985cb0bf6230c462856d0b3d07163ec822903890e961d289ae931717c42f988d10492225218fc31f0c95204e45288bb102623824c1c47d109d257e0368bc6928f2eac26880ab134226e4293823b0145246e6088c5891ef138c54c43ad875a2722456c917083224921cdc57507351a1e4198cfa86831a1c1a0487f8d0e342a28cc6870a31049e34381268cbb19c432e4499888e12623d6c46b0f5919ce3388d268b571a1c2d5437d926e0df2225c67313650886239844a814f1344110409f8c1a027a035c0a700d5043e087806a8217042c0354115822a01aa051c0a300d5046e08d806a812b0254035408b811601aa425c88f13e223ca40bc875111e289c479480b92122434331890e8feb243448b84e112011f264a88d0c8f572424487890711d2284c47b4767925a247c48688f310ea24043b0c46f13f11d3e2cf89008007000c43846899a7a24b230ec7c91125135648b88e302e221d21a8c35111c512664c98ccb08a227ac05f88668717134c2c4435f8fea219443f828311590b2e27888b1063a235a0b1c92d11a222f4480888f0f3621d2088c8d31186232450988c481af04440354031887633b454440118922213a001c0a11146343c00182291211000e05088a30bfa22e400188df04ea035c2fc849302c60b2c4898031124e17ec47e84f10022202c44587951a1d0046249865f0612134440b843f025a004431d42cb82c6028445185fd1172000c46f84930b9623bc2fc891b059629ec3b042cb94221e8c3a589270d122fca0b1c74f0006237c05088a30bfa22e42fc85950ad2346c48d40038142228c0018d0e82ab17ec15d8154800717dc49382bb01ae124c2e588ef0bf2246c34e85fb000618b447e89090ad20e8403c84670f8a244a06bc4930b9623bc2fc891b01ae33bc0b1892506ea24242fb85fb124e23f421e83a100f21344233891282c702841654155830212640b1861c81af124c21e87ed0b2a34c4600854c8143124c05684410b9617f401780a1015a0ad4249847f17ae1d9c0d2806b07160d2c02c40a183520282017c0ad056a00fc26a802f072a2f5c1af8258805f00bc15a8493151a05543d58c2b01ad1a263448d0e908702b465a480b924e246c45c8a350c921fa653789588fcb02ac22247df951210f421f84b3071e161a266c00f192200fc26684d5092610bc0568be08bdb166c15c87bb0d4e091424781ed00ea17b23ecc2b3092602b460d8c8d19ba0962375c6eb124d09e613c886111260a2c45647c9912e0c74454415786ee0dbc0ab87de8ecf0acc4a346eb91ea1d9c49045db8276081c12983068453176c375822919fa187c5c442298bb608a23dec49316f9176e26387bd0bb610f23dec61f098e350c2498ab918791eb62918a9d14b11e7e5718a310b5e2fe23c0c69b01051dce44b88791a6e22a214acad7123d0a3e14788651aa6217a147c295051e0a2c43f4295912e0a5443c427998be09e444b473187be2b522ebc3a10bad1bee517889a8b83234c43b873111c901ce193895a80e301cc03885c08133026403546998b46163434c86f98a9a00ae015863a8b170fdc025858a85bb13443b942db862a0c5c16d82dc858f08cc0b88d07151e1e0436282c7164516ae0b8827f0b55028605084028d77262c47f41ef955222ea084c2fd0d46190a047c2c9011e042437c86fb000207bc35d479b817e0a0c52c8a6516791e5634d8cb08f2728443d1870c8f0727945a5476b8ce22af2261c69b098604b418289b88ec317ec47e474f8bee249a3a3c0bf0ffe1ec2392c1b904fa27521cdcae9064a1c6438b8963168a33dc27281f507351c8e25b84a68e3f2db41818305137228ac3e4467f8b5e33c2315c1f30d6d174638685bf95261eb22dbc00b02e2128429145b59872192a2d5cb950015167e4f68a6d0f710df633f846b06f916761f98440869702ac09f843e805f124c017415d85a60b340ae834a80171a1c20c800a8b170b3c62d813300b116262458527087e2684052c0a500d516061c981f68a572f7c47f887308de23c2289c51310e6119461388f10c0a2eea293c97717f5144e2328c270c0a2f7a286c54f0a9a06ac1ca80588a0702bc269843e89d324ac47f83ed121501b603783f5159901ae035806c80df0aac5948b730f7901b6037806d0011135e4958873121622ec46788ff09e2))))) (q (q (q (ReplayFast.packedGroup 6 0x139c33287ac90ef286c39947e98fd209f43ef47e9878a1fa44fd85fd105a0c744f547e9878a1c9c4cb85f710b217f44e5882c8fbf17f441647b38be620a23b9c43110a91bae34786a110b2213433fc64b15262eba338c5f110a1027e04f834a815317d442a409f813e17ac4268195015217ac426865f0cda19ac3308835108a215426885a3184502a62ff8858813f027c41c857d0152064c181884d175e1de43838b59050a181c41643038be217cc0ca88551052168c3ca8972813f027c2fc88510bfe181c3028859105a20f43388285060630c4422430380fa020423484e70a461d744e783030479027e1a5884d0af2181404f883c8bd719d434186810bd6215204fc84d00fe17fc6188859108a027c58446718cbe19844298854815302a441485f90ccf17cc42845eb906a1f1442244318bea20a21e2c66713d502a6054834b8bf22142182c67113d502a6054823d8be22152054c23d0152197c363883505fa02bc3ca877281530c1411e834b01510d9e16b82fd19f220d2182c273052e095417e88348153026c03d807d06061e343c787370dea03a441080a91372154c2a783850ad2160c1e243038c362afc2bc8839073e213211ec34b0cfe208414d823d0be221545fe825b106a0b5c181830519f21cac4e7861b157e15a42f58838847b1b1c41a823d17fa215211ec6c7106a197c33086750cee21644268845047a10c464f83670afe2c3233fc34b0cfe20d414b86c70be2215412d82d719f21cac4e7861b157e15a441c8cf5032d1b1e33c86eb10a919fe156825886971834363834b107217c442a85130b0602a433f85ea869711e41a546eb8d0a1a0c422869f10991b1e23285f110aa096c18189bc8cfb2dcc267867c8b7b11cc23b8469107216f441045ed870a0f122e9c0bf01cd16f6506883c8b132114266c46707df17ec41e438b88e20d2e056882085f30aac5004087810e0be20f6c54d0a9e0e540ce81a707160162043c1ed091616f4352859b010e18b210fc19d034e16220f6c2f90b7a07b434c892d043e32ac151c2bd015a2f5c60d87d9048b11041a58968843f16f40f687bb11ca1a64496891910ee1fa415985fb0bfa087c48188bf099a27443ef8b9711a5087e2de81ed0f7617ec2fe83ee83db17e42478493007a16f415182b905f209141ea85ed043e07b2151c6eb0d8e0be449685bd0b360a8c2de848f09260acc48c846512ae23d41a2887711ca05c449089e3099a243a2dcc9f30b4e2c5224dc5750f6505ee67485b90ba605ec24d46b7902a1f5c35b49f18cc627ae2fb88588f670e843d949d3801e2012043c5bd0566021a4e0c43b086a095a4d6c57f01ed0f3e23e8c2b171a11043f6803b00d601641d483ce8a231bfc28846fd8a9a34c42d8432b8b0603da194c79514fd065e1c987950317110c05789b91382190a023c57d0c361e144cb80470c9615f430d878d0e1200cc195831906522de40cb86fd01be07740c58018934f1ee44a5889b0c12224a4b3c0a30881237e007822918f522465d389d290e3081c09d8058905f035c25942cb8c920b2c3254495892a019a3e0ca5b19b11b6643888df117218a447e42cb859620ba2e0c56f0f461e945358ad90f8208bc36c45bd8b9616f21f7c877120622fc4728919165a0df42e0800d12590f3e1f783ce8b7b259c43b88f50bf622442fc89210aea17f42de49678bfa00bc3754345868a3032493c0ad04ad0d1634c83448fd31a6465647818b860be22dec90308de240c45f80bf074216f2375c8a90bea24b4363c69905f116ee12585f513a514fe2dd85cc89f7015c1fb821a8987191412f88971142226c44e861d10f2199c3f4800685f314fc17c84c30bfa14fc24582f90d3622a45f985950f0217e44cd896685f324b465584fb0a7e122c2fc85fd1922149c36382f9035632a229fc53f0cf624642e585f90dd6269a29fc919124e08a42fc89210b9617ec47a8903165a15b429f49a78bf6240a489c0bd01721ada2e0c87708d61702484c40b0acd05e60bc8538919b02cc07f809881c7038c22548cb8006242448988fd114622e457587b09193124c6a880a301e9231e237822c916f156445b44f389e6261a462c46f1459095e12c81ab137a095a461c5f10be6238c431889689e718bc2fb830889df13bc27986da9183306c455c609126121f61d0846f164d218e431879594620c0c3ca48638d2a209e4dc80af060a2fa234ac827101e1a52413c443101f0e544b94795946206ac12d8a310356136c4dc843b0aa51dce4dc86428df715e45bb85a311451aae2fc88791126228442f85cb113228bc2fd889a8d27225c32288a30ce2225c45088931a461dca348c5f51126226442f86fb10f1195652985bb95261ee22dac6a5091618b22d9c2a117ad142e5de8c0e8a0b123c60a44f58bfa264c2cd802e86771aac122842b104d08f6282833a80371aac218801b04790cee19d85b2847b10c424d823d0bcd0c862c280f6830313d4190411f83021aac08f41118bf204421f8c4e70a461d644cb870c822317f408841c587e227ba088c1c5119a044443e850b118222ac13e85b5119615bc0dc85cb118600bc431803314ba1c144ba8cd88a1716d4465811110fa0714466856f115606e428585cb10c6230c2dd848b0bee019c2fd88d313ea231446383a108de13c403b45bb8b96232446581c5119a) (q (ReplayFast.packedGroup 6 0x20e2032c083060601942c482ec80cb0bb408f865f02f6213433a868310aa019441a417b8a3a2164300883d0cbe0fbc3ae817b10aa2abc5568845096e0a420bdc51d10b2027c41286790cee20d44228277067619642c5817a87df197c306809f104a1bc422488210bca214c62c411f85da027c41283ef107a11f408f43ef834a0424306807f00fa111c23f860b0e561d74322835b144620d41f784768607020c17685ff0c0a216441e8303109a19a42c4849b95ee11fe37889cf06cf11241df882085db042441c8367108a11cc17688350d0a27ec3958431939e186c2b8857710920fc6181884c85db20e42f8885500ca197c350884d0aee1baa032c2ed00ca162c31e436790720d9c1f884310cf21a0c24d4431821227ec39589cf0be2186c42a857708fd0d9e04f8825047b11e411e4083834a20b4306808308620c7441a8599107211cc23c884510420d9c48d4599810616262328525813e047c4124431813e209442c8601107a11a42388845047b20840b587b2823f165c4274083834a20b411e86ed0dea283c08f8821086221645118601107a1ec442285f110aa1a340414431834a20b418e84311069147633586610cd21336422849b90aa11fe557884c8863027c2188824847b0694416809f104a08f408f8821089220f43008859063a20d4218cb010f65047e3c783bf023e1e3c04f8825077e17ac4268a0b0f650efe084809f104a186c2f985690ec620a211ec05f00ba016c022804100861b0c21888590c0217fc41e82a50892208411e83be88ef21142708b36877f027c41283bf03521eca11ec10900fe020408f823d109a15ac4c8423d8b4608f208fc09f104a17ac42685a310aa19dc33c8845023e20d2224c1a5105a042403d807d0ba510c6558807d010210c4422866b0a462e9426f84e3096e12ac4204431834a20b418e83f1906a0fbe1b3823c877f027c412854f0aa615a42cb85ec871712345e880ab0a4d0d9e35182ed0d82162c31f41a5834a1eca148c07d0102149428e866b09c2288a0d2c1a5013e20940d48842851b13842738a22834b027c4128609034a085e14f8216834b20843038839034a042404f882500f6017c02e805b008a01f40208043054a15c45ce873b0dc203a404d8050834b0694410847107dd069604f88250c1220f4234816b108904260848845034a20d4140882d051a11a41f7428d852221340d28835051a20a4139809f104a164451b4291834a20d4140882d05220fba149c56b0cfd0a4614881a5106a0424422868500fa02041f84291834a20d4140882d0c0621620d2c5f110aa09cc2f9882905fa095404f81a91049042604f8825034a20841498299105220d42f8806f099e21542d68108834b1ecc04f882502d702b423f81a517a1027e1df8851013e0a441428297053620a4416883510420d9c41e816b08ca11b4234838b1072211433e85b282d70d9c41e83bf10a205ac03e80810862211433584e71a3d10c61df8851013e0a6c4108291105217c4124885486cf0efc428809f050a1824416409f877e214404f83670479027e0b5805b00ba010c02f8041008a027c15283bf10a215cc03f807b109a19a45d787790eea1c1c53589cf132e077430d81b9105a304c2ac844907df182441e436787de20a41b3869f10890d9e1f7882902d6016c02e804300be0104022809f054a0efc42885730cd60d9c384878d0c361194239879516c90d9e0b583bf10a219ac1f7882900b60174021805f0082011404f82a50ae601fc03d81dd16b206e40c9882d086220d423b836705e61c9c570883088ef016c02e804300be0104022809f054a01fc03d83bf10a215cc0ee81b9105a2d640c9816b0cd601f412a825b0542026c410847713b2186a218c2fd18cd05ae1df88510f6621640b5884d08622c4442a4431877e19c20b5c3bf10a208f442c84310e3e05aa218c3bf0f6621420b5c859077e2144422816b106a1ecc1df88510d02016c02e804300be0104022809f054a15cc03f8081138e16f425b858882d70efc42888450d02016c02e804300be0104022809f054a15cc03f807b052e0fbc21881dd02d6126a218c3bf10a2016c02e804300be0104022809f054a15cc0408707150d05ae41483bf10a20a5c422868100b60174021805f0082011404f82a50ae601fc0408b59032605ac1b38adb0e5905ae42283bf10a20a5c340805b00ba010c02f8041008a027c152857301020954150882102d611dc4a743ef8cce0efe1df8855086221144cd83bf10aa10c4422869b013e122c6a1884100b60174021805f008201141528699109a17dc42c856f00fe020441a83050a7e0fba218c3bf10aa10c424ac229108110c62e58839099a172c41c805b00ba010c02f8041008a027c15283bf10aa1a64426856f0bf620f43c58b9c877f172c2fd883d086221344f8805b00ba010c02f8041008a027c152856f00fa20e41df8845092a284c4f18a22877f016c02e804300be010402282a5074201fc03d80810bee21645d7853f0ef221045558c0f070a0efa2c4c5cf1749126e0dc882c892b162441c443188621fa441a81d30bfa20b424a8839007e126c23285890bf6055441e846f1041126e3f488350bfa20b424a883900b60174021805f0082011404f82a500f602042fd849b1079125603e80810b3212543df85fb0bee2114410883d10b2) (ReplayFast.packedGroup 6 0x2a4613808108ca1e4c03e40a980be205434087fd08e615dc522877f1671027e2bb8a448103200402e880d0b06260a03dc0230ff200a62d689a3004f16bc518863e804b008c3e287f88047017c40a807f00be205404f87f3050206b4014805f102a027c3f9828100ba20340138023004a1c64384807b10222e0c1cf81930ffa15f44ed407b8052017c40a809f0fe60a0401380230af22972014c07b10321fac01487e700be205404f87f3050201744068027004600942f982650fde1c6c28981a90dea039404d80728053017c40a807f01522074007880501021fbc02f8815013e1fcc1408027004a00a41248a09101220043ff8c32815302043f780ad013e1fcc02f8815004e009418e84f90e361c5c36e87a3015220243a5880500f620645048b891002119403e407b80be01ea054c08102d61fba040c05f0101027e02e8607101901f6012802908aa001427389d31039017e02e85f91019017602f807d00ba20040118029102a17c42f988190fde1e540cb8c2f0ffa1f9c2b8847910661dbc36183c1070a062a03ec05f102a02a403e86a300fd01f6404807d013e1fbc02f881500ba200423e8b630f2a01fa03ec11f01c2017c40a87fd08e62ce403e8732823f017c40a80a910221a8403f4109855626542c881a905f625ba070c0a9013e1fbc02f88150ad215ac2b8857310221ff43f581a9055626545b985a5072102a604f87ef00be2054054881901c215a42b585710ae620443fe87eb0b4606a45b340e18ff2017c40a80e10fe60a04013802500520dea070c05d0c122002054c05f00f5027e02f80818be6205203ec9751065017e02e85fb1001017602e881d0bee205403f807d0ae61fac2b887fd0ad6204402e881d00be1a2c2d1863b00cb2d9c0d38a3080bb01944028027004a00a402e407d80ca20140138025005201f440a808117a6115a040c4f10bee021a02ec4f100ba115a03ecd0508da1ff4232805f109d0196032881500fa2024234800f103a00a401284e708aa009c02e407f8be2206203ec065102a01f440c807f17421ff42368d0480ff15ac0c1881080fb019403dc5f110290196007881d00be155c0138023005201942458c0f09820e1403d881100fa1f9c03f855f0ede1b0c5b187fd08de0f0203fc56d16c61ff203ec05f004e26ac2fe8a3d0fde1fcc3fc82750ce501ee2608699103201ec4d585f50fdd01ee2fe87f30b6a09cc4ae809b088e009c01180250fce01ec4f387fc80f71a94260895d091610ac5e58421026a0e040ac4065804e00a4032805d80ba1d32032c00f103a202427380250052115a02fc05f102a15a401380290b1a164c408807b101221dc032407b80be20542c688110ad2009c01280290bee1e042af876f0dba27d440284f108ad01963fe84671671017e02f85f30fdd017e2b48027004a00a45ea84710fce11b43fe84650726251202ec9630ac1016e06b8098808b1044480404389c211ac388404180fe210404f8041174220e2020c07f108201944288109013e303c1c2895d013608f40d2883d00b60174021805f00820114152807b00fa02041d0846f077a1cec37080e1017e1f7a04fc07f144608f40d2883d023e01f40408845051a11ac68f407f847a069441e811f00ca214403e808100fe211414687ad0fbd01fe03288510bee216403f809f104a05ec42685b5056602a20bdc06502f6214203fc06510a2027c41285690b3601fa11ec82100ca21444f5829100ca2144249809f104a09dc149823d109a1a9415180a8847b016c02e804300be01040228109054a019411e885085270a4403288510926027c41282bd0c5a32042b4807f80fe2132148c06510a2027c41288410fb202a641480a904ef0194428849500ca214434c884d02f7016c02e804300be01040228109054a05ec42c823d80fe15b42e5883880ff069441e811f00fe020429f41a580ca17ec428411f80ca214408f88550d322134182883502f62164337899b108905ee03285f710a1047e0328851023e211433289ea823f0194428809f104a0f1441a89f1109a166c15c85b4821301941a54083891a251a039c79508860e544dd825a80cb019441880730106042441c811f10b205ec41a85f10be62154414868f032d05ee0d2882d062616240bd411f80ca20c40398083021220e40d2860d0c8a047c305410980b60174021805f0082011415281a5105a027c4128109107a180442c8327052621342f988290be20a9c42a410980b60174021805f008201141528571034a20b4306809f104a01ec0408447074217cc236860b078620a432287331446283c53d8af9108a05ac4104083810620d436387b2810717ac13b884c80e717fc42c80730cd20fc2039c605107a01944188083107211b403987850dda0d9a039c5ff10b206944168605107a11b423f87a3143e2114193807d00fe0424395835b106a193404f882500f602044a98b3d00e6113441083bf0f1a1cdc1e1856902921f143b9408380ca20c42c481a5105a17fc42c8605107a11fc3d1894a80cb01941888083047a20d419a88590a3a0a4442682931092181424d883c852301940418311047a20d413bc5f1136e215211ec109047a27ec0bd872b086220e211ec6850cf21a0c266417b821227ec395847f107a047e23e852481071194041884508e6149441c408388ca027c4128525047a))) (q (q (ReplayFast.packedGroup 6 0x21c2fd85fd0bf2172c2ca803f02aa011400181ff00ee220444188850ec221720ffc8ed11f6241c43780bf08de0fb203bc5f90bf617dc03380471336122c354862d0ad2172c2ca85fd010e00fc0aa8045000606e404a81ff023234642a2852707ae2c2a001c08710160a540018092808b011441d40038372021c616866309e2000c4778c4f08de01da0ffc5cb0c5a15a402380670bee021c2fd81b9012a04644738869050600cc2ad80670bee021c3b889630e161c743d281db03ba033c3258193044a0444188855305d60dba08cc4f103fe23a44358bd315f1025603385f718aa021a049c88b0cc6223a040c88f0cca221a023c0810bf617e403385f70452024c260867b068a011c3dd81191202245c629888f133221d423585cb123e23cc2ba8094823308a404085f70bf217ec04984c10cf60d1402387bb00ce021c2fe866511f2221c51982b30ee21c7408c8647030a26644364185817e0a0c13341198566258c3d28093098202042fb8087045219ec54483450486132432f80670ca629a4188811105aa04641748184856702042fb80870cca17e404984c1045219ec1a280470f7617f465081578b9623aa023c229010217dc04984c10cf62a241a28243098a197c31186270926123c58c804b02ad010602086b68047008c02080468553008c02085c0854f008c02084ee854b008c02089128547008c020862a8527010401187308523008c16d408f80460104047428d804601041cd40638046010403141278046049a063c0230082031a13cc02300820d0213bc041083502c602080b084df008c020887e849301043434235808208d211ec0230082121210cc041064506b6011804112a90696020802317890686020848682e7008c0b941978082008c5a24001804600020c5c0230d65060e0118041129105ee01180410db5056e02080230dad056601180410dbd01260208048823f0104368411780821b3a086c0410d9903e6020845c8193008c020873c812f01044b04095923e24044798875017e1f82049c2290102197c2fb85fd0b96024c33d83450b1a264c04a8627012e110c2598395152203244f9896f00b2080458c40c98262044c08683cb06ee08641a64097812a08a404085f7012619ec2c684390a9a34c42d285870965025611480810bee024c33d858d068a264c32f843f0c5a12cc1578b7a812708a404085f712ba122c4fa84b312fa024c09789f3061102062fb85fd010213044ae8c0f091612cc67e8119012e004c1058209059a27d44d0897d012a056c0c8409781021304259848b12ba142c049c12f1342149c11d80948103172c2fd85f90bee08a40ac80930b4e082c1048c51012e095412d8625055e34c41c68080812f17ec2fb85f918f1024e0ac82290bf617dc68881ab012609bc2a64093823e056468881a7007e081c0d082010356015c11485fb0bf217dc04385fd148e0e3421a843b012e0b4c04c80f916321884049899d0969024e2fd85fd0192264c04940f98b7631da04bc11f0bf617e421d8435071a291c0ac8d11034e00fc0d082010356015c11485f70bfa025c08b817b11920aec07c417b91be2c6435389330bea1aaa08fc1591a2206840d581a7045217e42fb80870bfa047c259838d012a046c0c1843e82b308a42fc85f7010e17f4544815902f6344408f84b3072a0e3402c858701ae044c21f819d03070444249889082f705642fd8a8902f612cc1ca838d0a96004c02c861f0c4e124c06b81130a22019c2fb808702220c9c2fe8c7d0796064413c8d2e82f7056454484430f7a10f20acca8902b212cc2fd8a890026188c3138a9f02f6110c04a8511158612aa0bdc3950a962aea0accd110346047c52384b3071a035c286411f8f121532085c8d5126e219a033c5fd00ce22f411485f7010e17f403388bd0d3222e40858d390cde1f1445a410b8bfa17ec45885f7010e22cc2788b8500ce22f434c88b90bf219243d18a6b0b9622bc1d0856d116d019e2fe8067116a17ec45885cb115e2e142fb808713ae15d443d8c911a55019e2fe8d2b0bfa019c45c80e18916140c054c58d00ff27cc28640678bfa17ec4588b850bee021c33185cb115e284c45a848b00fe224c6488503005e149c43081ab0ec222cc260895d181e27d468889a100ce082c040c06b19fa17dc2fe815d043a0b3203fc5fd0bee021c2fd88b1170a18bc2e588af142622d424586630496020445984c112ba303c4fa89a1072a01fc325864909be12bc4be80950b0e04bc11d830f10b501fe2fe8b850bf622c42e588af0bf215b41d0807e810317f42fb80870bf622c45c285cb115e15b41d086630bf21ee403fc7a314d622da03ec57513d901c6352858d00e217ec2fb807f0812145403e407f8a6a04e427d8bc300b101f6352858d057e18b434c85410baa153c2fb808700fa036413985fb12ee081c42d807f111e22f448f86bd15c901fe13985f509860aa2038c5f700e101f644c85f511e501ee0dc888e80bf25dc5ed402380be2054011807e80bb06ac4e08552804b029408581408047008c3fc805d101a009403d897900fa204435081950afe268c58c8643048628c203ec0251012017c40a805d101a01ec4bc87fd08e6008c3fc86810aee17cc59c87ef0e660bf43ca899718862624402836d103901ee012880900461fe402e880d0b46204403d868f103a) (ReplayFast.packedGroup 6 0x23fc05f8b170e361b743d8801d122a30c42954003801a011c2fc891f0006245c03b85f7010e010c60685fd0d12259409440478006011c0408d4c808f010c02380811a9d011e03b85f700ce021c2fc8a510f46284404080470bea228453d8070808f020402385f51139020605085fd000617dc02185fb001a24cc04080030bee010c0068077181a019c04385f910ca21bc436831d12ca172c085408180ee000c2fb800d008630340238067010e02fc04085cb022202fc46d88eb063a231a040c90506fa236203bc0030bee00340218c0d008e17ec5968067010e23e449c88d7142e1e9c558807710d218cc23a808080ef17ec0068901008e000c2fa889b01b22da45ec80ad048a3342021c00d0bf6010c480807701b20aec5b48119161501de02180770bf621a400689010bee021c00188f90cca011c49c8b2d11fa1e0c040c5cb11cd01de2fd804300ee024c44d4077808617ec00685f51201010e2fb8047001a17ec00180670bf201dc04080a9123e245c076849310ea172c35e803d01c2010c0d783d50cf61d9a076c003001a02a404085f7008e17ec03385f901da04a62e588f281db245c48f83b714f628443d1812901c20ae40764129922e0aec076c7c90cbe19ec2c6862c815317d403b408180ee011c00685f5121901de0238077113a0204049c5e3015102060068047121a17e400189050bee17ec2e587aa80ef024c2fb8047001a021c00180810cf617ec59686490f46284403380ed08ca01dc3d8846f02ad01de001800d0bee19ec15785f9023221bc64880768233306c60880ad0b3a25c2076c5f7008e00340438003010219ec2fd8b2d0c921e8c50880ed17b202b42498a2519a103b62fb85fb008e000c59685fd0bf2172c24c4081855e141435382af0bee011c00685fb00062cb404385fd0bf204640408665123e23cc4b68a110f46194c1888cb30b1a0b9c167862d03960dc40768a90810317dc2fd804700062cb403385f9122223ac1d081290e9a258c040412d800205ea040c0030bf2244400685f7010e17f4648808114662d7a094c8eb0252244208cc5f7008e17ec0018b2d00ce021c2fc8119122223ac32487a3142204a643e84f510d904662fb80470bf6019c04385f9023213d40ff41198bee011c2fd8003165a019c04386490f4628444b687b109ea219a049c5f7008e00342fd8003165a019c04385f9114e227c4508c730126046444c896d14221e8c1b641198f7e217c05f811188d60fb2049c0030bee003445385f91142227c04388a3142601c62e58898801b17f403885f70bf6011c0018b2d010e17e41a286490f461c5c049800d023204a4088893f11f104a61da88fa82231e8c34c8717001a04442fe85fb02321b643d28ad90bee000c1a28067010e172c577810b11cd046624982b519a22f6431c8696812717f403885f70bf6011c0018b2d010e17e41a286490f462844033812901260c7463788db12da0462049c071025217f434c85f70bf6011c0018b2d010e17e41a286490f461c5c03388cb01261f34488889f11b61f5450c831b018606f40df81a10b962884475409380e204a42fb85fb008e000c59680870bf20d1432487a31422024c46c88dd14f60462049c5fd0bf6011c0018699119601c409485f7165a021c2fc83450c921ea436287a715621e9456c87a30e2e019c09687d1120e228418d82750126172c476846717d62b1c25c823d0a3104b62fe85fb008e000c34c88cb0bee021c59680710bf20d1432487a3142204a44b680670e2e1ea436285cb11d20ec43e183eb063609d40df8093025a09dc0ad83d9021a08f4170412d808e0f7c47441298d3217dc2fd804700062cb404385f9068a19243d28ad911f223ec47e85cb15de239a08cc5cb11a902564b6889881270b8c6ab40718d3a011602284d91462268c2d7863c808b309431d402f83160432001c0470bfa17e424580030d4a172c2c6802f0126011469d85b9071615342a7823b071a080405185e700e210fa022c093008a00bc001858d0b6a09cc2e586a50d32122c02380670bee021c2fd85fd007a0afc0f689f309a610fc10f813b026a150c29d84230bba137c28a81e712f606bc40f826119261c6c2fa86dd0129024e02285cb00061a6424580670bf617f44d987bb012603860aa888e812b226c44e885f118a2262049c48b00061eec2fe89b3008a00bc2e585fb0d21011601780030d3217e4328402f81c2000e245800317561a6c268812d025218ea001c5cb0006011c2fb80870bf617f42fc8309005e324424b82ca805f000c2fb830900ce021c2fd85f9005e23ec46b8883063a1c92017c5f9000617dc04385fd012600bc02240778b9617e469485f7008e019c04385fb00ee046404a402f800617dc18485cb0916019c04385fd0a0600bc12b852706be015c1eb81ab071a2acc035881f1a5e2cfa049c5cb0bf234a400185f70612011c03380870bf618843128093190a01dc0ff8c55023306e408c40938bf217dc04385fd008b1a4c2fa83888007011c03385f7010e17ec2fc899b008a0abc15c82bb0b96000c14a81fe800717e42fd85f7010e011c2e580771a52019c0aa8003012505564808d4111e5024e2fc85fb0bee021c02385cb00ee019c0dc8d290ece315408c8b0a80ef220c0498885111221743b08880808b122c354862d0ad217dc023899b00ce)) (q (ReplayFast.packedGroup 6 0x15dc11081131485046632788a8806f1a143d1872b0e4213842f989b90b46209c3db88a308321ee444c88a9009a04bc055885f053200dc44989e9112a04a408d82910dba0d6c3c7811880e71a143ae8755002613842f984a70a3e146c07f816702e2103c039885f0f2a05544dd8641137202bc0a04155872a16b41fc40738d0a1d74270851b081e147c0b38755094e03fc2f980730f6e05540ae816513720bdc064889482cb28c41a787a30eba0594454864f15da0e54675416594620d3c52488a317ba22641c9849119d6111409d830682bb1edc17a8197112905562f9875d0d0a147c0b380730a36103c3d181550b5e19244548a4b11462f7444c839312f2124431a88a11276259c0acc9af02af0e5c4e44155946205544dc8059072a0fe20aac0ab028101ce3ca8329015a0e5403989bb0356301209ac681136211cc35f405d80ba1e8201bc171050202fc3d887ad0ea21b7420c86e10e3a1e3c07381a504ca29c436481d7006d04a63aa872b02e22e041ac835d062e08f208dc01f053205c411e835b05220d7208cc5c5047a186c18b810506aa0b22089c1690479030608681f303ea056c060818a822319243d28ad9013d042e16480ed8946032206cc7a10946017637b80c8802717cc02e801301b2131c25980ff0956137c37f863b0d2a03b41ca83f917ee0dd4294840716f6120428740ed801e22a4263863b0cbe310c16b8c6b15da225c327889506322d3a06cc01300ba17cc44e80d901c31e5421e8443015e14342a981ab0346094c02c806b0c860fe44e485df078e14dc202843281b301742f9889d00261e54407401380ba17cc009889d00eb1e5441340138be617c4306800f098e12ac25989b90b5e168c61b812f00260214221852f0726152c30380750c1231da02ec5f10c1a3164486800f01c2036402e8c1d10ae27cc0e785030a9625aa02ec5f10c1a316406c842f10ea017407080ed075623cc23c803d001e317432587a30f4a1ea450889cf15b21b1408589250aee339406885c903520c84139877c821717c43068c59085e21d407683ab11e611e428b800f18ba170c4f985a70b4a02bc0e785031666152c05088d104b20e7424181f303e2096c64f827302b60b5c4718abf0e1e05d41ab40d980ba0384306800f18ba31942f8891701da316432587a30f4a1ea450889cf15b21b1406c89f30b4e169405781cf166610fc1c9854b11a21194479825904b6327c13982d711c62afc19b888f080621d206cc60d001e317463285f1122e3164492809f11e62d8c1c98b8d06561194221890118a6113c06c86fd072e0e1c03540ed8be218340078c5d09820fdc264891718ca27cc492864b0f4a2b6404f88f307260cac37e40e181c212ac02e85f10c1a316426f80e1021634440d4888f0222044c05780ec822718340078c5d0be2316421f844308ca0e4c1ca88f300b22ca442b88e30c9a0a5c15b411183460944127843f08860e4c1ca838d00b2035c02d814108b603ac298849c821703843068c5900a603b2070c60d18b22a240d58d1080bb18340078c5d0be23164070805d0012321c659829d165203b42628a89035631a2076cd110a1a06ac52389ad0656016421e83f90a5a206a02ec31100ba12ac67f8a8880bb321c659829d0956017454440e18c1a316418880e1059a002402584aa81c318340078c5d0be2316407089f3190e32cc076810b00ae3552085c5b1041231a2076c3f50a9631a2070c055015e073c2a58bed193e321a054c5f30be21924200864b06220544109815903061cfc1f187b9014202a42d689b90242045c0f8832d15da2814168889b113e04bc04440a98f9a11ec3e340a1920211ec48b4093989a1e94109864a80eb02bc03940698b2e0194026401d8b4a1552004c08100120e541784009803a0b341358008803b028425484b30236068c12a40098142020425484b302360074054800f0226137c049806900ea03840048cbb04aa13f4206840b15e6311c2b381af059a0c441b1836516363174042864d0f461c5c2f8887311fe22340c288ba8013063c0cf8059059a0fd40fe8331177a242400440e183360be203ac01d001e182a034c0a1010212a4259811b003a003c08980ed059a13dc03a809300d2003c305821d033e01641c783f5075e0382076c00f02b903865de85668153003c608842f0b66201c0ae401d814212a4259811b059a141c049801c810302a427e850709520284671808101b3068c1958550815302a461d845905a610f41778a888153024c00480a1001e201c260844300d62cfc0e381c90c15028600780930152137c1c681cf15860024680885701c2201c06c8ba112562384478838301420ecc02c8acd032a2234491857b0a650386230838281b3024c1c68ac301b20024680800f100e2e84070860707660e0a070c38d039e003c3058acd05860f5c02c81950be2021206cc42f1856143a054c4ab151202861c68d311392158c07b4093905605945034077839a0bcc03b408795da0e542a64071919e0734125807100ef2bb431b839500ee26b42a64071898e18bc03889b90b4602142584081823612ca03bc00f18b201c426381cd18920bdc57682f50a4e0e54297848d061501c66218c5880cf245447f8ccf09c2003c485404791fe1f5c43987e3054a13a2021cb2f111a0bfc45d401d80d22cfa006c8730c0a) (ReplayFast.packedGroup 6 0x30cc00280ff0129027e1c98552812f00dc1c980130aa617c44bc891f0c1a316401c888f0ae60e4c0d581a300b20f3c05787ed1202110c2328489092204cc48b8ce50f0a283c6198005012b0e5c05980759392026201cc1a90b2e2d9a01bc5f3006e00e41c98075133e227a03ac07501c100e643180370be6227c26880950c8217cc01b889f012a2db4454809710be22643db80391372168c09088a30aee027c3e288c2813f19a400982990c361e343c28ad9132e08c418f8181052502562f9809710be00dc44f88990f6e00e400980951372168c09083010276228c44b808907be0f6c2bb86830532226c30d878d0f0a2b64507801f047a172204ac5f3006e227c57a88a910be1344009860d0f8a1c0c31d88971146302c14c85770c361e1c3c286e5132e027c5768895012a193a04fc39507f214dc02b80550a4d02562528094812f17cc01b889f091a1344041843d0a8a19042f98037113e1344246843d010615141ca8237014e22a404f80390026268c576810b094a025a04fc65f0cda190c4d188c2812f262c2f98083046e029c45484d1091a10f41ca85450ad2269c3d187a114d6273c372861b012a190c3518c611182161416e8ab4812b0b5c4d18823059100e601b85f308ca184430c80391132227c236847909a2226c42f89a1087a10fc04180a3014e152445486090f8a224c30e804f9a5e064201cc4650c1a1e5460d89a1087a10fc3fd8513072a02bc03589bb1372016428681a305ba168412a81e3041900de2f9860d0a2e00dc2348473007231d43fd88990f2a30ba01cc4650be60e4c5b1844114621e5431a8c1f113601cc0514037802617cc01b8863113600e4027839308fa2e3c61384411462228431a8073012a228c2c7884e812b17cc051865f0b8615ac04a88c30d1e22a42718a4d0c3618240a940958a2e18341a786010d6101ce1d489c8809f00e432f85f3006e004c431889b0f6e226404a804f0802128427184e51152046c3458897114615dc039865f1156186a039c4190f1a1e3c56c8ab10f5e09e2027c5f3006e218c44c80391136025c02786a100e5013e2f988a91132197c455804f0c0a2282027c571009d025e2f98013006e218c44c80950072197c44d811b0d16225c45188ab0aee0f6c1ef861b026a273c25e8128812b00e432f85f3006e004c431889b0f6e18344dc85a30242228c1ef83db0aee025c039868f112e044c4e780950c35025e3db860d09c61394454868f112e08f461480958c1209ea01cc5f3006e004c431889b07be0f6c01c89b90b46136c5c78899012a138c30088a8812b17cc45185770d02136c090889b0f6e18fc09d8301087e225c240811310be273c4f0407391461a0408888a8807318f42f9803710c6226c01c83951346225c342863b0be62a6c44a839513460b5c25b8a1d0ad218242f988970f6e004c44989310626186c3c389cf0dca065c02ec4a5059100e631d85d9146100de431801309c200dc508844f06fe0ffc22889cf14d617cc04f815d115219ac02e88a3007201cc04a8979113210642bb866b152d02562f987b70166228449d861b0ab609cc0d7809711260d8413840738be60174451801309c200dc50889cf013e0574454866b0f6e113c1cb89c906fe0ffc2288a6b096e28c40fc8073114224ec4b687b911321e843d383930dee2ac431a84a70a3e146c045814b02460f94124407389c225e444c89e517e901764db85f30026138401b8a11139e027c0ae88a90cd601743208a3100e622844b688990b1e019443c86fb18c101ce2f98b5100e6069c5bb887880bb17cc454866b0026138402e810b072a0fe40ca8427012a2282085c2d70be6225c45487b700262bb444a811906321e8437286f7021501763db84b709b22bb444a805d023105762f9811b0072228c5258a491462081c5a888a112da22642c78b6682371a3c4c4863d018313644d140398d0217cc01c897900e615dc44c40398be6225c34085c3089e0e5c450893b12da318453880391131027e00984e1006e2844227845106fe0ffc4dc8121013e0bdc2f988950f6e0304009409f8be6168c45186811372136c09085af0b5a1edc00984e1006e2844227839706fe0ffc22889cf14d6145c306811b11521ee43d28ad9013e22641c980c1112a2b8c16686b105a60cbc2c38893088a02fc248885e81830f6c0f880c0823717cc26d84470c7e1a3c44b85ff12762ad46308a7100730e4c2cb803910bd01ce306861b0c0e09ea01bc01309c217cc3d18037118601cc08d89b90b46136c18088a30d02192451f88a88237004c27087a3006e230c03985f30236268c26c8989115219ac324411b80261e8c01b88c300e617cc4db88a30d021ee45f888a880e71e5417e88270c8100de01b807313760e542d680e080e700dc0098073097a0f9c25b86850f4613842f9811b02ba292432488a882bb01cc25b83e7002612f401b811b09c217cc451815d113225e449d85f312f222841c982d7096e1a141a7875d135e0e5c0b2804d0b2e2d9c01c85db10be33ac0b88b0e82cb1a141a787790e5621e45988c2082bb004c27085f307be04a63db8112823717cc3db801309c226e42d1813b11460f7c0268113113100de0098073097a0f9c25b86850eba13842f986411372168c41387b711460f7c0898899009a02ac42f8171006e148a089c7790eba)))) (q (q (q (ReplayFast.packedGroup 6 0x31642f88acd123e02340d4851707ee012c5b588bd018e02b443a828701a21e344b1855b0ab206bc1cb8b3f0071031e2f8860d18b22b3448f81a90fb6097401d8bed11c6031c468407d835216442a840238096110a00cc0370be200d4479860d18b20064011806300fa169c054c977088501f628b803b0be2183462c808d111e110c2208977091a06ac6728b510f1a247c4b1807c80931694267804880c702bc4f98553035625dc02c804988520fe2011c0190be200dc447803511e6183462c8385072a0e340318023013602b421d80af087201ac43a8ce513e6016428681a300660a6c3c687850f1e2d4439b89970dea247c5a98b7f01d21af420781670c0218242a18c5d0bc2323a011c01900c6183401b8c590be20e541c285c3006a00fc447851711e61f6c00985f3015221d4672803305361e343c287910e121cdc50786c516a62dfc1f283fd083a1d043a187450dd2037c5f68c9f11a2238c02481f90b4e045c5a88023123e317430086bc80931f6c02f80591202048400f804902b60c540ef40df8be20e341ca888f11e6183462c85f3032606ac0d1884b01be017c02c808b0422240409080170aca056a054c60d18b2123405481ab17a102a62f8888f0c1a31644218bed04b6327c45e8ac111a20b5c4718abf06261e143c889530d8a28ec590835880c7183401b8c590be20e544478517006a23cc232861908f221d460d8927015a16e415082ad12ee22f447181ab16a22fb412d891f11a20b5c2f7832506261f2c38a871707fe089c372872b0592018c1ac403b8be202842204039939201aa00cc0370be224944478517006a23cc3ed860d18b2004c1f083df07b600640c981ab034625dc4d5887508f2212c672878d15b21724117820f031a00bc21e84430142026c1528816805f0e541c68059011604840174019806e17c43068c59003200e4232848d19ca1e3456c8d5912d6154a01cc019006e17c401a88f300721fb401d40398be2183462c8395007202a445e884310ea11e467240398f1a00e456c80591ab202bc64f40a98be2223c142860d18b20e5449280d110ea02b412d8c9f17da0b5c4718d590fba234201cc9250f1a2b646ac85c916e6085200cc01307c200d42f880370fb6183462c85f31a3202a41ca838d00b207e4105825b013602b421c806b102e21d401c8189167e22f40d780b71096062c3808018815300dc68c801307b60f842f88517006a23cc3068c59011a00ec23d848d19ca1e343c28963132e250405480978bfe317201dc5f1006e183462c803511e602344928039007622f2046c46d08f224046158874807717c401b888f050a004c1ef83e1006a23cc3ed860d18b22afc3c68ad912c617241178cd9041e247c4a2887500762404220809b075a205c03580bb016e0624096403b911e23cc43a8033050a2afc3c786f50f0a283c3ed801f017e0a4c40b812501cd00e62f8888f11e6183462c884310ea11e414d8abf0f1a2b646ac8c6900ae149a01ac5f1006e183462c8013072600e404b808d0912213c2b485470b1e160c2cb8945123e223c43a803b07be0f6c01a847119ca1e341a48ad912c622f46ac855918d20e5c23140358be2183462c8489109e165c44785470726251443a829b0b1e160c68c891f124a15a428b83b712021104293807300ae01ac55d8b3f035e10543b88a6b0e3a1de46ac85c90b8e083c14e8035117a1d044ac8265029e056a046c097007217c401b83930c1a3164009849f122e023442785690a8e163c2c1859702222614056825b00961112088c88f123e24943c6878512c6265c66c87c901f7180c45e408d806e17c448b809700720e4c3068c590026127c232847d092224043fa808d01f6085c447811109aa044c2bc8925088602bc4f9411380760e4c672878d0f0a1e3c56c8a0f156230cc2918397081e0f442c78d58822317c4447860d18b20a7459489f3124a15e46728785132e1c34085c60318b903ee2f888751202183462c88bd06720a1c05f87510dba1b8438e878f04ca186c2b48443013603942a881d701c306a4447408d8026127c01b85f108fa1fd4480849108ca245c04b80390c1a316425b83f7086e012c26e81210266038412e8c17164a0232070c5f1122e183462c84d501f61d74508825b186600140d18094811b17c401b88751202183462c80130be609744478c17117a0ce405f87490ea2284436e86f70dc21c743ae878f094e098c5e082650a36186c0a681d707fa03940c1808d1731025e01c85f1006e0e4c3068c590026127c3078613012e110c22084b707ee012c23e848909222bcc5dc87f509ba0974099888f136a0f841ef88d1182e17c443a89010fb622f419c80bf0e921d4437b871d094e0994082810703620a8a04bcc59015e27cc60e8987187e122405688751862213c1d5891f0a8e165c2678c69111e22f40dc8a750c021dc450a8900807300dc1c9860d18b200e404b809f015e337c02c409f872611042448bb3187d025e02b8393176630fc2448977087900e62f8803712f2247c3068c590072223c2b983930026025c02a8057013e068c1e7890101c202b4035887513de27242388397079233942938785122e283c61940e18be2183462c805700720e4c24f809f03460f3c4808979123e223c2b98443088212dc26784650922245c3fa8ce50f0e1e1437b8a0f094e) (ReplayFast.packedGroup 6 0x2fb4467831300fe23fc03687530072017a036c013117623c448e8c4103d209cc15588e10352248c00e805117da233c189807f11fe013c48a806d096e2f6a03fc3a1068d01b60098c4103d20aac47081a9124600740288bed119e22ec189827300da105c11281e7035e015613080550e2901b64678c41055605e4470404f80262384491801d188201445f688cf1176145c0b8804f02f20b9202ac7990a710146057896e803b0e5400e404f91c22cac318800f18ba034c3974049967e01aa01dcbed009e01aa01bc74b14de273201ac7ed00fd006600980031251004e30685f1002600dc62c803511e600642b4860f0c2e18542be85770ae2223c492891f035202c40ca8b510b4e2b3445e89f300da0e3405788e307c20f7c1ed840317da096c43a803d11a20b5c189803b06ae0d6411284d503ce017c0d781c312022b9c0458cbf0e2a12943728218807722f447188d106261f6c39587290e2e1b9457382c903e206340d64019802600dc2f88019122e015443a8051117a00d4479847300920a1c30d8785141e1ec44cb860d01c200ec35640e987fe0ff41e140e1806e17c40098019122e015443a8051117a00d4479847300920a1c30d8785141e1ec4480849f0c02254202ac5f1006e014445e860d18b202b402a8273050a038412c40558032004c24f80370be200d407487f51202183462c80ad009223cc48b84730c361e1c3c286f7141e0014619805501660e5c46189c9055a2ca45cf808d0132110c07f872280ab00dc2f8803511e6006448b84730092186c3c28a0f132e004c24f80e900a222f4306874b18ba01542ff8cc081d3183462c80ad17c612046178395071a095c26e82b1027a04e401f81a3005a03d202ac5f1093e18043fa4051809200dc2f8803511e6006448b84730c1a3164009805511c603a449280fb015a01444478297131d03ee471891708e621d426a82990c361e3c558800b09420882074c603006e17c401a88f30032245c239804900260154471860d18b202c444782970c361e144cb849f18ba254432440b18b22028614f8a3680ab183462c85f1053a2ca403d839500aa095c05081950c06317405880c78c121272058c8f3123e30ac3a740a18c1a31642f8829d165201ec02a8395088612dc60b82e711a20144447825f11e6245c239849f124a22b43018c5d12a204d44d8829b0eba1d6c3af875910ea284437b8ad9132e30ac2538b3b09d613b448081070162001203dc76d18d1015630185f10c1a3164056849f0c0e18243b34049803200dc3068af30c06006430680370be200d4479891708e6004c24f8049117a2ee45798c3f11e6316430089010fea0154046844309ba065448f810900f6175a02ac901117a2ee457988f318b201540298343111e2dd443a85ff145e247a048c05300aa11045ba849c811b0e545b98ced00b101262f88037117a00643068af3187e00d44798c59015a02bc43a89f3141617fc447891f145e00ee3008900803300dc2f8803511e6183462c801300321844309808d111e012401d8395071a028404d80ad015e01ac43a8059031200cc04889010c02215c5b980c6812317c401b8875117a02fc04880e4818f183462c81a3183a090c4f9820c8143028462c838d072a22f444788f317b624040638c9f16e606ac0d18c6300b221d40bf8141145e043c48f85ff18ba13c40b140c781422f6c62c8857135617fc1a840a198b20e5421d8977067e06ac5f68c9f10ae261c5a88601099500ee04686130c22145c2f880370c1a316405080c7120200ec03186011839031e01b85f10c1a316445e888f006a23cc074809b015a031c43a40918dde024437640e98c1a31644bb81ab099e11043da848d01a3327c16140a18be200dc046888f0c26184401b8517014217c445e803511e6183462c89ab088621d404d80c7806602fc07287130dde1bb40d8809192a6283c0484049803200dc30680c70c1a00dc62c85f1003202344478611006a0344074829d165201641ca804881d3183401b80190c06215a06fc0630885034662c80570356169c4218c6916a2215c48f8553070a21d430088f312021af4199408d806e183462c808d053e28dc2c880c78c063072046c60d006e31642f881a90c22145c01a88f3002622f401c897702d621d4063807d072a016403780af11c6096c5ed8bed05ae2404468808d197e0c4c38a84a5097d031e2f8860d18b224944c3806f072a2b34050891f017e2b7452d8a668073014c02b8c590352197c037816b130e00f42c889f304822d4411d81e703a2179a00cc0370be200d4479860d18b2004c00c81a900720e541c6806f11c605ac43a84790532186c3c3878d0f0a1b944b1899712a6283c063890101a2014412d8bed117a0b5c46883130592129430086ac81a300dc2f8860d18b201ac59f81af0386156c48f40c7806e17c43068c5900de238c43a8299006a00f40d4808d013602bc035805903120244545829f0382080a048c447006e17c401a88f310ea11e43ed8013117a0ce405f84a517820e640488001054d02360d4805117da22f431488d08073183401b8c59003206a42a980370be2183462c801900fa2494566891f006a23cc04681a90a2e004c24f83df0072028456e876f12c61b743c6861b04e6250c2f888f3123e0e8422388750ece2be407d40a18be2028421e40398c1a)) (q (ReplayFast.packedGroup 6 0x2b4156825b17da23845e7820b14060c3409888cf17a212cc48a8b2b0e721e5c29c402584e6068c001888d0c0e22ec30288ff10e6144c16180bf0066327c04d80250e25005e0e184fe8003004c0018017010e168c4918001005e2474048839311e215ec44681c30a960642048c017010e26e426d80950c6e0244169812f088502460098017010e168c00189b909b615a42a880b1124600040ce888d0af623c45c78189012a197c2d78091114a233c6aa890b07c20f7c1ed80a10d4607cc02384910fe102c600980030002005c04385a3124600bc2ff891c805f15b42b788f10b022232000c017010e025431b89b909b6004c00180c30026000c04a801701621a3c4708087001e242c4dc81210fae000418b831503e20a4a000c0130006005c04380b1001e242c1ed80950d1e23844dc802f012222943eb81f103ea00040d689348163004c00b8003010e26e401780950cbe136c04888a50fae24ac05888e1018a233c5a680ff0966242c0f883db03ea06b2062c0130006005c04385a312460254358899f11e215b448e8091114a15a4041892b1372136c5e68607121622ec069800c8163004c00b8087012a18dc32f80031372136c3518915003219243d187a7156202c4061c8cf05a602d609786b9021d02c60098003002e021c4dc802f012a197c26d82c503e200041f383db07ca242c28d846502bd00be26d837907c220bc4854001802e021c4dc81210026000c3eb811f03ea07cc16284db0b5e00bc0008d550886242c04d80ab052606b436a80b510e5025604380171372136c00980030b46248c2d785ad01221f5c61b8ae31216233c1f083db012a0e4c478856d123a00bc57188cf186e242c45281890c7e268c2ff80a191c21f5c4958c0b169a07c40d64095802e021c4dc84db012a04ec31f4095810e005c4dc84db0885021e00b85690df2004c00180a1119e005c04384d1122a131c485863914620244452856913de153c47881a7111a15ec49189b71496238449582d9012902862b48017010e28c411d80130006131c485863909a2136c04888a513de153c2a688f1034e0e3421a843b111a00fc16982cd0aea15ec08a83110cae2474491892b0c0e26dc45d82c1030e03f40064087802e15a405080870c81028600b80130006190416b88cf0cbe024445287d70ad227bc2a7854d11e20e5407889a310e2081c09888e10966242c050891515ea022449588ff09e21ee406c8b4c81430f6c1f080130006238446787d7002e0254495868b124615ec446819d005f07c40fa802e812b004c00188cf0fae0c6422584e30f421b9437b80ed193902464318016811f004c47f8873017e238413f891500ce08fc3f181710f621eb43a883fd0dc21c740d28c0280b713642d4838f12fd006648a84df09c6293c4854017803215a40018c41002e028400180170026223402d88f10aea023a02dc0130006223400b8019188215a402d80af13de27cc491856f011f181c48e405b8026000c00c8c410ad2213c2488873091211f403388ff08ca0e4c00b844300b606ac0d18a8900ba153202fc75d0eb6284437b8451119a129a02ec4b700262454620804b07ee305c26e88e10ea604cc0b8851f0eba2844227809508a1016e1c9844316ce0076025825a802f00640018c410ad2005c01d8011003900ee05682b10352096200ec013000623c400c8c41002e02b42b4888d0af615d4491891d032a345c5e8801d16ea00ec2ff86ae8077086c58c82470859007600b85690026000c478888d0af6248c00c8c410aea247468b80ad003a2f440ca8059007e22ec2a581cf1856242c47f806707c20f7c01d88cf1822344c2ff875304e631740698be7006900ee6208c2b00ce23fc05684430272073c595890b117600ec189809111c100ee62080ad0fae00ec38b8196807700d413981d501e602cc134403584c2098c0d881b501860314020401d91e222342ba891d0af6248c0ca85691882345c02c8121015a22ec3eb855117da09641c688cf04e60ab44708acb027a0c4c0988bd1122a1d4c60d8465090203ac47f8067013200741308025835e2cfa00ec2df06261c5438d87990dca1b745588539074e2e4420984bb011d005e00980031176006462085f50ad221cc00e888d002e23c42bd8575124624740ca8d1700b202bc00d80d104b1006e62081951a2e016405785130026068c01a838d0a96017421f803b08f617fc62e801b0dfe05dc01282fb05e22f3c26b401b917621cc47f80bf003603540698bcf00b608b4485405d834600d41c681951a2e0164057851309a62a2409980990bfe2bcc30280d509ae05841b94035832a345c02c80af006a110c269803b8c0a127200bc28300261f5c2b48393109e11f4244846511fe245403380bf14b21d44370871d12b609945e081b90362075c48e8b6f01ce03941118551019a05b404d81a30886022c544801712161b9c0ad83dd0315007600c8003188215a40d4898d0032000c62081a9002621cc45d8569007a0074566851312be0e541c688e10c0a23fc01d80511a2e25bc5f6825b140604c446782d7062632fc31484df0e2a12b4372805d121500ee001801909e6004c47f88bb10e6238413f8c410a2617fc62e80d3126e2b1401d891509be32bc26b401d8026000c4788019188206a445d8569123a07a42b682730556248c470801d00a2) (ReplayFast.packedGroup 6 0x4c003891d0002078430081991256034c035815708bd003e0098393072a10ec4e088f104e6003c09e8bed193e096c02c88cf05ae07e4006c863002600244858007123a00041f083db001a22ec30186091256215c2cf88fe801b23843eb831300222b4449588570c961e844ea86e5037a0032008c3a1062601fc192887300762232007c9c104e60e34009839311e210ec1ca80091216001c48e8001032606ac0d481a312ee0164446891502660264059826d117606e413289db0e3600cc36e887314f600b447f4009800e03dc0078c5900121324262850d13e6012c01886fc8013003c62c8013000e247400084ab09be00240af8cc308ca110c1c988f115421aea004c0090955003e26384ab09be12cc009800f125600044318c370cbe008c21f84430a5e0e4c1ca891511e2004446780250b4619241e98922804b30dc32f88a501fe131c007892b18d62d344704011898e2f340084023898e12cc661812f002301dc4dc8c42800f004c003801100063164620857f0046242c26384ab0c0e0212011c5ff0046004c0018007002215fc4918585111a3164000892b00561f1401288e10c0a00be32a88fe8057004c0038011000615fc49589230b0a22342c188f118b2245400c866f0b7e1922012c7c50cbe302c31d80a70a8a110a011c0130022000c00385830b0a15fc011865f124623c462c84d1122a106451881f9096e22343eb80010c0e22ec02180250d1e24ac00c8b930c921e8c3d087a50e2e1bdc56c8147094e2cec0918292804b17fc358402398b2134448a84db137228c425b8923007e23c43cf80170c7a233c47082d7040e154c21a843b0c0e22ec160831317c216ac439401b93462bb447088cf063204745a040178c7a030431d40118006181400988ff002e21cc00880070b061614478888d0c0e22ec0118283017e00cc23280010026026c21b80e50e261bcc37681b10e6e283c0748a590732137c00d80348047005c00880070b06127400988ff000e00ac303857f0b0a005c00885ff004a25ac2a9802304b500ae0d58549015100960098873058601c412c81ab12ed005e00884930902123424888630026001c2c2888d0afe248c61f860711761194494802511c200ac0568443148e2cac00b402b88ca12dc00bc017012d0096009891511e2019c0568001055a09642a48ce3096e1cd200bc31d002d004643180108037004c14180bf01ca1c4c37681b5141e296400f84a50da60102008c0130006001c2c188f10b0a223400888730066144c00086070c0a22ec47f8283017e006c04d80af01ca1c4c37986ed035e06d40d8873712a6283c074895b14b20e6457c815100ce0e5c02085271392022c0d581908037095c21f844105860fcc2a48c9e8023004c00180070afe248c2c2888d125200040568927055a238460d84410bfe0fcc2a4892b17da196c467400d835a0b22003c013000617fc3028607125623fc45d800d1252316400380110292223400d8067004a318c156804b13821532012c8730a260a0c3cd8a59119e1d4438e895b062225342c581330a19006e4bb84d31a6210ec04640118026000c30388bb0c0a23fc2ff892b11c22f3c069801110e6144c05f8937045a2454260890a802312dc001801300760044446801b18ea005a00dc0ad17a2134c19f850c802f09f400988f111fe245403387cf14a20ff43d18717142200aa003c003001a316400989290c0e22ec30288ff0bfe24ac00b88e1179e034c00387a30e2e284435a8873007600444d5888d11e231d4033827d005d005e001800d18b2004c49480170c0e18142ff80250a260114040808307260e34035843f04b6023424e801b02fe30740a080b501ae135a041c54d1a6226a402c40818006004c30288ff0c0e22ec43980bf001a316428985ff072a06542218c1d09d2330c04084aa808b2dcc1ca855104a6110a012c0ad18c6110c1ca8b72801b005c00980030c0e22ec2ff892b0c0a003404189b7008a1f1449189150032009400888f10832021c41b854c810f197c0008013137218dc055817d02822bec05a88ce804b245449188ff125600944394083801a004c00186071176181447f85ff125623840418873126e01c44c089148107004c00188e1001a005c43188a50c0e22ec30288ff0bfe24ac008808318ea245400c884714a2204c3d180b31422113c1cb89c90146026422180ff072a2d34078810f119d00360098003002e218c45286071176181447f85ff125612dc26c84c709b628c4268890b137234c448a801912f2153c50e838d086a10ec4788c75034e197c02f89df007e248c4db80d305822f840064071802622ec49588e101a61ad438b87a31816001e50b800709be00d6255890a805f0e74015cb91006900963f18cf2802f00940098003002e223430388bb0c0a23fc2ff892b005626e42d184db124600bc43980bf00e20e4c427899f0886119448a812f0cde12cc2744071802623fc45d8873017e248c43188a512560004478852b0ba224543e288e11816197403884e8805f000c008808311e2174448a402b804a218c00b80030026181447f85ff1256181c4bc854d047600fc1ca802b1462016432f864115da268c09d8131026e26f406982c10966119448584d7077208b2012c0170006004c30288ff0bfe24ac303892918b2068c54f85510a9e0e4c1ca88f1004a))) (q (q (ReplayFast.packedGroup 6 0x2940c480a105a6233a008c1d3002624ac0028c590012242c003891d0fae00044cf8019001e190431f89b90b461ac4090892307b61e7465e834f042207ec11a400f8b2e136c4dc8064801b10642db400b837200da002c013000e24740008005001622ec00783ab11e226ac4398011111a06e4517828311fe2f6c23d80af0a4e1804495800d14ea1dc438e8959019e0c4462d88ce801b003c0028013000e247400588bb135621cc1d588f10022223451788ff17b602bc23d8527035607e421e839505060b0c5658ab305ae003446740118026001c002800b1176003c1d588f1123a06a400e844304b22f6c1ca8273055623fc5f688e10022233a00ec007000a004c00588bb001e0eac4d5803d10e6218c49480af003a23fc23d89a1087a149c035839500721804037892b11c209fc59f81af0ce6248c2c8806c803b004c4d5887311760eac478891d00020e8405f846f15f22f543a681af12c600741c68048803b004c06f802a801f004c00588bb000a001c48e800f0352068c44681b9003a23c41c98b8d0062110a00ec013001622ec00781a9111a001c48e800503720074439819300490076000801313ba306c4788465090223fc03385d6801f004c00588bb000a001c48e800f07260e54478801d015a096464f8bed04e623844678011171623fa00ec00f00260e4c4788395070a245400588bb10c6001c48e800110e61fdc00e88ff017e0e845178453111a10644918591004100760078013072623c41ca800910c624a448a800b1216000400e8021124626fc30088f71255008600989151252170c0288259193e09cc5dc804e803b003c009839311e2002443189291656245400588bb1216001c48e80010c0224ac57984e30f06248c2c88c551119003e004801310c624a448a800b117600144858007123a000422180ad015e21cc2a9855113e6248c4df800f11e2338c47b860118b9003e5c6859711fe22343e087b08017004c003800910c60014007800b003a210c439890b123a1f5c0008443087a02bc23286090aa6180c47f8ce300ce27cc4958af3042e248c1f68079012622343ce80bd017206cc0d0401d908621cc4948b2b122a242c48e8393072a23c43fb8c6911c22ee40b889c507d1002e00780130012242c003891d000206ac0d481a300420e4c1ca838d0016007401f805901960a842d9813701e5008601081a3001e0014221843d003a01ac19e854c8043068c00780050026001c48e80010a96110c21e860900d6119447f806702b1003e00280130012242c003891d0002003c0d483ab1356002c21e802308f6008447f400b8352223443988f10066002a011c3ab01be16842a640218026001400789ab10e60eac47888630012242c003891d0a96037c301892b183a1d82007c0050756210c4318609002623c4004890b000e247400088ff0a560e8403c810a80170e1447886030c1224ac47f852b145a0e84497400590c60024003800f0016001409e802d099e00842a9855113e62dac2d040218026002c002813d0012218c007802d099e01ec470890b0002008c244888d109e163c3018923130e1824017892a800b002c0078013000e247400081ab034625dc00288f1003a110423280c7090223fc0338aa0803b004c004890b000e247400080ad00d61fdc30189c90c1224ac1cb807911fd00160d181ab12ee06a40078013000e247400083cf11fe019c00280ad00d61f8c0ac4005835625dc00981a90346003c1e7806711fe2454446800b096e218c49480091216001c48e844108ca1244439805d013e00740d981b7004200143a48a110f321d7428f817111c2142460b40218026001c48e8001074a002448587d707c20a9200ec013088212444398465032600244858007123a000400e80b3006a00841cb89c900be026428f80ff01ba036c25381db0e161d5a01ac0010e921d3437b8963094e157407f839700e9007600980091216001c48e800110060012005c00f002600244858007123a22ec00588f1004622340dc801d0356068c4bb83cf122a23fc0188441092221cc14187468063004c47f8001015a01ac43987e3139202fc1cb8bd4803b004c48e8023111a06e44858001003a02b443982830bd20f841ef87710e3a09944ac8213017602fc05b804111fe0624039806a803b00742a940238b2e24f2005c0131176003c004890b000e247400583a10046223401d887315f21d344b1801300fa00ae56e892280470e84517883f10e61dbc05686dd14f6245424684408017004c45d800f11fe002c0118007001e0edc0158013185621cc4468863001224740128193005b04f426e83f70aa5009601981b9050600040ed870512ea29d2011c1a90556154c1fb8aba8017004c00788ff185621cc25b88631252001c48e88e10046133c1fb8915004a06a42aa8591124608e43bd800a804b004c45d887311c209fc43180091216001c48e888d037200dc5688c5c8047004c470800f185621cc1db88bb000e008c44682c3004a00ae23d89770882018c2d08d30804b00cc0098007123a06e413f84b710c6002448587d70002245426e80af026604fc12c82d30326233c4ed80b70519008e43180090352008c09e84dc804706a400988bb001e30ac43988e104fe00f425b8863125211ec4bb8039088234c42a9804b040a008c1fd81e5119e06bc18980548047) (ReplayFast.packedGroup 6 0x1dbc558800912161f5c0cb88cf19d6103c2e68521045605bc0b48292800f003453587790ee21b14385876f0dba1da437b80170016004c00288a518b200244858007123a1f5c00084b709b628c426889b903f2245408d88e10032248c00e88f1001e22345d182330b9a006c00a806109ca049c0a684a6803b004c53d8ad08037134448a816f05c629041ae88f10512003c446401587b60f7c00988e109a2245451881f90fae000408f8279047a0a4c36588f1001e22345d181b703ba076400a824d0fa5006600980091216001462c800b09a2245425b800d0ed21f5c345879f0032233a006c0130036233c004890b001a001c48e87d703e2007200dc00b0026001462c80091216001c48e80010f3e1a34347868b124617a400d860111fe2b74478860316c622ec24881b9011d006e0028c5900261e7c31c8007123a002c34589230002180447f8add11e2003c4468a7503dd00360058013000a229462c80091216233c012868d0d1e238400684b70026006c01084a6801b004c005800518b2009434589230d1e238434688cf114a00244858007123a003400d84a700ce009c5c788f0804f004c013400d8026001445288cf00163164012868f11c20b6434589230d1a245400b80091216001c48e87d7000212f40068641137215641cb89c90056004c47080010726013405280ab03ee21cc14782c71119003600980091216002c0028c590d1a245425e83e70d16248c34788cf002e2294003891d0fae000431b83e10ab200341cb8307139207e4103810d005223c41c98b670c6a165c045888d1736062a014c013000a001c48e800b18b21a2c491802795ba2b42006c13b0026238400083df0ab2003402688f0801b04ec02984bd07ce1f5c1d088ff137a11942408873001a0a2c3af876515b21b145ab826e804b004c4678017001600144528c590012242c003891d0fae000401188e105b2006c0128027094e12dc31d89b90b46048409d892300522454026802b91e2291400887768053004c5ed88ff009a2b744784027800a3164009800b004600945788007123a137c01384d10a022bd405380590b462f6c09b892311fe14f456e848911e1009e009802100150096013863c804700a408d401b8eae1b8c0098c9906260eea00bc00b002600144528c590012242c003891d0fae197c3cf88cf07c20f7c00b863d023618ec16b88e1096e28c40fc801b0ed2007401184a70eae1b8c16481f503e60c5c1a980410526027409540238016001462c801715ea004c010c915001228e4485401d87b60f840008105035a040c0dd82928037001462c865f0026005c31d84b700162bd448a800912161e7c46787d700331bdc51c80c8802f004c0028c590cbe1e7c46780091216001c48e87d71372168c09084db124618fc16b813b0602238411f8bdb11fe01344788add0ed200460fa83db07c21b940f881ad03e60b2418b82928017001462c800b0cbe00444dc85ad0b46136c60589a30c7d004632f863b002e1344423400b802624ac00288a518b200244858007123a0004008888d003a23c4011859f11fe002c01089630f4a192400c84d10e0611ec491843d072a006a010c013111a001c48e800118ad002e0098007123a0074478892b00020024485800500222234011859f11fe229462c863d0c8212dc2688915004226dc4708ba300163112011c013000a229462c80091216001c48e80010b46248c47b859f122a23fc3e288e1134a311200ec01300222234495800518b200244858007123a1f5c000839307c20f7c1ed801d004619045c789b90b4623fc090892309e21ee432a82a90f3a238403081b30f8a011c24887e480470f6c1ef83e100261f5c00084b7146213440fc8635122a138c1b6879d0f461e840d98a6b0dee156425383971392022c07c818b0202043200ec00518b20e7c009800518b222944958011111a248c00d84d902aa107c21281c5079a2d8a008c013125600144528c590012242c0008011004600742cb800f00d2267c00c8b670c9221c43d2815500b62b6420785c71245008e3eb89b90b46048417b83011246233c47083df07b62d34082823d094a32f200ec01311e200444958005114a3164004890b000e24743eb80010b3e23fc00e87c50e06022423d88e1124604ec29381f905ea233c18c876b169a0414083810314421e8c3d283ff06fe29ac56c824907ca171a00ec013000a24ac0088c590012242c3eb891509c619243d086f7003a12dc26c8aed0192233a00ec013000a24ac00080091216245427186490f4a2b64478801118b218ec00e8591028500760008013000e2474004890b09c619243d18a6b0ab606bc0028c59003a23844d1836906d60e540f5843d088603bc01e401d8026002448584e311e200144528c59000e2474000859f0c9223fc3d38ab1003a008c1ca8155087a103c23284810a4605c4439402395da0164467813b01c626f42408872803b015c02980f08023004c0028c590012242c003891d002223c400e84b709b628c426889b9034e18f4010859112dd008600080131256245427189c312461ac420c8783069e19245c987a30f421e9453586f715b2156c2538a41028a048c1088172803b004c00888f1125600144528c590012242c003891d000219044dc85a312460f841ed859f11fe23dc48a87c5011211ec0558b7b1342)) (q (ReplayFast.packedGroup 3 0x2c00a88e1001a1da4004890b0fae000448a8b6d0d1a2bd416b879f1372233c09080108003004c0028c590016001c1d18923002e00040068a6b0ef20054470800f148a23c200ac68f0045003e009800518b2001c5c788ff00160e8c491800912160f6c1ef800d14d61de43b786dd002e1f5c000800f13721724090823d009a2d8c0558465003e21ca007c013000a001c5c788ff001a1dc438e800b114a0024485800f097a005418d83ba802b001c0028c590026002c1d18923002e00040068a6b0ef208c4004890b0fae2fbc149400f800e001462c801300160e8c49180170002003453587790462145c5c780670726) (ReplayFast.packedGroup 0 0xc009800518b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1529854 : (runProg 6 (evenMask 217) (s1529854,get4 s1529854 0) p1529854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h53 h54 h55 h58 h106 h114 h123 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u117 := (R u53 Z2700 53)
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
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1529854 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3959,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1095 70),(R u37 (R u7 Z1973 7) 37),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4036,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1382,(R u106 Z2253 106),Z3281⟩,⟨⟨Z584,Z4130,Z584,Z584⟩,Z1523,Z2412,Z3488⟩,⟨Z784,(R u65 Z1670 65),(R u114 Z2675 114),Z3832⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3979,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),Z2042,(R u123 Z3085 123)⟩,⟨⟨Z450,Z4057,Z450,Z450⟩,Z1404,(R u37 Z2278 37),Z3305⟩,⟨⟨Z633,Z4157,Z633,Z633⟩,Z1544,Z2459,Z3593⟩,⟨(R u114 Z878 114),Z1754,Z2698,Z3882⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3997,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1202,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z487,Z4077,Z487,Z487⟩,Z1423,(R u106 Z2356 106),Z3335⟩,⟨Z682,Z1576,Z2486,Z3689⟩,⟨Z926,Z1823,(R Z2858 u117 117),Z3914⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4017,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1344 u25 25) u59 59),(R u123 Z2213 123),Z3265⟩,⟨⟨Z549,Z4099,Z549,Z549⟩,Z1492,Z2383,Z3401⟩,⟨(R u71 Z729 71),Z1617,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3762⟩,⟨Z986,(R u53 (R u37 Z1869 37) 53),Z2903,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3963,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1102 70),(R u71 Z1994 71),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4042,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1386,(R u106 Z2260 106),Z3291⟩,⟨⟨(R Z602 u5 5),Z4136,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1529,Z2420,Z3512⟩,⟨Z792,(R u106 Z1721 106),Z2679,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3983,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1170,Z2051,Z3095⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,Z1411,Z2306,Z3309⟩,⟨⟨(R u6 Z648 6),Z4165,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1549,Z2464,Z3615⟩,⟨(R u114 Z886 114),Z1774,Z2793,Z3886⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4003,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1213,Z2175,(R (R (R Z3232 u55 55) u59 59) u61 61)⟩,⟨⟨Z501,Z4082,Z501,Z501⟩,(R (R Z1451 u25 25) u61 61),(R u106 Z2362 106),Z3351⟩,⟨(R u7 Z694 7),Z1584,(R u114 Z2583 114),Z3718⟩,⟨Z937,Z1833,(R (R Z2881 u54 54) u55 55),Z3920⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4022,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1348 u25 25) u59 59),Z2229,Z3269⟩,⟨⟨Z553,Z4104,Z553,Z553⟩,Z1509,Z2389,Z3413⟩,⟨Z749,Z1626,Z2647,Z3786⟩,⟨Z1001,(R u6 Z1918 6),Z2908,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3971,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1116 7),Z2019,(R u58 Z3064 58)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4047,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1390,(R u106 Z2264 106),Z3295⟩,⟨⟨Z613,Z4141,Z613,Z613⟩,Z1534,Z2432,Z3546⟩,⟨(R (R (R Z840 u85 85) u89 89) u113 113),(R u114 Z1731 114),(R u114 Z2686 114),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3987,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1178,Z2061,(R u58 Z3177 58)⟩,⟨⟨Z468,Z4067,Z468,Z468⟩,Z1415,(R (R Z2326 u101 101) u125 125),Z3315⟩,⟨(R u70 Z667 70),Z1562,Z2468,Z3620⟩,⟨Z900,Z1795,(R Z2803 u117 117),Z3902⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4009,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1309,(R (R Z2193 u41 41) u59 59),(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z521,Z4088,Z521,Z521⟩,(R (R Z1478 u85 85) u125 125),(R u106 Z2367 106),Z3375⟩,⟨(R u7 Z706 7),Z1595,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3724⟩,⟨Z950,Z1848,Z2886,Z3927⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4028,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1369 u89 89),Z2233,Z3273⟩,⟨⟨Z569,Z4110,Z569,Z569⟩,Z1513,Z2394,Z3434⟩,⟨Z758,Z1636,Z2655,Z3792⟩,⟨(R u53 (R u21 Z1013 21) 53),(R u70 Z1947 70),(R u58 (R u57 Z2947 57) 58),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3975,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1144 71),Z2028,(R u58 Z3068 58)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4051,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1394,Z2268,Z3301⟩,⟨⟨Z622,Z4146,Z622,Z622⟩,Z1538,Z2450,Z3577⟩,⟨Z872,Z1748,Z2690,Z3874⟩⟩,⟨⟨⟨Z187,Z3991,Z187,Z187⟩,Z1187,(R u106 Z2158 106),Z3200⟩,⟨⟨Z478,Z4073,Z478,Z478⟩,Z1419,Z2331,Z3320⟩,⟨(R u70 Z674 70),Z1569,Z2482,Z3658⟩,⟨Z907,Z1805,Z2840,Z3908⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4013,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1319 u89 89) u122 122),(R u123 Z2202 123),(R u123 Z3254 123)⟩,⟨⟨Z527,Z4093,Z527,Z527⟩,Z1482,(R u106 Z2372 106),Z3384⟩,⟨(R u71 Z721 71),Z1610,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3758⟩,⟨Z973,(R u37 Z1857 37),Z2896,Z3934⟩⟩,⟨⟨⟨Z315,Z4032,Z315,Z315⟩,Z1378,Z2243,Z3277⟩,⟨⟨Z577,Z4124,Z577,Z577⟩,Z1518,Z2401,Z3445⟩,⟨Z771,Z1640,Z2665,Z3828⟩,⟨Z1057,(R Z1952 u101 101),(R u123 (R u121 Z3027 121) 123),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3960,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1097 70),(R u7 Z1976 7),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4038,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1383,Z2254,Z3282⟩,⟨⟨Z590,Z4131,Z590,Z590⟩,Z1525,Z2414,Z3489⟩,⟨Z786,(R (R (R Z1687 u101 101) u105 105) u113 113),(R u114 Z2676 114),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3980,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1158 u85 85),Z2045,(R u123 Z3086 123)⟩,⟨⟨(R u106 Z451 106),Z4059,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1405,(R u37 Z2285 37),Z3306⟩,⟨⟨(R u6 Z635 6),Z4162,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1545,Z2460,Z3596⟩,⟨(R u114 Z880 114),Z1760,(R u114 Z2790 114),Z3883⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3998,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1204,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R Z3210 u122 122)⟩,⟨⟨Z490,Z4078,Z490,Z490⟩,Z1426,Z2358,Z3337⟩,⟨Z686,Z1581,Z2487,Z3690⟩,⟨Z928,Z1824,Z2859,Z3915⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4018,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1345 u25 25) u59 59),(R Z2218 u105 105),Z3266⟩,⟨⟨Z550,Z4100,Z550,Z550⟩,Z1493,Z2385,Z3403⟩,⟨(R u71 Z730 71),Z1618,(R u123 Z2628 123),Z3763⟩,⟨Z995,(R u37 (R Z1874 u5 5) 37),Z2904,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3964,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1103 70),(R u71 Z2002 71),(R u123 Z3050 123)⟩,⟨⟨Z368,Z4044,Z368,Z368⟩,Z1387,(R u106 Z2261 106),Z3292⟩,⟨⟨Z607,Z4137,Z607,Z607⟩,Z1530,Z2422,Z3515⟩,⟨(R u1 Z795 1),(R u106 Z1724 106),Z2681,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3984,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1172,Z2054,Z3097⟩,⟨⟨(R u106 Z460 106),Z4063,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1412,(R (R (R Z2323 u101 101) u105 105) u125 125),Z3310⟩,⟨⟨Z656,Z4166,Z656,Z656⟩,Z1550,Z2465,Z3616⟩,⟨(R u114 Z889 114),Z1775,Z2794,Z3896⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4004,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1269,Z2179,(R (R (R Z3233 u55 55) u59 59) u61 61)⟩,⟨⟨Z503,Z4084,Z503,Z503⟩,Z1457,Z2363,Z3353⟩,⟨(R u7 Z697 7),Z1585,(R u114 Z2586 114),Z3719⟩,⟨Z939,Z1837,(R (R Z2883 u54 54) u55 55),Z3922⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4023,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u123 Z1355 123),Z2230,Z3270⟩,⟨⟨Z563,Z4105,Z563,Z563⟩,Z1510,Z2390,Z3427⟩,⟨Z751,Z1628,Z2652,Z3787⟩,⟨Z1002,(R u6 Z1923 6),Z2909,Z3945⟩⟩⟩,⟨⟨⟨⟨Z35,Z3972,Z35,Z35⟩,(R u21 (R u7 Z1124 7) 21),Z2022,(R u58 Z3065 58)⟩,⟨⟨(R u65 Z396 65),Z4048,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1391,(R u106 Z2265 106),Z3296⟩,⟨⟨Z616,Z4143,Z616,Z616⟩,Z1535,Z2433,Z3572⟩,⟨Z845,(R u114 (R u106 Z1733 106) 114),(R u114 Z2687 114),Z3866⟩⟩,⟨⟨⟨Z161,Z3988,Z161,Z161⟩,Z1181,Z2062,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨Z474,Z4068,Z474,Z474⟩,Z1416,(R (R (R Z2327 u101 101) u105 105) u125 125),Z3317⟩,⟨(R u70 Z668 70),Z1563,Z2469,Z3652⟩,⟨Z902,Z1797,Z2837,Z3904⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4010,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1312,(R (R Z2194 u41 41) u59 59),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨Z522,Z4089,Z522,Z522⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),(R u106 Z2368 106),Z3376⟩,⟨(R u71 Z714 71),Z1597,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3735⟩,⟨Z951,Z1849,Z2887,Z3928⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4029,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1375,Z2240,Z3274⟩,⟨⟨Z574,Z4111,Z574,Z574⟩,Z1514,Z2395,Z3436⟩,⟨Z760,Z1637,Z2656,Z3823⟩,⟨(R u53 (R u21 Z1019 21) 53),(R u70 Z1949 70),(R u58 (R u57 Z2950 57) 58),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3976,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1146 71),Z2033,(R Z3077 u59 59)⟩,⟨⟨Z421,Z4053,Z421,Z421⟩,Z1395,Z2269,Z3302⟩,⟨⟨Z625,Z4154,Z625,Z625⟩,Z1540,Z2456,Z3578⟩,⟨Z873,Z1749,Z2691,Z3875⟩⟩,⟨⟨⟨Z188,Z3992,Z188,Z188⟩,Z1193,(R u106 Z2161 106),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z480,Z4074,Z480,Z480⟩,Z1420,Z2332,Z3321⟩,⟨(R u70 Z676 70),Z1570,Z2483,Z3660⟩,⟨Z911,Z1820,Z2841,Z3910⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4014,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1320 u89 89) u122 122),Z2203,(R u123 Z3256 123)⟩,⟨⟨Z532,Z4094,Z532,Z532⟩,Z1483,(R u106 Z2374 106),Z3385⟩,⟨(R u71 Z723 71),Z1612,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3759⟩,⟨Z975,(R u53 (R u37 Z1860 37) 53),Z2899,Z3935⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4033,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1379,(R u106 Z2250 106),Z3278⟩,⟨⟨Z578,Z4126,Z578,Z578⟩,Z1519,Z2409,Z3446⟩,⟨Z775,(R u1 Z1644 1),Z2666,Z3829⟩,⟨(R u21 (R u6 Z1060 6) 21),Z1958,(R u123 (R u121 Z3028 121) 123),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3961,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1099 70),(R u71 Z1991 71),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4039,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1384,Z2256,Z3283⟩,⟨⟨Z596,Z4132,Z596,Z596⟩,Z1526,Z2418,Z3508⟩,⟨Z787,Z1693,(R u114 Z2677 114),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3981,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1163,Z2048,(R u123 Z3087 123)⟩,⟨⟨(R u106 Z454 106),Z4060,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1407,(R u37 Z2291 37),Z3307⟩,⟨⟨(R u6 Z644 6),Z4163,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1546,Z2461,Z3613⟩,⟨Z882,Z1763,(R u114 Z2791 114),Z3884⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3999,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1207,(R (R u106 Z2169 106) u122 122),Z3211⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,Z1428,(R u106 Z2360 106),Z3339⟩,⟨(R u7 Z688 7),Z1582,(R u114 Z2579 114),Z3696⟩,⟨Z933,Z1825,Z2878,Z3916⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4019,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1346 u25 25) u59 59),Z2223,Z3267⟩,⟨⟨Z551,Z4101,Z551,Z551⟩,Z1497,Z2386,Z3405⟩,⟨(R u71 Z732 71),Z1620,(R u123 Z2629 123),Z3764⟩,⟨Z998,(R u37 (R u6 Z1909 6) 37),Z2906,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3967,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1105 u85 85),(R u71 Z2004 71),Z3052⟩,⟨⟨(R u1 Z373 1),Z4045,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1388,(R u106 Z2262 106),Z3293⟩,⟨⟨Z610,Z4138,Z610,Z610⟩,Z1531,Z2424,Z3525⟩,⟨(R u21 (R u1 Z804 1) 21),(R u114 (R u106 Z1727 106) 114),(R u114 Z2684 114),Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3985,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1174,Z2059,(R Z3104 u122 122)⟩,⟨⟨(R u106 Z463 106),Z4064,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1413,(R (R Z2324 u101 101) u105 105),Z3312⟩,⟨⟨(R u70 Z661 70),Z4167,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1553,Z2466,Z3617⟩,⟨Z892,Z1786,(R u114 Z2796 114),Z3900⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4007,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u58 Z1287 58),Z2188,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z504,Z4086,Z504,Z504⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),Z2365,Z3372⟩,⟨(R u7 Z700 7),Z1586,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3721⟩,⟨Z948,Z1842,(R Z2884 u55 55),Z3923⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4024,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u123 Z1358 123),Z2231,Z3271⟩,⟨⟨Z566,Z4107,Z566,Z566⟩,Z1511,Z2392,Z3432⟩,⟨Z752,Z1634,Z2653,Z3789⟩,⟨Z1003,(R u70 Z1944 70),Z2910,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3973,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1127 7),Z2023,(R u58 Z3066 58)⟩,⟨⟨(R u65 Z399 65),Z4049,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1392,Z2266,Z3298⟩,⟨⟨Z618,Z4144,Z618,Z618⟩,Z1536,Z2434,Z3574⟩,⟨Z847,(R u114 (R u106 Z1736 106) 114),(R u114 Z2688 114),Z3868⟩⟩,⟨⟨⟨Z163,Z3989,Z163,Z163⟩,Z1184,(R u106 Z2154 106),Z3198⟩,⟨⟨Z475,Z4069,Z475,Z475⟩,Z1417,(R (R (R Z2328 u101 101) u105 105) u125 125),Z3318⟩,⟨(R u70 Z670 70),Z1564,Z2476,Z3654⟩,⟨Z903,Z1798,Z2838,Z3906⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4011,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1317 u89 89) u122 122),(R Z2195 u59 59),(R u123 Z3243 123)⟩,⟨⟨Z525,Z4090,Z525,Z525⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2369,Z3380⟩,⟨(R u71 Z717 71),Z1598,(R (R u114 Z2593 114) u122 122),Z3737⟩,⟨Z960,Z1850,Z2888,Z3932⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4030,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1376,Z2241,Z3275⟩,⟨⟨Z575,Z4112,Z575,Z575⟩,Z1516,Z2398,Z3437⟩,⟨Z761,Z1638,Z2657,Z3826⟩,⟨(R u53 (R u21 Z1022 21) 53),(R u70 Z1950 70),(R u58 (R u57 Z2953 57) 58),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3977,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),Z2035,(R u123 Z3083 123)⟩,⟨⟨Z427,Z4054,Z427,Z427⟩,Z1402,Z2274,Z3303⟩,⟨⟨(R Z627 u69 69),Z4155,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1541,Z2457,Z3579⟩,⟨(R u114 Z875 114),Z1751,Z2692,Z3880⟩⟩,⟨⟨⟨Z189,Z3995,Z189,Z189⟩,Z1198,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z481,Z4075,Z481,Z481⟩,Z1421,Z2333,Z3328⟩,⟨(R u70 Z677 70),Z1573,Z2484,Z3661⟩,⟨Z913,Z1821,(R Z2855 u117 117),Z3912⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4015,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1321 u122 122),(R u123 Z2204 123),(R Z3261 u125 125)⟩,⟨⟨Z533,Z4096,Z533,Z533⟩,Z1484,Z2379,Z3386⟩,⟨(R u71 Z726 71),Z1613,(R (R Z2618 u49 49) u59 59),Z3760⟩,⟨Z976,(R u37 Z1863 37),Z2901,Z3936⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4034,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1380,(R u106 Z2251 106),Z3279⟩,⟨⟨Z579,Z4128,Z579,Z579⟩,Z1520,Z2410,Z3458⟩,⟨Z777,(R u37 (R u1 Z1647 1) 37),Z2667,Z3830⟩,⟨(R u6 Z1069 6),(R u37 (R u7 Z1962 7) 37),(R u123 (R u121 Z3029 121) 123),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3962,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1100 70),(R u71 Z1993 71),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4040,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1385,Z2258,Z3284⟩,⟨⟨Z599,Z4134,Z599,Z599⟩,Z1528,Z2419,Z3510⟩,⟨Z789,Z1720,Z2678,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3982,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1168,Z2049,(R u123 Z3088 123)⟩,⟨⟨(R u106 Z457 106),Z4061,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1408,(R (R Z2299 u41 41) u61 61),Z3308⟩,⟨⟨(R u6 Z647 6),Z4164,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1547,Z2463,Z3614⟩,⟨(R u114 Z884 114),Z1773,(R u114 Z2792 114),Z3885⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4000,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1210,Z2170,Z3221⟩,⟨⟨Z495,Z4081,Z495,Z495⟩,(R u21 Z1430 21),(R u106 Z2361 106),Z3341⟩,⟨(R u7 Z691 7),Z1583,(R u114 Z2580 114),Z3716⟩,⟨Z935,Z1831,(R (R Z2880 u54 54) u55 55),Z3919⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4020,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1347 u59 59),Z2228,Z3268⟩,⟨⟨Z552,Z4103,Z552,Z552⟩,Z1508,Z2388,Z3412⟩,⟨Z739,Z1624,(R Z2643 u113 113),Z3784⟩,⟨Z1000,(R u37 (R u6 Z1914 6) 37),Z2907,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3968,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u7 Z1113 7) 21),Z2011,(R u58 Z3063 58)⟩,⟨⟨(R u1 Z379 1),Z4046,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1389,(R u106 Z2263 106),Z3294⟩,⟨⟨Z612,Z4139,Z612,Z612⟩,Z1533,Z2430,Z3545⟩,⟨(R u65 Z821 65),(R u106 Z1730 106),(R u114 Z2685 114),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3986,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1176,Z2060,Z3158⟩,⟨⟨(R u106 Z466 106),Z4065,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1414,(R (R Z2325 u105 105) u125 125),Z3313⟩,⟨(R u70 Z664 70),Z1561,Z2467,Z3619⟩,⟨Z898,Z1794,(R u114 Z2797 114),Z3901⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4008,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1306,(R (R Z2191 u41 41) u59 59),(R (R Z3235 u55 55) u61 61)⟩,⟨⟨Z510,Z4087,Z510,Z510⟩,(R (R Z1477 u89 89) u125 125),(R u106 Z2366 106),Z3373⟩,⟨(R u7 Z703 7),Z1587,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3722⟩,⟨Z949,Z1847,(R Z2885 u54 54),Z3924⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4026,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u123 Z1366 123),Z2232,Z3272⟩,⟨⟨Z568,Z4109,Z568,Z568⟩,Z1512,Z2393,Z3433⟩,⟨Z755,Z1635,Z2654,Z3791⟩,⟨(R u21 Z1009 21),(R u70 Z1946 70),Z2911,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3974,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1142 71),Z2025,(R u58 Z3067 58)⟩,⟨⟨(R u65 Z405 65),Z4050,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1393,Z2267,Z3299⟩,⟨⟨Z619,Z4145,Z619,Z619⟩,Z1537,Z2435,Z3575⟩,⟨(R Z870 u50 50),Z1746,(R u114 Z2689 114),Z3873⟩⟩,⟨⟨⟨Z164,Z3990,Z164,Z164⟩,Z1186,(R u106 Z2156 106),Z3199⟩,⟨⟨Z477,Z4071,Z477,Z477⟩,Z1418,Z2329,Z3319⟩,⟨(R u70 Z673 70),Z1567,Z2478,Z3656⟩,⟨Z905,Z1799,Z2839,Z3907⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4012,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2196 u41 41) u59 59),(R u123 Z3244 123)⟩,⟨⟨Z526,Z4092,Z526,Z526⟩,Z1481,Z2371,Z3382⟩,⟨(R u71 Z720 71),Z1609,Z2594,Z3741⟩,⟨Z961,Z1851,Z2891,Z3933⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4031,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1377,Z2242,Z3276⟩,⟨⟨Z576,Z4123,Z576,Z576⟩,Z1517,Z2399,Z3439⟩,⟨Z769,Z1639,Z2664,Z3827⟩,⟨(R u21 (R Z1025 u5 5) 21),(R u70 Z1951 70),(R u123 (R u121 Z3026 121) 123),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3978,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),Z2038,(R u123 Z3084 123)⟩,⟨⟨(R Z446 u42 42),Z4055,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1403,Z2276,Z3304⟩,⟨⟨(R Z628 u69 69),Z4156,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1543,Z2458,Z3591⟩,⟨Z876,Z1752,Z2693,Z3881⟩⟩,⟨⟨⟨Z190,Z3996,Z190,Z190⟩,Z1200,(R (R u106 (R Z2166 u105 105) 106) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z484,Z4076,Z484,Z484⟩,Z1422,Z2343,Z3333⟩,⟨(R u70 Z679 70),Z1575,Z2485,Z3670⟩,⟨Z916,Z1822,(R Z2856 u117 117),Z3913⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4016,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1322,(R u123 Z2206 123),Z3264⟩,⟨⟨Z535,Z4098,Z535,Z535⟩,Z1485,Z2382,Z3390⟩,⟨(R u71 Z727 71),Z1614,(R (R Z2619 u55 55) u59 59),Z3761⟩,⟨Z977,(R u53 (R u37 Z1866 37) 53),Z2902,Z3938⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4035,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1381,(R u106 Z2252 106),Z3280⟩,⟨⟨Z580,Z4129,Z580,Z580⟩,Z1522,Z2411,Z3472⟩,⟨Z781,(R u37 (R u1 Z1653 1) 37),(R u114 Z2674 114),Z3831⟩,⟨(R u6 Z1074 6),(R u37 (R u7 Z1971 7) 37),(R u123 (R u121 Z3036 121) 123),Z3956⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1529854 ok1529854)
