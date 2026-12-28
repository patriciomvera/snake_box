import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2189645 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226795) (lf 121510330785989) (lf 1675407239156498484)) (node (node (lf 10403111059) (lf 123158724870216) (lf 10403111059) (lf 10403111059)) (lf 66524279021593) (lf 9224371956933029609626) (lf 141303956250817)) (node (lf 10805813397) (lf 35737953509409) (lf 141302345441489) (lf 3506497)) (node (lf 11342766243) (lf 129207314768067) (lf 132507057873101) (lf 3473791))) (node (node (node (lf 1220741) (lf 131951596797976) (lf 1220741) (lf 1220741)) (lf 106114751766697) (lf 122060287819926) (lf 17114816731)) (node (node (lf 10268893331) (lf 136354072559706) (lf 10268893331) (lf 10268893331)) (lf 4093992987) (lf 139103053766813) (lf 3178761)) (node (lf 14966595743) (lf 13356277955) (lf 16040927399) (lf 3440987)) (node (lf 101716168335497) (lf 15906513101) (lf 69826572574827) (lf 16107044869))) (node (node (node (lf 7379454313395251101828) (lf 12214255668) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11437260579666835849238) (lf 15101272265) (lf 1153060608667254972)) (node (node (lf 84122774184073) (lf 139654620758136) (lf 84122774184073) (lf 84122774184073)) (lf 139101174472877) (lf 69825498701915) (lf 3473689)) (node (lf 123708011454623) (lf 1630279) (lf 15638012073) (lf 3342701)) (node (lf 95669055742114) (lf 16040730831) (lf 140203907735727) (lf 14227767303))) (node (node (node (lf 1433759) (lf 128655075131446) (lf 1433759) (lf 1433759)) (lf 66524279136309) (lf 1794139) (lf 1148555359906676926)) (node (lf 6107127827) (lf 8523341855) (lf 140202699612367) (lf 3359031)) (node (lf 801734203301724323) (lf 128106595147973) (lf 1630363545496281130) (lf 3424633)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 9445818464107210014928) (lf 11275477032)))) (node (node (node (node (lf 1204359) (lf 16912449553) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 121510330671253) (lf 141303956185305)) (node (node (lf 1220629) (lf 138551887888456) (lf 1220629) (lf 1220629)) (lf 101717107875993) (lf 53332555817045) (lf 9482761497348356702400)) (node (lf 14832345237) (lf 11806208974138999439392) (lf 9445746397716005126304) (lf 3178821)) (node (lf 11745419427) (lf 5436448843) (lf 15906726061) (lf 10200743941))) (node (node (node (lf 188423) (lf 11274715176) (lf 188423) (lf 188423)) (lf 8855301943827497320592) (lf 66526963769429) (lf 8389369917)) (node (node (lf 100615985488019) (lf 131956428636256) (lf 100615985488019) (lf 100615985488019)) (lf 172627486654490) (lf 139103322218701) (lf 3244301)) (node (lf 12819095703) (lf 945866985711370435) (lf 15570878630) (lf 3318163)) (node (lf 8560081976655523119240) (lf 8707854109071898132676) (lf 69826572574767) (lf 16912523388))) (node (node (node (lf 1679505) (lf 14630469684) (lf 1679505) (lf 1679505)) (lf 105015642841239) (lf 14564270233) (lf 210015244501054)) (node (lf 101715094446217) (lf 138551351550108) (lf 12913153249393756454942) (lf 3309861)) (node (lf 7084274890716363292816) (lf 13490512067) (lf 16712016073) (lf 3375473)) (node (lf 7315234859) (lf 14966972615) (lf 140203773485231) (lf 15033171975))) (node (node (node (lf 139273) (lf 139650191573046) (lf 139273) (lf 139273)) (lf 31339772715033) (lf 52232909840411) (lf 141304359002305)) (node (lf 120407194820755) (lf 140200686117047) (lf 1843297) (lf 3522871)) (node (lf 10773132750418740527108) (lf 8560262138234951729288) (lf 1126030764565946570) (lf 3539321)) (node (lf 8707709976289488486564) (lf 8855446076609772716176) (lf 9445818464106941382832) (lf 12215001142)))) (node (node (node (node (lf 1597587) (lf 92369177608216) (lf 1597587) (lf 1597587)) (lf 62125695688745) (lf 972894631594852500) (lf 140754200363224)) (node (node (lf 117108525670547) (lf 128657088397396) (lf 117108525670547) (lf 117108525670547)) (lf 136902151184553) (lf 105181121517887267174711324) (lf 3219847)) (node (lf 2214846491) (lf 7121298999747529801888) (lf 15637979301) (lf 3375433)) (node (lf 1384489) (lf 7315628109) (lf 16175177933) (lf 12885426181))) (node (node (node (lf 1237127) (lf 116559507521576) (lf 1237127) (lf 1237127)) (lf 12282388627) (lf 66526963769417) (lf 139105067049149)) (node (node (lf 6715326495144419672198) (lf 131957099724906) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362575901) (lf 9298167940976811344076) (lf 3162383)) (node (lf 53330676293663) (lf 13490495683) (lf 2040041) (lf 3440993)) (node (lf 1400875) (lf 5302214727) (lf 13503584176538449985582) (lf 10201653272))) (node (node (node (lf 918828892453732484) (lf 16643981364) (lf 918828892453732484) (lf 918828892453732484)) (lf 855785096552530070) (lf 123709622493337) (lf 141304358985951)) (node (lf 7969714099905612644488) (lf 4362592303) (lf 123710025195679) (lf 3424553)) (node (lf 2617548835) (lf 1695943) (lf 136905372803241) (lf 3482023)) (node (lf 7315234853) (lf 62128917192783) (lf 1974385) (lf 16644104312))) (node (node (node (lf 1187977) (lf 123158187999296) (lf 1187977) (lf 1187977)) (lf 35737953542169) (lf 122610379350219) (lf 141304358772929)) (node (lf 2214830107) (lf 140200551833759) (lf 12986944728738332016672) (lf 3473723)) (node (lf 11611218085) (lf 58829979623499) (lf 1126030764498567338) (lf 3416479)) (node (lf 3154468903) (lf 14295916691) (lf 1728691) (lf 13422960712)))) (node (node (node (node (lf 172037) (lf 109961363914776) (lf 172037) (lf 172037)) (lf 62126769446953) (lf 14966907031) (lf 17114833147)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 1116998273120780456) (lf 121510733455565) (lf 3482023)) (node (lf 6375596055) (lf 9445602263833815416992) (lf 15570862244) (lf 3490125)) (node (lf 10920724719606218129416) (lf 14832738507) (lf 16980484301) (lf 14630469637))) (node (node (node (lf 79790579942186610048679940) (lf 131952670539816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 34638307581975) (lf 15101272277) (lf 1153060609606910172)) (node (node (lf 84628054252196339615170568) (lf 136355548954736) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35738221977629) (lf 9298154428528259072156) (lf 3326223)) (node (lf 53330676293657) (lf 13758963909) (lf 16175145161) (lf 3539297)) (node (lf 96218878664867) (lf 100949364644900102929465414) (lf 17114734831) (lf 12214255623))) (node (node (node (lf 1695889) (lf 109963377180726) (lf 1695889) (lf 1695889)) (lf 1515577) (lf 123709622395033) (lf 1153061709118554334)) (node (lf 7969822190145161560200) (lf 69823350956079) (lf 140202833862863) (lf 3309873)) (node (lf 12013838499) (lf 12101460473106039095304) (lf 61030211084363) (lf 3342709)) (node (lf 12684992683) (lf 62128917192777) (lf 1657386792661942320) (lf 17046757502))) (node (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (lf 66524279119897) (lf 120410684874907) (lf 141304224686305)) (node (lf 10805813403) (lf 1144019871287591070) (lf 123710025179345) (lf 3375425)) (node (lf 10846892702916925472774) (lf 120410282221763) (lf 62129722712109) (lf 3359103)) (node (lf 11879702695) (lf 14698569923) (lf 991285) (lf 14630920282))))) (node (node (node (node (node (lf 1204357) (lf 16107315312) (lf 1204357) (lf 1204357)) (lf 16040452267) (lf 117112149942421) (lf 2039929)) (node (node (lf 12013723795) (lf 128656283091016) (lf 12013723795) (lf 12013723795)) (lf 106115288719529) (lf 9224362949183415074970) (lf 141303956119745)) (node (lf 12684894365) (lf 11806208975238779568176) (lf 9445746397716005191888) (lf 3522881)) (node (lf 11745435815) (lf 981897982156300482) (lf 132507057873069) (lf 3506559))) (node (node (node (lf 1351813) (lf 136349643374616) (lf 1351813) (lf 1351813)) (lf 132504104607917) (lf 122059885166742) (lf 16846250203)) (node (node (lf 100615985504407) (lf 138553095848026) (lf 100615985504407) (lf 100615985504407)) (lf 172627486801962) (lf 123709890928845) (lf 3211529)) (node (lf 10671579287) (lf 13624713411) (lf 16040648871) (lf 3490139)) (node (lf 101716705222821) (lf 14832738501) (lf 62129856929871) (lf 16643981317))) (node (node (node (lf 9887797121271134814212) (lf 12885426228) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 105015777091763) (lf 16711950553) (lf 2089087)) (node (node (lf 101715094462613) (lf 139654889193596) (lf 101715094462613) (lf 101715094462613)) (lf 139101174472861) (lf 53332690034719) (lf 3490073)) (node (lf 106113677893785) (lf 43435608825923) (lf 16712081641) (lf 3285391)) (node (lf 128654538801323) (lf 13893198023) (lf 17114718443) (lf 14228185172))) (node (node (node (lf 1695903) (lf 131953610063926) (lf 1695903) (lf 1695903)) (lf 35737953558569) (lf 52233044189259) (lf 141304359002361)) (node (lf 87421711769747) (lf 69823216672799) (lf 17114587343) (lf 3408183)) (node (lf 1351717) (lf 119311039013061) (lf 1630363545428901930) (lf 3449251)) (node (lf 12684992677) (lf 8855378520966094717072) (lf 9445818464107210014896) (lf 426001)))) (node (node (node (node (lf 1335431) (lf 16912621692) (lf 1335431) (lf 1335431)) (lf 8781505959783715651750) (lf 990910679573217476) (lf 141303956185273)) (node (node (lf 83418980732527781374738436) (lf 139651399532616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614297257) (lf 53332555817037) (lf 3162371)) (node (lf 14832607389) (lf 141300197744829) (lf 9445746397715736690848) (lf 3342661)) (node (lf 12282290339) (lf 7315497035) (lf 139104127639757) (lf 10201636888))) (node (node (node (lf 319495) (lf 100066832859176) (lf 319495) (lf 319495)) (lf 8855301943827497287824) (lf 53332287332377) (lf 1711436585126035516)) (node (node (lf 10671546515) (lf 136354475212896) (lf 10671546515) (lf 10671546515)) (lf 1548349) (lf 139103322218653) (lf 3260685)) (node (lf 14966579351) (lf 1613893) (lf 130857454583974) (lf 3342687)) (node (lf 8560118005452542083208) (lf 5436465227) (lf 69826438324303) (lf 17046741118))) (node (node (node (lf 1417373) (lf 15033172020) (lf 1417373) (lf 1417373)) (lf 100617327796375) (lf 16711884953) (lf 1720444884026638398)) (node (lf 101715631349897) (lf 138551150084252) (lf 15101321435) (lf 3162407)) (node (lf 8264866511433774596240) (lf 13893181639) (lf 16712016041) (lf 3408241)) (node (lf 3288703013) (lf 16040714439) (lf 17114718415) (lf 15033491552))) (node (node (node (lf 270353) (lf 109964048269376) (lf 270353) (lf 270353)) (lf 66524279136297) (lf 1558297154291458122) (lf 141304358969585)) (node (lf 86871888846994) (lf 140200686117039) (lf 12986944728738600517712) (lf 3359035)) (node (lf 95119098552483) (lf 8560262142083443769480) (lf 1126030764565946538) (lf 3187075)) (node (lf 3288719399) (lf 1745107) (lf 9445818463007429755056) (lf 12885426193)))) (node (node (node (node (lf 1597603) (lf 10200973336) (lf 1597603) (lf 1597603)) (lf 62126769446959) (lf 990909030104334484) (lf 140754200363192)) (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (lf 136902151184537) (lf 123709890978005) (lf 3326211)) (node (lf 2214846487) (lf 9445602264933595545760) (lf 15906414757) (lf 3424585)) (node (lf 10920688686960707141640) (lf 100344827939109294114947140) (lf 16175177901) (lf 12885991488))) (node (node (node (lf 1368199) (lf 119858042454056) (lf 1368199) (lf 1368199)) (lf 100067571941522) (lf 53332287234073) (lf 141304224653533)) (node (node (lf 1253401) (lf 136355146301546) (lf 1253401) (lf 1253401)) (lf 8389140541) (lf 8265136760400524181660) (lf 3211535)) (node (lf 35736342732825) (lf 13758931139) (lf 1908937) (lf 3473761)) (node (lf 7181017131) (lf 6375989323) (lf 16175194347) (lf 11274616839))) (node (node (node (lf 9961593105864873607174) (lf 16912449588) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 828762948696850582) (lf 136903762026697) (lf 141304358887647)) (node (lf 7969822190145161576596) (lf 8523358271) (lf 15101321423) (lf 3457321)) (node (lf 2886000675) (lf 1646665) (lf 132506789159081) (lf 3506545)) (node (lf 7315365933) (lf 53331750395977) (lf 1657386792662171728) (lf 16912449543))) (node (node (node (lf 1319057) (lf 128655746220096) (lf 1319057) (lf 1319057)) (lf 66524816023605) (lf 138003676373211) (lf 141304224751857)) (node (lf 6241361947) (lf 864796144030826654) (lf 12986944727638820388896) (lf 3522875)) (node (lf 774711505958748292) (lf 58829979639883) (lf 1941613) (lf 3441021)) (node (lf 4228243495) (lf 1794259) (lf 16778936498) (lf 14227767313)))) (node (node (node (node (lf 303109) (lf 116558433779736) (lf 303109) (lf 303109)) (lf 91882494582086001678942224) (lf 122060287918278) (lf 16980599019)) (node (node (lf 30238247673875) (lf 123159932829786) (lf 30238247673875) (lf 30238247673875)) (lf 1116998273120780440) (lf 139103053766869) (lf 3514795)) (node (lf 10805829787) (lf 1597507) (lf 15839297700) (lf 3457359)) (node (lf 97318121824421) (lf 15906480331) (lf 16980484269) (lf 14630821978))) (node (node (node (lf 110512261243017) (lf 136350717116456) (lf 110512261243017) (lf 110512261243017)) (lf 11437260579666835849238) (lf 14564368585) (lf 1153060609606910140)) (node (node (lf 84628054252200188107210760) (lf 138554572243056) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 68723839311917) (lf 9298167940976408625308) (lf 3227925)) (node (lf 87045020344130017658339344) (lf 14295834821) (lf 16175145129) (lf 3359083)) (node (lf 129204361732267) (lf 14027448523) (lf 16175194319) (lf 12885426183))) (node (node (node (lf 1302663) (lf 116560447045686) (lf 1302663) (lf 1302663)) (lf 35737953558581) (lf 136904298930329) (lf 1153061709118554302)) (node (lf 1269787) (lf 69823350956063) (lf 14967070927) (lf 3375413)) (node (lf 11476983971) (lf 12101460473106039078920) (lf 61030211084331) (lf 3252619)) (node (lf 15906218155) (lf 101553901283135817486237712) (lf 1657386792527724592) (lf 10200743953))) (node (node (node (lf 10134659219) (lf 139650862661696) (lf 10134659219) (lf 10134659219)) (lf 35737953443865) (lf 9224371956933029675210) (lf 141304224686273)) (node (lf 10537361557) (lf 1144019320927797406) (lf 141302345490649) (lf 3408193)) (node (lf 10846928735012479320070) (lf 129207314784459) (lf 13429788191944845393964) (lf 3383707)) (node (lf 12819243183) (lf 14698569875) (lf 1024085) (lf 15033171985))))) (node (node (node (node (node (lf 1335429) (lf 16643981329) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 121510599237829) (lf 8120901689)) (node (node (lf 12013756563) (lf 131954818023496) (lf 12013756563) (lf 12013756563)) (lf 106115288719513) (lf 9224371956382669815962) (lf 9482770506746634698944)) (node (lf 14832378013) (lf 11806208975238779568160) (lf 8302034753247350751392) (lf 3547567)) (node (lf 12282306727) (lf 1053955576194228418) (lf 16980484331) (lf 3539327))) (node (node (node (lf 1613957) (lf 138548666662936) (lf 1613957) (lf 1613957)) (lf 132504104607913) (lf 1777753) (lf 1144052860663447770)) (node (node (lf 10671562903) (lf 139652607492186) (lf 10671562903) (lf 10671562903)) (lf 172627486801946) (lf 139103322218709) (lf 3178765)) (node (lf 12819095707) (lf 14161584323) (lf 15973810374) (lf 3178845)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 62129856929839) (lf 16644087928))) (node (node (node (lf 1286289) (lf 13422362676) (lf 1286289) (lf 1286289)) (lf 105015777091735) (lf 15101272217) (lf 210015244632158)) (node (lf 101715631349911) (lf 105565801250972) (lf 69825498701855) (lf 3277089)) (node (lf 123708011454621) (lf 1468216364241534982) (lf 16175145161) (lf 3309935)) (node (lf 1417261) (lf 14966972619) (lf 16040943823) (lf 14630469639))) (node (node (node (lf 1695919) (lf 136351656640566) (lf 1695919) (lf 1695919)) (lf 35737953558553) (lf 52233044189211) (lf 141304359002353)) (node (lf 120407194837147) (lf 106115691372719) (lf 17114587295) (lf 3424567)) (node (lf 29139809902627) (lf 128107668906181) (lf 138004750246123) (lf 3473785)) (node (lf 15906218149) (lf 8855446076609906966672) (lf 8892402629997261095088) (lf 1187892)))) (node (node (node (node (lf 1597575) (lf 17046683665) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 8117540287063797563540) (lf 141303956054201)) (node (node (lf 86321931657363) (lf 119860995244116) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297241) (lf 68725987057755) (lf 3187075)) (node (lf 8117414157133615939732) (lf 141300197744801) (lf 9445746396616225063072) (lf 3227975)) (node (lf 12282355879) (lf 5436448837) (lf 139104127639725) (lf 425989))) (node (node (node (lf 581639) (lf 105564391079976) (lf 581639) (lf 581639)) (lf 8855301943827363070096) (lf 48933972287513) (lf 141304224768237)) (node (node (lf 12282159251) (lf 138553498501216) (lf 12282159251) (lf 12282159251)) (lf 4362575925) (lf 139103053717709) (lf 3293453)) (node (lf 14966841503) (lf 42336097181763) (lf 15973531814) (lf 3375457)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 69826438324271) (lf 1187975))) (node (node (node (lf 1679517) (lf 15704342580) (lf 1679517) (lf 1679517)) (lf 105015642742935) (lf 123709622493385) (lf 1720444884026638398)) (node (lf 119309428007049) (lf 1564735) (lf 123710025195727) (lf 3211559)) (node (lf 8265006124671624773776) (lf 1646791) (lf 15638012073) (lf 3441009)) (node (lf 7315267629) (lf 16040845519) (lf 17114718383) (lf 16107044871))) (node (node (node (lf 401425) (lf 116561118134336) (lf 401425) (lf 401425)) (lf 66524279136281) (lf 1558297154291458074) (lf 141304358969569)) (node (lf 119857371898002) (lf 140200686117023) (lf 12986944728738600517664) (lf 3391803)) (node (lf 11342749859) (lf 8560262142083443753096) (lf 1071986469458493610) (lf 3219847)) (node (lf 4228259887) (lf 14698586323) (lf 2056403) (lf 12886089792)))) (node (node (node (node (lf 873787397950718084) (lf 100065759117336) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416605737) (lf 990910679573102740) (lf 140754200232120)) (node (node (lf 702645114753925252) (lf 136353669906516) (lf 702645114753925252) (lf 702645114753925252)) (lf 136901614182553) (lf 123709890977997) (lf 3350935)) (node (lf 4228128799) (lf 9445602264933595480224) (lf 15839592644) (lf 3457353)) (node (lf 10920724715757726105608) (lf 14027432139) (lf 139104396091597) (lf 14227767301))) (node (node (node (lf 1630343) (lf 123156577386536) (lf 1630343) (lf 1630343)) (lf 11363464596172608667668) (lf 66526963769369) (lf 141304224653501)) (node (node (lf 18143619768341) (lf 138554169589866) (lf 18143619768341) (lf 18143619768341)) (lf 8389107765) (lf 9298167940976811344028) (lf 3244303)) (node (lf 53328528777241) (lf 14295802051) (lf 1908905) (lf 3490145)) (node (lf 7181033515) (lf 7449731143) (lf 140203907735787) (lf 425991))) (node (node (node (lf 1302673) (lf 17046683700) (lf 1302673) (lf 1302673)) (lf 855785096552431766) (lf 119311307448473) (lf 141304358887615)) (node (lf 7969822186296669536392) (lf 35738356211743) (lf 17114603743) (lf 3506473)) (node (lf 11208532131) (lf 12101460473106039095364) (lf 136904835670185) (lf 3539313)) (node (lf 11879686315) (lf 62127843418185) (lf 1657386792662171696) (lf 16912539772))) (node (node (node (lf 1450129) (lf 131954281152576) (lf 1450129) (lf 1450129)) (lf 31339638497305) (lf 121510733439179) (lf 141304224751841)) (node (lf 4093911069) (lf 1144019871287656622) (lf 123710025212121) (lf 3309885)) (node (lf 1368103) (lf 58829979607107) (lf 68727060930667) (lf 3506557)) (node (lf 7449468967) (lf 1728707) (lf 1024121) (lf 14228267092)))) (node (node (node (node (lf 565253) (lf 123155503644696) (lf 565253) (lf 565253)) (lf 106114751783081) (lf 122060287918230) (lf 16980599003)) (node (node (lf 30238650343447) (lf 128657491050586) (lf 30238650343447) (lf 30238650343447)) (lf 1116994424628641944) (lf 121510733455517) (lf 3547567)) (node (lf 10805829783) (lf 4765294659) (lf 129757942939812) (lf 3211601)) (node (lf 101716168335525) (lf 14027432133) (lf 9298240007368015970476) (lf 15033171973))) (node (node (node (lf 6198790635083801870468) (lf 138549740404776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1396149973103861798) (lf 16711885013) (lf 1153060609606779068)) (node (node (lf 84628054252200188107194376) (lf 139654083887216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723839311901) (lf 1826911) (lf 3375385)) (node (lf 106113677910169) (lf 14295867589) (lf 16712016073) (lf 3391851)) (node (lf 129204227498147) (lf 14027448519) (lf 16175194287) (lf 12886007872))) (node (node (node (lf 1433735) (lf 119858981978166) (lf 1433735) (lf 1433735)) (lf 31339772813353) (lf 136903761928345) (lf 1153061709118423230)) (node (lf 6107144219) (lf 8523341879) (lf 17114587355) (lf 3391797)) (node (lf 12013854883) (lf 114912455614661) (lf 59930564976683) (lf 3375481)) (node (lf 11879686309) (lf 132505178579145) (lf 141303419363565) (lf 10201735192))) (node (node (node (lf 10403094675) (lf 116561655005256) (lf 10403094675) (lf 10403094675)) (lf 66524816023593) (lf 8191345281055680184474) (lf 141304224555201)) (node (lf 12684861595) (lf 1581121) (lf 141302345490641) (lf 3440961)) (node (lf 96218610196643) (lf 120410416439491) (lf 13429788193594314162220) (lf 3408255)) (node (lf 16040468655) (lf 1744981) (lf 1024053) (lf 15033573472))))) (node (node (node (node (node (lf 1597573) (lf 16644186232) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 119311307415701) (lf 206716306915384)) (node (node (lf 7748434236364146507923) (lf 136352864600136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184567) (lf 1810525) (lf 9482770504547611443392)) (node (lf 12684861589) (lf 11806208975238511067168) (lf 9445746397716005191840) (lf 3424579)) (node (lf 100617059360931) (lf 1053962173398221003) (lf 15906726093) (lf 1187973))) (node (node (node (lf 73735) (lf 139648178307096) (lf 73735) (lf 73735)) (lf 7084346957107568115856) (lf 53332287332425) (lf 2072701)) (node (node (lf 12282175639) (lf 128657893703776) (lf 12282175639) (lf 12282175639)) (lf 172627352436762) (lf 123709890928797) (lf 3195149)) (node (lf 14966579355) (lf 13624729795) (lf 15973810342) (lf 3342685)) (node (lf 8560118009301034123428) (lf 15906611405) (lf 69826572574799) (lf 16912449541))) (node (node (node (lf 1417361) (lf 14227767348) (lf 1417361) (lf 1417361)) (lf 101717107859607) (lf 16711885001) (lf 210015244632126)) (node (lf 101715094462601) (lf 138551351550124) (lf 69825364451359) (lf 3178789)) (node (lf 123708011454617) (lf 13490512067) (lf 16175145129) (lf 3342703)) (node (lf 3020251173) (lf 16040714443) (lf 16040943791) (lf 14630838362))) (node (node (node (lf 927837191354318982) (lf 138550679928886) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524816023607) (lf 51133398212635) (lf 141304359002337)) (node (lf 120407060603027) (lf 106115691372703) (lf 9371954918371161129118) (lf 3473719)) (node (lf 10773096719422698307588) (lf 8560226109437932765320) (lf 131407546245323) (lf 3506553)) (node (lf 15906349229) (lf 8855446076609906933904) (lf 9445818464107209818288) (lf 12214255633)))) (node (node (node (node (lf 1335443) (lf 17046839422) (lf 1335443) (lf 1335443)) (lf 35737416622121) (lf 990910679573217428) (lf 136904835801273)) (node (node (lf 117108257235091) (lf 123159530176596) (lf 117108257235091) (lf 117108257235091)) (lf 106115288604825) (lf 53332555816989) (lf 3195139)) (node (lf 1302559) (lf 106115557171377) (lf 15906709701) (lf 3342663)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 16980517101) (lf 1089588))) (node (node (node (lf 1122439) (lf 109962437656616) (lf 1122439) (lf 1122439)) (lf 12282388643) (lf 66526426865689) (lf 141304224768221)) (node (node (lf 12282224791) (lf 139653010145376) (lf 12282224791) (lf 12282224791)) (lf 4362575917) (lf 139103053717661) (lf 3326221)) (node (lf 1318945) (lf 11953868503918561476612) (lf 1974505) (lf 3408225)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 13503521126143666798638) (lf 10200743943))) (node (node (node (lf 1679533) (lf 16107044916) (lf 1679533) (lf 1679533)) (lf 855785096552530086) (lf 136904298930389) (lf 141304358985967)) (node (lf 6789122479188201341064) (lf 4362592311) (lf 140202833862875) (lf 3375401)) (node (lf 1335331) (lf 1630403) (lf 136905372803273) (lf 3457393)) (node (lf 4094009381) (lf 1712209) (lf 9372026984762365821102) (lf 16643981319))) (node (node (node (lf 663569) (lf 119859653066816) (lf 663569) (lf 663569)) (lf 35737953542185) (lf 1558297154224209946) (lf 141304358969537)) (node (lf 1286173) (lf 140200551833775) (lf 12986944728738600452128) (lf 3440955)) (node (lf 11611185315) (lf 1663051) (lf 1126029664986939562) (lf 3391869)) (node (lf 7449485359) (lf 14295916739) (lf 2056371) (lf 13422362641)))) (node (node (node (node (lf 73733) (lf 105563317338136) (lf 73733) (lf 73733)) (lf 62126769446957) (lf 14967054535) (lf 136904768684216)) (node (node (lf 954848892909928580) (lf 138552693194836) (lf 954848892909928580) (lf 954848892909928580)) (lf 864792845495894168) (lf 123709890977949) (lf 3449251)) (node (lf 6375612447) (lf 9445602264933327044768) (lf 15839592612) (lf 3490121)) (node (lf 10920724719606218145800) (lf 13758980293) (lf 139104396091565) (lf 14228168788))) (node (node (node (lf 40134926082057) (lf 128654135607336) (lf 40134926082057) (lf 40134926082057)) (lf 1499191) (lf 66526426767385) (lf 139104127525053)) (node (node (lf 31338296188937) (lf 139653681234026) (lf 31338296188937) (lf 31338296188937)) (lf 35738221977645) (lf 9298167940976811278492) (lf 3293455)) (node (lf 53330676293661) (lf 117111747322053) (lf 16712081641) (lf 3514795)) (node (lf 7181000739) (lf 7449862223) (lf 132507192090799) (lf 1105972))) (node (node (node (lf 1433745) (lf 105565330604086) (lf 1433745) (lf 1433745)) (lf 855784546461073558) (lf 136903762026649) (lf 141304358756543)) (node (lf 7969822190145161576584) (lf 69823350956087) (lf 15101321375) (lf 3522857)) (node (lf 11476967587) (lf 12101460469257547055112) (lf 1925227) (lf 3309941)) (node (lf 11611234469) (lf 62128917192781) (lf 13577312605488510795824) (lf 17046683655))) (node (node (node (lf 1712273) (lf 136352327729216) (lf 1712273) (lf 1712273)) (lf 66524279119913) (lf 121510733373595) (lf 141304224751809)) (node (lf 6241394717) (lf 1144019871287656606) (lf 141302345490653) (lf 3350935)) (node (lf 30239321546787) (lf 120410416455883) (lf 62129722712141) (lf 3539325)) (node (lf 7449600047) (lf 1728659) (lf 991317) (lf 14630469649)))) (node (node (node (node (lf 1122437) (lf 128653061865496) (lf 1122437) (lf 1122437)) (lf 132503030849705) (lf 118761350283414) (lf 17114816747)) (node (node (lf 87421443301523) (lf 131956025983066) (lf 87421443301523) (lf 87421443301523)) (lf 1116998273120665752) (lf 139103053766861) (lf 3383707)) (node (lf 12819112095) (lf 1450199766641705027) (lf 16040927431) (lf 3391835)) (node (lf 101716705222823) (lf 14832771277) (lf 1957999) (lf 15033475168))) (node (node (node (lf 7379382255801213173892) (lf 139649252048936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1396149973103861782) (lf 14564368537) (lf 1139548160517701820)) (node (node (lf 88520954929301) (lf 138555109113976) (lf 88520954929301) (lf 88520954929301)) (lf 95509714830349899516968988) (lf 53332690034767) (lf 3424537)) (node (lf 123705863954585) (lf 7822338331541218279556) (lf 16712016041) (lf 3457387)) (node (lf 129204361715875) (lf 14966989007) (lf 140203907735759) (lf 13422362631))) (node (node (node (lf 1695879) (lf 123157516910646) (lf 1695879) (lf 1695879)) (lf 31339772813337) (lf 9150593986187708924056) (lf 1153061708313116862)) (node (lf 6107160603) (lf 8523341871) (lf 14967070879) (lf 3424565)) (node (lf 12013887651) (lf 119310502125765) (lf 1630363545496281162) (lf 3408249)) (node (lf 12685025453) (lf 132506252353741) (lf 141303419363537) (lf 11274616849))) (node (node (node (lf 12013707411) (lf 119860189937736) (lf 12013707411) (lf 12013707411)) (lf 66524816023577) (lf 9224371956933029675162) (lf 141303956250849)) (node (lf 14832345243) (lf 35738222010401) (lf 141302345474265) (lf 3473729)) (node (lf 100616656707747) (lf 129207314800843) (lf 16175177963) (lf 3441023)) (node (lf 11745452199) (lf 119311307530437) (lf 696373) (lf 15704662122))))))
set_option maxRecDepth 524288 in
private def p2189645 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5250dc6670a15284602c80490026055c1c1856e941f163c03b80750ce6150c2f549c38b1e167c27f87f900ee01d40398071008a0124243852f0b7214542f5880f0ce619ec33c88070fda1ff425984c10676102432287f10efe1de421887630ef61d8439684ed02721f744e180d8933f0fac20d44ff88e2283c27484ff133e28444034a1985a6191a50bc61b0ad1285629a85148d6b1ad40294a138a5e1452508c5f50bee202c25287f4941f01140248a0f0965273e2c789ce9327264c3034a0f887a27fe34f880692cf259c303499393fe12ec3f487ed0cd2264a39ac7370e6928361f5876c9417145428f8328941319bc03a807305d20a1c18b49ef920227ba503c0550f5a030c03d80b0940b174c501c7790ef61d22500c5f5101527fe13087e493df17d4403447193de11c44fec80b13f717f43f249f9851a035a238c47100b2015424d84a509cd27c61ec843109d527be022804909aa137425b84710d3e201c33189008d371a6c39a4921859a17542cf865a8d3f17e43f244bb80e601c412c826704fe1fa43ee80a7087e035a239c0a7125d11c6024804508e2135426e84b288e312ec3fa8471100601dc03a85f7100e19cc2a1892088e3203c25d89ef0ffa012402284b307e611c4239848713f21fa425e87f50d3e1fc44fb89fa8d3f27c4396869f0ef219142d087ff00ae011c2c2856f0be608bc0e049f9901e1fd425e89f913f717dc40349f993ee1fc44f8872d0d3e1de435c49f780ee01c44fac34d0a7a111c1b549f3888e185a4f8c42707b213aa4f7c4f509ee27a44f6c8ff100d257616b895d130527ae3bf86e58ec61b924f4c5f70fe9279e2d085690ffd279616986488977012402284bb099612e234dc9c90d361d4a4b3c9670ec1065e10c819693c708642ea49b3851626ca4f0c5a10c89277e24d847a93bb0a1c3f449db855618fa4ecc18b0a59275e0c5852893ab0e1424249d38c3a1fe44e8c2d31255273e30c86650c75273630c86650c711c0e30c86388d3b1a7438149cb87b2174a4e4c3d90bb5271e33c8640938b121c19584129387096430348dd91ba08fa4e0c5370ce6184a4dfc2d70d2f08f437286970efe191a353c6a700a50b5609882d5060d26f6156830493770b3c11e46a58d4a010a4d6c18513591d1622188068d1b10e43fa468b8d1a1a2a2d7c0530b5e1adc3948744937306cc0db846d08d60374070837506e2237a164c2d30c950b1e164804b058d25061f6847e8b2b19ec4dc891f0b2a25024dcc63d0c7612bc2cb497787be25da4dbc083016126d614189b3830a06b248fc2c3123d26c61d0839d0a2926be2de81890a4d26b6141824e935326a44d5c4a90b3218e24d4c9490c7218ec255891e934f239c1c1498f86a2263a4d2c3a3067d268e009834f0a4a14a42de818e934316f42f4499f80e601dc3fe84430a15266e4cd85990b361acc028899d858618f24cdc6390c760b0435949998c32187446084c11141265e1f9848508f6108c04084a101d5265608e812906291ace25086b293270ba430c865c932316e4292492f887e24ba0bfc17f04a51c563a88714931f16ec292498d8ae614524c5c18b04a526260f18050930f112c30b49858a2a18cc205498385ae192235cc2dd0c911a5602986950d71260615a82a492ff0f64278496387e6258a4bec219033125ee2c880508daf1a7436b46d18ec61b424bcc33b0a2925de2c885ea8b2f16542cb4975830a149a4b9c4e312e3172c32c496f869a14924b6c64512d7245c3964969840a019a4b3c6970e61259629b86108dbb1dc436e4963899610722cbc59700a11b0e39b86c292c30d3420f495f8a7a18422a7c54f0c2125763bf86970dca08f24adc34d08411b86370877b0df125660ba88f092af1a5c3b049558676102a4a9c649076e191a4a8c2d70479253e2f6841c929b102c2f686388da70cf402846998d321b4a4a5c4cb08fd25262cd8050928f14fc4a2c2910c25250e2dc865a928312b431c476f8ee21dba49fc5310a4924f6221893b8d06184249cc9170db524de21e86168d9f1b3c3bc4935887a24ce2988616926312f4324492f87d6107a496c61d08fd24ae2608648925312f420e492787d610e426a841c924b137c21149238b3e149a490c58f0bd5247e1608050923b245c388491b87d6246619d84a50815245e3bd8778922b1d843b1874c922713742114911846208bc00a490f8cee243614386128dd71a7c375490b8cd218e2484c677120f0a1c30a4905869a23e2481c33b06d91b5638b86d4920310f447fc5310c211c5e34d871691fb161430d863a91f70d34294470d8eb61c3247cc3eb0876107a47bc44311eb14dc479c67f0c2123c61a6853d0a51239e1cc88e691df0fac21e841c874b146428b83a50b260142476c5190a2e0e9419f48e9879623a2475c5cd0796019a39dc77b0e7523a610480668d9f1dec36748e7873618e22dfc5bf0cca1962347c68f000123960b1851a91c7146c28a854b02e51ace24f80508d4f1acc348c0430d221a9a345c68b000123861c0856e91bf0004021868b0ed61a9246ec75d11b71dec37048d98b1a162c02848d786fe138423d48d585ba191a3b6c34d08351a3e029868f0eda1aca469c6b300a523461918568919f060429448cd814e107a465c1850a5123261398856918f231442b82731081231613082671085) (ReplayFast.packedGroup 6 0x123444e47a585a60b7442b479f8c921ae4522479b8d72218c4f088608f2f0f6401b83588f270f34273812b0a3e107a3c7c3ef0be501c6038878f086210dc40e478f910210d440c40719156208c2198886808301c4020478b8f1620ac13288108f1709ec131881481db024c207810d07e203b23c3c5fd10811dc6208810908151dae05682508ec700d4019852c8e6f055c39b475b90260a344204759859e098c181475788a61d462a4861683b715a40ed85708e8704e413d83088e6f075c01146e18dc20c0a394c67d135100563cb80148e471e4c39b471f8f521ca238dc79f0e451c663d2871e8e0f1eac38d47058f1e1c6237bc78b0e0d019e3cd8704805f1e1c37b401f803e00ba020c01f008100f600f803c807f007c01f401780d2009c00b400d801a019a005c00b00cd00260048066802b1f0c00a47378f7a0052394c7d500291c8e3e580148e3f1f4400a471b8fb2005238cc7b700291c1e3d880148e0b1f1c00a46f78f5a005202ec05d0029016e02d8014806b00d400a403380660052017c02f0029017e02f8014806300c400a40438dee010a000c6f70001014e39480528d271d0c34946bb8eb61aea365c76b0d950c7e3b1831e8de71dc438f46ed8ee21bb235bc7050de50e4e39b83928d5f1cdc39143b98ea20ee2300c7590c011aae3ab860087731c6c1dc43938e320e4a18fc707063d014e35b805280871abc02146a98d52010a349c6ab00850006349800091d718744cb48d7801a268a1a2c22f1485086e1428a3a82d300d4475413b80da086a045c06b0275006600c808a8037006c0b441678036059a0bcc02b02f105ee015817a865f00b41a2401d803a0cba2dfc6190b7d00e631188d6802f005c01c43db80de0f6a474c54913e50e8603b83a0804b00944d243e9806226da1f3c07707cd0106017804087cb01dc1f443e180ee0f821f1c07707c9025603b83e28043008404a422780ea089a115c075045508b603a822c829301cc0a4403d805e00f201fc02f007d052e039814a91c300d447440b1806202c20c7c033031d0cfe012833e845301d4114414d80e605320b9c62311c1008e011817293ef0e5c4fb4a6d8a96185a535c13904e20c12534c03b01ad299e1bf847a94cb0d442964a638bc60f042f54a6186fe17142b44a5f864214a239fc7510e7d1cf60ba83410a511b7e3b186de8b071dc439e45818b02160c02846b18d62014a52ec4d50cb907de1ac835b063a0cba0fac1f703ea08f2262c4c50c911ab602187290d5907b60f681eb0479296e01d80ce94b30d042924a579406175252ac4dd0cc1294e1f985f294a31dbc3a54a4f867214524bdc59312f52936311856a949706141274a4985ba0a92523c8d50c8e291616988569487062c12b42f7825204b447742f585ee018417a4a05940a2352520c4af095a0142254c4a90956014251fc04d009e0b1251ec66b0c2128ee17380a304a123b647680250a310e861d083e0945f05b428b4969806625a2516c021004a10422a7c4470a9d28a61f5843d081d289e09484229447004450dc01314351ac63b586b093ef0c8c1c249ed8cc61d3a3b0c2190bb509262298760812f02dc23880550f0e1eb41f98a23100e27f430e8097089627b421185f3136e092c51385290c1214dc12449ed93fa02dc30e83f308e217cc4f68a2d090927b605b83f313fa18745118807012e111c24d8057008e1e1c02c8049064e0e1419f89ed0b0a28ba4f6c059064e01241c2851f0ace145204bc0b707e611c420d89fd0c3a025c4f685f28d7f1d8c35f49ed945228ec488409788e202dc511880713fa0fcc20d841d09361874039807100aa01143c387ad13da18cc4fb85f3010626dc04b80d894770c9c24249f78c161e1c02489f7069e0cfc28a49ed944627b251cc68112c928de2fd880a946b150c30b4a33887a28c614389328e271d8c3894a0d88762832374c7050dd128be2f9856b02be0702516c055008a28ae04280ea92231e1c3d6891094530154022823101d5289e1f98423015a1874117899707020052124c05700b217cc12582490a5a19742e74a2394462802512c2fb0621288e05b849b13d128862e18658943f19942dc874e943708cc2f94a1189fe1bfa4eec07500e60b3416e89dd062d279e04c88ee9387167c4f3499392ae181a481c1810a4d02de05b89fc8ef714c42934779886e181a3b0c5490ec102de05b89fe8ec301dc0388902816f14c405b474f8c32196227fc7510e9d02de05b84ff008e01143c380490c2e184431786330cea12cc28a84010a4e145c2f9819d02ba05ca05bc4ff00ae011c02280590092270c05b88070ec21de430d85310a2a145c3088a110cea12cc19a8383038215ba3bcc05700b2173c33188fe8ec318cc47f40b79386200c2cf84ff08e201dc039807100ae011402c80490ef215cc31985850a16173c3fe84b3016e1d843f8853306d91d8621883d90ba61d343b18761132502de0398071090e0cac19d84090fe210c41ec85d30e9a1d3c3b187510e261d84399835b0c0e13cc05b825901b21f723bcc9c31006167c3fc8a1b101e27a424384a50ffa130432287790ef61cb44f887f1143b14cc4bc4a1b89fe0124022807300ee11c450d84b3143a145428f899e943b13fc30c8049008a01cc03b8471143612cc3c387ad066a10042f9841b083a147c041851702b2)) (q (ReplayFast.packedGroup 6 0xd940124b2f842e1a9a001c003165d2d060018b409293000c4a44b4780062d1a349c0030d25262600189888da7000c3694abd80062af2128c00304a12abe0018aae954b000c55249a78006269a02ec00300b9016e001805a8063000c018405f8006017a019c00300651ec600187b0806b000c01a4a41800629024bdc00312f512a600184a88b03000c2c045978006165a2cac0030b29266e001899a8e53000c394491f8006247a359c0030d650e9600183a491c7000c47140518006014246cc00311b111c62f785f1090611c42424b5596aa000c2f88b82970f0e5c1c14b8583b207025c1c43d0f612e0625286790c711d8e001876296ff075c0e04b7d87b22812593c003164d1c0e3338702964f19f45934b7b877e0f82479c55111e52de62e1865a96ef02bc5bac4df08392dce057825696e30fac2f94b6f93261bf25b6c6770c252dae0c2825296d3148c21141f38ede1bea0f5c1f303d60c0a120c09902ea09025b3c67312c92d9630c85f2960b086458241cb83960c0a5a5c0d1169610725b1c69d13792d8630d85f2937b096c16789bc945b1684323440d87d61032382c6150c22152c14b42e3831e14b204ec5ab0d610056171809d047d001e24d800587da104a001c015000e00140018b54802b000c00280070e0a17fc00a843d07d628b2170c2e109892d7e1a6845e96bb0c1c07a830296b7199c3a74b59855e0c0a5abc5f50e312d5638c85f90e092d4e38b870096a308643ac40d981b2035408e814c969f0f142414b4d96360c125a5c12102992d2621c8b2a968f16242c38050931318ec31c8517021626225a2c12102912d0e27185cb0cc12c5e09180b08da7103c208810b0da50cde19b8b169683002c0068030967f0cf45094ac580de01a45624b3d80f60082483c683120d2cee33a88fe96730fb4249840e95172a2c54f4b37895618f259ac5070a1a0efc04a4b2384de2c8a599c44311fd2cc6298893c965f135c2698aa4961b01bc58642df85be16a432349498b322522594cb2900e601dc238850c965b1294595c3eb081d2ca603980770a152c9e30d88fd05861ca2591c2d31646290c3244b2584ee09bc43b4b23855a29da48dc44112352c861f5895486b710cc1ad4b1f889624ca4edc48713b52c7613d8139060d2b561698ad496371a7439c4aab82c62aaa58cc33b162f0fac21d840a962b10fc2074b1387da126c2074b1187da126c4aa4add8c362b72587c5170a36152419f4b0d80da176257fc8ef145201ec57f43d180de0f42585c28d130d2c261498750960f14f44b749f9814e112c4fc475188ba1d42582c3d90bb12c0e1698a3b855a28ea580c3bd07c52bfe21e83ed1452102c57080210642250423e804d0c462bf61e1838495c72b8c23d4afb8afe145257cc51b15ef1cdc2b74af5869e1c62579c3fb046217ca578c52f0b1e145a574c48f15d12bbe1698aed855a29aa1eac3d50aee174a575c22f0be52ba606e846c95cf00dc1ab4ae595c2120a571c12709052b8607d807d00412a1e152870f8dda1bea1adc03706b22a1c1ad402d805a009c38787be95bf14cc4b74add8b0a18fa56dc5850a352b662d48210872b0e541f04ad785662b5609c830495a71f94004800d00161c123b6c4470ed92b462a48a82959f0a344744acd80161c62565c6ed0549094621f80a704a224bc12a822f0462102c190803295930cec28e4ac7887e208a562c35b0fdd2b0e19a840a958321342d0884e957f05d43bd4abd8c3a18f431d859b0d651cae29c896e89931a5439584c8957722a42d088a6957324fc1a788ec956f056c0e046e38dc61df411f8649013224a255ac12f06312ace43d82cf10d12ac6053896188922582557c18b06a22a92556c06900da0662555c32b0a352aa643985a110e92a9e0908314954b00340048032954715841c58562954315fc54e4a9f806e0d6a54ec52f0a2d2a6e1a7852c8e4f010c393849095330f144fb4a97951e0a9254ac1e300452a4e2d985249523168446a4a8f8d6e1e12546c44b11fd2a2e38a86c092bf111c4af46c588961b12544c3d9086613aa4f3c4bd13cd2a1e18e832e950b0f642d085d2950710f43084a8187d610fc53fc0a7083929f621f840a87a7122c1e984ea94f7146428a81e5004529e64d883e094ef08641814a758242139a539c0a704a129c610c8742934f186c2c289a7148218e24d4ca7107b226a44314a7190d60a1c42c4a6f91620f6444149a78b36186c31d81e303b2146c2b5856f066a0f1c4d347218dde1c844dc82a2948b0cac0b1851894871a743c24a3b843209bc18149f385ba08fa4dbc77d0c8926a61438874934b0fbc19a8328842308442ec49a385c20b7c35348df8a6e184a070c0e111bd1fe622b86c48e1f0f641ac46938c361a4c25784ad11b2247c31d40678ff20034004800b00cd1b1614986148d27186c31c863d05862362045c08b0d261b12000c0010e1d26664cc827d04e620a24ccc82d04ee210a135c99904d609dc4204999905209844154997933222aa452c4e309ca00323ecc3bf07920daa1ebc2cf05660c0a1e8c3d707a21a9a3eac7d510560a0440a47d584da09ac40847d1915e1234452414b8242052a3e5c33d0a351f1e101820702c11f0e0c4852c8f7b01941e2857103b607023dbc5390a491ec601a8031083d1eb61df83e68f5704e427747a9914e) (q (ReplayFast.packedGroup 6 0x12640284a5f87d610fc2084a59804200345664a5387920f344ec471980421c6427284e300111c6601084e509c6002c4528718946f0084520859c944b22f416b88748a170b5c11f439f8a0e142c1cf8094941f0fdc058460f8042094c294860f0a4d28261e38a0787e61214489847b140303fc04049ff80f602c24fec5290a4a27ee103818e93df008425184a700a107062b78569040607024f4c20103812776010833b12aa145428c8771074e079402849d387860c9c1c149c380420dec028849701ca11fa47dc54111f525a60568256922b05b43e349118b9a1982407c5070a12110404a4081824602020a4c1010291202e2ba884c900f14bc29348038a66149a3ffc26d10811b1e36586c68ffb0bc41778ad28ff30bb41758ad28feb04b428443bb8156016a1cac3bb07291fc616988428fdb110c20d47e989ae134c56947e1831a149a3eec39907091ef6242847b01fe03aa040c08101d51dae010865d0c1e19623b1c8431082204c13282cf15ad1a7e010800916811a36052841c8c970084005800d00121c7a307c12911c106be01d81ae8b23081c02b44bb815e107202bc02100ad11c62988470896b08c43b544b18962013425a447195be2ae2180c591167d09461f5825085970f343de42738c462982124c4391659055e0ff8ab6816f057c5c2409782ae2dfa03bc081162d01d601085cb02d20164294406780420024006800b0ec50166010896880af002c55240558046146a010c05900ae015456980210fe21a7c40382490bfe1fd2024c2dd0479011e30e8a52808b297c19f4021804227f2017c32507d60cfa010c021141e27fa010c021005e201a010c04500ee203c34687fd10060f6401087ed0862280434687fd00ae015402c861b0c3a274c3ff80670efe1e043c185a10982255c27f87350c0e176418084f0805f01145e88049066a01dc03a80210d1a015c02a8059012e14c428b80470d0a186c30e85cf09ce149c0aa8bbb005d011e4808048808b012403a8021008e011413980b7058a18fa139c0770092202c010868d0d0a27ba024c077101e1a343fe880307b21fd4213804913fa1a343fe805700aa016430d861d0ffe019c2d0827280932f440248353067e0c8c19280110d1a1ff43fa842700ee203c03a880307b2015c02a8059138609cc03385f300aa0114075847084e71304244896d09d501de4fd880b0c3201d404b82cb0c7d01d634687fd00421fb440183d917a20cac2878075100e10c403b827309761d945e987150b3e296203bc9e9100d01d65e68047009216745e8835300ae016403a86630b9e01dc1f5804700922f342ce80750cc6203c316880317a20cd45e687ff0a1e15cc34687fd00421fb42f989110fd2281c4c1878109fe2a1203ac097008e01245e6859d00ea186431e82cb80422f1203acbcd00922f441a9805700b2173c03a8077867e0c8449f407597a2143c541402197a20d4c023804913fe245419f802117922f34287859d00e719dc541402193fe01dc03a80210a861a042f5402197a201241a98915067e183c40789ff012e0cac34687fd00ae015402c880307b200843ff85a113f6202c33b89dd141218744a387f900ce1f843ee84c10866192c48e8a9e80432f440248353122a0cfc30789ff0a62145c01082cb012e17bc0398a098cee18e2010c531012e011421e8a290c2e0a4c01042cb8d1a183c5e8804906a6245419f89ff012e015402c83f10be6188c2738bba80e701d4039805700aa011c022891102b2008c14882cb144924565048bd10642183c4ff805700b22f245e6891494132f4419a87f513fe282433b8a369413004c4ff80470a62145c4a38022922b173c49f460f93fe2f44307801100260c945ea8a090465183e4ff866f012e2f441a9804500920cfc5e385f117ae143c48589150c1e103c03f8bac97af2f44024835315060cfa5e3cbd100920d4c19f89ff0cde2f1c30883ff17ab17cc30c89fc94b329641aa4bd38d1a1ff421885731792200c1ec86950ba52f464ff809717361fd402b805500b217fc5694bcf806e09ec0cc4bcd8b0a27f25e5c00f00412f262c789fc978f1a7c298880684e709cc3034bc5808e0114162490b8c32242a5e1c5f915a52f062148606977f0acc5a84bbd866a104a5dcc54b17712eee514807b11dd2ee622b82950c2d281e04b84bd145210f430b8a0711dd2ede16b8b88976b05740c7492382ea248a5d9c29312652ec614a8a6c92270fcc489491580ea01cc023804505960c6234ac9150c0d16c634a85b0975f0b345764bad8ff20082366c011004105ee366817a83a707340e9830897570e441c784f2975313044c1468d8d1a27f2597c28d0c2d26361098b2e92fb00dc13d897c876f0cac4c643ad875a0edc2e94b298b422862346c68d0cea27fa490c38108f5232e4c9877e8fcb14d4465474592420c0a346cb290e8a2ca42fb868c84e709cc3f24ba784fe181a5d2c6670c7902de24d80b6974708942f14ba18aa20a2c3094b798c3e2de25cfc69d06052e7616787590e8f1c3c15146958d2a1d1a357c6af0f052e6e1f5843d08152e661d3810b00a12e5e2bb83710abd2e560c18526972719a430c85cd05d6196a5c8ca0d120a04ac0584b8f8cf608942f54b8d90f226ec4334b8b8f121f6c3564b4f87da2d3c4a046f78fba002c00680090ded2e2612d823c9707) (ReplayFast.packedGroup 6 0x14c44c0c49b182d232610486588e3f007c383c53300490c2e185889486cb17e41b0c5f7108d0c2e2ff885085f709fc5b742b5856a0acc42141fb841207ea17cc0ff09090b2e33b86c4838704b417d8205041214b207fc0ff024a03aa00fc01f0c46070c6068361066a232419e836505f20d8419a81c31192007c3118c0d06ca0b2c298800906150d961f68623181a0b344a0847b14ce036c075837f009603f44f4863f149a1c7c2cf83650e0e2b4c4c086ed0efa191a1b2ca6700622d5a1b0c01f0c4630340e18361025a0b2c006865706ca307a17cc639180a0be260fc12d0def0fcc60f4361803e188c60681c31242195c1b283610dee299c611c0310841299e31183fb14ce002237bc12500b60fec23f46578e361bdc19f42f98cae0be25abc03512251bde02781c086172d5c38f401f803e1bdc30e8639061618fa57fcaff1813225c2ff885295ff17f42fd88469583230c535c5fd10a91c8e56088548e370e5c191833e803f30240e1801f05ea0be40328aff13ee1bdc30e863f090603f40758231008d1bde2988c1684871f0c45f401f9812070c166862118460cd41f68bf501b601f4612865709c2133c55785f3010a03ac02e87230e3e007c018871b01f20bcc1598243054a1ff406786ed0dee1bec5354c258c423092611c4dd1845302603189f7181130a615682a49847070c3108c2318520fe41fd8aff00b60bca614c47f08f604944fb8c2780ca0bca611c6210a22070c1788c250be20fe41fd8033003e00c4611825308fa01f4075804d01f20cfc58783650a9a034414f4c258be611fc23d8085184727dc191805e982b0fb460a847c9833306445f4c2190d2098442a4c1f89b62e1434f841e983b17f44274c1580fa103a464c06318292316462886504b621da462c8c511912ff6436826710b50bee26d800c80fb01f417d4aff87f20fec02e47c38bee225a0e1c1c317fa30540058201041201641f68511149a301c57f89f708f6105c3e14c17982e306e2fa8c198bfa214260bc8bf0bf2214a60ac12d024a250423e862313ed2bfe1f6800f180e2bfc5fa4c13918230462fc885497fb070c2998bfc981f09ac3034c0d841208042b54c0b8bea17ec44a4bfd80260cfc288804d072e2ff4604c12d024a11f623e85ed09012ff6005805917fa0804603c5ef02c12ff6007800b00b203ac10084830be205825a7c2f105de002a57fc40f05f703ec07541c380c601945a782fb17fa0fb428881c294a72bfc5a041c3845e0194031800f04e6062c0b08a530386012c075847d17ff0f0c1e389d8969f2ff41f68063001e1884270847b169e0f0c07580fb07da103c310891316e210fc11783e897fb004c5fe83770a660cfa174c5ff109d087e174821e97fb01940318bfd17fe0bea602c61d1807247c31f4c0186ca0d8420d4bff845e1444032801304e614cc0c5833f02c2013c0e14bfd8c4213841f9847a97f726643034b37893a28a24c8c537132115162a289789243188c1fc89208e5319f459b87288397135c269800b03952fe61ce83a30a192fde112853b03592fd61f68b4f13ee120a557c49b07da2abc31c8585129203f40838b4f090627dc2094be98b862fa25f9c18117912fc6292852d0a6a063a5f7c535076f05b4476427d84fa086434a435589fe1c542e983b706a92fb620d841d06a2029434f4beb8cbe198430c868897d3187c3304be78a6a149a070c0dd01c129de13e8a76914b0d34452469588621a544e44be5941a241427284e30d3d18d626a8a1e821b18d40864be3846208bc5aa4be18a6627723cbc82511761e5c4564bd389ca138c5f0818d17a608bc5eb852c97a7063412b8bd308321f0a5f0c231001206344b44bdf845e016a5eec2c312912f6e27d84f708152f6617880a904ad2f5e1a7803497ab02bc2db4bd397a2095c4b485b7153600c25e8c2f116e52f362c88528979314d42944bc78a5a16ec2de800a978b1cd427841fb83f6179a0e5c009001a1c1a0ccc1cb042a06625ddc0ad07ee108a5d6c5c70b8a1a7a5d2c5e90bc2078411341f189ca02bc1788061068a148c0f8842307ee016a5ccc38103812e161a78351001200d25bfc18b0016172c5324a558c4229525b7c43516de2c5a0d5c1ad035607741144b4780a20cf420549c3809a040404a8504914b150429545b78b96173434f421f8d1219620f8c8a507ea108a0e3c4d11385059e2db821f0bc905460a881f1038e059a4b6c96d09dd1b1e0ae8159035102762d6809c82cf05e43638166968b17b42b881db02ad2d0621e899e967f129430c8ba4965b18643338a5c8aab1554229828b0c2d140e2868b450a0510564a4850f020e1052593c16d0a312c5e10c8b1c837f06fc0054ad7894a1c0a566c5cd0cb516be1b886a6839f191c4a985ae8397073c0e54abd84c605dc4a8402180422e6255cc021164d000e0108002929300844a44ab780422d1a349c0210d25262601089888da700843694aaf80422af2552c021155d269e01089a680170084005400980420022006c0210019229601088a494830084520497b804225ea254c0210951160601085808b2f00842cb4595804216524cdc02113351ca60108728923f008448f46b380421aca0b4c02102d10e9601083a4807b008401e403f804200fa470c02111c10146010805091b3008446c44b189ee12c2530c021093a)))) (q (q (ReplayFast.packedGroup 6 0x8fa28ec1710a3932ee1e18484894312843598949197305c428b417f814e05fa65bc05904a532d6026804b0b3932ce28d801f0a2d2c6e58d84f2995f0f646574cb187b20d52657c98d0bb1312e09c8c4a826b04d42764cad84261752655c585116d32a62c28ca5012e29322f4c5e907430e842f14c9b8afe303224fc543093d307e008801304652f8e30e872897a7126c5e946f789be1bda4e1c2ef13852f662e687e0940f18845034b7984622f624b4c23112d1269e0e589a69357170c632861f16f225cc32c84e517c51ca633e87291356247a5f1c0590a5a019c1008571181a0e6c4e94a258c862892370c25b0dc12f4e60f8aae938717345e941098212270a31bc40917c5105631b841497df004c5f741c78c46071a503c4dd140d0dfe311837e88eb186c23a4c31887230c217cc2f9124128de1d38a36954b06345524c9385fa326a62cc4cb19252abe24d8c58892f187424b41cb8c3a2aba08dc4d5039503e608d80f8970f0c8c5c3402183ce00820d7c28f035d329e035806d061132962c28516994705641194c998b0a145464c8516951f0b4c50c8a8f1851127e339849e994317ac53183e0893f187424f858f1311308e1f9841d0c4615fc2f98517010605646114c9f8bfa230a64ec66f0c252cbe22d8b2e95ef1c6c57b4c9b9922099440946d78dae1d5264cc71b192f30dc04b856e992b309c3304c8f902e0b3c40a4a1b852a1d421ccc47f090a0e641c28c8f1435324e1f98443083a1fb4310866d0ed5324612d825f102d323e00883fb18f21212646c87d0bfe2112645ca4315dd322612e827510291b863708b888e8722ec10c88ad104a1e5c5a98742990f31141ac4c8582aa00ca641c01101610c560ee81e30629127e2cc849f0c7132060f1851a98ff09744284a0188f628042424a518566278c528862a8147028c12b44758d6611d42c68c2a8e771cec3a44c7d85d60bb424a4c7b8b3605bc28d4c79878e0e1263bc9490c7e146c63ac1e3058931ce4538139103d309e0318c2698e303f40284c6f90b617fc4204c6d86f615a2194c3cb078e0ca402f4a098c420f2c5044c6b83ae05ca1bfc37f03b5035e08f812901ad192e17582ed0c950bce08f82f298d316d42bf8a6692832504002812500f9319e4a0807d0009299e606856b012e146a4eaca67001a275218bc28f062d319631084dd0cb1318e050803098c330940024c5f886a10bc4474c5d909610d44094aa7825a2a9a62dc2c10c8131661f6840a98af2794421413f827e01f262ac05f07092e66311801317311c76147814706310f6e38e88d307b604c42774c5380d601b41834c5186f60ea2627c13709e5313621c840a9897026405d4a7790c620ac53b885695671cfc3c04a59908a098442c4119908e098442d41178232045a353c2770502204a08bc117017504ce09986a68bcf179c46044958012296207fc49501fd0df61be800c8f4b1e945594c3f808230fa620c88f07b221f2611c035184530f6174889281d7307445d401f8a6203ac19a801e89a30f342e744cd899a13440064c398bfe225a512c6491872278451245e790ca0b5c43b43bf877e0f342f34c3990e6260c4304c0190c20b5c4394bfd8312002a512ca2510c5007e298801e97c70fb46128bf513ee1c1e031807c803f1c1c6008c170c3a18e4297801f0d0e301419e80eb86ca0c2a00fc5350a5e300400f8c170c3a18e431f8533055619f407583ed17ea30e432b80db08f6304c4fb806300fa2c4c2128be3116622e443287a5054a16846204be3981e17e43918c4c81d71c6c075415b94862862075c3f3099611ea00fcc01182e14cc00f852f0a6a03ac41d88b902b6301419e830a82b7230430e863f055621dc10c815b07da195c5f1886482b71c6c0ad856f10ca06c45ce40eb8a6a14bc6008c170c3a18e4299801f01d61a1c602833d06c903ae30e863f055618e433e80eb07da304c32b85f9109e210c414884104322f8e5a88b9d0df206c448b8a4d0b3e291a32bcbe30be503ae139871b067e195c0ad8c3d0ad201341ce800f09a2167c0758425189631342fb8bfd0c0d31363ae8917148d312e2fb8898989328644214c47849e030c12b480b9016213a622c7170ea524961f9892488fb04ac23e41238246108a23ec12308f9310e2fe8c4281f303e45154c4391aa2102240c093081d056e13986230e36195c61e856f045e0d140ad812b0901310654788d4986700fc14d81a4839b17640e685d294e3206c4188a7110d93006600801f09ba2fa2600cc0107da007c3108c32987f0a640674c0187e63002121cc0b048530f638d8657186e002a14ec0d10539300631084dd08f6300438d4c3b80f600c261cc61d183e13ec31c4c378ad2080c2b7427984c209e440a417d82fa058261ac16b02c12f7e1188bde81d71204282811b01d530ce26e8661185e11ea618c4cb133d30be1e389f6985b107c03d87b0985706f42b7415b824603a412b815b00b5309623d8b830905307e30e8bf516262e0e093807c96df063412b4b579156208c215889495a710e44b14a67801203aa4cdc1290d3d2606430857510c51c7e2028b828e0f260438342f987f2188c008838105f1125e33b899a838722642ff8854803f1c7c19081c3003d03fe24b8050803f007c38f801107f20c8c19a80ff090a187457f49e980b214b238fc01f0e3e) (q (ReplayFast.packedGroup 6 0x1e0427f85a1117e20143d1846101ee0f64443843b162103de07b84ea822b0454092c5f9109d04562658243002217dc44c84bd112227843c187350f0213fc66a87f30f2a223c23081cb10fa14cc008812482270454089823e8487090c2fc83ed07fa12f40088461109a1e343f1884110961c8c4f0877f0f021e0c4ab84ff0e6a072c1bb88450c0e10945f041cb88620f644f880f78ba613c407b81ca86ef09841368a59102611545f0426797c22112121c0111821072e2bb85790e4d00e625e80110072230c45f886710f228943bf86e512ae132c1338011118622b45e088970a16026448288890862181a092c4db069a081a01cc03906160d9401cc01103961a1c27d8bd28023004462c86210022133c01c8243144100e601c84e1007200443388376807300e41e18011099e188424a8243024a297226ec171074900e601c8c0b07860044267862109ba0fcc52e8659024a28244ea44dd8022199c01c87c287870044267862104860f0a23bc8c914b90f0e2e686588487004401c866704850c5e09e8316802300e40088afe83e721e42fe884281d30acc5df81f30c55004600884dd0c42198c4f6865d0b860494074801109ba1884331897115a503a600884dd13da170c31086630cba04940b440118072090c074801109ba18845f485c30c1103a626e862101d2282432c866911d503a61e1801109ba12540928a5501d202bc0f88913068a2de457a40e9878613743108011092a0fcc01c804701d2244c20d8a07014a01dc4fb845f08ee11fa074c12514aa0fcc01c86210a3e0d341a787dd11da03a4651459383e22f421bec5930bc90dde03183f306a20df41bb8a0694cf14bc29248eb80c60fcc1a8837d06ee23aa126c24d0a591ace62f881b08522072108c21111a50f0e01c8364824b0fcc3108129024a0f0c489447788ee1aca4eac009198d1d1e447886d108e2bb440d46098b0a299c67c8ca88b93218c130884e842f085c2bc85d485a30ab416881b50e8e28ea108cb5d164d03e62d28210810306145f3407d83023342008c4dd00fa004429889d4802301f426e83f30c4201842e68911040a004432c8065010210743048cd880fb00e4121862109ba01f42e4891104021614526407d87e6018403284dd0072188448885cd17260bbc102801101021f74489841d00fa0d3422f8be70be603e461f43d587aa32ba593cc53131a2d6434847bd855e1a42008c0110a5a0fe419387bc95a714c42c84a698a7e2e52370c2ad0dc128ae2a08cea9403310444949d580c2019466c8be8890b053406843c3878612124a0c8c5118e21423ffc54d164d09e613c87ff10251a4e03f8b54893305c40d344778a66332a1e1c3c3064e1f721ccc28f14d10dfe51f863e85f319a434942eb820e019a10fccf110a5048e0b7851680cf2524028863f03c6145a01cc62109ba019c5f482f9024600e42978c69080a308a091c06709ba00e4249837e80732fa41f68621007211fc4a0812519f23362033c4dd07da019c2dc852f14aa263c4ea8cd880cf13741f6862100ce048c530849b043e28ac6658a01080a107210fc0670b96188426e812307da147c503842308ee2f541cc412387da17cc23d847f185e31e40428c6717ae048a033c62107da17cc56984dd19da29546328067093a126424d821f05d61a2429a8be703020bb45c2852480cf295431083ed09ba11ec23f8cf7128204940338cf919a50df626e862100ca0d4464a8bbb06f92b4e26e83ed0c422b4c6188351069e02021bfc6210b8619645f48ced14c2126c1bf82eb0d120bb40334a2b99a627dc28a8cb5199927560318ce885c70884188819d03d1087e3108ced05d60fb4330821f05c62ed44ea8a2b197614b263cc01302b231e41cd851a99f3143c00f4cf787da11ec032806113ee319a171c62100c6049417887dd090a004c19382e285d71734488865905d61a2267aca1116a133ce435885916a220ba678cc2910f133be0c18be699db0fb431084dd11de2d041a8834f01022fa417b853119b1020650083850fba01340404ceb830614aa674c6210cc204943ee8485064e149264ac5cb1929315633588de86fb0df43de4bff830a06aa1bec37d17fe3152137c26f102105360a68101020a103a3c7c011002608cc3c74c2587da309420744e18c4213844b84ce7866a29ea5cac5c7172933964768a7b0046013c19f4a4b830a0a2c3078a4a99c719d430845718b8e15c23a1c879107a1d0c4444ce18dca32f24d7c9af0015337e43c82d710cd33761e483cd0a4913f60fe81f90a4d13e627c84fd0c21080e0ff82030a4d13d627a84f70c21335666a8892910b22142d0888299b7148c2f24cd98b220164470852699af08242e74ab38abe2acc3234033806600d42944cc7801a002c66349bf992626fa103c5290a4a081c2e74cd58b42224255dcabb115d164629485910a49334e1e383c30a49334629383cb0a512bde2c28ca515ee1452667c0bf0a093336665851507360142665c51903ca1452664c3a70b39331e01a80310845331614886810aa2184a65bc0a7051a32dc539469f8aa23302213c0af0d3d0f8e1f1887d085620621f1c4270866206a1b5c36b06d20e741f14cc3911e17fc4254cc1852a261a639cc7310e51f7624287dd08fd31ce4538c7314de13c237bc4db09be002c37b4cbf84b6098c4144cbd84b6) (ReplayFast.packedGroup 6 0x2bfc44b888f01ae1e1434e878109fe007443684b911221684418813510b60b5c131869702ea23c4582887c826b2c2c4188897111e21b440d80f985a62c5a06bc01d10da225425c8b291121007657f80d711322254298893d111e12e444885a10f2a1fcc3e08677092e2db44a3895f0d8a24344468259106221f4620881b07c6216c26089e10efe1df43c087830dca1c4c2c184ff06aa1cd400a8a9f172e03e409a83b5063a007206bc8950cde14c457f8619159a25cc06b42458c3219b452e844309aa0bc430a8b5b048a238421048fd8f6204e423184f089732bfc5ac8b790217186c2c288fd0c72042c02881e309722c3a5bccb5d16f2167c5834b798cea19cc4498b5d0cee198c44c884710da0b4c50c87850d3a2c0c3a38a1b10612d7e5828a0314312d7630d853119312bde30d8af68b17186c2c5863911ce0e8c3934b4d969a1ec2357c46b0d5e19125accaff009e013430d8531013e3262175c55716b22d7428a833d0bfa230c30d8b5709362c4c1758adc96bb0fac5ae85150a2e0cf419a817102da014402d8091081e12bc64f4b5d8aae2d666558c9e96af145428b8c970e6e2b8e5c383c70ad51486009800f190a148428b41c7838e2b8a5aac61b0e4d2d1e1fb85f2964f17b458dc56b078e15ba532c5c514c90fde1fb83f500b52c461a88cdd16812be622b8bb295eb2c1443d4ae584321d842b987bc959b25cc32e8acd15a713940054aab909e204c42588430f622112539c8af10f622f43d8c3d90f61296e22787c7081e2b0c52ac09100b51ffe52689d30ad905ae1f883ef00b60cec3ff403582d600d461a420b801606240df85c70415293e1a78a478836134c513c41f0c12106a3e3c9ef168d134626b894f023a14121e5c7c709a2173c1e5841a9443209c2d0881e8d671acc5ab4a098a66164666e8590940f14fc66049fb8b8e002a194cbd70a4a0ca410349e797ae14b40a0805893ab149c66885ce87f30fec1fc805a8feb2174244885e8627108c5af841c828304b4513405f8cfa05043fa831280bb168445c405b80b6017c02e800a936b0fac2094459828e11641cc49a18b7a16ec00549718006108a346c5ed0d1902864c785ed133e107405080a5135e2f5a0c7c155031d25a6228870892b7020401981850fca23840948253069e2f7a48cc54b0fca292c48ac231045e2f5a489ca6118c111de2a5884319c617f443c439f8a963272179c619165a135423b8729184e0bcc1cf473d8d321c540cb873d06ad23ae3368610808b145c28a819d080a0e8c02248c98b0a186c31c8515114b0e8c4c448978886338a3eec2f100151f66613865b079a19723e8c43d069a14f450687c38fb20daa3decbcf15562a7a3d8c139086613ca393c58515f112560f0822883ab186c2c58c6c806b07540d4400d91b218fa005c00917861252004c0090016003401a8ad28e13129420746718b1e2732226c44d12310d2660483490e0614dc3388a348e071a1447f434994da14fc14a86110d0a14dc6628259087a0f7451e83488ce30a5c3408a828c6f11044ad462188a22b0a28ec5e90a3a2e92267c0a5014226bc01843a1899e13f42de83a08c13106409585908bd70d344fa8b070782081a213c93f13f614a2019c7e5069e061429a8cd1010225a4019822f068a245421345e1851629b225cc0210216146c28b83a30646007c02884b903b2177e30d856e8acf0fac5148411067a12da238c93f069e2b7c298847102aa0674672451d87c2013c11344fb8c3e15a2270c2b10f79026e3e888c2800300dc09c86bf0dca1c4c05d8abd06b22a7c1ad809b063a000226dc7a50479133e27e89a088ab299c2dd8ad2880f0acc31543dd8cfe110c30843c389ae110c20e43b58e121c2c3588043076a07321bbc98305ae33843bf436790be130442e4349918622b4412886710a621e457783198df2245c37e86e50f3e0c5e4f389f2861b04e421983d9163626f203dc53f19820c5c331843d0c2e0a2c33a807b007e19dc18683eb06920cf419a837714520d9c477841f07920c640b8816d00a202443d84319866a0fac6528517153225242cd862d063202442f984e70f621b1c030822886ef29043198cb886cf30ec4ff816d00fa06040308ca50b9e2f9a1a4c53f062e2e6c52086330a390c66589849b0c3a2b9218bc53f15050c362a880ab8ce62a0a03dcb91120a283403d80ab1626139c3ec83cd03422292181c9f9061a29ca176c44f19c50b8e33982431942190430981dd03460c3c113428f830a23ea107c58f0a8904d6247813483cb14fc52541d793c6280c52341af86be0cfc2038b48827b334c1c2413386060c14107813281af0bb466c40cf92ea1f9417388e0813f01444a48a4e80af00ec14781ad044a2fdc0d78057027a027c0f281d703c60b8c22480d6813f00ec112828f17ee06bc0c08377027a26d40d68051013e32141a4833106ce0f0c18b83190252041c06743c38bbe2fc204fc28f011a027a1bbc04d07ba0ce44bd8cdb06cd06b60c1821d03590d8e0328061043a06b402c8310813f027c09e8a5a84870c2c28a806503fa090c2f0430b8a2a298c2f5824386c629e211fc15d0bde17c466885270b8e159c571800a83972cfc38181071291045630e863681ef31ac5cc40398072045418588b9097a22cc45f8be311562f4c21283fd002223044f087830e6a))) (q (ReplayFast.packedGroup 6 0x11e45308623156e14c42f9823f0466024459b44cd8b0a305a23cc62315e62bac02d43fb94da1a4c47f43818b16212a0e3cb090d0906fe07f8623038d039e073805a82fb05b40be40e587da188c1c08335122500262c480ff0c462adc00483fb01ce252a004c58901fe188c004805b12420e042668531040615c2004c1bf0b1203fc3118ab701ca14c411f85f308f200242e28b4519a106fe1f98792801300240df85708f27162407f862312950bae17588548edb2fcc5f844d98a0e143426c80948eb7024c24e840e8b1b0fbc2f684ad1482163461581bd164e0e0a12dc531085a1d1c12d844b01d61d4633186108e8f14f4179425b84b61cb62258bb284b72c7c25a842d08962a34427860b04b6227c2fe88bb0e37090c08a4615869e289a12dc875117a1184431884f04b630f458885fd117619d412188a909822ea430a877f01321b9420e895109ce05d403089d4884f004c1a7842685ab14f44af896f11d6198c16a44b5851a029c25a85f113160fda25ac28d089629fc466872d096a1c6a396c44b119a0d4453f812d196e2384117823113cd1c6e5eb841906891bd60968cd88dcf0d344eb83f705e51b3e03d869a8d6f04dc27846ad8926132c6608a528d3710f454186170d270a4434243b5876a2054420827110ad0b5e42182d710a919ce1f9844b014a2dd2179c2f312dd185645e886306ee213a08ac1150089184e1a785248b5f041c63a4115893616bc08a8a288b5f126c5cd458b8bfa22b22a7c5fd0e4512e62fe881283cb17c40f2426f8972205c1378812897312e413a8271105912e6421827b1051128651d8810893f22ec43c8825115a1ec44444497969e0d444ec442d87d601121e2c3d904322c143a686d10e261ef21e0c53104850ee620d841f02561e4c27383c50ad1090e2c2861b06ca32941dc8243087a0fac5b081590d262c4c5ab43b98b0a145430d833519310ed66498c9110850dae0c088fa86cb01ec02240ab86e616ba054c53701560112043c08700b500c605480308653218443988a71752227218ec8a50c710bce223853d069a1db41e68a2685ab111c4af853d069a1a14329861708422f542db80a5052d0b2e2fc8828826b12944e3400d8c360032022c1350bfe17dc022885084cb1684502424585a627445218b1c84231a6c3d841a1827209945a641418ab22722087c2cf0dce1b9427f86fd13920b542bb821081f319f43204045808a174409a85ff15fe03e430c86630282212c0878acd12e61fe20a0c663112e110c122854905e5043e09a85ff1086068440980f90022212457f86630c321e343f187b5008a17442748489027214c44d58acd12e6257c309884d059a33643fe8c8d1556096414b810f09ca0f6439787330e722fbc4f685830d3a0fdc2cf8b97060e0c140a082b1068226341b984bf0771068657f80f90cc62a3207ccaff026a17fc0d080f91026112c1658843063a2cec425431d808a04d42ff885506521e0427f831d034203e4409844b176220a45828c8d159e1d44420825905ae256434b4329863a04d42ff81a101f2204c22588550c8e24cc149875b05ae210a18ec1350bfe068407c881308962ec457f80450ba2167c3918adf0a622bda0d0c1350bfe2bfc02285d10342167c3918adf16b9068609a85ff10aa0d94425878515fe19142608849092e312207cc69d063a04d42ff885515fe01142e881a1097a0d9442584c1109218741f980f90a6217cc3b6882919322fbc250847b125a334c4fb808506510d961478afe863b2bfc09a85ff085610b44258c8d0347152444b41a18d3a04d42ff885515fe01142e881a31092125c298884318ae225c3c1884b0e6a03e409c882909e20f6464688e905c6068447d41a3826a17fc57f81a309120a3c42541a38d6e04d42ff885515fe01142e8831d05fa19dc4a3810b109a1c8c4f0877d0de6160c235846d06e601145cb81350bfe1e343f187b50bf6089c06f80dd03450c7657f828f026a17fc4218855109604e4276872d061f245c62b40f990aa125c07c88428217162c085430b8da21c4c27f8ae485e31f0c1b5841b0842018c50742e3888e15244fa834d15be0f041b542bf8d9e25f2147c531112d011609a804505d1090e30d8c98808b2bfc09a85f70bfe2144339854f026a17fc2fb8851093e150c339858f0a2e1454308861304860e8c0128045002623dc011804b0965090e12186730a8618442c785170c8228fc47b82e2848719cc2a186130c22163c28a890d11ee251418588d7061e009432042278af206cc2b041a38d4a1ab44d186b10dea06d415f82a2826b0d9400e40d789822782023c63b0c7a166c254401d95fe225400e88930a6e19cc5b389c1008e3314486858f0a2a145c47b830b0486088c187818f00461904294801307460d7c19f4047912a0074449853707ba0074449889513822d9c33985370b1e0c2c121851703ba068c113401d808e2264008888d003a21b444a80d715fe211c33186190c22109444b895f159a112c447887d18820b3440d874702721bec38086ed0e6a30a427884650f61035e2988894808f2254298889515fe225c44780d70f061cd400e886d097222442d08135140e206c023887d11f60a3c0ba89bf10b5011e09c86430ba20d4c21983d90f622fbc278848707ee12f4260888d0c3a011c496847b010a1c6c1944135912a) (q (ReplayFast.packedGroup 6 0x21645828856822f17e441d886510ee22e410c82cf0dc10156027859900a903064b08449014a282420d401b8e8e005422588ff1266107427284e30ca619443bd85f308e2062403f8484802b112c47a80c48003000460b800110a2204c4208843105204cc42780150036212c16782fa803718643338b2d09aa25cc5ad898b124e011200ac84300022144099884f1052045c00a8813108232fc3f187b510aa0b5c4df8abd039e167c39185a90b4e212c30d80c10c0e1d943ae87690d32245c34e8649088e12f402986c903d2211401b897d0332006a0f4c34d0c6e090429640c190a210dc2178845108e283406089048267045c00088511082210c65f813310aa26fc420859f100e05d426d41cf908610d45d4877f12ae2fea099c619143e16e433289731286139402c8806822f2104409800110a21ba43b48843197e17dc42383eb17f61de42128266802b000442888291082210c65f8849002221544df859f05ae204c08b8425002a21143958441109e0bec42540158b3e1f8c3c687b5006e1de43b2875d0ed21a6438a88db0d3a25440fa8015033205d4296834106b20d5c1d7838d11a6138409941179092000442888291082210c65f801110aa26fc2cf82d71026045c56f8844822f210c42481e90ba20fcc00888550fc61ed401b8779086e1d743b389170d86073c42685ad0b56192425e8117083a312c26441cf91b6245c00888550fc61ed42ab81f5002a073a0f4c84f05f6212c0f48963108a026446e877880030a5c4208843197e20a411c800110a908e6409884311d2211401b80110cda3154424884b109e04e42198933087a211c2448aab0e621ce435f86d10d3a02ec0cb8239162d267e24682108003011414b88131082210c65f864305ae20a43c687b50eae21144d6884b0866267c21e8a35109e169c58b83d9000126fe409864305ae210c42086470efe1b944ab85f7108e142c04c89050ef221124cfc2971026190c16b88431052267c42786470f0a1a7458b884b135b110c499499f852e28d44cdc43d008900d60b7803f0a6224cc28b829703c21b1c0c080348b1b00fc1dd80ad09a314c44998b8509fa0a5c0c184b182e206a20ebc6cd1796163207fc0c508862e6c5a481490a1a2fe444840c5885a096c221866d176214c449e88970c2e18445978259148e11d41a8897701fe031424384f713de10740528c630016048c0c485730ef6167c25888431052294442940c5912e19b4221861708ea10b4523835104b22cbc49e8bb114520314049808f09ae1f1c0058123031215cc3bd859f0962210c41481d710a912c63d285fd118621e441e8867063228ea07fc5310886185c5d88475085a291c1a8897701fe184444b893d0cda3394476816f02aa0564116877b0be612c42688cd904161892062c443083a031411944b191da05642f9816f0962009420e868d0a2a262c1058cc881ff110c2658963018a030c1198b3901fe0094665441595ae105459f466d8cda2cca4c5c209133525de4d8809484d332244098269108125c629f897492b317f442244c598c62d2a16dc2db098912ee26b84ba89c7138c569494b88ae259246fc29711bd251e29b894595060112467c5ef16e51646467841f083602942c848cf919e0fda267c34f06a2133a172c2e505ce002a341c3eb09a6183e21c83510835131e307824e888f131c16d864885e3111c4af834d0d060bc401e893b852229b222dc45b19c524b622788f492431ec4489c22b0e652436227893a8003000437e48fb954a095a05cca8b017123c60aa80228e7b14f41f982f2845709ec01b86990e7a29144be41f987fa01120f4c34d07e6132c20d41bd837a07a460381f9045523ae22b86168bb7126c1f68007155e2f6c2288ae112590eb61ec89cb0bb60eb40f786b085b325dc2c7891f153a19040b884a883fb135c0528636834b16a416c8646819f14d406789ac81830fac12485f30f1e020c0ac815d013212f426984d70832002c1f4852d178e030c04980c103fa069432184a512921ca431f87a5055619243bf87850dca1a7447585f904d629dc285884291d72144432837710ed11f621c89630996124c23e8c14914b024c4a48515067a0cd445280508c2b298431245b78c2a16dc2928cef1709238621d89dc91af1c24252809307e225243e388a58246023a30ac5ed00c618541dd412b82562eb244ac03100b7016c0434891812a0ef4269899e911f111453f465b8cc6186432d488d81c617ca3fcc8ad07b222ea27dc97d0f6220d2099c27b02650c6611b831881db13ec07647c387ee25c23dec0e314b5136e11b84da899b038c26643b780260eda3adc43112fd05fe117817e8b1b0fdc61644fb87da1d6a118c2310b1911d61fa8a4e839712940e544218b8613ea1f8c3ef158508c623a83f881c70fbc11840b1845e02c202dc0e300b502b6056805a811b023402d408f811e016a042c08500b501fe03f805a8107020c02d423187e2016a058c23100b501e603c805a801f003c058434b8696112421044a19042128440b47959406272a080c4a71692040459a479384b620820a2c14516691e2e66f88c285af0b5c4204693915a21e409c88248c5717f4424458b856a18aa284c09308ae0342266c4a714b508fe3c58817105a09a442b42338a0a183428440e5906a13044194091899a01141f6858901ca) (ReplayFast.packedGroup 6 0x282a272c7cf0f461a3a270c61f0b6a15aa26ec5471745136e52a8412893b337437a444387ee2ac2203ca61093a13721d7c045182e114425283f0874f191446a84bd111e210215fc2bf14310ce630e849b0c7d0bc60f1810700a103de3118cb301ee10f400fc3ed002217cc0ac807f16261044342801f0c2107f605885f281cf18740738a5517ea001a064c5490dce031c584854905e1031e2a480c711d21b9c14b40c78192031c2a4895f0d0a2c1c1a681fd0b8a2f32198cca50b0a1cdc28a8ae30add03262a4873d0192031c01e81a305c5016e1dd805a8193186c6528585192e14545c383390662019404b81c68137101c04d847100e601142a480c90b0a25e21c6c53d07d60bca175c3eb0481026e04d81f9113229ac46180a900e6112c1754357933624ca04dc045107e222c4138037080e22bc219843d07d6110c04d841f1682026425e8a3310f604e405d86bf0e6211c4457897f117902ee09c827b0175026e22183a706420cac1a083eb087a20fc413840708e202c44458037115e10cc03984790be60d5c30d871501361ccc518838c874f110c1f5843d080e2e6c3b8834f016211c403984790be6186c25b83a7075d11c60548ac0888710f41ef82eb00e50f7e4998a39052d0d2e1ef834a880f101c47b88bc880f1744039810b15810bae29882ea821719d44d3810a8697128c28141c78ad615bc1e38382818f11742a48933069a17ac10380c719ba0d2a064cad1038e0322039c1f9113201cc194c44f16762b0208dc54b0d9d032656887570d0a0a442d3407383f201cc56040c38a920cec49b80c914bd01ce44c8531022a005403986cf107e030c08d8827007a21ec45788bd07d61f444458af505d309043a940c395060fac49b843d052e1d1c020842716220ba463180c3081e18cc0918a4085d310f447784e70242229406842679006114c5f0833b01c6055428c424184f600dc09c843307b21b0c38b8735017a2a7c3d88089138908ee2928527068205d42a7411b851a23aa087c29311d500562cf8531002a043c1748045150619bc560410f8a4e19dc5b68a8308e1005629884e1008a14c408d80150b3e1494293810f11de13942d684e2821f046c298859f0c26149c0ba8b070b5619b400880150652099c2d185a504b2026412382411876060408781f3047620f4419882f106a20ac159848d07470b3c0d0423b843208ec433885d1302217c4cf885884770864167823b0dca1bf41eb8b171159043e40e87db102e1e243d78819102a20446478219021e08ea120c43d02360fac298859f160e149c2d5866d0022005413383291452104424383a3096e32d428b8163033a09044128817102a20442ba80e8848307cc12088ad111220f42198920848315d415984070ee61dd43bb86d10e6a1a7427d8cf2823716ac00a85310b3e184c17488c309b6110c022896f127e149c5888977023623bc12385b716722d244f78035048116de1238c3b13fe055408e8519081208ca08dc4d7023616b65528183052d16ae298859f0b56186433189ed0cb625cc37a45ab8b3e14c41748015112e0964194887b104e2aec1b28adf127e20fc293888b068205d4219803707b2153e1ac86d5032d0056298859f0c2612d414a844b002a045444b87510c2210b449f852706a211c42a78061176a063c2f9862d0a2d153e273800b11de13460c48c62802b112c2cf8b0709a2005438144d18b3e2c1c14a80410a62184c49f852706a211c41f5801b014a2ff463144c98bfa20a2133c2e90a6222dc133844b109a1d44264426785d222dc33688a710e6167c40f884d04ce22d432d8baf103e0ba445b866d114e004443983290b3e1c0439a84d1116a1ea43d88adf1105134617488b70cda14c42cf866313da18444af84bd084a31ca194c53105d222f40758663150630f2174c32909a20ba466a44d18652153c45d86430a62225c268825b150624dc36785a98cee0a5a2d3c03d0fa11346194854f1176045422086430f2614c44878aa909a20bb455d87230b1b322c4e8454f8c86153a27ac69d16050ca632185a10652153c45a44e1926e011226dc685128913262fe88b48653168432185310b3e04542648aa909a20bb455d84db14420ca44b88531022a132426882ed0c862aec26d8441098200f43e885a1106e190c5108abb15522214219891318e50ca6321832918021e1434e8b170d9e20da26dc1150882190c29884d105da2aec26084c9155216842cf88eb04b20a344308abf12b9134666a86430bfe1c8a264c6430e4612142ff8cd4890b14c40394441913e168444e442f88ae053404780d087eb110c1fa87ed083e135c64144278a62109a1e1c85f115e2aec46a43af8a6214521c6ca7311150bee2f8840a848310f41f5862705f609041f88c3b081d0bee21e83eb083a107c1e482fb06760cd419e803f0a6223fc37a838d081e295403f80510be6194434283c300162dbc268438d8a6213d425b8685009632d427186530a2e33bc01142fb87d610f420e840b0ee214c427a84b7009e0e9c471424187d6090420887710d9a30ea120c5310481099e2fe884c84830cd404180ad07d617cc38286270c2e0a5c12085b70d09090619a833b13de13d42c68b40847317e442141f584b22d241f888c702fe023a0f4ca7b0a3214540aa85dd0ef5073e19a851a8333135440741339056))))) (q (q (q (ReplayFast.packedGroup 6 0x18f408382c31656210c21f85bd1026255c5d34337909e213442a872305ff1e544f04281800a17e402289a7109a0dc43c683370c8218ec24384ad148218640e2885509820bfc17e85490be219143bf87830502255c39a88290c0e13b41108259156917c6297872285031dfc3be878312ae1bcc39a860715d211b4276828101be022a2a4c4e90bf201144bc8517108a0774650884f13c225ac4f842ff898217e43c6884318ae0b4c3bf877d0f06255c37686f30e6a110c27682a305fe181a19bc5f906de001402283eb066e0cf419a891f0a9218e430c8855098216da2a4c5f9008a0cf448f83350556269c42684870c6207f42fc88430f1a001442088c7059e181c3af89570dda152423482a4866f13a40228337123e17ac6408a408bd7011420985af0a350cde022804d095a0cdc1d48413081610fc28a8bcb167a01542a383e70f5a0ef4211435f88c213041af86448baf263c4d087e1001516de15585f9108621543c6800508c216dc169877d0dda1bcc15282a308ce06c4221884d0c36071a2e3c619008a19a4485863b0b8b12b448f456d8e621d6c098878d0e9a0dbc2de856d0b3e156450b884c8b7b1d34398875b007227222dbcc5710a916c64f8843112cd0ce64e184e2807304c42a94007854a0a8c2338442800b17e41b785ab000a00e402283ed0936187424180db08f612f419c833d000e2abc2d6c43f15c10ce60088855008a126c19c82ab180a210c62b82d3152d00e62fc8848800b16ac2fc88490bea180c1b7804507da187424d847b09062524048858f01f600e400283350cad16ae3018c1680bb005402e453b91662134130886080bb0174459405b8bde17b402d44ef8bde17b444a8aa4854f186446084e9132e22843d186ed0b0614ec2b08aa30ac6221c2bc83730c8a1e043c184ff0e6a0a9c24784670a9e0aa2153c3d9151213bc07a80df01ba0f5404540f5854e0aa407a854e8a77160c29d85730ac114ee50e804484d709ac41d8c7f10c9139649c8234875b14ec22a402f805e1392045c02f0115009e013802f075902ae01780270155169e01780270b610f56013802f07a915b6013802f195d154e013802f13190f6e013802f07b50386013802f01c10276013802f0139153e017802713450f4601383d08a9300bc01387208a77009c345452d804e00bc4694525804e00bc35a4521805e009c3584053804e00bc0294043805e010a281c02f0d5111e6017869088ab00bc3524443804e00bc4dc444193de2d2221dcb4f049d0fd653289fa86bf1e6c260844085b304b4346422b89a6135c0054223994219041118a40832b01140a2c3eb02d502ee21c8144804f009c3e785f90f6900b6112853b05b100ae2908528805315041a684490b21009e3da802d004e1f2433a835e804f0d5c01582870f761ed425a87af12321ecc29886e70f7e009c014843301761b0411587cd01520d7a016c7b50a622a0c2ff87c080570d5c12c85310056009c1fa87d301520d9444b87cd0f66109c3e4843b12be23fc541842511da058c01686d5032910ee29883f50fa6225c3e4843b0f8a1ee401486630cee1f5c3dd84c106ee1ed221dc5310e7a1c6c3e983f58bfa1ed21afc5fd0fa50ca6269888e82ff0a240bf42f3959205c452042e58aa62e8a13bc89f0152228212eca690a7e170c29381810b8614942718b8517d20bdc02241c389c62fb2017c02f08f22022017c02f0fbe070c1b2880481830fdc1a680c08327163c48f813482d710ec5f0414d88760cec0b587708217114446b406f82d62f82036c3c905c901a61f58457150227e4090814c805f1f8c0e1880504ee070c402810b100200bc3f587e300d2140c3aa869d055a329a017c7e3065201a401785f1021601b4037872d0fb6063c40080150a6224f417987fb0fde14b42198aad02c6146428b832b0ae62b1462285d6831f1a044a3406b869e0fd2034c7e3031e0974402402f805e058c085806d00d201bc03587ef03862014298835f100200542968aad032609640ba86170a5210941a08c8716190d7e0e188050fc609de054835e831f09dc3f1406b832200bc1a6854908aa14cc3db85290b3e26842dc85bd02aa2034035818e862b0c54011406b80d601bc057892507ee1f0c22188f906261fdc3fd87f3097a12244b644558a66115429480610a9d15260b185488a9f1b9c0c74549900214cc03680690a5214940ba859f032614b636b8b0c84cf14cc56882670bba2872017c7e3065211e440480a91002042c281874d0e2614c428c85170b3214c40548191005e257c33180c8805f0cac01785f3158a18b421286108a07174400a8b0c88f317f43f143f98afe05cc57d410b8fc6042c1afc5fd101105ce2d98a4d0ada0e5c4e98a9282171524464810b0fd619dc281410b85fa06442a48503003f23242c28ca50c3602a4085866306621cdc1af8173003e031c5ae435f8b0a329430d83310e6e15ac0b985c706be05540c783f908f10d7e2c285150a520d7c121425d84ba09d43f384b50fb504ae1a7852d083604ac20f45498a62140e0e18804865317e440241c38bf21f8a04dc09b0385046e28a8517067a05b40b884cd00a1026e194811a80e7046c22788f30135002608d844f0a06002403945038136046c2498471196501ce47a807288e305b40b887bc8237026c238811b038513ee19385dd0642) (ReplayFast.packedGroup 6 0x23842f9888707b201cc32b886501960cf448f80cd093612bc5208409080a252428b81230b8e05c40ee80830082107424e80ed19ba29d2076c29d0621033600280450b2a22e456e863f0c7a22cc2b9866904ca2302065c0450a2a332c28c89491482056426d407d8302004c02284af00fa149c1f586570be608a42e7806109fa1b1c0d3803f01960334076422987d619a42e6822918660b5e21f81c281cf22cc257831b06ea039c45042bd90ee22e445987a31182017450c8a8f0efa03842c18226817706cc0db80ba857726cc27e8bfe83df0b4c57784a083db10342088a4118f6038a061c0c30fa104ee45584bd0982265c4ef88a080e70d3c4d24053808a2ee42fe8813108624b442581390ba21e340c886170bc228f412c884105ae01cc02986e50a16026447784bd13061e0c3c287350d3a0c1c18281ed05760af431481390f5613b41c483ab086611e41ed40538dfa1dfc183830505b6191c4a981ef0576014c36c813a821310740848b3c85df2ea44f58950817b18443408843108a212c4148045147a01cc19a833d0c2e09640fa8403153a08442cf89a1017a05540b7815900a217cc17b8093119e0f7a05ec089008a023c61d8813027210cc01b80bd0d7a245c4948644843f184433f8a3d0691054e0228005117e214c4cd893b11fe2ee4499825902a61a142f0878b1186219c41281910d5a0fac37188a30dba1bb410f41e183c212c210fc87910a6001445f80450632087c15682a3137a11a41bb895d016a05460a8823482a721e400288bf0bc2219c008866d04ba228c34988b506ea0dc4156815313790aa6025837d03ba0e92140c04511fe07a419a8301147a23d42ee89a10b662a7402283eb14520a0401183bb009623bc26f84b6850301140ac81230c2a17ca10bc04511fe07a419a8267060228e447a8933080607d454e82111342085c17b827f02b2048c2f98051119e024c14b427f808a30ec047807f04ae0f7a10bc1550a4630b2108ca9d0a4e05540118c3b00fe07742f9837d16f6253a0fac8ff008a25ec2ee809314aa149c0c583de82a7219c43c82cf0f4e1bf437d86e50dda2e3415182a50366054c07041b987620eac1ac41a58b72201a07ac2ef0fb902ee19e833500a201e407783ac800b16ac2fc804501ea001448d884a800b06e407a85f9008a212c25281f51026084456e8b3f10aa001432081350cfa1c8c4218a1904fe232a002c5f9008a03d442584a504222b744268b3f10aa07d4409878d037225242cc858f01de213c3918005047219f405d4005800a09fc30387650eba13fc48b8217034a111c05542118bf207d407a884b037201141088949020e0922108c0450bf203d442584a5042217b4154830f008a129448f843905010c3e02285f901ea212c56b84a5147e17ac19a85b68553011425e8b490872253c0838b3c842317e402280f510962b5c42a8813094a00141b787290c72210c13f86070ebe1d7437689170552084462b42a9808a0cf41d485010503011419e804f009a1f1c2068bcb01c50846234821083eb01141f585f901ea212c30183af008a1144252878d037200144b4840b0126023c19e8051029e07141408add109a0dd41b880e103e90a0602285f901ea212c25284510816042c287833d12d2072c04980510c060ebc0dc800506de247c0ec85b708d2177c0fac5f9008a042c4b481cb0be22154252845108160cf428783a70efe1df44ab86ed0c0e0844320867d03ea2fea108c2ab123e1fc415241b9808a10942fc884507d610dc4098605037217e402280f51096129420781cb10aa102c085850f067a0fc400285ef016218fc3948841055616dc16b846915961b8a0dcc045084a17e442283eb01ea212c252840b067a10dc409840f012601440e281cb10aa0fc4047814f021614443c68605000a17cc5b0884d0be20dd41b883a701c21df4376821110822a040c587e90372301a108c2dd0d2e0aa40ba81b1180d03d62fc836f09d203d42188845008a0fac21285f9067625542088a4118f63174108808e81eb01141f5816b01e908461a389a481eb0a042fc836f000a1e340228845079203d41d984630982130c42a85c70cca210c42783d9084221341b883370ece0c3c39a855909e604dc10843378c0e12b45fd430f87b21d943b384ff0e6a313c1ea40f58bf20dbc0028845079203d4426861b186e15a42b7859f061e16cc427430f8bf2213430d88450f1a17d4022830f0c8a21542e38b71016e2b74243856d0b610c3e1ec87810f0613fc39a85d3039a27c41e9857b091e010c3a040f58bf2001442282810f1a155c1b983710a922154187867b109e0cdc4f085790aba1df43c186ed0e6a27c43ad846701e90c3e2fc88550ada181c187875c8a9317e4002884507920a042e386651086213c2a4856d895a26622a4c37106e6181c2d88957091e15b2256c60304b2256c4a043c9850217e4002878d0c0601142b989490b0a163c31980ef109a213c1b9837104220cdc33488430b7a255c303825904fe2504409847304a21ff41e48a8084231e3430184bd08c6130426188550cd2210c2a982110d2a204c5408940850317e40028045134e21341b98371050215cc4a4858f095e213c58c8845095a12f423484c110aa186432c865d0c7a167c16682ab13960a943758748895b17e44278045095e03bc3c683370c32)) (q (ReplayFast.packedGroup 6 0xbc45083ed093633e4630402f800a0124004852f117214d441d8533110e214460b836f008a118405d88b3005e033407180d916ca03b445580f10c7e171c1558877164a086403e874d0ea61d5436f82410d3a208c184812f0222104c19a8657010630fa088c045011201fc11a833511c903c602280e31292143c209807314a903b602280f115ad03660668049182e0dbc06c804501c609242f9807300fd03660028009009214bc23080bb1182017402280cd01c600bc459837106e622e429a883b0a66221c60b87a306de22ac09d83d913c21df43c086ed09fe2a140e6857301b218fc24784670556153c15240cd800a0124004852f117214cc443811111560f6429a8013008a10b432b826b10ca00bc23080bb116620ec42880ed019a21dc10c807d055a0b3c5cf8754819b012460b80cd17ba171a076c005009210b42f98159001214bc45c8533110e044445583d90026011460b865710ca053c0178461017622cc1b883750a6a20ec42888c1057a017450280cd01da15cc3e54111800a01240228c17029e118405d88b306e20dd4004852f10a21ca421c8415057903c60e5850f082501f610c8141160900be0248c17008a290401780e3080231ea017c049000a0024299852f1172121c0228c17094a14d4078888711560f6452081c5095e252423080bb11660dc41b98375107621443d1807d18f6036446085c710ee195c03c8865022e0ab4168817716a200bc07086fb09861bcc23640f186de01cc02240d9800a22ac45988b90f460dbc022805d027625b4322877d0f021bcc27f846d15b20444078407d800a012400485330a6a14bc03e88b9110e011460b84a511560f6452081c5095e121c23080bb1166010441d87a306de0cd420284090cae219413580d90cd2230402e813b12da19143bf877d0f021b9437984ff022611b456c80f181e202aa06cc865115622e4428887705320364186882280fb011460b84a5115612bc4a48a41090e22e4020888700fa18ec43b82ab03c6146c19a84050802102432b886505320b3c06c81a1104502ee0028049001214bc45c85351076214460b836f008a1614393856f084215a461b833d066a23042cf851f017603b456e84a508020ee2076c91f10ee039e169815b147502ee022871f07fe18fc05b85f2816b13fc582407d808a18ec2e28638809314c4004c07d016a00241c0866d01360114486836f07d610f449b88e100e6096405d88f5018a11f43d282970242046c23b81530ae60acc2fe88410dc61dbc376858b08ce2922004c0b500fa0dbc02284e901da048400883ed0be61cf40048a83087a24dc0398b11184a289c12c80bb14f229841a08ccb06561024024877b0b3e039c203828081cf13a402280eb07f61a140d3810f01ce2224412886708662b9c48e88d481cf17f425c8c43108a1e042198cb080930114039817502ba148c04182a903b623bc00a84bd01ce1dfc372804903831e1c43341218c56228a05dc0bb008903b61b7807d016a0704090846109d201141f5843d0be601cc0fe80ed02ba2ed403f82030ace15c40258cb511e2145a076c04506de02d4039807d07d607f458885f315060704090846109d21dec07680610b9a139c34288ef021e0fa2076c0b500fa1dec2cf804506de0fac47081c1024203ac23080ed01362754260864516ae1e042b984ff139608a64ac888882431184274804504ce010454183eb087a24dc2f98073162219ac3408a2703fa0a5c17a84cf11de139c0308121176a0344284827f02b20e920eec2170501070605a807d008a2ee40e08cc5008a10f448c805380a6087a0e0c0451772054c07585fd091a204c1f5843d1232238449d8841108a0ad41d18842835f01145dc85fd0ec610f449d41a7899220f2076c04515060fac21e89370be601cc0e1866f01620a5a073c64501350356541807b0b5224da065c63309022362032c0650be62ed466840b5808a0fac02280b5067a01f42f980cb08ae0354240806681ab011419d8bb90082115c308810f066a0bb42578a41081218cc09180831695032e02280b5066a02ec03e80cb095e290420289490c22185c28b867702e20a5a065c045016a0cf403e8067019619dc4ce40cb808a02d419a80bb00fa01ec14b8936816b01f40228ccb14822e6a03ec04507d6011460b807d06de17cc03980ca80fb0014076887710a2305c022833b067a0cd405d8865016a102420180670be6012c0838a5515ba18fc31e815d02b20ab42b9858f00fa149c45c883b0b3e08643ac8a1113c502ee1f58656816b01141f5800510ca0354022833b110e0cd419e80ed10ee214460b85f3081e0b3c05a815d02b2149c2948af10a2e167c0d7843f117215cc45588231396284457640b5800a21940768877008a0b3c42882ad0be6231419e8c1700ce012c19a87a306de021424188a1016a329428b88b301ce15cc1b880bb05461bbc37886e50e7e26ec4918560816b001443280ed10ee0b3c42882ad118a011419e8c1700ce012c3d1836f02c6144c0e088b301ce0dc405d82a30dde1bb436f86e50df608d465e8305016a2b1a06ac005008a0cec4438335065603b443b8851182e12bc52084a5080210144a488ab0be6195c28b812310ca05c404182cf10760a644fe804101aa0d04411807115da2d4c57340ed800a305c1b780450b2a1ca445c88ab07d6) (q (ReplayFast.packedGroup 6 0x17e43018c170b0a287442288411572212c21880bf0efe255c6078535194a14540b8833d1482036648f8adc817f17e43018c1710aa161455c884b05ba2354495859f1092126c0ea8c048177186405d40b9841e02fa055c04507d62d2421c810708160fc43e3833d03b2071a024c461000a0114055842d182e1614004886505ba1ae43bf877d0dbe1bb4379846b090e2b7415582a3036215ac2b783c7170e145428d841310a214d40b1808904d608d2004c585000a01145758657066a145428d853500461cdc02581e30ad600342cf84870d5d001e29783f8800b00140048049000e22cc055c61b182d01f6026833d00aa2f2c2094007800e01240048005020a221c03e88ab01e2187430c8997015623044f08559022101f60248c17008a10e403e8005009204144438007001217b430e86190216129445088c11046102c1f885a1067a044c02889490a2e03e40b1817110ee0afc41d40ab8c3223042d088ab132e0bfa03ec049001201f400280490a6a20ec0828887000e002402288c10b4202ac2128439087e22ac41183d9017222fc30e899701d902e601b83d90aea2a143a687490e26245c0dc835b05c20b7c06c40ab8092001400480b90aae0024230862508c2001c0248005118216840828887001202ac455899707b203b64f0877d0f020a9c27f855d0ba502ae00280490012189c1b880070b4214d441d804506de01cc3d185ed07fa1294205833d0a1e044c3e381c501f221dc1698a190efa1e14376869d01562c0c15880ec81f3247c07c4113808a092421c80050092002430c837106ea041400385d10aae040452a88510cfa053c15e41118efa15741534105801217b40b58044800f001402480451172001c3958a0d120a14e42dd8608800f03c400280491172001c43b8045017f163c33d83010a5e247c0c98222800f0014024800705a602fa078c049182d001e0028049000e02fe4608049001201f630c8c16800f0dbc022800708fa001c32182fd000a012445c85570012011445086250cf201f405586ed0efa279425284bd087209244a78507017e04740a440ab800a01243d182a50546037406f81b5036602aa03ec049000a0ab4428400780fa001402480091156190c2ab87a3008a0ff4450862506e213044e886270efa1bb43798ae9000e0abc15680ec800f001402487a3000d01f6024807d001102e6450807d8c3a305a024c04900d30e34022405385220e7a024c06900a601f402480f1045207040d38111006e09a40758045087a00242f68531126a23fc5888297144e24f433783410702026c21983d9017103c603e8069008a14c406a40d98e1a1492068c037086602e61ac80878e22245c46d83170d710126022807b0012152c024866d0d5a021c3124003962206040c18003001602861dd88ee810f152c08d8ab70b121594266818117cd0126029804500f610f4004893b0a962a0c114807d022203ac03483810d3610cc1ec80110c3e1944090801516820d041aa86ff0e6606bc024887880fb01145dc804515f201140208053018a10f4004807d11fe14c431788a5145101f6022843d001217b41b7807311fe1a1432781c3003613443bd40538012014c34f8041008a150c087892d0d3e10f42f680a1131e085c3048a2901a204145a54053815201a4022843d031e01f42a8805280fb01a4022843d07bd01a6022843d001217bc2f0804101e201a403e80450a8602e419a833d087a17842f785ed0bae263c05782f7119e289c4a783450a46049c04381f5042102e60228543150610f42f081e880d3011403486c5051a0c0a03ec045146603c403e838100fa03ac03e80b9090e03641148111086614c449081f281b3011421e85e1034d02e60228b9b065628a404480f100fa10f42f081a701d609bc1c080d911de026411483d9022200dc21980b8822312e441240d980fa03c41c08045087a178407581a71736002408880110c3e194409080151506143c06c81f31112209421983c4822301f40788045087a1c0a078c07d008a10f42f080090bda19b449680c5120e12ec0788a2917360fc40a4833d1122141426984cb00161894088820504121dea088c009008a03fc0258a55045a082a07fc5ef03ae2cf447d40f1801201f40728045125a10f4483866d018a27bc25384f7092623bc3128045087a17842c485ed008a2cf41638411066a02b40b781bc81cb2404022407d808a10f400485ed0152242403e84a50cea12ec07f407d8012186404d80a90c360054022843d1212187431385e1008201a403e80f1102220bc072883481e301141fe80f10f22205c435887310de21c401b843309820dc41ec89e10efe1df438986f30b0607dc574822700861c2a078c005008a0ff450c82190f021e1427f869d13c6176458186010d5603c453788a681e30e2c50c877d0b061bb41698219044e157415182b100862e2c3ce82450f3101f605480090c32026c30e861b0c4e001402283fd0f421e4c13b883910ea22c4454824506e204e413d82d30b1a085403e80ed80861802072c0e5106e20cc416843313c225ac02440d98bfa12344058a511085030e03d80a903461f44061803c817719a405d40cd826e04c41ea40bb808a171c4a484af1339020e2a68b19029a2524179407d85620374543830480930f6447e402f87d62c52004c00506de01140048049182e) (ReplayFast.packedGroup 6 0xc425883510e201bc454821904f61e74062809b05a62c0c37e86fb0dfe1b4437685fd09fe330c614800f018614c438d8881078202ac01b897d114e005406e819702ca0454168817a818b0d5c035801f01660a5c19c80ff01ee197c330860d129e091c3bd406f800602a41c0406b80060d941c0401f803e000c503881c803f0114001887110960ab440e8457106a01ac0548793096a02fc298801f0ea20f0c5218b5080d7000c1c040638bfa211a001c045125a113c031866d013603142f0854b177202fc1da83190bfa210c1eb820d00de00fc035811b000607840d489ef08e10316062815b015503160a28493018a132c529415b828a018c23080c502b617f4000415b87d6113c03186270cda12ec2988a4708ea07f4552862507ea1dea0a9cb1105ee33620a6c94b11bd016e52a805a8283210c4228b05105104ce002846a825f14f4373412d859e26f43878c28824f026c46041218b4a32b2045c3d1011613c2055c0ab1091045e104812d079a002a055c0ab0bf2228208ac5d90baa07441c7847880eb14cc24e8adf00ea04a41b5834d07ee108a080c04d08720402089c5a50a5903262fc8840817f31bc05f8787090a219a05fc117019202fc03185fb10b6113c14b8932817f044c05f886710be215c43180c9022e00f441588150a62007c08a812110b610ac3fa892105c62162090c531022e02fc433801f002a218c064803d0fa2215c064881510be045c415885902660bac3a940bf90be045c064823f10ae218c01e882b102a189c2fd885b0a6202fc42c803708660f64490823b091a167c055813307da0ba208bc3650381032654680c90c162c7a064c04508ae185c0e0845b022e115c3a88113052a032421684570ea221a41b3811310c61844149885f052a180c08e862f066201740998749122e289208ec8a5081d045e14980a90123024408a411381520702072c9431482077c0728a3f022603d41df85be822703946138113001604b450f41138b8207ec2f1853907c10446002855e820b252404981ec81ff172c2e68bd501ea002c1a281f107ee2f4448a842281ef03d4050c49706a20fdc126842280c70a3c00740538fa228344fa853d09f100d652589750fca079427d80b0801f003c02980351471014e00780a1085a214c2a18053187210f410f8b770bad014e4298c39001e02842168543131e018c029843d043e289c2eb834f015e0bdc5ef81fd000e0d1412b897b14aa13ba050c00f00d2018c2a183dd115a014c461844b096a261c51c886704b221e404380ab05de05d40ee8806810f12d4213844b1472150c4c7804107ba0fcc3398a27135e133c2178ce480c7003c2a18cc50d3e246410f8035887a3022007c045001e00d4298890c806b01a4444843d001e24ec2988937021e0a1c45688250866219c49b825900a620f41f5843d11862c445138341010e1e5a007c43d00a61c0c298806910f222ec02988c3126e0284007828b107a214c01a84bd164500d611783eb126e10f425d80c511de091c1f5860f0a4e04245d683cb02de1102007c0a100d2031449b843d01ee23bc0078063023a25dc119803513dd03de49b803f09a6135c005820309fa0a5c363817c814301a40628a83126e00fc21e80a109ee134c26b8a2907e21ef4005807f14aa13f4446849d01fe0a5c0b880030351028649b88ef01420a2c67380ac81432d044778099117621e421e80531186219c3c58475077630ec5c28b490406128c25380a10efe1b9465e8852814328b432388b50b3e2adc3ff405380a60414050866b143603da082c0a100a601141a6866b0cda2d045f287d10ca628ac01e40a192be014e02980a10cd619b429b85b918aa263c29383a10bd2067c28e40a180a619ac29b8965131e26442dc864b082e197a029c8531872214c2988053008219b4541843d07d62c443378a2710f20d041a782ad0142006c0e18c63031217343bd40a1911222b441284330e85014e022866d115a22242a58cc1104a10cc0298693150610f41f5866b0ff20414278849f097a121c4778b9b081e2cf412e8cb501410416336854b126e214c145886700a63304349887916c61ce2050c54b066a145c21e816d0a96185c308819d0ef62f2432980a102d103de584845d05a902fe19d8453017d03c60028ab28123024407b40ed85f20022072c4af0b2d031e56c8a0305bd02ae07280ab10de19dc09040ab8156212205fcccb0a2a0db405f89b10b3902fe28a836d06d2161c58040ab817e026c07286630155001e1f581fd153a1cdc0038624817f212405580e50cea226c30182770c860bf44248365106602fc063887f160a13d43aa40c786ca02a406340bf8152005430d8531066102ae2fe88a2809318643348b9312e61c6463e865c8013002455c80aa801303b44d3861b015619dc02485f9017e2154424884b09820fac0044049918222ac45084c1009103b62c28a1d093609cc05580b9180a0f9c19e8c508157161450e80ab078203b2055c5850c36129456e80ab009e012c0f181d918ee32cc19a81c6815703c42528add0c3616140828111196602aa088c4a515ba186c4d385850a22176c05541058b0a186c65283310e6e0fb45268273037e27ea078c4a515ba161429a8ca50a2a0cf4178844081db305c2c28a1d134e186c343852f15e216cc00385690e6e0e540b38096817f)))) (q (q (ReplayFast.packedGroup 6 0x72c0718bbc802b003c4258015109e18d40564015815a0054007884b0c32199c00b807514b9005e0c7800f1096005430c85350cce011c51f8989004225240838b49076e005c0588b46802f063c007884b0ba2005430c85350cce011c51f89890042252408187d903310056007884b002a15cc0d14015831e210c4148219003e2664007884b002a0d4c2e88045015a2b5c59f84a50cce005c4a485990206181c21284d8802f1da434e876509fe1864333804705561d12007c00f002b0654422400f831e007c274856d10861e3401c8431001e213400a8573000a02b42c7884f0d2a09f430388290ebe1d743b3858311b61cd42af859f0b4602045f38197108205d425e823d059a02a200ac017109e005425e8a1f0159005600b884f002a00e4013872f006f1bcc0994027802e213c00a801f086213ac1e780ad002e213c30c8a1f0cca250c0fd84e2802b13a401c8487139a005200bc00f109a007c218818f0ada210c3c6803907b217d430388530eca1d9c4ab861909fe1c5439a802707a616c43ad86b7091204c409c80370af200f423c80430b461a8c3858b05002e07da01bc5bd0b46272a013c01f0862181c3b387350eca1c5427f83d90f1a130c25f80b70d2a09f401381210d42149438680cb0f6200dc00b837107260d64196832e8197122c0ce40b7897e130c00f84310c0e1da434e87670e6a1d9427f85f510a60f643c6803d09e6067c4ed8308807b15e42bb8137019a11e4089400f803e10c41a9818f09d215b442180390c86155c007884f0c0e1d9c39a89ab007a032c25e84c3097e2fa40d3857306c2187c60685c3001e063c1f58b71016e121c16b8aaa834f10c4303876509fe1a544e582130b4d02de2b5863f181a02da065c18f09d2003c4d5803d003e10c4421856d109e181c3b387350b86187c01c85b10eb6121c2448139108e204c1f5802f16e210fc06582fb0ad623440af808e806f10c41ec80370d29068e0228ad70159067e2798bab033b123c2a94037806e13ca0cbc3d909e20f4c01b40f79096007c214843101ed063e05d80ac8317062c263412f99de04ba0c4c46109cd060e23084b282ff11841c3417d88c20e0a055c483015505ee23d80aa82ef11fc055416b893602aa0b3c3790155059626580aa82bb0dec055415b87e602aa0a9c3ed0155053630e80aa8283188c05540d58c3a0352026c04d069504ee44883e4825f02043b640578a82015a004c009008904ae1f7862081ff0a2407f41238462038a08dcc5d003d046652c8034822f046400e41159842049a087c2cb011903fe053817f07ee06145b5825501620d3c54d8117084503de423854510890006000853a81d700044a040e9800209aa06ec00102750126000804881ab000415340d18002304a062c0010625030e00086b2817f00042f340bd80023062059c001183502b60008c16815300045f54071800201c204dc001132d025e000829e811b000441d4087800222aa03dc0010f4501be000887680d700043434069800222ca031c00105350186000886480a7000445c4041800222fa01ec0010d1100d60008886803f0004428401b8002208a00ac853091a212a008c00114aa023422f400f8c3e16d400886611936003c04b8aa0802316d400784e303fe201a007c57f09c1001e000823910ed0006000804480071cec2af4001800600042988b31021e240433b86810cde003c04d8935087a0fac3678b1104b20a1c0758a27017e0d042fe8381097220a41ec80d0800701141c68001120219dc1144001808a0004001884280030004001c3eb087a01a401a800311fe14c45888a27069e17f4007807b01aa261408e804108122904257863302461312000c43d00d2001c001884f108a23fc2988011105200543428001007100560348007003e090c331801516be026a000c531002220a401a800100d2010421e83eb1622289c1a7815311fe001c4278003017e007c0078685091a070c00d80e900c213f4631820b101500460348845000e213c01a80bf059e007c001807b140e1b3c0078813002202ac15a848d034100d60fc8007003e000c0358035108e21b415684b5123204bc40d83e314e220c443e8a010dfa0c2c37f4035806a0ce407f8b4111de03dc330865f06a20d3c05780ad0bde2dfc552843b0c162f6201ac06b000610f40038703000e12d4031803d00a60fac21e8237003e01bc04380150a6224cc5888207068202a401a88428153007c04d80ab0982001c054881710d626a421983550f021912054c09b000e007c0f7809194860b22043c3eb087a186c2f981fd069e04ac125841e80df001c001809080d7001c00f825b10ea1e4c427889300c610f401e805300d6026c075858d01561c6c67c8aae80d7001c19c80ff13da307400740638aaa2ee401f828b000e14fc15d405b81c211ba01ac829108a204c42782e90281001e29b80070cd62512003c5370152003c00f8003013600d402280050bfa069c0a2884305a6001c05f8001029a098c22b81e9017a0fac04386e3005e02ac3798487098211aa003c035008a10f429b8a8307d602a40f485d702a60cd403080af03fa23bc1a286f700b6001c2c08624806b02a400785fb00c614dc0358035174101ae5dc809b0152003c00f80bf076a0c642fe8762807300440554037826e00e200fc35700d6007c0598297046e) (q (ReplayFast.packedGroup 6 0x1662288147196a14d41f587c70442079c24c8ccb0622060419a80590252023c069405f8bee00ee01d80418b1e02b201dc01f007617f4020403b813e007c12f801b005203a407582591292166416180bd007619f4255871d043a002c02f812908b2025201dc585016a00a405e82cd022a03ac04f801f04be006c4a4814300ba0b0c0298573010e191c3c084ff0076272c01a403b813e007c12f801b01d203ac12c803b0a9a0d8c052800a817b02d408a8585000203ac04f801f04be006c4a4814300ba0b0c029857304b20c441068a57152102960528449073102d60c780ea814f1734677402981d6063c014407587d60b5a014c09f01d200a400f825f003601d405380a98b0a02b2053c0a9014e00a404f811500ba014c2b98b7c81670b740784029814e02a42b9809f04c21724014811907b202b42c280010e46174c001c005000502a604f80a904c2212c3418044815303a4043809f003e097c00d84450a6a0d442c840a781d2151c4c740a38f8e024c220409f81920182044c2c3013d015e2dd8056805300a413c40318cfa12a42864029805203a200ec44d0bda1ca200ac5f90266130442540138ae6004c0188089002a01040fc801d01462b5c252863f0d060fac04d865715d62a540e740a38bda2b5c093805d094a014c341843908160cf407c806f003e026c073808c8137020466b8032811705340bd4089817a00c4009857303f200745c085ed00f710e425d80798a5e175a039c25f0035016e1938afc806300c4022403782ca036c0bb40318ae6004c0188037017a2e0409a85ed08721c24027c5af15e100de2b98031002a0104009806915ae049c02980bf145a1dfc36f806100de1b9421c87850d3a1df4376801f01d62edc1f5870901120ab45818151054500c600985730062005402084a50e5203e42f6833d189900c62b98a1300260cf40c980bc80331864332867101ca273a009c013024e15cc00c852f153a06942dc851514ce00941de8036804b0aa42f2819b11e100660098127007215cc00a80410c32006401280310a36013c058815900aa008c02581e30c7e060c0398021168605fa027c619002d00c630c80310a22013c05880178042005a027c1cf008900c601286190072145c18e804f0162056419a83330062008a027c6690c3200e42f9804f02aa275c0c5852702d2025c32a80a2809f008c071804f0063012c0c18066804b14d45178081030a1f9428a85cb064205a407a80b10062095a00cc013024e0054020861900a6021c034857300c2016c29a8515063a19a4075808b032a15cc29a8a2f00f2007c30c8515063a19a403782ad059e145c0b18091032215dc2bc803900f600d41ec802507fa0fac520833d16ca18fc033807f01de1b4c22a8503084a1b2c35d809b046a006404ec13915da0684096870108ca2f1204dc2ad059e1b6c36e88db0dd61bec5c482a303d606dc0bc4025867e00941bf408b864a288a02dc19500c2004c0938015008201a401a808d00a6007c024808700de086416782ad14762e7437f855b016900de1ae8a78804f06144ea4013808a02b40138069010e15cc01b80b900a6017404d84c10026022c4db85770af203542ae805a811715cc0348027006e02e402e80530af215dc045833d0656026c00985ef010e13040a2803500f60dd404e808d019e02443cd80510efe1df4077831f0de60354054834308de06d406f8520813b021c0a2803500f60dd426083d90c8a031c3bf877d063e1bcc1a1846f15d2037c29080a8811702e4043809b0982004c2f68053028a00d41ec82fd00f6145428d8413081614d40b18089084a023400f8645018e00143bf877d0f061b7c37980d50e6a11bc57482a101be08d413a808a80b701ec379805b01a9004e04384c10c7e0aac160891f003e0cf428a851b0a6a058c011801307d6104c32b80890c8a03a4272409b8172014c0a9814d0c7e0aac48f801f067a104c28a851b0112011c29a816302ce195c03080e909ca2a4201bc02700d2021c0b584c1090e02e4029803713c1024629a8cb880870fac53e40278086006c059804100d2007c037808700f60ab4048848702d6130401340918c8615cc04886390c7e01ac51f8af105e200ba048c643029a026c048405b836e016a04dc43f005e11cc54080a707e2023c1a8834505b20622048c14d013617bc2f6806f003e0ab4169808700c203ac3cf82ef0efa05d437682a3036210fc01783f108160474047851102c1010e00f806901660104021809100a601bc043857315de0b4c15686fb0df21bb448b83eb05460c04297855b0a2a263c3268335070a0372048c06f010e2bbc38087350f62030a021c0b3008201bc32180870ae6121c00f804300d6017431c809b01222bba021c06f00d202cc00f82710722021c09c83fd00f6174406080cb008607240e986fb0df2160c48b800505b6158c04e872513a21242065c06f010e03cc00f8aef05a62a1a061c1450069030615b82b9008500ae29980c115be0d3401540b7829a056c2f940a98af215dc22a404380861d042be40a1884a030c590807080eb00a401a4037806e1df2023c17b170602aa01eca9913ee1c1c0bb402785a6009c3be89d0804f1bb437984430545008607a85cb0672028200bc33916861984488859300150056034857500a5003e00a8013001e212c02280ad094a) (ReplayFast.packedGroup 6 0x42005c16b000a00c456e891f067a05745aa4001808a04940088017000a000414280210bf2002c3be86f3002a121c02c40018002004400b8021005e17e4005877f0efa255c2c18c0f016a10c42b9802b1089000600880ff0062051400b8001003a1dfc4ab8607005210c42fc884480230494022801f0032005c008802702d602840a9814d0036001432b8aeb0c0e0cd402a875f123e160c31f85730169009e0a2801f0032006c00b80710c0e1d7448b8032803f006c0088005028a00fc1418535035a009a00dc011000a1614018801b0e6e007c01d816b01b1007e30d85850062004400d87370ad6167c00c8017005e130432285f90efe046c4c9401b8b0a001456d81cf067a02c448f8b6102462b72008c0450022218c410826d002e007c00d4011808a0fac00480110faa005c0a280710c0e1d7448b8037029a05ac3cd84bd02ee05ec5708077136a108c1a889f6806f005c00887d5028a01c4303875d122e0024019c5f9001500c62c2861b00ca0012008c0450a6a00bc0048001002e0fac04180710c0e1d7448b803106be05c4520816d01060fac002814d016e01944a485130816104c60f80108063145c28c859b0b3228dc19a813d0f3612f4260808a805f005c014c5f9109500960b5843f007900860768004803f208421a88a8803b1e6c26083c28037181c3ae891710c622a416e805680331a9c0874017808a003e002867d094a007439485ed087204043e3894918b5003600287290bda00a422880370215002e42680d7109500160028044800f14d404080330412009a002c145000e001400b801900a601bc00580390b0a186400f85c30ad60fac00685f302be01843c7801b00fe10fc01781c303762902005c007003e01bc15680170072004c00280870032014c01a83d90c32002c1f5800d00c2006c018800e80370b3c1568087006a0f6400d80710139002e003801f00de0ab40098005010e005c00c8053006a0f6430c83eb001a17cc0308c1f0016003e0468cf50ec1002e00b861907d617cc00680050032029c29a800f09c6125403a85cb007e018c00586c703560eec5b44017828a0024003812700de001400b808709820b4c0348013006a0084020830115e214bc4c783e101e2167c01288068083004c029805d0f2a1932010c2d300d2004c2c7806c802f001c0938005010e007c037814d02d600f4010843f00d6006c31e82710081003e2cd8a41129218640538535025e138c4818b850e9e198452a8085023e0432003c0070bf2003a003c0070bf2051400b858f000a15b442a884b01ee0b4c01088cb12550086297858f14262bc4180814d02d6054c31f806703c6029407e805f02e616cc0bb841702ae14aa00bc0d105a617e4002856d108a212c21888cb008d003600b8339004202c4330834f17aa108a002c00d000a010c1f5807a8087001425283eb049210e425d840b008623341948321001602c40478187188e0804051816f02c1010e12484a508720fac20580050976052422683f1013e02c42828b610456134c0c6809b012e094c127841900b500de2878104800b0014006c6190cce0fac21c84d500e5001648d8005009a129401780930b2e013c09a4005809a1294002806f017e049c00f80ab0c360fac0178093001a23641628a3f03b204ac2b58b1b0ade167c0be8037151d00160268451094a0fac0178093000a186c00688d9147e0b140ec812b0ade2c6c0be809502ca141409f8176800b30440268451094a00f43d28043065600bc04983eb000204ac051833d1292023c0e2816f029e01443bf877d0dca1bb42c180050bf2001c05a878d109a1c8c427884112a215dc2b189f302ea06c404c8c070c7e0aac49782a506820c7c070405187d611443cf84bd0d060254667841c809b246c0288679094a092421c804d0b1e19041788af080a3129402880bf024e0fac21c80a908160fc419e80ab0c362b742c280bd00bd02ae034801300d9014625280a90156186c1f582490872102c56e858507e20cf40838051017b07642b78b1b02f902ae12480bd0bf21d7442a8917015502f600085f9108a1de440940b5800a17e442687230abd02ae21c83eb144a1a0c25e8108814b054c08380fd014a104a054c153029a1294124816515c205da01ec153007a103a052c0ab153205da023c05701a100f60a68153008e00f4205409f873a04ea020c2ab00ba2b5437c8917059213040204073883a1dac20d406d80ba03c2032ca1501220cf45208c0280bf0144520840f020e18fa02dccd713d10166540825100da11ca020c16b029a054c2748643097a05ec0bb804100d6016c48f40579256054c0a6816b00ae016448f8649097a05ec0bb805b872e017a02cc649125605ac0a6863f02a612f40bd81770736016402d894901f6104c19189f7185e143c097865700c9017e20585ad082501660b58adc80af05ac0a9864300d624c4020c14d0c7218f40f3817b02ee239c638403b828205742b74001808a0004056400380ae0b92000c001000603a4018c3eb087e024429a8a41023900a633e84a508a2253419e80f88007027c13c8073003d0006054809f00760984007800100821c8a000c05f022e00040a28118800301041a980e9013e00ec13080a90002017c08b8279005215cc07582590b9200c44258003139500c60a3845100b2166c2cc80950061))) (q (ReplayFast.packedGroup 3 0x2e40224007800a001c05c858f000a19ec001807915e214bc50982e7015e0c741a285ed0bde008c18a821b0096052c0624007800200140248001010e014c093800900ba004c0348007098227843be85830221001e000812700d2004c02e8053008a04440b5858316321d2c542803480070014003867b044a163c2a38b8f00220054001800a802b001433d858f14c629e2005c0070022151c2c78a2f07ee00145c7867b044a298c26e80b91342024453c808900150046002867b0059002e4ca8aa70189001e00280bb0012001c00080610012049c000805d00d2004c0594001800202ec002400198220114000800b004a) (q (ReplayFast.packedGroup 1 0x129400287290bda000c03e4001800a000402480090002049c0228087000e018400980690016014c548878109fe2a14061400b81720012000c0050002) (ReplayFast.packedGroup 0 0x568005000201140018193001d000e0008045001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2189645 : (runProg 6 (evenMask 217) (s2189645,get4 s2189645 0) p2189645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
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
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h29 h52 h58 h64 h90 h107 h114 h115 h122
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2189645 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4007,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1150 71),Z2148,(R u58 (R Z2972 u50 50) 58)⟩,⟨⟨(R u65 Z405 65),Z4105,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1395,Z2326,Z3308⟩,⟨(R u70 Z670 70),Z1604,Z2478,Z3618⟩,⟨(R u115 Z928 115),Z1895,Z2782,Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4028,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1200,(R (R u107 Z2221 107) u123 123),(R u121 Z3143 121)⟩,⟨⟨(R u107 Z504 107),Z4137,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u29 Z1436 29),Z2365,Z3351⟩,⟨(R u71 Z721 71),(R u65 Z1670 65),(R u115 Z2627 115),Z3737⟩,⟨Z985,(R u70 Z1947 70),Z2808,Z3931⟩⟩,⟨⟨⟨Z190,(R Z4048 u90 90),Z190,Z190⟩,(R Z1347 u59 59),(R u107 Z2254 107),(R Z3210 u122 122)⟩,⟨⟨Z555,Z4166,Z555,Z555⟩,Z1522,Z2385,Z3436⟩,⟨Z775,Z1746,(R u115 Z2683 115),Z3817⟩,⟨(R (R Z1051 u69 69) u93 93),(R u71 Z1994 71),Z2841,Z3957⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4072,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1379,Z2276,(R Z3263 u123 123)⟩,⟨(R u29 Z599 29),(R u29 Z1550 29),Z2422,Z3572⟩,⟨(R Z840 u113 113),Z1828,(R (R Z2722 u49 49) u61 61),Z3860⟩,⟨(R u70 Z1099 70),Z2059,Z2906,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1156 71),Z2161,Z3095⟩,⟨⟨Z421,Z4111,Z421,Z421⟩,Z1409,Z2330,Z3316⟩,⟨(R u70 Z677 70),(R Z1613 u64 64),Z2485,Z3632⟩,⟨(R u115 Z937 115),(R u6 Z1909 6),(R u114 Z2786 114),Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4032 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1213,Z2235,(R u58 Z3177 58)⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,(R (R u29 (R Z1454 u25 25) 29) u61 61),Z2369,Z3375⟩,⟨(R u71 Z729 71),(R Z1687 u113 113),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3756⟩,⟨Z1000,Z1952,Z2815,Z3936⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4054 u90 90),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1360,(R u107 Z2258 107),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z567,(R (R Z1530 u90 90) u93 93),(R Z2404 u43 43),Z3495⟩,⟨Z786,(R u115 Z1775 115),(R u114 Z2687 114),Z3826⟩,⟨(R u6 Z1067 6),(R u71 Z2002 71),Z2847,Z3963⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4076,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1383,Z2291,Z3294⟩,⟨Z619,Z1567,Z2435,Z3579⟩,⟨(R Z870 u50 50),Z1849,(R Z2747 u113 113),Z3864⟩,⟨Z1105,Z2063,Z2910,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1170,(R Z2167 u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z454,Z4118,Z454,Z454⟩,Z1419,Z2354,Z3320⟩,⟨(R u7 Z688 7),Z1634,(R u114 Z2583 114),Z3652⟩,⟨Z951,(R u6 Z1925 6),(R u114 Z2791 114),Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4037,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1258 121),Z2240,Z3194⟩,⟨⟨Z521,Z4158,Z521,Z521⟩,(R u29 Z1484 29),Z2376,Z3382⟩,⟨Z749,(R u114 Z1722 114),(R u115 (R u114 Z2675 114) 115),Z3760⟩,⟨Z1004,(R u7 Z1971 7),(R Z2832 u51 51),Z3944⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4060 u90 90),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1371 u123 123),Z2262,Z3240⟩,⟨Z575,(R u29 Z1536 29),Z2412,Z3510⟩,⟨(R u1 Z795 1),(R u115 (R u107 Z1789 107) 115),Z2691,Z3830⟩,⟨(R u6 Z1076 6),Z2019,Z2859,Z3974⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4094,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1387,Z2304,Z3300⟩,⟨(R u6 Z635 6),Z1579,(R Z2460 u64 64),Z3594⟩,⟨(R u114 Z884 114),Z1860,(R Z2752 u113 113),Z3875⟩,⟨(R u7 Z1122 7),(R u121 Z2100 121),(R u121 Z2944 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4020,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1181,(R u107 Z2214 107),(R u121 Z3132 121)⟩,⟨⟨Z474,Z4122,Z474,Z474⟩,(R Z1423 u90 90),Z2360,Z3335⟩,⟨(R u7 Z704 7),Z1639,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3677⟩,⟨(R Z977 u52 52),(R u70 Z1940 70),(R u114 Z2796 114),Z3921⟩⟩,⟨⟨⟨Z162,Z4044,Z162,Z162⟩,Z1339,(R u107 Z2250 107),(R Z3205 u122 122)⟩,⟨⟨Z551,Z4162,Z551,Z551⟩,Z1493,Z2380,Z3390⟩,⟨Z758,(R u114 Z1731 114),(R u115 Z2679 115),Z3764⟩,⟨Z1031,Z1979,(R u115 Z2837 115),Z3949⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4065,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1375,Z2267,(R Z3258 u123 123)⟩,⟨Z579,Z1543,Z2416,Z3550⟩,⟨(R u65 Z826 65),(R Z1824 u52 52),Z2703,Z3849⟩,⟨(R u70 Z1091 70),Z2028,(R (R Z2884 u52 52) u64 64),Z3978⟩⟩,⟨⟨⟨Z368,Z4100,Z368,Z368⟩,Z1391,Z2320,Z3304⟩,⟨(R u70 Z661 70),(R Z1584 u93 93),Z2466,Z3614⟩,⟨(R Z921 u51 51),Z1883,Z2757,Z3880⟩,⟨(R u71 Z1142 71),(R u121 Z2107 121),(R u58 (R u57 Z2950 57) 58),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1152 71),Z2152,Z3052⟩,⟨⟨(R u65 Z408 65),Z4108,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1406,Z2327,Z3309⟩,⟨(R u70 Z673 70),(R Z1609 u64 64),Z2482,Z3619⟩,⟨(R u115 Z931 115),(R Z1900 u69 69),Z2783,Z3885⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4029,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1204,(R (R u107 Z2222 107) u123 123),(R u121 Z3148 121)⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,(R (R u29 (R Z1450 u25 25) 29) u61 61),Z2366,Z3352⟩,⟨(R u71 Z723 71),(R u65 Z1673 65),(R u115 Z2639 115),Z3739⟩,⟨Z988,(R u70 Z1949 70),Z2809,Z3933⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4050 u90 90),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1349,(R u107 Z2255 107),Z3211⟩,⟨⟨Z556,Z4167,Z556,Z556⟩,Z1523,Z2386,Z3437⟩,⟨Z777,Z1747,(R u114 Z2684 114),Z3823⟩,⟨(R (R Z1054 u69 69) u93 93),(R u71 Z1997 71),(R u115 Z2843 115),Z3958⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4073,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1380,Z2278,Z3291⟩,⟨Z607,Z1553,(R u107 Z2425 107),Z3574⟩,⟨Z845,Z1836,(R (R Z2726 u49 49) u61 61),Z3861⟩,⟨(R u70 Z1100 70),Z2060,Z2907,(R Z3983 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1158,(R Z2164 u122 122),Z3096⟩,⟨⟨Z443,Z4112,Z443,Z443⟩,Z1410,Z2331,Z3317⟩,⟨(R u70 Z679 70),Z1617,Z2486,Z3641⟩,⟨(R u115 Z939 115),(R u6 Z1915 6),Z2787,Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4033,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1214,Z2236,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u107 Z513 107),Z4144,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1481,Z2371,Z3376⟩,⟨(R u71 Z730 71),Z1693,(R (R u115 Z2645 115) u123 123),Z3757⟩,⟨Z1001,(R u7 Z1962 7),Z2820,Z3938⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4055 u90 90),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1362,(R u107 Z2259 107),(R (R Z3235 u61 61) u64 64)⟩,⟨Z570,(R (R Z1532 u90 90) u93 93),(R u107 Z2409 107),Z3498⟩,⟨Z787,(R u107 Z1777 107),(R u114 Z2688 114),Z3827⟩,⟨(R u6 Z1069 6),(R u71 Z2003 71),(R u115 Z2849 115),Z3964⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4090,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1384,(R (R Z2297 u41 41) u61 61),Z3295⟩,⟨(R (R Z627 u69 69) u93 93),Z1569,(R Z2456 u64 64),Z3589⟩,⟨Z872,Z1850,(R Z2748 u113 113),Z3866⟩,⟨(R u7 Z1116 7),(R u121 (R u107 Z2093 107) 121),Z2911,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4016 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1172,(R Z2168 u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z460,Z4119,Z460,Z460⟩,Z1420,Z2356,Z3327⟩,⟨(R u7 Z691 7),Z1636,(R u114 Z2586 114),Z3654⟩,⟨(R Z974 u52 52),Z1926,(R u114 Z2792 114),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4039,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1263 u90 90) u93 93),Z2241,Z3198⟩,⟨⟨Z527,Z4159,Z527,Z527⟩,(R u29 Z1485 29),Z2377,Z3384⟩,⟨Z751,(R u114 Z1725 114),(R u115 (R u114 Z2676 114) 115),Z3761⟩,⟨(R u29 Z1013 29),(R u7 Z1973 7),(R u115 Z2833 115),Z3945⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4061 u90 90),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1372 u123 123),Z2263,Z3245⟩,⟨Z576,(R u29 Z1538 29),(R u107 Z2413 107),Z3512⟩,⟨(R u1 Z804 1),Z1799,Z2692,Z3831⟩,⟨(R u6 Z1077 6),Z2022,(R (R Z2880 u52 52) u64 64),Z3975⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4097,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1388,Z2305,Z3301⟩,⟨(R u6 Z642 6),(R Z1581 u93 93),(R Z2461 u64 64),Z3596⟩,⟨(R Z892 u90 90),Z1866,Z2753,Z3876⟩,⟨(R u7 Z1127 7),(R u121 (R u107 Z2102 107) 121),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4021,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1186,(R (R u107 Z2217 107) u123 123),(R u121 Z3136 121)⟩,⟨⟨Z477,Z4132,Z477,Z477⟩,(R Z1424 u90 90),Z2361,Z3337⟩,⟨(R u71 Z714 71),Z1640,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3684⟩,⟨Z978,(R u70 Z1941 70),(R u114 Z2797 114),Z3922⟩⟩,⟨⟨⟨Z187,Z4045,Z187,Z187⟩,(R Z1343 u25 25),(R u107 Z2251 107),(R Z3206 u122 122)⟩,⟨⟨Z552,Z4163,Z552,Z552⟩,Z1496,Z2381,Z3415⟩,⟨Z760,(R u114 Z1733 114),(R u115 Z2680 115),Z3801⟩,⟨Z1034,(R u71 Z1988 71),(R u115 Z2838 115),Z3953⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4066,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1376,Z2268,(R Z3259 u123 123)⟩,⟨Z580,Z1544,(R u107 Z2419 107),Z3563⟩,⟨(R u65 Z830 65),(R Z1825 u52 52),Z2704,Z3854⟩,⟨(R u70 Z1093 70),Z2034,(R (R Z2885 u52 52) u64 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4101,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1392,Z2323,Z3305⟩,⟨(R u70 Z664 70),(R Z1586 u93 93),Z2467,Z3615⟩,⟨(R Z924 u51 51),Z1886,(R Z2778 u50 50),Z3881⟩,⟨(R u71 Z1144 71),(R u121 Z2109 121),(R u58 (R u57 Z2952 57) 58),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4009,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1153 71),Z2154,(R u58 Z3068 58)⟩,⟨⟨(R u65 Z411 65),Z4109,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1407,Z2328,Z3314⟩,⟨(R u70 Z674 70),(R Z1610 u64 64),Z2483,Z3620⟩,⟨(R u115 Z933 115),(R Z1901 u69 69),(R u114 Z2784 114),Z3886⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4030,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1207,Z2223,(R Z3155 u93 93)⟩,⟨⟨(R u107 Z507 107),Z4139,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R u29 (R Z1451 u25 25) 29) u61 61),Z2367,Z3372⟩,⟨(R u71 Z726 71),(R u65 Z1675 65),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3742⟩,⟨Z998,(R u70 Z1950 70),Z2810,Z3934⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4051 u90 90),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1354,(R u107 Z2256 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z559,(R (R Z1528 u90 90) u93 93),Z2392,Z3472⟩,⟨Z781,(R (R Z1772 u43 43) u51 51),(R u114 Z2685 114),Z3824⟩,⟨Z1057,(R u71 Z1999 71),(R u115 Z2844 115),Z3961⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4074,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1381,Z2280,Z3292⟩,⟨Z610,Z1565,(R u107 Z2427 107),Z3575⟩,⟨Z847,Z1839,Z2728,Z3862⟩,⟨(R u70 Z1102 70),Z2061,Z2908,(R Z3984 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1163,Z2165,Z3097⟩,⟨⟨Z448,Z4114,Z448,Z448⟩,Z1411,Z2332,Z3318⟩,⟨Z682,Z1623,Z2487,Z3645⟩,⟨(R u115 Z942 115),(R u6 Z1918 6),Z2788,(R Z3907 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4035,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1215,Z2238,Z3186⟩,⟨⟨(R u107 Z516 107),Z4145,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u29 Z1482 29),Z2372,Z3378⟩,⟨(R u71 Z732 71),Z1694,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3758⟩,⟨Z1002,(R u7 Z1967 7),Z2821,Z3942⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4058 u90 90),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1365,Z2260,(R (R Z3236 u59 59) u64 64)⟩,⟨Z573,Z1534,Z2410,Z3500⟩,⟨Z789,(R u115 (R u107 Z1780 107) 115),(R u114 Z2689 114),Z3828⟩,⟨(R u6 Z1073 6),(R u71 Z2004 71),(R u115 Z2850 115),Z3971⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4091,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1385,(R (R Z2299 u41 41) u61 61),Z3296⟩,⟨(R (R Z632 u69 69) u93 93),Z1570,(R Z2458 u64 64),Z3591⟩,⟨(R u114 Z875 114),Z1851,(R Z2749 u113 113),Z3868⟩,⟨(R u7 Z1118 7),(R u121 Z2096 121),(R u121 Z2940 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1174,(R Z2169 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z468 u90 90),Z4120,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1421,Z2357,Z3328⟩,⟨(R u7 Z694 7),Z1637,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3656⟩,⟨(R Z975 u52 52),(R u70 Z1935 70),Z2793,Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4040,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1290 u25 25),Z2242,Z3199⟩,⟨⟨Z528,Z4160,Z528,Z528⟩,(R u29 Z1488 29),Z2378,Z3385⟩,⟨Z752,(R u114 Z1727 114),(R u115 (R u114 Z2677 114) 115),Z3762⟩,⟨(R u29 Z1019 29),(R u7 Z1977 7),Z2834,(R Z3947 u90 90)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4062 u90 90),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1373 u123 123),Z2264,Z3246⟩,⟨Z577,Z1540,(R u107 Z2414 107),Z3514⟩,⟨(R u65 Z821 65),(R Z1820 u52 52),Z2693,Z3832⟩,⟨(R u70 Z1086 70),Z2023,(R (R Z2881 u52 52) u64 64),Z3976⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4098,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1389,Z2307,Z3302⟩,⟨(R u6 Z647 6),(R Z1582 u93 93),Z2462,Z3603⟩,⟨Z898,Z1869,Z2755,Z3878⟩,⟨(R u7 Z1129 7),(R u121 (R u107 Z2104 107) 121),(R u58 (R u57 Z2947 57) 58),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4024,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1194,(R (R u107 Z2219 107) u123 123),(R u121 Z3137 121)⟩,⟨⟨Z480,Z4135,Z480,Z480⟩,(R Z1425 u90 90),Z2362,Z3339⟩,⟨(R u71 Z717 71),(R u1 Z1644 1),(R (R u114 Z2593 114) u122 122),Z3690⟩,⟨Z979,(R u70 Z1944 70),Z2803,Z3923⟩⟩,⟨⟨⟨Z188,Z4046,Z188,Z188⟩,(R (R Z1344 u25 25) u59 59),(R u107 Z2252 107),(R Z3207 u122 122)⟩,⟨⟨Z553,Z4164,Z553,Z553⟩,Z1497,Z2382,Z3432⟩,⟨Z771,(R u114 Z1736 114),(R u115 Z2681 115),Z3803⟩,⟨Z1037,(R u71 Z1991 71),(R u115 Z2839 115),Z3954⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4068,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1377,Z2269,(R Z3260 u123 123)⟩,⟨(R u29 Z590 29),(R u29 Z1547 29),(R u107 Z2420 107),Z3564⟩,⟨(R u65 Z832 65),Z1826,Z2710,Z3858⟩,⟨(R u70 Z1095 70),Z2049,Z2887,Z3980⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4102,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1393,Z2324,Z3306⟩,⟨(R u70 Z667 70),Z1587,Z2469,Z3616⟩,⟨Z925,Z1889,(R Z2779 u50 50),Z3882⟩,⟨(R u71 Z1146 71),Z2117,(R u58 (R u57 Z2953 57) 58),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1155 71),Z2158,(R (R (R Z3077 u52 52) u59 59) u64 64)⟩,⟨⟨Z417,Z4110,Z417,Z417⟩,Z1408,Z2329,Z3315⟩,⟨(R u70 Z676 70),(R Z1612 u64 64),Z2484,Z3625⟩,⟨Z935,(R Z1902 u69 69),(R u114 Z2785 114),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4031,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1210,Z2234,Z3158⟩,⟨⟨(R u107 Z510 107),Z4142,(R u107 Z510 107),(R u107 Z510 107)⟩,(R (R u29 (R Z1453 u25 25) 29) u61 61),Z2368,Z3373⟩,⟨(R u71 Z727 71),(R u65 Z1679 65),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3749⟩,⟨Z999,(R u70 Z1951 70),Z2814,Z3935⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4052 u90 90),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1356,(R u107 Z2257 107),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z561,(R (R Z1529 u90 90) u93 93),Z2398,Z3488⟩,⟨Z784,(R u107 Z1774 107),(R u114 Z2686 114),Z3825⟩,⟨(R u6 Z1063 6),(R u71 Z2000 71),(R u115 Z2845 115),Z3962⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4075,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1382,Z2285,Z3293⟩,⟨Z613,Z1566,Z2432,Z3577⟩,⟨(R Z868 u50 50),Z1848,Z2729,Z3863⟩,⟨(R u70 Z1103 70),Z2062,Z2909,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1168,(R Z2166 u122 122),Z3098⟩,⟨⟨Z451,Z4115,Z451,Z451⟩,Z1418,Z2333,Z3319⟩,⟨Z686,Z1624,(R u114 Z2579 114),Z3651⟩,⟨Z945,(R u6 Z1921 6),(R u114 Z2790 114),(R Z3908 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4036,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1257 121),Z2239,Z3187⟩,⟨⟨(R u107 Z519 107),Z4146,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u29 Z1483 29),Z2374,Z3380⟩,⟨Z739,(R Z1718 u50 50),(R u115 (R u114 Z2674 114) 115),Z3759⟩,⟨Z1003,(R u7 Z1968 7),(R Z2829 u51 51),Z3943⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4059 u90 90),(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1370 u123 123),Z2261,Z3239⟩,⟨Z574,(R u29 Z1535 29),Z2411,Z3508⟩,⟨Z792,(R u115 (R u107 Z1786 107) 115),Z2690,Z3829⟩,⟨(R u6 Z1074 6),Z2011,Z2856,Z3973⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4093,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1386,(R (R Z2302 u41 41) u61 61),Z3297⟩,⟨Z633,Z1578,(R Z2459 u64 64),Z3593⟩,⟨(R u114 Z878 114),Z1852,(R Z2751 u113 113),Z3874⟩,⟨(R u7 Z1120 7),(R u121 Z2098 121),(R u121 Z2941 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4019,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1178,(R u107 Z2201 107),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z472 u90 90),Z4121,(R Z472 u90 90),(R Z472 u90 90)⟩,(R Z1422 u90 90),Z2359,Z3333⟩,⟨(R u7 Z695 7),Z1638,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3658⟩,⟨(R Z976 u52 52),(R u70 Z1938 70),Z2794,Z3918⟩⟩,⟨⟨⟨Z161,Z4043,Z161,Z161⟩,Z1322,Z2243,Z3204⟩,⟨⟨Z544,Z4161,Z544,Z544⟩,Z1492,Z2379,Z3388⟩,⟨Z755,Z1730,(R u115 Z2678 115),Z3763⟩,⟨(R u29 Z1022 29),(R u7 Z1978 7),Z2836,(R Z3948 u90 90)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4064,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1374 u123 123),Z2265,Z3247⟩,⟨Z578,Z1541,(R u107 Z2415 107),Z3515⟩,⟨(R u65 Z824 65),(R Z1823 u52 52),Z2700,Z3848⟩,⟨(R u70 Z1089 70),Z2025,(R Z2882 u52 52),Z3977⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4099,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1390,Z2311,Z3303⟩,⟨(R u6 Z648 6),(R Z1583 u93 93),Z2464,Z3613⟩,⟨Z900,Z1880,Z2756,Z3879⟩,⟨(R u7 Z1130 7),(R u121 (R u107 Z2106 107) 121),(R u58 (R u57 Z2949 57) 58),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4027,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1196,(R (R u107 Z2220 107) u123 123),(R u121 Z3142 121)⟩,⟨⟨Z501,Z4136,Z501,Z501⟩,(R Z1427 u90 90),Z2363,Z3341⟩,⟨(R u71 Z720 71),(R (R Z1661 u41 41) u49 49),(R u115 Z2626 115),Z3735⟩,⟨Z982,(R u70 Z1946 70),Z2806,Z3924⟩⟩,⟨⟨⟨Z189,Z4047,Z189,Z189⟩,(R (R Z1345 u25 25) u59 59),(R u107 Z2253 107),(R Z3209 u122 122)⟩,⟨⟨Z554,Z4165,Z554,Z554⟩,Z1507,Z2384,Z3434⟩,⟨Z772,Z1741,(R u115 Z2682 115),Z3806⟩,⟨Z1043,(R u71 Z1993 71),Z2840,Z3955⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4069,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1378,Z2275,(R Z3262 u123 123)⟩,⟨(R u29 Z596 29),(R u29 Z1549 29),(R u107 Z2421 107),Z3566⟩,⟨(R u65 Z835 65),Z1827,(R (R Z2721 u49 49) u61 61),Z3859⟩,⟨(R u70 Z1097 70),Z2051,Z2893,Z3981⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4104,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1394,Z2325,Z3307⟩,⟨(R u70 Z668 70),Z1599,Z2473,Z3617⟩,⟨Z926,Z1892,(R u114 Z2780 114),Z3883⟩,⟨(R u71 Z1148 71),Z2145,(R u58 (R u57 Z2956 57) 58),Z4006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2189645 ok2189645)
