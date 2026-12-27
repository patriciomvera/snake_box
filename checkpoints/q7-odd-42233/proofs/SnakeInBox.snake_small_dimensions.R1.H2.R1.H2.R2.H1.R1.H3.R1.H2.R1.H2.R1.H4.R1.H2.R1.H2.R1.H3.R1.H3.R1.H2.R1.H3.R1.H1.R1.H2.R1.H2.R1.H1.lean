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
private def s1529854 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 31339772813353) (lf 123710025195727) (lf 3408225)) (node (lf 1234000593027235859) (lf 35738356244527) (lf 132506789159081) (lf 12214919222)) (node (lf 12684861589) (lf 1646665) (lf 1711438235534327868) (lf 98967321215016)) (node (lf 8560081976655523119240) (lf 53332287348809) (lf 3178761) (lf 131954818023496))) (node (node (lf 1122437) (lf 101717107974297) (lf 106390194929471083827036192) (lf 3539313)) (node (lf 30238650343447) (lf 140200551866543) (lf 1974385) (lf 16644104312)) (node (lf 53328528777241) (lf 630853) (lf 17249067231) (lf 105565196386356)) (node (lf 12684992677) (lf 15101272217) (lf 3244315) (lf 136354072559706))) (node (node (lf 7379382255801213173892) (lf 1414164371881811994) (lf 196819494158374) (lf 3408255)) (node (lf 101715094462613) (lf 106115691323553) (lf 9445818464106941382832) (lf 14362001425)) (node (lf 95119098552483) (lf 16040714439) (lf 70926889525313) (lf 123157516910646)) (node (lf 62126769446957) (lf 1810525) (lf 3391803) (lf 138553901154406))) (node (node (lf 1695889) (lf 103916399665325) (lf 62129454227497) (lf 14630821978)) (node (lf 120409073901723) (lf 13758931139) (lf 1892535) (lf 17046683665)) (node (lf 56628540203047) (lf 8855446076609906933904) (lf 141303956250849) (lf 138550948364346)) (node (lf 103915996881045) (lf 16980353229) (lf 3375433) (lf 103915996881045)))) (node (node (node (lf 1204359) (lf 66524816023607) (lf 140202699612375) (lf 3514795)) (node (lf 84672462880915) (lf 69823350956087) (lf 1080992019110232232) (lf 14362001415)) (node (lf 86441664369572614550798358) (lf 128107668906181) (lf 140754468831420) (lf 109962437656616)) (node (lf 3959791651) (lf 48934106505241) (lf 3244301) (lf 119861129461846))) (node (node (lf 73735) (lf 106115288703145) (lf 9445746397716005191888) (lf 3424633)) (node (lf 47832446984211) (lf 9371810785588751483038) (lf 1657395039200477232) (lf 17046757502)) (node (lf 123708011454623) (lf 15906513101) (lf 70927023841401) (lf 123157382692916)) (node (lf 401455) (lf 136904298930377) (lf 3309863) (lf 126458870415456))) (node (node (lf 630801) (lf 12617998490) (lf 1908841) (lf 3539327)) (node (lf 7969714099905612644488) (lf 9445602264933595545776) (lf 991285) (lf 15033171985)) (node (lf 774711505958748292) (lf 62128917192783) (lf 70926620958785) (lf 136351656640566)) (node (lf 97318524526761) (lf 15101305051) (lf 3309885) (lf 139654083887216))) (node (node (lf 1433759) (lf 139100906021021) (lf 66528037642313) (lf 15435874309)) (node (lf 981886983952629915) (lf 47833655337027) (lf 13872528070709319761976) (lf 100065759117336)) (node (lf 127005338443943) (lf 14765719700) (lf 9482770506747171569856) (lf 119859653066816)) (node (lf 103366241058964) (lf 53332690034775) (lf 3359063) (lf 103366241058964)))) (node (node (node (lf 1597587) (lf 35737953542185) (lf 8265145767599913156766) (lf 3457383)) (node (lf 12147925139) (lf 69823216672799) (lf 139104396091565) (lf 15033171975)) (node (lf 14966595743) (lf 8560262142083443769480) (lf 2089087) (lf 11275108392)) (node (lf 1342104577880981538) (lf 66526963769369) (lf 3162383) (lf 131955757547606))) (node (node (lf 1122439) (lf 136901614280873) (lf 9445746396616225063072) (lf 3539321)) (node (lf 118207768879251) (lf 35738356162593) (lf 141303419363561) (lf 12080021521)) (node (lf 8264866511433774596240) (lf 1062970472298815684) (lf 70927023808625) (lf 136351522422836)) (node (lf 11879702695) (lf 1794139) (lf 3178801) (lf 139653010145376))) (node (node (lf 1679517) (lf 35738222026797) (lf 57731273498665) (lf 10201636888)) (node (lf 1269787) (lf 9445602263833815416992) (lf 2089209) (lf 15435874321)) (node (lf 1368103) (lf 101553901283135817486237712) (lf 141304359002337) (lf 109963645616186)) (node (lf 7084346957107568115856) (lf 14832853149) (lf 3473729) (lf 7084346957107568115856))) (node (node (lf 139273) (lf 139101174472877) (lf 136905372803303) (lf 16644087928)) (node (lf 6241361947) (lf 56630687883331) (lf 16712016089) (lf 117657945423896)) (node (lf 1384489) (lf 1761367) (lf 3187075) (lf 131954281152576)) (node (lf 1396149973103861798) (lf 53332690001951) (lf 3490135) (lf 1396149973103861798)))) (node (node (node (lf 73733) (lf 66524816023577) (lf 1843297) (lf 3375473)) (node (lf 6641530511650192507012) (lf 140200686117051) (lf 1144046262788341966) (lf 15435874311)) (node (lf 14966841503) (lf 745539) (lf 1720445434923302974) (lf 138549740404776)) (node (lf 4094042157) (lf 16711885015) (lf 3424531) (lf 123159932829786))) (node (node (lf 40134926082057) (lf 136901614182553) (lf 196819561537606) (lf 3391869)) (node (lf 84628054252196339615170568) (lf 96718788228421268019740704) (lf 141303419117745) (lf 12885426193)) (node (lf 11208532131) (lf 778319) (lf 70927023743041) (lf 105565330604086)) (node (lf 16040583343) (lf 1558297154291458074) (lf 3424567) (lf 16912449636))) (node (node (lf 385041) (lf 95509714830349899516968988) (lf 66527500754985) (lf 12483338298)) (node (lf 50031738707987) (lf 13289160899) (lf 2089191) (lf 16643981329)) (node (lf 56628003282983) (lf 132506252353741) (lf 141304224751809) (lf 12483067962)) (node (lf 1482805) (lf 16980386013) (lf 3178821) (lf 1482805))) (node (node (lf 1319057) (lf 7084401006900703232156) (lf 136904835915945) (lf 1187975)) (node (lf 12684861595) (lf 127007083520195) (lf 141303956185273) (lf 131951596797976)) (node (lf 128104447402149) (lf 12617996333166656798742) (lf 3449251) (lf 117661166649416)) (node (lf 12819308727) (lf 69825364451359) (lf 3440987) (lf 12819308727))))) (node (node (node (node (lf 1204357) (lf 31339772813337) (lf 140202833862875) (lf 3440993)) (node (lf 10134659219) (lf 35738356244511) (lf 136904835670185) (lf 12483354682)) (node (lf 14832345237) (lf 99135754527527676485877768) (lf 141304224653501) (lf 100066832859176)) (node (lf 8560118005452542083208) (lf 66526963769431) (lf 3227913) (lf 136352864600136))) (node (node (lf 1220741) (lf 136901614297269) (lf 106390194929469984315408416) (lf 3252619)) (node (lf 47830836387863) (lf 140200551866527) (lf 62129454063665) (lf 16912449543)) (node (lf 53330676293661) (lf 761933) (lf 141304358756543) (lf 109963242962996)) (node (lf 15906218149) (lf 16711885001) (lf 3277083) (lf 138553095848026))) (node (node (lf 7379454313395251101828) (lf 105016045559963) (lf 16040927463) (lf 3441023)) (node (lf 101715631349909) (lf 106115557171361) (lf 9445818463007429755056) (lf 14362484822)) (node (lf 99517145063587) (lf 16040845519) (lf 70926889394241) (lf 12214632502)) (node (lf 62126769446953) (lf 53332555817037) (lf 3440955) (lf 139653412798566))) (node (node (lf 1302663) (lf 103916399665309) (lf 66527500738633) (lf 15033475168)) (node (lf 120409073868947) (lf 13758963909) (lf 1761463) (lf 17046839422)) (node (lf 88858040197222780681601030) (lf 14564237461) (lf 141303956250817) (lf 139650460008506)) (node (lf 103366442524836) (lf 16980353181) (lf 3162443) (lf 103366442524836)))) (node (node (node (lf 1335431) (lf 31339772715033) (lf 122610245099679) (lf 3424613)) (node (lf 1220629) (lf 69823350956079) (lf 1117020816129196200) (lf 14362402902)) (node (lf 10805829787) (lf 128106595131529) (lf 140754468700348) (lf 117659019165736)) (node (lf 483373) (lf 66526426882073) (lf 3260685) (lf 123159664394326))) (node (node (lf 188423) (lf 106115288703129) (lf 9445746397716005191840) (lf 3449251)) (node (lf 47832447049751) (lf 9371810785588483047582) (lf 13577380161131920359472) (lf 10201735192)) (node (lf 123705863938201) (lf 14832738501) (lf 70927023841393) (lf 12080414772)) (node (lf 3288719399) (lf 136904298930329) (lf 3457321) (lf 131956428636256))) (node (node (lf 9887797121271134814212) (lf 12752216218) (lf 62129454243941) (lf 1105925)) (node (lf 7969822186296669536392) (lf 9445602264933595545760) (lf 1024101) (lf 15033573472)) (node (lf 810740302977712260) (lf 62128917192781) (lf 70926084087873) (lf 138550679928886)) (node (lf 106114751783081) (lf 139103322218715) (lf 3350935) (lf 138555109113976))) (node (node (lf 1695903) (lf 106115557138605) (lf 66528037642281) (lf 15436128358)) (node (lf 981886983818403986) (lf 47834058006599) (lf 17249018089) (lf 102264782405656)) (node (lf 127005338427555) (lf 14497120404) (lf 9482770506746634698944) (lf 123158187999296)) (node (lf 846777897163456660) (lf 69825498701915) (lf 3408215) (lf 846777897163456660)))) (node (node (node (lf 1597603) (lf 35737953542169) (lf 9371954918371161129118) (lf 3506535)) (node (lf 10537345173) (lf 106115691405495) (lf 138554573168844) (lf 15033491552)) (node (lf 10671579287) (lf 8560262142083443753096) (lf 70927023595583) (lf 126455112319016)) (node (lf 1417261) (lf 66526426767385) (lf 3211535) (lf 136353804124246))) (node (node (lf 1237127) (lf 136901614280857) (lf 7047258149) (lf 3187075)) (node (lf 7896026205551489900678) (lf 35738222010417) (lf 132507057856721) (lf 12080783412)) (node (lf 8265006124671624773776) (lf 1695823) (lf 70927023808609) (lf 138550545711156)) (node (lf 12819243183) (lf 6376104027) (lf 3211569) (lf 15435874404))) (node (node (lf 1679533) (lf 35738222026781) (lf 66528037642343) (lf 11275378728)) (node (lf 50029859676187) (lf 565315) (lf 2040039) (lf 15436226662)) (node (lf 30239321546787) (lf 123709085573321) (lf 141304359002305) (lf 117660227125306)) (node (lf 8855234388183685070992) (lf 139103053766861) (lf 3506497) (lf 8855234388183685070992))) (node (node (lf 401425) (lf 139101174472861) (lf 132506789404873) (lf 16912523388)) (node (lf 6241624093) (lf 56630687948871) (lf 16712016057) (lf 123155503644696)) (node (lf 57727112241161) (lf 1540282755513507910) (lf 3195139) (lf 136352327729216)) (node (lf 1396149973103861782) (lf 69825498701903) (lf 3539287) (lf 1396149973103861782)))) (node (node (node (lf 172037) (lf 66524279021593) (lf 106390194929471084095537232) (lf 3441009)) (node (lf 1237015) (lf 105015911309487) (lf 1144046262788341934) (lf 15436144742)) (node (lf 1318945) (lf 1486237360290627650) (lf 1720445434923302974) (lf 139649252048936)) (node (lf 11879686309) (lf 14564384921) (lf 3227925) (lf 14630551642))) (node (node (lf 79791760605864921497911300) (lf 7084382990303170461848) (lf 196819561537574) (lf 3416479)) (node (lf 84628054252200188107210760) (lf 96718788228420168508112928) (lf 9445818464107210014928) (lf 12886089792)) (node (lf 11141415075) (lf 14966989007) (lf 70927023611969) (lf 109963377180726)) (node (lf 1071961176731410598) (lf 14899970267) (lf 3473719) (lf 17046683748))) (node (node (lf 647185) (lf 106115557187765) (lf 57731273269289) (lf 12885991488)) (node (lf 10404368998033204142098) (lf 1613893) (lf 2089175) (lf 16644186232)) (node (lf 56628540153895) (lf 132506252353737) (lf 141304224686305) (lf 126456320278586)) (node (lf 103916265447589) (lf 15101304989) (lf 3342661) (lf 103916265447589))) (node (node (lf 1450129) (lf 9298023808194401632412) (lf 128108608430249) (lf 10201653272)) (node (lf 14832345243) (lf 127007486173379) (lf 141303956054201) (lf 136349643374616)) (node (lf 128104984289445) (lf 1540282755446259734) (lf 3482023) (lf 123158724870216)) (node (lf 855785096552431766) (lf 69825364418639) (lf 3490139) (lf 855785096552431766))))) (node (node (node (node (lf 1335429) (lf 35737953558569) (lf 123710025195679) (lf 3473761)) (node (lf 10403094675) (lf 69823350956091) (lf 1117024664621465800) (lf 12886007872)) (node (lf 14832607389) (lf 119310502125765) (lf 141304224522429) (lf 102265856147496)) (node (lf 8560118009301034123400) (lf 53332287348761) (lf 3178765) (lf 138551887888456))) (node (node (lf 1351813) (lf 136901614297257) (lf 141302345490653) (lf 3375481)) (node (lf 47832447000599) (lf 9371810785588751548590) (lf 1657395039200673872) (lf 16912539772)) (node (lf 53330676293657) (lf 6241787981) (lf 17114587327) (lf 117659824472116)) (node (lf 15906349229) (lf 14564270233) (lf 3490079) (lf 139652607492186))) (node (node (lf 237585) (lf 12752224443) (lf 15638257831) (lf 3473791)) (node (lf 101715094446217) (lf 106115557105825) (lf 1024121) (lf 14630469649)) (node (lf 99517413499043) (lf 1712209) (lf 70926621089889) (lf 126456051843126)) (node (lf 91880723694654925561987088) (lf 68725987057755) (lf 3522875) (lf 136355548954736))) (node (node (lf 1433735) (lf 139100906021045) (lf 66527500738601) (lf 819205)) (node (lf 837756402579759250) (lf 918844288368394372) (lf 1144050660230742198) (lf 92369177608216)) (node (lf 96218610196643) (lf 14832672917) (lf 141303956119745) (lf 109964048269376)) (node (lf 103366442524820) (lf 9298167940976811278492) (lf 3178833) (lf 103366442524820)))) (node (node (node (lf 1597575) (lf 66524279136297) (lf 140202699612367) (lf 3359079)) (node (lf 10182836931263069331460) (lf 69823350956063) (lf 1117024664621220008) (lf 14630469639)) (node (lf 10805829783) (lf 7969930299079227113608) (lf 139104060407996) (lf 119858042454056)) (node (lf 483375) (lf 66526963769417) (lf 3293453) (lf 14362116182))) (node (node (lf 319495) (lf 136902151184565) (lf 9445746397716005126304) (lf 3473785)) (node (lf 84022336846697872777953286) (lf 9371806279240076607646) (lf 13577380161131920359472) (lf 11274616849)) (node (lf 123708011454617) (lf 15906480325) (lf 70927023841377) (lf 126455917625396)) (node (lf 385063) (lf 136903761928345) (lf 3522857) (lf 136354475212896))) (node (node (lf 1286277) (lf 1548349) (lf 66527500755045) (lf 1089553)) (node (lf 7969822190145161576584) (lf 9445602264933595480224) (lf 1024053) (lf 819217)) (node (lf 810742502000967812) (lf 62128917192777) (lf 141304359002361) (lf 139650191573046)) (node (lf 132504104607917) (lf 14832853197) (lf 3375425) (lf 139654620758136))) (node (node (lf 1695919) (lf 106115557138589) (lf 62129453998121) (lf 16107217008)) (node (lf 1286173) (lf 56630151028807) (lf 17249018073) (lf 105563317338136)) (node (lf 8486322024707362447494) (lf 14765555860) (lf 9482770504547611443392) (lf 12885721152)) (node (lf 1499191) (lf 53332690034719) (lf 3424599) (lf 1499191)))) (node (node (node (lf 873787397950718084) (lf 35737953443865) (lf 9371954918370892693662) (lf 3539303)) (node (lf 12147957909) (lf 106115691405487) (lf 138554573168812) (lf 819207)) (node (lf 12819095707) (lf 745549) (lf 210015311880286) (lf 131952670539816)) (node (lf 401453) (lf 15101272279) (lf 3244303) (lf 138552827412566))) (node (node (lf 1368199) (lf 136902151184553) (lf 1603338648727093284) (lf 3219847)) (node (lf 7896026205551422750854) (lf 96718788228421268288241712) (lf 141303419347121) (lf 12214255633)) (node (lf 1335331) (lf 663631) (lf 70927023808577) (lf 139650057355316)) (node (lf 12819226791) (lf 6241869851) (lf 3359031) (lf 16107044964))) (node (node (lf 918828892453732484) (lf 68723839311931) (lf 62129454243913) (lf 12080685108)) (node (lf 50031738724379) (lf 581699) (lf 2040023) (lf 16107044881)) (node (lf 56627600613411) (lf 123709085556937) (lf 141304224751857) (lf 119859250413626)) (node (lf 8855301943827497320592) (lf 139103053766813) (lf 3522881) (lf 8855301943827497320592))) (node (node (lf 663569) (lf 139100905971885) (lf 132506789404841) (lf 17046741118)) (node (lf 10805813403) (lf 98530627489893313900199942) (lf 16711884985) (lf 10201366552)) (node (lf 89464347826477860678582308) (lf 1540282755513507862) (lf 3219847) (lf 138551351017536)) (node (lf 1396146674501730326) (lf 69825364451415) (lf 3359067) (lf 1396146674501730326)))) (node (node (node (lf 303109) (lf 106115288719541) (lf 106390194929471084095537184) (lf 3457393)) (node (lf 30238247673875) (lf 105015911309471) (lf 1144046262788145326) (lf 16107233392)) (node (lf 35736342749209) (lf 1679437) (lf 1720445434923302974) (lf 100067638165556)) (node (lf 12685025453) (lf 15101272265) (lf 3162391) (lf 126458467762266))) (node (node (lf 110512261243017) (lf 1531963) (lf 1612345848116068390) (lf 3359103)) (node (lf 84628054252200188107194376) (lf 141300197744829) (lf 9445818464107210014896) (lf 13422362641)) (node (lf 1351717) (lf 16040730831) (lf 70926889590897) (lf 117659958689846)) (node (lf 1450033) (lf 122060556427418) (lf 3506487) (lf 131956831289446))) (node (node (lf 9961593105864873607174) (lf 106115557187757) (lf 66528037642341) (lf 13422862408)) (node (lf 120409073885339) (lf 11953832472922519257092) (lf 2089143) (lf 16912449553)) (node (lf 30239724199971) (lf 8265082710607389065360) (lf 141304224686273) (lf 131953878499386)) (node (lf 103916265447573) (lf 139103322218701) (lf 3162439) (lf 103916265447573))) (node (node (lf 1712273) (lf 1564735) (lf 136905372803273) (lf 11275395112)) (node (lf 10805813397) (lf 127008023044291) (lf 1153058409375531192) (lf 138548666662936)) (node (lf 128105521225897) (lf 14967054551) (lf 3547567) (lf 13422592072)) (node (lf 1515577) (lf 69825364418591) (lf 3318163) (lf 1515577))))) (node (node (node (node (lf 1597573) (lf 35737953558553) (lf 122610245099727) (lf 3490145)) (node (lf 10403111059) (lf 35738356211743) (lf 1117024664621465768) (lf 13422878792)) (node (lf 2080595991) (lf 128107132035269) (lf 140754468831452) (lf 105564391079976)) (node (lf 8560118009301034107016) (lf 66526426882121) (lf 3195149) (lf 139651399532616))) (node (node (lf 1613957) (lf 136901614297241) (lf 141302345490649) (lf 3408249)) (node (lf 47830836371475) (lf 9371810785588751548574) (lf 1657395039200673840) (lf 17046683655)) (node (lf 106113677910169) (lf 14027432133) (lf 2105473) (lf 119858847760436)) (node (lf 1062952877965025444) (lf 16711884953) (lf 3227941) (lf 15033204832))) (node (node (lf 368657) (lf 104466222637210) (lf 1071984270166769830) (lf 3506559)) (node (lf 101715631349897) (lf 7121298999747529801888) (lf 991333) (lf 14630920282)) (node (lf 99517413531813) (lf 53331750412361) (lf 70926621089857) (lf 131953610063926)) (node (lf 91882494582086001678942224) (lf 53332555816989) (lf 3277117) (lf 138554572243056))) (node (node (lf 1695879) (lf 139100906021037) (lf 57731139051561) (lf 1089636)) (node (lf 981871590655615122) (lf 1630279) (lf 2039929) (lf 98966247473176)) (node (lf 127004935774371) (lf 14765719748) (lf 141303419248833) (lf 117660629778496)) (node (lf 101167217803412) (lf 1826911) (lf 3211601) (lf 101167217803412)))) (node (node (node (lf 1335443) (lf 66524279136281) (lf 140202699612319) (lf 3424615)) (node (lf 10268876947) (lf 69823216705591) (lf 139104396091597) (lf 14630838362)) (node (lf 12819112095) (lf 8560262138234951729288) (lf 1153060608667254972) (lf 123156577386536)) (node (lf 483363) (lf 53332287234073) (lf 3326221) (lf 126458199326806))) (node (node (lf 581639) (lf 101716973658265) (lf 9445746397715736690848) (lf 3506553)) (node (lf 100615582834835) (lf 1581121) (lf 141303419363565) (lf 11275477032)) (node (lf 7084274890716363292816) (lf 15906611405) (lf 70927023841345) (lf 131953475846196)) (node (lf 4228243495) (lf 9150593986187843141784) (lf 3162411) (lf 138553498501216))) (node (node (lf 1417373) (lf 35738222026805) (lf 57731273498697) (lf 1187973)) (node (lf 7969822190145161560200) (lf 9445602264933327044768) (lf 827445) (lf 1187940)) (node (lf 810742502202318980) (lf 101553310987325458780586000) (lf 141304359002353) (lf 105565599039546)) (node (lf 132504104607913) (lf 16980353243) (lf 3440961) (lf 139654889193596))) (node (node (lf 927837191354318982) (lf 139101174472885) (lf 66527500509225) (lf 16643981317)) (node (lf 4093878299) (lf 56630687899719) (lf 17249018041) (lf 109961363914776)) (node (lf 8486322024707295297670) (lf 120960776175764) (lf 3162371) (lf 126456722931776)) (node (lf 34638307581975) (lf 69825498701911) (lf 3473751) (lf 34638307581975)))) (node (node (node (lf 1089541) (lf 66524816023593) (lf 9371950412022486253726) (lf 3285391)) (node (lf 12147990677) (lf 106115691405471) (lf 131957301805228) (lf 1106020)) (node (lf 14966579355) (lf 745551) (lf 210015311880254) (lf 136350717116456)) (node (lf 499757) (lf 14564384969) (lf 3293455) (lf 139652339056726))) (node (node (lf 1630343) (lf 136902151184537) (lf 1892455) (lf 3375485)) (node (lf 1253401) (lf 96718788228421268288241696) (lf 141303419314353) (lf 12215001142)) (node (lf 319523) (lf 647239) (lf 70927023743073) (lf 102266795671606)) (node (lf 16040452263) (lf 6376087579) (lf 3408183) (lf 16643981412))) (node (node (lf 253969) (lf 95509714816837451367415836) (lf 62129454243881) (lf 12214902838)) (node (lf 50031738740763) (lf 13356277955) (lf 2039991) (lf 16107315312)) (node (lf 30239724216359) (lf 132505178579145) (lf 141304224751841) (lf 123157785346106)) (node (lf 8855301943827497287824) (lf 15101305037) (lf 3547567) (lf 8855301943827497287824))) (node (node (lf 1187977) (lf 139100905971869) (lf 136904835915977) (lf 1105937)) (node (lf 10537361557) (lf 113812943986883) (lf 141303956185305) (lf 126454038577176)) (node (lf 89464347826477860678582280) (lf 1540279456911376406) (lf 3227907) (lf 139650862661696)) (node (lf 11437260579666835849238) (lf 52232909938719) (lf 3391835) (lf 11437260579666835849238)))) (node (node (node (lf 565253) (lf 101717107974313) (lf 106390194929471084095471648) (lf 3482023)) (node (lf 47830433718291) (lf 140200551866551) (lf 1144045712428351662) (lf 16643981319)) (node (lf 53330676293663) (lf 663629) (lf 210015244501054) (lf 102266661453876)) (node (lf 15906250925) (lf 16711950553) (lf 3522841) (lf 131956025983066))) (node (node (lf 6198790635083801870468) (lf 4228358203) (lf 1612345848116068390) (lf 3383707)) (node (lf 84122774184073) (lf 106115691389105) (lf 9445818464107209818288) (lf 13422960712)) (node (lf 88253503491431971867082756) (lf 14966972615) (lf 70926889525345) (lf 119858981978166)) (node (lf 62126769446959) (lf 14765744282) (lf 3522871) (lf 136354877866086))) (node (node (lf 1302673) (lf 139101174472891) (lf 62129454227529) (lf 14362386518)) (node (lf 102815008776339) (lf 13490495683) (lf 1892567) (lf 16912621692)) (node (lf 56628540137507) (lf 8855446076609906966672) (lf 141304224555201) (lf 136351925076026)) (node (lf 101716973625493) (lf 139103322218653) (lf 3211591) (lf 101716973625493))) (node (node (lf 1812127763) (lf 35738356244535) (lf 136905372803241) (lf 12080701492)) (node (lf 14832378013) (lf 8486466157489704943750) (lf 2072701) (lf 139648178307096)) (node (lf 8560118009301034123428) (lf 1777753) (lf 3383707) (lf 126457259802696)) (node (lf 35737953558581) (lf 123710025195735) (lf 3375457) (lf 35737953558581))))))
set_option maxRecDepth 524288 in
private def p1529854 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17022cfc63f0be916662eb85c48b2f175c2cf41098c1204222c7c6090bf5162e30485f08213169408440818b32020202ec59700b9012e2c7804a8b13162402545778b16012a000c57700010d3e01587ee82bf00b40af42718aba09c2030c3a300c10bd611c88e2838f08e446e41c580e6071a09fc0730389007600e813e815b00ac0564163805a058a16ec02f05e9007e00f82dc811b01d41a7401b803602321a8c07506a100ee00c803a91db08b441f48c380fa230a1b0c07d06c10bfe01b82fe808700c4021435d80fa0d721afc07d06bd0266011809883a701ec0e941d180f607420ebc07b03ad04be03c812e807f00c401f4041806201020c8c195032104c603c8130816700cc059416d806a05b205ac0330169075603d81d4829f00940a7413380f204ca0b7c03502dd0b9601382e4829b00940a64149804a05220a5c025029503d603c80f48427049410982b691d712f419e84c2900b201430c48e984061fa2473c03d019d178e2f1831a8b23164402e458d809617f42c6461f8a560d3444488388c3b187c30e84a491cb029410181f50c520de2471c483075a13f2470c34505ce0c4246fc63d094d237601e83ad0199236e3fc886c91b3096c16548d785ce235a07ac10b01ea04c246bc3450619221e252860d910e1832307c8ad08751256321844b0c1d124e24980530929177631985dc8c1f18ac307843a91ab118443548d3851e090244bc6350a2e208e1428738854f029444b88ce854b0a9c03482a48bd3081c092886d056e208c2f448d1911218d2467c0a507120dda466c6110a2d232e307862b0c86145a464c3e307c20152463c3dd07be015213cc05100a609e2462c34d08aa1292461c32906b9230610288bf84fe07c245ec023004e0daa45dc6a100dd22e626884db0f2522de07c83be8b2318cc2c848b58046040441548438cce210c39548b38046009c1b647f78ab21fdc359406188fa0182305c62b0c15184630886448b7f175c2df48b18fd617ba030c07d00ee19e4030831106260b7c17f4801900214522e8c8a30ba121ee1c0887a915f10e4456c8750a29218e43186ce9157208427448a98b7e175c3248516914f0e4c274486f90de13a2452c6450956228e30f861c9143115441a489f850a145a371c4d10dc52276177889b9096145244cc0a5040e21b414488978c5207ca3fbc07b00f208b43fb45958b2a017244ac2ef11270dcc2f786118c3e184421c489187d61452447c5f10c12191c28a488d824a152420e85798af213a2303c6090c0d222e26b86da853f0a7c1224885824a21b443cc41d082721242ff405f80be1b7c44284d110f1017e209806100be0f3c1ec841090f3104c030805f082a0f2420b4413882621e2444c4a50c7b18f4443c63f0c31104e26d8413098a1b7a442c4c50db5104e030805f079e0f6420948838a8a0d341c6841a9103131c367487f824a107243ec15b087521ee1a6841a90f3135436d48278a720a24413884c90ef190c2dcc62b0b7121d632188738c56183a438c28f0a3d18a62f886090b7915e62bc862890df2124312486d814a0dd2435c1c3094d21a629d884e90cf0f3c1dd48658796142a406c285101917562a785068afb15f42ea486389961b7a430c34d0949217e1a684ac8437086c274485d898e1b6a42dc0a504fe07ca2c3c58700b9161612782b68af71844052857b0b7607d22b8c585009515be2b8856e90af062c0c783b901aa036418c83150fcd146e142851a8bc718cc2f1480f8aba201c236848f101d201e285850907c620aa236c273100d0f4e1e9846d0e1211843be446d88da117c38843d390ae1ed2138c2710922123c1e9805504e6142a138c5070a1209c41e9485987321e5a42bc78108ce1c521eac3d50efe119c38943d5889e114438443d387aa0f4a42ac26f03c9214e0db818490a305940c1484f87de2136144851890971fe41b945ed8c5617b2424c63f0bd1211e0d081e6908b124413a8508908709dc13a8842901708a44054843891e0152420c265048920fe12d81e2907b0d34210483b8c1a18fc2f0483987de145241bc15b105116b62be85ac9057123c415483585de10e2419c44b087520c61778372905f0fbc28c482d8a2a1ffc2ff45798af2180a415c49100a920a628b88278c8615e42dc81f0904b0b8c1b345b58b6a208e31f85cc904315e4314481f8c5218ac2e7481d851207c240dc2890a2d20661da841c902f09bc285457f8afe18f428c481584ca091a2d5c57b0b55204e17083669023149c28a480f87c2141a31cc63b0c7120361f585189017073c1684809846a073c0c2480784e20152402c57f0c7a145a401c53109d2145c400c6250fff18fc31e47fd8aa6141a3fdc3730a3e1fe62f6862b0c851fde13782d08feb09bc28447f385e610e20d4c26b00a906460d481908fe3178c31985d88fdf02ac054815e8fdb10ec2dd87eb8c3e18420afc15f02c215ce2b980008fd302940f9459382b607c21e9c3d300a9161e2c98575809615d42c3456f8ade00023f3c001009615bc31985848fcb07c431287e38c7e16d231ac28f0a2d15ce02e85730c6a164a3f0c59300b91f7e048836a8fbb050c0f347db812a0daa3ecc2170e051f5e3eb878b071a1de23ebc383070e1dea3eac7d30f6e1efc22587c48fa71f4c3d984530f691f4e226845d0f791f463c683830f4d) (ReplayFast.packedGroup 6 0x6e415543fb903e0ada175c3fb05d60dca101c1ff04fe161203cc1270ca2001c002800300f224b2086c10d0169049e0038005000624e40018005000e24b400380050006249c013865b024e198c32b8007000a000c1c289410b8a0fa444c84d10ce9049e0018005000e25244964027800e0014001894b0ce225143158949024e000c0028007128a18ac4a58671125e19d432b802700460dac33180050006001c10183990c7d080e1bf825f0ab2142c1e080050006001c01288ed0bf6080c2f5c3a70ca1080e1f78007000a000c10180a5128217141ba85eb0be616fc0f985c1126525160028003000e0094093894b0ce223b44a248e585de23924a6c56308fa13f24a5c12700460094264865504b607a2148c291014207ca4a0c027004624f61e7836c92770fac28c8933877209f406882468b8f15dc2e34127800e0014001893b0c56049c4a046599266185a03cc3a100f1049e0018005000e24ec315892f0cea195c49e85fb1292198c09382030cb2249e31f83991179049e32883a7024d196632c828f07de249a093c0230042000c11b84d5019e032c09380b492930e7c03c431b85a60c6a4a3c5bf03e925064a08616924f0e144934941800a000c0038940928b13342fd494381560dd2497c93f0caa001c002800309a2185c0038005000624f44974941927a24ca49fc007000600142688938927b008c012826f03d124ee0118025098a19c42668655045a079a49cc4c90c2d24de0df84a6926b157c2854933899217ea498c4c70c2d24be262862a9213073c0c340b9921202e2496c4cd0c5524ae26785fa8c3b18743024929899e199a493c0a503e616f42c5886c90f7152c43d49258466248e04a81e490770ddc2d5c8b108790ac6177845b007210f441d830282ef056c05282ef08b600e446785ef0be616ac2cb85bf02ee02ec15881f6924311f4189491f84ea09dc02a491d84ce09a44648055065a141a48dc7e7079e142c283826704d20cb402a491981ba0efa17fc35b06210b5e16b82fe850f133c3dd425584aa0ad20d7c1f3035e0a1c2c842c387b2141c28581a512320154194842908620b0c088c111025d24660808902803f0c8400f46238d96002c0048622835f07cc0d781f483531a3c0d4491780160034019491587260e243c9491387ea1e32488c3590861243e0e684be921b156c285490b88ba1c42484c5970be5241e1e48368920b21cc41a490180ea01cc255405f80be240203cc023004e0f641b7405f80f201f402f843092070f641b4490180f201f421748a5914a145a47fc215024a0ae22c1c5830b110ba6174837291fb0e5c1b348af879e0da2176c2ed115d1a4e03a869291f7134c26b874491eb23d41dd48f9878e23e2127c2850427093c10948f981aa0ee247bc8f3077d23d608b83be864b1084192841c91e703dc04280988d671acc004800d001617ea478c00b0bad23be0058616868f0d1c210407f80fe0dd244dc3fb113510fe22d843e8fdf0f3c283850b0fde0eea471c77704fe1d3246ec8210b8522ce00680090069208e1a584a48fdf09cc236832d077e1fbc1b648038b3209023f3c3cf0a16141c43387e702020efc3f7c0850d011f9e0d283cf11660db419688b700a916662cc86488f331b4434c85868f1305640aa85728e0715f432446c7846e13f2354c28f03e5036606c87e68d4b1e9c3c683e90f351a86363800d0012002c2e242b583860ad22cfc59f10ad1a7639383e90e491a6e34d869d0f320fd43c5469d87d60fbc3c4469b8f621e5c1f487a4867f0cec19f83108d2f1c1c23087708d270d2c1a485868d1f025c13681e48d1702941bc4687822204c21b0c33b06c11a0e092841e8cff1a0c33f4685850a0a3c39c46838a3219f44114681822e039233fc74f109a1cda33ec28f0a3119ee1a68039060519e6012802303cd19de0338063082919863308677071a0e4c37946778ef60e4437746618f5a1bec1c78782861b0b7c18646538cc2194a339c46108d61eda020c077008119b63368703040e1b92336c215040a1ba2335c7a707221bd2330c6610f160e2c379466187060e44378465d8c460e0c31f45b5801e16d2329c7ad0f260e1437d464f8e521c941c187308b6b02440f381e50342052215ac27f040a056c0f885b50569114e22988028c9b14b441c464b889610e200ac66d002918fe32f86788c77196c33b46338cae192a315c6730c7d188e331863a8c2f19c431946098cea18aa2fec65d0c4517ee32a86168bef194430445f58cd617f22f8c6670bf5175e32985f68b9719642fa45c58cc217c2037c64f0bad010e32685ca806300840184017802e1712020c021008500fe010803e80770084020402980e200a401d400d801a01ba005c00b00dd0026004806e802b1a7400a46798d16005233bc6850029192e34080148c7f1a9400a463b8d260052319c6a1002918ae35480148c471a1c00a46178cfe0052304c67b002917f634d80148bf71a5c00a45f78cfa00522fac683002917c634780148baf19e400a45cb8cee0052032c0650029018e0318014806f00dc00a4035806a0052018c03100291716325801480cf019c00a403380660052025c5cb009501762fe805c8aef185c2bb40018c4600022d3c6230b4d166e311859a8b07188c2c145af8c6616ba2cec6330b39020631580808b8318ec2fb45a58c76)) (q (ReplayFast.packedGroup 6 0x25d63bb85470f9112ee26084bb033e07422d3c5a70b1118fe0068009001618fa4b9c2530d2525c62c0802883ab06140c1819b03a9074e0cd81d292df0e8449f8368905b20b420f426d84da09ac02a4227865a0152112c227044a00fa49cc3d9127117a63c986fb0f421f143b9875f0e921eb413f83e90a9617a2088c431022210a24b6c67112c625ae284850707c220aa4b4c26f03c6142440b81a3065e125a47fc54b038623fa4b3c14303c52596285850712c7123c415496187b2080a134c26912bf099c02a495d862a161a1efc55b07bd256e32085a511a5246e0738055022a099c122446589961334395445988ca1c4422c87b288cb1134232871280bf017c48d491f80be247a493c05f124d0f7e02f83de922f017c48b400380be000a459c05f116520ae02f882a8587017c16147e780be1f9a3f7c05f0fdd002e02f800a8013017c004400d80be003233cc05f0cf119d602f86749087017c42148b580be22d2338c05f0ce1199e02f86668cc7017c331446d80be11b2138c05f04e100fe02f803e8077017c01d405580be0152328c249048a0454328495980be0f441e6805492af0fa4418495584320e2c27441a9812a06a24a9c05f10561424477c1a303d122ee02f800d11dd103e02f840d081e22ea4a8c7c905121dc24a7c74102b61ea24a5c28903e5252622a88cc84c7017c13141a980be248c0f381a90342041413d4945834a068c0f548f180be0034478494186d20db41ce82e4927f017c1eb83db00a924161c088308a3b147443a843a91cf0f341df48c98382129a458c74f0a6a1d7a446c6130b160e041f78830887f056c21f4021846a158c010437985de0e24450811391620de2043c113010d222e06e82488f3312043cc48638e56132c399442d823210b242ec2e71125203e2678758810f021c072480780be0024407480588721144225871482ff05440de817e8fef017c005800d001218aa3ccc03d03091b3e02f86ce82ef0e240bb46df840e1fa21c8c3910dbd1e2629b88388937017c07b805489331264036849a8bd30e142f44177840a05da371c02d0f110ac61c482b08cd319a43cc46df84322232127c53b049d0b4e1ca8902803f0b4c00f46db89a20a1a2fac05f0016002400685f48c77017c0058009001a18ea367c00b100d017e02f86ce8daf097c28546d38512056c46446cb812a0db2361c095045e079a35fc28911911aee2b186c68b8f099428642578b8e095a35bc22f074a0254473405f898e1b6c02f86e287e7154c40b405f90ba017c35d84cb099e1fdc36f434787e60d1a02fc05f098e222a357c1390291017e35b805f0d5e01f436984d310b901f6102845100f7056c21d86150b7e207203bc80511a9018629d83eb1099017e42e86b70512017c365853b0a2e241436b864308fe135426986d300ee113c03086be80ef134c36984d50d8621cc03e807b00ee20d421c843b0d7e0b9c0a88862920b1adc144805f0d9614ec03e807b00ee131c36d84d509a61b0c36983ef089614743218873106a192c41986bf05ce05442418863862213d40c2457f824a15fc2ff842080bf017c43148bd920a190a440c3f5106106fe0df88bc87fb028c1fe837480bf017c2ab88808fd30a243f4405f80be220644086da80bf0e7c02f49398aa2142a499c7eb0c8a1932498c0e3077d24be22a891c925b133c35945a9899a1aca041c0cf019a020c05a4313812a0da20b1c31105ae0c4a02ec05d0b52058a495c5310a2924a643e8736924f078c131c26104c6015248fc231046600fa2c7c58f0c8d24761c4889487330e641b3491b865e041402a43df922e0f7c33a866704ce142248bc50b0a0e09a433348d18d6e002c004800d0c651aae048809701cd17de355800b001a00242fb48c983fe07c2463c101013122f60e085868007000c48d48b3800624720d4c003035120ae001891e901f000c48b42c380060b0a403c00311651fbe00187ee80cb000c0324677800619da031c00300c500ce001803280cf000c0334035800600d201bc003006d19e600188c88ceb000c46346718006201a333c0031055198e001880e88db000c2364271800609c202ac00300a9197e19682e48cb70e940644657833a075207cc0f901c901be03785590bf501be137850b04de195c0378509065e125c0d181e28caf08b42fdc5fb0c2d01be137855d00de1244284406f8aba09bc285800300de232232ac0ff0261194607d80e68bf7131c2f845eb83ca07a4118814887ef0d34468437787fa0a3428e42038aa2141a0acc355066101360ac843a804311fc27e400787ea1452002c0a307ee0dd2001c003000e00140268667004224a432a82231261049e1fa837482170fd428c407987d20dd2026c667000a000c00386791255009645883768047087c0f340218cce001c0028003126222f401086550046009427a81e6804f09940f44021804e196c32b80790cc624fc33a853b0512042c02681270c9215f401041278cae19c432f80270cb624fc33a807910d2198a026c6710cbe01e4331893f0cea009c32d804d0cad042e0038005000624e409385ea809b16e432188688043195c03c81270ca2009c32d81ff009a008c01081f30136032408d8133021e042c013865b0cae07fc003800500060adc101824d0bf5207e1cd836a8ce3049c328839b117917ee12385ca8b0b) (ReplayFast.packedGroup 6 0x5044ef89cf12b614524efc743098e1d224eec22903cd276e3ac86350e8527660a381e293af132c3a1408787760efc043836893831edc26787308d031d3c144873686fb0eec04383be804714741e783bb004607ee1848117877e22bc043c11701ed008e28e83cf07760f9c4e0809908920b941df80510a1a198c0688681010e141c1268279010a149c457837f004607ec23a837d09c907ee2da81fd028219fc321864110421694274875f11a61d22011c4e10916087c011817903f5275643a851e821b1bc41c386ee819f033c2da810d0195274e3b086350e9527463ac82850ed92736172832b0775270628e83cf0ba9161613f876c8a4708b40f2409981320cac2c2852306ca0f3c4d8826309e607924d7c47d05c9268e03282aa82971cd4397872d0e46052c39248e58eae1cdc38287630e3e1d443ad87530dd6056c1f7838111c926264c489a30f5614e43b549a38a6e14ec3b849898f621f242a58776930b14d42988770836706cc4e642ad80d60ab24a4c753014a1baa494c7eb10f922f63d687c50a961dca232c4651335148e2918099079e0d941958585136222f4116890f84da079245ec4d7054919de33b87af0a761dd233bc52f0a5a1daa2c2c0990ad30f3c28e42ad80da0ab22a0c00d0a4b00243fb800b1309148e04c83cf090f134428e43078e961f0443e8718857b133439a42a98eb624a43824299899a1fda13dc27b0f9e1f2c29887c684871ea43a0887d0e1d06ce24389c10a821dda0a5c2ef129104663e687830f261efc45e85168133026408c82a9077e038c12180dd0a1a0eec0a58295053206cc28e8523082a19dc1a1833b05be0b8402a84d309d6243c4cd848908ca0ac60a389a28367101c15e414b855202641df80e307760f9c121850d01ba046413e89d30a4a0aac2c2806d0366019416f82e100aa069c183851d09a613ac0a58489028e26c20a5c44908fe12fc0a58345124a26cc4d787950e961e143e087190dfa056c158430787fe137c18384d50ad212fc24245258542262415e452388020af6006853c85530464292850d077e141c07b82bd115e0eec2918427055227441524525823214941dd89d50a3a0e7c1b480f7077d275608c89d3055a01b420a84d50a39274603689d093a7135c28e49d189c61052292c525077514f64c287f686f314f44cf84cb0efa1d0c3d9878d06f21bd24e7c759098e1d7a4e5c22f03c90c1e183832706b9262e0048014930f14cc3d545298f921ec42a287cc81f303e4286427b8a521f3429587c481ef021407b41b993161f3c3e385370f5d0396028805304f5026607280990232002c1df82430a1a03740d981b9130e272c4d849cd8f9e1f1c29c87749397134c00984eb1392259c24482e300aa05140d349c988fa12fc19382e4930f261c072c09902320394005453d8f0a1f043ca87c70dfa0de43a545298a5214f21bcc0a506f1271e0e1876c938b131c264872a87ef0fdc3be40e580d2004c00783bf01ca03dc02882e506120da24e1c1b502750a8e15082a3001527062958486937f1c443d987430a2e26f643a887c8233046408a83bc813302644de830900d6003c1df80f706d126b64d68097028a015207bc0f701c926de39687250e521cd43978723111a26da3ebc7d70f061e4c1c087ac937b01ac04c8013001e0b9402880e5077d26ee3e7860f0f8126e626787b4936f1cb439288a10e45253e4a7870e935b09b4153c21d03c502661df82430a1a0264009827d0892261c23e847f08e20b94029832713120eec1f38407135a053c49284d7136626bc3c287950e321d2c37e87c105de082c15349af935e21cc4dac4cb135526ce4d087ce935b0eec203834307ce0efc121850d135a23b647689b188ca26724d7c6430a3d26b6238847f08fa01b413e844903a212fc29384f903c6269c28c864310e611943c28795106a1f024d5c78d0f6620d43be49a788ca1f3a4c3c3bf0486143428ec51d12ef13144c3453f8456248a28ec7b70617132c3e5414192ee1f3204cc14109a60efc121850d01ba2624007827d05b611241dd83e7080e10044d383090616120c171836900aa026409e814509ae267428e89990a7e1454321860b086a1ecc38887431353056c30749a78912266c23289678462259a4cdc78513361f1a4d2c78d0f6622843be49a38462078a4d0c4cb0f75267e26587b4933b1ee44c8c4cf0e6514763e487bd0f8e1c543d5874702b614b428e42c18f9e1e541f787ae857f26443c641d78f520fbc3c7409980da01ac0d381d7057e0b0414988ed010602624cdc7cf0f2a1ebc3e0888d114126663dd8997899e1cd24c5c53f0f9214b43d5453f8a5614fc3d844878f9214bc3b8417d8f260fbc3d64141877e090c28680dd132e0b8c02a898b1332121c0a081a702fa249c232499988ca05142224997890a12340b3813b02862656232898a93271434283825f0ad926461f787a6931f1ed426387c4888b111409d498d8f26131c3c6498b930e1f2a4c4c40d0775261e26387b8930b132c2f8488b84c6222a304c00b0c1124462b3891093070cac136498187360c4a4bfc39b01b202541b4832b0cf220ac4bec14703d5036604a881e81ab035406c497b8a9e25b24bcc821114d1096213842506cd0bf617e803692ef131c3dd49638c0e108229ec53d0f912436283896312191826004800d0c11))) (q (q (ReplayFast.packedGroup 6 0x11f422489a109aa132c3be861105de1e32308c611141512ce50484b3140e0c0c23e844913f61e143d784d505821e54506c2ef0702224a4fdc449060611fc50384b309961eec3ac87a70a5a135c4fd4a0b93a2145a259c30307920e7c21483670966008a504c7b309961f02503c4d1060528162a385490f551116222876a94071d74382886b0e9d27fe3b8874711821c524c2c98506cd256e0a3895a921f08a4487443d887a184c2c588308da31b443df45a785de169a4fec54f116d1b46460874880e31b4403886bc8bf7002c00685f08163013c2fd4033816200ca4fbc7eb114610ec0d584a693e31b5c3f749ef879e142c283826510560cb444649dd8c8616e436f48658abe21924e7c80b12b1036606c89bf130614fa4e6c4cb0f29272645a8506937f0e9418948b7879e19c428388b70ccd188e00686229357260437a430390ce1472038c07500e21b041778302901709844ec45678ace04a4405488b911601524cac82b0a15107e2f3841e93270a7414d8584883f1f841a8811f083d23c600488f086af0d5c198498790561432486c3cb0ab62432287c55b0a1d26161b683a511e525d61ca836692bf02441b645e38bc616c231ac75d0c6a1d1a46fc3cf11191f6e1d287da815f02bc01945fb812e17ea45dc6850df522361be836c8d0b0f244e3417982f21f3233bc78505de1e5232cc3cf0a1917ee4ac836c8b0b002445d44f780160034004863f070e17f225fc36706da02541d741a18342256207ac0f50f7512de34288e28917122c3e144b1933e1f1a24cc78d091b133c3924113906a0bbc089448b8eee1c6c3b187ed0e9903e626581190f65008e01180f9079e25641b289f5136112063a887090efe1cec460876488cb14c44c344458a8a1dc207cc569004703e44fb802307750ac61d383128047008c4f880f881331004202800c804703e42688099004623d422280f9056201b426a841485630efc06e88f5001a101c16f82e100aa134c232848904c60ac20e4c4cb0ef9059e12d82448133008c47a8401001a026407c84d1077e037422282df05c201542408479039212640b38263136112062698488888b03e4278808701f211142aa850688f719dc3e787b10a861dda222c02305c202640f589b0834f132c3b640f9804600440d3851d077e23d407c433b8b0a1d62133c2430f9a1f1429c8772848726144ba41d183a21f343b9853b0f5907460e885350a661daa0e8c7b10a921dda0d3c02305c20efc06e851d12be14320bcc74905121dca0b3c179034d059619d8343097d053e29682428047008c4fb84f682331e343be87bb135622343d3405d911a20d2011c0230a4e141c27b402388f6053c2228167026a008c0e8809908920eec1f388f509ee099c0b884810a1a198c45984b1096e05940058333080e05044e2869f0db21dcc3df811905160a34144805d0c1d05960b281ba84cf13dc01183bf01ba053c24582670a1911ee01183bf01ba053c0e88099137e1212133c26705c60152222c1d107761484283899482cf008c0e889310cb1053e01181d102ce11cc23a82e51262014c0a784450cb1059e01181d101320efc07080e309b217ec246847b139a059c4c989b08887237c28a416782ce1004005816b02f6110c0dd448d877e037424689bf85c601541228267136105ae09d816b001525463e1871b0f0e1e5c3a6877702ee1bfa343c7bd0a561f0a0bcc179037513de0e889b086f325443a343098ede0a243a242cf84ba09120e8c02301320b3c27b84f109ee134c27b84d509ee008c2e389cf062602641b48309139a0f9c2688379012e1a1c172805311ea1054036834303a123663a1876d051226fa0e8c47f09d613cc4e488d903a10de626b84d506f1273e27b84d309ee0e7c48380970132271c011830905ca27344e7832707ce135c2e3824504b604442b08378935f096c29f44f78046171c28e43bd8286059c09d430985c607aa167c32b03d7098c12240e58f1e1c2c3b3807d0e79008e07283cf13ee008a07ac9d1137d039601184d3004603944d7832b13e103964ff8023013207ac4d882e500a20cac244823101ca021c1b184f7074e27740bd82cf0d0e03d41de425589961e9a072c32b01ca07941b1808683d726c412a82e30046120c116826d0b6a0c241b2895903d60514292c06500ce018c29243098612021a12ac9ef13fe008c24181b90892135c12a8a0113fa132c4ed4a018f821ee438c877500fa1d2a4fac4f313ea06840f2425584aa1f3a4ffc023073e241c1e4837c93fb190c48a88730552132c4fdc743051e26fa4fcc4f7010d27de2758506856b1d8c3e187c90e361ddc15a874c93eb13cc0f349f38e0221f438e49f191ea27c212ac7630f861f2438d877704aa1d324f8c3bf01ee13c41b449ef89a2008a4f6c22d1361203e407871e93d71ecc4f4c4cf0e59279e26587b293cb132c3ac49e38ec2133438f42cd85920b3411b813093c313743a447ed82b61fb446049d38f5a1e0c3e687d70f2605f441787f91061169e46085a70b7523060ad88c0939f0ffc1dd4915860e21d44e9410d821a24541c58778938f0e8418948ab9156190a471c8e30ec505f60be87cc92b7087c0f145a78fd610fa00ec5a7003907ee4e38710804714741e783bb0046256c0fd848492b714741e783bb07ce136428683bf0a0e0934068852709c2) (ReplayFast.packedGroup 6 0xf9c08b816b07ee0f3c13c820f138a131c4d5427987ee0f3c4e284c7130219ac13c43f787ee131c3a143f7879e0ffc10784c7138a1e9c37a89af137e0fdc3ac440586fe194c189864e87ff131c3e88279915624aa0b5c2a10281045e0b5851d0542045c1ff84e4822f0a842b683cf022e27bc3f7850b116609a4222893d11ce22f41cd88f282d705ac28e81178542045c13c84270ad909e61e7827882d705ac4c74387898e1ed20b5c7f10a3a0f240b589ef1166111449e83a111ed05ae202840107fe0f241f382a1084a109c1df8907126205044ef816b0a42145432185b91042263445d87b70eda1df4104838709d122ee26384cf0ee61cc436f88ba82d70b7c1718269093614340d1824502d6268a3f8c51d054215b44f78a4e8fb3003448a473380de24b20b7c7330f5104e609c816e8f030cec3a146978ce6242c38b44638a421f143da84630f0114862908a550f05148622e8a5687e30fc44a1448784121f6221cc2510ae9103e34b876c881b28c43a142a189a227f41504403930a1caa185c05f11dd0a8e21c87c08543134428e886709a2121c3db830b0542100c17182df081a134424382a312ae14744c38521092d0a8626884870f6e0a84185c3cf06150a86206848706da0df426887b70616134420782a110811036268848713810a8e3db840d1262185c151826906150c6e00f87f106351fbe1e789ef0a0e142c3f789fa8a43261c41588ee890f121c4e2852113dd0be617c82d8930b1d0c19d8a448fdf0b8c4c283be8ad31d443ac89f70ea510263c589f70f4d100e26885690776294c20142a385460912201c4d10ad2100c268851d0812148413cc5070a1627bc13c44098aa61fba201c4d10ad2134426c84090806148452d84bf0a3a22f636b8a5906430c8445e4a5b8a3a22ce459850a94b327143c187930f5a1f1444387be94af11a43be4a5588be1eda4fec9fd0a39294e4fe848694a317ec2638584949f27144e04a4d846226c2446c9591119069e0d387749497289c0414a4985ae28e2513c13301fa03fc1b4408f811e0daa405c231101519ee33d87708007000c22248c7879e27bc2858003118e0db233dc76f0ed6289c3b3457b870a115c33d449d85de10fc0ad820b0af500d601b803500ca12742234a478e5629163c6874311d21bd2521c0c7007d213e3b6884f0f4d29062ac86d6909f1e343dd874307de212c4274a0b8ac211fc5054a3f94761bf2369c6d3099628aa494c2650a15098613082488da706cc3e087cf0f8e1dd438c874b103621d450745bb8f821f3c3e3874b0da61c642dd8457125128f639c85390e8d20de1aa811087ab0a2441b430387aa1df418187b280f71acc478863b0bea01ec46846db8db61cd21d5c4cb0ec104b611b812d075528ee26586f482ef1e543e087850dfa1c640bb874a93771f0438c874b02b626ea2c3c6650d2a1b342c348c182b61c1a399c75711821daa369c7c10e661dd438c86d30e9505360a68a1894730c44187832706bd28de24587c8946b1b3c0ea4829851220a246ac2891199201628a86430c8a21cc451880511aa1dba519c503048923563de88d50e2507fe0ff82050e0128c6267871c945f115c03d49a98ede26a4383464d8c9a1eea516c7a70f5601dc3874a2b8f661ed43dd871108ae2362514c23109060752513c8870ec9217e22a885e944b135c3a642f185e210e2511c151144301a40ea467b85de19ea4b8c9710175287e22b886a8ba3129c2e882ba8243048420e4887869a228422a8886939b27343c64a1d93ae1d2a1d5c3ab0105286e102881c9433061c0c181b102dd285e37a8743142b21b4314885a8c1b112c46a860d10f927e611a848309f9230e23f89f8847713f426b823a898318a447444bd8982230c25e4a11846e0eb44a645fd8012003400585fc940b28443cb491b801e246a161c5570585045e1e7811693ef113c41a497f845e25fa422c55b108a19d44b2491b923603aa161c39f0585226e179889a930b0f3c4c24211889627da03dc21100f5254e029895282cf0a540b3404d88a201320f5c05303d5255e1b2837c90ab0e044ab44b7847a12da222c3cf06cd0c865028444843b087442a410d89ce043218dc3210635017e0d2805e94270fc408f841c91d7058421d448b8f86122c22b871a8c6b236c3c444c38f9218d43de435d898623ac1ae4a118ece14ec3c548c18e8223043874a0f88ae21f2505c3ab13f128261d5823309f927e611c84fc8d8f15941d586c690b7081c42d483b82b620ea12ac2550f5d0c0e22d871081eb0c0c07a87e7079e27e2503c5070a1609e613c89fb834a125a4edc4cf0ed92686267871e8fb7133c3944705845a25a2259c7590e0a1cdc03e874e83371e9c3d8870f0e8201f43b540f5941226c418184d1060603d424184b30892124c011898b09aa0464265899a81eb0c0c2688303096612241d189a10892124c01180b113161f6c1b381b9079a256407a822d04da13ac0f1819b05920b440878130937b276c3dd40f5936603d42658a009343135c181498b8792251e1cf8366922b002c4c546358e2a1d1c4de8634816702cc04445fb801217ea44fc0a5128d033e04a8233074e033a308c87703ed12ce50483030966158c2938a0708fe11f422486110ec21f3c3c289150eea227c3218873106a138c3ca461189660c0c2b18527140e)) (q (ReplayFast.packedGroup 6 0xa6627f854080f7005c311807b0aae0a6203dc00b0012003416182f103b21344304804303da23c40058009001a033400a84d30bea115c03d42f189a2182426a863f0016002400680c309ae234426985f5006a0bc42fb82f50bfa1a042a080030b890bc62688609008618ec14484d50c7e22a4474405d824e0fd444740438016002400684730be100de2fa860909aa18fc0058009001a030c34085c5118e149201ac017073e188a00bc4d109aa1064304800900160034066805d0bfa00d42fa863f07de030c01b8031002e14542248643147217b41d684d70bee21b4468403588ee00d200bc4d50c7e18241f785150c8621cc26a863f05e20fbc0058009001a030c02180170a2a226c32185ed06ea10ec1a782c389ae18ca02ec4d50c7e002c004800d019a005426985f508aa0b0c02e86088587002c004800d019a005426985f509aa18fc15086a110aa17bc3f588a0819b1354005800d001200dc01882ff0bfa032c311847d019a18ec26b88d10c7e0d0c1d184d1061e182416185c5144e0eec006800b001200c440383650cb614a42fb42c3801a002c00482ff0bfa00c401b85f10196188c066863b09a2182431f831109ae234403086430bda01e416185f68623002c0068009006e00c417f85fd0196188c23e80cd0c76135c46880c30746134426a83110c1218fc1a282890a760fbc1ef857f0bed0f7e23e84d309710bfe2fd84d50c7e135c46882ff0bee0f7c478849d09a617d21efc4d10c12033431d84d711a2030c006800b00120294215862b0aaa22dc35083f5024e28542f685cb0c860f7c0308622885711fc2688609019a18ec26b88d10a52188c2b0839f09fa08c42d442ff819a135c006800b001200c41d384d505fe15542b087f7085608e4525442b8012002c00684d509ae00c406785a885ff0024005800d074e135426b803111860b0e067892c819b00340058009019a1acc037853c82570e8c27e40fd88fe2022066c6630531032e1d4812a8187294426b8a510186032c268860881870b0c2fb80c30fb20024005800d14a2135431f8031142204b42fe83810c45032e52880cb058617dc119823908ba134c03d40cb858617dc06187d914a211741bf800d00160024018880709a60334065809501fa04cc505807a8587030c3ec8009001600341bf8a5109aa18fc01b803107120e142fe812b0c45030e06185fd14a21174006800b001200c426b84d309a2135446885f50c1218fc17783810712188c2fb812d0c7614e446a40c389420bfc528837f001600340048037006213cc26884d509de28e42a0800307b2240c1618417018610aa17fc00d001600242f882ff0c7611ce399854085ff0034005800914a217c426985f509420abc23988f109ae134417f88d088e7003400580090062120c51a42ff80fa1822095c47d05fd0326049812b0191080e49c83d9034a080a22ec45d0bea11cc2c2844d0bf511ce22e85f5001600340048473002a112c2fd447389aa11cc2fe837f0016003400480370062112422e85f50be211442eb84d700420c441ad86230c7e12e41c285f688e711742fa800d0016002422d85d709aa18fc1c083890c46282c2fb445d80160034004845d09a6185a22ec009001600341bf84df08e6005422e85fa88e7002c0068009006e00c427b865d06b611cc18846c78d8e1594479822d09f912e61d3803d05ea08e4525806b00d2058c25c8799027304e40c345218f2a11ec29047fb8cce025c16945cd8b9a1ffc28c8140825f260c1b540ff82c601ac19f8429085e03fc09747f18aca0ea44fc47ef8abe1b5c33a8147107d1f2e29b88908af70f742bd470388aa193a374c3670a0e142c196846c8d030fd444e464f926620d21f2c32b07c910e61cf890684a7094c21c45218a421bf22f1c4cb06ea1bd405287428bc31dac3a086f310b61d5a290c7750e961f3c16085208a532774434452193ba2132272c27d048a12de47184b70d0112be3a7852f0ec1119639f82890ed110561fa87fa86a710041a9842888231d743ac864b0eb5093e1278740880b225c3408516849f1c743748739049e1cda1ffc9d900a9084e381821280f302941c28078811f0e9c04743dd8bc2212442a43cb942a1d32090c3c702410e96491831300be25aa1a4c925012a141441582e306dd0d0e20882a108290cf621d87be83970e9404a836b137e0cac487416982d2072c0c2427b867a0d0c217427989a613544a842438aae142428383dd105506560f28927012e068c02a416b88320dc43d2869b078a221209fc671095e143208cc51d10ce045e150811704f604643e687c50a6e14e43d683870ee50466150811704f6090c1c384650a51045e08b81190f960e1c15087cd07ce1d2415783b10f5a05ac3e287b70a2a1914451864310e61f543df844310461294108864b141e065409f834905aa178a0b5c7b705421f343e283e70a2a0f3c32185ed0e9209e40b5852084f31eb428a86451146190c2f68749094a0d343c1816b899e1cc44df86fb09be1e4c202886c823314741e58279079e1f541f382a102d6131c3a185150c8617b44108119138a260433586f5041e13a208cc7b30e860ffc08c43cb822e0f2c2af881713890e1e2af83cb13e109e61c383cf07ce0a8413c852108ba1eec3a185150c8617b426f83ff8fa21e344e2886d07ef26fc37a427993be) (ReplayFast.packedGroup 6 0x4143338555049e142c45a827312ca245c26884d309ae135425b88b706d20e8c1cf83a704f223940ce86430b7209a4206414d820a1554127850b116a259424884d709a60da41d1836d09ea0e9c01d865f00260532044c08900c50c462678030861b1c94394869d0e42285437342698806133c392872110b61b9a127c105092219e20cec4d109aa1a6c28f41058aaa141c1f085550a0e14240828055105611b4134819d07b2093a17fc9130f35093e2aa84d709a212dc26a84d306ba0bec34d83a309fa07f436d851f0c8619242dc857d05fe0f7c201824f099e1b9c39086df0e490bfe4f5840d0b261c04267871085fb133c3a142fb8aaa22da03bc53900ed00d61328035004d0b9626384cf0e6201dc14482e485f3133c38040fb865e017c07d42f787b2143a140c281050609444b9423f8386049450f85d10c4215f411f88fe858f181c00a418987d20b1a06dc24100fe036c2d085a3000206242bb42f1814a082c43686290d510b9626b871c859f029402e42cb8b1e0ee2163c54b11090b0e00a812507661082156c9dd0a2d0aae41a8875000d05ae2a1838502d50a66195836a8127024c082836882eb070c2308174852f09a42aa83e1122d04ae36d8483046204ac26a85570aaa134c26b83a30f8600242828825105500963da877d0f661bd43a182ef1142029401241c983921e1208ac249048a045415542478c86018200ac54b069a005207dc247059e03ec02a420185ca1f7c031410d821a1e4c37d83890f0507b604b83db06d1078e33a84290a0e0ca424b417b8f761e9c1f5879a82d30a5c12240e98f9a1e4c02e87a080cb08a4111832d06520cbc4af8065091e0fcc13781e31246050c03182f905b20d9c01d82fb05fa13840748169001a05ec26984be82f7157c094842d059503a61bf82e7045209bc0f1892308f205ec1d787ef10ca157c164827d0282263407484150f4214c43cf40e9840203a4033c4c70f350196111832d065e257c1de806504460cb4114806305f207b404a81e10076124c23a890880cb08a40f281e30122050c03180670531018e0318064853308a40f1814303ca02444918223065a0cbc17c82d906ce00ec17d82fd02d2003424984d30ace0eba111c2290d1e09b41ff406788ea124a032c06700ca0032100c7cd0df61e843a4875f0f260fd446d867c83db08a40f2890f00be0cb41b6413988fe0e9c26b803b027206120f5c3f50f45074e3ad876f0e8a216c37b4131812e0152096c7ff0809040e04a83a1120503de08587f9024d03a61fa884b0215039e4ac89be81bf1ddc150876881870f6428540b38706107203dc22d0aca13f2035ca09138e02544fa893e806f133c3cd40318f1a1db450b8758801313444928437002e00c404b803700d604c407b8008806f10dc018809700f6014c492835f006e078c4ec81a3007e14242758162806f10dc018809700f6014c1af891f09e6058a004c4370062025c03d8091124a005c01b800912ce00fc0a281e3045a262406183cf06ca1a6c21b8a2b146e201446b80b28187262421b850b077e13e434d8a2b146e201447080b38cfe190c32284b30b72228c4ff844b094901ee33c80550a1a010e1968366806f005c156806d086e249416f82f706ce19e402181e313b2074c01f82c7006d010e16f8437002e08b4118891f006f2624187830d08920d14261848b11121012018c925002e07940f488af06d20dac48f867907c60b7c4a9814509f20024524806b01d202ca00bc265006e155c2ac854d0aaa010c0078011002e10dc061809109aa07942f58223123e13e427d805306d6098417280df149201b4155401789aa005c269878e802f00dc2ab854d019a1a6c02185550062099400b80c304fa01ec3d886ff070a149c04881e5044613ec3a6836907822212066c043079e24c2061c043001e099440a808503d617aa03dc69b001e149c04881e50bd608c411184fb04c20da406883c1145a01ec37c806f0e8d01ee3c486410c9217042be807b07721c3203dc07711fe1bd2037c3851109010e01b80430b8e09944208249022a13bc0f281950d560cb42768444809f0d9c1b4832d0935010e13283cf0ca100de132850b00860f3c01b404384ca1424285832f001e010c02a8249010a254a021c04f020617aa01bc2650ca2142a018c26512490026033806500c6002200bc5590aaa005c3b48037081e00c411187390ab215343bb85570ed60fac29384d3135100c613281e50b6a00c201bc2650462079401ac0910063025c12480e7022a210200bc2650ab2155c2aa8527079e171c00b823109aa065419684d306ce0e8c33d40178ab2155c3b5854d0eee1554293840f09aa1d9c1f780170746134c33d4017879e171c2ac854d0eee149c1328445065a134c0ca89a904461ce200ac125071e108a006c00914a1002e2a2883c8013030c006800b0012033400a84d50c7e005c26985f509a2182429b85390a56188c31d862b00621fc42fe8455106a184c2c58881070e1712018c00b001a002447882c30016002400680cd002a134c2fa8457002e1344304852b0c5614dc31185390c7601bc35984d50c7e00c40f6887d02b608040968615113e17da00bc4d3001a002c00485f1002e188c14c862b0aae01ec35984d711a2134430480430c76033401886cf0bea00d403e85d7046228a42fe83a5006d)))) (q (q (q (ReplayFast.packedGroup 6 0xc46177876482df1c84288872f0a7205ba0ffc7b90a561ed20b7c7210e5a1c740ff816e861f06cc28a86430b7207d40f9828911820c22186c055127e10a4193836685f7132c4ce42f9806e26c217ac8a10f690bce43582f18c7a001a100c7b30efa1eec10087a685a315841cf84fc84430884491405180a20d6419581108553008c4c542978746253213cc4d7059211fc0204273834205fa113c40b080e0032100c64f0f190406269810083ab0f141f4887910a90406268875904e627943b082970eb627943b087630eba1d64225827906fe04043ab83eb03aa14dc28a855909ae190c322887311460aa443089f90ea107563b1875b13ca1d8413c837f02021d5c3ae875908961d3c10088910c8a228c0ea87570dd60e1426a875282030f642ab890306ce142c2838101034a089a13cc76313ca1d84168875705e21d3c100827909ae135439b87531292017213cc75b09ae09e425942f18eb20b944d042e78aae0f641cf86e885cb155c38242d18ec61d6c4f287610eba1d6422583eb0a6e1454321864510e6228c168855910c21d441d184d713f20aa2168c76307d61d7429b85150c8616e43a782d10dd613543a986df09ae1cda168c7590eba1d6c4f287610ec60fac29b85150c8a228c22581d583aa280a164c3a70d750a5e041875484e700dc1d541d58eb61d3c3b1820104e61d5413c8757006e224432188730eba1d64208883305ce054426a827904721d6c2b4803d075a120c1878a4900da075213cc74f0eb613443b1820113ca1d8426b8557080a135417a864310e615a2139c0f50106278a115c2f31125080615784af116214e401b875c836b00dc4b44191870a06d20b5c539105103ae294816a812314ec406400b871a002a031c09100c5038e0718062810b02140314011802203aa007c00f01d5023e04786f882ef05dc3ba4189870a0622067c66d0dda1c1c1058738819b09bc0328508816b02541f9822b12d6251433c408f816a0e9c04a836b0322135c020808f012a08cc1d386c3124603340a3806305c2024c02a408f874e003c008808f06260cac1004041808213540674191933e1f1c05a83ad069208cc1d683a4809717642ed85af0b22012c0c883ed11f109a64ac836706d20efc171849a849f020c15089b2834302c423f839f0ac213f411c823108720f2447b417f88fe08d40108563039e0e8c09c806d097903d611883a7012a0c4c4e581a103cd02c626980830542124c12780b10892120c011898b04aa12c44d882311366072443086190ffe20e428a89cd07ce0e644e780f4818303040e4864f0c3e1ef2058c083149a020c05889b0818303043e440b18106134c134817f12ce09cc27e84d7074e0e8c058427382fe0a84041826904e615aa058c03b092628640a3895904f202c402a833106c20eea13cc36303c909ce4b384ed03ca088c04883cd1026018a134c17f0872262c1e48957077e02140e389d912ce222c1708062849f0a8429381b903660e7c4c58235004613f20bfc083092605fc4c5802308720f244ab83bf01c202140e386850462078413183bb05c60b84200803b00c62144006417f810626c40bf8083054206e42698255049a08c426a89cd09961ed43dd87b30c9a1c0c320877d0c720e8c241850109fa0f042b5825b010d05fe04182a10372134c3e787b90f8e1f04225824f027a26c411884d513360b04241860f02fe110a127c08309a60a841d884d504271f1c3dc87c108961f3c12a899b139a0c043c486430c1621cc21a87f30635071e04189b082671c841448734821f0b44164810f0ca9033611887dc81831e1c44387c28107020c3f380c112ae13b445740c191be020e1e78a410106033405fc9db0e41020e01b8083019a02d64dc872e8107084c276824f0426155c29383cf1482033401b82a1115e0efc06e80e301c223cc09984d3016a020c26b80bf09aa071c1dd83e70a2a190c43984cf134902fe2678a2a810722bc06683cf077e23cc05f80c10426155c0708a4101ba04cc26b84d5010502d601b872b05ca1c0426a80b5136d093e06682a1133102d60e384d70169084e1e78003074e24c446341b58842104c436416d836a05b20b7c7210e020f5439a414d8d0e1f02082c31712b900de26b803681930bbc21e40378cc6041423f84d508e2093c224814d020a11fc23e804102de135406782fb006e198c082847f08fa01040b784d5019e03241fa84d1133105be0b7855512d905be0b7810508e227a40b78a31020a05bc23f82f9020a11f40b7821309aa09a4373849d0e4909a6267816f820a11f4238847f0e221df43d987430dea135424e878c829b1d9c39e870b0f1e1fb43a940c989aa041423e8269049e0414238847f01921c443ac878d0e861db42d387b281931234082847113d628c4082847f08e211f402082fb029a0e9c12780c905de10fc17c4037806e1c9a064c7eb0c8a18542df86130b160bbc482837b02de026c1ec80c90cce175425b851f133109a63be8213899e1c8a0a6c10508fe11c423e855504d2134413c824f096e09cc109814d0a3e190c2dc85e1070212020a6c311029909ce33883d91392240a134c37f073e093c0188a310062203c267830c849f155414b8670842712dc3a9878b0de2281439287670e7a084c426419d8ec61bfc1e58776829b1c04392871d0e3e0bc43734105829a) (ReplayFast.packedGroup 6 0x1c626b80710e96020c268803f09ae01c43a580370e8e01cc51e85370e821d0c1728a3080e7135c3a18a3109ae01c43a5807301861d02039c4d709aa1cf4268803f0e7e0fd428a86430bda23ec20c88550e760bf438e84d700e21d2c01b88fb09aa002600483a304ea20ac33c882480130e8c004407189ae275a02dc4d109ae04544e1824480af0dfc1898652809324fc0988940805f11a4430402b805601ca016c553019900ae01584d30d3100ae039802b09aa1a22015c02b0d4e134434f807100ad00ae02d868d005a00ac017804880af016c346802d005600bc02b869f00ea16ac1bd407587ea134401f404987ea01241bd405b80b601ce02b869e80e3113434a405b80b6000c35184cb0d29000e1cf85570005016e016802f00b6012602485ee80b70a84353869107de00ac017837a80b314dc28a4057898e1a52024c7eb0881011e0f587948033011400c85830051011602281b70db9011604486d9015e022436c80370daa015c02c804700b6011402481630cd204ac370807108961b32038c0fd0d8201c40398075019503f604484d50db101c604486d900e21b7401b86d501fa1ae409586e10a6e0b9c364412b8112134436c407181121b6403886c90a5a077a038c0890db201c4356812b0d72089436a847f046a0b420e1c3d7122103ee12f86d701f614220bfc0950d86051c4b740eb84de0a9a038c0710db20226023804900ae016402d804501d501c60db86dd00e21b2417381b70dba01c4364855702c60e7c00186c500ae0164023805b008a012433480370daa1344370845700e601d435c80fd01960222038c1b70dba01c4057c0830d8901c60bf86bd015e05fc35e805700b2011c02d80450092058c33481b70dba00dc36a845709aa1b041ee807082ff077c0e186c9036e1b7401b86d50a6e015c02c804700b6011402481630cd206dc36e80370daa115c480861b10e621f40bf41c38752022426886e1036e1b742ab816300061b1402b8059008e016c02280490cd2161c01b86d508ae01cc03a80cb0a721ae417284cf0d6106de26586cc82ff135c35a4163808e012402b805900b601142c384d3098e1b62095c52f03bd03f629c81de81d7131c2c340af8702022626a86c080db02bc044403f825601b41cf803f0ac211fc0e184fc80db04ac01f806d006e1f3c07582bd04720254491831301ea024e1b5809307c903ae0b1824f007e01b401084d509ae03aa036c4d307460e9c01d803f00da08d409581cf01fa05fc0db813880db01b43e783a3074e1ec41bf88590f0e059c37f8777024a1f0c0ea824f0f4908ee34f866f0ae5089629581df89a21b820e1c03f04621b6a08cc4ff04de0a9c08c403380660222026c04d0516232a0cec9cd05fe0fd426587a282d31be43b8874710b61e4201fc7bb132e134c26a803f1365039e04a892306d60b8c13140c58466039c04a8847124500fe06283a309ae05a43e1803f006e005c4c48009049a0ad2075c6ff0f2e1d343bb87b10d3603ac0ce80170f9d05a611680c50746253409540c582d21bfc3c384d50e36134c3e1845b09ae03120b4c4d700821b6a0b3c47b006e262201fc71b007e1e1c26987c308b61b6c26b80410dfe13540624163806e269a062c79707121e5c3a680a505de20ea01fc03f0aae26ca01fc03f08fa04aa047c3a902ce096c291824902d21aac00683c906a500fe1d4803f00f61b6a036c037025500fe034806d007e090c10a403f8752135c26984fd00d2134401f898b08720b7c0958a01018a07740ef806312ae04ec0b68244807f01a4268812b00d213440d983a909aa135c26984fd03fa00fc04783790e8e1c543de879f0f220294085815b0c2100fe26880690366135c269803f068a058c3b4870d0f3a11940e184571149058e03484d103661354269803f068a058c3ba87190f821e540e184570195058e03483a909aa135c26984fd03fa13340b7823300d213444e68a1d14760fd4052830e81ff132c38840cb85e212aa036c06900da282410a8492818f091414e829b001901b61d480690476030c249403f875213f403484d1007e10a42178a4309a6135407f8a0907b2135c065403f875213f4036803f123e031c218822509a60f6403484d1019716ec36d80c5899a05ba036c3a9067e0ea426984d502c501a611f83a908fa158427e835b00d20dac062892080d3158423e84d509a608fc1d484fd06b6134414380cb018a031c21c842f04f601b4034841684f712ec13d849e850f0b5c0368341097508fe1ad856108fa0ea401f84d309aa03fa095c9b30f7604ac4cb421587b2155c17389471166281a095c12b01870f642ab89470186090c0dac32d105504ae4d987b10f92020c26987c3042a06d438d812b09aa1e1c3cb869b08aa28320dac7c3047e156411b81b5133108fe3e4877713121eec3068a24842b134c3e1821509aa1e5a10ac7c901061bfc1af871b0f4a1ec41b8857b0f0e0e8c1438735002e085426b826f0011085608086ff0f621f2422b87771312085411f435f825613543c387970d3624ba1acc0a3013e15ca0cec6ff070a0672037c3e900dd026e04d80d101110d3e1bb87f907f90d26047879f0f561e443978747098201e21a1c67900be067c087432f92c6174a195c0a506530e2407b40c187a6030206fc3e907de037a193c495000d0c6e17783890d15)) (q (ReplayFast.packedGroup 6 0x59c28a86430b721b7c1a485ed120a011c1d1802302de1c9c373872b047200f424183271446292a011c3a309ae13540018021069201c4268803f09a6133c35f8023148e054411c803d0906288452540478efa133c0a5404189aa126201cc0390ab200dc26884d50006008434d8071007e135c269851f0c8616e4439804700820d22023c559006e1c12020c4990082133c4db872d074627e422589f280831ecc52382f5074e08dc507877d09fa120c38840398ab201c4268803f04fa0a3c07d810080471ecc3b68711145e1caa010c0210ac200dc001807109a200fc26a84d709a60104035808300461f043c7879d0dee029401c80690ede0c243bf852f065100e626980210082020c011871300e2158403586f7041613543c780a500061e741cf84d1007e01ec02f847d0a461dfc0458389007202e40934023804201040418037073e014403d847d03920084020808300a2008c1cf807b08921584035803709aa011c4e6405f873e07b401085610006134426a826d04d6070c186805f02520b140b28416808f01c451f82ef02b6011a011c0210082020c01b8022810711fc11882d080a300842b0804100d600dc001807109a200fc26a806900a21c1c385870d0e321c2437282890a5e0caa028c02100d21584020806b00e21354028878d0dea12743be405189a6008403484d70ac20104035803709aa132c0bb404185f2008602889b10042134402881b3007e1354001819d0a2a190c2dc8071034e273402082b10105010601084d100a206cc01f84d50006067428a86430b72069c4e6807101060f5c1cf84d702fe08cc02080e70351020e36f8a3e80bf24fc021805480a3030c10a40238e22132c38c402180420b9c4f6402189a2000c1738565073e00fc26a84d309fa11244e6819d00460534028802113f2072448e8a3f02fe26c2011c4d309aa134401f800305ce06741cf856509fa112403884d70a2a190c43980230fe226ec07f887d13cd008e173839f0aca13f422484d10006134c26a803f033a14543218873136a008a02dc77f0f1e1e7437b80a507120172028c17108920b9c268803f09a612240ff84d105ce000c26984d5007e0674038814d02b601444ea843a80a301c417384d10aca00fc1478101011e0bea023c5ab119d008e3e080470cee22b415140218e2a14ac38c400380061354269807109a2135c0418023079206e40b380510042017c3ca87af05821c6407086fd070a02c43e0878508b6016a070c02109ae2844020899c80bf020c00184d109a6135401183c90372059c028802100e200fc26b852d0f161c3c4a7805f0c2a16fc070851302721bcc1648a110892080413c87da8273029410581f681c3017c3f5864500460f2400184d1007e020c0dc895902ce07341e8852700e2147c438827d0202092c070825d0599017e00184d1007e14b426980230792020c0dc816700a2008438787a909ae053c22887a680a3020c00184d100460f240dc895902ce07341e6852709e213d41d383a306ba017c08740238106000c29384d509a6134401f84d7004611ec0d9843913160e7c0d0895700d20c0c1dd83e713621a14028826309ca147c3218873136a0c1a022c045047500ae015804506b1012e015804500950416022802b020904c60228252825b00ac14040db8056011406d401d808a0072095c02b008a06fa08ac02b008a107a06ac02b008a0352089c04504ad03f601580450b3d03e6022802b035d03d60158692800300ac00040e5805615ba071c02b008a1f8206fc02b008a1652062c04500561642060c0450b1902be0228588813301142ba4089808a15c2042c0450dc501d6015804510ad01ce022815e8047000c293807306ce0da41df8075004613f4116823711e501d6039836706d2255c1df8083009e068c476407389aa134c1d3800301060e7c1d184d1037201d4181837f00e20eec1f380f900b71f043ca87850dfa0294089400389a6134426b805b079210e44c5839f077e255c039804f034a068c122898b000600fc0d0816d0276038c1dd82df01320f9c18182951376132c46c407389a6016c1e483bf073e10e400184d1007e135c15486c7034201cc0348303077623641f384cb137501ce269805b0006134426b81a10da5016e03983a30112071c057807309a6071c06284d501820e8c134808300e2134401f84d700b60f040428231101627641268501025a18da042c0cf010a190c2dc84cb139a1db43f486f4810b14540eb82bf01be066c43480e480b70e8c134805306ce0da41df82df12ae0214131814500b5037e3b580df0ecd03060398089010613541d184d109ae02c63dc8991018a1484057c22d1299022604184d509a60ec4268803f09ae273412a80b107de1454321887301121ee41098433060d0226041807304aa26c4268803f09aa020c4e683ef0a2a190c2f684d7018a28fc1c285e280e7020c044807304a9022626a8083139901ce041807109a200fc26a84d307de01cc3e087b90f0a19dc1c0844f0226183c0f788cc80e7134401f83ef09a601cc041807101120c0c03a85150c8617b405780f5136102be0658381015e0302065c7650a521bba060c6f7089e1bd2057c3ef0a521a2c188876e8113134426984d501f101d623f802104e608d40e782c9027200ec42940738106134426a84d3139a095405880c11335) (ReplayFast.packedGroup 6 0xd3437a8219024a00142f9858b0b2e18bc05e8955031611ac00c4053898e1db43c689c50bda208402989bf0dea00c410c805080a7139c3be8463106213a43d9820909c21d0a017c4c70f1a1ed4015876d0eb219944e2800d09ce173c2fc86030c3623e401e831f069a1df4017862510920fdc002c0050432049409582b9025a0aea01ec7b50cca106c21083c30236049408f86f5025612b423186b70d2d00be2638759001a17e447c861b0c06170c3c687b500561db433289c509ce00bc18f803d094e1f5434b84e1139600c201ec4a3025613a414180d705660902017c41b084212a41e1811f025500ae263876d138a0cdc19a83730bde17b44518603005e12a4210877d03f6046c09286b70de9006e28884c70eb21e340078665138a00342738319062e0c5400d86670cc6211407681d10eda274402987d104a2017c07b401b801a0c5418b8319098e1d643c68665138a13243da85310a2a190c32085c1031601d40c6818f076a00ac05b803d011202bc02f80e50b36006c040403d878e03cc3d3803d00bb157c40b402b8f1a199437a802300560172009c095137e0db40f489cb0cbe068c009814880bf02240c6818f018a029c072405b8c8a228c0174053898e1d643b685350a3619042e08665001a00f41da8074807f14cc0068315062e131c3ac86650eda274410c81250122190c32386491042181c2be84e908420adc15c82510262128c2d985e7031a07142378350801f27142e3800d0762131c27385070a1a261c293824d04de1db400783b3076e014c4c080410dea1df41c98219007e1e9c0bd85d50f6a118c2bc8014807f131c3ac89c509ce258442287bb08c6274401f405385fe1a944b08140801f131c4e2850d04de171c273800f0f02274426e814080a3139c41084e9009f13843ea400b8f6a1e9c27389810dea19ac092821900821df423185790015010617188fc801f003426389c50a1a09bc3b6824d0a0e149c2e387590cca003c3dd851b007a19041da80118b8201d2007c00d0762003c26389c50a1a09bc3b6824d0a0e149c4c385c70eb215442ea87a7098e1ed44e284e700220b84171877d08c60e3402086f5012a013c27481fd042e08240f387110e86050c036404f801a189c31785a50c0e09041da88828083049410c83fb114d00464e284c706ce0db4198837f012a0d1437a812504320cbc15b400f898e2714286826f0eda09dc12685070a4e261c2e3875909ce0344007801100c60da41b6837f05c600f40a085d508c613743a18781041200fe12088dd09d100362638977001a019c15083cf0cb20eec28383bf049a0f9c29380d1138a1eec2e3826f007b1d643b689d10482166428d4037850a200a006c977098e00dc3cd83cf077e0eec1f388f50542131c4e286650f7627bc281803d0922123c13886670ab604fc25a804f09361db406e87a706fe1d6428d86430b7217b4410818d031e00fc3a182a5041220744a581510376089c006878d109e0ccc1f880a905aa000201fc37f03ca07f410f84e909c2116201ec9c513de0a841e783bb098a139c01e8053065a045c44684250ada0a4c519403d898e1ed44e289ef05421eec33283cf077e03441dd83e709921314273803d0f4e15b4157803f03460154027849b01da03741bf821d0eb21d0c147867d0c82191c2d286070482065c12c85c901820d2c191841a807f139c08c403d93de140c1e783bb098a139c2008427010e031c08b40378a4e019c4f789c480471bd41c5878c80431eb43c9817d07d20a843d0401791f20412004c7930cde1bec329802b01d1000e00489b1002e0e9c0048021000600da00bc4d70042134400b84d50012148401184d70042134400b84d5001228ec2904023804613440388021002e00fc26580398eda14a43d34037924a025404982b080471354011401789aa005c011c0091399005e004801703b226c200bc0170012000c3d184cb0f35005e00b80210012134401181b9045a000c26a869b00e200fc26985150c8617b401b87c10f5e241403c87850dfa0eb401c403789a2000c004803f0042008c0dc84d50d36145432185ed00e200dc1bf803d00f2095201ec009045a28ec01cc313135e025414c81a8806f13440018009007e008401181b909aa1a6c28a86430bda00dc4928095074e04bc158403780e2134426a800300421a6c4368a3a804708b414b84d10006002426a80210d3600fc2698023006e14b43e08785120a17bc3f589f70f7100de26884d50006008434d807109a61dec01b85ef0fd600e2000c00101bd00e601084d30f52135420440378ef600dc3d4402389a2000c26a80210d3601c401f84d300461ea43bd85150c8617b401bc31b04f21bca011c4d100061354038803f09a6008c13c805a8047134400184d500421a6c038803f0a2a190c2f6890500f209e4377401790c6002626b803909a2135400180210d3600fc26981670a2a190c2dc8023002e00f401b80090bc21e2a01bc1d30f1d002632180370b72005c08084d709aa00f40b4864511461344010816700e200fc00488c50081011e0f081dd030d01060658778807b0e9c11982b1124a14141d24009806e008426a84d70011008e01c84d1007e01c4011828913b604ca011c02100461ca426787a6804700e405f84d313d6134401f80710072010426b803709aa000c010869b09a6))) (q (q (ReplayFast.packedGroup 6 0x114426f87be80570e5c00a80010f8a25ec0b8897f0df6137c3df88450f5a00a4271896d0cc61d240bc8527004a1dcc103884d012e049432186490cce16e42be829103e20ae415b8161033209340e2850d0b620f040628335105900a63d683e707d6219c3d0400f801e03bc15b402586d219e4282814703d1006600184a100550056001851c802307c40f9815302ae02a40558044801f0494341841d063e0cd41c780990229003603088771039000626284c700021ee2005c5530ffa14241f0846c800300341d884c709ce2714332800107820f8433c83d91056064c3d380110f1a1a943e880150eda1524007800b0f6a00642fc8603077221ec0598a13083603443be811b024603d435b82210e221a5c24382610e86055c27487810fc90066263800b0f6a003c00083d90f4e00543b6854900221f4400683b10d4a1e344e283e110560f04273882100321704300887b01661df408d86b704421a5c24384e88033131c008878d00020f643e8800d07621a942f6837506e60b5419b85b9138a003c05b87a7002a1db433c819307820ee4068807f04c21d6447c8315020e199406a858701121674056820902ba22fa007c4c700020f643d380150eda152400887d1001a0ec4352878d138a0f8441583c10dea003c10c806f0c0618042ff87430b821ffc028897b0f7624ec0488758802b00041ec84c700221f4400683b10d4a1e343d38679138a0f8441584e70cc61ed42a280150dea006401487ba80331bd43d3854509ce154c3fa819f0346043c07581fd04521d0c34b886f00f1005600089c507c220ac29f4011898e00041ec87a707c20f044e2800d0762139c00587b50022005401287bb005e025406c897f043a1df423187110e86083400c402f898e1e9c3da8545138a139c37a866b0053200411187110d2e086a012c4c70762271400a83d90f4e1ed42a283e1105619e41e0866509ce154c01587f5016a067c0d1866b021e00d40fe875909d203f4312401587b20052008c4c7001600041ec8679138a0f8441583c1001a0ec4008801589b605ea008c4c70eda1ed42738011002a136c0a040198a8a220c1c68578802b131c3d387b50a8a1452008c4c70f4e15144e286410c8e170430383b91106003c068877d012a207c16f81e9028a00ca005c4c700020f644e28679078200341d8897b0f7605ec331800a801f003c3d3400b898e1e9c299800d001614544e286410b820ee40688260801f1bd4335887e80170034263876d0cca1d64002c51b00221902000c00d0762003c00280010cc6131c4e283f304de260400a800b126a19aa00ac93502f5002e4e2826f126a131c4e283f30f761ed4298826f0f4e002c3a1821d054e025c0d180550082145402d877c8017131c4e283f30f761ed429889810dea139c107800b0a32114c32187b3104200a2005c4c7138a0fcc3dd827d051e21043ac4001898e271400289810dea003c006876d002a00643a18025001620ac00089390f4e19ac017827d10820cea017c125098e1ed42a382190cca139c015839109d20f1c31686250c5e18c445187e30c0e15f40f9893708420adc15c80a1033203d2015c4df0fa90006263876d004a1ed42a380190e8600544e2800513021bd410c8665001a1eec144884d104e190c2dc81f30522027418c8317035a04dc0004025898e00643a18015138a00144c086f50eda08640078665001a132426284e70cce1fec4bd80ed0f4e19ac0e887bb062a049401f8289047a173415b82b900370664089401989c60012005c4c70f6a151c4e2832d12ea002a00ac00509c600341db84c70eda00140078019138a00341d884c70a1600542a7884502f500562858527098e1d0c00683b707660ce44e2800513021bd410c800f0cca0ec43da801b002a23f41cb84df05be0da43d987d300c6022c04b891b04920c6401284e90cd624e43dd89bd07f205ac3218073013a0202012c6250ffe136c4de4015898e1ed44e289810dea0864273877d08c6229c312862f0ffe181c00a87a71272206c3dd401b898e1ed44e289810dea0864273832d00820d9c3be8463072a229c3d382c70c5d006626389c513021bd43b682190992139c126884304ca20ac3da87590f0201042a382410efa118c4bc85c2800b271400683b1098e139c3c6800507ce0bfc3528141040621142a881e306fe0e841ce84dd09b20092002c4c70f1a2714006800504ca142c29380190abe0fcc29f87d10f761bd400d82cf0e8500a6274802380ca1a5a00dc2931081006600289c504ca142c29384c70f1a003c00684e70eda00643da801b028224e43d387d10056008c37a8029053e1d0a014c1250412029403c81910be6162c1a685970b7e18bc05d80f903ea25542c081730051008e132801280370064263876d138a0994285852709ce14442b6801b012a0e84013836f03460cb424b401b898e1e3427386f5004622643a185150c862084027895480332714132850b098e1e34247854f108a06543dd80190dea00e43a181f91081006600989c4800b271426384e7003605041f9876d000a149c2a3896d0f6900164e284e7003605041f9800f000a265419686cb098e139c0a0802309ba00c2002c4c7138a139c00d814107e61db43ac878d001e199400685030aa2153c3d387d10f6a00ac02985cf0bf2180c30d802f11f200f40458095063e) (ReplayFast.packedGroup 6 0xcb4000851d127209943af83d909ba040c1b3837f072a000437d87490a3a006c3d08793002a0edc50a401987b20172009c0010e2e147400d87a1003213743e684e30f260fd400983c107c20f6441587ad04421bec32980270ee60744092841d005b18042ff85c10ffe24ec28d875e804f138c28e83d907c220ac1108653000213743e6801b0f421e4c1fa80110f7e001410e89ad06ca018c42e82d8802700043e6801b0f421e4c1fa87b70a3a00443df866f000a004c331826f00ba205c29f87c500ae149c37d822b01d2224c19380a3013e0b54042401380021e4c3e6801b0f4200143b980130f8a099c179401380021dcc3e6801b0f421e4c1fa87b70a3a00443df8005108a25b402b81d10456013401381550052140c0098319001100a628e884500021f3400887bf130e171c01c875f050a274a013c00100361e841fa80110f7e0014307401980021c5c28e801b0f4200443df874902b6006433c80270f8a25ec42286630f9a1eb40168773019e0032013c51d003219e400087170e92009c3e683f30ee600043a4851d00221efc002887d0c2a21cc2df861b143e1b4429389290ebd009e00080110f7e056c3db88330c2a1fac2df8645004e286c3b940278a3a000402e88170052204200cc0010e921c5c3db851d00361e8400887bf00661eb401b80270ee6198c3e2803d0fd6191400c87cb0f9900661f980190015009e00080110f7e14743db874900661eb40ad801b0f42081400687cd12f61f1401e86150b5a16fc0ba86d1027a009c3af403d800200443df800510f900de00080110f7e14743db87170e9200cc3d6815b012a1bec10580370f9a000404a86fb0f5a006c3d08011000a0cf430984db0b1601e43c94037800200443df815b00361e8400283eb10fa00343f587730c8a198c02c87c480670f6402e82030ee601f43e6402d800a00044df83130f060dfc1cd87930042032200dc51d00020a8427f83cf077627044f7801b0b8e2464333811714660a4c4c984010ad9006e00089c113de149c1e783bb07ce0efc06882a10f9a1d7c00d850d049a09bc3b980370a35006e00089c113de140c1e7837d06da0b6c1dd85270f6e0f9c15087cd000a1454321860b086a04f40f44017845e25f200ac0010df61d243c9827f10b616dc2de85a50b16090412680150042194c436401580020f6442289c71272017401686fa8023000c28e8001000613843a484df0f2613643e6866f138200441e083e1079e19e41ec882b0f42064c3d68029002a1dcc29480610df6190c3208095124616e42e089cb03fa20741dc87171296055c068810704c2005c3af40158f5a1d243c987cd0cc614fc3e286fb0ca614dc05280e88023000400189c109c21d2426f879309b21f34008801b0df6005401687c500ba1eb401480570c6900b600087490f9a1dcc0bc86df0b72190c133884d02160f9c1dd87a08037025400981b506d9004600089c10e921e4c3e6896b130e14342e38527049a09bc3af877302f2004438b80330df622a442d401180022704286826f02f21dcc4c387b70f261f3403b87c5108a00e401480570f0625ac29387490f9a14342e3826f0cfe1dcc0bc8643040a16e42f682eb05d2004200cc30b0cf1005642286630f5a14a43b940058002001400189c0800b005400080030f6e00643c980050f9a0a844bd87a10f8a118c3ea86730d2e117c016801b09c21d244df802b12720e742a8882b04ee20da015c0010f261bec0528773040e1eb401083210ca6049403c81910be60cd42cb85bf01f225c200dc77307820f841ec882b0f5a0c8427080230e9201bc37d40058032000400a800300560f64010801b0a2207443d68679079e1e841e087730f2619bc002875f1082098413e80d1059620ba015c0150002000c01586970f8a1edc38b84670f0600e441584510f7e112401e850d0922199c04b81e90d5e04fc223830506d100f600186970f8a1434333809706d900e61f0848f05c60d5a015c001002a000c00d801900560934132882b04ee1d7c18e83e1006600e401e846305c60e741aa81110a060cc201ec845002900e600086fb0ee60a1428887930cde1eb40e880210ca60494417834f0c86190432385ed0b4a181c1b98241083a0b541da80f101b500ce04a8773050a0f8428887930206015c1b687ad03a20084170882f0c86190436185ed0b4a050c1ba809b048100ae000800300361dcc00c87930f6e00ac01180010f26005437d80310f06043422787bf09c21d2429488990f5a0fd448687a080630004018839d0f5a14a43a4821f13b2079433c809706c6199c1ab8054806300bc17b87ad0a521d2410f89d90cf21432017c4910cce19e404b83688057000c3b985110faa099c270874902f2008c15686fa804702544e5401b802a000c0008019003609bc001865904e21f1401187d48037006c34b86630f89006e001801b0a221e4c0e586fb0056149c2ae855f0faa194c27080e9014a1d22015c003019a198c3ea401b8cc6118a00cc001002a000c3db80190f8a25ec0a0802b0f06119c22787170f7e25b400a897f00021bec3c1897b0cde076427f85270ab615743d680290cc21dcc09284e10e9205e4103884d0c86191c32485b90c0e15f414881f1083a0d1c19282b9056e06ac07980e30262006a015c0150006000400c87c512f605043db802b0e2e)) (q (ReplayFast.packedGroup 5 0x4c002824d04ca1414281875f00520a1428d897f0c82191c37d86610b4a181c0928819048100160098023000a000400d87a10a3a001c3e2897b0f9a21143d683eb12da149c00887bf0f060bb4331877300261bec330800b0e920024123400b843e256c0f28679012e199c286400990e616e40008773024a1f341f5866f000a1d240bc8061040e23ac32386490522181c2be80e3064a048415b82b903320262003c0130a3a000400d87a1000e00243d6801912d6002c3b980170df600541e086790a0a256c3a4818911710056000851d000e00640058009002e128400d850d130e171c12680150f06010426e85e8802b006428e850d0002005c37d800700161dcc00487ad004e1284009801b0f4200443df800506020e3c242803b002a180c3028873114610ec42f8151037a06040ed8184802f147400c896b0002002400980110f7e00144bf87930042005c4df87830fae225200bc0950cf2141400b40198012001c009851d003208a41f985530065006600080090f5a009c009851d00221efc00c8095045e25fc4a287930cf226fc4438782803300043b9801906020024003801300361e8426d8001094205c401589e08033000437d80090f5a009c00d87a1000a1e0c330834d0c3a00561a682c28013001c28e80011272258400c882b002a1dca003c0270942004c28e800100361e8400887bf000a1f3400483d900321dcc0038301055612143c982d3072a25fc1b381ed0df600ec00e850d03ba078402381830362195a00ec32d105601540a3895b033e1d240c0820702a205aa003c0010a3a002400c877307b2106400887bf0f9a009c00987b700361e8433780050f060e744df86fb003e00dc415836705be001c3c982d30092018c0c9814712b604d43a48179006a145c4668319062e0c543af864105ba03542d285df0262234a003c3f5000e190c322864710e60074325403787b20e74021401f87b2261c1718158803b0b5419b88a3094e084425281c1063e02342f285e70bba031404c82dd01a6047414680a30211002600080110f7e1f34013801302e21edc28e81d900361e8433780050f5a0fac28a86430c82191430588730b82228c419864b10460cdc0048773088623244308211026e012c00f8435027a007401a88f90ebd0026009851d04de008c28e800100221efc3e687b7004e006c3d087ad07d6145432188730c960b5419b88330c8a228c0098005006e218410887830446010409b8008806f0f8411140278942147400080270f9a099c29b80190f59009e28e852712d6004c00080270ee608a400c8817006702d41a140278a3a149c250896b055e0c841ec8995002b) (q (ReplayFast.packedGroup 2 0x6c3d080110f7e19bc28e8013000e1f144bd884512da198c3e687ad0a4e1dcc1f58005007220ac01186fb006204943c9839709c60094017874902f2025c2868061040e01541e086410c9200340c9802d0b8215f40b0800f07710016000801b0f42147400387c512f61f3442287ad07d6198c3b9896d0a4e) (ReplayFast.packedGroup 0 0xc00089c10002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h53 h54 h55 h58 h106 h114 h123 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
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
  have good : Claims4 f s1529854 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1377,Z2410,Z3759⟩,⟨(R (R Z391 u25 25) u41 41),Z1536,Z2692,Z3950⟩,⟨(R u70 Z676 70),Z1799,(R (R Z3182 u54 54) u61 61),Z4032⟩,⟨Z1000,Z2228,Z3351,Z4109⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1404,Z2460,Z3832⟩,⟨Z480,Z1575,Z2859,Z3974⟩,⟨Z752,(R u37 (R u6 Z1912 6) 37),(R u123 Z3243 123),Z4050⟩,⟨(R u70 Z1100 70),(R u106 Z2262 106),Z3445,Z4137⟩⟩,⟨⟨Z189,(R (R Z1451 u25 25) u61 61),(R (R (R Z2620 u49 49) u55 55) u59 59),Z3882⟩,⟨Z556,Z1621,Z2910,Z3995⟩,⟨Z872,(R u71 Z2003 71),Z3279,Z4069⟩,⟨Z1178,Z2329,Z3591,Z4156⟩⟩,⟨⟨(R u71 Z303 71),Z1512,Z2660,Z3922⟩,⟨Z622,(R u106 Z1724 106),(R u123 (R u121 Z3040 121) 123),Z4013⟩,⟨Z916,Z2062,Z3307,Z4088⟩,⟨Z1312,(R u106 Z2372 106),Z3652,Z1312⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1382,Z2420,Z3763⟩,⟨(R (R Z417 u89 89) u105 105),Z1541,(R Z2696 u114 114),Z3959⟩,⟨Z709,Z1839,(R (R Z3206 u122 122) u125 125),Z4036⟩,⟨(R u21 Z1009 21),Z2232,Z3375,Z4123⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1412,Z2482,Z3860⟩,⟨Z490,Z1584,(R (R Z2883 u54 54) u55 55),Z3978⟩,⟨Z775,(R u70 Z1947 70),Z3265,Z4055⟩,⟨(R u21 (R u7 Z1113 7) 21),Z2266,Z3505,Z4141⟩⟩,⟨⟨(R u6 Z257 6),(R (R (R Z1479 u85 85) u89 89) u125 125),Z2647,Z3886⟩,⟨Z575,Z1635,(R u58 (R u57 Z2950 57) 58),Z3999⟩,⟨(R Z894 u114 114),Z2019,Z3283,Z4074⟩,⟨Z1190,(R u106 Z2356 106),Z3603,Z4164⟩⟩,⟨⟨(R u71 Z311 71),Z1517,Z2664,Z3927⟩,⟨(R Z630 u69 69),Z1748,(R Z3077 u59 59),Z4017⟩,⟨Z931,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3313,Z4093⟩,⟨(R (R Z1320 u89 89) u122 122),Z2383,Z3716,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1386,Z2430,Z3789⟩,⟨(R u106 Z457 106),Z1553,Z2794,Z3963⟩,⟨(R u71 Z721 71),Z1850,Z3211,(R Z4041 u114 114)⟩,⟨(R u21 (R Z1025 u5 5) 21),Z2242,Z3382,Z4128⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1416,Z2487,Z3864⟩,⟨Z504,Z1595,Z2890,Z3983⟩,⟨Z787,(R Z1952 u101 101),Z3269,Z4060⟩,⟨(R u71 Z1142 71),Z2276,Z3545,Z4146⟩⟩,⟨⟨(R u70 Z278 70),Z1483,Z2651,Z3904⟩,⟨Z580,Z1639,(R u123 (R u121 Z3026 121) 123),Z4003⟩,⟨Z898,Z2034,Z3293,Z4078⟩,⟨Z1210,(R u106 Z2362 106),Z3617,Z1210⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1522,Z2678,Z3934⟩,⟨(R u6 Z642 6),Z1760,(R u123 Z3086 123),Z4022⟩,⟨Z951,Z2170,Z3318,Z4098⟩,⟨(R (R Z1344 u25 25) u59 59),Z2389,Z3722,(R (R Z1344 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1394,Z2435,Z3826⟩,⟨Z468,Z1564,(R Z2853 u117 117),Z3967⟩,⟨(R u71 Z732 71),(R u53 (R u37 Z1869 37) 53),(R (R Z3234 u59 59) u61 61),Z4046⟩,⟨(R u6 Z1071 6),(R u106 Z2252 106),Z3405,Z4132⟩⟩,⟨⟨Z161,Z1421,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3874⟩,⟨Z551,Z1612,Z2905,Z3989⟩,⟨(R u65 Z821 65),(R u37 (R u7 Z1973 7) 37),Z3273,Z4064⟩,⟨(R u71 Z1156 71),(R (R Z2299 u41 41) u61 61),Z3575,(R Z4151 u114 114)⟩⟩,⟨⟨(R u7 Z286 7),Z1507,Z2656,Z3912⟩,⟨Z599,(R (R (R Z1687 u101 101) u105 105) u113 113),(R u123 (R u121 Z3036 121) 123),Z4009⟩,⟨Z905,Z2051,Z3303,(R Z4083 u114 114)⟩,⟨Z1269,(R u106 Z2367 106),Z3632,Z1269⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1528,Z2682,Z3942⟩,⟨(R u70 Z667 70),Z1775,Z3096,Z4028⟩,⟨Z981,(R Z2195 u59 59),Z3333,Z4103⟩,⟨(R u123 Z1355 123),Z2398,Z3737,(R u123 Z1355 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1378,Z2411,Z3760⟩,⟨(R u65 Z396 65),Z1537,Z2693,Z3952⟩,⟨(R u70 Z677 70),Z1824,Z3199,Z4033⟩,⟨Z1001,Z2229,Z3353,Z4110⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1405,Z2461,Z3854⟩,⟨Z481,Z1576,Z2878,Z3975⟩,⟨Z755,(R u37 (R u6 Z1914 6) 37),Z3247,Z4051⟩,⟨(R u70 Z1102 70),(R u106 Z2263 106),Z3446,Z4138⟩⟩,⟨⟨Z190,Z1457,(R u123 Z2625 123),Z3883⟩,⟨Z565,Z1625,Z2911,Z3996⟩,⟨Z873,(R u71 Z2004 71),Z3280,(R Z4070 u114 114)⟩,⟨Z1181,Z2331,Z3593,Z4157⟩⟩,⟨⟨(R u71 Z308 71),Z1513,Z2661,Z3924⟩,⟨Z625,(R u106 Z1730 106),(R u123 (R u121 Z3041 121) 123),Z4014⟩,⟨Z919,(R u106 Z2158 106),Z3308,Z4089⟩,⟨(R (R Z1317 u89 89) u122 122),(R u106 Z2374 106),Z3661,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1383,Z2421,Z3778⟩,⟨Z421,Z1543,(R Z2697 u114 114),Z3960⟩,⟨(R u71 Z714 71),Z1841,(R (R Z3207 u122 122) u125 125),Z4038⟩,⟨(R u53 (R u21 Z1013 21) 53),Z2233,Z3376,Z4124⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1413,Z2484,Z3861⟩,⟨Z493,Z1585,(R Z2884 u55 55),Z3980⟩,⟨Z778,(R u70 Z1949 70),Z3266,(R Z4056 u114 114)⟩,⟨(R u7 Z1116 7),Z2268,Z3512,Z4143⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z1480 u85 85) u89 89) u125 125),Z2648,Z3896⟩,⟨Z577,Z1636,(R u58 (R u57 Z2951 57) 58),Z4000⟩,⟨(R Z895 u114 114),Z2025,Z3284,Z4075⟩,⟨Z1194,Z2358,Z3613,Z4165⟩⟩,⟨⟨(R u71 Z312 71),Z1518,Z2665,Z3928⟩,⟨(R Z631 u69 69),Z1751,(R u123 Z3083 123),Z4018⟩,⟨Z937,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3314,Z4094⟩,⟨(R Z1321 u122 122),Z2385,Z3718,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1387,Z2432,Z3791⟩,⟨(R u106 Z460 106),Z1561,(R (R Z2800 u114 114) u117 117),Z3964⟩,⟨(R u71 Z723 71),Z1851,Z3221,Z4042⟩,⟨Z1057,Z2243,Z3384,Z4129⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1417,(R u58 Z2556 58),Z3866⟩,⟨Z525,Z1598,Z2897,Z3984⟩,⟨Z789,Z1958,Z3270,Z4061⟩,⟨(R u71 Z1144 71),(R u37 Z2278 37),Z3546,(R Z4147 u114 114)⟩⟩,⟨⟨(R u70 Z279 70),Z1484,Z2652,Z3906⟩,⟨Z584,(R u37 (R u1 Z1647 1) 37),(R u123 (R u121 Z3027 121) 123),Z4004⟩,⟨Z900,Z2042,Z3294,Z4080⟩,⟨Z1212,Z2363,Z3618,Z1212⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1523,Z2679,Z3936⟩,⟨(R u6 Z653 6),Z1763,(R u123 Z3087 123),Z4024⟩,⟨Z961,(R (R Z2191 u41 41) u59 59),Z3319,Z4099⟩,⟨(R (R Z1345 u25 25) u59 59),Z2390,Z3724,(R (R Z1345 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1395,Z2456,Z3828⟩,⟨Z474,Z1571,(R Z2854 u117 117),Z3968⟩,⟨Z739,(R u37 (R Z1874 u5 5) 37),(R (R Z3235 u55 55) u61 61),Z4047⟩,⟨(R u70 Z1095 70),(R u106 Z2253 106),Z3415,(R Z4133 u114 114)⟩⟩,⟨⟨Z164,Z1422,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3875⟩,⟨Z552,Z1613,Z2906,Z3990⟩,⟨(R (R (R Z840 u85 85) u89 89) u113 113),(R u71 Z1993 71),Z3274,Z4065⟩,⟨(R Z1158 u85 85),(R (R (R Z2323 u101 101) u105 105) u125 125),Z3577,(R Z4152 u114 114)⟩⟩,⟨⟨(R u7 Z287 7),Z1508,Z2657,Z3914⟩,⟨(R Z602 u5 5),Z1693,(R u123 (R u121 Z3037 121) 123),Z4010⟩,⟨Z907,Z2054,Z3304,Z4084⟩,⟨Z1306,(R u106 Z2368 106),Z3641,Z1306⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1531,Z2683,Z3944⟩,⟨(R u70 Z668 70),Z1784,Z3097,Z4029⟩,⟨Z990,(R (R Z2196 u41 41) u59 59),Z3335,Z4105⟩,⟨(R Z1369 u89 89),Z2399,Z3739,(R Z1369 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1380,Z2412,Z3761⟩,⟨(R u65 Z399 65),Z1538,(R Z2694 u114 114),Z3954⟩,⟨(R u70 Z679 70),Z1827,Z3200,Z4034⟩,⟨Z1002,Z2230,Z3372,Z4111⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1410,Z2464,Z3858⟩,⟨Z484,Z1582,(R (R Z2880 u54 54) u55 55),Z3976⟩,⟨Z758,(R u6 Z1920 6),(R u123 Z3256 123),Z4053⟩,⟨(R u70 Z1103 70),(R u106 Z2264 106),Z3465,Z4139⟩⟩,⟨⟨(R u6 Z255 6),(R (R (R Z1476 u85 85) u89 89) u125 125),(R u123 Z2629 123),Z3884⟩,⟨Z567,Z1627,(R u58 (R u57 Z2947 57) 58),Z3997⟩,⟨Z876,Z2011,Z3281,Z4071⟩,⟨Z1184,Z2332,Z3596,Z4162⟩⟩,⟨⟨(R u71 Z309 71),Z1514,Z2662,(R Z3925 u114 114)⟩,⟨(R Z627 u69 69),(R Z1742 u114 114),(R u123 Z3050 123),Z4015⟩,⟨Z925,(R u106 Z2161 106),Z3309,Z4090⟩,⟨(R (R Z1318 u89 89) u122 122),Z2379,Z3689,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1384,Z2422,Z3784⟩,⟨(R Z447 u42 42),Z1544,(R Z2699 u114 114),Z3961⟩,⟨(R u71 Z717 71),Z1847,(R (R Z3209 u122 122) u125 125),Z4039⟩,⟨(R u53 (R u21 Z1019 21) 53),Z2240,Z3378,(R Z4125 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1414,Z2485,Z3862⟩,⟨Z495,Z1586,(R Z2885 u54 54),Z3981⟩,⟨Z784,(R u70 Z1950 70),Z3267,Z4057⟩,⟨(R u21 (R u7 Z1122 7) 21),Z2269,Z3515,Z4144⟩⟩,⟨⟨(R u70 Z274 70),Z1481,Z2649,Z3901⟩,⟨Z578,Z1637,(R u58 (R u57 Z2953 57) 58),(R Z4001 u114 114)⟩,⟨(R Z896 u114 114),Z2028,Z3291,Z4076⟩,⟨Z1204,(R u106 Z2360 106),Z3614,Z4166⟩⟩,⟨⟨(R u71 Z313 71),Z1519,Z2666,Z3932⟩,⟨Z633,Z1752,(R u123 Z3084 123),Z4019⟩,⟨Z949,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3315,(R Z4095 u114 114)⟩,⟨Z1322,Z2386,Z3719,Z1322⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1392,Z2433,Z3792⟩,⟨(R u106 Z463 106),Z1562,(R (R Z2801 u114 114) u117 117),(R Z3965 u114 114)⟩,⟨(R u71 Z726 71),(R u53 (R u37 Z1860 37) 53),(R (R (R Z3232 u55 55) u59 59) u61 61),Z4044⟩,⟨(R u21 (R u6 Z1060 6) 21),(R u106 Z2250 106),Z3385,Z4130⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1419,(R (R Z2564 u49 49) u54 54),Z3868⟩,⟨Z526,Z1609,Z2900,Z3985⟩,⟨Z792,(R u37 (R u7 Z1962 7) 37),Z3271,Z4062⟩,⟨(R u71 Z1153 71),(R u37 Z2285 37),Z3572,(R Z4149 u114 114)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1485,Z2653,Z3908⟩,⟨Z590,(R u37 (R u1 Z1653 1) 37),(R u123 (R u121 Z3028 121) 123),Z4007⟩,⟨Z902,Z2048,Z3301,Z4081⟩,⟨Z1213,Z2365,Z3619,Z1213⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1525,Z2680,Z3938⟩,⟨(R u70 Z661 70),Z1768,(R u123 Z3088 123),(R Z4025 u114 114)⟩,⟨Z973,(R (R Z2193 u41 41) u59 59),Z3320,Z4100⟩,⟨(R (R Z1346 u25 25) u59 59),Z2394,Z3733,(R (R Z1346 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1402,Z2458,Z3829⟩,⟨Z477,Z1572,(R Z2856 u117 117),Z3972⟩,⟨Z745,Z1905,(R (R Z3236 u55 55) u59 59),Z4048⟩,⟨(R u70 Z1097 70),(R u106 Z2260 106),Z3422,Z4134⟩⟩,⟨⟨Z187,Z1428,(R (R Z2618 u49 49) u59 59),Z3880⟩,⟨Z553,Z1617,Z2907,Z3991⟩,⟨Z845,(R u71 Z1994 71),Z3275,Z4067⟩,⟨Z1163,(R (R Z2324 u101 101) u105 105),Z3578,Z4154⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1509,Z2658,Z3916⟩,⟨Z616,(R Z1715 u42 42),(R u123 (R u121 Z3038 121) 123),Z4011⟩,⟨Z909,Z2059,Z3305,Z4086⟩,⟨Z1307,Z2369,Z3642,Z1307⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1534,Z2690,Z3946⟩,⟨(R u70 Z670 70),Z1786,(R Z3104 u122 122),Z4030⟩,⟨Z995,(R u123 Z2202 123),Z3339,(R Z4106 u114 114)⟩,⟨Z1375,Z2401,Z3756,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1381,Z2419,Z3762⟩,⟨(R u65 Z405 65),Z1540,(R Z2695 u114 114),Z3956⟩,⟨(R u7 Z697 7),Z1837,(R (R Z3205 u122 122) u125 125),Z4035⟩,⟨Z1003,Z2231,Z3373,Z4112⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1411,Z2467,Z3859⟩,⟨Z487,Z1583,(R (R Z2881 u54 54) u55 55),Z3977⟩,⟨Z771,(R u70 Z1944 70),Z3264,Z4054⟩,⟨(R Z1105 u85 85),(R u106 Z2265 106),Z3491,(R Z4140 u114 114)⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z1477 u89 89) u125 125),(R Z2643 u113 113),Z3885⟩,⟨Z570,Z1634,(R u58 (R u57 Z2948 57) 58),Z3998⟩,⟨Z882,Z2016,Z3282,Z4073⟩,⟨Z1186,Z2333,Z3602,Z4163⟩⟩,⟨⟨(R u71 Z310 71),Z1516,Z2663,(R Z3926 u114 114)⟩,⟨(R Z628 u69 69),Z1746,Z3052,Z4016⟩,⟨Z928,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3310,Z4092⟩,⟨(R (R Z1319 u89 89) u122 122),Z2382,Z3690,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1385,Z2424,Z3787⟩,⟨(R u106 Z451 106),Z1547,Z2793,Z3962⟩,⟨(R u71 Z720 71),Z1849,(R Z3210 u122 122),Z4040⟩,⟨(R u53 (R u21 Z1022 21) 53),Z2241,Z3380,Z4126⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1415,Z2486,Z3863⟩,⟨Z503,Z1587,Z2887,Z3982⟩,⟨Z786,(R u70 Z1951 70),Z3268,Z4059⟩,⟨(R u7 Z1127 7),Z2274,Z3517,Z4145⟩⟩,⟨⟨(R u70 Z277 70),Z1482,Z2650,Z3902⟩,⟨Z579,Z1638,(R u58 (R u57 Z2955 57) 58),(R Z4002 u114 114)⟩,⟨(R Z897 u114 114),Z2033,Z3292,Z4077⟩,⟨Z1207,(R u106 Z2361 106),Z3616,Z4167⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1520,Z2667,Z3933⟩,⟨(R u6 Z641 6),Z1754,(R u123 Z3085 123),Z4020⟩,⟨Z950,(R (R u106 Z2169 106) u122 122),Z3317,Z4096⟩,⟨Z1339,Z2388,Z3721,Z1339⟩⟩⟩,⟨⟨⟨Z35,Z1393,Z2434,Z3823⟩,⟨(R u106 Z466 106),Z1563,(R (R Z2802 u114 114) u117 117),(R Z3966 u114 114)⟩,⟨(R u71 Z727 71),(R u53 (R u37 Z1866 37) 53),(R (R (R Z3233 u55 55) u59 59) u61 61),Z4045⟩,⟨(R u21 (R u6 Z1065 6) 21),(R u106 Z2251 106),Z3388,Z4131⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1420,Z2594,Z3873⟩,⟨Z527,Z1610,Z2903,Z3986⟩,⟨(R u21 (R u1 Z804 1) 21),(R u37 (R u7 Z1971 7) 37),Z3272,Z4063⟩,⟨(R u71 Z1155 71),(R u37 Z2291 37),Z3574,(R Z4150 u114 114)⟩⟩,⟨⟨(R u7 Z285 7),Z1506,Z2654,Z3910⟩,⟨Z596,(R u65 Z1670 65),(R u123 (R u121 Z3029 121) 123),Z4008⟩,⟨Z903,Z2049,Z3302,Z4082⟩,⟨Z1214,(R u106 Z2366 106),Z3620,Z1214⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1526,Z2681,Z3941⟩,⟨(R u70 Z664 70),Z1773,Z3095,Z4026⟩,⟨Z976,(R (R Z2194 u41 41) u59 59),Z3321,Z4101⟩,⟨(R Z1347 u59 59),Z2395,Z3735,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1403,Z2459,Z3830⟩,⟨Z478,Z1573,(R Z2858 u117 117),Z3973⟩,⟨Z749,(R u37 (R u6 Z1909 6) 37),(R (R (R Z3237 u55 55) u59 59) u61 61),Z4049⟩,⟨(R u70 Z1099 70),(R u106 Z2261 106),Z3439,Z4136⟩⟩,⟨⟨Z188,(R u21 Z1430 21),(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨Z555,Z1618,Z2909,Z3992⟩,⟨Z866,(R u71 Z2002 71),Z3278,Z4068⟩,⟨Z1172,(R (R (R Z2327 u101 101) u105 105) u125 125),Z3579,Z4155⟩⟩,⟨⟨(R u71 Z301 71),Z1511,Z2659,Z3920⟩,⟨Z618,(R u106 Z1721 106),(R u123 (R u121 Z3039 121) 123),Z4012⟩,⟨Z913,Z2061,Z3306,Z4087⟩,⟨Z1309,Z2371,Z3644,Z1309⟩⟩,⟨⟨(R u1 Z379 1),Z1535,Z2691,Z3948⟩,⟨(R u70 Z674 70),Z1798,Z3158,Z4031⟩,⟨Z999,Z2223,Z3341,Z4107⟩,⟨Z1376,Z2409,Z3758,Z1376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1529854 ok1529854)
