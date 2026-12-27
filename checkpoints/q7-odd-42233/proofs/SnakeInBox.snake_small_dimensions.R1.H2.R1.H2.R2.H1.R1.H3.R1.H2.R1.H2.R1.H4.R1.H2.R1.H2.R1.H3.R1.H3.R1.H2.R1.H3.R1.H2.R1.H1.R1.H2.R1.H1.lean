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
private def s2179241 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408153) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (lf 117111478853827) (lf 141302345490641)) (node (node (lf 1695919) (lf 3539273) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 136355146301546) (lf 132504104607919) (lf 132504104607919)) (lf 13758980293) (lf 68726792478821)) (node (node (lf 7969714099905612644488) (lf 139269) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542169) (lf 119311307415701) (lf 2056419)) (node (node (lf 2886000675) (lf 17046683655) (lf 2886000675) (lf 2886000675)) (lf 69823350956063) (lf 9224371956933029609626) (lf 1153061709118554334))) (node (node (node (lf 172037) (lf 3408169) (lf 172037) (lf 172037)) (node (lf 4094042157) (lf 138550679928886) (lf 4094042157) (lf 4094042157)) (lf 1646791) (lf 1603340847750348836)) (node (node (lf 12013723795) (lf 3473761) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 6375989323) (lf 1080994218401956012)) (node (node (lf 119857371898002) (lf 14227767301) (lf 119857371898002) (lf 119857371898002)) (lf 136901614297257) (lf 118761350283414) (lf 696373)) (node (node (lf 88255274414894044026257412) (lf 14630469649) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1144019320927797406) (lf 121510733455565) (lf 141304224751809))) (node (node (node (lf 79791760533807327459983364) (lf 3359031) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 128656283091016) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 16175145161)) (node (node (lf 7822122132367603810436) (lf 3408241) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638441930775) (lf 53331750412361) (lf 16175194319)) (node (node (lf 1302559) (lf 17046683653) (lf 1302559) (lf 1302559)) (lf 4228358171) (lf 15101272265) (lf 17114816731)) (node (node (lf 100616656707747) (lf 92369177608216) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744801) (lf 69825498701915) (lf 3227907))) (node (node (node (lf 1679517) (lf 3522881) (lf 1679517) (lf 1679517)) (node (lf 16040583343) (lf 131956025983066) (lf 16040583343) (lf 16040583343)) (lf 129207314784459) (lf 1630363545428901930)) (node (node (lf 18143619768329) (lf 3187075) (lf 18143619768329) (lf 18143619768329)) (lf 855785096552530086) (lf 14698586323) (lf 13577312605488510795824)) (node (node (lf 14966841503) (lf 14227767303) (lf 14966841503) (lf 14966841503)) (lf 139101174472885) (lf 52233044189259) (lf 1153060609606910172)) (node (node (lf 10920724719606218129416) (lf 105564391079976) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13624713411) (lf 140202699612367) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 10994736874783114616866) (lf 136351522422836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 918844288368394372) (lf 8302034753247350751392)) (node (node (lf 270353) (lf 3457357) (lf 270353) (lf 270353)) (node (lf 132504104607913) (lf 138554572243056) (lf 132504104607913) (lf 132504104607913)) (lf 14832771277) (lf 62129722662989)) (node (node (lf 1269787) (lf 10200743941) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 990910679573217428) (lf 1859763)) (node (node (lf 12013838499) (lf 11274616849) (lf 12013838499) (lf 12013838499)) (lf 69823216672799) (lf 53332555817045) (lf 1148555359906676926))) (node (node (node (lf 1220741) (lf 3522857) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 119859653066816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1695943) (lf 16040927431)) (node (node (lf 1220629) (lf 3375461) (lf 1220629) (lf 1220629)) (lf 101716973740181) (lf 100949364644900102929465414) (lf 69826572574827)) (node (node (lf 6241361941) (lf 15033171973) (lf 6241361941) (lf 6241361941)) (lf 136902151184565) (lf 53332287332425) (lf 141303956185305)) (node (node (lf 99517413531813) (lf 819217) (lf 99517413531813) (lf 99517413531813)) (lf 96716463925156082222497824) (lf 139103053766813) (lf 141303956250849))) (node (node (node (lf 7379382255801213173892) (lf 3359035) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154468903) (lf 139651399532616) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769480) (lf 15638012073)) (node (node (lf 30238650343447) (lf 3506545) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973103861798) (lf 62128917192781) (lf 17114718443)) (node (node (lf 6375596055) (lf 10200743943) (lf 6375596055) (lf 6375596055)) (lf 172627486801946) (lf 16711884953) (lf 8389500989)) (node (node (lf 12282306727) (lf 109961363914776) (lf 12282306727) (lf 12282306727)) (lf 141300197728417) (lf 69825364451407) (lf 3326211))) (node (node (node (lf 385041) (lf 3178821) (lf 385041) (lf 385041)) (node (lf 62125695688745) (lf 15033204832) (lf 62125695688745) (lf 62125695688745)) (lf 981897982156300482) (lf 131407411765419)) (node (node (lf 48929945329673) (lf 3416479) (lf 48929945329673) (lf 48929945329673)) (lf 855784546461073558) (lf 1728707) (lf 141303419363565)) (node (node (lf 53328528777241) (lf 15033171975) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 1558297154291458122) (lf 1153060608667254972)) (node (node (lf 101716705222823) (lf 123156577386536) (lf 101716705222823) (lf 101716705222823)) (lf 15235342531) (lf 9371954918371161129118) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1335431) (lf 1335431)) (node (lf 129204361715875) (lf 109963377180726) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 9445746396616225063072)) (node (node (lf 1319057) (lf 3424597) (lf 1319057) (lf 1319057)) (node (lf 8855301943827497287824) (lf 139654889193596) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15906611405) (lf 132507057873101)) (node (node (lf 6107160603) (lf 12080021509) (lf 6107160603) (lf 6107160603)) (lf 66524279021593) (lf 14564352199) (lf 991333)) (node (node (lf 15235080355) (lf 12214255633) (lf 15235080355) (lf 15235080355)) (lf 140200686117039) (lf 68725718605909) (lf 141304359002305))) (node (node (node (lf 188423) (lf 3522863) (lf 188423) (lf 188423)) (node (lf 15906218155) (lf 131954281152576) (lf 15906218155) (lf 15906218155)) (lf 12101460469257547055112) (lf 15235342503)) (node (node (lf 99516071190675) (lf 3539301) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 16040730831) (lf 69826572574767)) (node (node (lf 14832345243) (lf 15704342533) (lf 14832345243) (lf 14832345243)) (lf 106115288604825) (lf 66526963769417) (lf 140754200363224)) (node (node (lf 810742502202318980) (lf 16107044881) (lf 810742502202318980) (lf 810742502202318980)) (lf 11806208975238511067168) (lf 139103322218701) (lf 9482770506747171700960))) (node (node (node (lf 630801) (lf 3277117) (lf 630801) (lf 630801)) (node (lf 11879702695) (lf 128657088397396) (lf 11879702695) (lf 11879702695)) (lf 58829979607107) (lf 1117024664621220008)) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (lf 1396149973036613654) (lf 132505178579145) (lf 140203773485231)) (node (node (lf 10805829783) (lf 12080021511) (lf 10805829783) (lf 10805829783)) (lf 4362575925) (lf 136903762026697) (lf 141304224768189)) (node (node (lf 12282355879) (lf 10201366552) (lf 12282355879) (lf 12282355879)) (lf 9445602264933595480224) (lf 123710025195679) (lf 3482023))) (node (node (node (lf 1302673) (lf 3227975) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 138553498501216) (lf 62126769446957) (lf 62126769446957)) (lf 1679437) (lf 9224444023324234301610)) (node (node (lf 84628054252200188107194376) (lf 3408255) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772813337) (lf 1744981) (lf 132507057856689)) (node (node (lf 106113677910173) (lf 15704342535) (lf 106113677910173) (lf 106113677910173)) (lf 1564735) (lf 122610379350227) (lf 210015244632126)) (node (node (lf 128104984289445) (lf 136350717116456) (lf 128104984289445) (lf 128104984289445)) (lf 1613893) (lf 12986944728738600517712) (lf 3326223)))) (node (node (node (node (lf 1597603) (lf 3178789) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 12214632502) (lf 1417261) (lf 1417261)) (lf 13490512067) (lf 15772442819)) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 5436465223) (lf 139104396091597)) (node (node (lf 86871888846994) (lf 12885426181) (lf 86871888846994) (lf 86871888846994)) (lf 136901614297269) (lf 14967005383) (lf 1024085)) (node (node (lf 1351717) (lf 13422362641) (lf 1351717) (lf 1351717)) (lf 864796144030826654) (lf 105181121517887267174711324) (lf 141304358904001))) (node (node (node (lf 1237127) (lf 3309873) (lf 1237127) (lf 1237127)) (node (lf 12684992677) (lf 116561655005256) (lf 12684992677) (lf 12684992677)) (lf 128106595147973) (lf 127558517047462)) (node (node (lf 117108525703317) (lf 3457387) (lf 117108525703317) (lf 117108525703317)) (lf 828761849185206420) (lf 14966972615) (lf 140203907735787)) (node (node (lf 12684861589) (lf 16643981317) (lf 12684861589) (lf 12684861589)) (lf 7084382990303170461848) (lf 15101272277) (lf 17114833147)) (node (node (lf 30239724216359) (lf 16912449553) (lf 30239724216359) (lf 30239724216359)) (lf 141300197744829) (lf 8265136760400524181660) (lf 9482761497348356702400))) (node (node (node (lf 1286289) (lf 3408193) (lf 1286289) (lf 1286289)) (node (lf 12819226795) (lf 139652204838996) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 59930564976683)) (node (node (lf 12282159251) (lf 3449251) (lf 12282159251) (lf 12282159251)) (lf 105015642841255) (lf 8855378520966094717072) (lf 1974385)) (node (node (lf 12819095707) (lf 12885426183) (lf 12819095707) (lf 12819095707)) (lf 68723839311925) (lf 136904298930329) (lf 141304224653533)) (node (node (lf 89462576903014139050622984) (lf 138548666662936) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4765294659) (lf 140202833862815) (lf 3178761))) (node (node (node (lf 1433735) (lf 3408201) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 16643981412) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6241787981) (lf 62129722712165)) (node (node (lf 101715094462601) (lf 3539327) (lf 101715094462601) (lf 101715094462601)) (lf 31339772715033) (lf 121510330785941) (lf 8892402629997261095088)) (node (node (lf 7084274890716363292816) (lf 16643981319) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8523358271) (lf 138003676356763) (lf 1720444884026638398)) (node (node (lf 8560081976655523119240) (lf 105565196386356) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 12986944727638820388896) (lf 3227927))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 286725) (lf 286725)) (node (lf 7181017131) (lf 12080414772) (lf 7181017131) (lf 7181017131)) (lf 117111747289283) (lf 141302345474265)) (node (node (lf 927837191354318982) (lf 3162443) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 106114751766697) (lf 138554169589866) (lf 106114751766697) (lf 106114751766697)) (lf 14832738507) (lf 59930565189709)) (node (node (lf 7969822186296669536392) (lf 1187845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 121510330671253) (lf 2056403)) (node (node (lf 1306066984232058915) (lf 17046757502) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 8523341879) (lf 9224362949183415074970) (lf 1153061709118554302))) (node (node (node (lf 303109) (lf 3424553) (lf 303109) (lf 303109)) (node (lf 7315267629) (lf 139650191573046) (lf 7315267629) (lf 7315267629)) (lf 13893165251) (lf 16040927459)) (node (node (lf 12013756563) (lf 3490145) (lf 12013756563) (lf 12013756563)) (lf 11363464596172608667668) (lf 7449731147) (lf 1135037413930401964)) (node (node (lf 1286173) (lf 14228168788) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 122060287819926) (lf 13724936103171109584948)) (node (node (lf 95119098552483) (lf 14630920282) (lf 95119098552483) (lf 95119098552483)) (lf 1581121) (lf 139103053766869) (lf 141304224686305))) (node (node (node (lf 79791760605864921497911300) (lf 3408183) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 131954818023496) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769540) (lf 16175145129)) (node (node (lf 1237015) (lf 3441009) (lf 1237015) (lf 1237015)) (lf 31339772698647) (lf 62127843434569) (lf 16175194287)) (node (node (lf 4228128799) (lf 17046741118) (lf 4228128799) (lf 4228128799)) (lf 4093992987) (lf 16711950553) (lf 16846250203)) (node (node (lf 11342766243) (lf 98966247473176) (lf 11342766243) (lf 11342766243)) (lf 106115557171361) (lf 53332690034719) (lf 3252619))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 8781505959783715651750) (lf 136354072559706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 138004750246123)) (node (node (lf 31338296188951) (lf 3219847) (lf 31338296188951) (lf 31338296188951)) (lf 855785096552530070) (lf 14295916739) (lf 13577312605488510795824)) (node (node (lf 1318945) (lf 14228185172) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 52233044189211) (lf 1153060609606910140)) (node (node (lf 97318121824421) (lf 109962437656616) (lf 97318121824421) (lf 97318121824421)) (lf 14161584323) (lf 140202699612319) (lf 3260685)))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 1335429) (lf 1335429)) (node (lf 96218878664867) (lf 138550545711156) (lf 96218878664867) (lf 96218878664867)) (lf 954873085387358340) (lf 9445746397716005191840)) (node (node (lf 401425) (lf 3359055) (lf 401425) (lf 401425)) (node (lf 7084346957107568115856) (lf 139654083887216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906513101) (lf 68727060930605)) (node (node (lf 50029859676187) (lf 10201636888) (lf 50029859676187) (lf 50029859676187)) (lf 35737953443865) (lf 972894631594852500) (lf 1728691)) (node (node (lf 15235063971) (lf 11275477032) (lf 15235063971) (lf 15235063971)) (lf 106115691372719) (lf 53332555817037) (lf 141304359002361))) (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 11879686315) (lf 123158187999296) (lf 11879686315) (lf 11879686315)) (lf 1646665) (lf 16040927399)) (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (lf 103915996995733) (lf 14027448523) (lf 62129856929871)) (node (node (lf 10805813403) (lf 15033475168) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 53332287332377) (lf 141303956185273)) (node (node (lf 774711505958748292) (lf 1187940) (lf 774711505958748292) (lf 774711505958748292)) (lf 11806208975238779568176) (lf 123709890928845) (lf 141303956250817))) (node (node (node (lf 7379454313395251101828) (lf 3391803) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449468967) (lf 119860995244116) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 136905372803273)) (node (node (lf 10256632915856606773254) (lf 3539313) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1396149973103861782) (lf 62128917192777) (lf 16040943823)) (node (node (lf 6375858207) (lf 10201653272) (lf 6375858207) (lf 6375858207)) (lf 1414164371881672730) (lf 123709622493385) (lf 1711436585126035516)) (node (node (lf 100617059360931) (lf 116558433779736) (lf 100617059360931) (lf 100617059360931)) (lf 7121298999747529801888) (lf 69825364451359) (lf 3350935))) (node (node (node (lf 647185) (lf 3342661) (lf 647185) (lf 647185)) (node (lf 62126769446959) (lf 128657893703776) (lf 62126769446959) (lf 62126769446959)) (lf 1053955576194228418) (lf 9224444023324234498250)) (node (node (lf 84628054144109948558278664) (lf 3441021) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1515577) (lf 1728659) (lf 141303419363561)) (node (node (lf 53330676293661) (lf 15033491552) (lf 53330676293661) (lf 53330676293661)) (lf 864795044384964764) (lf 1558297154291458074) (lf 2089087)) (node (node (lf 101716168335497) (lf 11275108392) (lf 101716168335497) (lf 101716168335497)) (lf 14161633475) (lf 1843297) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3178785) (lf 1597575) (lf 1597575)) (node (lf 95669055742114) (lf 116560447045686) (lf 95669055742114) (lf 95669055742114)) (lf 43435608825923) (lf 1925347)) (node (node (lf 1450129) (lf 3391835) (lf 1450129) (lf 1450129)) (lf 8855301943827363070096) (lf 8707854109071898132676) (lf 132507057873069)) (node (node (lf 6107127827) (lf 12080685108) (lf 6107127827) (lf 6107127827)) (lf 106115288719541) (lf 14967054535) (lf 991317)) (node (node (lf 12013887651) (lf 12215001142) (lf 12013887651) (lf 12013887651)) (lf 140200686117023) (lf 53332555767885) (lf 141304358969585))) (node (node (node (lf 319495) (lf 3178801) (lf 319495) (lf 319495)) (node (lf 11879686309) (lf 136352327729216) (lf 11879686309) (lf 11879686309)) (lf 12101460473106039095304) (lf 16040648871)) (node (node (lf 117108257235091) (lf 3359083) (lf 117108257235091) (lf 117108257235091)) (lf 103915996881045) (lf 13893198023) (lf 69826438324303)) (node (node (lf 10805813397) (lf 15704563818) (lf 10805813397) (lf 10805813397)) (lf 136902151184553) (lf 53332287234073) (lf 140754200363192)) (node (node (lf 1368103) (lf 16107315312) (lf 1368103) (lf 1368103)) (lf 11806208974138999439392) (lf 139103322218653) (lf 9482770506747171569856))) (node (node (node (lf 237573) (lf 3309885) (lf 237573) (lf 237573)) (node (lf 12819243183) (lf 131955623329876) (lf 12819243183) (lf 12819243183)) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 10671562903) (lf 3375481) (lf 10671562903) (lf 10671562903)) (lf 101717107957911) (lf 132506252353741) (lf 17114718415)) (node (node (lf 12819112095) (lf 12080701492) (lf 12819112095) (lf 12819112095)) (lf 4362575917) (lf 119311307448473) (lf 139105067180253)) (node (node (lf 6715398561535624495238) (lf 128653061865496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933327044768) (lf 15101321423) (lf 3514795))) (node (node (node (lf 1433745) (lf 3260743) (lf 1433745) (lf 1433745)) (node (lf 62126769446953) (lf 139653010145376) (lf 62126769446953) (lf 62126769446953)) (lf 5167996997) (lf 9224435015574619766954)) (node (node (lf 88520954929301) (lf 3441023) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558569) (lf 51132995510293) (lf 141303419347121)) (node (node (lf 106113677910169) (lf 15704580202) (lf 106113677910169) (lf 106113677910169)) (lf 4362592311) (lf 122610379350219) (lf 210015244501054)) (node (node (lf 128105521160357) (lf 138549740404776) (lf 128105521160357) (lf 128105521160357)) (lf 46734143692867) (lf 12986944728738600517664) (lf 3227925)))) (node (node (node (node (lf 873787397950718084) (lf 3195173) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288703019) (lf 128655075131446) (lf 3288703019) (lf 3288703019)) (lf 13490512067) (lf 15772442787)) (node (node (lf 10403094675) (lf 3375457) (lf 10403094675) (lf 10403094675)) (lf 12282388643) (lf 6376005711) (lf 139104396091565)) (node (node (lf 981871590655615122) (lf 12885991488) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719529) (lf 14966907031) (lf 1024053)) (node (node (lf 55528088969251) (lf 13422960712) (lf 55528088969251) (lf 55528088969251)) (lf 1144019871287656622) (lf 105181121531399715324264476) (lf 141304358772929))) (node (node (node (lf 1368199) (lf 3391797) (lf 1368199) (lf 1368199)) (node (lf 15906218149) (lf 119860189937736) (lf 15906218149) (lf 15906218149)) (lf 128106595147913) (lf 130857454583974)) (node (node (lf 117110136316053) (lf 3342701) (lf 117110136316053) (lf 117110136316053)) (lf 846776247694688404) (lf 16040714439) (lf 132507192090831)) (node (node (lf 14832345237) (lf 16644087928) (lf 14832345237) (lf 14832345237)) (lf 9150449853405433594024) (lf 14564368585) (lf 16980599019)) (node (node (lf 30239724199971) (lf 16912621692) (lf 30239724199971) (lf 30239724199971)) (lf 106115691389105) (lf 9298167940976811278492) (lf 3162371))) (node (node (node (lf 1417361) (lf 3440961) (lf 1417361) (lf 1417361)) (node (lf 16040452267) (lf 123159932829786) (lf 16040452267) (lf 16040452267)) (lf 129206509478091) (lf 1630363545496281162)) (node (node (lf 12282224791) (lf 3473785) (lf 12282224791) (lf 12282224791)) (lf 105015642841239) (lf 8855446076609906966672) (lf 62129856946225)) (node (node (lf 14966579355) (lf 12886007872) (lf 14966579355) (lf 14966579355)) (lf 95509714830349899516968988) (lf 136903761928345) (lf 141304224653501)) (node (node (lf 10920688686960707141640) (lf 139648178307096) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5033730115) (lf 14967070927) (lf 3227913))) (node (node (node (lf 1695879) (lf 3424585) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645356941328) (lf 16912449636) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7315529805) (lf 68727060930667)) (node (node (lf 119309428007063) (lf 57349) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136297) (lf 117112149942421) (lf 9445818464107209818288)) (node (node (lf 8264866511433774596240) (lf 16644104312) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356211759) (lf 9224371956933029675210) (lf 141304358985951)) (node (node (lf 8560118005452542083208) (lf 109963242962996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 141302345490653) (lf 3277079))))) (node (node (node (node (node (lf 548869) (lf 3473689) (lf 548869) (lf 548869)) (node (lf 7181033515) (lf 128654940913716) (lf 7181033515) (lf 7181033515)) (lf 117111747322053) (lf 141302345474209)) (node (node (lf 1187857) (lf 3195211) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 139653681234026) (lf 132503030833321) (lf 132503030833321)) (lf 15906480331) (lf 59930565189677)) (node (node (lf 7969822190145161576584) (lf 1089553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 990910679573217476) (lf 2056371)) (node (node (lf 11208532131) (lf 10200743953) (lf 11208532131) (lf 11208532131)) (lf 8523341871) (lf 9224371956382669815962) (lf 1153061709118423230))) (node (node (node (lf 565253) (lf 3457321) (lf 565253) (lf 565253)) (node (lf 4094009381) (lf 109964048269376) (lf 4094009381) (lf 4094009381)) (lf 13893165251) (lf 15638225095)) (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (lf 103916265447603) (lf 6375989319) (lf 1135039063399170220)) (node (node (lf 4093911069) (lf 14630469637) (lf 4093911069) (lf 4093911069)) (lf 106115288703145) (lf 122059885166742) (lf 2039929)) (node (node (lf 99517145063587) (lf 15033171985) (lf 99517145063587) (lf 99517145063587)) (lf 35738356260897) (lf 121510733455517) (lf 141304224686273))) (node (node (node (lf 110512261243017) (lf 3424567) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228259887) (lf 136352864600136) (lf 4228259887) (lf 4228259887)) (lf 7969930299079227113608) (lf 16712016073)) (node (node (lf 17044108140563) (lf 3457393) (lf 17044108140563) (lf 17044108140563)) (lf 34638307581975) (lf 62128917192783) (lf 140203907735759)) (node (node (lf 6375612447) (lf 139271) (lf 6375612447) (lf 6375612447)) (lf 4228210715) (lf 16711885001) (lf 1144052860663447770)) (node (node (lf 100617059377319) (lf 100065759117336) (lf 100617059377319) (lf 100617059377319)) (lf 141300197728441) (lf 69825498701903) (lf 3260675))) (node (node (node (lf 918828892453732484) (lf 3391811) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1450033) (lf 138553095848026) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 48930482233367) (lf 3375485) (lf 48930482233367) (lf 48930482233367)) (lf 828762948696850582) (lf 14295916691) (lf 1657386792661942320)) (node (node (lf 53328528793625) (lf 14630469639) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472861) (lf 51133398212635) (lf 1153060609606779068)) (node (node (lf 101716168335525) (lf 116559507521576) (lf 101716168335525) (lf 101716168335525)) (lf 15235326147) (lf 17114587343) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 1597573) (lf 1597573)) (node (lf 129204361732267) (lf 139650057355316) (lf 129204361732267) (lf 129204361732267)) (lf 954875284410613892) (lf 9445746397716005126304)) (node (node (lf 663569) (lf 3211601) (lf 663569) (lf 663569)) (node (lf 8855234388183685070992) (lf 138555109113976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832738501) (lf 110016824881924623227781164)) (node (node (lf 50029725442067) (lf 11274616837) (lf 50029725442067) (lf 50029725442067)) (lf 66524816023593) (lf 990909030104334484) (lf 137454121795762)) (node (node (lf 11476983971) (lf 12080021521) (lf 11476983971) (lf 11476983971)) (lf 106115691372703) (lf 68725987057755) (lf 141304359002353))) (node (node (node (lf 1613957) (lf 3260715) (lf 1613957) (lf 1613957)) (node (lf 11611234469) (lf 12885721152) (lf 11611234469) (lf 11611234469)) (lf 99135164195684672269221896) (lf 15637995687)) (node (node (lf 46732801155093) (lf 3424613) (lf 46732801155093) (lf 46732801155093)) (lf 99517816152213) (lf 14027448519) (lf 62129856929839)) (node (node (lf 10537361557) (lf 819205) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 48933972287513) (lf 141303956054201)) (node (node (lf 810740302977712260) (lf 15704342545) (lf 810740302977712260) (lf 810740302977712260)) (lf 11806208975238779568160) (lf 139103322218709) (lf 141303956119745))) (node (node (node (lf 237585) (lf 3440955) (lf 237585) (lf 237585)) (node (lf 7449600047) (lf 123159530176596) (lf 7449600047) (lf 7449600047)) (lf 58829979623499) (lf 136905372803241)) (node (node (lf 87421443301523) (lf 3309941) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674501730326) (lf 101553310987325458780586000) (lf 16040943791)) (node (node (lf 86441664369572614550798358) (lf 11274616839) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 172627486654490) (lf 136904298930389) (lf 141304224768237)) (node (node (lf 11745419427) (lf 119856968712216) (lf 11745419427) (lf 11745419427)) (lf 9445602264933595545776) (lf 12913153249393756454942) (lf 3416479))) (node (node (node (lf 647215) (lf 3162439) (lf 647215) (lf 647215)) (node (lf 35737416605737) (lf 131956428636256) (lf 35737416605737) (lf 35737416605737)) (lf 1053962173398221003) (lf 9224444023324234498218)) (node (node (lf 84628054252196339615170568) (lf 3359103) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558581) (lf 14698569923) (lf 132507192074449)) (node (node (lf 53330676293657) (lf 819207) (lf 53330676293657) (lf 53330676293657)) (lf 1135012671898615964) (lf 12765570287955624935450) (lf 69826438225983)) (node (node (lf 128105521160359) (lf 128654135607336) (lf 128105521160359) (lf 128105521160359)) (lf 15235375299) (lf 53332690051161) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3277089) (lf 1335443) (lf 1335443)) (node (lf 128654538801323) (lf 119858981978166) (lf 128654538801323) (lf 128654538801323)) (lf 1468213065706651654) (lf 1859779)) (node (node (lf 1712273) (lf 3342685) (lf 1712273) (lf 1712273)) (lf 12282405043) (lf 1695823) (lf 139104127639757)) (node (node (lf 10404368998033204142098) (lf 12214255621) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974313) (lf 14967054487) (lf 991285)) (node (node (lf 15235113123) (lf 12885426193) (lf 15235113123) (lf 15235113123)) (lf 140200551833775) (lf 68725987057749) (lf 141304358969569))) (node (node (node (lf 581639) (lf 3211569) (lf 581639) (lf 581639)) (node (lf 12685025453) (lf 138551351017536) (lf 12685025453) (lf 12685025453)) (lf 12101460473106039078920) (lf 130857454813382)) (node (node (lf 117110136283283) (lf 3391851) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571364) (lf 14966972619) (lf 69826438324271)) (node (node (lf 12684894365) (lf 16107044869) (lf 12684894365) (lf 12684894365)) (lf 136902151184537) (lf 66526963769369) (lf 140754200232120)) (node (node (lf 25841275035683) (lf 16643981329) (lf 25841275035683) (lf 25841275035683)) (lf 106115691421881) (lf 139103053717709) (lf 9482770506746634698944))) (node (node (node (lf 368645) (lf 3350935) (lf 368645) (lf 368645)) (node (lf 16040468655) (lf 136353669906516) (lf 16040468655) (lf 16040468655)) (lf 12175328513094859710530) (lf 61030211084363)) (node (node (lf 12282175639) (lf 3408249) (lf 12282175639) (lf 12282175639)) (lf 105015777091735) (lf 132506252353737) (lf 17114718383)) (node (node (lf 14966595743) (lf 12214255623) (lf 14966595743) (lf 14966595743)) (lf 4362575901) (lf 136903762026649) (lf 139105067180221)) (node (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (lf 9445602263833815416992) (lf 17114603743) (lf 3547567))) (node (node (node (lf 1695889) (lf 3342663) (lf 1695889) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 15704342628) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6241755211) (lf 9224444022773874507946)) (node (node (lf 101715094462613) (lf 3473791) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558553) (lf 12544200349672429617172) (lf 9445818464107210014928)) (node (node (lf 123708011454623) (lf 16107044871) (lf 123708011454623) (lf 123708011454623)) (lf 4362592303) (lf 138003676373211) (lf 1720444884026638398)) (node (node (lf 6789194545579406164104) (lf 139649252048936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530236715075) (lf 12986944728738600452128) (lf 3277077)))) (node (node (node (node (lf 1089541) (lf 3260711) (lf 1089541) (lf 1089541)) (node (lf 4094009387) (lf 131953610063926) (lf 4094009387) (lf 4094009387)) (lf 13893181639) (lf 7315693605)) (node (node (lf 12013707411) (lf 3408225) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 7449747535) (lf 1135039063399416012)) (node (node (lf 119857371906203) (lf 13422362629) (lf 119857371906203) (lf 119857371906203)) (lf 106115288719513) (lf 122060287918278) (lf 827477)) (node (node (lf 55528357437477) (lf 14227767313) (lf 55528357437477) (lf 55528357437477)) (lf 1144019871287656606) (lf 123709890978005) (lf 141304224751857))) (node (node (node (lf 1630343) (lf 3424565) (lf 1630343) (lf 1630343)) (node (lf 15906349229) (lf 123158724870216) (lf 15906349229) (lf 15906349229)) (lf 119311039013061) (lf 130857051930790)) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 16040845519) (lf 132507192090799)) (node (node (lf 14832607389) (lf 16912449541) (lf 14832607389) (lf 14832607389)) (lf 9150449853405433495704) (lf 16711885013) (lf 16980599003)) (node (node (lf 10846928735012479320070) (lf 17046683665) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 106115691389089) (lf 1826911) (lf 3187075))) (node (node (node (lf 1679505) (lf 3473729) (lf 1679505) (lf 1679505)) (node (lf 12819226791) (lf 14630551642) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 1630363545496281130)) (node (node (lf 6715326495144419672198) (lf 3506553) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 100617327796375) (lf 8855446076609772716176) (lf 1657386792662171728)) (node (node (lf 12819095703) (lf 13422362631) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 9150593986187708924056) (lf 141304224522429)) (node (node (lf 10920724715757726105608) (lf 98967321215016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1450199766641705027) (lf 17114587355) (lf 3178765))) (node (node (node (lf 1433759) (lf 3457353) (lf 1433759) (lf 1433759)) (node (lf 106114751783081) (lf 17046683748) (lf 106114751783081) (lf 106114751783081)) (lf 100344827939109294114947140) (lf 62129722712141)) (node (node (lf 101715631349909) (lf 1105925) (lf 101715631349909) (lf 101715631349909)) (lf 66524279136281) (lf 121510599237829) (lf 9445818464106941382832)) (node (node (lf 8265006124671624773776) (lf 16912449543) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211743) (lf 8191345281055680184474) (lf 141304358887647)) (node (node (lf 8560118009301034123400) (lf 116560312827956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926090784102505085681668) (lf 123710025179345) (lf 3326231))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7181000739) (lf 131953475846196) (lf 7181000739) (lf 7181000739)) (lf 7822338331541218279556) (lf 9445746397716005191888)) (node (node (lf 139273) (lf 3391821) (lf 139273) (lf 139273)) (node (lf 132504104607917) (lf 136355548954736) (lf 132504104607917) (lf 132504104607917)) (lf 14027432133) (lf 68727060930661)) (node (node (lf 7969822190145161560200) (lf 1187973) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 8117540287063797563540) (lf 1859795)) (node (node (lf 11476967587) (lf 10201735192) (lf 11476967587) (lf 11476967587)) (lf 8523341855) (lf 1810525) (lf 1153061708313116862))) (node (node (node (lf 1122437) (lf 3506473) (lf 1122437) (lf 1122437)) (node (lf 7315365933) (lf 116561118134336) (lf 7315365933) (lf 7315365933)) (lf 1630403) (lf 15638225063)) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740197) (lf 7449862223) (lf 1957999)) (node (node (lf 4093878293) (lf 14630821978) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 1777753) (lf 206716306915384)) (node (node (lf 99517413499043) (lf 15033573472) (lf 99517413499043) (lf 99517413499043)) (lf 35738221944865) (lf 139103053766861) (lf 141304224555201))) (node (node (node (lf 6198790635083801870468) (lf 3473719) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449485359) (lf 138551887888456) (lf 7449485359) (lf 7449485359)) (lf 8560262138234951729288) (lf 16712016041)) (node (node (lf 30238247673875) (lf 3482023) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835849238) (lf 53331750395977) (lf 140203907735727)) (node (node (lf 2080595991) (lf 1187975) (lf 2080595991) (lf 2080595991)) (lf 172627486801962) (lf 14564270233) (lf 2072701)) (node (node (lf 11745435815) (lf 105563317338136) (lf 11745435815) (lf 11745435815)) (lf 141300197728433) (lf 69825498701855) (lf 3285391))) (node (node (node (lf 253969) (lf 3424579) (lf 253969) (lf 253969)) (node (lf 35737416622121) (lf 139652607492186) (lf 35737416622121) (lf 35737416622121)) (lf 129207314768067) (lf 138004616011947)) (node (node (lf 48932092846103) (lf 3391869) (lf 48932092846103) (lf 48932092846103)) (lf 855785096552431766) (lf 1794259) (lf 1657386792527724592)) (node (node (lf 53330676293663) (lf 14630838362) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971885) (lf 52232909840411) (lf 1139548160517701820)) (node (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 13624729795) (lf 17114587295) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 129204227498147) (lf 105565330604086) (lf 129204227498147) (lf 129204227498147)) (lf 954875284611965060) (lf 9445746397715736690848)) (node (node (lf 1187977) (lf 3391829) (lf 1187977) (lf 1187977)) (node (lf 8855301943827497320592) (lf 139654620758136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906480325) (lf 139104396091627)) (node (node (lf 6107144219) (lf 11275378728) (lf 6107144219) (lf 6107144219)) (lf 66524816023577) (lf 990910679573102740) (lf 1024121)) (node (node (lf 12013854883) (lf 12080783412) (lf 12013854883) (lf 12013854883)) (lf 140200686117047) (lf 53332555816989) (lf 141304359002337))) (node (node (node (lf 73735) (lf 3457325) (lf 73735) (lf 73735)) (node (lf 12684992683) (lf 128655746220096) (lf 12684992683) (lf 12684992683)) (lf 12101424440460528091144) (lf 16040878247)) (node (node (lf 83418980840616371454885892) (lf 3506533) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103916265447573) (lf 14966989007) (lf 69826572574799)) (node (node (lf 12684861595) (lf 1089636) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 66526426865689) (lf 136904835801273)) (node (node (lf 810742502000967812) (lf 15704662122) (lf 810742502000967812) (lf 810742502000967812)) (lf 11806208975238779502624) (lf 123709890928797) (lf 141303419248833))) (node (node (node (lf 368657) (lf 3522875) (lf 368657) (lf 368657)) (node (lf 91277957943850287122169894) (lf 14227898452) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 58829979639883) (lf 136904835670185)) (node (node (lf 100615582834835) (lf 3342709) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579666835849238) (lf 123709085556937) (lf 140203773485263)) (node (node (lf 10805829787) (lf 11275395112) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 123709622493337) (lf 141304224768221)) (node (node (lf 12282290339) (lf 123155503644696) (lf 12282290339) (lf 12282290339)) (lf 9445602264933595545760) (lf 15101321435) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 3211591) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62125695672361) (lf 136354475212896) (lf 62125695672361) (lf 62125695672361)) (lf 1053962173398212802) (lf 8781713157805590528170)) (node (node (lf 84628054252200188107210760) (lf 3383707) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772813353) (lf 14698569875) (lf 141303419347177)) (node (node (lf 87046201075363972919820304) (lf 1106020) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1135011022027194524) (lf 1558297154224209946) (lf 210015244632158)) (node (node (lf 128104447402121) (lf 131952670539816) (lf 128104447402121) (lf 128104447402121)) (lf 8338874188302428700867) (lf 53332690051105) (lf 3293455)))) (node (node (node (node (lf 1597587) (lf 3522851) (lf 1597587) (lf 1597587)) (node (lf 128654404575394) (lf 123157516910646) (lf 128654404575394) (lf 128654404575394)) (lf 1468216364241534982) (lf 1859747)) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (lf 12148170915) (lf 5436465227) (lf 139104127639725)) (node (node (lf 120407194820755) (lf 12214902838) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974297) (lf 14564253847) (lf 1024101)) (node (node (lf 8338730055520019054755) (lf 12886089792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551833759) (lf 53332555767837) (lf 141304358969537))) (node (node (node (lf 1122439) (lf 3260721) (lf 1122439) (lf 1122439)) (node (lf 15906250925) (lf 139650862661696) (lf 15906250925) (lf 15906250925)) (lf 114912455614661) (lf 130857454813350)) (node (node (lf 99516339658901) (lf 3441003) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163571348) (lf 16040714443) (lf 16175194347)) (node (node (lf 14832378013) (lf 16107217008) (lf 14832378013) (lf 14832378013)) (lf 136901614182553) (lf 66526426767385) (lf 136904768684216)) (node (node (lf 30239321546787) (lf 16644186232) (lf 30239321546787) (lf 30239321546787)) (lf 106115691421857) (lf 139103053717661) (lf 9482770504547611443392))) (node (node (node (lf 9887797121271134814212) (lf 3375425) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11745452199) (lf 138552693194836) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 61030211084331)) (node (node (lf 10671546515) (lf 3424633) (lf 10671546515) (lf 10671546515)) (lf 101717107859607) (lf 8265082710607389065360) (lf 9372026984762365821102)) (node (node (lf 10671579287) (lf 12214919222) (lf 10671579287) (lf 10671579287)) (lf 8389140541) (lf 136904298930377) (lf 139105067049149)) (node (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (lf 1597507) (lf 15101321375) (lf 3383707))) (node (node (node (lf 1302663) (lf 3375433) (lf 1302663) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 16107044964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7315497035) (lf 1941613)) (node (node (lf 119307280507029) (lf 3506559) (lf 119307280507029) (lf 119307280507029)) (lf 66524816023607) (lf 119311307530437) (lf 9445818464107210014896)) (node (node (lf 106113677893785) (lf 16107233392) (lf 106113677893785) (lf 106113677893785)) (lf 4362592287) (lf 121510733439179) (lf 1720444884026638398)) (node (node (lf 8560118009301034123428) (lf 100067638165556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 12986944728738332016672) (lf 3211543)))) (node (node (node (node (lf 73733) (lf 3375401) (lf 73733) (lf 73733)) (node (lf 3288703013) (lf 136351656640566) (lf 3288703013) (lf 3288703013)) (lf 13893181639) (lf 59930162274341)) (node (node (lf 10403111059) (lf 3440993) (lf 10403111059) (lf 10403111059)) (lf 819754100241744018) (lf 5302214727) (lf 1135039063399415980)) (node (node (lf 119857237680274) (lf 13422862408) (lf 119857237680274) (lf 119857237680274)) (lf 136902151184567) (lf 122060287918230) (lf 827445)) (node (node (lf 55528894308389) (lf 14228267092) (lf 55528894308389) (lf 55528894308389)) (lf 1144019871287591070) (lf 139103322218715) (lf 141304224751841))) (node (node (node (lf 40134926082057) (lf 3473717) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486564) (lf 13422592072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035269) (lf 16712081641)) (node (node (lf 6641530511650192507012) (lf 3375473) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499191) (lf 1712209) (lf 17114734831)) (node (node (lf 8117414157133615939732) (lf 16912523388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9150449853405299277976) (lf 14564368537) (lf 17114816747)) (node (node (lf 96218610196643) (lf 17046839422) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744825) (lf 53332690034767) (lf 3219847))) (node (node (node (lf 1417373) (lf 3506497) (lf 1417373) (lf 1417373)) (node (lf 16040452263) (lf 128657491050586) (lf 16040452263) (lf 16040452263)) (lf 129206375243971) (lf 1630362445917274154)) (node (node (lf 1253401) (lf 3539321) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 1745107) (lf 1657386792662171696)) (node (node (lf 14966579351) (lf 13422878792) (lf 14966579351) (lf 14966579351)) (lf 106115557138589) (lf 1794139) (lf 139104127525053)) (node (node (lf 10920724719606218145800) (lf 100066832859176) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13356277955) (lf 14967070879) (lf 3195149))) (node (node (node (lf 1695903) (lf 3490121) (lf 1695903) (lf 1695903)) (node (lf 132503030849705) (lf 131957099724906) (lf 132503030849705) (lf 132503030849705)) (lf 14027432139) (lf 62129722712109)) (node (node (lf 119307817394325) (lf 1089543) (lf 119307817394325) (lf 119307817394325)) (lf 35737953542185) (lf 121510599237781) (lf 9445818463007429755056)) (node (node (lf 8265006124671624741008) (lf 16912539772) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823350956087) (lf 9224371956933029675162) (lf 141304358756543)) (node (node (lf 8560118009301034107016) (lf 119858847760436) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926681115943859833552900) (lf 141302345490649) (lf 3375385))))))
set_option maxRecDepth 524288 in
private def p2179241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24443e6883b04f12bb64248aed121921263238849125205b448c83330e661cdc3d08b138a7a24f4588c71912412c3e3cf8832961b14f439b4b078a8623f400e829515ba0c6417181d1039e2c1a585c53d0e692afe55f88ec96130c840e4864705ca1f1c2138a9e960f0e7c55185d70a3d2c162a187950baa183c291860b095a108424487310c7e1362581c5bd0ee52bb6011801f10821f5c5764b0186521cca57fc4df0a412bf62a2873095f71cf42bf4af98b821dca57bc5bd0a3d2bd614a831305c52bce26f853915e3175428f4aef8fae21041644aed903e0772575c5df0a492ba614483d495cf1a9c31b4adb89c216742bf4ad78bba1e12569c36300c921c614a831505c9000e001890d102a24e4323887095a3248449e853d10e71e8439a4871925a1c7c488886d0a7a1c74490486d865a1cda424c5430e6e1cc4196879f122220ce38d893c905b234c40ec8ef11d92056388892c9027236446147fb8bba14923e3c8fd003a0a7414d801a89871e8418f873289331ccc39883290a7a24443908920882b240c47e831f05ce0e341c58082868b0c4c17240558f221d82001c0e501c6051c061800111f6015406587fb0f8e2074439800284f3008c01082a30e421c6c1a88921127a246429e82098f4206f618f873480db248448e8005884212a2001c1b3004a008c00f8005000623ec0de834500da090c48e841703c210c40b7c82b104d015610481b301ca038c0a380c3058a06e420a881512722b5448e826502c601540298901004a007c002800111f6126403787e90fd61fb43de87bf0f86204c419880d10e2045420b843110ee21e443d87d70f9a1f3c42488ed111e227c1a383a7123205bc13c84c3099620b443f4499893221dc3eb884911da0d1c1328163069e0e9c48c886d07aa222e194887f92221c7c496486d8f2e1eac4a089350d5e1dc240ac0c3028e038c07281b303720d1448e88151202009400f800511f601bc3f687c310e21c9c20b88dd106f10c4415c7d310fd205607280e3093221f43e888db0e4d08261048147049206cc07280e301861052405c3290f561cca2f7c4210c71105648080250046007c00288fb03c2209c3e9887f068a247424c843100de105c3f688d110e10d162108ad5095217bc49c4209828e08241248003000223ec06587fb0f8e20740de420980a6051c00082490686202c08a83450366039407180c31202009400f800511f6082449c87151222105403787ed0f8621c4393841711b61f4443e8431123a108425485ef8e262482254c4df0a76148220ac2490366039407180c3082a24c4309872711a6236c3eb87d111da21f424c891d084217bc31e87730d92250220ac1b301ca038c0618adb0f7a21b4227826502c6001447d872711a6236c3eb87d1111623b443e8499123a105421085ef0ee6250440a84a910562b4c48c482b897e20ac49484c5126a1e6432086bf0df920ae3cd85410baa183a40ac6a70d5618ec32089348bdf16f42df85230a8224a2104c26506860d140b1805500a6240401280230042007c00288fb15aa2474104806f0fd21fb43de87c3102620cc4388417086221dc43c887b0fae1f343e788ed1076223c44f82a312222b8c48c816f04f2132c41684c3804a00842de85ef110613d4490420984ca058c02a80531202008c0108003093221dc43c887b0fae1f343e788ed1076227c151891109862b8c104891910561ef4409816f098216fc4164499804a007c24c44c384ca058c0298901004a007c5718919098620dc3e3881502de13042df843510ee21ec3eb87cf11da227c416c3290be21dcc2c68941127a1e5c407c36107a9130e02a8901004a007c13c84c3086a21dc3eb88ed092a099448188fd00aa240448c827906521aac55589410f2e0f4c1c983910105202e12480551202000c47d880b101a203c3de87bf0f8e1fac3fb882d00de082456b891115b62b42572c72712712b7614a831905c92b6e41988130366039407180c3004a007c56e891d15b624e439388db0fa221f424c4adb95b62b8e0b68273125224d4570c54315bf18fc3d4873095b701540298901004a007c0b78279098a10d443b887b0fae1f3c47688c315b52b76419881308422b5449c872711a6235c3eb87cf11da230c56d827315a624d435386410c752b6e02a8053120224640b78279098a1aac36e8aab0cee19ec4a0893d0e721e4456cc3610ec52b5e0d980e501c6030c01280230042007c151883b0f9a21e438a893915aa247424cc431093210d256ac4210c8a151431c87070a412b4e0b68929155615044a085d50a452b4600088fb01952b3e09e85bb090612443394acd8f2a156439a4abd89062af2441c4df0a7a147a434c88311c221a2562c4bb15892b2e33c865c9593070c3238638958f1adc33a48b391de22ca562c26101052b0e3c987809583185c00d4abf91de207a55ec4850ec12aee362878d0f012ae6309870c956f169c0324ab58fd61f7e02b87bf0fbd2ace0e382628f771eec0034ab1800e015c3dd88e10fb92abe4778840955b1a5c34a8064953f1c2454f4aab87061dc2554c4210a392a9e3f5806e954b0f941f0866a954713a4275801a954303542904a9f839218e254ec0bb0a152a6e5078a99861a277a54bc0bd017601944c3899305ea265a54ac7110e26293a549c029013604b408c807100c9) (ReplayFast.packedGroup 6 0x246429382c30c961fae488827906a220f45a583ac8c9723f400e8add160a09740e7839f1546058428f42c396522d0c49e8b0506ae24441d6827915ca2162160c003122a192c48c82c305820b143f58821102b205449c449d893a1dba410c919004a008c010801f104203c440287d1104a21f424c8aef03ba247448684350666193439a89350a86132c49448219232008c01085271092244458e88210f9a20ec1a082a2963b149c011801f0e6a0ccc58e4aef8046007c3278b1c90930ca439a47eb8fd624e4387893d0f222122572c8e910751fae3cb88488587000c0a380c30042007c5928aef05862d4c07887ff100a201c3eb87d10fa623b443e88dd0fd625045728025003e2b5448e849916d210c449484110baa150c2914b69804a007c5b3c63f086a132c49a47eb8fd62b925b2c5cf0a3d1fae56a87eb12392d8e39089108fd7009400f87eb0ee624a42de85430a462d86208843096a72d84293888b91161cd25a3c32916152cb62938b2d0a4e137c5798521125210845a34aef964a000c5a98aef05f20bf44868b17127122ae47488aa96a72c94061852701ce2d4c5b0cb4512712d7e34d806496bb137c5984b538046007c39a8333121a07741648b3f955e207a592c003028e030c010801f167e0b0c59280f10ffe1f5c4768b5312522d7c3f5c0531202000447d87730ee217142e0824b0fd52d4e3d387ad16b92cfe00180c3167e2d4c5afc9410f221e5c5aec93d0e1e24e25acc8a5100d2d4e57782f905e20bf4486891112721e8449e8b11004a007c29e84df110621b429085bd0c9e10445a8c773123a20de41b88f695df008400f80f115de1ffa59fc0c3164b14bc49084df165624742938b308a5f14bc2958b24966310842904b2b8a6614dc592c9290f5a24e2325c9150006030c5928b2b06e624545a8864a965b2484295852d125224742ea8b528c97149c17a8b2d12822cfc3258939124214b4398864512392c4e32287308c972cfc49c85270046007c5798731125214cc48e864b0c9e24d448681dd04e6209458983b0965b0bd41d18b5912722cb45984b598a4e0bd45aacb59124214b45aa891c96b7192c3984b5596ae2d525acc8830b7a1dcc5abc8f30f9e21141644b51922a0bd45a2893916a22cc6598893c96ab1dcc2de8b538842148a5a8c79f169f24a4036c5330a5601b259ec4050a092cc61ab82c9075a2104477885696572c94293891505ea000c06182c516562cc45a28939167a2504597cb4f11061cd439885bd16422cba5a7c9210a5a2b5448e4b478a66247259ecad5123a14cc2968b3c95ab06cc56a4b378f9e235a598cb37127a2d0c4a08b4512722d1c59b893d122a0bd45984b458a5e14dc0364b438a4e1dfc59f851f1272137c3ca89210a5624a259bc3a31652205449c879f125214ac490888302c20e72595c52705ea2d0c5958941168a24f459b84df16212d3646b8b4b91b2216a59bcb370a3e2d2642b85bd16412d160d9852705ea0e8c59689390e621cd459787d711da1dcc2de888312422b54296891c965f207c5974b2d8a4e037c481852f0a6a14dc4908929123a137c2d685050a12137c254851f086e175c308813302f12cae29382f50046008459f8939165624f41ab83ad10b2216c3e687cf1076208c15189110e621cd4596832d12192d0e17a8b451282205449c8b43127a2cdc5a3c8570fae23b43b985bd11062c425a1c1b30f3e2d0a5a2c1b3167e24e43ca8b43925214cc56a891c9683193c4364b3f8a5e14d459ec92115e624a2594c78f0f1624a429a8938964b245417a80030042007c07887ff0fae21045928b29122a0dc41644b2986e2200c3e7885b028e2ca449e8b3186e22cda253c773094e1dc2594c8070fa6237440187cf10b620043e6888f0ffe1f5c476802500422ca439389391662150c29e8929124213d41d685870b120d3c59ac9250e7a1d92592c8070fa6237440187cf10b61ffc3eb88ed1082051c59a8b25127a200c3e7885b06ae2ce61b983ac964b2c945958941164f0dfc1644b25964a25041bf87710762091c5934b35828e0b1459a8b3912792cee381851e9673200c3e7885b166f0d5c1d64b35900e1f4c46e88030f9e216c3ff87d711da014c480800111f62ca459589410e4e24e4598854312520ec43b987710486129c599c5c10fd701bc08a87eb11c62032598c8050fa2209439a8731165f2cb4486832d10fd2cb6011801f03c209cc31f89349657240c47e87390f061e142f385e50daa020a594c3b104862c9c5928940964f014c480800111f61dcc3b884a700de1fac3df880d022a1704494879f15c92c963c58ae482df05bc21a445788ae0fba591c82d0ee52c863eb88ed0ee52c7e1b08313079d2c760ee890c96271f4442e4b05852a0c641714ad18fa22092001c1630186000c1b8881512722c1448c8b1312820e0c48a831f15ea244438d872115a12c4e3cb8b1310fd2c6e201850496270ca41e7873506c22c4a58cc797162f191c58ac3330e652c160b180c3120605b44948379160a2502583c31b05cd2bb635f878291cf16d43b04849870625020ecc8e911cd000e00180e30186205449c8849121a2bb4164891503b2246443f890311fa007456e8af503a2073c1c68aa3010610a4290853d15c7248438e892c83b3058c4818023003e0e8c0b68ae3125207645828b071042)) (q (ReplayFast.packedGroup 6 0x24f4492873d01cd04561758734803b00742a1853d0a8a24a4490891d022a0d6448c4115804a00843d087ab02290d6617a830b0f8e245208ac93d126a165441d401d804a008400e89190f5a1e843cb87ab125224f44a08935022a24842ca84f5111e1f3444e85f30b7a17043e1411585d6009400f84df110614842de87370822191448e84cb086217dc3f5887a803b240c47e801d05ea0c041858915122224345828add038a070455185210a3e12e40b080828003014c00080c3004a008400f8359022a150c29e85451252248448e83a506e2126448c816d085a03c420a894089331264012802109ea161c2ca8589127a249439e876506c22d8a216c37106fe2c9448a43a58a8a247429e89210a8624a41d28919004a008421684f50933223c3e6849910f22da2216c0230042161c2ca8589127a249439e8765069e0d8448882a3107a0d243e7884c822b0d6408a888b1231105640087cd111e13d42ca8589127a249439c8ad6822b030c0298359022a2b8a1d2c0250042007c0b680f11002200c3e687cf111e216c27a83ad0b0e16542c4834f166a24f208ac0230042007c26f88830a4216f439a842d0fa2201441f80f102da24a45798941082a0e941bf82a3022910b639884df0a421044012801f104a21f4218891d15aa2bba20ac411004a007c5898b50822b045448a435980a6030c0128021003e0d6420a85430a7a15144948921123a10b448c87a10f2e1eac49e89410a5e24d2216c0250042007c0b680f110021f3444784f50b2a24f43c58379128110561ac805301861f5c48c87a1127a2c443d589350f2e25043d0893d0f5a24a448188fd004a007c26f88830a4216f420884b916ba2474265842d10f61f3c44f85f10b1a24942ef8083070624540e884148faf014c06180250042007c3eb89410f2a1e2c494893d02da03c440088030f9a1f3c447889f1066220c490859509e920ce2de85dd0be6163449247d786f20d6602980c3004a008400f835912321eb43d087970f5624a449e8941126a1f5c29e854512422474297c595099613d444787cd10f2227421685f1082216f42e0852f0a491f5e0128021003e1f5c48e84cb106624842ca84f5111e1f3443c889d085a17c420885bd0a4520ce2658025003e137c44185210b7a10442168b2110ed20363a1870c8faf0014588435980a6030c0128021003e0d642a1853d0a8a24a4490891d02da03c44008803100a1f343e787d1111e227c43e84f50b2a162449e89250f3a139c49a84cb0bee10b42de84110a490d6602980250042007c3eb89410f2a1e2c3c98929127a24d40b680f1100620143e787d110b621f41d883ad04e60d6448689111682247426584348faf014c06187d71242203448e8837106521fe13981e0906f0094010801f02da03c440088030f9a1f3c447889f09ea16542c4893d124a1e7427389350a3e132c2de85f6901b2034419c9290f3e1c6449e482986321cda406c0250042007c0b680f110021f3444784f50b1224942738b308faf014c06184df110614842de841108422474012801f106e1dca08ac3191221039e1b0876480a7014c08a893880db1f54414405380a624640618b530f5a2d3a029c0e701ca030c029891500da2cb44a083790a4e1cd4190890d0a4e1cc4011801f0c7e1f5a3fbc8d9104501b60298915018601b23e1c52f0a3d01b63e1891100da1fda403c16104ba0e7a3e1c52711fa007456e83190e6e18b40e78aa30a41014e3e183730186014c073852701862cbc2938b548f87039c07280c306e61f0c43f47f7961e24a23e1c023003e1f0c486806d12521ea43ebc93504e60ec442d87cf104607823e1c5270f7f191c436452f89ce2492161c69916bd0b060e4863684f31794001c6d30f01000613c80010582000c06182c28613108431a42c385860c44184890d12220d060e488708587008400f80f1100e1f4c46e872684f3000408ac0c3168900061608003018624e413c837106822c144888001022a0c143e34147903a226a08ac0230042007c07882a315ca2002000c0c3058224e413c852700021cd418f891906f2014e596894080030004029814711f60b0415f80cb0fee1efc4068279018624e41b88b05122204542af852f12320de44a08b29106509e649c8053028e000447d82c1057e032c3fb87bf101a04543fc87c30fda000c061802500420b0c13c82eb0fae224448c87350a8614f449489210b1213d444787cd113a2c744a0838f164b2c145b14b1d8b8217ca584c25d01052246175802500420c041858911121a192c39985430a7a151432689291242247449a8589107713d426588910bf21fae3e7889e8faf09e448088fb0fd61eb43d087970f5624a449e8941126a17042c685f311361f5c47687750d5e1ac403747eb92320c2c3e3cb09121909e60128021003e03c440088030f9a1f3c41d888f10b6227c13c891115ba2c1412e87c70c96150c29e89291242162427a47c78f8e0e3c3d687a1128224a449e85c10b1a17ca3e3c919075a0d5c49e878b0f3e25041cf892902c2170444185f30b122482161c93900a6051c00088fb05820afc06587f70f7e203408a855f0006030c29380e705860c7c39a852f863e1eb43cb8b2b0a5e247449084a90832220c25c87c70bd20e3417142c38a4e24e448c82c30c961faa410c63f0e61192e18c87348587) (ReplayFast.packedGroup 6 0x1c7c5274beb89be14f42844be982ba1492470c12f0b051fa647087e897cf0f842354be5805204e41614415925e10545014be3805200b42864be18f42203c4c74bdf8f162f2a5d8c2730dcd22b646c88ac971703a45d885a31715200e46c880297bb1e5c39a4bdb8f5620825ecc719137521ee46c887a978314ec5e048ef816a0ada476c07100b221860518118908b005c21380dd0a49180e14a870c876b1a9c36e40e993562cb44d580e9169d0a8e3c686bf179503a65d885ad134e180c1528bd901d226fc5e586bf0e622f2c39a87390f0a26cc35383710e7226ac02d805d0c8a1b244cd89af0d42132c33c8763069e0ed44cb82a30dba20f65e2885c81d32f645d885ad134e26ac30189a30b8203a439d8731135e20844d986790d5219144cd84cb0dba22fc47788ed0edd03a65d885ad134e2f6430182a50b0e03a441089b281d3268c2e080e9132e1cd4175831f13260e0c3b988f311b2211416588238186220a074c9a30b8226ac5ed834f01d2264c1bf849d11da23bc42b873505470bac1d683ab02da09cc4c38337131503a63258735131e0bac1918321130e262c0b68273033e0ecc42d886111b2218c411883d114e078415180e90be52f6e4d185c10ec619dc1bc87350e620bac32286471336262c1398b55117e231447788c711da217424e83b1132605b45d6898697b32ec42d689a71356180c1528059120e01743a787590f161e743d089bf1366265c26f888317b214745c984270812142c04c80f5177a0c6405f4bd989be0de428e87371346170403a805d0ee623d446388c51726109c31486250c8e266c234866b131626bc139867916a92f5e5df898e97ab025404986770d021be435b89ae97a72cdc3934bd18a6e1c9a5e7c6a917762e0a5e5c7390f012f1646388c491f7137c28e4603854a2f142f5860311f62f2c4db4bcd86f21dc2407c09301220ca440747ed8fda01ba5e5c70f0e2626ec2d6899e978b016402e8bc50b712f260a385f2978f2e241654bc58a7a2e9e5d389b6978705b42f988a587d61c9a41bc791106d228e45288a29783137c5544bbf8122023c197855517690e3e3cb809301220e3c18f83d2977b01c44a380f5013203725ddc6dd177323b447788be976f1c3c4dd4bb58176041a5d9c70f136d2ea62138520854b0a945d48bb193761c5c4d54baf8e6e0c7c3da4bad8122023c06a8bab864604125d4cb8b00ea01c42d185ad0bd12e7e26585310be10a965cf89b300b201742ea85dd0b761ce45c589a709be161c5d389b70f1614f439a89ab0e3e263c19687c71092262c4c3899702da09cc5c9899b054a132c29987630bf219dc3e9c7d311452e9e38889aa974b02d415d4ba381aa20525cfc9ab173e2d3a19dc33b01760cf25d0c6250e192e7e02c805d0baa17742dd8b9d8f1a2e2c5cdc53d10410a9602e8907054a0abc386850b07ca10225ccc5490f8d2e5e04a80930f3a2e5631f86fc972702540478b91884219142a28448971f151439b4b8d82da17ca5c5c8d7133d2d5e1bf8b5709392e264798ac191b2211246bc71d13551fae1bc87728fa72d543e988c887db251c483861515810fae3f588d6832b09cc0ef41938e7e01d4039805b0f021d841f68213032606541f5866a87db01d402e86710cda15cc1f68468970f09cc36f4b858126023c1908ae297071aa43b74b8189de04625bfc5a30af52df6196873296f71c5c4dd4b798e022dde0e7863c96eb073c31c4b738e7a167c3b24b7182da04525b7c6a10ecd2db639e89a316d70de457c4b698e721e343b14b678e721e343b04b658e721d823eac7d510c12d8e18c829505692d7e323898a96bb132c36e4b5589961b9a5a9c3110e4d2d461b982ca965f2cbc5a7c711136d2d2e3d18768968b161c1f8850c968719dc3b34b3585d61c9a597c53d165b1c744cf4b2b8c7e1e743994841908223bc3ff48139026200a594c71f131d1f3e16488450f9e23cc3b84b2582d62ad655a806e86fb059c1be83b0963b0d441d64b1186e60b223eec7dd00ad2b560e48ad4961f150c4db47bd8a72267a3ddc7bd0f750fae38683eb156e15dc3b04aff8406081c2b58569021e044c228844d15611dd61bc877495e70f84240840c95df13842bf48e78f4a2ba4569869911cd2ba63b287630b6e0b0a572c0a101b92b8e0e481fc95a70d945694ad78d86073431b4ad586360b8255bcabd08d12a8e3c0878507262b123e8c4290fa1101e2468406923b006421386350c721b0c0e949158a8629a2486c48d081923f636186fc91f7024404a89a70a86183a448c88b0d361a6441d8065111f0d943b2488b8ec21d8c1b1883a90fb14f452c483f8e721cf454785c114c520ee2d48ab6906f0e3c39c878490670d8415b48258d7e18d240ac53f15fd201609b849116bd200614181fe8fe3231c43e47d7883a148a3e8c6c10c691f360d9863c8f97073c17247c7865e1cd23e1c6130c6914be0d982e489eb152439b449d86fe1dca24dc163020910561b483670829126624d849c885b0c9457444158d3201921d2c3830ee50006000881486b301bc3e587f0822b132c2fb40e389ce2d92029c297003b185c386400180a6030c00080e3003a0d6448c811512220c1458b890c822b0bac3998359123204542a2891d0a7a24842a18929004a008400f83a509ea223c3e6887916cd0e962c385950b12))) (q (q (ReplayFast.packedGroup 6 0x31f61bc8a2898f704f42dc4c798faa23e263bc27305fe0eaa63ac383059531ce1398b5498e312b426b426984d21b923fac387070a2ad23e2c7c50fe931be31f8732845306741a9826d040608a2636c3230e69044e0898ab098d715546314c69899610ca633c08d011217da632c73b18c216dc2da8aad15a61d8a4d1c9a30026003c008808298c70cd439a42298d0a08a2630c73b0ec21d941b28aac800f001c43a483f907e29ba62fc20d0ce131762f285e70025316e25784b908910fa662183e90a4131661b9835707551be626484c5156910f621e84410df1315e05e835f056d315662a89df0622271262ac2fd05f62702629ca1b0d022862628ca730b1a299a627c15502f5313612d825f032d312e0e6863c8d231a443354c49810212d4623c67511b2084a622c4b9096a0fba621c03d00721482620c16d0be930fe1bc8383141d303e3b983a5181d30f6542868114f930ee1d28a1d1706286a4c1c15b023125fe59789aa92af255c53f868114ed25ee03e85e892ef132c01f843292e712f42f4815f0c5214824b7c02b00520ae24b5c61b052e1c324b3c4e30c321c324b1c96312ce14c429b89ce92cf28f429a89c892c729bc4eb85331489257e30a8634811f0adc15e82970355012e047804a92b7256c4ef82f51381256e18582f31389255e33d868714e9254e534853513a1253e285813b0a09252e14c84e50e19251e06c82e292670f842018932923b005414c891c927f0a7c01c803b05cd24ee0308118926f00f401d863c926719ac46c86a4924f0bac197831913aa28740b68b38923b02d4487c2b9056e08e40d5490b8aa2241e322873691d30dcc17983aa91c7119c1f748d98cd608c433a48d182da0c2c1d948cf8bea231437348cd8c2a2472422c4e91089224639e8890803724dc00d48c79246233a45ec91b1199225e48b88c6912724fc45e48899256225a443c93b112522164a1888890cf24cc4434865923e2212431c91310cd21564858864909f24bc431484b921e2152041c927109d00de483884a804f009c01b404b804e012a023c027008d012601380488083021c0204043810e010a020c02f0081010e01780428027004c04140118022020a007c00f0105006e4bb801a919f258c00d48cd92b6006a463c957003522f64bf801a912f25ac00d489392f6006a444c9830035221e4b9801a910b257c00d486792a6006a432c94b0035218e4b7801a90ab253c00d484f92ce006a425c947003501e603c801a80ef01dc00d403d807a006a01dc03b003500de01b801a80f701ec00d40398072006a02bc85500ad001e42a80068ffb21543fe406f912e01ba3e4c8bd0f911f1645e87c48f8323443e047f991a21fe23f9c8d10fe51f6e46887da9063238c442481b91c6206a3f1c8d90fc51f9e47487e687bb23a41ee482f91d2224a40bc8e91095093e431824e8307218c0c1414d90c60532408c863109d2026431880888fb231c23e4229918e08a2391c8cf0e451fbe466872288fb222423e47e7910e11f21eec86507b91f8e43383dc849f20c41274229905e08a20c1c81703050536408814c80df1fbc03740578fce015a3f0c7e100ad1f263f18056800f1f2400347c58f8a001a3e0c7c1000d2476009891c8d270244349484580262112551c03d154522463d28890952f00a454b41938f16064a606c29b18192b5e30b8ad6958f184c5634277811609da13dc08b04f502be01080ae84eb022c13a41a180460682065c0310195105e01a841687fb00941fe44cd811a133255dc73915752b2630b8ac88083007c0204043803e010a5fbc73f1571203e3d0880e975b02545fb44078a922eb2016c02d080d2e163238b84921b00b44864ae580722b92205c02d0815012e01b804a89bb025426e44d7812a135a26dc09509b5136604a84d8817f00a405f40c180520302146c09305190a2e049828a8523024c148429381260a4a0bcc09102f105fe048817e808f00dc0234049806e01220bdc09102f52b1601e8ac481bb00e406e41d38076074a147c093051d06c601581b082fb02440be440d805a1032204c02d0811103e016840e835f00ac0d741ab805606aa0d6c02b035904ae048812a97cf12045f34af3805a2bca61cc16d06020eb2082c045020930de214863c986b2ee43b84c338dee12c437f4c3188ca184c365866a985f139c28e4c2d87be18e245cc8c7117122d60228106900b23a445a46938ec620143b246918d221a4c03247e98fd201ba615c5d50f090ffe219843507b20ffa125c24d04960b22614c5c70ee51f9602b88970fc9309e2c68a4a984b17dc462c8c5118e2282611c24504860b22610c67914a1307e5dc86de983b133c3044c1b8832147260cc5dd0f111a7e273870c8257053c095817a8d3b1a74031869e982f1d0c3364c1583920b82609c383069130465558771181f0de45074c0d839e0ba2605c06100be1a82604c4e10b461d945778c078af608f40978abd00c90e760ae816111050e6e1ce807d073530165dd8aaa96eb185c5ba4c038b6e16d40324c018b6216cc0324bff878a0ee41704bfd80c2018c1b54bfb8f261cc25fcc2b9056a04e40604bf78916135a5fac64d16f92e765fa8b9d0e721e4c35f82a3104218fc3c185e70a2618ec584c03b16112fd639c85e515752fce014802d0a152fc62a28b5a97df08d41b54bed8e42) (ReplayFast.packedGroup 6 0x50c0a287728293094c147402b83b22162014c92f001a002c0048d851852246c48b8373001a002c0048149003635c44898d63005200ac15c832f10aa0cb442582bb069e2fcc2938d771852246c6cd85430a8a248c495891f02da00fc26583ad10b6217c401887b114603c42798434829335f44a18d711226358c014802b05760024005800d122e30a448d837f05720cbc42a832d10960d3c5f985271aee241447f8d9b0a861514491892b123e05b401f8d0b10b6216442b88031582205c40e80ef01e20b240a48349094e1dcc06380ab03722cca6bec00d0012002c6cd8b9d1afa248a6bbcd711226358c175896e97e72fcc6bb44f389e617e26d5c79d104136a639c870c9b4f06e455a4cf584e633d210fc21f0755357e0808d5f0a3d369639d8ab8969b2d341d64b1d85da0dcc58e4da38d521dc26c5c4df0a0d35c6006800b0012362c6cd8d70908303b442082cc9b432abc44d4d9f83a618f21c4c6b30fd105261c482cb02921dca6cec38901920b2a6cbc5a31b0f13842864c2998523674004800b001a224c6cb800d001600246c388869b3b0024005800d1852224c6cb88630e42231c6cdc53d17e7137c5f94c29801a002c0048c290e36218a6c6c6470e6d30a6006800b001230a46c6445387b6114a6ccc7030f0130a66b18029005630a26cbcd63005200ac6cac361057530a619482b8870f0e1c6144aa38f222a8a092c3b1024a0eaa6c9c78f179536462a3851e9b1f0d4c1d5424b84d6092c36f4d8d8e1e221a6c5c715110d36263d387649b0f1c544314d858e22221a6c1c713110d358e006800b0012358c6c0c8870e2224ba6bfc6c50bca1e026bec719112535ee2a18d798f5a21226b1cd631aef248c38e892e9aeb00fc1fd885b10f610d26b9c0d302f935c639089229adf2f145aa4d6d8c1a1ca43044d6b84e623a26b4c107020605440be42d985b218f26b3c64f0e6d359625a85829ac71c2c29e8bf29ac334241d64d5f82aa05f26aec3670eca1da4382823b0569356e29c8d1e9ab302ec15b46a380c2017c3514d5786ce0da40324d55829e18226a9c77517722e1a69bc5ad0ec21d9411e8d3700ca122c3038611078635460aa81789a6f04d409c8d3687fb11cc1fe4c9f8c26327a6a7c31905c1052e01a87df029535362f286d30f11352e3cb8c6290cf055c06e44a58c2a185c433414b894a052c5534d4983920c840fd4c478e0a1c246234d47880a34126a2c011002600e2665c08d010e332a6a1c5c90edd350628986349a7f16f428e4d3d813202fa69cc5431a7134ee34386e69a731eb40de4d378f3e16b428786110c1612bc2438731087e136269ac23d06d534ce5f5850b0b5634c621c8d2f87be1022696c60b0c2212bc26c4d2b8f5a155e2ab8b129a3b31842d98d1c9a53175c2e98caa9a4f2f1436e4d25805e00cc4b6819f03b933e60468cf8870b0e14358c6b10ee1348e65e819f1351346e0998610854b346c0488095054a1842690c5ad1a3f137c2844d1d98c2328c1b18c009a37024404a860e99471cec6514d1998f21dca554c541155133661858cd8993314cc64c4d1784de1b9a68ac30b02da0ec2689c5051a230f84687c4810811343666e850c9a170de466a4d098faa229a683c16b025217ca682c4df0a761412681c53f0a11340627085a30a1133fe3098baa99fb18fc39b4cfb8c7e2c3267cc08b0dc91be604686f899a302a46684cf7866a156a679c03f19e52eae3228308920f03542a48baa8ab7156c4834cf589961b92679cca908660fcc20b4cf18e7a19ac3ac857a99df0de463bc35118ed3396672857a99d7163c6754ced86f230e61a88c3896870d3c5a14ceb821e15aa674c03f0861339e66e858299cb056c2c144798bee11e42f94ce383a218f2670c3f11951337e06180ec99bb04b404d80be993300fc2198c99086931a601a802f18d2257266dc6b104d133661bc8cd786ae33560b683ac99a7263c00780130022218a613c545155116562ca8c2699a3161c5f54ccf8aaa1cd2666c011110d008626085f6803f02a45f540018042007c00080ec999710d44cc44998b8a1262650c73d0b461d843b284e11942301a664ca050d52281a44cc641061117361ac88990b99331e53686a914d533160c6821295ef210c47882cb0ee6030c57b4cc3946e0dcc5114cc189ce32fc0e785250bb632aa598c547166132fe0e78429195532f6043808b03c132ee59b884c893312642f8488b8e7a222a203c993080e261a476c57f11da1c3265cc3fb0c4132de53b86a914e932d651786a9146132ce39e85a9111d32c663189d0995f327451f4cad8c36083c60b4cab8026003c01d4ca9807e10d2653c4270c7932861b28ad3157a123c2c18ca10a19166602b88950b3132962a489ca980f1cf43b28761180e15fa651caad0ec5302625a8be697c720441a448e18e7a168c3b28761047a13845f18c0911c204e40328abd0b06328604d898291c308f427085a317c61cf4284850d0aa2123c204806507c2238264fc6b70c69204640888f8993b15145894c638a92318a64dc4cb0a6617c2411c5bd104532661ec8416979f19e42658bce992f20b41d24c9589961aa436e4c938a7a1cc2648c4df0a7e323e06a851e991b14fc2824c8b8fba32262c584c70be1321e0af85e8990b03541714c8384e62342640ca7f0996290263fc8a30be1)) (q (ReplayFast.packedGroup 6 0xd9401b400b8e7e002a687c6790cb52a965528d0e805b04ec01686b1802e0302122c2450d61349e196832f008d32fe26f8cbe998313bc2ef81170afd32fe29e85049957124409e806499471cec01b83690ec9328633e844d0cb5135626a854b0c0d31960e3863698c3179c621c3930f0930a63c887390daa301e1c8878298072f04002815f01b930062ce8d5a97f31dc42538143048e2a9a5b8c2990c260a5c49b8295188e12141f386350c7a074c5b4c6430d49009601280230c412d2648489850fc92c5635387cc95d313846b28aee84e309c455a40098012355a569c0091a512ab60048d4492870024651493f80123192495c0091a6d248e0048c069117002444548e7801232fa45ec0091955225e0048cc09123002465048898012318203cc00900f11a46004869080ef002403b4039801200e203dc00900f500ee004803a910b0024621403d801200f21f4c00907d11a4e004869290cb002460148558012300241dc00917f120560048ae885870024161475f8012239a1dac00915a50d1600488908607002441d40658012019201bc0091559006e0048709007600f431c89230ebe0c0c382870b003615442aa872910c620543b2401b8012248c3af83030e0a1c2c01b83b50eca006c220850d17ca04e4556885480371c143af83b50eca248c29383030cee1c2c01b8345003622242a78863102b143409c881490c7123c20443458e161a645f284090a19006e0048865110e1c2401d803d0036132c31e83450d4e349c46d43b58012221c4918527060619dc384803b007200f437783450036236c4a18bc50bfe2224254886509960ed431e4855847a1c2c3508c0b080a14142868553102b0aac05f475f801200e401e875f095221923afc009060600dc3ac87050ebe2ba400d85ad1112161c004870b007200f42928c4310aa16f42938887173e0fac1a2430380121c2c01c803d0606006c40a85870b5a222442a888712560d1446e88a30a4a12a42de8b9f10c92156004870b10c5205618187050ec21d9c42a88150f161e7c44248158e0a1d9c3b08855117a0c0c00d88871246149c40a834511ba228c6ad8897111120560048039007a04e41558815017d248e0048922910b002438587b710c714f4621485580120d841dc83c5127d0c0e004870500ee00e401e803711ce2c5445e888906061d843b38b670f3a0d3c442888706f2218c5b4881510aa0c3c0b68b4907592da6382870b0afe25be097811890c700243858077007200f403d896e8607002458a870b00ee00e401e807b0b462da4004807b0b462c543858077007200f44b780090e0a16d401b8d5710c6161c58a888911ce22f43858039007a2e742928c43102a221c2de852710aa0c0c5e14b6996d225ba5b2c6a70c792c563828ab78b5a1e8c3b0489780121c2c01c803d0a4a205425485bd10aa2dc443243458e4e1c3c38a889310c60d1414a88bd05ee225a495c00912552ac63838524926f002449b4943801200e401e870b0a49212e1168212868b0d143d0884a868b002455b836100f201ec01b834512860c94146805f046e328c3b187010e722ac24a1c345156e0d844a18b150e0a1d8c013823709221a8258ac00900f200dc15a8233051a300c0f888c70e66360a4a1c009068a2adc1b080790eca3574382828d056a07c458a884a868b00241b08077007600e403c8c2912861d9438283451a91250e004803b00722d944a1829505c9250e004836116ca0f5401b8943194630a455b807700f235243b184910d4208ec15a82bd0e16358c07f8c429ac705ec2d680c092870024614836100ee01e401b805f077a0f541948313110e35244a180e69a931ce41d043bd86c20ef409b81330eca347638282b698530d845b283cc97e704dc0bd4ab7956e2d96194884a9287300c4a14ab7801200dc44887a506c201dc01d8039007a01e403d8ab705120a1c5b28b690ed21d8c600870312dd2d9600482c30356023c15a813b0e0a1d9255bc0090f4a0d841e683d5156e1a4c161870502660ada55bcb690ec61c1417283a095631b5c49b49438e26231a497c6130d9218f2013c027109724bc4434027801200dc55683690d2e1cec03c807b004e1e2c3b2883b02762adc04186c9188d020e15b82bb065a06aa013c009007200ec56e8897006e2ab41b4868f0d2a1a5c39d867700f2009c4428943117a0a3c1bf808310960ad455881aa9667132c602484b80120da400d803d004e01ec197832d10aa212c0d58273057602f409d840d0eca1e7c396888909b6111468a88651ade2172041c0090cee1a3c00d8697006e2ab44a188bd110a0da439d807900f61c2c599832d10962d943b28c01107622240418ab70b82311c3538d5296cb00243968c4296670024347869700f20e8c1478037155a0da44278b33017a1c744634b33801200ec013808f1563191c0fe496f8bd214924a1c00906d21cec03b803b007201e4497888715ba0ca43d08765026e0e841e7492f8e22213a495c52712471c2c6214029801200a2489c315035523fe3c78b6480531e9c68e400d833a066c558400b8d921e0a004c00d0016002447f80291ae2244c18c8d80829b04441bb814c923f036c17448ff8012002c006892f11fe1c7c431491b89be1c32297c0c30a5d245e5e9885a920b1e8439948ff9ac625ba279c6471a9105160e482e48287) (ReplayFast.packedGroup 6 0x11a22f7c6490bdd2ede06c82e8974f1b543c44ae782ae2b9a5c9c13302f12e2e20e851c970b192462d4b7b81ae01da168c38305a12d7e26c8606969f070c0fd4b2f8a861472596c4b9131d2c96241846a96330bb417f89de961305741cc4ae7813e0462556c0590f0a26cc3c0459585ea0dcc66b459180b2003c55644ab8b2a29342c88a5a88ff12ac23f84da937f071417046cf8bca1b3c3c049bb8da21e0a449c0590022004c0078892936f111c2248487081926ce0ae8ac4935f097c45e49ab81b6147a45ec0591179269e29a89a6928f0a744a340238a5a33ca006c023001924ce1f28932934f0c3c5e149a3897a31221f4c70707d1267e30b8c4a93371d0c61843fd8a7234821edc3db07f9212e12b8cc4830f061c4254867813e219a252c6130949265e02c800f0026004449b4993839227c24c7c059161122f600888bc93170dc43b8498787060b2234fc73d0d3d016602c89aa8a5f200c3fb80ef0a5e07724bfc7510f69240e0b38b24901f1e8464947fb8b8216342f845118a221cc21f6c03f061607821c7c29501aa0c5c1724227802a02fa02ac73900a9075e1ab8d6a83270cbc27a412781760cac15c40e197d602644414095831e074a049c1b315cd024643d8ce1197d007e00f80f0810b0cdc6c64075830e06aa039c0bb057501c627387fa80bb0704170405980b2261c38889a3136d016e39c879101cd01665968b4f01c226fc02c899b0c8a1544398878b16f501665bd8711136e016404989b300e2265c039898b0c8e2e2c07089bf07da016c02e878b0e721cc43b086a10d9235045e540738122269c0b684cb0a660214481830b007e09cc59481df104e2b443fb8b591056217446180f1195210cc4688d150dce1b9409383f9044e09340a5407196f61c444db807300e201d44078d56812703844df8b4f0f26024a02cc1b307da025431b80590c7e2d3a02ccb4f13660e3c4618091134e2e4c4cd84cb03660fb404a863d082218dc2998647131600fc21988791156263c02c80e1137e19dc4bf81931375016607089bf03660fb431b8647131602444d3899b09961b9c5d881d7132e32e43cb8059133d263e04889a71366132c4d786790e3e263c5d88997101e2dea1c7c091134e2e4c4cd84cb03660fb407089bf012a18f42088637071e264c58c853310f62cdc2198ba7007e2d7c4db409581c226fc1c7899316322e4c4cd8b8b0122269c35386bf0d9226cc4d784cb0cf21b744618b37165e1c745d3898b133e02544db4b2f8122269c265853310f62cdc38e8ca9174e267c1f88cbf136d0e3e04889a71726266c2998b8b01c226fc02e8711136e0e3c5c28997131605b4185803f176e1a9c35f89b3099609cc37288c310061c74078899f01522cbc5b64bb79726266c38889b7170a262c01f80e1137e0e3c4cb8091134e14cc0d983ed0c7a18dc208863f1366132c59484330b7a21ec5ef88c313761a1c5d84bb386e230e25c9cb93169d2e9e29a872696330bd417c82fd132e262c58c89b681c303845a74b978842190464f40e181c2265c38b871f17c226ea5b6c50f0a12138c20440599716016402e8beb0a7a32fc631884908122d8600b80be965300fc185816d04e6132c2fb889f11421fdc43d8bc503c232a430f8b54804317140104a97852a353a152c5890be5038607082a513162e145a742a5854a2dea4bfc687136618fc5ea4185830a06aa152c0e103aa1c444db876b054a0e8c039807100b62a5c1cf8b2906320b840e781ab056a25fc3a88734952f038415283ed0e1a1c7426f899e854b01cc0388075052a355a070cb4f16f60a944c980e113160bcc1bf8091134e1c744d18771133e261c47c816d0faa0ec4139853d1b5626ca152cb7b0d4e1c444db8b9713661aa44d7873b0549268e38e871f17ae267a152cb7b0122269c4c980e113160bcc1528711136e23e43ea88f5178a1a9c5c5837f172e26cc13988d716aa3602152c99316f62e2c04889a716da01c403980750122269c07482a5134523b63548c35170d101e37d863f0f650a9624e85bd09ce23b2074c5c1093903860708b4e81cb1a3c3b040e197262cb404acb8b00ba32fc26f853d17d610241ef8521177a3632048c09113362edc5c989b681232e9c4dd8bb3174e26ec6c28357054a03a45ec899f012a02442a687950c1226fc2de8379197e137c5f583f1080e264c1d288f311f22b0443d87d5152e2efc16583ad018603940708b610a412a5e4c983a300e601c402d807500ba2a5c1768cd2880f36141528795137e0de404880e9012a2f644cf854d0c1216f43d489b3174e26ec1ab82bf170a101c4c58d6f04e634641d54d6f9b060bd44c94bbf974e26ec03a807300e22f644cf8987177e35ba6c2c2a5132e1eb44db8bb7974e2eda5cac03f032903a65ec899f0b3a03a2138c26b04e1024e04a80930d7e2e526c1c30b170a262a43fc03f061621fa6c0cb9313352f665d38bd891db0fb44764bd38d522f325d3c2a50f3e2e9a587c4670af51ef65e988f2854b0a9458787bd054935f631e863503da19423dec7130f7935de15c8099107535c63c7876491af19dc36d8767069e0eaa1f6c97f17161c1c039807100ea235c4cf850913560fb405a8d569adf1c6c6694d6582da2f226b1c3e5081935761f284089aaf1c7c6694d4987ca218a6a2c0bb0a1134de14486f69a53)))) (q (q (q (ReplayFast.packedGroup 6 0x6240084e4f82c20564577857d0e862f9a0c4c1890c361d0c7244cd984e628b25bcc70116f1209663c8cd8831309840c48439133d062630b845917ce393c12e826100fa391400c801506e20fc4204806100c6121c41281190332388c2be873d0b7a267c2e7851b031218fc32381b115ba39445998e4d92ae393453d4b339ca6188453b8a1914ea29a451f86a91665394e59088a89ca329f43d9c7171521062639e81890f6619440d28e359a5238aa3d9c25304c20dc432186fb03621ecc1dc8e370716258c7198e3514f21c5c5464e4f8e82393c30d8e489c9f11643a08e4509c22f9c2ee857a9c9b2a0c33c8a889c93098412c866c9c8b1164722843915e6390c7244e4b89ce160a724c01104c2267a716ce2d1c8f29ec38e8a569c8b00642054825904a390e0b081590afb15f43818580904b00444c7882504b22de63828196904b0054008898f023209642c1870b032d17861cb83950021116641284590bc2110421c807f01020e84270801516f22ba4720850896f3138403f80150a1239043808b7716f212dc2be4e41825a04622f0c07f104a138400c80150812018424081190bb615f222cc82509c21d042f0857b08b212cc71f8c2f888230ba71fc019081138f63908a069c770d7471cc31305692096040807f15e6005400c840d00c2046441283a11c72176c2c04e398e062de42be48258e8217842c043bf8e1e20921ddc3bf07761bea71bc3271ab138d662a8b2396461c9a719cdff151d38c61968dc49c5f293c3888a549c5b1c5c38c8a4e9c5720945464e298e22280a412c71114f516962d28bea8ce31c0431f88248cdf19c4380866e961f1d0c2768b0e9c4f121c24686109c4b0d9c34d87629c4713845748be70b053766032835d1bb12d3e0d28b4e9c4312341ae4e158d92385270fc70d052e0a6401e4e1d89be14fc6d780bb0a12123443280091c3706a415e4e1989be385e29f8d449c2b1cfc3c44e138ca218ea089c10f022536be26f80bb1b5d378e2108de29c2309740e94e0f978200142f385e50b21380e39c878d1b992ede4f9897793b22a244bb8a70863b179c2f2831d03a22edc384829b1c0a18f25dbc1d105d2380c28d899e863b0a7400781d1176d0b9e06a831d05cd2e2e29d8b8a9c1b2cdc5e84e0b8a16253c05f4e098bfe17ec2824e0784fa07d2702c4270079377606d8ddc9c07247c1748bb71bba379c6538038923f0e5c48f4e0182da29ca6fcc429071a0e2c6fc4dff8e2229f24a0c8a30bed166606c8de68abb094c37d4129946e149c4fa8a7d0b7a26f44a089db0e4a292401f8bd111b6237446f822916b2228c3ea8dff14e617a42ae816d19ae269c2af84f101e211e409485989bff14e46fec71d14b1087e10f826d03c137ee1c6898f052a0c4c1c5859105c937e60088dec9beb036416f8df51bce18f26fbc6cd0d9616426fac6c10d8616426f9c6fd0dea08dc1454df18bce036c1cb807d181a18cc6ed852509d601da48bc6bf122d37be14a8315182937b62138429001e00f2558c1cf0c2e00443698c36917b22f44cb8625156137ae04b80ca98330d5437c49178e82306229ac535122e371a6f4c13b018126fe14a8315137d379e30b8615007120ee41d80c100be06aa6f2c2330519378e324863a9bc307441ca8ba70e0218da6efc7010c79377636986d50b21376e62e84e90a490e2635a83889bb302dc15b435d86be0d740324dd786460c840234dd58a7a23ea6b8c5ad0e7235c26e9c7390f1e30aa6e8c64f0aa20c8439b4dcf9b9e271c17b89c49b9f0c3c17e8a0e9aa318446a886069b9b20546e08dcb8ec61d842da8008920b19144824dc98f4224fa6e3c2731a2937160d282b49b871d943b08dc18d3200226dfcd0b18f203a2108c211002136f62d688fe9b771c2c0d38367057536e636a87829b6f05e4304433b889a2ad2112c2b506760aea10fc225043d36d617981b7164d34a638b871b1405016602c8d28995701646554d2780b2349a651c05919452a8e02c8aa280530164014400980b20022569c05915a5250e02c8942927f016449f492b80b224aa491c0591245238602c88e09117016444548e780b2239a44bc059112d224602c889091130164444469180b21a42008c0590021003e02c800e802701640094c5d80b23172432c05910c9215602c8854882b016420a4be580b22f9240ac05910290b0e02c82c28ebf01643af43b580b20ed21a2c05906890c0e02c8302808f0164023404980b20122562c0591589019602c8064806f016401b48bd80b222f40078013002200f431d4db38e761a3c33845a180b216942d080649b63137c6d7c53f0a1536b605d8135026e356438585089b37016400487631b0b08ec15d4ccd80b2004c6664b79897212f45bc4d838e8619aa443c059110e179c2f2800e9b0316f43c2488780b2179c2f2801118ba221a6b7c7071aaf123c248850c9a832a2c1bf8a309a43182c307848909b1346627580dc99e708f411d82bc99c302dc193808e99a7016401b866c936701641728639136618da662c13115cd32e6625851f09be13ac0604c4b81320372624c7090c72257c61ac25f03a52bc62a18af098631424286854b08112f8602c85ab0b5e01925ecc5a10b052f5e339866b04b6084a5eac66b0ce2186c12c8212978701642d385a90012250a5dfc05919461d825dec4b307ce) (ReplayFast.packedGroup 6 0x464672807f17ce118469881290bc5103604c8038878f0dcc51341198232245c206899b0ca2110421c890c823339847408c2f0b9e04621e2c33d121d04667308e810e7a245c73f84590ece39ec7118761025e11043db8861023219441b08363078a0f1c00a81af0a7e1a7c024862703e93a9e50c8e9d8e22287a22cce611d021cf422c4e7f9cc23a042ee8c2e9b070c9415c425b8cd6096c3394c5f955628625ecc8f107491b463688c5e95e7068c0cb4117822e01da4cdc7430c92266c309840d1a2210247418d8317b20184366815b1cfd178e70a86131336002c2f1877d125e305c12b8996921b184c4cd851d000a177c2c88df7182e18f4106884a881b184c4cd8743121a103457980630ce633941088bd688b310342058af308b201842208e9c9d4b1b540e3863c9d4706a415a4ea18b9e23ea0f9c2b703e60aea73dce7b1c4624742844e898b9e3a2274fc4b717cd3a762c18ae70a413a6e53c871f14113a6640883469d2f148404c88849d27186c1078672922f245c3208e929d2b15ec48e85829d27344435b86131b053a4642582e8922f139c32089169d1f0e0c5094e8d98f2342a609c73d1c46340448ec15b1c81245e7308e81185e16f439e891702523444204840b0b0601843b3875f0212260c573834f17fa026c0518d010a4e3a34321891d05d638cc60788f311e22cdc40b87271826287a746c70d0c4e0ba2617c73d185d225e0e888969d170e0c5104e898afa18240a784229d0f14e40714e8586f228b2741cd11081212342bd419f833e282a740c5a3121939fe00781189cfb16744864e7b8af6392c03f8be6922f04a448b4e7986e628b273bc4e11baa14842ed85909ceb05742c84e73943619ec50e4e71856a0af414c80c0826313b40984e6f8e1a25ac14c807682631d0c00b84670261399e52c87211419399614b82991109398e12981f49cb704ec09e82ba95d301fc5744e4f862a377a71dc2610f01384e14a8e3a8a6b0c3c29a4d63862e377a49dc15d02b201dc14e80a68253393c6b18161025224ec27e84e1091a34c42ed898f0a42164413086451c2539661ae82b69c2734c47094e4f825224ec721c5a31cc1384e6ae863c8abb09842ae4d63825224ec27e84e1091a34c428e4bd586260ada574c081074104c60988584954b1e8463149a3850e395a49dc129091a358c48684591276058472d825d04c218f249dc129091a1164486840f088213b428e41318262056408c41898072148a094c9a3031204a449d8e4f09c21d0c7258bd5002e003c57484bd1c82390c5524bd593460624094893b1c9e13845ea84411c252f563a18d110b060464030805f1aba2f5a552caa517aa1022725c4e10af615fc6888e411c87110428449a382521d0c3098e4892771d0c5798e431c6a24ec72c857b134612f46b18bd580c62f5249dcaf30e8624ec0098583081a1c1c0318bd69c6b098462f8bd4974b0a645d24df58cae0d1a6bbccd514ae1c845054cd58e361c644fe4cc995221c6c5064bb78dae265a438ccc914191dfe573857c8af30d7415d4407852a35dc1724001800224221ddcbb7148d0ee61a8834885b702041cc41298af2393c270837105b61cf43b38e230ec20d3c720812f0772340408c8ae70a4e1104394801701463444204857b17fa16f43bf85ff073e0e6c040825d0a7e21c417282eb02521dcc47988f9166e1f543938a3314de33544eb4129950a04a454742db8af2062420383bb1c9e0b6c2708e610a7a1ebe7368d450a12312c05a8e050a410b6e16d8e4f0f5d377e14a82b8980328fc53a8a69192a29da3d7c38b1cdd108e2708e670af90b6e1c58e4f09c2108c5e08ded0a7a19446888525063615f416d8ae718ae38d21ddc3bb0b9e15e420383bb0f5e393c26a8d110afa390460043bb880e377c2bc8e4f031237d41d0808104c209741298e631c961bec3d58e650a02144c1dd87090c79399672783a104ba09847324df5880e15e47278189071637d4737ce6f0716176c29e800f11261c3c6664e6f89c2384e2ed8ded0b2214826face4f09c20e2c6fa44238a3e23ec2c880d9084600f26facded1bea1492203cddf0af2393c0c4839f0736098412e8e63080e173c3da8e130a7a192c736cd291cd729ec734c71f141538ae38d8a069c2738ac73284410a26145470983411a5139962708e651c46399e72085089ccb1c0431e850907be00f405a8e34880f15e47278ddf073e398c12982610102173c7258406904b20943f54e4f80fe393a731c579010201f45f3857d1c822fac730ce611c5538a638a8e289cc31c5c3878a788777392c37d83bb0e520ee415b8e349bbf17746ef4e5f86560ada725c43f090e135a6efc5790e821384617c57b17ce12041f084b3185e10226cfc6471b3d15e60c48ddf0af2392a72ec2951065392e5798e431c9624ec72c85db0af5392e5798e4a9cb313b4277807a8af3116472c81591c8a110438185790a3924ee009800f1276103272ccddf15e615f40c48e589cb7176c0094e5982c21c0c2ed8013001e102c22088849caf1e9437d4e558e3a1c4c53c4ddf9bbe062472a4e418136390272ace5500fa09741308af30b0639142208af30b061164290809f00720f9431e4e5589da13bc03c4ddf84ba098422c8dde9c8b102c207801712750db6030806306d9116621c83df0815062622c8e451c9e)) (q (ReplayFast.packedGroup 6 0x3ab2624c0191891306e3858c1a8f37137c70344658e8611922ecc5d90f3515de39d85769d8b1cec76f4ea185063b124d1c69b134538c629c8ea0826304c458746d18e7e1b42669c2971c61039639d80e496ef185c5bb4b8b89be2e2a367c73f0d9d0f0639d8cd2877b0f041de4aa38e722a8a473c1d111cd3b8e1d18ee286c71e941b14ec38b463b0a72ec3131cb9114e2398452805b140c0164cab847a32aa1d9c08901160eca781c277075d3c0651e8a2513f633b44e44c338dfe30cc26b4eff8f2e1cca771c2f105ea270a12dc25b030e19ca66bc9c706e6271261fc3190e65131e0a8817885e30bb417889c686db289c1e38cd71425030606082b705720db477140c1813604b4060449982da30fc42d889f11e6342c1d884990bf20e1c608835306aa091c2638ab499af0bd466b4b73940619e4502459f93ba2e1c4fc458198f233b20a7c73d0f3e167c5b9876100121214245814f0b013bee11d8cf31df60ad277ec73d0f3a38941818dc29b8337043b24efb813a030277cc2ef060a271277bc1190a093bd624886a497bb0ca45ee4c5f98be29f2779c4e10b3a15342824ef1881a243a777c397135e164456e484f801e213a636c55918d93bb600b80dc87a308cc11c83d0924713842d18922998b15ec66285848aef0c0c2bb86971d2522ce45988be9dd70e441c9896e9dd312dc2354ee794d605b44e94ee58b463b5216dc07f05b53b8e11c8ee1825e019276fc707060615dc46c4c43835224323cdc79b1885119623288d89dbb0c940d282bc9cb30c9472c4edb87220e4c4494e4b85060f2a720ce4b1da9141e72085068b03018424885809db3054c1cc4ed795de361c0ac8e409dab2bbc7208d868d731e3435c8bca909f0044009884e9da70e543c14e5380be394a768c7410bba1e02471c4ed11c53b3e06880389d9b168c270873d0eca1d84004848f090a39c674a8d8688ff11fc26d84b10cd5399619283610b460c0c2d481a91ce12f0e39e8bc3177d388667985a09c0f151c6d78e0708023992703cdaf1c46388471b41bf837e381a765c133026a0ada60dcc1b1cc9388e2a98d4497031d9437787668b0315ec5c0858097cb1cf42d1881501ca1d841618be5025e388c6c343638d360d8c3b44ec995ce1492763c01501813b1619281a903e93b0e270850480bb0a6c02e4ec18c32119c46c4ebf80121d9275ec08901160ec2268c4d109253aee004876691c71864471412989c2152c0944075845a01d275cc5390a093ade20c803c9d6337ec1714ea9861a0c3c4e04e7794fe29ac64086dc917322e447a40cf819e00e254ec4e11539343673b85a11a19394e27080bd1ca53a2e7548a8e9cef16845774e538b4214326ecc41907dd0f2630383c90c1133361938dd892df003c66641298b3a141208cc129091a04644b7840f1a9f34c46ea4cc382a23482599cc3f198515d652684cb147115c63408a2c831300f40c4440f8c8a103a117c22f0ce504664b78645023204a4246840e85a738f4529411985a6100408c42d38252168c28184fd12de177c2ee85cf1a9e15cc2ba85710b7a12341f88d310812357473b8521002e1c3475b8e4d0c8e0b4c39587b51cda39fc1ae82bd03322ccc38b862115223a2c7294b3394fa28641c18b329d032a2438b8a769c5738ac54442d38e6a0b4c06e8e55865e39b2722cbed13fa1c745014e2f87a21cac1e54d4f8c7e25be2d28e430251169672a8e2e8253046400b84ed07c20f7c740896f025215f42d286451d6239122d2c3df1ba904a608c8e810252169471647af86520ad22d2ceb907c213b400c80170b4a1c1429e807d0f5e07446a78e6c9d73176c2ef80129cef177c29e8e76930712f436b45a58b063a542d289829d6f1d0c12d4eb58e0a0c5415b4eb18ba2245a740c11907c213b400b8e6112df1cf42c18ce512de1d9a5dbc7731d022e0c5db4ea9943e0dfc5194a9b95360bdc17d89e09d1312bc25e86fa9d0328bc24e8a1a9cfb286c1bf8a2e983f2e0c3548c1e9aab12e425e863c833f067c4f94c0195121aa45484bb79a822872217ca2d0d0228ba08cc119085e1cf474087610ece1e845db8bfd0c8a10225dbc119085e1cf474087610e521d9c00484811d62138474a8d00885f3aa408c81291d6239f473686451a221024030848d0c7e191c1f8853d1aaa13842848d45016a3a5438087431c9a1dfc2ef85db110a16f45db81cd1a9e037429084111ca230ec4798c0110f6291c54489f313b229c4265803f085d300647a8bc50e2e30026aac7051aa939f608c8eb11cfa15343228d110812121c7444eb383a20b82758c1190c8a102a757c18506da0ad2756c4e11d2a388c5f38eab80fe39023bfc77f0a3d3aa608c81290e82191468884090816018424684e11aaa3a5438685090c461ca43c14e7f852a0c646ef870d0316243a73dc2bb056a0cbc0604d558e16160c672886099b31c2c7324c6786f22892617c54f1a892bae5c9860a813f027c01c499b9056232248bc4e715d517460af85d08c1b055c29245d182ae15f20a7c5d10afa053c306490d852a0c5415a42238dca088c36e45e3939627946418a2688b3319c4d2411989ce046221fca3106e628721e3c3c7142510e666c89ea82333984740873d122e046403f8ce517ce11846888767076a110421f876108721edc2e88d5515f510e6730873d1d02) (ReplayFast.packedGroup 6 0x3b0c3888a3f0a7e1ae44e8836105fa2f443b386771ced0f6e6c78e050a4904a601c87b70252344429c8ec282531cf42a581291c0e34021c8c3911c622a342e785a509c229e45408039151e2a1c2de85a30abe13c453786a9170623c44028d0f11ea2f1447988ad0cf21b7426284cb148a0f6c310871f033228241b08e23174a300a718ce610b9e38c2721c2fd0e4d22463d388909c6338c42d24e418e2229da718ce311d4d38ee3888a189c6316f466085a31c620bf471487111c322742718c5a3007238a43888e191e7e254c3de876e998300e46ff4c138a621c9a1c8c5a51cc200e460983910bfe1eda1c8c5a30e7a0e42592c2f513ad1e064f08311138d075e71d8c2a80e31b543c0402b94ae284c52989e506ae075c015874a807300e40388e2c8e83191c5be45dd839e2dd439582e080e32c942ee87410f162f7c3c286c900e200e459285dd0e821e2c0018cc1198936466f8891e9a6b34d4553445381a63642038c4e70e8205740ac845300e1363e14b869e83a706340e94c39949a289c4fe8c391395361e35f87990f01361630b890e9a6b049456d42698d5a09a2691c3731435343673c8a1899b305b44e44cc5918e1c744274cc1964a177401c86d517be38b25f2ca1706e628aa592c0390b492a6617b8a9895b73af41388d8f0fbd0f4e1a987de86df184c3238c64826b0f341e9835d047a04d41b74aad93ca1e2c5be49978e3e28b248bca190e3e27da468c6491edd22f62ba8a5282631d9409887608b0b3c5c526445388a61612434c98d1a46262240dc687141512ce53b8a6913a227ac21c88d11459114e25983e7164900e666c8038820b0cc4082416582ca1be21edc3db10d2114a3dccebb0012361235cc4e10afe33746c3460d8f2224fa283c81b154d0a1614281a903fd11960b3827087231d843b28ecd0263302c69a4039807204c42ee86b91ef504c601c85dd1c2a04c427087411d0611942ce8e8715b614e40ae8506807300e45f28f7a807300e42d18f7a80730e442ee84e10e8215ec2bf8d111daa33040ab8039122e147c213803d0a7e3ba403184e10e1a0a5c68643918c1a177427087411ed20e447a38e831dca3dea1c8c4e10bba3da43dc8aad0e8222f41c885a31ef11ee62ee84e10e823a1c7188429084e3312306caad1c86177427087410af615fc68887b90c52183472047b98bba3dda232ce150e823b5c3a086c90f0238543098aad0b42168c23283910f720e4c4cb4f6980fe3da27bdcaad1cc13de6270857b010201f45f38ed487231b545d3878107221ee27bbc7411dae1e2273bc8d511b620145e2865b1ced2f963c68be49eeb20f46b54f73942e2c445154f478c2a3d1a7b8ca8114f21a045464cd98bba2f02556c4e10e82177429e88831baa10a42138aad0f1633145fb8cd91cd93316662846b164a01845734f6f838e18ea7b6ca2b16ba28927b5c16d13a13da63a0878902b22c942c283e712bd31be3c98c6e9ecf3d3c53d4f6594d228fc64d89d09ec70a6c00e4f6185fe2702686c4e11a1905f60be8133026e142214fc01700320a7c4b34e2189c23d8254ec55509c2351405d832f1c4215541978a9d02321cda7b0ce950a113d7e2a88b409ebb34446a486749eb71a7408c4f5985321c32632c6cd18c93d5e0e48321136630527aac79f0e613d4e79583e71e59103e2078118907720ec4874f519e2228ba7a7ca3513e6291c5388b2913b13d36197855a9e973b2c0be4f49949a178c5294f478da6109431a40f98e0e10842a28f130a421cdc07c80469e132b047844f4595ae00427a1c4b9097a18d2207c48f081d095612a82510c6d17f62fe86010e613cc67988a529e83290c3548a409e7f32dc53e4f3d886e182279dc4b709662dda79cc4ed09de3cda45cc65b11721dc279bc03b007a18e201cc6150c2e00e279aca0d0e3e29f2799c41b18913cc63548a50998f331c5394f0d9e1a289a797c71d14313cb631c89af0c693cae25b84b30c692b3631b84bb0c712ad61978acc8ae3314c73e837f0ae126b609983d492e301240ff4931926225c44d68ab49e5324b44b689a9156900e601e80390a493c9e19987ab0c9a1cca6b3c5451acd3bbe06a83231dde321237fc70905d11bd637f86f504aa0a2a792cd650ee53c8e06885209e431a045024f1f9e3a28e429589c89e3b14a429989ca9e371124223848709b53c6619b84f49dcf3b9c5174f178e3a29a278acadd131e2c12592c585164a15fa773ca6b1dce32042fb4f13888e0f944db4f1194d629fc52089d3165227b2787c2ed05e62772786c71d14593c2e5b98a069e130bb41654f079432286c33c8a1c9e0b2f1442341b1847206c2777c98f05c90dee68485f884d70dec13583b09dbf05a42f94ed184d61b7a6e0cdc116cd1bf637e8e49975a1bda4ddc391137538761c88e1c918f003c00988c69c3b1e4c3638782918f00444634ce1802e006414f449987461262476c67911d92ca62998b2892571e7c4954c138b46304a18ec39506390d7e1af8ce09bc31b546f04bbf8656387212cc73b177d002e3648ed10c261cfc00582790f02179c12c4e258f46389442a8dc284b3263c31e899704b219d4724848517792ede3b58bb697f3022c5fc477f89ce1dfa495c54d1255304e6098ec2863b1b5418e48bd8b2222f26cdc0631b35338602f8ce09d5b09847774e078a06))) (q (q (ReplayFast.packedGroup 6 0x327451f874113d600fc2c48f1f02d202ac2fc889f1c5a200c39c8bcb01e209e46c082f91d5a2862065c03f0996162464d85690ad6227c450844d089e200c43d8bc5004621bc43a87fd17921f7c0b4810d0156042c07880eb05f2032a5e4c67f1a2d105e2c48b99193a3c7c3a0871d147e29f44e889eb0996170401f8c9b113e227444d887b105e207465484330ad20fdc1f9849f082e21bc4188b8308a9026614a8329152e2bd40e7809890771bd406083191791040e29e832f174a02ec41d8103020e1e846b94c13865e0a544838c8502a63d2a5d6c71714c92cae3238295068216647ab4ad7986a18e21f0ccab027a186424683e1045e0192533c9a1007226f2463ca991825224e63f88f69077137c2aa8ba5153a36bc6a28755891a16ea145c4d700c60a2a37acb2b19f638b21e9c35507a500f6273863f007915f654885c114c905060a3849c818318fc04188290a7a0302082cc5115210306041863f10521524570808306322cac21d82950c7e20a406085150bbe225c17240c18c7e2b842c3808310520c6414a8b2b0876202c06084e7028215fc2be87010e863cac37a82e5039e20ec00b810500c63aba37ac295063218fc04c8f45039e057454b4099921e026441d4141982a051428a857e810718fc041832d10da2cac29e8e2c807b327c213803c810718fc0a0808304531e4c64940838b0e0504041863f101608a467e82eb065e1bd446389d913e628d45108a9102da23345f584df197e02a405a80bd110a300c30b8ad7148e34443e888930a6600fc3aa80f114ca1ffc40e80e8918f161c0a082290dea163467e832f0c7e23345f584df197e02d405e88851806185c68887d11e8a1d543bfc71714b91d562ef877e8deb2b8404183d994d21c5c53842298a7a0502003c03f02da200c560887b01de36d42198ca91932031c1ec8006810718fc4058b2b1b561e742a88dc30e06020c1b382af0eaa002437a84870a19020e3ce8dc30e0a1c0c3b4869b05861a6405e850d1c7e020a0a0c58715c218fc4058c3d18be38b40c98efd165636ac3ce80e508920bac29385451b861c043e881410ed20d3c1b386f5097e08a42c48a67139a28a44f38a3b1aea342a114ca271426272c52c8dbf14950506599867705862eb4091864d1be61a9c38e8a27124226744b08a1313ca29645258a51118e2aac2c5814111ea22e43e78229089e369a62fc58700721e4c21d87391b8130f65708584979338b46d585271dfa18fc0c98ae110163c342c28bc913961c744e84bc982da30f45098a591792292a61ecc3d18a71c7452e4c3d82da1c7450c8a7d179317045a7cbc901d100f631f8c9f0c261d0c4b58f5900792c761ab8a56930f314c51048fd987a2a42326c25511f916461ab874a89ef1ea42a1873086f713dc280893a81c312741bf8f0911e5035e5488a7113b228845058a35051e33b205fce6d014314f426f85910c9a1e2c3d0879f0c8e1cdc78c886d05d60c8406b80bf0b0e16d42d1874f0142184c30a86171aba142c20688830b7a03841bd8bb711ee228c4c389c30e3e27424c3cf011046326c5008b4f1455208e53b871f140d028629e84df0e1a02847a185e902be148421384090a16027470540a18a7a137c6ea8883084e02842048e0a86f7217c451828f142a28444e28a1d142e170464d428f90ae207442d8ac1181e07964118c7481c32a2c51b8a731492276c5068a2302da14cc265837b163902fe3238f190c9a1e2c29e873706421e7c06b804905d621b43d0859109be32fc5f58d110fae07942f783df085210240308063017e038404e85bd0bd201f414781f9036618c4386873b130e3cd2616c71f1419261e5db88f311f22b043ea898718bd17be26f85210a3a057c2f741e583ca339c2048d5d1859339e0308063017e00540d74c5f942e27dc4e28ced141d2e162c38cbe96b73a8c0324b4f99da22d638f8a688faf34042d1873d19cd19363238c928bdf312c06e8509002e16d420445918c9a07ae3ce8c9281af300c0028bc10132035c68085e918b612f40f58de28a8f15347aa450f839217ba255c7ab16b511ae2c78ede8893293c52e858914d110ee2558a6514e2162452b441f9e3e28f429689ce87d310ec02543319956372a0dfc4050a1d06263238f5682e73cfc62f41059e5611aa022c54700890336384870b07dd01160668331008a040c08280b102e60fa420f81bf0a4610640c4441f87d203343eb43e9808a2e14066810502e601141988103016206fc75b8045066203340828173037e107c1f441bf834a06fc00843e9808a0cc4066810301620fa401d85ee883f13a42904177892216e2066c547066201143248e07019a164420f8177089202ec2588f13061103363248331008a2d3c2a380cd02ba05cc03b88b5083602dc2248447090e0d7472580649c0f071c13e81fc82ef0cc402288b50892111c0bb84871b5b0d7470d8064982b1c143808c15039226ca6cbc26706ea3452660c32918ad2e9605e832f0aaa36b40834a8d86c21e843b149238f3e1d8c3b088918b62002235cc32d1ccd135611d8064894b2054374876687b71e8c26a41298e7a381a04dce611c8238ec1c8812917821cf427085a30af62bbc6888ec31b2e14fc04d86b910ce12941ed412999820e44491873d0b4613842bd812917821aa4448873d09c2168c2bd844b1a22) (ReplayFast.packedGroup 6 0x2cec0a886088d4702f42d78508897731344c186d709761472333c9db0d52274a331c23b035518ce30986c9109624ba306c8c50dc5176653e8a690b8229722ddc6471e310096012892c89df22f42f843919c0a18f40b8898e850b18dc56686d684fb13bc27680768037016400d85a482e305845f4413598163bec35040598c8e07da00dc325003600ec2478485092205c409a8361056a069402c41f78f422c020c3c6a9150d05d63888a5c826b006c01d848f092205c419281350386069430b819702ea1a74333891a82eb190c14481f682e302d4272850c826b006c01d848f090a016602c807680f71d0c74a40799bf637ba03bc07700f1016630a84e302e900ee1928c5706ba2d6a00dc3250e120a5c14c803b1e6e05c400d8059091e1a8c6d680bb055a061a02cc01b007605c414c82970e123cdc38583250d3a0a2402c84850922376428680bb055a25c202cc01b007605c434e82890d460a6414b87091e6e1c2c192835d1b5a019405d82850092106c6ec86351ea61ba409a401b807605c414c82970e123cdc382870b064a1d7c02c8c0b00361a846d6823b017601ea00dc485003501ee350828303fe07dc02481c70836376431a8f2b0dae00e42364059864a123c60586a11b5a08ec05d818680770a5438283250c86192401d848f1a6201ec02c8c0b1b5a02ec28085ee83c7234c40e8c3b1c65016643c805880f7192424784090c861a745b4893300b218ac05d80491d4100ee324864305320a5c382870b0e1200ec03184850922143405d82ad0092006c34e81e3019a39bc03cc07b00f208aa0f1c6430d3a0c94316862903ea09f45b8401b85320a5c3858709003605d670283ee8077191c324864305320a5414b87050e160c941ae803b0d3a302c3508747003636b414180bb00923a84316862b019a05d40f1846d072239947648aee83c701fc57483cb079a1e9c0bd41758e161c2401c879108da31145e5403b86ba191c324864305320a5c382832500b202f405d803700ca01241418ea1038e18b401d88e3019a118c1158175026a078c1c98e150bb2313c1e541e38e16141429c87b0826b0f540a9813482eb13fc2dd81750796058447d417180b20ab414b870b017a00dc05d80b50c260c9479b818702e2019414181ff0092106c6ec86650c69061e247840100ca012440041718c2631943858063090a2dc41f78dd90c6601240fd40598c2618340c38c6500b2355c0b841878e1613942718d83034a3cda0b8c32519e6396435286b716e10166306832519e6184c39d803700b2219441982bd1dba1c2c14c801b030e143420083df1eba18e436581e3135e05c409f8159079518361928cf318fe311c331860d006e01644328e5d057a04fc0f883cb02b20e82331cc7f0c860c9467986131dea1a9449b848f0d96198c286822b12961c2c2718d83034a01da63fc643064a33cc36681c7198a3bd463f86a4998b33cc309869510ca20cc385863d1a621432623c643198a0c9411586cb126e01644198edd0532006c2318c46926f190c1928cf30c263bd43528b71091e360c28681a509ca138c49b4cc5864a33cc0b880371b5a3bd463fc48f18c3137c2864c5f8d861b041154c5b862e3212628c7030a0a14242028c41817a019261ecbfd081130d668d8d5098431c445164c1d81760fde2a783f69097212c33a4c03853a0a6c7024bc98b4239c2126c76f049a1dca569ced91a4126ee3ca8730936f150c7aa496f872e08aa2d9c73b0eca16cc4a148ff8e3e297227cc86509f236ea466c32910e522462478504910b23b46e389d090f302f401b486f8a0a14242478a92909f14f4210864517821ff662d8f1a8d9f1e5c4dd86cf001f318400747e78e762a321f4c16d0a6617e20f7c1930a92304c1c780d503de0fa429141d78baa075a326c3670ec515ce51f8679148113de6108a4e89331e3c47f88910ec508ae427800f0e2225ba0fcc22b03f1004e01b876680231ce43af400f801e00440098499198912ae2a884aa893314f424c40e58b5a039224cc4df11090fde2d6850887c714142b983ee828319145c740d7865a1bd2041ce2d1442137c06b83e30c7e33f40a080830a110f8e4f98a3513b20bd4548837f14e225f449e8a890f6a371c64e885b148e3d9c29984cb0b8a001a06bcd8d0c8e0cdc39880d70f6908a6285848d17d50506538853d0e6e137c4ec8587152228d451080d70452011c466850b091a10245e08b910b7a12fc0a08c4081af18fc06b42298c7e020c06bc32d1e4e0bac29e84f717f6035a041c083016a0f8a041c229152227cc17589d9015226e44be893d07c6020c570880b14e228d40b68c03148e14cc01f80f1100612621f1c3390f56324a145c5ab1839097e21089b71e2600641f1895f0c722aa412f8ad284d30b0c05e83fc84ab215c40e87731c6505a637e828b1be5043632682550d863922085c51b02be3cb2075cf431e5a057c29040cb8e72016c54680ab981605da011cc9d147e132c20b800b14ea1d044f58b9913a2162478f802310f222744608ca91eca17e45e4826907ee170c2df81691e51008e64e8a3f0996105c0058a750e8227ac5cc89d112da26a449685891e3e20bc40280cb0b8616fc055802310f6230c5e482691e5211341fb867d0fcd008e654802307ee21bc43a87df06b219fc10186ad0cb902ae2de8b9913a2)) (q (ReplayFast.packedGroup 6 0x9c52e84e70db23a1406585bd08ca1dc447a88f7178a228c67a897113d616ec4e844658e7a1a9c65b8613178625ac7ac8cf108ce01da065c8930fd5009e5b585c10b12224a011c1350e3a39147168397019600e452e878b0db2009c0118a6880171e2c00540cb9c5a1ce41cb86d90d9e032a224c7fd1e361474291807f1a3110ee66c8a24880f2afc43f4397826a1c741cb8a7687cf0ca448243c7946235943f54397826a1c743898a791c5a1e745f881350e3a3914716871314f23bf41cb844914d21e7451f8529078e2fd45ce854914fa17644e883e710160ca41b083e90ec61da43828d1d056a04ec6f485b9002a018c0d543e986c20b0c34d86f1135a023a1f3ca2d1d0a3c921e3c1350e3a38b43898dab14f10e5e09a871d0e262b8453c436d8ec231ec3b142d5852e0a6403b428d8cfe080c32e41d7816e0c5c15b4135952a003202ccc970e4d00367168e4514aa00345298b9d1075009e39c85571ba6150c2ea81d704f20a34569400d826a296401c8a4b00b2289c52a800d004e35dc4fe878b0e721cc429389b7193a2bf42a48a4d147215d41b889cb187205b442c885f102e228c1dc85f70ac625c2013c00d026a296452a80270427150c4dd4027801a04d452c805914aa009c1098a39193a1e2c7164213944e29344e5816d0072132c78e821310ba217c5e288a30bee25c42de843b17be1e2c3538b7d19ea2792109c9cb144e084c5958c3f0bc61e2c58e4213944e0db41e38a571b8e2ab2013c00d03262952006c13514b201645138a550c8a191c51c8e2d149e39144f2878b001a1a9c5ef85bd004e29345948b991395009e52a813514b217545ef400d94aa009c5288a4f00b2289c32389e51c5a3914139813514b21ce43c584f70c8a28e401c8a4b133a25845c388c31182232c3fb8ac1100a1f546508d0f08a2084c5268ab513960c2c01f887f032a06640d982d514260f1c16580c7024a003216ac319080d084e57e8b9906e2371c4e5413580b2289c52a802714a21aa409a88f5178a084c32384f705a9084e716813511f21f5447a8bc500b229540138a510d521dac4db8a4d1c8a13dc10985750db90b565c389e4826b01645138a55004e2f4c528405994aa009c52886d9026a29643548e2d1c8a13dc3d08d7b1732016464e8a4d147215d464a8c05117e284c40e898b013104d652a8027019700e47168e450e72032c55a832906c2016c09a8a8c851b1ce43ca8c2b0a8617541cb87351b260b54562852284b725c40b685610bed009e0138e2c83e30f3c1ea8253051900ae0158a26804f096c39d80271c8a002412c8763128616cc33b868f03e2396c38483e683e3009c12d8e4504b200244a1813702761cec3b1869703320fa4194808f07aa07c45be43e9804e1cec12d8e4500121d8c3478a5304b2250c2d98697193a28e445e813b0cee289c1f489e5011e2ec419788c313961fdc43f43e9804e1d0472243e794a6293409d8e5b057a0a54194832d065e0f1c51389e5139609cc6e3885d178a2e1c5aa86a7175628e2013c02707ce1a9c67f43e7804e1e7c52687a1144e1e74529878b14b239145e688f90faa084e52c8a2706f23d344e58dc716e22792013c79f0f3a096c51c88bd1c8a119452583e908ca292c3c58a590f42289c12d879f0e763914004879d14a6184c45e86770eb218ac353802713ca2ec445f881d0fd616f45878d8f09ce16c2013c6970c261cec3238c6519a618d41098f390cea3d641f380268c572eec5e643e98f3e29343d08a270f3a294c3c58a590e763aec2c3862b0d4e2f3427788f713ca228c32383e9194a21b2315c3030c261cec7628ec1195a16c67ac807689df33d45dc8bcc88cb096c39d862b0b621e743cf88bd147229343d08a2714a61e2c52c8e4500121fac47a88f7178a228c27785870ece19dc5aa86dd0d5e1192315c5b10f3a1e7c45e8a4d0f42289c529878b14b224844ce89611e3e16ec4f2804b04e6293c7228c131d1e303c50988f111ea23e41798b57105e2f143ea81b919d60df437286e70d5e1a2456d8aa688cb22f451c8a4d14a624844ce896109de17dc644858f08c9117e6b0897088b70664297425b9c5a1cec34a861300c239143f38923144e096c241845f08b6118455e876714961e2c3ce834f0b6229643f5837911e223e440b87d5068e08041e086cd045639bc275870b14a6289c3158197034a27947a4827311d20e3c509462b8c56070c0c98f4884b71a543f38a270e76184c031806117ae096c339866b002a0a5c73d82010d4e1b241a78a5906f23a643b84807884e18e235ec533195102be07780f1012e02ba35dc6bb0d7a08aa0f7c295064632141c7880703dd3316381870718ff19b425b8672986f1b2c61b4c4f8cda19d4242846889d713ac2748076827b02e409e8508989b10a47a18dd4988f33d451b4be980fe02041cf46b98d72028452c46b989e21ae46b34b71865a359a54fca9f028916c63cf878b149a170452c44ef89de293209ac5b102692da65d68a5c9603302c3b14afd84f21e146dc8af38bce08aa577c9711b420b2a4d7ca07138628044fc89fb12e3132c1f449378c9e2bf20fccecb02f5068e0d181f915e5110e0a8813e8423106c2008442839b08ac0e682110d9a098a462c617039a313431b484b8c2a109c400c51d0ba61ec6290810b0a391b5e11586a58bae) (ReplayFast.packedGroup 6 0x97a575c96b00ed2b6e2a68d7909be32fc3518d5111d7121c25645518aa22c4a472c64509ce12f2300c2d50e19174627880228523083c11f8b7904a20a42198c943066209622e7c5550e6d111e26c807f095e2baa12fc5451682011c64e8b910c8a108441484470892097c30084df165d108e30a86170819038e29c80e30b9e16742e8842290031c0447588e515822074555809305a115063818701084215044004ad782be37da256c4d9095a174c47d47838f161ce43c14ad38c4e073c564c11f0e1913b653884cb15110a3e15f828e87c713b41f145dd89c22f2214dc29b0bb92ab616a8ef093cb13a455648d98d922362495c1d5118d1f5e27087d6909714c408a457789d63a5a272c1eb125509f613e89e483af0a540eb44e389d2212a1edc5ad07b50a7614a8c5a84fb15dc13e411f89c60a7205ac29b023d01de05a807681b3036403b40b3816601da058c0b100ed028e0518076813b027403b40a5814a01da14ec4e500ed047e14e8076802f005c08f411b802e046a090c0170241005600a811e958b005408d40dd802a03722d7cbb916b904ce2d78d5b026634b24eac60513a9248649089f6883f3c7c20f8a4c955b317428e46cf8e7e1b3a52ac797037929465ae8b871449256e4ad89c713c20be4507494b9296259c03b4a1b93d217044f343cf87aa286c1e7479d8f3a28024a3c94700ba01da46cc61311b218ca513c36100361d8a50dc2531bc90c9e39c80bb00b60c9c6e58cf310c9279627187030b6a219434b8e93041e331423449cb8096040e26f8103173126b605d8d629267344449988630cd5250e3b285b71285023e1b4808e9317155409485a31a0202e4009460586da0344302495f8f161cc2068c645166212f40688de68c0b0db42a488230f8e1efc025802302070cbc2a48d45020618145da47cb8e3e29da1c8c32301aa0e4438587cb09d50e461918549191e2a84214895f02c20e443848eee92bf251c4af43918a922a842148c8f02c23bbc562829b053a0e424afce050a36303249bc0a11229248e05d8d68922b14f4649873706661ed2477c0230a7a245240cc70911de2062180c7010af633942898c5f0c7506be3238321035d0bc617889c513ee0c04507492193f20dfc506491580461efc05f40858aaa021225ec4bd061124163238321182a359c7b18049035f13cc5718233035d0a663848297852e0a6246bc3d5079a054c5f948bd907a33d2449c8190c4a3c8a445ca3714e627d46398a4891131c7450948858642363240cc6150c2e01da406c06118163aea094c1290045202e213895e856704e411c82b306d504a62d1880b02522faa405c5a3197d1ff606180e08fa71e84444479d8e3629c2389c71b10e1164e2c981531a410626385870703111bc637889c71ec2270a378c6f1060a0c044f046f193f20c2c4ee45939a42164c0bc46e3951228d44ec8a7112e2291a366c5e108522dda35cca6914d619e4536436d89be008a055c13101560db2288c4eb0c8e144456442f19dc60bc44fc4695926e1e2c35c46898142008a14cc2950532381420b433b889e0cea33ec1eb0a9a24ac39a41eb8c7e07aa315c53d0bc50a061408e5686db1d8c5fe836c8bc7147429085ef02be312c28541eb83d6008a053c0a700ed17263c18161179516c650d8a2f14d603a452f44bd8a8a19142108c27097a1ec22d2c3d3154d165e57887950baa366431485228b273484030813716bd15d6273880c8a0f0a541718b1f02a207e227bca431482319c6d144658b5a2d2a1bac37506ee0d4c60c40138e76004a22fc2951c71105e56b863487e70de45b58c791a290f9e3e9897087bb05b417a845e872f228c4b8402380461692181c4271c3d06e61b9884715822f1442d8b5506fa19f469a41658be605942f8413586c2009e3d38768804738b472280230e76009c3cf81b8804f04d438e8027147e39147a68645072e1b64065c0cb0a8a20a2065c6450a8a10845a080470891008e09a871d019628b40138a3f1c8a38b41cb86d914ea008c53e8f3f1d0a2f3447c87d506061e7c5348f4d110a2dc44f54303826a1c740138cae83431e2c64e41778eca05dc3b1414f86d22c02065c1350e3a3914716802707ce28fa013ce451c5a0e5c09a871d0046009c1948d7b06c21e846318a69082e297439e888b19661d9477d8302804f04d438e802314fa391471683970db21c845168e85004e29a448a879f0c961cd45cc8a1905d60cb44e889eb0872032c2de814f14ba172c2e481a102e607be39d81b984b216cc6558922834300fc4d4896d11e623e43fb8ac10faa21fc0ef8db5043e06840dc8506819704d438e8e451c5a009c534879f1732274448a8735065a27ac01f82eb0c9628641cb802314fa28b474289a912da24b439087eb16ae23cc47888f9037206dc3fb8ac10faa21fc5a88d9d1ad6087c0d080c3018e0d3c40c80e30b661fa43dd8a5d14ea113c1f9841307b9009e1cb81350e3a008c53e8a2d1c8a38b474285eb099614a40138a5d0e7a139c06585870b26165c23287eb11ea23dc47c8bc511461f542fb816d13a207bc2dd8a1913d610e45aa82f311ae33d2232ce2d0e7a0e5c09a871d145a391474289a912da24b436c85bd0b8a171c2328afb04e21dc408488f111ea205c5e2834916861b8a065c1350e3a3914716802314fa28b41cb84cb0a52))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25063028e3d06722c2c52948eb8d4e02440a5878b0e722f7c769842e9117297438e8a4a8a0f250442f4091829623ac048879f1e6a150c325409191d62a145458f3f0cf21914524864713ea012c0a58cc709961c7452c850713b614cc43e8209146e222c13983e71186161c04845078aaa08243578c2c871b0a5428383cf071a07e2475cf3f11d637f4322829091d72a145458f3f0c8a191c0a58cc710371c7452c8679185a14f426f8a49099627d4025810313b6178c01f8533082210cc43d88c3119a222a0a5c14b00723cfc40d87171801206e0a580391035052e400814b11d629ec600871d14ae14f45ee8e6c927b29ec38f8921141523ae0a588eb00462484694492394d21c7c50049218a7a2f72462c54d1af1052e0a58213118a30040a5821311d71c5c79f48c58426206e5f88f3e8297052c400cbb91505052e740814b1cd91e5652e86d78e3e27fa0a5c6450c8e1ab40a583d88bdb1c5c534414b82960eee4f9871713d5052e726804b0d8a24f44dc8a6514f6291c51a871d09962ec452b88c31192232c35787f710f6228c3ea8f4f13b221fc3718dc70bda06742c7858b02960eea362c6c50b1a1dfa362c6c50e2e28b2362c2730d8a1b5c1f386ed8e2e28fa36bc71713a11b1602580230d5f0cbc2aa8ba51245184657d8e7e89d3150c2748b2f0a42175c7764575942e29cc6638aaa881f184c2ba82d5052e119c213840f0199183e3548d0e879f0d841e782b487030e043f483891a85175638d8a048a3732a421983f10822253c28d850a8b3b25ac4a545978152337a0a0c9df142233d45074007800e38a45044007867227dc4fc8f0f13ba05040038a0c8283270c4fc814113f600fc01c821318de27fc5008a0702da14cc13985970a7a27f42c489af113e229c40187f70faa03bc0ca82c51b8d165e6378a070426280401c89ff0e6a280c3c58a0b0d0e0f0e2c683e6800f008c19c89c313ee27e4787876b124227744888951121627ec1498a010a660f0c29e8cfd140e1abc6e384cb000d0a4e011854d05261cd21e1c33913861dac49089f913ba0f0c503877111ea23e45e287d51b8e28042a187351406167c3cf881a87870ce437a42cf8a7a008a0d1c1c303450a4600e829105271e7c736429189be03f42a182cf165e14842eb82930522312c5a5429389be0b3c59785d7003a34e414983c28a372d841138576878703f42a18cbf1ab62e4c3088e2709590b3e64982cf09be150c69942cf8a861cd4649801d01fa0b3c1ef802d1a62218c0308e27090e35441e187691cd90b3e2a1801d09be1414149c5ad1cd9007626f80fd0a86084c00e8c9315b6192c2d585ad052234c431284270c5a0a4c285429189be150c59785210bae07366258eed0812142a00ec54309be03f400e8b2f0a42174c2eb85fb0456356c6258319052a0744759842304c218f200ec543039a1cdc26f84e308520b541488cbf1ab610241588077090e231436b801c8523150c27182d510da1cdc17588290f3e137c6bc80fd0426161c2ce85fb0b562f8444184090186142c15782b100ee00745998b010e8a06cc14886771ca2146c74082cf0ae3274438b89d88a3728b438b8a34859f0b3c263ca190e2e2882167c2cf1002211c2c88ad1148e2e544f941cd8a86137c0e6850b0a0a18943cf84df0426109c316829385aa01dc580870c839b1e7c2a18d7909be03f41098d3107be018c2d58487091e0b546ad857100ee131c2e985d70a36189478a870d0c8e0a4c1cd81cc898f150c26f86a31af2220c2638d6c81fb150c07e87c70326008c26f8d451b5e17ec2d58d4e81fb150c736879f0e6a008c3cf854307fa16b407e861111d632fa0e6c1cd0e89164e098858715fd09861308e74842726ec3ca85430b26084c30785d50daa1b4c2cb8cc30455183e2ea86c70d8a1bb4115860f02a6054459d8c2a8b27150c3ca8bd31af22ad432589bb0baa2b842c949bb8a8619144dd45938f0e0b6c2c94bf18e2e2a0a5e9c5d517be39b25e5c2db0732263c36a863c97933be44e182f913ed2f0e5a08c848583191c1604b9b8c2a03625c2c7ab17352bce38b8a18958b0fc45c24453885e2e2c229822a9357174c5c549878bae26aa4abc48d1ab923f618b8d588d030184269848d1aa115c608c8ef2885f1794579400f9c3a35fc007415792ae1d1c3878f7100462f0c3d486810f5610bc5e488fd158a261c5e5815705ea05b42b88749051e0eb25e5c7470e1e3dc401189570c7e39542e74bc992ae1d1c3878f710f262f0e4ab87470e1e3dc431f8bbb9926008a5dcc71714e92ed65bb80d905be185431e4baf8c86072431d42d98e120b6237fc1d10dfe338a562c7471cc2255c5af871b15892e7662f8b79931e18ea5b8c5df0bb608aa5afc3190de92d2e2d58bea9687122426b468194d21a045354b4187160e341154b2b852a3ac2562cf211405055e4e9868113a1046e26f85d31655027e04f81571589027e04f815702352cae29c84290a39240e0d382ba88f717c42f9847b12052c7e246840881cb1e8c0724b1d8e761d7a2e5c9b305c1153e2a78d8a8703172c1c087728aaf1e7c2ab4b138c8a2ebc589490596562412587c545193a10843d68449008e0cce1998d8c95bf153456f4007800e216a580cef317c21d140d3820f16f12bf6185819495f70a547b1870d0c2a01da578c54d15be) (ReplayFast.packedGroup 6 0x646cf42c78ba2394452c8a7d05a60b1a0bdc7a106520d841e683d502a60ef40bd42d38e3e283443e88cc858f0b1c3228a7d0c8e012c4fa80910e3e283435782d2858f024440782c685a70b4c4ed42c7926e27d416381fd13b6011c169ca3714e62a2c26f884f1492311c12e88c8858f27d451b8a7315162c3426f8f350326349c59989db109e371c524825d10bd0b067a689ca84bb0c2c01f816d0a66132c5ac882b114603c4654897101522d120fec3230b9d052627982c103920c84571870905c208cc0a441fb80ee0ada0a5c3350b9d02ae38486170c2a01dc6c2409182960244055802319261e5c3d087b31e7d071e19a84f4837328bc5208a6b12e2274a055c09104de008c05581fd05a60244353880b0372185c0e3863b084207ec03b8e6c83f7137c29e8beb12ae142a0e3c61709be14f410986310a3a15dc2178beb0a16071c2468047109e10220dcc091192607f416986a7101618d431b81b911061dec2f3842f1236239c0e382d5067106e60fe80910d4e202c31b81b3175602ac109803905a609740fd86ab0d5a0bac06182d70a9210340e1833903720b1c51a8a2b13c219ec36242c7858e27cc4f389e313d2277c1ab858d06e60f72163c273058e288450a8e73142e0f0c50842c784e60dcc1638ac110b631646e38a708373273c4c289c7121225244e489c51382335c13981b9058d152629e84df01221a9c4058bab17d610fe58f850a83fb02ac04886a703fa008c649829106130c240028bc1084617ec6ad40ab85a607ec12e814b01221a9c4db843f01560c641968549198e206c79f454992be1ce43c58bdf0f06172413c851316f102ae048854912be14f405545498296283438f8f3e887f26dc34a83090cce03e2169c09102960cbc2a48e5512be3cd20fdc14b01222a14169832f0a9228144af81fa85a7052c542821314d628bc35389d3087e28142ea8a830f060b4c5d9443f93a609740a58a85042629ac5178319065a27b413982d31a463452169c85f114620040a58a8504260244353878b17be1cc464e85bd0a4e3b9a12ec09102962a2c16986a704ba38aa169c09105a60c6413742d38122052c54582d30d4e29fc12e8a89007229841098a6d0b1a10fc4ea452b81860424053443f943a28c421f83570b2a21640ec88171bea1d2a169c3291dfd097639c878b17be1e0c2e4873105a607dc61f839904ba144c31d42d38f16324c169414b8ed6052c3158a89012226dc6638129054a169479885890b8214ac4ea83c703ee38f22d2c14b0c562a2409482a50ed602444db8cc70b8214ac2d88a1d14fe1acc35a89d50c0a26c449a897519262c3449b87a105d6011c19c8cb5176e213c47988f711f23d0456088a30faa32244938d9d0b4914ae0a5862b15122754302876b0122149c7aa8cc70a5614cc7988a43126e199e023884e8b63052c3158a8902520a943b589d50122130c65a85b10a8e331c33388710b0316045b54667812216c429e88288b6302440a5862b1512130c09482a50ed6275479885b1187e20a43cf8527198e16242e083c68c57008c3b580910c5632d458683290e2518ae3a3814b0c0a1dac04883a30e3621c429e87310f6a2bc414845b19e621dac390887082971aa40a58a830e2e32da28ccb3f0329116e30a841f8c2e01da137cb0d00450906137868b16a907f63da8bba83f71c6c541414b8d521dac04886a70252052c65a82410a8e331c20f866708b614641908dd10582072402487090c2e07ec0fe82e1035e06a40a44519812204a40a582410a8e1dac663841f054a1704023884f0d5232d47888cb688b71dac2d88e7d11f21f546e3893713d9107e3b580910482173c19788710e3e32da120cf310e3a32da0a5c76b012207dc438814b0e423cc20a5c80f01230244011814b048232d43b58f3f0a7a233420f42418046191414880910c8e090435489ef13aa0c2c3228f41007e1dac1d18023029604a41528cc70b8214cc0b6845b176e23cc47b8803114603c466885f28703227c479838088b7024412086a913aa19147a0876b198e14cc32389ef007e008c0a58129054a3cfc20f84df0a7a05b418583a30ed6192c18c8611052a25fc5b582b508b623ca120c0230c8a09041488a6a8483024432383a30046052c09486450ed63cfc02585eb04821abc20fc71f10e10e062e0853304da0e042358c8a854b29843548a5e8483297c2e08f50812323ac0a586a701221e0c1b88bdf0b7a1e2c39c82130252191c322842f185209045218a3b147a278c51f8a250e3e27ec5cc85191392267c0b68dc709d6217c31588a3083e0a9451c424182961a9c048878317be10bc614878b0e7223ac2e482410a322f2c30a8709133e191c36d8d8500ee008a36dc14b0d4e02445ef842f0f161ce447582410a32267c2758b990c8a1cbc2f180228a33109c28c86250c0109060a586a701222f7c2178c2904821e2c39c864711d616f410981290262161c4a080ab0a7a219439a821905d6245c36d8911140a277450089ff16e626344a889f904e6132c5d888cf118205ac0b3882f067615a236dc14b0e721e2c353878306e22f7c2de8213116a253c1a8886907561b6c47448698252216c42c87f7102e20bc43488ff0e3e0d1c53a896d125a164a4a7ca2d145e19e4474c71f13d628b421c835116aa20f447440ab8f161ce410981290155)) (q (ReplayFast.packedGroup 6 0x26f204cc2eb05fe06640ea808b010e076c0d980990c2e18540d6890f155a02c456e898505f2264204cc2eb0e6e149c027805100ce01a4035804d1e520754043808d0c7218dc56684110d4e14a421989991216156c4c2830505f20c2c4c6899101322652294c08b011a21ec46187170dca26e40f589b083ef07dc3d6899485ff0bfc1d443b38e3e26a217fc67b136a0ecc15c832f05fd0ece1d982ff930a14a433d89b5012607ac30f89b1132a156418588cb0faa3af417f85f48c3f0d843d745ab936207ac29445598db2024467c43b38176267438e89a885ff0d3c1b083b31329024e0498528858b01ac034806700a2013402787171e5107de175830b0e6e15644c241df8e36263207bc6130d6e305c3378481177a327a049c9a90e7603dc3098711136a077c4ca809305d60bfc17985ab0c562632049c0f70e2226d40ef89950cca26c439d808b01120b140f789a501260ec41d98379069e07dc533409381ee184c045808710b621743fb8bc5012507de0458089011a07dc33b86e71186232c3fb87d5197a0ec40cc85f586e6187a0fbc089011a1d9c3b185870f1601ec2e083790bea342475e41df9b9207dc4ce87211319024e67c809303bd19960f5863b8e2226d21afc411162903de0ea80f70a5219ec4da835f00521e7c0f789950de231b458c898c86bf14a439d80f70c2618ec4c6835f0c57264414a870d09ce19944ca830b0c55199639d83611b921f9c3d08e5d02ee04ec651435f83aa0be41798985132a0d7c01b87e68c7703dc177c2ef060a2644315c391130914a6027805100ce01a4035804d0cfa3ca207bc04f00a2019c034806b009a3ca40ea867b136a19144cc804b01ee0ea4294867c8c3f2d8c4c845298a4e23340f789a50a5214cc4ce86af130907be3cf81ee8753013c028806700d201ac02682c51e5103de027805100ce01a4035804d1e5203dc162c71f131903de33d89b50c8a266431f89b1009e0144033806900d60134794808b010e023407b81b303be209c56887f71056228c42e88c319960fec4ce82c51a7626e2162c08b0112372419889950f161e7c1d88cf908b21db403d40f78cf626d432289990c7e26c43098087011a03dc41387f71056230c21984110c7503de33d89b50c8a266431f89b1009e0144033806900d6013479481d50116021c0ef8cbd033203dc4c882c50752066431582ba8753191431f89b10e160b541d4887b1186187c4dc86650e52199a332c3310e3a26722d9c79f0b65187e045808d1a750ea64cc8613010e023466584330c3e104431e892f00f61a9c60242c58c8a26640cc80f71322184c043808d069e0b14385870505aa0aac1d48ccb08660fc41fd841111c6267431e83ef0a1a142c2a686650cd21ca46e58ace87530d3c44087d5075226541b0867c8753022c044837307510b163228999033203dc4c8863f1362022c04380890c560ae4194832f0e5626544c2868b110220243ea80ef058a0ea2345c99919960fec4ce83310cfb1c5c4dc462b9332184c045808701120234054862b199610cc1fd861f0822267431e89cb0d4e2614370881301e118ae05480870112220440480f1130a02ec01140f78116021c044808d052a2d8c54b831915ba0d3c1b8815d0572030c31584110866220440487d501de0ea44c2899501ee2ffc0de467b809e0144033806900d601343888f288cdb100428546678c26109c31e851d15ae148231dcb6519f118ae309863d1bee0b9213ac24504e9175606780a68b930a545ea45b180ca2f8459e45ab8f3e1cca19bc337017635646a28a9d0a1604f43aa45a590761ed43a045958f4e24fa2c4c96700ed01ee477807a8aef137c39d8549852a2ae204dc74706c2117c009809a89eb2f04002815f01b913ce76780a686631cec19843e18a12142c1f08408880f101c5e644d98166142a163c0190c360b1a25ec73d0b461d9a258c0b50e1911a63da8c9c829f053c0bb4099968202621abc4bd08422dd4275433589d61c32082c64509be12f203dcf3500f63d341ab825e82070a5479982d48103209c26f825c80f7012c03d85d114b2040c79a407b804627d452489db007e0cd453985330a7a137c03d80810a42375406185bd08d228dc0b683c31006227c0828a73022a2a2a234c53d037a1e8472843c382da0c2c077408180f6137c21380b50786020455c873b1ca10f0e03d810583d62d7c664407b89be14f41e1807b1baa1484076c15f189608a203dc3c313ea276c51182f9149200fc19a807b01da32fc2da8e5081db104426f853d14e629244ed853307e212342188beb11021fc40548809114203b407880c302da147c51b85bd17b6326c545407b8822137c29e8a731492276c2998587197e2fac1f88d11015210c4440880901e205b451b8bdb010201ec3e98104878707341e185871a5e32fa0e6c4df0a7a3754290815f03990f0e4fa89db14460be426f853d149200fc19a8a730a6610441ab8a8b099610cc44087f11012228421384090a1602a407680c30a3e16f464d435783d63942169c4d305a50cd619a8ae115150cd653e86d901021c5c548879f03de30b216bc1a7032d0b4e2d58d50858f19b433984b708d102067288a7d185a0b1c3cf85d114b215343e385d114b20b1c2a6879f0c9635e42d68f550cfa1c0438186a30a0a155c6a8848709b234c420480810962) (ReplayFast.packedGroup 6 0xd2465d8726843b180c3c4862f05d1026e388844b00460efc04d81750072138439e85a3097a15ec2c1834f0b7a04247148a7d06c2048e5168e85069220443f5409b877e1c4452e802309c2112c2d1873d0b0604242bd85bd00721c447148a7d1d9a1d6c04d869b0d320d1425286f310de2a4c5168e850fd623cc4788ac1166e205c1a68201024628641cd82f7164e06cc1318b708247149c14a8b35056d026e011844b0e7a026c031848f0bb9026e3888a77004638a4766875b007229f449684e10896168c39e8583021215ec2de87150e1e1c942188a690f6e0e8c04d823b00ca21bc54981230a4e397450c8383074a23c447b881711460d341a4821d06b6214c0fb84c908ea17c204dc5a30e4a019c04d80bd1ca6365415e82d5064a0f7c2008651189110c60118ecd09c2168c39e857b0bfe38821fdc5390bb1061e048818681f703ec07a850a830f061c54043d596f6029a1e9c11306661ddc478881706990f3e382870316f6056405343b3860e0bba1d4ca7703d629ea026c2cd03cd00be026802f0b250e36017804d08f50e06026802f07010cee026802f06750e2602683d286eb00bc1ba4165805e0592138c02f009a09c21b7c04d005e1732089c02f009a044a1acc02f009a0e221abc02f17f10cce026802f0fe90c6e01786f8860f00bc3e042ff805e1eea178c02f009a2a9a177c02f009a1fb2166c04d005e1fa2162c02f009a0d62037c02f009a01ba152c04d0f9107de02687e480af013402b41f1809a1f820f6c04d0fbd079e02687dc83bf00bc0268afe83b7168c75d88791a0106b6200807683372f846208c3082fb05f4282419597c2152c628417d8d0210220a7c5e105c1025616a82950c7a202c04a81ed03ce0af2070c0e10e4a10bc6148e6081f300e41b087390f22053a077cc3b0b820a92070cbc1004502b616a82b4812f0d841e781f1012e1c1432640998aa6024c71b408d85aa1c2c2a9808c812f0f5411b81f081270b54385808d817619b201ac5d30bae08aa019c79b004500be01789790e2225b2018c4210c920c6c2878a9f16ea2e6a017c033005e00c401a896d011a32744ae80971292024c4ac8099129a0c2c05689610a5a0fec2188881101201b41e1819512d22b844ba40ad8126256404b894901322534185808d193a2574019802f0a7a137c4108975052206544b4825d104d026604980971292023464e895d006600bc01887410c8e144448289511926255417889610a5a02b44204093811a2c5c4b6894d02fa023442489510132255418f8b0b0125026604b8949060a349440f8aaf006600c41664097811a2e644a8871f12d90236019802f0062025c0f587a112ea256404683910b7625544a682f3032a2cfc166408d812e07ac4ba808d12ca04a430988e512ba139c3d08959013225a40178031129214cc0b68c69110220241e180ef129a0bd44828954811b025c3d089590f1626040f5809912d200c42e0819b035a25743228b8f011a097c4a880e112aa22141ab8dd7109e03e2046c1ad12ba025c3c58981013225a42e087a112b200c41c88f4d011a25520d6c0970f4225643c5898103d625d404c8969006600bc0d68949072216ec4aa894d05e603a455f8194835b025c3c58981013225a42e087a112b207ac4ba896d16521c744a680a112c1066e4b6817d8a7a1c744b04155926632fa093c64519ee2c4c58740998f3e025e4be871712d9024e3908960811b03844a8408b852a07246f78315068226cc21182b6811329840f58a62810f184c1b786470d9218dc0e186130d9218d42178ded1c2a0e74011404d8cf626d402689890c8e021c4d2854310da0ea2043c67b136a0b3c33d89b5009a262404383331329021e04489b9009a262433d89b50c8e021c43681de810f0e8c2f589b9010e1dac33d89b5009a262429e85a503bd022602689890cf61a244da4087809a262433d89b50c8e26f416289b90f162eea035c647161901a609381a5023d019e14a83611c71013e26f85551922241c0aa817c809b0ea40ea804d0cf626d47a682ee809b024c4c2804d058a26e4027808b02521e843c5879f134226544de83f3134901462008504809b0134027c67b136901362d58985009e01ac0288069009a019c04989310116023436c8091010e265404486e101320a544c88373130a0b5446587d51b8e269421384e8811319e44d4408781261b64048809905aa0f5c15081db009e01ac0288069009a019c49889450116021c0448901011a21242938f290cf206b4370819b1186200c38e80f101de02bc04b87c483b702640fb898d052a26440ed82f91309076e04c81f7131a076c4da82eb03aa156c177c9cb004507de04c81db05de26d20edc30705f6263414a89908133013c028806700d201ac0268f290c76024c027805100ce01a4035804d1e520bfc0cc8099035b013c035805100d2013403389310116023465e87f711861c5c4dc81eb1362024433c86e08133013c035805100d20134033809312623ca417f819903aa022c04682eb013218fc32289b10122266433c83b30dc2263446187f70e2e1c744dc899d025226840d68735199e15344c283ed05f226541c68990835b022c3c5879f137a26942e08c1e81330bac027805100ce01a4035804d1e52024c399873703ee149c4d28099104e228c22c8717137204a43c589a10b82))) (q (q (ReplayFast.packedGroup 6 0x2742091c7390046137c7148711017636c45df89eb061a031c51f8453011a100403e891b057604740c584f2818f2e7c29888a4813f1c4453b8e290e4a008c3b58b830f6e0cc453a405b8e2229a401184df1c5223c447b882f114615ac5cf80c7021228fc05d8db1011a100415d81a709e500a63888023002a16b45348e290b6a002443285870136157c22586d91c0629f42ec8029145a027c02d8a750fd623cc47b8b371146031c29f8123177e0a5404989eb125628fa091c02301760aec1168ac6818f031c534405b8432016a063c9d112a62e3202dc09b089a1c44516892d0e1e016a04fc711005228b401180150b5a38a47018a7d0136157c2ec86d910ca08642c3892d0e1e1cec53a844d00b7048c3f5835511e2079c02b882f100a22ec2b581df0d1a04441ac865c80531c4401180150b5a38a47018a7d0136157c2ec88650b6a0024143875f0f4a1c1401d8e3713d627444a988d706220c4c02c8a18802b38a404d855f0046005426f809f00521a64161875f017a1c1468f85791cb2143429d82a480531c44714805b06c2008c70c89d109be031c014852712a614dc28485051b1228fc0ca8401047601dc03384f4818f008c26f85bd0bb20fec3d385050c0e123c25684370a3900a63888e2900b629f453b8361004638644e884df018e14e46c480290a0a1c1453a848f170600ec47989eb166e2d4a063c7111c52016c53e8a7706c219dc0118a69018e286472e845f017a08ec01b806514ea3cfc6a38b830b5e28fa064cbc516b9031e3888e2900b629f40118e1913a20bf459187111c52016c1c18a7c813f1c4471480231c32274400a8677013628b419982b91432087404f8009018e35c453489531cf205b43888a77061e24b44d387270b1e236c46988dd11be2f1455788a30faa0b2c12585f7075a0ec406482210635031e3888a2d043a0ae450c83331c52008c70c89d1061e137c00a8677125a026c53e837f093a2d5c47988f115822cdc40282cb1b3a031c1a285390d4600dc53a8f3f08a2113c32e824903020eca1a2c9d1061e254c393421d8e2238a40118e1913a200541348e0314d2254c10e8a7c85730ccc3888a2d1c52008c70c89d1002a0d1453e82b904d229a44a9821c85731c4451683451c520a5401184df1c321c9404f82b90e1a3afc1ad87b71ab614e428289870a3a35245c98f3c8573002453b8a7d0cee1cec3508f3f0ede08ec47a890d178a0ae21adce290e2228b404f8345052a008c26f87250e1a3afc3db8d5b1c120f9420f43459c520a5401187391236380c1a2831d863a10ba1a2c7111c52008c70c89d1061e29dc04f80091ae229a40b683bf0a7628fc5e883eb1095027e388802309be38a42478eb9013d0cce3888a2d1c52008c70c80150136157c38a85bd0ac20ccc14a83970e72246c1a2841506b600221a2c7390e2238a40118e1913a20c3c6b8876514d21e3453b83bf0a7628fc1a28bd0877f008c26f85090846147a1cbc5bd0046137c2ec83fb1ab614144c3851d17260f7c304843710c50cce04d85670b7a1c44516802309be38a470c80150abe0ccc1cb87390e9a17641fd8d5b0d462cec305815119710e5e714809b0abe1c443b283970f1a38942ec43978e22286404d85610b7a008c00a8bc10e2229dc71480231c3227441878a3f17a2234c46e881d114625c45348d5b1ae202f453e803706fe32dc3b8435b8e2229dc71480231c32274418784df091e351c2828a3f0a722f445348345872e2372199c7111c52008c70c89d1145a0c3c1a780091a1a351c1a48a3f1c1a213215ccb8713d50a96431817d847600640d540158e22005439c8a7d0e7629d43818e29004638644e882a5026a14e45168e850a0a0c3c15c85bd11f60f7c19987a307b605f2199c70314ee368c4798b3715522f4451f42b98e2228b4187873914fa17ac04d873b14ea1134227892d0e1e008c27887eb11e623c447a8b37105e2f14091834f06a60d541c4846500ae223453b8f3f112a166c5e8856b099a044413886e482471c4451687eb11e220bc40b8e85125a026c15c8122854b1c444e8809b002a1cec53a844d089e1ce453e8e29125a157c38a870f14d217644a9821d07460d843b487a514ee3cfc5c188f1102e20bc4028ceb051a0a94199885106b60bde1a482b9868e15940ef421d81361c44516830f0f7a2daa00ace290136157c38880230ece3aec1a78361145a00542b085671c32351c4e88a3f0a6e0c3c10e8a690bb22d9c53b88a512e1087638880231b7a29f47428344802b1c4471480230ece0d8451687611d761c9400a8e851c661e3c5b3809e814b154c6c5409f94ee29a470c89d112a605b41878d47147e2294425401581361c44714876706c228b41a7892d0896005453e87eb024623c42b28817105e0d1c10081df14ea184c33940158136157c00a87111c52008c3b38361145a0d3c3b08ebb0f1e2d9c53484df0e2229dc714844b0046027c201840505aa28fc29880a313a202ec052872705d60c3417b82b913d628640d285d4814b026c46a88dd102e228c1a48565173d028e0b6830f169a2f4204fce290e22008c282850d0926149c05d84bf13a205b418785070759005e30d8672802b1c4471480230ece0d845168369069e1c94084811d002a005c04f80a502b6056405180770a12149c0918e33043a286468682f7068b) (ReplayFast.packedGroup 6 0x16d46c58405009619447128d68835b026c01184df060614840d682950b321c320d6c09b0046137c18182a7035a178a181c625060506b601182a7013602cc0d685ad09be13d45e080050c92057c6258ae5121e1c3419e861300a906b6199802309be14242828767091e34c402981ad0bdd0cce01184df001216d46a385090bc60aac5d0430d80ee1422156c0230b4638820a4c6130291085601180630b6a004c10a42a79cc202ce04d844b0046191432380b31396008c05584df0c221c3416a8427019a100c0e640b38136191c322802306320cbc05984df0bc60a9c18141fd9652158415640b3865e0ca404d863f0c8e191474080b3031f1c5c51f8a2d13d6274401184df05220c32059c09b0c7e0ca4740832f0c8e19140118a7b13b228d44f98a4709be0cca04dc09b0166063c0fe87370f7e0ca419782a5068b0db418d89d904be27cc51a8a7b1d02008c523833385220c9e0118a7109da097446488271762187443f431b9d02008c38b89d113d628b412f8291147e0c36534825d0996232442f8bb10e9212ca152c32f06521efc414803d043907f6167809a831f02cc73641498d9619d207ac76f00f502ce04d8023029207f405980f48297281c38f83a881f727ac38f89dc81eb324c0508b0d0f420ce2059c0230136151c0fe892302920db40f5844b0aaa052c2e7895f0e620bac03d80d1060203d42da85a310ca1e542e080b30e1a31343d884270812136407d818f1d260a9207ac0d10046155465f85090ece03d4290842718790c0606880230aaa1d6465f850910c603d45d442bd8ece08fc43240b380f6008c2aa891703d61c2430b86150c2602cc0948bb70a1223cc4788587158220bc63a80c3014e04242b5879483fb026c01181fd065e173a0fec09b03d6097c0fe836d01360a9c14b870c855b09cc1f342a780461c2430b8615015601dc15385b510ca10246cd872d0a150a9e01185090a1a1cb4431876083fb1a2404d414986da026c0f5802303fa130c15386111ebe2df46f7834100921e2c5f4826102910a9e1b6809b1ec6130c01181fd0a8e07ac3a3844b124606bc023884f192614f43c587d700f6092c38f83a9145a27444f5843907e62972125ca03140e27e44e189dd13f627fc2e08b28835f06bc6e8804882b3256c5368a3d1ee6273c51589e9007e14620a2c3391619026e04d80151d35033e30a86170e120c5c06781450155026e15386170046185403b86130e121c1c2258e61002a0ff453780551466026c28685090a7e14ec4eb84091a9205b40308dcb0ece0d3c0ac8a1f06e60bd41d6885b10b22b0440b824b16a1056630a86170e121c1c06c80a702b2047401c889706021eda04dc0230c2e185403b87090e0e16d42d185b710ca002440c82bb0352026c19e80d9014e04740acc6170c2a0364384870702b2056c17486310a49026e30a86170e0e008c6d88ecf1662357202ac01514de2a042258a791272008c1b0875f1b2a39744198a87064a06ac33180630f7212f402a858714c62a3c04d8187018223c4417880503be2b2a153ce610896008c186870b05aa0c6c15e82a7055a0a5c1fe81a910ca3aec00d80090046143475d8ebf07be33cc31a8065094a203431987b686370b5422580230806109c06642bd861a0b544038e61001200541868295143e0b54385844b004606cc18d82bd05d6202c213829707fa1a9c0668325065629bc2008a33148a178c58884fd108e3aec2528bc50cee2d74543431b861a0a5416a844b1cc2008c05d870b0046109c06684010a02178a186c91b00450bf606289d6857318342fb42a5850a25ec441426b8c2a3762126c5b50d321014268424b8a560d22124c2c30ed2219414388d683b30d8400d8a270ed21c142da803a818329bc2de85c1107e2dfc531403d8e2e0cbc4e88329145a27ac50c802315be29a4649879314fa00f45e085bd104900f638b802306520cbc4e880c115be28b45348c930f2629f426f82eb0a7a0dfc57b81d902da28fc299803d14ba17645a7403d818228b401e81570b2108860748b89164d087639887a917f6020a0c0c49f092e10ca077c7f303e103861ca896e818f044c1a640158e1e1c4400a8a7a813f16bc5c1409b8abe1704077876e80b72dac4fa40558e72008c3c880550ec6010e2da83b4805304e41b540158e22008c00a85ad14d2219410c85b50b0e38a404d855f005229dc021805b013e29f407080bb0f362efc72e8a3f13d6286417d80c681c31c445348a77125a38a401189d112a603840b2829500762d4c4f5416593a2390c50c412382be2b92070c8d311ba2074451824d08d6059204fc0230e22157c714805b0b5a29a453b85b5001221942c387390f222b64193823711ae0bac06380e1147d016e26f85ad10ca16f42ec8739106e1e445518ad9064e1e14292851d02e208ec57284ff1b29010e388802914ee008c26f80150b5a29a44328e290b6a00242db8587013628b402d85bd0942170c021809f017636c429f851d0a3e0f7c76782d51205027e3888a2d13d60c3453b8a69125a27444a9816d0a6a1c9c46e88df11461f542fc83750965010e3888a690046137c71481d5177e06a44e88953121a0c3c0b687271432237446f8b5911461f544b8826b147e0b3429d8c1b0fb2147c15d80430b2d016e3888a2d14ee29a42af872500b6027c7198123134e)) (q (ReplayFast.packedGroup 6 0x29b44f480cd91da29aa027c01d01ea03f4477802305220bac194807b004a1cec0488b33182223d45e28147036623dc45188f1100a23cc560873d0e8e03b421484270a7a1c143818701019a31d40618b3b0b7a17a403e8285022a02f415782b100ee065c1008215081214142c3804f13aa290c29983c6809f06e4565804f13d5051e3e780cd02b10456011853d17d6045428540fd81ea008c29e80250e0a1c0c07e814701420cdc736414781ea181407e80250046272c73680fb124601a439d8739154a024403d84ef01dd03d60f580230a7a39b467e863f054903b6011853d0e0614840e680ed11f5013e01184f1009e24644e38a25145e28a4515803f0a66170422684cb170623cc478887b105e20141ff8ceb051a015c435404f802a008c2788bcd04e623d447c8bc50faa2e1c3728cef0e461fbc0278c8114d5013e23b8bcd11e2201440b837904e60a3432c834706aa015c5a4892907e6249200ec0230a7a00943828015003a1d1c0f5873b0e7a1ce405082090522024403d804b009e03d418c864b0e9e1d4465f82b507e206640a0893513aa02244f78a3114fe29b452183f3007e14cc0b6830b04ce14bc1c04141828229044f18a3f144a319c47641418282273c515840713d105060a089c1143627b44f389e10a662e0c0a380708283132c27789c7145a28bc2998ca90cf2266c64a40f581f6248c03480ef09de052a00ec0231cda050400e8157148e0094011853d1cda04f406a89d914e214cc53d8e810e0624141dd8327146a295403d80f51c9a02445418b5d118622fc43d881d02f625da07ac0230a7a00943818e6d027a03544ec8a7b1d0224141dd8327146a2954538853309da194c3a18a650afa03d447988f710f6228c6548ac5193503d603d83bb0a663a04736831901ea0e141c3877309460bc41628371106221d454b8c99039e1fc455688a107ae322422a41579cda008c0a0801d1d02009429e813d01aa1c0c38b89d1147e29a429984cb120a0eec0c7803f14aa01ec0ab874314ba17643fd889f113a228444d887b105e2f1440e8181195233ac66d8241070e11cc79441578996055c53a809116ba230c45f887b103a10cc0bdcb83082234fa0a0c0230a7a39b431f8828827b1c0c59d8add160a14840b08b2c826325ac2c44115891a34c40e640e78cf228b2057c7a118d602ba066c1411439026e05d88650eba0caa038c4cb04b5015627c811e808717945c5402f89be340a014c4df0c05009600a80551d36008c29e80550136191431f8647008603bc736844b004a0a4c39a89230f1601ec0148391005d01a651f871f13f500be73680230fae092c3ca871f0b022742014c293124634a40a580fb0096245c7878e6d0e6a1e2c03d837f04e60ab43ca80e907e623cc47c8ac10faa31d467783b10186126c4e140258086015404d8e6d0c7e191c322844b00461cac01487090e1601a419c80cd004a248c2d68130804b015404d844b1cda010c39580290e121c2c32386450c7e01a419c80cd0166024448b802311c21e5407780fb1a52052c07387630cee2e1c46188c1117e22b44178805103a009432e80e900f600bc2de8d8100e20e741cc40ef945a1c7c4fc40e7869e03ec067871f0cf227e47ba859e819f28fc51688bd1ad503360118943027a00dc117836a80d31c2c0118e6d11c21e5419180b509ca248c066894317fa0f8409c8b608053026c02a80231cda1cac4708795008618fc323864500d20c8c56984e512460334309894315722b240d88bfd032e083c13e802916d9033607d8d29029639b404880b3019a19dc2b986790ec62744516834f19ea20f464140cd81f6033438f8a3f13a228b421c84cb0a6605b41f385610571033650189fb138607f44fc406981360154021864700d20ce2059ca050e3e29d2034c02309be033a021c055013639b432280230f4231ac02182cf0412137c5d085e28087026c31f80551cda1e840218645059e008c73687a118d637241048ce100d1010e011876300861d82034c70b0046218c605850b044e027202ac02300d214f402a40af82f6039c11b886480ab02cc034809b002a112c01189d709be14e429d830314de291402a870905aa0a540668a1f1cc213f4280840300123aec75f8b810cee2a1c328801b14661edc17a8ea5012a376c35380c316ba3c145a840558046137c029801500d214ec522853914de026c18180b313ae24e429382a109e21c3473086150c26189c311845b00aa28cc0b68333022a200c3fb81f301b20a9c1a082e905ca23dc47c89f106e20bac45187d5007e03c46838479043e03bc05741f394de275c519816d143e0f1417a8643150e132c2fb88a70faa07cc1a78b3886670054537802309be112c2de80c10a4a2a3c06180d90072380c3c48a1f14c62a1c1b882f50ac22bba08ac8f3113e29bc4eb8a3302da008c26f870d08b6014c52282a7078a190c08a8a86854f008c26f870d0c4e1854730805301b20d04174865106e2380c3b98a8e835b069472740b380d214fc0114093852a23f2034c09b002a008c05982a7035a02ec6808a6300d2287c1b683f71a8a142c53785b510ca002469883330e12024c19589f10ca2380c6e6875f0dd62a3c519863d05e606cc110432b8656386a199c1ad06da026c067c8930e1901a601180bb019e0c5c14a88fd1cba1c34004836900d2) (ReplayFast.packedGroup 6 0x39a2085c63f01ae00f601e86f481c7005445c4089807e365c04480e281f329445ae89e281e738a474d40c786c2006c3b340af8b6e0b0a04fc5b510ca168c39d820f058d025e383850881131fe4177402591161dfc53280af14be027c5308a5d004a279c04b8a290112084c52d80910e3e27fc33c82730dbe232c3ea878b018e28541b98dc705822732063c53d0c9502be044877f0016299204bca5d013e0094044877f14ca1b5c39c8213151a02bc04b80f8813f29740f58bac8113027c52d80c7013e296c3ca8023118a022404f8a5b00f600944f38a5d145231f44768a5f0b662eb2044cb6901120d843ca4089813e296c03d802513ce29743928a2918fa2da404488ed14be07bc36b40c795c2298204fca5d0e4a027c0448bac813f2da46298a4b013e1e845a38794810309cc04083ec813f027c50a807b18fa28a46298a4b004a279c52e879511da297c39d84df0c21027e514807b18a6292c01289e705e60dfc3ca82c1139a0a3c6e340978e7607ac3d0832906c2025c12c813702ed01ae3ed82ee80af191c1908189182a3d8c0d740258f2a314c525832d00d5007639c8791185209e44438eeb0f09005600a8025003a015c540873b1cc1015e00a801d018e291402b80250e0a1c0c0118e6114f23a6c39c8679151e1aa404f85390b5a307428280f3179a28cc09a8863091e00641ef803b0cc6019c2f140f380ae005400e8a79004a398439c8a8f0d5223c44028acb040219e401180c7148a027c29c87030b5a14141f888f3115a18840cc88f5178a3a6c3518c1d07fa1b7436f84bf04ca1a94085848f01e604d42de8db68217008c29c87030b5a14143518c1d00120194204823f07be1d342f180671aa103ce02b801d002a009439c8a8f0d5223c44028acb040219e41f888f3115a18840cc80230b5a1c14380848f080604d403b8a33032e354c0e189f0813f1ce454786a914de20fc04f4027876a009a063c0c7004614ec02b801d004a1c0c38080151cc229e474d873d0e7219e45478bc1000a108432486a90b7a057c06189f11aa628cc3cd804701e606542d68d5b026a312c11d806681e716f4547864913e2354c51989730bd21dbc31e84af11e606cc22288ad15820fc431082d10332019c50f40c7803a009438080231cc21cf439c8bc1000a15047a18c8680af005400e8023004a1c045438057011722645e080050c821b040854057802a007402b8a33150e008c0638e9b06c2022c076c26908c9022e00a801d00ae28cc74d8023004a1c1406383611c6e2a1c3d287030896076404585b510ca1d4c1438c3311ae0c4c07680fd0bc613fc2bc81a701e503f66388629134503ce381870107de03cc1e883cf1c22317c31e40f38e0a1c0c5f9812b07a903b601185b50e0613f469885e281170d843d287050e06008c1b187690d320b0c05e85790a1a38fc0d54057802a007402b83790115038e0b6830b078637ac07840c7803a398202bc015003a015c045ca8f003a009439c8e6080af112c011805701c6015c3b583a3002a00745438653004a008c53187450f46022c063881711e21fac2d685bd0a720ff459d860b01e605445c940c7802a007449c8349068e043c08880c5840a080c19d408b8046007400a834f06a211941348a0880af005400e8a87127229bc06289f1018e298c02b8451089a17045b588f111f2205c41787d519d603f41a7835306a207c4504808b040a081c19d830702ce053407682fc8117005400e8939089a079c228834d0222044c19d8359049e06ec321808b143d015e00a801d018a0094537876b0ca624e401184f114c61d142278451089a17045b5874711e223e440b882f100a33ac07e835306a20e2402b88350e4609dc1238243040a0f4c32e861d030503f600a801d12720bda063c01d018e0092062c01d004a00540628a63018f1cf473040c5803a00545378939089e114422685c116d623c447c8817105e1f5467580c513ae031c07680fd04060d4c1a340fd83ce0b341ac8205049e06d41e940ed803a009400a8a6f0e0a008c0b3811107620ebc1dc82eb069e356450440c78b822dac478882f19d6205c00a801d12720094381802304ce09b419d8111077215ac50485871c2d031600e801514de17045b588f1105e33ac47c87d5102e1134228893907e605b46cb826d0676079c088814d069a031410382fe803b009400e80230e020412027c7a118d500760278e6d009e23bc07e80f5003a008c29e80250e061d1c39d873d0e72024403d80fb0522248c0348917029602cc3ca8bc909960e0c2268451180a1f3c57b86790cfe19640db8817125a031a027c8ef01fa03d400e80230a7a009407682910822045403d804f119a0eec2638571028205ee3768a4682830f64011814102af0be401f8533086621dc40e8aaf028f07941d241419d0213b426585ec809f045403d8023009e2c2c012801d01fa03b420880f5052223bc38287b512fe1cec39e874f056a02446088cbf033223cc1f8887b028227544f78a6d148614cc6744115804603d414888ef01fa14f401287030e722f741dd8e8106360452027c02301ea0a4447780fd004a1c0c194804f0e720eec740818f022b291c53d89d9064e28d2027c329004603d414888ef01fa007429e804f1d02063c041404f80f60ca401180f5052223bc00e80250e762ccc0278a691456)))) (q (q (q (ReplayFast.packedGroup 6 0xc2c38c8c59051e2932117c0ff03d603343ce810b83d6003c18c810a819b03fc49180ff14d228ac117807b06f2089c4f4821f01be1bd412f8a6d019a056447681b314d6008c29e8b0b09be073433387b50e762baa066c02301fe1bd45368a69145608bc03d8379044e27a458584df0c221ed439d80cc845f03fc1148b0b0f160f62114c0ff0b09089e07f802301420f6210fc21f01fe16ec4e7421f804603fc4e782c1042703fc491412782220d2a07fc02315be03fc10f854d0426015c6c68647012e2ccc175873109be0a4421083090d4e049a10fc54d0f7d03fe07f8290838f275418589ee81ff242c07f8d27029903fe48584df038e375c0a640d181fe07e2064c0d10191071e56f82911216071c107c0d10671073629e84df041e142c20483df039908762f885f3099610ea0e3cc9d0c8a1eac0e38b0e8437124444842158922120c337420f8a7a08a202bc08500ad07f600a856883e70dfc7b68d4083e301ec54741ef8c2a036417441e980b627820f2c6ad1da1076623c81e683a70a5400481d716b5070e1bc8357074e07b410d8346837b02ec72f41bb985210ba001c7390f2230a400140b58c26072461b8b4115aa2c1c05a80db1bee329a0dbc7991b0e10bc3638c0680071e141c98003045506d614a8313053a2bd41e580db03f106c6189829505c106be3e682c880a3047c028818c82eb0a2419283cc804b00940ba8a62833f2f040028d5b0bae312a0a8c313052a2d041e581f902a22caa0cac11f16360632099c0610a7204ca0c6c11f0619062614483cd085a34dc0a98c5e82c30b544a5414594323a7404bca19111228640cf8a11031a277c0a28a1d032a283c04b8189138a137c1ce8291142e09740b08b2910be3c1c2de8dc71c2a2cca0cfc195031a06243228b8f0672067c0f5803d1441067e0c48195031a19145c78339033e032a0caca19122e06544444097812e3cbc5094097922e025c0cac3290a7a21cc2634097828a065404b871914260a440cfc0970e32284c0c4818d008e05320cac145031a06240238f2f142605347978a13028a28740c689df14322bcc5108a17141e06244e28a11165214f426f85bd02c2147c7838ae51b4905160c6818903d618fc51087191426042c5c28144831b1a242634189922e008c1608023031a062439585551b190626011855503121cda0c6c0230aaa1f1c48b4189865e245a0b0c4cb04ba23245d840af95da219411a80af1b9a2ff40b080e11d122aea0b0c0af05b60624115816105450626363855d0dee190426b41839d521e020c0c0150cb501be037883882ef191464e854508421e4c224416f8da61b546ee80e1045630346f884eb123e300c292416981c2059e366842909d62ed4292415f8d922fdc70a86cd09d505560c68c4e810f1514043412b801e1cd409580230a0a1c0c08f8765055e04e4113412b801e07ac0af873b02560554358840a82ab003c0aa815f8e6a1d943b082af0272055e5b0886282ab003c0f5873b02561cd40aa8769055e2d8461e4155801e13ec398848f10c634c45b0864b0bc504ae09c8c0b0ed1041661a8487088d025e007809703d60412093c543042601ec59785210b7a030c5e38778820b0a4401140978aae003a043c12708d1020e35387c30121003e0078e4681030d640f3400f801e29ec0408a2116be39a2040c2bf0102003c31f80870a7a0872040cb85001f021c007853d0102191c44289151926138c14884f517820414002840d0bf6025a040c53d010e003c023812b029a0a440408082829b213c5e08b910c8a17f2040ca35151227cc29e808713b229ec0078a47052229c43da80810c96067a095c155063e2c3409584271bf218b405a82e08257003c0438155027a0c7c586853d037a2764023814d148e0a44538853309da137c53d88fb0a42057c0ab829b01b21854095822b0bd207441f186671eb504ae30a89f3007e355462281b307e205bc095415787162ed40b48b40827b0c7c023814d0522137c29e8611052a02ac09e80db03f2055c47d816707162ed46fd81698d96260a0b3c53d01b6055c47d829519820c7c58681bd09be3acc14d822b01b231142018e1306ba01941198e2e82af37e44738a9682ab021c023814d052229c452384ed13e614f44ec800f15222884735832901ba10440ab40dd89be23ec290815f01b90536695884e8283014c03b4087810a021a09bcd490e19045625c82e502c2263a043c2c11cd5003e00780871e9a39aa086c25703a5021e043800f00460326210879304263754707884f0efa23440234087993a003e043800f0191037606e8eed155903263c982130c7e1afc6378821019204343808ac31afe179c2898b9c821b1f4431b810d0dfa07a40b440c98f261afc4108aed0f0e144c338400f810e1e4c00787010c7e20843e886710d7e3b6c2898786810f008c5448a47022a29ec1098a7113b214cc2768039004a24f451a80871506024472686dd1182232440288a300e2343a043c0870b0e008c30986c90e7e0552043ca89148e084c538808701223934064802304260454450893d0dc5021e011811513b2291c109808711421b3c3714087810e27cc01f8a8914f6084c538853309da2b443f88433082224bc0d9812b12422bf451a412b93e6282c0cf830503b9045608a8d4b1469045610983a3004602140258a7b0d5e) (ReplayFast.packedGroup 6 0x169c01241938bbe00920c7c5db00490636233802483171184012418989ce00920bdc4e1004905de39e802482df185400c8427082d05a630b84ba812b1c2404a41638dde0fa2082c325031100b6016810481fb018c07e40718a6601c2015c08d0055057e03082d282b312b426e41558a9616c20a7c31d02bd053618b81d28297185465341478e7e236209ec54b051504ae1928dac825316d46a3412584fa047a091c95301050466384861703a207ba079c0bd00ad001e00380f28183001c060401d800e0072085c0070789041e00381e28203001c12a40ff800e3dc207dc0071d1503e60038e6081eb001c71940ef800e089206ec0071325033e0038d7c819b001c4b140cb800e20fa064c00706790316003833e817f001c4f840b9800e29ba059c007127102b60038a328143001c3db409d800e2a0204bc007143d02460038a86811f001c5224087800e2822042c00713ad020e0038a7880f7001c3284069823e01dc21f818c80af1424286853b10c5013e0038dcf143e2c94519400f800e137c28582b705760f940c581a91d9e036419e400b800e30845194007800e003c011853d17ba01ec19488cd161a137c02780f5001610ac04287bf015604f404b81cd01ba0e0c1d280bd060618a4213862d11e21c1403b8817015a065c0d380650436015c3a282151a2619ba02bc023001e137c29e800b0856001c194808517ba03d43df813d039a02f406e842700ee02ac58683030e0a18b4314807b012e0e0c02783a511e2205c0568197034e019410d85a11ded013e07a8023000e003c19485bd009e14f426f8b0d1baa220c5ee88cd00f617040128a9d0f7e0c0c31484270c4a18b409e87050e862ab404b80910d3a0e0c555811911e232fc40b85a1015a0b5a027c023001e001c462853d119a0f62007c00f0045007e46b8768801f002c21580070a7a137c5ed82911a52003c6e480a10f42013c10488730122025c175800300f60e0c57b8771100a23cc00a8923029603ec059887b1a1e132c00f8cb0800706ec001401f8a66137c29e800b007e146a005c023000e002c25580c9000e34ac64e87a1010d002e00380690a7a23340bd40078046007c077801f019602fc00f8a03018a27ec0478a0700ae025c1b984df0a7a03340258f0f000e27741398717001e002c6b5837d076204941a781631316009404186130e761c3414f809d020e04044a185091d9e0c0404f409d817200dc009809f0139020e00f808f140e24440668091140a3c2c0418cf48017015c04b808f019a1c9442d885d10ae2b045e2881d19ea051c00540cb803e032c07d80a10e36003a065c08f0f96015c04b82ed06a20dcc062808f019a1c9463b885b10ae2b0438d881d0e3e003c0a380cf001707c40058090818b031406580c989be03242a840cb818a032c0d0800e8197007c66a40c58c8a007c02b80c50046137c1078b0c818b008c04780ff0c9e24da02bc5d1003e015c5f689fc80af015c18e816f1baa220c0b487890f0e10a421380db01b21c1455888e7029e1cac6f04057818a007c02b8d29001d015e047839100ae011c0a680ff00f614f400f80cd01f2042c04880250b82092c06588bf103a1dd44cb410b89be14f4309873b157212c4213866705ba148207cc01f0fae344476140c5811e007c4114057803e015a05bc1130add023e0f5801f1cd9020e459803c807300e4012405f9ed628b2015c2d51836106409184a8803f033401581eb003e1a9c04886130106191c062832f173202141c8878b01f22ccc03d80250b82303c4788817015a0f0402f80b7011d02b6100810d00ea0d1c653834f01590316015801f03d6024439d812b0045020e35381eb0122184c39d8083101618dc21482d50d3e055419a401f805607ac06680c50c0a28c44ea893504be05b452185330046028429e84df038e27bc01f810b004a04a453f812b0e7201ec1f985c104ce0e041e388030b0e007a095c4df0a7a02840f5825f00a618440e685e3084e01da094c53d09be042c012823b0e760cc42a481b30f16025c110807a821704a439e85a303b6014c0ca40f9881e04a2062c0c50045035e28e81230a41031601581eb014214f426f808504be031411d86130e76152438685e30c5a0a5a062c02b018a1e2c03d80a103d6021412f84df019a03fc09480250b82032c46188bf10f620745db87750c222784512874f099632fc1f886bd138d032e07c857309961b9421c86791ea1031601580a103d6021412f84df0a7a1d1c06680ff1d9a0cc4585864b004a025c0e6845b055204ac6d4858700f6170455588f511ee2f1445180f9043a06e433c85730a66274201ec65d018a196a015c0cb007a042c323804b01fe00ac60980d68057042c323803d019603fc01587b51732035e007818f1d0100ae065810b0c8e012c01e800f0e32033407f8039004a163406b86af0c0a293c343802a81af042c32380d68217042c196826e8217064c06bc345007b003c06b863f16be00f2065c0ff1e9a1914065810b171d021604282c0819b084c392815903e2033418c80ff043e037c113804702ee08a426f8319039a0aa422d8da907b1056601180cd0632025c119800f01fe2f941178a6d043e037c113804713d228ac0a68159036608ec53588ed14d108ee26f853d0c26199c39d8600846703fc11389e9145608bc5368273043e)) (q (ReplayFast.packedGroup 6 0x6ca02ec4df052a0b8c4df80db045601740ca80770a02145c22b406189be018414a81ad0a1a100c06c8947014e24ec08e41c18d7636ca0dfc2c30141013e02785b51c31029620280a48367308418781838e222742027c02f009e0a54175800901260adc15a80bd00ca06a40c1415f8f46052e29c815e805f02b4027802f029602fc1858085135a02ec04985530472002443281be82bb2af40ef414b85d6013c017815d10ca0a5426f814b017a04a4032414b856e14342028008805f013c017813b8e7202ae14a813a805f013c14a82eb09be00bc0bb870d015606e40bb84df009e0a541758bbf0092052c00481b30a1a06b4688840301b2073417281c5015d06ce14a82b303be04540d980768297137c02782950e1a0bac15b81fb0eca1d9c05e83e50586141429c80a0805f013c056802f017601240a5415d86ce310a0a5c0ad009e00bc05d8085061602fc14a82eb02ba03760fd834101ba0b845f4826102950576056804f005e02ec042830b017e0bac1598341017e0a5406d815d01ba0b820aec2df1cc60e7a08ac1c100ba0b940fa815d04a60e7a017c4df052a0bac6ef82b7047200241b48865005e1424286808508060c2c05f81ad128e03641bd811d014d013e0278bbf022908561b3832a822b045454d80ac840b1ce424c41e78e2229a2093c1b902ee05ec2f5876b0b7a07340e3820501420d841da84810a1a049c66e412d95f205ec0bb81b9040e04b41da83650ee616f40e681c70902079a0a0c1410a1904b60968772841f1004135412d95f206e40bb876702f616f40e681c7178204b40bb81b902f6071c0e68c0b1a22079e28281e70a1904b60dc817b002604b4688850c840f06e40bd876b01422c0c102c1770ec21d9411e81cd038e2af477040eb81d614720fdc2d51b8a01da0fbc7090c3618640fd41ed9c6e1c2c61741bb8e16371408f41af8e0a00940e6815b10c1063e3d283b715d20e843b48b430ab901be2e385c50eda1b94111824500de083a07fc18b0399011e29d8d051b5e10845e08047088a122425784da806b006430a842709d60fba006c023001a19dc07f82210b5a1194087802709a614e41e480350d860a02087cab70e06119429c85ad0f46142408780bb02be0022087c10f010506162fb856306910036006808282cf1ce409dc167043d049e26f8c8c816f06ec05b41058896073205bc1a100c900362e8800c815f064c0c7822a810f05dc3b1876103420ed2026c7050ec1007e3d283610b92019c56c8769020a05dc09d81e300c606140d5838f1d8d003611080b7001a03fc3d28677013a02bc093876910ca0a1c2c3875f02ee032c382870103e21a1434180b901661c7c0438e37003e0bac1898097070601343bc80fd842a23c2026c383050e1e9433b86a7009a1bdc42180fd035d049e1b08006816f03fc00680af044219dc05b80c582ee06e43b3817b024e04e40ef812f0a0a03140e381e795ce050629f852519ba109c0a040c5869e02b40f880b90b7a12d40c98c5f045614fc28a8513010a0314607804f1d19031637f81d119c62ebc16c82e508b603120efc1cd123a0092097cc0917ce3aac0e3412783e202b40bb81b90ece0d3c0bd850d0a12044c0bb81b902f6009408480c106f22f8c3b9411382ee30242408d111d3e071c75d843d025e2fba087c71f010d02de00680b9015e07c40568227002a02bc0f880ad06f202e42e080b3013a1a0c342804d0eee23cc0878805105e205c07f82210cee19842b48205040e161c2c780b70ade1d9c0f683d702220d0c178800702261254004808f03a60932026c82f0b821acc35a8655009a163c0f682f1022215ba087c10f01fe1d3c3818805105e205c05781f1015a0de405c85c1013a1a14341867901661ddc47988f90faa00543308569040a163c2b781f7068620e40038113011e388c0428d0b02da0c2c781410f813a02bc11080ff0cee077c0658177024e1da42c3821503cd013635986b50caa15b4088810f0099079e0f880ad044e02e2093c1f1015a05dc065870301720d3c3ab80070012089c1bc86850d0602cc40b822f03ce049c1148776824f195c0938358845323e43ea88f30d0a02cc3418379045e07dc41c88050cf208a40478e23049a02142258d0b02da198418583af040a09da117c82f19d508a640b81138d061a140f683470692196410282070222044c17883f508261f8a113c8f116d5077e05680ff013a02bc0f882210d0a02e405986770ec637343b0834f0b0e06e443285b50b8208d41bc81df113a23c43bb86a70d661ad4113838c83bf205c41781df068d089e2938087015a07c437d86f70c82033426b8c7117463a2429187fd012d02be11080ff0cee1ce43c685d1001a004440a80af16cd039e51880e7145d089629d8d1e82cf0384369831d02cd088604e80910cf2020a10fc31d1a9a1e245d38d910455053e14a814e843b227410ac82f03f9084e1bb8111069106de39c81b6822b2a6404b82f3017d0356382870301aa2a8408a8c8e839f185c0e785ca841f09d413d420989be178a082c643020903f632080fc805714ec015420180c61ee20f7c73b128507ae2af85e883c7157c2dc41218abe04820edc55f08d9074e2af846e823b157c08e40258b0600920e6c57b0049071e2bf8024822f045c01241bb8b5200920dcc5a3004906ce22e80248343) (ReplayFast.packedGroup 6 0x3140368093019a1c9c00588d3103a2dac0f340dd96d6331c5e6406d80861c0c0628093007a00bc03683fd0a7202f44c3850502f20374070c6090b7a37fc07188f3166e0382071c7eb196a1dba06ec48702b1010e06282950eca1d9c26f81370085031601e802f1c32137c06283fd0a7203b405e850501ba08241ef8409090e1a9465c85bd020e0386393871113a214dc51f40dd9c32137c29c85050ece218c064c3df0411031601e8e19001600bc062817701ea008606681e716662be42e088f311e223dc0808803158220bc45180010e2207f44e88a3f1432017c2c58021162236741d683b10712090c17840c58eca1d9c05080430d321bbc374880b0811010e26f850d0a0a02f429c81be807b00f42bb8042814b02ec05240ad8e760a5426f813107f902a639d87670026218c05e8c60808700f409d80ad008600f443283670152024462180bf010602740f8837911d902a601e82950086161c2d681b910ca0d9c04980b9015a02140b68e0303e21704054800f011502a605c80cd043a17ca021ce19008602b405480c5001204a4056803d008602a4062809d0092020c0048091052a02b426f83fd0a720acc1578195043608140f8811506f223b405f40c59ae207c40c38d7103e20034064809c8153010c01e87a300da052c004406d9c4a1c0c14a84650d360b0c34c80bd03360aec75a817c8087386405480c5015201b401e80dd0e721d943b38739052a04a4021891b0a761a840708051046208dc5e081910efa098c21740dd801a027405681f1030e03261bc80e2815301b404280b9007a0a54056802f015203240b381f081930d3c0c38d0b10ae20743ba85c1024d02a601e829502ce01b405c80ad010a05b400681f10142061c3b280cb01f901b603680a9018b04a400440a9807a0a54054869b058602f415d82b7062a06ac00c805789be015a054c06d0ece1c04045406d9c0607c405c80ad010a00bc036834f00121a646858857103a2dac062406d8106380c01e829509be01b434d82c3017a03cc15d82b70032244a036c03d019a023c0f880b9015a02140b6802f0ece032c1bc806d0152032405f803f01e22c843ff40c9852a075418a80dc80db1c04066808f03e2021400682951d6a318415d80bf07e2066401f8621115222bc458881d105601b43bb8ce906be0772020c2bb056e0694064403d807a01042d6873b07fa02f4009806b001103960c581de80d7137c29c896b03290106020803d066202840358e1910ca16d4092875901be02345fb40df9b5e14fc688840907be1b444f2406b808200f419880a101721cec056802f00d6161c43281250eba1d64072802b1236037c0fb81a90191039604b808501220dcc0b6873b011e25c445387d51b8e0ec405f826503520af4106842f01be0b5470a8845084e05c206fc96715d60aea035c041007a0cc4050873b015a00bc03584df0a7625ac028407189be03cc015896680d700e404b8373017202140b68091011e0334265806b069e0eb41ee885910be205c451818480d71cec0098767017a31844318d1107be051a034c86708862b92020c03d0e760cc434780411c3221942db875d0136184c35b83c10cd608b407780690c82040a034cd111b5d010670180fb03e200f407280b90d1e025c056802f010a05b40208587037203a42e088f7114617cc5cb80cc8083025c26f873b1d761d9c1a78d0b10b2215c40b881d069203a4084818b004900f601e81f10e72380c02085ad1b7a35c43c7880d0012123c245804f0176153a027c5391aa1010601e81f11c06024439c800d013a020c04b80ad005e02e4027886500aa0d9c03880df0176085405f827300d210ac046855300e6142c0cc83f10c4222c4455806d0faa23040f0837d1762079402084c500d501a603d80530a7e05bc0344071809e21941b3803d03e21ce4038802b021f246c007c53b001e0012038c085009e219410c8587017200f40f88e030122027401c800d0106025c05680b3011e132c4b8807107ce227445086ad0d5620bc1b983dd03fa0d542e1833b04e20fe423e404f9c32013a067c50d021e123c43183df00ca033c679404f817202b4042816d007a07c470180910072025c017804f023a0d3c00483ad0252216442f808f019a205c45184cb030a0f7208ec4df007a07c404280b91c06024404e80390e72003404180ad0ece036c04780710d4e043c38682d51016109c08e8ea500f504762178ddb16121e22087cd4908b61432038cb5d1182232440288a300e2343a07ec0b90122023c06684cb184a2d7206dc4df0e7214ec0298050809f025c1b980ac807b003404e8097015a0dfc01e818701c500f601e8e250e0614e435182c3021d00f605c803d037217042c38097015a03f4074400f88b6003a01ec0db0172027404b80ad06fe0034059802f1c3202140b6804f02ee032c60788f311e223dc47c8ac1100a228c3ea82cb1b3a0eb4061835306aa2cec01e852706b20762027ce1909be02e404b837f009e1dcc07480c1038e219c002851f1a22050206dc0b9013a025c056837f001a02cc01785bd0ee623cc47888f9158220bc40287d501b605dc70c808502da367468583b106a60d54611833b0cbe0d0c2b740db812e02b41bf85bd0ee602e4017804f91f21f5426f8e19010a05b41d6834f0ece2e0425282c3101603ca017c02f009e))) (q (q (ReplayFast.packedGroup 6 0x228c469881d11b61fc446a8817057e0d3c012837106f2276c5248a7302da084c0148701007e022402d831500ba018201fc4c10b7e17da014c00f001216d426f82bf1bde01040f4850d007e02241f884c10869009646988df103a1f541d6804715f2079a000c00b001e002400c8025005e00f401080cd0e4e11c41a7800106e200241b382950086137c0bb870d00521a642da80410232143405781130399010e26f81770e1a1a642da818b0c36259c0e680d9032602bc0e08e351d21000646a88d311ba237c40b881d16b21f5400083ab075a010c023ce0113b5010e3b98771094e050c123836f02d6070a014c5b502ee05ec01680e50a11009601080cd00320a540078009007a00bc07a80a10e4e0cc446d88d3178a207427b84df004a03745188cb51456039c5ae40258b6a05dc0ae8dcb1ade1c32010c00f001204a4007800902be003c00485b500320da401e802f09be14e40568505130e121c0bc80e0803300640078009007a00bc094834f00421c4468640218016033439388df0faa079c1d6871100bd006600c800f001216d41b4878f040a122c0274019801e00240948029001e2ccc1a7803d005e008401480190662028400780090e7616d41b4817b03160734012815b0d76184c3484029801e0064004873b0b6a01aa00cc00f001204a400c800f16660d3c01e802f0052008601080cd0e4e060c469881d15f229240518a36805300bc01e800f001216d400c84df166600a434c839b06d20d9c0bb802d00a6085c020850d0226014420181af039a045c08580af18be09fc55940418556116c386402d82f6012c2844029825203d406680690e4e20b41034019801e002400c815f0051006600485b506d20d9c202854b02aa133c0ca817b1aa200643ad849303a612d403f8179027900a600780090b6a137c1fe85390556116c282870d0ea200b2007c029001e010c0468047008201545fb4047808600a404681bd001e02ec15d80750aa60cc402085ad00aa1d64050850b0c8203da021c00f0e76010402a85490082219401480470056010a023c00f00820cc43ac809f0b5a16dc2da873b005213fc03b8619008e380c23f86190d92106c10883c10c7a19240864047801e010419885ad005201f40504041801e1cec3b38013017a010414a896700ad010600780130e761d9c038802880733cec0a4400f8052003c39c8e0300720234020810f10c9010604680bb014a1d9c10086a08073003c39c80ab008e003c70187390052010403288650b6a010c16a840104d601b401c406580821d9c032850c80831c2c020811e80cb101420086a105aa010a023c00f0052011c2da805500ca0a5422d8da880cb1ce401c805300ee01b41074047801e036c014400f8052003c05d8553011a01cc023886500aa069c28584011d9e0012023ce19001f00a4007804700ca06e443280550a76142c20082d50576010c0d380d90952147c053841d02b607aa032c00f044a00a2028c0251812071a023c5ad0a9601442848d8b0e0636ec2028e2516dd003e03285030052003c023807d88b6022a023c0290a76137c210804708b6192407540658052003c05e812900ca14ec26f8d0500a210040d382d500fa1c0404a808b02d210845bb4095805214ec27a805080fb1d940df8766801f02f4014812900ca14ec26f85ad1a0a014420081a705aa01f44c389ab0456072c105800f032d01f601485ad033d012e0bb817b03be04bc2824029805221942da80c50d2e012c06f804b018a053c03e8029009616dc062886500860b5438486c9084e0f04106809480fb00a406288650d2e027c39d805509fe01dc30c8603084e0822025c02910ca031419880550b6a16dc2d680a100fa02ec10a804b1b5e14fc20480cf01a6357a03ec0c50052219434b809f0e7601f414a8613129501f601480c5015216b42db83310142219402182d5019e01f416a86b7084e0252054c0c50052219434b809f0e76015403b86190c0600a4062886509fe16b419880a90141033e30c873b0d761a441e08463041a08aa062c0290b6a21940628e03019e02ec049821500f636bc0b78408819f00a40628e030b5a161c01e802f019a1c9c46e88a30e2227445168a3f14d225c453b40c5805221940dc85ad007a031405d8093042a079c067800b118e1c4451f40cf9666234c40e8af901e9031601780290b5a033401e8865018a310c39382bf0372161c46f87d511ba2d64469881d019a079c0f480cf149228dc4ed89a70b8616fc04440cf91aa20bc2e081fc818b00a42da80c509fa03260648408818b00a42da88650372031402180cf05a9010e15d81a70085033e01a81db00fe12d442240c5805e00f401485ad03720334034886509fe02a6024845b0412109c16a8077034e03bc32181a280d303d439388db11a62f1440e8bb70b82331c35c8a1703e61dc2021c0430575008653980211455010e0d4810a8053010c39d80c51c3202a40348619005101a66b88039002602f439d80a918c218641ef891b00d2376c03e817f024204fa062c0430e761d9c3478013017a0cc41fe80a08087010c39c80ab00861ce43b38e03101a1d946b8803d005e386426f80cd0e4e234c55780c510c60f7c10481450a02033c3be852501862d4400540c598c2137c01c805300ee00d4242806d83b60b6c6a6404381ea010c0bb803d005e) (ReplayFast.packedGroup 5 0x2014307400b80460024009809d001602e40008007003a07c400b801b006200aa00dc08301222f3c04740178172000406585c1002d004e0038023177e000405a80128017001c00087a7064a0d8400d8a27026a1c1400540098012000c0004009801203d201ac313052a00e4021402f8e76184c2ce40178372031a009c00106c20c9440c81bb0e7625ac063870d02c216d42db8427025613fc06b40099c8200040038361005e002404980228013004c0178001000e0c4c033829506c2002400b87110246274453a89eb06221c9c469881d1b460dc402081b4806709446f24017805e000400380671cba06941a080790392108c20684250c7a355425b84eb006a008c280851c802700bc000800700ce0d84004873b00661cec017800100ce397414a83610012075c04980370026012403a804b034e005c2418ccc809701d405881ab0c32018c33981e3031900e601c8bc2809300041b0802f03ae004c01b873b00ce3974621814d034a120c058861917ad00ce0198042808f00041b080bd0372004a021c313052a00e45a0815100833acc6f240398c2601d463f80390cc500ce01780b5000100be720802f001200043888a691432010479f817311e623d459b8bc5000e0d840198a3f152a14c45ae8e370e4e19dc38282fb15b21d9c04d89ea808300bc00080070066008c01ec00106c238dc01e803f80f60a6201ec73b000224fc04d80c6805f00240178c55007a1c4409187bd02e500f639d802f18aa0024003871114d2286409187270706234c40e8af90312184c38682d505320634213807b006a110406b403b87e23182017ca95001200bc3888122805b14ec016402f805e001c015c001025200ac01d402f800e0004017873b00920c9406388650b6e16d41418ea1035204ac0ff84ff0c5a0822017c4df1c8200bc3888164805f075400480010746235446d88d3100a2f1440e8c3b02e615d409685c100de05dc64081b9005d00260048022805f2e0c30785bd020900a60e786628013002401440278a720ff426f85ad000204d403380bd04361352004c53909be261c1fe85ad0002165408d8b41045607440d882e7001204a40028027181634f2004c00102362d0429c84df130e08ac0e882e7036216b428283fd0f4e04cc0048d3d009a0ba2014c0070b5a3864012c53909be16b40008135043614140cf80c8804316f40c4873b034203fa00cc29d062e0352007c1110101002e15a81a910a9000600080228013002401b813903dd000600080068013302c0ab4001801e00242da8e1900320a540b3800f001204a4005800f003200040178021019a00f400485b50e4e23745ac88df0faa)) (q (ReplayFast.packedGroup 4 0x440068b1d0e76002405c81f1000a021400185c10042137c060804703723aec0c68056800b000458e8361013200f2001c00700460044000800d163a00240f88003012e0e944798ac1001602fc17c8c7509be030c002803f005d00360118011001e005c0bd80090122003404e81f10d52004c0dc802c802300040088018801f007404e8083001a02e40f885c1001e02440c3801a801f001c0118003012e002c05f801501721704059801f001e2f6200fc00106c21e9410c819d0406219432f8769116e0b0c45680bd00761882007c0150b8220bc40281fd19d615bc0c0858b001d00760118001000e0d8400180090ebe0044382801f1c6e0bac07a81e70b8238ec388812300b1000e0018007052a0004189801d003f00041b087a51c6e315c124401d8006001c000831300ce0a54005801f02c600a200dcb8311e220140c040038002000c00480830016024400081f1000e0d84033801b030e027400e877106e206d401981b0803b23c440280150c1d006e003800b0002019c1b0873b00690066004801d0001002e0058007003600043d28361064a05d421683bd02a61a4c16187051a3a1da415a81a910aa07e406880450032063a00dc1b70001005e00087a502ee021c34d82c3016e223a009c009010602e4048808f00362d7406088c10896) (ReplayFast.packedGroup 0 0xf90002000c0038361004616b40f680270049000e00080070046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2179241 : (runProg 6 (evenMask 217) (s2179241,get4 s2179241 0) p2179241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h29 h52 h58 h64 h107 h114 h115 h122
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2179241 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1004,Z4055,Z1004,Z1004⟩,Z1721,Z2469⟩,⟨⟨(R u71 Z313 71),Z3660,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1198,Z4159,Z1198,Z1198⟩,(R u70 Z1938 70),Z2758⟩,⟨⟨Z575,Z3899,Z575,Z575⟩,Z1387,Z2158,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z804 1),Z3977,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1544,Z2326,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3509,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1071 6),Z4075,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u115 (R u107 Z1780 107) 115),(R (R Z2564 u49 49) u52 52)⟩,⟨⟨(R u65 Z408 65),Z3761,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1269,(R u7 Z1973 7),(R Z2802 u114 114)⟩,⟨⟨(R (R Z632 u69 69) u93 93),Z3917,(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,Z1410,(R (R u107 Z2220 107) u123 123),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z870,Z3997,Z870,Z870⟩,(R Z1586 u93 93),Z2360,Z3303⟩⟩,⟨⟨⟨Z163,Z3572,Z163,Z163⟩,⟨Z1110,Z4108,Z1110,Z1110⟩,Z1839,(R u115 Z2679 115)⟩,⟨⟨Z469,Z3827,Z469,Z469⟩,Z1328,Z2016,(R u115 Z2838 115)⟩,⟨⟨Z686,Z3937,Z686,Z686⟩,(R u29 Z1431 29),(R u107 Z2254 107),(R u121 Z3143 121)⟩,⟨⟨Z926,Z4015,Z926,Z926⟩,Z1623,Z2385,Z3321⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3619,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1156 71),Z4136,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1886,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z532,Z3866,Z532,Z532⟩,(R Z1370 u123 123),(R u121 Z2096 121),(R Z2882 u52 52)⟩,⟨⟨(R u71 Z732 71),Z3957,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1520,Z2278,(R Z3205 u122 122)⟩,⟨⟨(R Z977 u52 52),Z4035,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1673 65),Z2422,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1027 u5 5),Z4060,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1742 u114 114),Z2483⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3675,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1207,Z4163,Z1207,Z1207⟩,(R u70 Z1946 70),Z2765⟩,⟨⟨Z580,Z3903,Z580,Z580⟩,Z1391,(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z826 65),Z3981,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1553,Z2330,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3515,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1079,Z4093,Z1079,Z1079⟩,(R u115 (R u107 Z1789 107) 115),(R u115 Z2626 115)⟩,⟨⟨Z421,Z3775,Z421,Z421⟩,Z1298,Z1979,Z2808⟩,⟨⟨(R u6 Z651 6),Z3923,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1414,Z2234,Z3095⟩,⟨⟨Z882,(R Z4001 u114 114),Z882,Z882⟩,Z1608,Z2365,Z3307⟩⟩,⟨⟨⟨Z189,Z3589,Z189,Z189⟩,⟨(R u7 Z1122 7),Z4112,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1850,(R u115 Z2683 115)⟩,⟨⟨Z480,Z3831,Z480,Z480⟩,(R (R Z1344 u25 25) u59 59),Z2025,(R u115 Z2843 115)⟩,⟨⟨(R u7 Z704 7),Z3943,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R u29 (R Z1451 u25 25) 29) u61 61),(R u107 Z2259 107),(R u58 Z3176 58)⟩,⟨⟨(R u115 Z933 115),Z4020,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1629,Z2396,Z3327⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3632,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1170,(R Z4140 u114 114),Z1170,Z1170⟩,(R Z1900 u69 69),Z2742⟩,⟨⟨Z542,Z3875,Z542,Z542⟩,(R Z1374 u123 123),(R u121 (R u107 Z2104 107) 121),Z2887⟩,⟨⟨Z752,Z3963,Z752,Z752⟩,Z1526,(R (R Z2297 u41 41) u61 61),(R Z3210 u122 122)⟩,⟨⟨Z982,Z4040,Z982,Z982⟩,(R u65 Z1682 65),Z2432,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1043,Z4065,Z1043,Z1043⟩,Z1746,Z2487⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3710,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1214,Z4167,Z1214,Z1214⟩,(R u70 Z1951 70),Z2782⟩,⟨⟨(R u29 Z596 29),Z3907,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1395,(R u107 Z2198 107),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u65 Z834 65),Z3985,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1569,Z2335,Z3294⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3543,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1093 70),Z4098,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1823 u52 52),(R u115 Z2636 115)⟩,⟨⟨Z450,Z3783,Z450,Z450⟩,Z1309,(R u71 Z1994 71),Z2815⟩,⟨⟨(R u70 Z668 70),Z3929,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1418,Z2240,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z897 u114 114),Z4007,(R Z897 u114 114),(R Z897 u114 114)⟩,(R Z1612 u64 64),Z2369,Z3311⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3602,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1142 71),Z4118,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1869,(R Z2699 u114 114)⟩,⟨⟨(R u107 Z504 107),Z3854,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1348 u25 25) u59 59),Z2049,Z2847⟩,⟨⟨(R u71 Z717 71),Z3947,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u29 Z1482 29),Z2263,Z3188⟩,⟨⟨(R u115 Z942 115),(R Z4025 u114 114),(R u115 Z942 115),(R u115 Z942 115)⟩,Z1637,Z2412,Z3335⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3645,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1178,Z4145,Z1178,Z1178⟩,Z1905,Z2750⟩,⟨⟨Z553,Z3882,Z553,Z553⟩,Z1378,Z2117,Z2898⟩,⟨⟨Z768,Z3969,Z768,Z768⟩,Z1534,Z2303,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z990,Z4045,Z990,Z990⟩,Z1693,(R Z2456 u64 64),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3488,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1057,(R Z4070 u114 114),Z1057,Z1057⟩,(R u107 Z1774 107),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z396 65),Z3757,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1252 121),(R u7 Z1965 7),Z2793⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3913,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1405,(R u107 Z2207 107),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z845,Z3991,Z845,Z845⟩,(R Z1581 u93 93),Z2354,Z3299⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1100 70),Z4102,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1828,(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z460,Z3806,Z460,Z460⟩,(R Z1319 u122 122),(R u71 Z2002 71),Z2834⟩,⟨⟨(R u70 Z676 70),Z3933,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1422,(R u107 Z2250 107),(R u121 Z3132 121)⟩,⟨⟨Z903,Z4011,Z903,Z903⟩,Z1617,Z2377,Z3316⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3615,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1150 71),Z4122,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2710⟩,⟨⟨(R u107 Z516 107),Z3861,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1359,Z2060,Z2859⟩,⟨⟨(R u71 Z726 71),Z3953,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1494,Z2268,Z3198⟩,⟨⟨Z972,Z4030,Z972,Z972⟩,(R u1 Z1644 1),Z2418,Z3351⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3653,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1187,(R Z4150 u114 114),Z1187,Z1187⟩,(R u6 Z1920 6),Z2754⟩,⟨⟨Z561,Z3886,Z561,Z561⟩,Z1383,Z2150,Z2908⟩,⟨⟨Z786,Z3973,Z786,Z786⟩,(R u29 Z1538 29),Z2318,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z1000,Z4050,Z1000,Z1000⟩,Z1705,(R Z2461 u64 64),Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u29 Z1013 29),(R Z4056 u114 114),(R u29 Z1013 29),(R u29 Z1013 29)⟩,Z1724,Z2473⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3661,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1200,Z4160,Z1200,Z1200⟩,(R u70 Z1940 70),Z2759⟩,⟨⟨Z577,Z3900,Z577,Z577⟩,Z1388,Z2161,(R u121 Z2940 121)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3978,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u29 Z1547 29),Z2327,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3510,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1073 6),Z4076,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u107 Z1783 107),(R u115 Z2621 115)⟩,⟨⟨(R u65 Z411 65),Z3762,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1290 u25 25),(R u7 Z1974 7),(R Z2804 u114 114)⟩,⟨⟨Z633,Z3918,Z633,Z633⟩,Z1411,(R (R u107 Z2221 107) u123 123),(R u58 Z2972 58)⟩,⟨⟨Z872,Z3998,Z872,Z872⟩,Z1587,Z2361,Z3304⟩⟩,⟨⟨⟨Z164,Z3574,Z164,Z164⟩,⟨(R u7 Z1116 7),Z4109,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1846,(R u115 Z2680 115)⟩,⟨⟨Z474,Z3828,Z474,Z474⟩,Z1330,Z2017,(R u115 Z2839 115)⟩,⟨⟨(R u7 Z694 7),Z3938,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u29 Z1436 29),(R u107 Z2255 107),(R u121 Z3148 121)⟩,⟨⟨(R u115 Z928 115),Z4016,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1625,Z2386,Z3322⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3620,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1158,Z4137,Z1158,Z1158⟩,Z1890,Z2728⟩,⟨⟨Z533,Z3868,Z533,Z533⟩,(R Z1371 u123 123),(R u121 Z2098 121),(R Z2883 u64 64)⟩,⟨⟨Z739,Z3958,Z739,Z739⟩,Z1522,Z2280,(R Z3206 u122 122)⟩,⟨⟨Z978,Z4036,Z978,Z978⟩,(R u65 Z1675 65),Z2424,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,Z4061,Z1031,Z1031⟩,(R Z1743 u114 114),Z2484⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3680,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1210,Z4164,Z1210,Z1210⟩,(R u70 Z1947 70),Z2768⟩,⟨⟨Z584,Z3904,Z584,Z584⟩,Z1392,(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z828 65),Z3982,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1565,Z2331,Z3291⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3517,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1086 70),Z4094,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1799,(R u115 Z2627 115)⟩,⟨⟨Z434,Z3776,Z434,Z434⟩,Z1301,(R u71 Z1988 71),Z2809⟩,⟨⟨(R u70 Z661 70),Z3924,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,Z2236,Z3096⟩,⟨⟨(R Z894 u114 114),(R Z4002 u114 114),(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1609 u64 64),Z2366,Z3308⟩⟩,⟨⟨⟨Z190,Z3591,Z190,Z190⟩,⟨(R u7 Z1129 7),Z4114,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,Z2690⟩,⟨⟨(R Z500 u43 43),Z3832,(R Z500 u43 43),(R Z500 u43 43)⟩,(R (R Z1345 u25 25) u59 59),Z2028,(R u115 Z2844 115)⟩,⟨⟨(R u7 Z706 7),Z3944,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R u29 Z1452 29) u61 61),Z2260,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z935,Z4021,Z935,Z935⟩,Z1634,Z2398,Z3328⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3641,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1172,Z4142,Z1172,Z1172⟩,(R Z1901 u69 69),Z2747⟩,⟨⟨Z549,Z3876,Z549,Z549⟩,Z1375,(R u121 (R u107 Z2106 107) 121),Z2890⟩,⟨⟨Z755,Z3964,Z755,Z755⟩,(R Z1528 u93 93),(R (R Z2299 u41 41) u61 61),Z3211⟩,⟨⟨Z985,(R Z4041 u114 114),Z985,Z985⟩,(R u65 Z1684 65),Z2435,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3469,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1051 u69 69) u93 93),Z4066,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,Z1747,(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3735,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1215,Z1952,Z2783⟩,⟨⟨(R u29 Z599 29),Z3908,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1402,(R u107 Z2201 107),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u65 Z835 65),Z3986,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1570,Z2340,Z3295⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1095 70),Z4099,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1824 u52 52),(R u115 Z2639 115)⟩,⟨⟨Z451,Z3801,Z451,Z451⟩,Z1312,(R u71 Z1997 71),Z2820⟩,⟨⟨(R u70 Z670 70),Z3930,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1419,Z2241,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z898,Z4008,Z898,Z898⟩,(R Z1613 u64 64),Z2371,Z3313⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3603,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u71 Z1144 71),Z4119,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1874 u5 5),Z2700⟩,⟨⟨(R u107 Z507 107),Z3858,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1351,Z2051,(R u115 Z2849 115)⟩,⟨⟨(R u71 Z720 71),Z3948,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u29 Z1483 29),Z2264,Z3192⟩,⟨⟨Z945,Z4027,Z945,Z945⟩,Z1638,(R u107 Z2413 107),Z3337⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3647,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1181,Z4146,Z1181,Z1181⟩,(R u6 Z1912 6),Z2751⟩,⟨⟨Z554,Z3883,Z554,Z554⟩,Z1380,Z2135,Z2900⟩,⟨⟨Z771,Z3970,Z771,Z771⟩,(R u29 Z1535 29),Z2304,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z992,Z4046,Z992,Z992⟩,Z1695,(R Z2458 u64 64),Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3489,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1060 6),Z4072,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u115 Z1775 115),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z399 65),Z3758,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1257 121),(R u7 Z1967 7),Z2794⟩,⟨⟨(R Z628 u69 69),Z3914,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1406,(R u107 Z2214 107),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z849,Z3992,Z849,Z849⟩,(R Z1582 u93 93),Z2355,Z3300⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3564,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1102 70),Z4104,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1835,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z463,Z3817,Z463,Z463⟩,(R Z1320 u122 122),(R u71 Z2003 71),Z2835⟩,⟨⟨(R u70 Z677 70),Z3934,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1423,(R u107 Z2251 107),(R u121 Z3136 121)⟩,⟨⟨Z909,Z4012,Z909,Z909⟩,Z1618,Z2379,Z3317⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3616,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1152 71),Z4132,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1881,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u107 Z519 107),Z3862,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1360,Z2061,Z2863⟩,⟨⟨(R u71 Z727 71),Z3954,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1507,Z2269,Z3199⟩,⟨⟨(R Z974 u52 52),Z4031,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1647 1),(R u107 Z2419 107),Z3353⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3654,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1189,(R Z4151 u114 114),Z1189,Z1189⟩,(R u6 Z1921 6),Z2755⟩,⟨⟨Z563,Z3895,Z563,Z563⟩,Z1384,Z2152,Z2909⟩,⟨⟨Z787,Z3974,Z787,Z787⟩,Z1539,Z2323,Z3240⟩,⟨⟨Z1001,Z4051,Z1001,Z1001⟩,Z1707,Z2464,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3436,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1019 29),Z4058,(R u29 Z1019 29),(R u29 Z1019 29)⟩,Z1730,Z2477⟩,⟨⟨Z315,Z3663,Z315,Z315⟩,⟨Z1202,Z4161,Z1202,Z1202⟩,(R u70 Z1941 70),Z2760⟩,⟨⟨Z578,Z3901,Z578,Z578⟩,Z1389,(R Z2164 u122 122),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z821 65),Z3979,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u29 Z1549 29),Z2328,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3512,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1074 6),Z4090,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u115 Z1784 115),(R u115 Z2623 115)⟩,⟨⟨(R u65 Z412 65),Z3763,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1296,(R u7 Z1976 7),(R Z2805 u114 114)⟩,⟨⟨(R u6 Z647 6),Z3921,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1412,(R (R u107 Z2222 107) u123 123),Z3052⟩,⟨⟨Z873,Z3999,Z873,Z873⟩,Z1590,Z2362,Z3305⟩⟩,⟨⟨⟨Z187,Z3575,Z187,Z187⟩,⟨(R u7 Z1118 7),Z4110,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1847,(R u115 Z2681 115)⟩,⟨⟨Z475,Z3829,Z475,Z475⟩,Z1339,Z2019,Z2840⟩,⟨⟨(R u7 Z695 7),Z3939,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u29 Z1442 29),(R u107 Z2257 107),(R Z3155 u93 93)⟩,⟨⟨Z929,Z4017,Z929,Z929⟩,Z1626,Z2390,Z3323⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3623,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1163,Z4138,Z1163,Z1163⟩,Z1892,Z2729⟩,⟨⟨Z534,Z3873,Z534,Z534⟩,(R Z1372 u123 123),(R u121 Z2100 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z746,Z3961,Z746,Z746⟩,Z1523,Z2285,(R Z3207 u122 122)⟩,⟨⟨Z979,Z4037,Z979,Z979⟩,(R u65 Z1676 65),(R u107 Z2425 107),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1034,Z4062,Z1034,Z1034⟩,(R Z1744 u114 114),Z2485⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3690,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1212,Z4165,Z1212,Z1212⟩,(R u70 Z1949 70),Z2779⟩,⟨⟨Z587,Z3905,Z587,Z587⟩,Z1393,(R Z2168 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z830 65),Z3983,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1566,Z2332,Z3292⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3522,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1089 70),(R Z4095 u114 114),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1821,(R u115 Z2630 115)⟩,⟨⟨Z437,Z3778,Z437,Z437⟩,Z1303,(R u71 Z1991 71),Z2810⟩,⟨⟨(R u70 Z664 70),(R Z3925 u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,Z2238,Z3097⟩,⟨⟨(R Z895 u114 114),Z4005,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1610 u64 64),Z2367,Z3309⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3593,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1130 7),Z4115,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1860,Z2691⟩,⟨⟨Z501,Z3848,Z501,Z501⟩,(R (R Z1346 u25 25) u59 59),Z2033,(R u115 Z2845 115)⟩,⟨⟨Z709,Z3945,Z709,Z709⟩,(R (R u29 (R Z1454 u25 25) 29) u61 61),Z2261,Z3186⟩,⟨⟨(R u115 Z937 115),Z4023,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1635,(R Z2404 u43 43),Z3331⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3642,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1174,Z4143,Z1174,Z1174⟩,(R Z1902 u69 69),Z2748⟩,⟨⟨Z551,Z3880,Z551,Z551⟩,Z1376,(R u121 Z2107 121),Z2891⟩,⟨⟨Z758,(R Z3965 u114 114),Z758,Z758⟩,(R Z1531 u93 93),(R Z2300 u61 61),Z3231⟩,⟨⟨Z986,Z4043,Z986,Z986⟩,(R u65 Z1685 65),Z2436,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3472,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1054 u69 69) u93 93),Z4068,(R (R Z1054 u69 69) u93 93),(R (R Z1054 u69 69) u93 93)⟩,(R (R Z1770 u43 43) u51 51),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3749,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1246 121),Z1958,Z2787⟩,⟨⟨(R Z602 u5 5),Z3909,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1403,(R u107 Z2203 107),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u65 Z837 65),Z3989,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1578,Z2341,Z3296⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1097 70),Z4100,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1825 u52 52),(R (R u115 Z2641 115) u123 123)⟩,⟨⟨Z457,Z3803,Z457,Z457⟩,(R Z1317 u122 122),(R u71 Z1999 71),Z2821⟩,⟨⟨(R u70 Z673 70),Z3931,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1420,Z2242,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z899,Z4009,Z899,Z899⟩,Z1614,Z2372,Z3314⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3613,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u71 Z1146 71),Z4120,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1875 u5 5),Z2703⟩,⟨⟨(R u107 Z510 107),Z3859,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1354,Z2054,(R u115 Z2850 115)⟩,⟨⟨(R u71 Z721 71),Z3949,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u29 Z1484 29),Z2265,Z3193⟩,⟨⟨Z951,Z4028,Z951,Z951⟩,Z1639,(R u107 Z2414 107),Z3339⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3651,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1184,(R Z4148 u114 114),Z1184,Z1184⟩,(R u6 Z1914 6),Z2752⟩,⟨⟨Z556,Z3884,Z556,Z556⟩,Z1381,(R Z2139 u41 41),Z2906⟩,⟨⟨Z775,Z3971,Z775,Z775⟩,(R u29 Z1536 29),Z2305,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z998,Z4047,Z998,Z998⟩,Z1696,(R Z2459 u64 64),Z3417⟩⟩⟩,⟨⟨⟨⟨Z35,Z3503,Z35,Z35⟩,⟨(R u6 Z1065 6),Z4073,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u107 Z1777 107),(R u58 Z2559 58)⟩,⟨⟨(R u65 Z402 65),Z3759,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1258 121),(R u7 Z1968 7),(R Z2800 u114 114)⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z3915,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,Z1407,(R (R u107 Z2217 107) u123 123),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z858,Z3993,Z858,Z858⟩,(R Z1583 u93 93),Z2356,Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3566,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1103 70),Z4105,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1836,(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z466,Z3823,Z466,Z466⟩,(R Z1321 u122 122),(R u71 Z2004 71),Z2836⟩,⟨⟨(R u70 Z679 70),Z3935,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1426,(R u107 Z2252 107),(R u121 Z3137 121)⟩,⟨⟨(R Z924 u51 51),Z4013,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1619,Z2382,Z3318⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3617,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1153 71),(R Z4133 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z521,Z3863,Z521,Z521⟩,Z1362,Z2063,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3955,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,Z2275,Z3200⟩,⟨⟨(R Z975 u52 52),Z4032,(R Z975 u52 52),(R Z975 u52 52)⟩,(R (R Z1661 u41 41) u49 49),(R u107 Z2420 107),Z3372⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3656,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1194,(R Z4152 u114 114),Z1194,Z1194⟩,Z1926,Z2756⟩,⟨⟨Z565,Z3896,Z565,Z565⟩,Z1385,Z2154,Z2910⟩,⟨⟨Z789,Z3975,Z789,Z789⟩,Z1540,Z2324,Z3245⟩,⟨⟨Z1002,Z4052,Z1002,Z1002⟩,Z1715,Z2466,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3437,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u29 Z1022 29),Z4059,(R u29 Z1022 29),(R u29 Z1022 29)⟩,Z1741,Z2482⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3672,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1204,Z4162,Z1204,Z1204⟩,(R u70 Z1944 70),Z2764⟩,⟨⟨Z579,Z3902,Z579,Z579⟩,Z1390,Z2165,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z824 65),Z3980,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u29 Z1550 29),Z2329,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3514,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1077 6),Z4091,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u115 (R u107 Z1786 107) 115),(R u115 Z2624 115)⟩,⟨⟨Z417,Z3764,Z417,Z417⟩,Z1297,(R u7 Z1978 7),Z2806⟩,⟨⟨(R u6 Z650 6),Z3922,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,Z2223,(R (R (R Z3077 u52 52) u59 59) u64 64)⟩,⟨⟨Z876,Z4000,Z876,Z876⟩,Z1601,Z2363,Z3306⟩⟩,⟨⟨⟨Z188,Z3577,Z188,Z188⟩,⟨(R u7 Z1120 7),Z4111,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1849,(R u115 Z2682 115)⟩,⟨⟨Z477,Z3830,Z477,Z477⟩,(R Z1343 u25 25),Z2022,Z2841⟩,⟨⟨(R u7 Z697 7),Z3942,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R u29 (R Z1450 u25 25) 29) u61 61),(R u107 Z2258 107),Z3158⟩,⟨⟨(R u115 Z931 115),Z4019,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1628,Z2392,Z3324⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3625,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1168,Z4139,Z1168,Z1168⟩,Z1895,Z2735⟩,⟨⟨Z537,Z3874,Z537,Z537⟩,(R Z1373 u123 123),(R u121 (R u107 Z2102 107) 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z749,Z3962,Z749,Z749⟩,Z1525,Z2291,(R Z3209 u122 122)⟩,⟨⟨Z981,Z4039,Z981,Z981⟩,(R u65 Z1679 65),(R u107 Z2427 107),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,Z4064,Z1037,Z1037⟩,(R Z1745 u114 114),Z2486⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3708,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1213,Z4166,Z1213,Z1213⟩,(R u70 Z1950 70),Z2781⟩,⟨⟨(R u29 Z590 29),Z3906,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1394,(R Z2169 u122 122),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u65 Z832 65),Z3984,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1567,Z2333,Z3293⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3531,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1091 70),Z4097,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1822 u52 52),(R u115 Z2633 115)⟩,⟨⟨Z446,Z3782,Z446,Z446⟩,Z1307,(R u71 Z1993 71),Z2814⟩,⟨⟨(R u70 Z667 70),(R Z3926 u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,Z2239,Z3098⟩,⟨⟨(R Z896 u114 114),Z4006,(R Z896 u114 114),(R Z896 u114 114)⟩,(R Z1611 u64 64),Z2368,Z3310⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3596,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1132,(R Z4116 u114 114),Z1132,Z1132⟩,Z1866,Z2693⟩,⟨⟨Z503,Z3849,Z503,Z503⟩,(R Z1347 u59 59),Z2048,Z2846⟩,⟨⟨(R u71 Z714 71),Z3946,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2262,Z3187⟩,⟨⟨(R u115 Z939 115),Z4024,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1636,(R u107 Z2409 107),Z3333⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3644,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1176,Z4144,Z1176,Z1176⟩,(R Z1904 u69 69),Z2749⟩,⟨⟨Z552,Z3881,Z552,Z552⟩,Z1377,(R u121 Z2109 121),Z2896⟩,⟨⟨Z763,(R Z3966 u114 114),Z763,Z763⟩,(R Z1532 u93 93),(R (R Z2302 u41 41) u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z987,Z4044,Z987,Z987⟩,Z1687,Z2439,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3486,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1055 u69 69) u93 93),Z4069,(R (R Z1055 u69 69) u93 93),(R (R Z1055 u69 69) u93 93)⟩,(R (R Z1772 u43 43) u51 51),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨(R u1 Z370 1),Z3756,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1251 121),(R u7 Z1962 7),Z2788⟩,⟨⟨Z619,Z3910,Z619,Z619⟩,Z1404,(R u107 Z2205 107),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z840,Z3990,Z840,Z840⟩,Z1579,Z2342,Z3297⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3548,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1099 70),Z4101,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1826,(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z459,Z3805,Z459,Z459⟩,(R Z1318 u122 122),(R u71 Z2000 71),(R u115 Z2833 115)⟩,⟨⟨(R u70 Z674 70),Z3932,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1421,Z2243,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z900,Z4010,Z900,Z900⟩,Z1616,Z2374,Z3315⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3614,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1148 71),Z4121,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,Z2704⟩,⟨⟨(R u107 Z513 107),Z3860,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1356,Z2059,Z2856⟩,⟨⟨(R u71 Z723 71),Z3950,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u29 Z1485 29),Z2266,Z3194⟩,⟨⟨Z952,Z4029,Z952,Z952⟩,Z1640,(R u107 Z2415 107),Z3341⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3652,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1186,(R Z4149 u114 114),Z1186,Z1186⟩,(R u6 Z1915 6),Z2753⟩,⟨⟨Z557,Z3885,Z557,Z557⟩,Z1382,Z2145,Z2907⟩,⟨⟨Z777,Z3972,Z777,Z777⟩,(R u29 Z1537 29),Z2307,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z999,Z4048,Z999,Z999⟩,Z1704,(R Z2460 u64 64),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3508,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1069 6),Z4074,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u115 Z1778 115),Z2560⟩,⟨⟨(R u65 Z405 65),Z3760,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1263 u93 93),(R u7 Z1971 7),(R Z2801 u114 114)⟩,⟨⟨(R (R Z631 u69 69) u93 93),Z3916,(R (R Z631 u69 69) u93 93),(R (R Z631 u69 69) u93 93)⟩,Z1408,(R (R u107 Z2219 107) u123 123),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z860,Z3994,Z860,Z860⟩,(R Z1584 u93 93),Z2358,Z3302⟩⟩,⟨⟨⟨Z161,Z3568,Z161,Z161⟩,⟨Z1105,(R Z4106 u114 114),Z1105,Z1105⟩,Z1837,(R u115 Z2678 115)⟩,⟨⟨Z468,Z3826,Z468,Z468⟩,Z1322,Z2011,(R u115 Z2837 115)⟩,⟨⟨Z682,Z3936,Z682,Z682⟩,Z1427,(R u107 Z2253 107),(R u121 Z3142 121)⟩,⟨⟨Z925,Z4014,Z925,Z925⟩,Z1620,Z2384,Z3320⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3618,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1155 71),Z4135,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1884,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z527,Z3864,Z527,Z527⟩,Z1365,(R u121 (R u107 Z2093 107) 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3956,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1519,Z2276,Z3204⟩,⟨⟨(R Z976 u52 52),Z4033,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1670 65),(R u107 Z2421 107),Z3373⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3658,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1196,Z4158,Z1196,Z1196⟩,(R u70 Z1935 70),Z2757⟩,⟨⟨Z566,Z3897,Z566,Z566⟩,Z1386,Z2156,Z2911⟩,⟨⟨Z790,Z3976,Z790,Z790⟩,Z1541,Z2325,Z3247⟩,⟨⟨Z1003,Z4054,Z1003,Z1003⟩,Z1718,Z2467,Z3432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2179241 ok2179241)
