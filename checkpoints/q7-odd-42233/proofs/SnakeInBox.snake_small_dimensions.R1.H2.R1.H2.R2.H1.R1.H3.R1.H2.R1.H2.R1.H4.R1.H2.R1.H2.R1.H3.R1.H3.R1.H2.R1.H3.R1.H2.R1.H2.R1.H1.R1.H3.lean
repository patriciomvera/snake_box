import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1135012671898615964) (lf 141304359002337) (lf 9518817198302440767492)) (node (lf 1450129) (lf 15906480331) (lf 3506497) (lf 1450129)) (node (lf 12819095703) (lf 53332555767837) (lf 1785863) (lf 12819095703)) (node (lf 15906218155) (lf 62129722662957) (lf 15034171488) (lf 15906218155))) (node (node (lf 1351813) (lf 35738356162593) (lf 3227907) (lf 1351813)) (node (lf 99516339658901) (lf 1712209) (lf 3457381) (lf 99516339658901)) (node (lf 2885984291) (lf 123710025195727) (lf 12215001142) (lf 2885984291)) (node (lf 62126769446953) (lf 17114734831) (lf 2081002) (lf 62126769446953))) (node (node (lf 368657) (lf 55531042086981) (lf 3293455) (lf 368657)) (node (lf 18143619768341) (lf 14899937478) (lf 3187075) (lf 18143619768341)) (node (lf 30239724216359) (lf 53332555735073) (lf 16643981329) (lf 30239724216359)) (node (lf 105015642742935) (lf 141303419347177) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 1302673) (lf 8560226109437932765320) (lf 3457321) (lf 1302673)) (node (lf 2214830101) (lf 14564368585) (lf 1785989) (lf 2214830101)) (node (lf 1333091880732491784) (lf 15570878630) (lf 16912924726) (lf 1333091880732491784)) (node (lf 9150449853405433594024) (lf 3080313) (lf 9150449853405433594024) (lf 9150449853405433594024)))) (node (node (node (lf 1204359) (lf 4362592287) (lf 141304358969537) (lf 1204359)) (node (lf 10134659219) (lf 15906611405) (lf 3457353) (lf 10134659219)) (node (lf 53330676293663) (lf 139103322218715) (lf 16107233392) (lf 53330676293663)) (node (lf 11879702695) (lf 132507057873101) (lf 16644784248) (lf 11879702695))) (node (node (lf 319495) (lf 1441187618913386528) (lf 3514795) (lf 319495)) (node (lf 30238650343447) (lf 62128917192781) (lf 3285391) (lf 30238650343447)) (node (lf 1351717) (lf 17114603743) (lf 13422960712) (lf 1351717)) (node (lf 132503030833321) (lf 17114718443) (lf 17047683192) (lf 132503030833321))) (node (node (lf 1417361) (lf 13490512067) (lf 3490073) (lf 1417361)) (node (lf 10330573015638421438472) (lf 14899789974) (lf 1106053) (lf 10330573015638421438472)) (node (lf 100616656707747) (lf 12986944727638820388896) (lf 2080785) (lf 100616656707747)) (node (lf 104465886920854) (lf 9445818464106941382832) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 1433735) (lf 129207314784459) (lf 3178801) (lf 1433735)) (node (lf 14832345243) (lf 15101272217) (lf 1917061) (lf 14832345243)) (node (lf 8560118009301034107016) (lf 16712081641) (lf 17047224384) (lf 8560118009301034107016)) (node (lf 1414164371881672730) (lf 17249018073) (lf 1414164371881672730) (lf 1414164371881672730)))) (node (node (node (lf 1597587) (lf 140200686117047) (lf 141304224686305) (lf 1597587)) (node (lf 29138736029715) (lf 7449862223) (lf 3539285) (lf 29138736029715)) (node (lf 53330676293657) (lf 121510733455517) (lf 2080903) (lf 53330676293657)) (node (lf 16040452267) (lf 139104396091565) (lf 16913268832) (lf 16040452267))) (node (node (lf 1630343) (lf 9445602263833815416992) (lf 3178765) (lf 1630343)) (node (lf 100615985504407) (lf 132506252353737) (lf 3252619) (lf 100615985504407)) (node (lf 55528894308389) (lf 14967070927) (lf 1786001) (lf 55528894308389)) (node (lf 169328817643556) (lf 140203773485231) (lf 169328817643556) (lf 169328817643556))) (node (node (lf 1417373) (lf 1630403) (lf 3277089) (lf 1417373)) (node (lf 7969822190145161576596) (lf 53332287332377) (lf 10201636888) (lf 7969822190145161576596)) (node (lf 12282306727) (lf 9445746397715736690848) (lf 17046896664) (lf 12282306727)) (node (lf 106115288719529) (lf 2072805) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 927837191354318982) (lf 1053955576194228418) (lf 3506485) (lf 927837191354318982)) (node (lf 2214846487) (lf 119311307448473) (lf 2080773) (lf 2214846487)) (node (lf 129204361715875) (lf 16712016041) (lf 15705112648) (lf 129204361715875)) (node (lf 4094074909) (lf 1153060608667254972) (lf 4094074909) (lf 4094074909)))) (node (node (node (lf 172037) (lf 140200551833759) (lf 3162371) (lf 172037)) (node (lf 46732801187861) (lf 16040714443) (lf 3473761) (lf 46732801187861)) (node (lf 123708011454621) (lf 9298167940976811278492) (lf 11275477032) (lf 123708011454621)) (node (lf 1450033) (lf 16175194347) (lf 17047519332) (lf 1450033))) (node (node (lf 79791760605864921497911300) (lf 55530505150531) (lf 3293453) (lf 79791760605864921497911300)) (node (lf 12282159251) (lf 1531274456747122756) (lf 3449251) (lf 12282159251)) (node (lf 125905424130211) (lf 17114587343) (lf 15302008932) (lf 125905424130211)) (node (lf 846777897163456660) (lf 62129722499121) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 253969) (lf 12101460469257547055112) (lf 3211559) (lf 253969)) (node (lf 1270031589472165906) (lf 53332287234073) (lf 12885991488) (lf 1270031589472165906)) (node (lf 26940786663461) (lf 195720318328868) (lf 14631206964) (lf 26940786663461)) (node (lf 136901614297257) (lf 1876149) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 401425) (lf 7315628109) (lf 3391803) (lf 401425)) (node (lf 12819112095) (lf 122060556427418) (lf 12080701492) (lf 12819112095)) (node (lf 4094042157) (lf 130857723322538) (lf 123159530176596) (lf 4094042157)) (node (lf 106115557138589) (lf 140754602934462) (lf 106115557138589) (lf 106115557138589))))) (node (node (node (node (lf 1204357) (lf 1564735) (lf 141304359002305) (lf 1204357)) (node (lf 1712273) (lf 14027432133) (lf 3522881) (lf 1712273)) (node (lf 14966841503) (lf 1567305453124812828) (lf 1785991) (lf 14966841503)) (node (lf 3288719399) (lf 1639371844329504812) (lf 15302606948) (lf 3288719399))) (node (node (lf 1613957) (lf 1441187619047702576) (lf 3416479) (lf 1613957)) (node (lf 7822230220957683957892) (lf 53331750412361) (lf 3309933) (lf 7822230220957683957892)) (node (lf 1306066984232058915) (lf 140202833862875) (lf 12885426193) (lf 1306066984232058915)) (node (lf 91882494582086001678942224) (lf 16175194287) (lf 16913399920) (lf 91882494582086001678942224))) (node (node (lf 630801) (lf 8412634141899923931268) (lf 3178773) (lf 630801)) (node (lf 48930482233367) (lf 14899937430) (lf 3219847) (lf 48930482233367)) (node (lf 10846892702916925472774) (lf 12986944728738600517712) (lf 16644186232) (lf 10846892702916925472774)) (node (lf 104465954168998) (lf 9445818464107210014896) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 1433745) (lf 8560262138234951729288) (lf 3162411) (lf 1433745)) (node (lf 6241361941) (lf 14564368537) (lf 15033475168) (lf 6241361941)) (node (lf 6789194545579406164104) (lf 15973531814) (lf 17047142454) (lf 6789194545579406164104)) (node (lf 9150449853405433594008) (lf 25233924184) (lf 9150449853405433594008) (lf 9150449853405433594008)))) (node (node (node (lf 1335431) (lf 35738356211743) (lf 141304358904033) (lf 1335431)) (node (lf 10403094675) (lf 6376005711) (lf 3391829) (lf 10403094675)) (node (lf 35736342732825) (lf 123709890977949) (lf 16644104312) (lf 35736342732825)) (node (lf 12819243183) (lf 132507057873069) (lf 2064602) (lf 12819243183))) (node (node (lf 1122439) (lf 106115691421881) (lf 3547567) (lf 1122439)) (node (lf 10256524826167014998022) (lf 62128917192777) (lf 3441009) (lf 10256524826167014998022)) (node (lf 55528894275619) (lf 15101321375) (lf 14227767313) (lf 55528894275619)) (node (lf 132504104607913) (lf 16040943823) (lf 2081020) (lf 132504104607913))) (node (node (lf 1679505) (lf 13893181639) (lf 3162395) (lf 1679505)) (node (lf 101715631349911) (lf 1777753) (lf 1187845) (lf 101715631349911)) (node (lf 11342766243) (lf 123710025113761) (lf 2080913) (lf 11342766243)) (node (lf 106115288719541) (lf 2072825) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 1433759) (lf 129207314800843) (lf 3260721) (lf 1433759)) (node (lf 10805813397) (lf 16711885001) (lf 16107217008) (lf 10805813397)) (node (lf 1342097980676988962) (lf 16175145161) (lf 116561655005256) (lf 1342097980676988962)) (node (lf 1548349) (lf 141303956185305) (lf 1548349) (lf 1548349)))) (node (node (node (lf 873787397950718084) (lf 140200686117039) (lf 141304224686273) (lf 873787397950718084)) (node (lf 46732801122323) (lf 14966989007) (lf 3277149) (lf 46732801122323)) (node (lf 87045020344130017658339344) (lf 139103053766861) (lf 10200743953) (lf 87045020344130017658339344)) (node (lf 12819226791) (lf 9298240007367613317292) (lf 17047486560) (lf 12819226791))) (node (node (lf 40134926082057) (lf 13624713411) (lf 3195149) (lf 40134926082057)) (node (lf 10671562903) (lf 8265082710607389065360) (lf 3375481) (lf 10671562903)) (node (lf 55528894341157) (lf 17114587355) (lf 15033171985) (lf 55528894341157)) (node (lf 169328817643540) (lf 17114718415) (lf 169328817643540) (lf 169328817643540))) (node (node (lf 1679517) (lf 1695943) (lf 3359011) (lf 1679517)) (node (lf 7969822186296669536392) (lf 66526426865737) (lf 11275378728) (lf 7969822186296669536392)) (node (lf 12282290339) (lf 1876069) (lf 14631108648) (lf 12282290339)) (node (lf 106115288719513) (lf 2072789) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1187857) (lf 6241787981) (lf 3522869) (lf 1187857)) (node (lf 4228128799) (lf 136904298930377) (lf 2080901) (lf 4228128799)) (node (lf 95669055742114) (lf 15638012073) (lf 16913072200) (lf 95669055742114)) (node (lf 35738221977645) (lf 141304358887615) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 303109) (lf 864796144030826654) (lf 3187075) (lf 303109)) (node (lf 83418980732527781374738436) (lf 14966972615) (lf 3490145) (lf 83418980732527781374738436)) (node (lf 8265006124671624773776) (lf 9298167940976408625308) (lf 12080021521) (lf 8265006124671624773776)) (node (lf 62126769446959) (lf 140203907735787) (lf 16108044400) (lf 62126769446959))) (node (node (lf 110512261243017) (lf 55531042021443) (lf 3326221) (lf 110512261243017)) (node (lf 12282224791) (lf 1531274456747122708) (lf 3473785) (lf 12282224791)) (node (lf 1368103) (lf 17114587295) (lf 1917073) (lf 1368103)) (node (lf 1499191) (lf 1657386792662171728) (lf 1499191) (lf 1499191))) (node (node (lf 385041) (lf 12101460473106039095304) (lf 3227943) (lf 385041)) (node (lf 120407194837147) (lf 66526963769369) (lf 13422862408) (lf 120407194837147)) (node (lf 26940786663433) (lf 195719848296484) (lf 16912908340) (lf 26940786663433)) (node (lf 136901614297241) (lf 1745077) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 663569) (lf 14027432139) (lf 3350935) (lf 663569)) (node (lf 14966595743) (lf 122060489179290) (lf 12886007872) (lf 14966595743)) (node (lf 4094009381) (lf 130857655943338) (lf 15705210964) (lf 4094009381)) (node (lf 139101174472877) (lf 140203706269886) (lf 139101174472877) (lf 139101174472877))))) (node (node (node (node (lf 1335429) (lf 4362592311) (lf 141304358969585) (lf 1335429)) (node (lf 1543675923) (lf 15906513101) (lf 3547567) (lf 1543675923)) (node (lf 1318945) (lf 1567303803253391388) (lf 15301640199) (lf 1318945)) (node (lf 4228243495) (lf 1639370194458083372) (lf 1917146) (lf 4228243495))) (node (node (lf 73735) (lf 1441187619047702560) (lf 3449251) (lf 73735)) (node (lf 1237015) (lf 62128917192783) (lf 3342701) (lf 1237015)) (node (lf 11476983971) (lf 123710025195679) (lf 12886089792) (lf 11476983971)) (node (lf 106114751783081) (lf 140203907735759) (lf 17047617648) (lf 106114751783081))) (node (node (lf 9887797121271134814212) (lf 1630279) (lf 3211543) (lf 9887797121271134814212)) (node (lf 10330573015638421454868) (lf 14497136790) (lf 3416479) (lf 10330573015638421454868)) (node (lf 10846928735012546469894) (lf 12986944728738600517664) (lf 2064401) (lf 10846928735012546469894)) (node (lf 104465954168982) (lf 8892402629997261095088) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 1695889) (lf 8560262142083443769480) (lf 3244331) (lf 1695889)) (node (lf 6241624093) (lf 15101272265) (lf 15301640197) (lf 6241624093)) (node (lf 8560118005452542083208) (lf 16712016101) (lf 14631305280) (lf 8560118005452542083208)) (node (lf 9150449853405299277976) (lf 25233924184) (lf 9150449853405299277976) (lf 9150449853405299277976)))) (node (node (node (lf 1597575) (lf 106115691372719) (lf 141304358904001) (lf 1597575)) (node (lf 10403111059) (lf 6375989319) (lf 3473749) (lf 10403111059)) (node (lf 53328528777241) (lf 121510733455565) (lf 2064519) (lf 53328528777241)) (node (lf 11745452199) (lf 139104127639757) (lf 2080986) (lf 11745452199))) (node (node (lf 1237127) (lf 7121298999747529801888) (lf 3211529) (lf 1237127)) (node (lf 87421443301523) (lf 132505178595529) (lf 3457393) (lf 87421443301523)) (node (lf 29140078370853) (lf 140202833862863) (lf 14228267092) (lf 29140078370853)) (node (lf 8855301943827497320592) (lf 16040943791) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 1286277) (lf 13893181639) (lf 3244315) (lf 1286277)) (node (lf 6789122479188201341064) (lf 53332287332425) (lf 1089553) (lf 6789122479188201341064)) (node (lf 100617059377319) (lf 141302345474265) (lf 14630977560) (lf 100617059377319)) (node (lf 101717107974313) (lf 2040037) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 1695903) (lf 129207314768067) (lf 3391797) (lf 1695903)) (node (lf 14832345237) (lf 14564270233) (lf 16644087928) (lf 14832345237)) (node (lf 129204361732267) (lf 16175145129) (lf 14631370824) (lf 129204361732267)) (node (lf 4362575925) (lf 17249050861) (lf 4362575925) (lf 4362575925)))) (node (node (node (lf 1089541) (lf 140200686117023) (lf 141304224555201) (lf 1089541)) (node (lf 29139004497941) (lf 16040730831) (lf 3318163) (lf 29139004497941)) (node (lf 106113677910169) (lf 139103322218709) (lf 10201735192) (lf 106113677910169)) (node (lf 16040452263) (lf 1957999) (lf 15705342052) (lf 16040452263))) (node (node (lf 79790579942186610048679940) (lf 13624729795) (lf 3244301) (lf 79790579942186610048679940)) (node (lf 12282175639) (lf 8855378520966094717072) (lf 3408249) (lf 12282175639)) (node (lf 88255274378863047984037892) (lf 14967070879) (lf 15033573472) (lf 88255274378863047984037892)) (node (lf 169328347742228) (lf 17114718383) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 1679533) (lf 44535120437257) (lf 3195173) (lf 1679533)) (node (lf 7969822190145161576584) (lf 66526426865689) (lf 12080685108) (lf 7969822190145161576584)) (node (lf 12282355879) (lf 59930162274341) (lf 16912810024) (lf 12282355879)) (node (lf 136902151184567) (lf 2072757) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 139273) (lf 6241755205) (lf 3359031) (lf 139273)) (node (lf 6375612447) (lf 9150593986187708924056) (lf 1187847) (lf 6375612447)) (node (lf 3020251173) (lf 9150666052578913616040) (lf 17047289928) (lf 3020251173)) (node (lf 35738221977629) (lf 140754603065566) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 1122437) (lf 1144019871287591070) (lf 3195139) (lf 1122437)) (node (lf 99516071190675) (lf 16040714439) (lf 3514795) (lf 99516071190675)) (node (lf 8265006124671624741008) (lf 1826911) (lf 12080783412) (lf 8265006124671624741008)) (node (lf 35737416605737) (lf 132507192090831) (lf 16644915320) (lf 35737416605737))) (node (node (lf 7379454313395251101828) (lf 55530505183301) (lf 3162383) (lf 7379454313395251101828)) (node (lf 6715326495144419672198) (lf 1531272257522401300) (lf 3506553) (lf 6715326495144419672198)) (node (lf 25841275035683) (lf 9371954918371161129118) (lf 16107044881) (lf 25841275035683)) (node (lf 170428463505446) (lf 1657386792661942320) (lf 170428463505446) (lf 170428463505446))) (node (node (lf 647185) (lf 12101460473106039078920) (lf 3309863) (lf 647185)) (node (lf 120407060603027) (lf 66526426767385) (lf 14228168788) (lf 120407060603027)) (node (lf 1333091880732508196) (lf 15973810374) (lf 17047126068) (lf 1333091880732508196)) (node (lf 101716973658265) (lf 2039929) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 1187977) (lf 13758980293) (lf 3408193) (lf 1187977)) (node (lf 10671579287) (lf 1810525) (lf 13422878792) (lf 10671579287)) (node (lf 7315234853) (lf 1941613) (lf 16913170516) (lf 7315234853)) (node (lf 139101174472861) (lf 141304359002361) (lf 139101174472861) (lf 139101174472861))))) (node (node (node (node (lf 1597573) (lf 4362592303) (lf 141304358969569) (lf 1597573)) (node (lf 1812111379) (lf 14832738501) (lf 3424585) (lf 1812111379)) (node (lf 53328528793625) (lf 123709890978005) (lf 1917063) (lf 53328528793625)) (node (lf 7449468967) (lf 139104396091627) (lf 16107913328) (lf 7449468967))) (node (node (lf 188423) (lf 1441187619047604256) (lf 3482023) (lf 188423)) (node (lf 30238247673875) (lf 53331750395977) (lf 3211631) (lf 30238247673875)) (node (lf 93469629776035) (lf 15101321423) (lf 13422362641) (lf 93469629776035)) (node (lf 106114751766697) (lf 140203907735727) (lf 16913465464) (lf 106114751766697))) (node (node (lf 1286289) (lf 13490512067) (lf 3277079) (lf 1286289)) (node (lf 10330573015638421454856) (lf 122060287819926) (lf 3383707) (lf 10330573015638421454856)) (node (lf 96218610196643) (lf 12986944728738332016672) (lf 2064529) (lf 96218610196643)) (node (lf 101167352037526) (lf 9445818464107209818288) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1302663) (lf 8560262142083443753096) (lf 3309867) (lf 1302663)) (node (lf 10537361557) (lf 16711950553) (lf 15301910628) (lf 10537361557)) (node (lf 8560118009301034123400) (lf 15638241449) (lf 16913006656) (lf 8560118009301034123400)) (node (lf 499755) (lf 25233924184) (lf 499755) (lf 499755)))) (node (node (node (lf 1335443) (lf 106115691372703) (lf 141304358772929) (lf 1335443)) (node (lf 1220629) (lf 7449731143) (lf 3490133) (lf 1220629)) (node (lf 53330676293661) (lf 139103053766869) (lf 2080775) (lf 53330676293661)) (node (lf 12819226795) (lf 139104127639725) (lf 15705309280) (lf 12819226795))) (node (node (lf 1368199) (lf 9445602264933327044768) (lf 3227913) (lf 1368199)) (node (lf 10268893331) (lf 132506252353743) (lf 3482023) (lf 10268893331)) (node (lf 55528357437477) (lf 140202833862815) (lf 1785873) (lf 55528357437477)) (node (lf 1482805) (lf 140203773485263) (lf 1482805) (lf 1482805))) (node (node (lf 1417349) (lf 1646791) (lf 3277083) (lf 1417349)) (node (lf 7969714099905612644488) (lf 66526963769429) (lf 1187973) (lf 7969714099905612644488)) (node (lf 11745435815) (lf 9445746397716005126304) (lf 16912678936) (lf 11745435815)) (node (lf 101717107974297) (lf 2040021) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1695919) (lf 981897982156300482) (lf 3473717) (lf 1695919)) (node (lf 2214846491) (lf 16711884953) (lf 2064517) (lf 2214846491)) (node (lf 129204227498147) (lf 16712016073) (lf 123158724870216) (lf 129204227498147)) (node (lf 4094074925) (lf 17249050845) (lf 4094074925) (lf 4094074925)))) (node (node (node (lf 73733) (lf 140200551833775) (lf 9482761497348356702400) (lf 73733)) (node (lf 46732801155093) (lf 13893198023) (lf 3440993) (lf 46732801155093)) (node (lf 123705863954585) (lf 8265136760400524181660) (lf 11274616849) (lf 123705863954585)) (node (lf 16040583343) (lf 201218077605934) (lf 16913301604) (lf 16040583343))) (node (node (lf 79791760533807327459983364) (lf 55530236715075) (lf 3260685) (lf 79791760533807327459983364)) (node (lf 10671546515) (lf 51132995510293) (lf 3424633) (lf 10671546515)) (node (lf 99517145063587) (lf 140202699612367) (lf 15301640209) (lf 99517145063587)) (node (lf 1387141674136010772) (lf 1974385) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 918828892453732484) (lf 12101460473106039095364) (lf 3162407) (lf 918828892453732484)) (node (lf 7969822190145161560200) (lf 66526963769417) (lf 12214902838) (lf 7969822190145161560200)) (node (lf 1384489) (lf 195720318328900) (lf 17047027752) (lf 1384489)) (node (lf 101717107875993) (lf 1876181) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 270353) (lf 7315497029) (lf 3522871) (lf 270353)) (node (lf 6375858207) (lf 122060556427466) (lf 11275395112) (lf 6375858207)) (node (lf 3288703013) (lf 130857723322570) (lf 14631469140) (lf 3288703013)) (node (lf 106115557138605) (lf 140754603065534) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 1220741) (lf 1581121) (lf 3219847) (lf 1220741)) (node (lf 117108257235091) (lf 16040845519) (lf 3391845) (lf 117108257235091)) (node (lf 2617548835) (lf 15101321435) (lf 12214255633) (lf 2617548835)) (node (lf 62126769446957) (lf 132507192090799) (lf 2064618) (lf 62126769446957))) (node (node (lf 237585) (lf 55531042054213) (lf 3211535) (lf 237585)) (node (lf 1253401) (lf 990910679573102740) (lf 3539321) (lf 1253401)) (node (lf 30239321546787) (lf 1843297) (lf 16107315312) (lf 30239321546787)) (node (lf 170428463505430) (lf 1657386792527724592) (lf 170428463505430) (lf 170428463505430))) (node (node (lf 9961593105864873607174) (lf 7969930299079227113608) (lf 3424553) (lf 9961593105864873607174)) (node (lf 86871888846994) (lf 15101272277) (lf 1785861) (lf 86871888846994)) (node (lf 1333088032240467976) (lf 15973810342) (lf 14631223350) (lf 1333088032240467976)) (node (lf 106115288604825) (lf 25233924184) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 1319057) (lf 14832738507) (lf 3440961) (lf 1319057)) (node (lf 12819095707) (lf 53332555767885) (lf 14228185172) (lf 12819095707)) (node (lf 11879686315) (lf 62129722662989) (lf 17047388244) (lf 11879686315)) (node (lf 864795044384964764) (lf 141304359002353) (lf 864795044384964764) (lf 864795044384964764))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18ae1e885aa85530aa413b83ba868b043c07183448c4b01e41de419180f60642270c1ed09c117b60f6862484e70d1c139834482ab05541b145bf848a096a288c3ef05f112961f185b103e1026e0c8809a84f709ec15944718a3a0024006800b088110a60058462825b16fc0964045808a157220cc23f0a710e0e1b585da8683093c16442d1849e0d8a022c593008a16aa118c471089210a42378489012e0b44019823f0bfe0d042f64125824a05ca022c5110aae01142a882d1012e08c423984bf07ca18aa118c1b5026213f2022c62b0aae0b3c1f184b50baa01142b484a909f901162ab82cf07c612d42ea812d03e212f418c84bb084e127c25980bf0a92143c27883d10b3204c428383590b7a0d6c0da81eb03ce090415b823b012610c402281430832129421781230706005c09f81610ac606641dc81d306920414118462b879616a2314c569040a158a313c07500f20582300c3d10a6d17ce04985f282df05bc1bc45f183da042411241f183e214c604c81b28a2314242d5450d801a0024017450b80660972284c3d30afd141e0988423884606c2281c24f06d613fe1cc835c89fb0f442cc44fb87a2160a17fc30105fe107a27cc383008a129227bc3d30b5513be05a82c28137026c1a444e983da06ca0f7c0b5038904b60f7812d036113860d08222899314c40068009001601c2263c2ff04820ae2254c1ed09510a9619c833b00190a4e149829b04c9064615482a50865049e0c88195024d13161b5835c805701f401544c382fe0de2260c031005e0d8a258c37703020e4a254c131036106061bb818106f512560888228802713ac009447b89ba125223cc4d908f511ae277847888c713b4235445789e6118a22ac4e908ad114e26d845488831354229443b89a61102038c4e1087500e6267807080570074015401780ea005a01ac0750069009603a8038802f009400b4035804a00d201cc025007101c62648070801b0034038400b801601c2004c00900e1004e2848012892b13fc009447b89f6004a23cc50d002511ae285801288c7144400944578a0e004a22ac4fd0025114e27c8012888313dc009443b8a06004a034c0690025019e0338012806300c4009402f805e004a016c02d0025011623d804480bf125402f40ab895202aa21bc4a908d500062588000885f12c4217443589861152210c4c108c5068e2608456828b131423c4123898e114c091405f8882017a022c43b0089050e21a8044815710dc022400188420002013c0270155044e03c81a2813701dc08940198032026a09ac01b026900a60148142806f00a40a24017802e00da01ac017006900e600b803886e30ffc300403d86e217c2015c02b00790ace04182b2856b020c15a40a3803e028a08ec07f023916ee01885ba817b00b405e41ad810206b208dc07f0235090e01182428c4b0444112462380760352310c25306c5187e13583ab06ed187601d80d687130e241c58056887b10f402f461b86520fe221cc045092a10e2142c3c3050a0f2220ec41d000118661d483fa8c2f0ccc1fd461582a2070a0a9c1530391175e01785d6887b130421e461387fa0fd225cc3cb0a8d121e25c848685c30b842d9448587b6147223bc48508ed08be11782050a96100c29243158a8e0fbc18a853b0a9612be1d483f485bb0b741f344ad895e12b22f2c2ab04ad14e61ef85e5057112761e885388937023c05280cc867b0ffc1d083f4845f020403f8203040a08bc2924319893a126a18bc409010201fc10881d5045d0c5618c8547062e0194030830f062a0cf218cc3170096011c194833307a60c62308c2ab05ae0d0a18bc04b008e152c1948333062d183e1b483c88c1b0b3c1ef460b87aa1472304c08300fa093c1b782eb04c9181e04b81b48c0b0f2c2a145f38be60f92301c0b501a91806041808107360e1c1e345ff847e0ae22f8c08100fa07642f844838b920d62215c42b090517f61b8851882170aac1df40c5840a06fa04ac10b012a031220ec4c3083910ce219805e82f705ec0bb82288bf707b411245f983da06c22fbc205037910c621880448beb05442f7441b847e0d5a20cc41b083117ce25e8429057517c60a881668b9707f42e545ef83a2070a2f6c033019117ae126835c8bcf179c15e45e9814a17620a4c149038d1226257848888db092c1634423884611b22f3c3e70bcb122c25a45e382760d7a211c423096a0f822f0c2ab068d0d061a0825c88bf12e422f45df867217761d983f48bb7093c1ae45d982a2123a2ebc19300e11756262846c8ba70c7c161449f898a127a224c49d089112de12782c6884b109425b444b8982112a230c2030379109e213846086630cc413582fa8ba30e841fb45cf866a0b222e6c30705f111ce21584728b9707ec02b44a187ca12d4262846d0369123e0e681c6885310a4247448d857a1284257848c8917131424545c98b6e0f922e3c4b7097212aa2e2c3330591170e24484af0975116e258845a8b83093c1b045bf87ca16c62d8846c8b7b08fc1ad45bb853a065c03845b9880a0fd21d2c3a507fe0fd22dbc49f0b63131425a44758b62000221fc001026611d2219c43f083f011420f8432883310640004475808a10642608430871f131c23a438d871e0e3402b45b584d60cdc17b45b3849e0b022d8c05f083a130c21f45af887e017a2d6c15106c1) (ReplayFast.packedGroup 6 0xc02b401380060e32003c00309810016120823b087d000e00982cb008a008c00f801d000e001400180210c5a118c16982d5059e114c26884e3016a033c12782c70696097a010c003000a001c01c40138006001c002819909ce0114010801309a2073c22081d7087604c40e984d903b6118c1f384b50baa17e200ac3a907ed004e3158109000e00140018013046211ea009c19909ce00840228007000a000c04b801308f207540e88463087604c42504013812e066427381af017e0084011801d000e0014001821f002a07cc026846f0baa12b4213847d096a009421d81e5033a125406484e308a60bcc1b7826705420ac40588012802b06642738015009e124423984a8809f025c02782bc819308fc24685b2809f06642738015043e00840d780bf02ae07940038005000608fc027845281630664273813103420ef40ae83950bc5013e1b78023003a0baa00ac4d3004a12d425e84490029009600380050006011401081d907ce118a00ac4d3012e066427384cd004600740038005002a000c2ea8531009e090411f841f08a610b41b98025049e0324131811105ca138a027c48b057901360f98133036d008601084f3000e000c00280450422071405d846b0806189c1fb4039840211ea010c007000a000c01084db0306032a010c4d9000e0014001862d08c602c4010801302d210ec1f384bb095a093c011801d04c20a84228839506b9008626c80050006001c010844103da18b4231819909ce08c426e80450306114c0c5804d07ce07140e184b50baa12a40d984d3012e053401c84d0809b13cc0ad80448043013c026801f004206b20c5c0b1004600741568630830702c40038005000618b4231823109ba011400e802107ce12d424f82e90306134a058c04f009a007c010818b037100e605880388317001c00280030c5a118c1f384b5093e08c426e818b09d60bbc1b684d285df001c002800306d60ba60cc85b309cd062e0038005000618b423183e7096a17540cc84e709b2062c254843a83170edc022804f003a00840c542318006001c002820187a611aa0fac3ff07f106e626a81ad87aa08040dc418b82a218540c581628333001c002800307a211aa0c5c18b0359060e0a8816482ef02d417485d282b7085c10c8038826b06140c1822282130f5426a40cb81961352022c04509aa001c002800301970f5423540c383e606c40bb8222808b056c268858309b2135c00380050006011416582ef08c60f8c25f842b040a07b40f18105018611aa022c58302b6134406580450166013400e801f019e13dc1614045808a13ca038c36d06bd01160228003000e00141998070808b18ac2c180cb009a046c08486330332160c26c81f503e6056c26883d309ba032c27184d7035e133400f801d002a0f7416783e3097612cc244838f037e029406780cd05da078426d8157059209141e884e7047e095c12c82a7008a00d2084c62b0b06032c026811b0c66030e06584e302b6134426b858309b2133400f801d000e001400a8003026a06fc05280cf05960bbc171846309ba0f8c25a84bf0baa10ac0d881b3044a088c0618177010a042417f8445004d04d62718007000a000c23b84bf0796118c1f182cf0c5d030e06584e30b06136426b82250212088c0ad84d1035e007c00e8007000a000c05280c3019e033417782ed05c6078423184db09ba055c1f185f3096a12cc01385d5071e11140d881bd086a05dc08f84190269032e0018007000a11ac06584f283330f2c276411785a60f8a065c15b09a20ba4194840107ea0fe40cb8231022e032c059819906a1045e17484cf003e007406782c7022e16ea118c19702b6134411886248a6307d429841e3840a17ea0adc003000a001c2c184d90c5a118c0ad84dd03da05aa0adc15b09c6001c00280030046007c038830705be0afa0ccc2950071056e0038005000618b423184d7035e160c05f81e309b2007401082db02220f9425984bd097e0e3c224842b08d618cc0de8227027606640b1843b02b6032404b862e8903112424046338b06136410284d68c5b000c00280070c59062604b81888c63093413045838b0613ca317c3d308f518b61e5846a8b07160c315c003000a001c23545838c5a18ac20185828c5718b40028003000e18ac1fa462d800e00140018627042a0cec1fc862b880611aa313c3b50c4b0ecc01c45f1841217c2061c105014a007c00e82cb0186033c268436b86d6114a118c01f003a045c08080cc831304c411881b482d3013c00e802102ca05a40c481ac8b6704c42de458387ee0cec19c821300710bae175824f04c5141e07f821a89ef03ec08d44a58776171c1f0445183420ef221fc12b087d10be19c83b307f502f607e80bc877302440d9434380160034016417587320d7a0b5c2d5012e0f942d881b2824304840ba816a84fb0cac193850c84ef01ec312423380fe020c18a834e83cf189c0988536827b0ba4277412d8952160a091c2e50b65005e00b855c81eb08cc13e8242802f16ac1e5801681370dfc1c08045885e050a00bc5ab0aae152428784f10b2601142d484f70afe0f8416784b5097612cc25e812d094a127c2ea8427063218ac2cc81310a0e12a40da81e70ad2025c04985bd06b20d6c209827704760adc2d28143015610bc0008451002e048c0b0813d0772026c1a180f50691)) (q (ReplayFast.packedGroup 6 0x11203ec14d038501ce08d811d01d600ec0694063842e018a032c3af07e9018e1d883f680c3092c160405f820216ea02bc1950065013605d82c28067003c019400580360012025c2d302b901261d180ca808f0634092403d811a02f201cc5eb000f003c004800d0016001a01bc00f0bad00ce0058038801f003c2a34019816a073c0e3400f893a151c1e5854b006e151c0078515003200f429083ed0a7602d40318049038a071c1f98032807b152c01b854708061494102803d0a32150c00c83e109660e3c25a85d5001e145403f807d00c6018403281ad08e204c40df849b036900f62a580370a8e100c292854300320f84259838f096a1754040807d045e06f409d8163025217e430540198a86152c01b8547080614941f084bf085612cc1c784b50baa003c28a815b0a6a018c03080650096148410281bd037e013428c81dd08e217e40f681e3025606cc09a810f010a006401e80470a51006600780190886068c014404d82ae0f540f0404b801e1454031806100ca073c0eb847109521462023c54302b614d416784bb091212d424f80370a96151c1ff853f001e01cc265823f0556097420d809b006900f62a58373009900de2a3854302b614d4031806100ca0c5401b852907aa11c401e851902620f4c29682cf07ce12d424f842303d60fc41be8358807b0f540078515007a077c04a806500c601842388525062a0124023804b03fe0fc2025c3e1096a1754298837d09d2056c29a82cf093e13d403984cb0126012c02780050905013e24582b880970adc1ab403d87aa0f4c007851505da022201bc54302b614d416b80370a7e0aac007807300c60184265806507a60f542968471047e0f9c25a84bb093e122c244825d08360e042de8131006a10b417f82b8806f152c1b8853a801f003c0d6851c801f003c29480a30a9614ec1d480370a5a056c29a800f0a52176c1b98519026205cc25a85d50c0d00de29d800f0a52093c1e9854b07520d4c0318049009613141b183930065003e0078546806704941bc400f8c0a056c29a80330a7e0aac007854b0a8e00dc292840305ba12d425d84b30baa12b41c7804f07760e541fb8203042200f2027c06500c601842a5831508060f54238837d07e214ec02b8014806f152c2a3815b0a6a00cc29f82ab05b2044416e84bd06320d1c18e853b075200da01ec1bd0a4100de1fd8203009d00ce2a5803307fe151a019c54b006e150c1d0815b0a6a0b64007808301020f241e3836d06fa146401985c907ca12ec213815f083614b40988484806f10140cc400f8a9600dc290815b0a6a06ac29482d90276020c040803d06c60d7c122800f06da0da428c8543027e050401983e5097612f4244844904b6096415182a7046e029c063811100be14941be840d078d029e27a8073099602a4053847480bf056c29a82d907ca12d424f84f500e6132c083810d0b5e107c0978358801f14ec09d854b007a0d8c18a80650096017c1be837706f208d41378333001d017e0d5852902b614d416c853f055604ec01e8363048a12e42a181730976122412b823f0a5a08f411b84b50baa127c1a9835f06ea055c02f84ab09ea01cc26584a5077e061c05f810d01ca00a422c841f083a05e41dc848481cb047c1ac40bf82b614d40d5852905b214fc155805f092e12ac25c85430276152c01e8363048a05cc25d8489094a061c23f8257047a02fc2928347063a0fd42018546817f0efc2a5815b0a6a01cc2658111033e0d1c1a4831d03160fec1cb8203094e0394112405f82b614d40d58529055604ec01e8363048a0d7c16c8487084a096c0b980330bfa150a01ec19d0a9500de2a5819d035614a401b8543007a14642a583170a4a056c29a82d902760d7c1b4853f02c20c743098546806f00dc032806300c2017c292813b0a9608440e181cb08e206ac294815b0a6a06242a3809587a614b202fc1ab0a5200dc019815707ba056c29a82d9027602fc10f811105ba12f422480c7014a071c0d681e4806f146409d854b006e149410885ee806f01940318061035a11c40d585290376056c29a82d9027613d403984cb02220b7425a84bb097a12fc24f85d5095a12242248319085606bc0e480a5018e02540d88185006e116422e81a308b611a40a180f700be07b42fc8291051a0a2c114817b04ae044c154841e8287056c29a807309960d1c1398255028604cc1ad41b182b617b429a41af82b614d410185ec835b0f542a341ab8276093c2a58363033b0ea429d417385b60f9a0b0c033022206841558347092e126422f8487095a058428583550215003e00782f881cb039420f40d7870210c206ac3d5002d003e0308047001e018c0248172814718242a1400f801e037a044c07f00fa011c06b80d50112028a0ccc08301020e84307415b82b6151a0c5c28b05220eea0adc15b0802152a0c1c26d05ed056e0ad854a82d30d9c2d6415d847e0f7c2db835a82b70ca4119410983560f0a067c2d30bfd032e1b680c9829e0d7a058c403076a01a610983f680cf159c2fb856080af07ac101808100fa08ac1088521036206f409481310276058c28c404f85b60f9c25f842b0bda182a026c53b0752176a001c00304f9011600183428073000c2864031800601a2017c00300cd00b6001802c804b000c0174023800600c2010c0030711007e00185ca803b) (ReplayFast.packedGroup 6 0xd3417c850702c20df420d859702860f642aa84e10ab50026015800d0646005430d83f500a600c4004402b801a0c8c00a83b507e9005600684010b3d00461d38194801b00541e680150666003c01583a907ea102430c80a7001a00440168507011a0be4161806d07d60d7a036c083028e00de0238378805b001c135861f030a0672015c59f001b005419983fd0c260fe41d48053002a0ccc30983a907fa1774008800c802b00ac2d3802d006e00b401580110666005408d402d8b3a00ae199802b006200b40078071066216d403680dd00dd01c6016859e806f09ac1298106805b00ac2178253076617140a08333005606bc201809a805700dc19980110012025400786190752001c10a810101f203fc016838305860bec17c80cd05ea09a417e811d063603b401583d9019a0f7c2b980cd096a122c2ff859680570204015813b00e102561998011006e002400ac619002a0fbc05e4037866600440048053006e167a029c10101fe02542e24037866607d406f800f0196014c2e28245049e00da065c01106660fe400482510b9e03f42884009801206b2044c04706bd02061ef84b3071e019a003c61907520864003406f82ba0c6a035c3a1081a0fd2012c15102850036004800d00161152008c333001e022406583b5031e16e430983f5002200940b0837b06ca0fac0a3828107260b0c17c805101010046044833300d60ed4065819300220fd4037805307d20b0a044c0890b4e03d419983b101d2185a07ac59d01130ccc04483b101ea185c08183f4823b003c2be4103804a0f040b040898112167a07ac333036a0226199833d01120ec406580e987ea063c0ad40df801e0b2c06681650586091c029408980d601bc199800f01960ed40c9801100a617141618245049e0b2c01bc3d107be12ec2448036802300441b1823501110096035806f004a186204ac09505f5027e25d83e080db01b41358088812b0a5c11a8094801f040c007408b83be188a016c61707ea085420b40218b860972007c1b1002a022c20680e908160ccc0cb861901be080c1d483cf001e0c4408e830d00420acc1bc816f02c205fc0168007078a0f6c10c810101f20db40f082c3013e0b2c2d383df097e10ac2a785910ace17b42ad400f81d2186406f83a905ee0be40db826901fe0f04007800681170f5c0d883330c32037c07a8181060e05c42e682df0202022a0d8c3d30b3d06060d883a907ea18641e7811d061e06040da8417042a001a0d8c619075216d417c81b101fe001a0dbc2f703560be407f8024836b0ed406583f50426105a0d8c3cf076a032c1fa821307a6105a081c33305c1014e0818271012a014c040409b8766026a0d7c3370bb903261d680c8833b0eac0ce407f85360a7c1ae403780fe15ea012c057006e04941af4023804a008c1b0407f8b1e166c03f8594835b0034005802c80ff01fc2b8405786c2015c1ae41ab85320a5c1ae41a786be0a741b041a389ca141429b8432805b008c01682c8830702ec022409585f6025417c4149816a05220a3c0830345026604c8301057500561d48147002a177c1fa833b006e0d8c003818f06f6058414080f681d30cdc07441078666041a06fc0df0305027e171809e80bf0c7c02f418d88260632073c07700f208a204dc0e707f5017e17382c30136101c02f41a385120e4a0cfc23f0ae905e60b0821c821b05e4086810385ee040c17d41898426085408d40e780da039a0b6c275031104361a685d280630a74086400f801e05b4018418184d606020cec26b09610576134815c8333069c116408b81160afa0c2c28905ed03a6135818501d216d20cbc3ff07360fd20c2c0210309065610b83f6828f0ccc1fa413f828e04fa0c6c39103f60fc201ac03504b9062e03b8079044d062613c8356830f091c01140e981d20bea08dc00902350616135839d06ed020e02a8082819b061c1678184805700ac06641638046058a0c3c56b05ae15e20c2c2d30add05b600480dd02da0072066c1e10199038e2f380e30a7105b61d8816d06f105e618f82f6801f003c1bc417185be174a07ac0f504860a1c17b416586660b0206fc01104da0bec07480ff01bd058e01682c681cf01bc10d408b8116039a0b0c197031e0de20afc3e10b51039e07380de82bb0a241bb412f801604ba051c1370145056e1f6837882870d9c1af4033867600ca0a0c1c106c504fe0d2816280e30e84038413986ce0d82097c009001a115a094c3ad07560112019c339006501f60e6807c81d70c94075412783f207dc00e400f82e2002a001c00f0005002e007800a8013003c004400d801e0032010c00f0041007e007801e824b003c2dd401d801e0072009c00f0025047e0eb8602823b003c188830d0039046e007800d0851043e007810f06760ce4004410f801e0cec19c800b054a118a086c299020f0bec2e282f7020703a404040f7852e08d413740eb801e09a400e830b01b60be2072c3730b8102e605c81c881a304e409340cb876a0fea040c0fd010102f608180bc817f0b4c11f8256817b03fc17c40b786e60a4a057c253058101861938060813f027c05780d0815302dc01740a7874216e2051c14b02c9026e17382c0812b09fc138408d8202086a044c2fb05ee03a406f408380a20c6a040c08d01bd017e00783f900be0fd203fc23f059a1792022c00f0012))) (q (q (ReplayFast.packedGroup 6 0x1642c482db0021000e000822103da019425a85d5036603842c5821f0b1a08142af806f00be16041038209040617e425e831909761224256800d000615b401383d10089009e2c5821f00021634102855f00de017c2c081110023018c2a6400380b2162426f810b055605f41de839507f60c743088279007200fc01d80410926128c1478305017e0e12000c065096a17542fc858b03da06cc25f842b09660e3c0a2849f001a030c112822309c2154c0cd84fb020a03840f684df0256004409081e901de021c06c844d089e112c000803f000608e41ab4011811e137c2338465084200ec0018357048208e411e8577000215b40428091018a15342af82f100b500362c68587001a00441948580801b161c0f680670056157c1028065096a12cc25f800d0baa0e3c21585f9036617dc06280c3044604d40ac80850182009a015c02b0b15019e02c858907c212fc215858b03c600ac2af401180b216241f081ed076e12d425984bf0baa0e3c21585f90366162c2f8858d0022157c10285f7018a030c11185ed02b204d40428027804e044c21b844680230ffc0088051005707d41d2802a80cb01641f08588804300841a3400b87fe0e1c1cd800a801b12fc21584b3071e082c006822480c30f2c02ec5ab000e162a02dc1d70c3901661e5858a80a7100c05885df021e06241fc404d803e019a015c21700a5000e001802a808f000c27c404380060bfa010c0210321000601080008083000c010843c807f000c055403b800610e201cc003086100ce1b98038804b0c9c195803080430084287402386e6093c17680808043001c280400b87ee0fd40b080508007000c04585408007002c29e83e109660e3c010813b0006147c01185f70a45008e010813b0006147c0de8549040610342e8400b87c212cc1c7800b072a152401080830a2e053c09d80030a3e1184010803307f5008601d80230a4e020c28b807500f614ac169802107be14dc25d8139091216fa011c08301ca145a005c3e10b8e09da001c0030a36002c2918023004a144c16a852b00770f4c2a24025804a05dc29740258016020c28b853300760b2c16d82d70a26149c0eb80248077002c29180030a36008e04683de8017020c28b81d10c2a08442a440038106145c02e805b00b2010c01f80410006008c01d85230016149c1ec81a30042019201dc00300460f9c03c8077097e10ac01d82268047144c00180830a2e01d403b8023097a11242f480c68047008c29981730a25008e289800300ba016c02c8043007e0104023852b0046068c010852705ca013405d806100f9008603a807b047e00841ef40238106145c0e68022809b020c2ec8516808f144c16f804d008e01f600180830a2e01d403b803100fa0534101807f091e148c052818b0902031a001c0030a260b5403240038106145c0e68003011214ca01dc2030075023625f842b03da039a045c3cb0a890226167806481071514300808307961502041c35307aa146c0f38427013d01961ed852a809f02ec094402d8b260b3c2bf402986da0422002c5ab07aa164c2ae80170a1215a40f685a90c1a05ac25a85510baa06cc04984fd0ad216a430684bf085612d42ea81f10bf212cc1c7849f059e055c0f685a50a9213c42878065025600142d0804f05fa0bfc2c6845906ae0df4041802d03ae00a2016c4bf085612cc1c781570ad21854014c563005a04d40144083817a05e2001c14900050136195804c80a30ce40284081858a0b04059804880ff08341078030808f0c9c16f80ae801f0e640ba800f008d00660b682410a71000e00c813d029a000a032c38102660d62031c1d705da009202fc40100be018c03283f8805b06ec016407385ae1782038c2d5012e179a02fc0630432017a01cc0c900620eac01c406f8b0a001c2d0406d82960392033c41507e10196196832f0061015e1ce839f006101561d5862080a30cec018404980fe015a01bc36d073216ac1c3837902ea00dc02a8046806f0db42d5838707320de41bb81750356012401b801d03520f141c1827a809301440234037806e10442d5403787320db41af804903520e642d58387006d01261b6839907860a141e482af009200c4033838b07320dec03284fe80cf0db41cc83c307160222032c0eb01ed00ee0e781ee804b00ec27780b5023e03ec0394023804a008c0a88169024a04040e3405f80620cb40324053843200c2022c565025a154a018c12f000e1322017c2e5096d008e0b4825102a20d9c0d380250172008c0a980d1030500b631481bc80570dfc06b400b85da00ac0ef803b01a6022c04e8115005a00bc00582c7048e058a017c02d005611b2016c03b016e00ac04581150076077c069809d0016061c01582c4801704dc09f800a80570bb40ef803b06e600ac0168045049a099414a85da805b0dcc0ef803b01460bb40568101022a00bc30e8249014209941318283024e066400e402b829e06940b34015879616aa006c0f301e206fa004c57f033e1662003c00d00be00240068323095e001c00684010b4d001e00683230012001c257400f8716130c1e140078012001c135800d06460432003c00d00120c8c0078619042e001a007c00d081610042d18009001a0c8c091861904060ea4200840f001e15842b3857d0ae6045c25a84b3097e127c1c7842b00ce031409d80a50ba6) (ReplayFast.packedGroup 4 0x16642ab85690afe15742ba84a90b62045a00cc0150ad20064037802f0036009401f402f803201bc1f084b3071e158c06285f7014a04ec01782d1004b0eb4012403f8036013c017401b849e05540128122803300541e883d30b3215fc2d28575022e12d4245849f05a60cfc00c823f019e106c02580e306060e0400d803e803b004c00e400180860104000403f807e124a00ec377006e0072022c41500820fc201dc03b008a000202dc03700030bdc000405985f2000202ac0db0001014e189800080a30cd40004047864a0002022c3210001010e18f800080830c24000403b84d6000201cc26d000100de13480008017002c01b403585f60002018c06100a500160308004805701840af400b80160172008c0310021001e0038000802b00542d440038132131c20d823f0096033c0be80710262010c023842d055600d2000c0030ab200042c5802b0b1a00c6058805080571634008c40301620042013c15100aa01fc2fa4021881a01ac02883a700d100461fc82150bba00c2000c0010ac9003620a83f1069e0464009400387aa162a000c21f00021634102855f00ca12d42c582070412080c02c85890baa17e40f681b3097e10ac25e8319001a137c037805f0b02000c114817b0342154c30c831d00e60084008856c80430d1401040118b02)) (q (ReplayFast.packedGroup 3 0x8400240098006001400480110b410026002841307320e1c0144003800a004400a800180020044002400187aa0f442d080010006003400b40038b42000400b80010b3200241e9802d0afe157401584bb091212d4245849f0b2613c400180230ae9002600080170aa215741e9800900160dcc1278051009100262bf800900e100360138004801701b41a08033007a02a401c80348003168400280410002010c005803702460ad400f800c8017010401d4007800a011c00c8059009a01540094005800e1684002800f0016035200cc05300b50016002800f802a006403783d5070e10441e983990a060de41e8800f06da) (ReplayFast.packedGroup 1 0x5d00060004002806e80030f54000800d000d0006000800b000f002400b4005800a0e1c0208045031a001c0fe80570039003601880048017))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 5 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h52 h61 h64 h107 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u62 := (R u61 (R u57 (R u29 Z3112 29) 57) 61)
  have u63 := (R u61 (R u57 (R u29 Z3118 29) 57) 61)
  have u53 := (R u61 (R u57 (R u29 Z3123 29) 57) 61)
  have u45 := (R u61 (R u57 (R u29 Z3124 29) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1531 u93 93),Z3293,(R (R u1 Z18 1) u5 5)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u70 Z1941 70),Z3618,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z729 71),Z2342,(R Z3961 u45 45),(R u71 Z729 71)⟩,⟨(R u70 Z1093 70),Z2766,(R Z4132 u45 45),(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1595,Z3321,(R u70 (R u65 Z67 65) 70)⟩,⟨Z459,Z2011,Z3780,Z459⟩,⟨(R u1 Z798 1),Z2410,Z3986,(R u1 Z798 1)⟩,⟨Z1181,(R u115 Z2837 115),(R (R Z4161 u53 53) u63 63),Z1181⟩⟩,⟨⟨(R u6 Z256 6),Z1710,Z3388,(R u6 Z256 6)⟩,⟨Z528,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3866,Z528⟩,⟨Z903,Z2450,Z4009,Z903⟩,⟨Z1365,Z2896,Z1365,Z1365⟩⟩,⟨⟨(R u71 Z301 71),Z1848,Z3512,(R u71 Z301 71)⟩,⟨(R u6 Z644 6),(R u107 Z2251 107),(R Z3922 u45 45),(R u6 Z644 6)⟩,⟨(R (R Z977 u28 28) u52 52),(R (R u115 (R Z2644 u113 113) 115) u123 123),(R Z4075 u62 62),(R (R Z977 u28 28) u52 52)⟩,⟨Z1423,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u29 Z1537 29),Z3297,(R u65 Z25 65)⟩,⟨(R u65 Z396 65),(R u70 Z1951 70),Z3656,(R u65 Z396 65)⟩,⟨Z749,Z2358,Z3972,Z749⟩,⟨(R u71 Z1142 71),Z2782,(R Z4137 u45 45),(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1613 u28 28) u64 64),Z3337,(R u7 (R u1 Z100 1) 7)⟩,⟨Z480,Z2025,Z3823,Z480⟩,⟨Z845,(R u107 Z2414 107),Z3992,Z845⟩,⟨Z1202,(R u115 Z2843 115),(R Z4166 u63 63),Z1202⟩⟩,⟨⟨(R u70 Z272 70),(R u115 Z1775 115),Z3437,(R u70 Z272 70)⟩,⟨(R Z553 u28 28),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3898,(R Z553 u28 28)⟩,⟨Z926,(R Z2461 u64 64),(R Z4013 u63 63),Z926⟩,⟨(R (R Z1374 u89 89) u123 123),Z2910,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z309 71),Z1886,Z3545,(R u71 Z309 71)⟩,⟨(R u70 Z668 70),(R u107 Z2256 107),(R Z3930 u53 53),(R u70 Z668 70)⟩,⟨Z1003,(R u115 Z2678 115),(R Z4101 u63 63),Z1003⟩,⟨(R u29 (R Z1449 u25 25) 29),(R u122 Z3090 122),(R u29 (R Z1449 u25 25) 29),(R u29 (R Z1449 u25 25) 29)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1567,Z3304,(R u65 Z32 65)⟩,⟨Z424,(R u7 Z1978 7),Z3715,Z424⟩,⟨Z758,Z2362,(R Z3978 u63 63),Z758⟩,⟨(R u71 Z1152 71),Z2794,(R Z4145 u62 62),(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1639,Z3372,(R u71 (R u65 Z127 65) 71)⟩,⟨Z506,Z2054,Z3854,Z506⟩,⟨Z860,(R u107 Z2419 107),(R Z3998 u45 45),Z860⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z2847,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z1291 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u70 Z277 70),(R u115 (R u107 Z1786 107) 115),Z3472,(R u70 Z277 70)⟩,⟨Z576,Z2236,Z3904,Z576⟩,⟨(R u115 Z933 115),Z2486,(R Z4031 u63 63),(R u115 Z933 115)⟩,⟨Z1406,(R u122 (R u121 Z2977 121) 122),Z1406,Z1406⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1901 u69 69),Z3569,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z691 7),Z2264,(R Z3937 u63 63),(R u7 Z691 7)⟩,⟨Z1043,(R u115 Z2682 115),(R Z4108 u53 53),Z1043⟩,⟨(R u29 Z1487 29),(R Z3208 u125 125),(R u29 Z1487 29),(R u29 Z1487 29)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1579,Z3317,(R u6 (R u1 Z40 1) 6)⟩,⟨Z440,(R u71 Z2000 71),Z3761,Z440⟩,⟨Z781,Z2379,Z3982,Z781⟩,⟨Z1163,(R u115 Z2833 115),(R Z4152 u63 63),Z1163⟩⟩,⟨⟨Z164,Z1699,Z3378,Z164⟩,⟨(R u107 Z516 107),(R (R Z2138 u41 41) u58 58),Z3861,(R u107 Z516 107)⟩,⟨Z875,(R u107 Z2425 107),Z4002,Z875⟩,⟨(R Z1316 u89 89),Z2875,(R Z1316 u89 89),(R Z1316 u89 89)⟩⟩,⟨⟨(R u7 Z285 7),(R Z1823 u52 52),Z3500,(R u7 Z285 7)⟩,⟨(R (R Z602 u5 5) u45 45),Z2241,Z3914,(R (R Z602 u5 5) u45 45)⟩,⟨Z952,(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z4054 u45 45),Z952⟩,⟨Z1410,(R u122 (R u121 Z2981 121) 122),Z1410,Z1410⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u6 Z1925 6),Z3591,(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z720 71),(R (R Z2325 u105 105) u125 125),Z3948,(R u71 Z720 71)⟩,⟨(R u6 Z1071 6),(R (R Z2748 u113 113) u125 125),Z4115,(R u6 Z1071 6)⟩,⟨Z1519,(R (R Z3260 u123 123) u125 125),Z1519,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1534,Z3294,(R u65 Z21 65)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u70 Z1944 70),Z3619,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z732 71),(R (R Z2353 u45 45) u62 62),(R Z3962 u45 45),(R u71 Z732 71)⟩,⟨(R u7 Z1116 7),(R (R Z2777 u53 53) u62 62),(R Z4133 u45 45),(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1609 u28 28) u64 64),Z3331,(R u70 (R u65 Z68 65) 70)⟩,⟨Z472,Z2016,Z3816,Z472⟩,⟨(R (R Z814 u25 25) u49 49),Z2411,Z3989,(R (R Z814 u25 25) u49 49)⟩,⟨Z1186,(R u115 Z2839 115),(R Z4163 u62 62),Z1186⟩⟩,⟨⟨(R u6 Z257 6),Z1742,Z3412,(R u6 Z257 6)⟩,⟨Z534,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3868,Z534⟩,⟨(R Z921 u51 51),(R Z2456 u64 64),Z4010,(R Z921 u51 51)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2907,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z302 71),Z1849,Z3517,(R u71 Z302 71)⟩,⟨(R u6 Z651 6),(R u107 Z2253 107),Z3924,(R u6 Z651 6)⟩,⟨Z998,(R (R u115 (R Z2646 u113 113) 115) u123 123),(R Z4076 u63 63),Z998⟩,⟨Z1424,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1540,Z3298,(R u65 Z26 65)⟩,⟨(R u65 Z399 65),(R u7 Z1967 7),Z3708,(R u65 Z399 65)⟩,⟨Z751,Z2359,Z3974,Z751⟩,⟨(R u71 Z1144 71),Z2783,(R (R Z4138 u45 45) u62 62),(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1614,Z3339,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z496 u43 43),Z2028,Z3828,(R Z496 u43 43)⟩,⟨Z854,(R u107 Z2415 107),Z3993,Z854⟩,⟨Z1207,(R u115 Z2844 115),(R (R Z4167 u62 62) u63 63),Z1207⟩⟩,⟨⟨(R u70 Z273 70),(R u107 Z1777 107),Z3441,(R u70 Z273 70)⟩,⟨Z559,Z2223,Z3900,Z559⟩,⟨(R u115 Z928 115),Z2470,(R Z4014 u63 63),(R u115 Z928 115)⟩,⟨Z1402,(R u122 (R u121 Z2973 121) 122),Z1402,Z1402⟩⟩,⟨⟨(R u71 Z311 71),Z1892,Z3548,(R u71 Z311 71)⟩,⟨(R u70 Z670 70),(R u107 Z2257 107),Z3932,(R u70 Z670 70)⟩,⟨(R (R Z1027 u5 5) u53 53),(R u115 Z2679 115),Z4102,(R (R Z1027 u5 5) u53 53)⟩,⟨Z1481,Z3095,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1569,Z3305,(R (R u65 Z34 65) u69 69)⟩,⟨Z431,(R u71 Z1993 71),Z3746,Z431⟩,⟨Z760,Z2363,Z3979,Z760⟩,⟨(R u71 Z1153 71),Z2805,(R Z4146 u63 63),(R u71 Z1153 71)⟩⟩,⟨⟨Z161,(R u65 Z1673 65),Z3373,Z161⟩,⟨(R u107 Z507 107),Z2059,Z3858,(R u107 Z507 107)⟩,⟨Z863,(R u107 Z2420 107),Z3999,Z863⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),(R u115 Z2849 115),(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z1292 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u70 Z278 70),(R u115 (R u107 Z1789 107) 115),Z3477,(R u70 Z278 70)⟩,⟨Z577,Z2237,Z3906,Z577⟩,⟨(R u115 Z939 115),Z2541,(R Z4039 u45 45),(R u115 Z939 115)⟩,⟨Z1407,(R u122 (R u121 Z2978 121) 122),Z1407,Z1407⟩⟩,⟨⟨Z315,(R u6 Z1920 6),Z3570,Z315⟩,⟨(R u7 Z694 7),Z2266,(R Z3938 u63 63),(R u7 Z694 7)⟩,⟨(R (R Z1051 u69 69) u93 93),(R u115 Z2683 115),(R Z4111 u62 62),(R (R Z1051 u69 69) u93 93)⟩,⟨Z1492,Z3246,Z1492,Z1492⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1581 u93 93),Z3318,(R u6 (R u1 Z41 1) 6)⟩,⟨Z443,(R u71 Z2002 71),Z3762,Z443⟩,⟨Z789,Z2381,Z3983,Z789⟩,⟨Z1172,Z2834,(R Z4158 u53 53),Z1172⟩⟩,⟨⟨Z187,Z1701,Z3380,Z187⟩,⟨(R u107 Z519 107),(R (R Z2140 u41 41) u58 58),Z3862,(R u107 Z519 107)⟩,⟨Z898,(R u107 Z2427 107),(R Z4006 u53 53),Z898⟩,⟨Z1322,(R (R Z2880 u52 52) u64 64),Z1322,Z1322⟩⟩,⟨⟨(R u7 Z286 7),(R Z1824 u52 52),Z3501,(R u7 Z286 7)⟩,⟨Z610,Z2242,Z3916,Z610⟩,⟨Z957,(R (R (R Z2565 u49 49) u52 52) u58 58),(R Z4061 u62 62),Z957⟩,⟨Z1411,(R u122 (R u121 Z2982 121) 122),Z1411,Z1411⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u70 Z1935 70),Z3613,(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z721 71),(R (R Z2328 u105 105) u125 125),Z3954,(R u71 Z721 71)⟩,⟨(R u6 Z1074 6),(R (R Z2752 u113 113) u125 125),(R Z4118 u53 53),(R u6 Z1074 6)⟩,⟨Z1522,(R (R Z3263 u123 123) u125 125),Z1522,Z1522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u29 Z1535 29),Z3295,(R u65 Z22 65)⟩,⟨(R u1 Z370 1),(R u70 Z1947 70),Z3620,(R u1 Z370 1)⟩,⟨Z739,(R (R Z2354 u45 45) u62 62),Z3965,Z739⟩,⟨(R u7 Z1127 7),(R (R Z2778 u53 53) u62 62),(R (R Z4135 u45 45) u53 53),(R u7 Z1127 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1610 u28 28) u64 64),Z3333,(R u7 (R u1 Z89 1) 7)⟩,⟨Z474,Z2019,Z3817,Z474⟩,⟨(R u65 Z830 65),Z2412,Z3990,(R u65 Z830 65)⟩,⟨Z1194,Z2840,(R Z4164 u63 63),Z1194⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1746,Z3424,(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z550 u28 28),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3875,(R Z550 u28 28)⟩,⟨(R Z923 u51 51),(R Z2458 u64 64),(R Z4011 u62 62),(R Z923 u51 51)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2908,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z303 71),Z1850,Z3521,(R u71 Z303 71)⟩,⟨(R u6 Z653 6),(R u107 Z2254 107),Z3925,(R u6 Z653 6)⟩,⟨Z1001,(R u115 Z2675 115),(R Z4093 u45 45),Z1001⟩,⟨Z1427,(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1565,Z3299,(R u65 Z27 65)⟩,⟨(R u65 Z405 65),(R u7 Z1976 7),Z3712,(R u65 Z405 65)⟩,⟨Z752,Z2360,(R Z3976 u62 62),Z752⟩,⟨(R u71 Z1148 71),Z2787,(R (R Z4139 u45 45) u63 63),(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1634,Z3352,(R u71 (R u65 Z125 65) 71)⟩,⟨Z501,Z2043,Z3829,Z501⟩,⟨Z856,Z2416,Z3994,Z856⟩,⟨Z1213,(R u115 Z2845 115),Z1213,Z1213⟩⟩,⟨⟨(R u70 Z274 70),(R u115 Z1778 115),Z3445,(R u70 Z274 70)⟩,⟨Z574,Z2234,Z3901,Z574⟩,⟨Z929,Z2473,(R Z4023 u45 45),Z929⟩,⟨Z1403,(R u122 (R u121 Z2974 121) 122),Z1403,Z1403⟩⟩,⟨⟨(R u71 Z312 71),Z1895,Z3564,(R u71 Z312 71)⟩,⟨(R u70 Z677 70),(R u107 Z2258 107),Z3934,(R u70 Z677 70)⟩,⟨Z1034,(R u115 Z2680 115),(R Z4104 u45 45),Z1034⟩,⟨(R u29 Z1482 29),(R u122 Z3195 122),(R u29 Z1482 29),(R u29 Z1482 29)⟩⟩⟩,⟨⟨⟨Z35,Z1570,Z3306,Z35⟩,⟨Z433,(R u71 Z1994 71),Z3756,Z433⟩,⟨Z771,Z2367,Z3980,Z771⟩,⟨(R u71 Z1155 71),Z2806,(R Z4148 u53 53),(R u71 Z1155 71)⟩⟩,⟨⟨Z162,(R u65 Z1679 65),Z3375,Z162⟩,⟨(R u107 Z510 107),Z2060,Z3859,(R u107 Z510 107)⟩,⟨Z868,(R u107 Z2421 107),Z4000,Z868⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),(R u115 Z2850 115),(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R (R Z1293 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u70 Z279 70),Z1812,Z3489,(R u70 Z279 70)⟩,⟨Z578,Z2239,Z3908,Z578⟩,⟨(R u115 Z942 115),Z2560,(R Z4046 u62 62),(R u115 Z942 115)⟩,⟨Z1408,(R u122 (R u121 Z2979 121) 122),Z1408,Z1408⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u6 Z1923 6),Z3572,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z695 7),Z2275,Z3940,(R u7 Z695 7)⟩,⟨(R u6 Z1063 6),Z2699,(R Z4112 u63 63),(R u6 Z1063 6)⟩,⟨Z1493,(R (R Z3258 u123 123) u125 125),Z1493,Z1493⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1584 u93 93),Z3319,(R u70 (R u65 Z62 65) 70)⟩,⟨Z450,(R u71 Z2003 71),Z3763,Z450⟩,⟨Z790,Z2382,Z3984,Z790⟩,⟨Z1174,Z2835,(R Z4159 u53 53),Z1174⟩⟩,⟨⟨Z190,Z1705,Z3382,Z190⟩,⟨Z521,(R (R Z2141 u41 41) u58 58),Z3863,Z521⟩,⟨Z899,Z2432,Z4007,Z899⟩,⟨(R (R (R Z1344 u25 25) u28 28) u59 59),(R (R Z2884 u52 52) u64 64),(R (R (R Z1344 u25 25) u28 28) u59 59),(R (R (R Z1344 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u7 Z287 7),(R Z1825 u52 52),Z3505,(R u7 Z287 7)⟩,⟨Z613,Z2243,Z3918,Z613⟩,⟨(R (R Z973 u28 28) u52 52),(R (R u115 (R Z2641 u113 113) 115) u123 123),(R Z4062 u63 63),(R (R Z973 u28 28) u52 52)⟩,⟨Z1415,Z3052,Z1415,Z1415⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u70 Z1938 70),Z3615,(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z723 71),Z2329,Z3956,(R u71 Z723 71)⟩,⟨(R u6 Z1076 6),Z2753,(R Z4121 u62 62),(R u6 Z1076 6)⟩,⟨Z1523,Z3291,Z1523,Z1523⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u29 Z1536 29),Z3296,(R u65 Z23 65)⟩,⟨(R u1 Z373 1),(R u70 Z1949 70),Z3654,(R u1 Z373 1)⟩,⟨Z746,Z2356,(R Z3970 u53 53),Z746⟩,⟨(R u7 Z1129 7),Z2781,(R Z4136 u45 45),(R u7 Z1129 7)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1612 u28 28) u64 64),Z3335,(R u7 (R u1 Z99 1) 7)⟩,⟨Z477,Z2022,Z3820,Z477⟩,⟨(R (R Z840 u89 89) u113 113),(R u107 Z2413 107),Z3991,(R (R Z840 u89 89) u113 113)⟩,⟨Z1200,Z2841,(R Z4165 u62 62),Z1200⟩⟩,⟨⟨(R u70 Z271 70),(R u107 Z1774 107),Z3427,(R u70 Z271 70)⟩,⟨(R Z552 u28 28),(R (R u107 Z2221 107) u123 123),Z3881,(R Z552 u28 28)⟩,⟨Z925,(R Z2460 u64 64),(R Z4012 u62 62),Z925⟩,⟨(R (R Z1372 u89 89) u123 123),Z2909,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z308 71),Z1851,Z3524,(R u71 Z308 71)⟩,⟨(R u70 Z664 70),(R u107 Z2255 107),Z3926,(R u70 Z664 70)⟩,⟨Z1002,(R u115 Z2677 115),(R Z4100 u62 62),Z1002⟩,⟨(R u61 (R u29 Z1437 29) 61),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),(R u61 (R u29 Z1437 29) 61),(R u61 (R u29 Z1437 29) 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1566,Z3300,(R u65 Z31 65)⟩,⟨Z421,(R u7 Z1977 7),Z3713,Z421⟩,⟨Z755,Z2361,(R Z3977 u63 63),Z755⟩,⟨(R u71 Z1150 71),Z2788,(R Z4142 u53 53),(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1638,Z3353,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u107 Z504 107),Z2045,Z3830,(R u107 Z504 107)⟩,⟨Z858,Z2418,(R Z3997 u45 45),Z858⟩,⟨Z1269,Z2846,Z1269,Z1269⟩⟩,⟨⟨(R u70 Z275 70),(R u115 (R u107 Z1780 107) 115),Z3446,(R u70 Z275 70)⟩,⟨Z575,Z2235,Z3902,Z575⟩,⟨(R u115 Z931 115),Z2485,(R Z4030 u62 62),(R u115 Z931 115)⟩,⟨Z1404,(R u122 (R u121 Z2975 121) 122),Z1404,Z1404⟩⟩,⟨⟨(R u71 Z313 71),(R Z1900 u69 69),Z3568,(R u71 Z313 71)⟩,⟨(R u7 Z688 7),(R u107 Z2259 107),(R Z3936 u62 62),(R u7 Z688 7)⟩,⟨Z1037,(R u115 Z2681 115),Z4105,Z1037⟩,⟨(R u29 Z1486 29),(R u122 Z3196 122),(R u29 Z1486 29),(R u29 Z1486 29)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1578,Z3316,(R u6 (R u1 Z36 1) 6)⟩,⟨Z437,(R u71 Z1997 71),Z3760,Z437⟩,⟨Z772,Z2377,Z3981,Z772⟩,⟨(R u71 Z1156 71),(R (R (R Z2832 u51 51) u53 53) u63 63),(R Z4151 u62 62),(R u71 Z1156 71)⟩⟩,⟨⟨Z163,Z1696,Z3376,Z163⟩,⟨(R u107 Z513 107),Z2135,Z3860,(R u107 Z513 107)⟩,⟨Z873,Z2422,Z4001,Z873⟩,⟨(R (R Z1295 u28 28) u58 58),Z2859,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1820 u52 52),Z3498,(R u70 (R Z280 u69 69) 70)⟩,⟨Z579,Z2240,Z3910,Z579⟩,⟨Z951,(R (R (R Z2562 u49 49) u52 52) u58 58),(R Z4047 u63 63),Z951⟩,⟨Z1409,(R u122 (R u121 Z2980 121) 122),Z1409,Z1409⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u6 Z1924 6),Z3579,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z706 7),(R (R Z2323 u105 105) u125 125),Z3946,(R u7 Z706 7)⟩,⟨(R u6 Z1069 6),(R (R Z2747 u113 113) u125 125),(R Z4114 u45 45),(R u6 Z1069 6)⟩,⟨Z1518,(R (R Z3259 u123 123) u125 125),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1587,Z3320,(R u70 (R u65 Z66 65) 70)⟩,⟨Z451,(R u71 Z2004 71),Z3776,Z451⟩,⟨(R u1 Z795 1),(R u107 Z2409 107),Z3985,(R u1 Z795 1)⟩,⟨Z1178,Z2836,(R (R Z4160 u53 53) u62 62),Z1178⟩⟩,⟨⟨(R u6 Z255 6),Z1707,Z3384,(R u6 Z255 6)⟩,⟨Z527,(R Z2165 u105 105),Z3864,Z527⟩,⟨Z900,Z2435,Z4008,Z900⟩,⟨(R (R (R Z1345 u25 25) u28 28) u59 59),(R (R Z2885 u52 52) u64 64),(R (R (R Z1345 u25 25) u28 28) u59 59),(R (R (R Z1345 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1847,Z3510,(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z627 u69 69) u93 93),(R u107 Z2250 107),(R Z3921 u45 45),(R (R Z627 u69 69) u93 93)⟩,⟨(R (R Z975 u28 28) u52 52),(R (R u115 (R Z2642 u113 113) 115) u123 123),(R Z4068 u45 45),(R (R Z975 u28 28) u52 52)⟩,⟨Z1418,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z1418,Z1418⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u70 Z1940 70),Z3616,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z726 71),Z2340,Z3958,(R u71 Z726 71)⟩,⟨(R u70 Z1086 70),Z2765,(R Z4122 u63 63),(R u70 Z1086 70)⟩,⟨(R Z1528 u93 93),Z3292,(R Z1528 u93 93),(R Z1528 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2176902 ok2176902)
