import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2462924 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 8389533793) (lf 548869) (lf 548869)) (node (lf 11745452199) (lf 14227767313) (lf 11745452199) (lf 11745452199)) (lf 128106595131529) (lf 1892455)) (node (node (lf 1319057) (lf 3457325) (lf 1319057) (lf 1319057)) (node (lf 101717107974313) (lf 116560715481146) (lf 101717107974313) (lf 101717107974313)) (lf 14966972615) (lf 59930564976683)) (node (node (lf 1008894837821505680) (lf 3318163) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 139100905971885) (lf 138553901154406) (lf 139100905971885) (lf 139100905971885)) (lf 6510288969) (lf 69826438324271)) (node (node (lf 128104984289447) (lf 1187845) (lf 128104984289447) (lf 128104984289447)) (lf 13624729795) (lf 9298167940976408625308) (lf 1876181))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 106114751783085) (lf 16912449553) (lf 106114751783085) (lf 106114751783085)) (lf 120410416455883) (lf 1908841)) (node (node (lf 729121) (lf 3522875) (lf 729121) (lf 729121)) (node (lf 34638576115755) (lf 128655746220096) (lf 34638576115755) (lf 34638576115755)) (lf 132506252353741) (lf 130857655943338)) (node (node (lf 55528088969251) (lf 3506535) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372719) (lf 50033349713947) (lf 140203773485263)) (node (node (lf 58827831861283) (lf 14228168788) (lf 58827831861283) (lf 58827831861283)) (lf 117111747289283) (lf 140202833862815) (lf 136904835801273))) (node (node (node (lf 237573) (lf 3326221) (lf 237573) (lf 237573)) (node (lf 1378133375302656034) (lf 136350717116456) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 7315497035) (lf 66528037642313)) (node (node (lf 981886983818403986) (lf 3342663) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103366643761306) (lf 123159530176596) (lf 103366643761306) (lf 103366643761306)) (lf 51133264076869) (lf 110016824881924623227781164)) (node (node (lf 8412526040113757855876) (lf 3482023) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1581121) (lf 53332555817045) (lf 132507192107185)) (node (node (lf 3020251173) (lf 16912523388) (lf 3020251173) (lf 3020251173)) (lf 56630151028807) (lf 123709890896033) (lf 8389369917))) (node (node (node (lf 1302673) (lf 3277089) (lf 1302673) (lf 1302673)) (node (lf 12752191671) (lf 139650057355316) (lf 12752191671) (lf 12752191671)) (lf 15906611405) (lf 136904835899593)) (node (node (lf 14832607389) (lf 3424597) (lf 14832607389) (lf 14832607389)) (node (lf 68723570810909) (lf 125359358771296) (lf 68723570810909) (lf 68723570810909)) (lf 5973385289) (lf 9298240007368016167084)) (node (node (lf 8486285992611741450374) (lf 3219847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 869299194305118384) (lf 123709890977997) (lf 974931)) (node (node (lf 15906218149) (lf 16107233392) (lf 15906218149) (lf 15906218149)) (lf 40136939708425) (lf 7181459491) (lf 140203706269886)))) (node (node (node (node (lf 1597573) (lf 8121098305) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 15033171985) (lf 16040452263) (lf 16040452263)) (lf 8560226109437932765320) (lf 108203214782563847118798886)) (node (node (lf 10335977619) (lf 3309873) (lf 10335977619) (lf 10335977619)) (node (lf 136901614297257) (lf 126456320278586) (lf 136901614297257) (lf 136901614297257)) (lf 1712209) (lf 109411845445267746617638954)) (node (node (lf 2885984291) (lf 3490145) (lf 2885984291) (lf 2885984291)) (node (lf 9298023808193998979228) (lf 138554169589866) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 136904298930389) (lf 132507192090855)) (node (node (lf 101716705222793) (lf 11275378728) (lf 101716705222793) (lf 101716705222793)) (lf 55530236715075) (lf 69825498701915) (lf 8523817079))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 132504104607919) (lf 98967321215016) (lf 132504104607919) (lf 132504104607919)) (lf 129207314784459) (lf 57731273498665)) (node (node (lf 155035032059931) (lf 3162431) (lf 155035032059931) (lf 155035032059931)) (node (lf 94905178124558541550665770) (lf 139650862661696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8855446076609906966672) (lf 68726792478821)) (node (node (lf 55528894308389) (lf 3441003) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117023) (lf 104576584816600607743361050) (lf 9372026984762366017742)) (node (node (lf 129204361732267) (lf 15033475168) (lf 129204361732267) (lf 129204361732267)) (lf 125907840344261) (lf 1144037465621381278) (lf 8389615707))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 33538661834773) (lf 102266661453876) (lf 33538661834773) (lf 33538661834773)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 4093911069) (lf 3457353) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026797) (lf 131955623329876) (lf 35738222026797) (lf 35738222026797)) (lf 12544182333624451366932) (lf 132507057873069)) (node (node (lf 1324083581899038754) (lf 3473779) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 96716463925156082222497824) (lf 68725718605909) (lf 132507057856721)) (node (node (lf 4094009381) (lf 11275395112) (lf 4094009381) (lf 4094009381)) (lf 6912860231) (lf 1013431976714764448) (lf 16980353213))) (node (node (node (lf 1433735) (lf 3178789) (lf 1433735) (lf 1433735)) (node (lf 1515577) (lf 14228570196) (lf 1515577) (lf 1515577)) (lf 6376005711) (lf 136905372803241)) (node (node (lf 12819095707) (lf 3359063) (lf 12819095707) (lf 12819095707)) (node (lf 106115557187757) (lf 136354475212896) (lf 106115557187757) (lf 106115557187757)) (lf 8120967257) (lf 1957999)) (node (node (lf 31338833174565) (lf 3441021) (lf 31338833174565) (lf 31338833174565)) (lf 869298094524989600) (lf 139103053766869) (lf 1007667)) (node (node (lf 3288719399) (lf 11274616849) (lf 3288719399) (lf 3288719399)) (lf 99135754527527676485877768) (lf 59930430971973) (lf 8523849841)))) (node (node (node (node (lf 1335443) (lf 14167657960940944228416) (lf 1335443) (lf 1335443)) (node (lf 26941189365801) (lf 15435874321) (lf 26941189365801) (lf 26941189365801)) (lf 1663051) (lf 131407277777063)) (node (node (lf 5704687637) (lf 3391797) (lf 5704687637) (lf 5704687637)) (node (lf 136902151184553) (lf 138550948364346) (lf 136902151184553) (lf 136902151184553)) (lf 101553901283135817486237712) (lf 131407546245323)) (node (node (lf 3422904355) (lf 3424613) (lf 3422904355) (lf 3422904355)) (node (lf 69823350956079) (lf 139654083887216) (lf 69823350956079) (lf 69823350956079)) (lf 136354006204616) (lf 140203907735783)) (node (node (lf 8560081976655523119240) (lf 1491077) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 8523604059) (lf 1040503))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 132504104607913) (lf 109962437656616) (lf 132504104607913) (lf 132504104607913)) (lf 129207314768067) (lf 66527500754985)) (node (node (lf 102814874558611) (lf 3547567) (lf 102814874558611) (lf 102814874558611)) (node (lf 94905178124557991190806554) (lf 125357748158536) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 745555) (lf 68726792478765)) (node (node (lf 95119098552483) (lf 3309933) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 121510733373595) (lf 9372026984762097385646)) (node (node (lf 102816082649251) (lf 15436128358) (lf 102816082649251) (lf 102816082649251)) (lf 8412634141899923931268) (lf 106389051217826615441096736) (lf 8523833403))) (node (node (node (lf 1417373) (lf 3473689) (lf 1417373) (lf 1417373)) (node (lf 11363464596172608782372) (lf 119858847760436) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13758980293) (lf 132506789404873)) (node (node (lf 6241624093) (lf 3244363) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504349) (lf 123159932829786) (lf 33539064504349) (lf 33539064504349)) (lf 14564368581) (lf 139104127639757)) (node (node (lf 100617059377319) (lf 3375481) (lf 100617059377319) (lf 100617059377319)) (lf 106115691389105) (lf 53332555767885) (lf 1085498367919587536)) (node (node (lf 11879686315) (lf 12886007872) (lf 11879686315) (lf 11879686315)) (lf 127007486189767) (lf 6913040483) (lf 8523735135))) (node (node (node (lf 1695919) (lf 3375401) (lf 1695919) (lf 1695919)) (node (lf 3825639465) (lf 15436529766) (lf 3825639465) (lf 3825639465)) (lf 100949364644900102929465414) (lf 9150666052579048063144)) (node (node (lf 1318945) (lf 3490135) (lf 1318945) (lf 1318945)) (node (lf 103916399665309) (lf 128658162139236) (lf 103916399665309) (lf 103916399665309)) (lf 991321) (lf 62129856897103)) (node (node (lf 89464347826477860678582308) (lf 3383707) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5570601027) (lf 123709890928845) (lf 13651140118577370775602)) (node (node (lf 4228243499) (lf 1490961) (lf 4228243499) (lf 4228243499)) (lf 110514274869385) (lf 13134568226422340206628) (lf 8523817057)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 62126769446953) (lf 16107044881) (lf 62126769446953) (lf 62126769446953)) (lf 12175256455500821782594) (lf 130857454854310)) (node (node (lf 954862087519248516) (lf 3522869) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638710399019) (lf 119859653066816) (lf 34638710399019) (lf 34638710399019)) (lf 132505178595529) (lf 130857723322570)) (node (node (lf 11476983971) (lf 3359079) (lf 11476983971) (lf 11476983971)) (lf 106115691405495) (lf 51133398278171) (lf 140203907735727)) (node (node (lf 1400875) (lf 12885991488) (lf 1400875) (lf 1400875)) (lf 97926681079912863791333380) (lf 123710025195727) (lf 13872496543862660726840))) (node (node (node (lf 900799099506311300) (lf 3195149) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8855301943827497287824) (lf 125355600674856) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1679437) (lf 62129454227497)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 136352864600136) (lf 105015911211163) (lf 105015911211163)) (lf 48933972369477) (lf 68726792429645)) (node (node (lf 6641602578041397330052) (lf 3342703) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084410014100092207262) (lf 999920078253801626) (lf 7584210993)) (node (node (lf 837765199746654370) (lf 16107217008) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 123710025179297) (lf 2072701))) (node (node (node (lf 385041) (lf 3244315) (lf 385041) (lf 385041)) (node (lf 11363464596172608667668) (lf 128654940913716) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832771277) (lf 128108608430249)) (node (node (lf 14832345243) (lf 3211601) (lf 14832345243) (lf 14832345243)) (node (lf 35738221977645) (lf 131956025983066) (lf 35738221977645) (lf 35738221977645)) (lf 6376071239) (lf 132507057823917)) (node (node (lf 127005338427555) (lf 3473785) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171361) (lf 68725718556701) (lf 1085498367650955440)) (node (node (lf 11879686309) (lf 15033491552) (lf 11879686309) (lf 11879686309)) (lf 1035941177416278150) (lf 7181492323) (lf 140203773386943))) (node (node (node (lf 270353) (lf 3162411) (lf 270353) (lf 270353)) (node (lf 66524816023593) (lf 16912924796) (lf 66524816023593) (lf 66524816023593)) (lf 16040730831) (lf 1925227)) (node (node (lf 123705863954589) (lf 3490139) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138589) (lf 139653278580836) (lf 106115557138589) (lf 106115557138589)) (lf 66526426865737) (lf 69826438324327)) (node (node (lf 89464347826477860678565896) (lf 3309953) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644392003) (lf 139103322218653) (lf 2039989)) (node (node (lf 11879702699) (lf 12885426193) (lf 11879702699) (lf 11879702699)) (lf 119310502125705) (lf 15638241477) (lf 8523620417))))) (node (node (node (node (node (lf 141841429446660) (lf 8389533761) (lf 141841429446660) (lf 141841429446660)) (node (lf 12819226795) (lf 14228267092) (lf 12819226795) (lf 12819226795)) (lf 128107668971721) (lf 57731273482311)) (node (node (lf 1450129) (lf 3522863) (lf 1450129) (lf 1450129)) (node (lf 136901614297269) (lf 119859250413626) (lf 136901614297269) (lf 136901614297269)) (lf 16040714439) (lf 58830516477995)) (node (node (lf 1008911880453062800) (lf 3342687) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 139100905971869) (lf 139653412798566) (lf 139100905971869) (lf 139100905971869)) (lf 8120967257) (lf 69826438291535)) (node (node (lf 128105521160359) (lf 1089553) (lf 128105521160359) (lf 128105521160359)) (lf 111063963566275) (lf 1826911) (lf 1876149))) (node (node (node (lf 1122437) (lf 3326211) (lf 1122437) (lf 1122437)) (node (lf 132503030849709) (lf 16912621692) (lf 132503030849709) (lf 132503030849709)) (lf 129206509478091) (lf 62129454243941)) (node (node (lf 10330573028833030733832) (lf 3178813) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 34638576115739) (lf 131954281152576) (lf 34638576115739) (lf 34638576115739)) (lf 132506252353737) (lf 1941613)) (node (node (lf 55528894275619) (lf 3539303) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372703) (lf 104576584825608357357961290) (lf 140203773485231)) (node (node (lf 10994520702001000833058) (lf 14630469637) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840311491) (lf 140202699612367) (lf 136904768684216))) (node (node (node (lf 368645) (lf 3162383) (lf 368645) (lf 368645)) (node (lf 1482805) (lf 138549740404776) (lf 1482805) (lf 1482805)) (lf 5436448837) (lf 66528037642281)) (node (node (lf 1286173) (lf 3375433) (lf 1286173) (lf 1286173)) (node (lf 104466155389082) (lf 125358553464916) (lf 104466155389082) (lf 104466155389082)) (lf 51132995510293) (lf 132507057873125)) (node (node (lf 1368103) (lf 3359091) (lf 1368103) (lf 1368103)) (lf 4362592313) (lf 68725987057755) (lf 132507192074449)) (node (node (lf 4094009387) (lf 17046683653) (lf 4094009387) (lf 4094009387)) (lf 6912811079) (lf 123709622460577) (lf 14020088513050138345532))) (node (node (node (lf 1433745) (lf 3293473) (lf 1433745) (lf 1433745)) (node (lf 12349530278) (lf 12483739706) (lf 12349530278) (lf 12349530278)) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 10805829787) (lf 3473749) (lf 10805829787) (lf 10805829787)) (node (lf 95507501207548606221221916) (lf 126458870415456) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8120901717) (lf 8855504637150434525356)) (node (node (lf 8486322024707362447494) (lf 3375485) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 869299194305118368) (lf 139103322218715) (lf 974899)) (node (node (lf 15906349229) (lf 16644104312) (lf 15906349229) (lf 15906349229)) (lf 99135754527527676485877828) (lf 1876069) (lf 140203706269886)))) (node (node (node (node (lf 1204359) (lf 8120967233) (lf 1204359) (lf 1204359)) (node (lf 16040583343) (lf 15033573472) (lf 16040583343) (lf 16040583343)) (lf 8560262138234951729288) (lf 108203214755541699262988326)) (node (node (lf 1220629) (lf 3326257) (lf 1220629) (lf 1220629)) (node (lf 106115288703145) (lf 128655343566906) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412361) (lf 109412288176133265261412394)) (node (node (lf 3422855203) (lf 3514795) (lf 3422855203) (lf 3422855203)) (node (lf 1564735) (lf 139653681234026) (lf 1564735) (lf 1564735)) (lf 136904298930377) (lf 140203907735787)) (node (node (lf 128105521225897) (lf 12080021509) (lf 128105521225897) (lf 128105521225897)) (lf 46734412128323) (lf 6510338127) (lf 8121147495))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 106114751766697) (lf 12215189544) (lf 106114751766697) (lf 106114751766697)) (lf 120410416439491) (lf 66528037642343)) (node (node (lf 155037179543579) (lf 3277119) (lf 155037179543579) (lf 155037179543579)) (node (lf 94905178124558541550665754) (lf 116561655005256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 696403) (lf 59930565189709)) (node (node (lf 55528894341157) (lf 3457387) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309487) (lf 104576584825607806998102042) (lf 9372026984762366017710)) (node (node (lf 102815948431523) (lf 15301640197) (lf 102815948431523) (lf 102815948431523)) (lf 125908377215173) (lf 1144036915530023070) (lf 8389615675))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (node (lf 29140480991253) (lf 105565196386356) (lf 29140480991253) (lf 29140480991253)) (lf 7315497029) (lf 128108608659657)) (node (node (lf 6241394717) (lf 3490121) (lf 6241394717) (lf 6241394717)) (node (lf 35738222026781) (lf 136353669906516) (lf 35738222026781) (lf 35738222026781)) (lf 12544200348022960848916) (lf 139104127639781)) (node (node (lf 96218610196643) (lf 3506547) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421881) (lf 51133398294557) (lf 132507057856689)) (node (node (lf 7315234853) (lf 12080701492) (lf 7315234853) (lf 7315234853)) (lf 12027736546106405347394) (lf 1013431976714698912) (lf 139104127525053))) (node (node (node (lf 1695879) (lf 3227941) (lf 1695879) (lf 1695879)) (node (lf 35737953542185) (lf 14631223386) (lf 35737953542185) (lf 35737953542185)) (lf 5302214727) (lf 132506789159081)) (node (node (lf 14966579355) (lf 3408215) (lf 14966579355) (lf 14966579355)) (node (lf 106115557187741) (lf 138553498501216) (lf 106115557187741) (lf 106115557187741)) (lf 794713) (lf 62129856929895)) (node (node (lf 57727112241189) (lf 3473789) (lf 57727112241189) (lf 57727112241189)) (lf 1597507) (lf 121510733455517) (lf 811091)) (node (node (lf 4228259887) (lf 11275477032) (lf 4228259887) (lf 4228259887)) (lf 99135754527527676485861384) (lf 57731139018789) (lf 8523849825)))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 35737416622121) (lf 15436226662) (lf 35737416622121) (lf 35737416622121)) (lf 58829979623499) (lf 128108608413863)) (node (node (lf 46732801187861) (lf 3424565) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116994424628740264) (lf 139650460008506) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 101553901350691461298487312) (lf 131407546245291)) (node (node (lf 87650737709102135901454371) (lf 3457381) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216705583) (lf 138555109113976) (lf 69823216705583) (lf 69823216705583)) (lf 1794139) (lf 132507192058063)) (node (node (lf 8560118005452542083208) (lf 12482723845) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 69825364451407) (lf 974951))) (node (node (node (lf 4899282953) (lf 3178761) (lf 4899282953) (lf 4899282953)) (node (lf 7084346957107568115856) (lf 116559507521576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 981897982156300482) (lf 57731273269289)) (node (node (lf 120409073885339) (lf 3490115) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559979) (lf 126457259802696) (lf 105016045559979) (lf 105016045559979)) (lf 680003) (lf 68727060930661)) (node (node (lf 99517145063587) (lf 3342701) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 122610245001371) (lf 9372022478413690945710)) (node (node (lf 129204361715875) (lf 15704342533) (lf 129204361715875) (lf 129204361715875)) (lf 8412670170696942895236) (lf 123710025212121) (lf 8255266907))) (node (node (node (lf 1679517) (lf 3490073) (lf 1679517) (lf 1679517)) (node (lf 11363464596172608782356) (lf 123157382692916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738507) (lf 132506789404841)) (node (node (lf 10805813403) (lf 3342667) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860085) (lf 125358956118106) (lf 68723570860085) (lf 68723570860085)) (lf 14832804037) (lf 139104127639725)) (node (node (lf 127005338443943) (lf 3408249) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389089) (lf 68725987057749) (lf 1085498367919587504)) (node (node (lf 11611234469) (lf 13422878792) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 7181475939) (lf 8523735103))) (node (node (node (lf 927837191354318982) (lf 3408169) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 66524279119913) (lf 15704965226) (lf 66524279119913) (lf 66524279119913)) (lf 14027448523) (lf 8855486620552901755048)) (node (node (lf 4362346525) (lf 3359067) (lf 4362346525) (lf 4362346525)) (node (lf 139100906021037) (lf 131956697071716) (lf 139100906021037) (lf 139100906021037)) (lf 53332287332425) (lf 62129856897071)) (node (node (lf 89464347790445215167578120) (lf 3408255) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 6644342851) (lf 139103322218709) (lf 2072825)) (node (node (lf 7449468967) (lf 1491089) (lf 7449468967) (lf 7449468967)) (lf 119311039013063) (lf 13134550210374361710628) (lf 8523817025)))) (node (node (node (node (lf 73733) (lf 3227907) (lf 73733) (lf 73733)) (node (lf 91880723694654925561987088) (lf 16107315312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12175328513094859710530) (lf 1071984270166769830)) (node (node (lf 172041) (lf 3359035) (lf 172041) (lf 172041)) (node (lf 34638710399003) (lf 123158187999296) (lf 34638710399003) (lf 34638710399003)) (lf 132506252353743) (lf 130857723322538)) (node (node (lf 93469629776035) (lf 3408231) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405487) (lf 51133398212635) (lf 140203773485287)) (node (node (lf 58827026571307) (lf 13422362629) (lf 58827026571307) (lf 58827026571307)) (lf 112713432342723) (lf 140202833862875) (lf 16712016089))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 3959857203) (lf 126455112319016) (lf 3959857203) (lf 3959857203)) (lf 5436448843) (lf 66527500738633)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466222637226) (lf 138551887888456) (lf 104466222637226) (lf 104466222637226)) (lf 48933972369429) (lf 68726792429613)) (node (node (lf 8412490009117514285188) (lf 3408241) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371810785588751483038) (lf 120960977551514) (lf 111225344864161882050265136)) (node (node (lf 1053937981860438178) (lf 16643981317) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4899528771) (lf 123710025113761) (lf 8389615725))) (node (node (node (lf 647185) (lf 3277083) (lf 647185) (lf 647185)) (node (lf 846777897163456660) (lf 131953475846196) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906513101) (lf 136905372803301)) (node (node (lf 12684894365) (lf 3342673) (lf 12684894365) (lf 12684894365)) (node (lf 35738221977629) (lf 136354072559706) (lf 35738221977629) (lf 35738221977629)) (lf 12618104422856315781190) (lf 139104396091597)) (node (node (lf 127005875298467) (lf 3506553) (lf 127005875298467) (lf 127005875298467)) (lf 106115557105825) (lf 105181121531399715726917660) (lf 1085497268139327664)) (node (node (lf 12685025453) (lf 15301927012) (lf 12685025453) (lf 12685025453)) (lf 1035941177349128326) (lf 6913024067) (lf 17114710238))) (node (node (node (lf 401425) (lf 3195179) (lf 401425) (lf 401425)) (node (lf 8120705081) (lf 17047142526) (lf 8120705081) (lf 8120705081)) (lf 13893198023) (lf 61030211084363)) (node (node (lf 123708011454623) (lf 3539291) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472885) (lf 128658296356966) (lf 139101174472885) (lf 139101174472885)) (lf 5973385289) (lf 61030076833871)) (node (node (lf 97318121824421) (lf 1105925) (lf 97318121824421) (lf 97318121824421)) (lf 97322144410151951708749891) (lf 8265136760400524181660) (lf 2072805)) (node (node (lf 11879702695) (lf 12886089792) (lf 11879702695) (lf 11879702695)) (lf 128107132035269) (lf 128108474179749) (lf 8389599345))))) (node (node (node (node (node (lf 1204357) (lf 8389402689) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 14630469649) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769540) (lf 61029942616135)) (node (node (lf 1712273) (lf 3178801) (lf 1712273) (lf 1712273)) (node (lf 106115288719529) (lf 123157785346106) (lf 106115288719529) (lf 106115288719529)) (lf 16040845519) (lf 109412288176133265261609034)) (node (node (lf 1335331) (lf 3408225) (lf 1335331) (lf 1335331)) (node (lf 7084401006900703232156) (lf 131957099724906) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8120901705) (lf 69826438291503)) (node (node (lf 128104984289445) (lf 1187973) (lf 128104984289445) (lf 128104984289445)) (lf 1613893) (lf 6510338139) (lf 1745077))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 106114751783081) (lf 17046683665) (lf 106114751783081) (lf 106114751783081)) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 1269787) (lf 3195197) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 136352327729216) (lf 34638576050203) (lf 34638576050203)) (lf 8265082710607389065360) (lf 62129722712165)) (node (node (lf 29140078370853) (lf 3359083) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117047) (lf 104576584825608357357961242) (lf 140203773452495)) (node (node (lf 10994736874783114616866) (lf 14630821978) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377182403) (lf 140202699612319) (lf 8523849851))) (node (node (node (lf 630789) (lf 3211535) (lf 630789) (lf 630789)) (node (lf 31339638579237) (lf 139649252048936) (lf 31339638579237) (lf 31339638579237)) (lf 6241787981) (lf 66527500509225)) (node (node (lf 1946378261) (lf 3408201) (lf 1946378261) (lf 1946378261)) (node (lf 1548349) (lf 126458065109076) (lf 1548349) (lf 1548349)) (lf 12544200349672429731908) (lf 139104396091627)) (node (node (lf 56627600613411) (lf 3391859) (lf 56627600613411) (lf 56627600613411)) (lf 4362592289) (lf 53332555816989) (lf 132507192074417)) (node (node (lf 7315234859) (lf 17046741118) (lf 7315234859) (lf 7315234859)) (lf 5302181955) (lf 1013431976714764496) (lf 16980484317))) (node (node (node (lf 1695889) (lf 3359011) (lf 1695889) (lf 1695889)) (node (lf 104465954168998) (lf 12886392896) (lf 104465954168998) (lf 104465954168998)) (lf 1695823) (lf 128108474212521)) (node (node (lf 12819112095) (lf 3490133) (lf 12819112095) (lf 12819112095)) (node (lf 95509714830349899919622172) (lf 128657893703776) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 729173) (lf 9298226494919463764140)) (node (node (lf 8486322024707295297670) (lf 3391869) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 869299194305052832) (lf 123709890977949) (lf 1007715)) (node (node (lf 8707709976289488486564) (lf 16912539772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754491495030974873608) (lf 59930162520133) (lf 140203706269886)))) (node (node (node (node (lf 1335431) (lf 7584096321) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651750) (lf 15301640209) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443769480) (lf 108203214782563847118569510)) (node (node (lf 3557007381) (lf 3195187) (lf 3557007381) (lf 3557007381)) (node (lf 136902151184565) (lf 131953878499386) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192777) (lf 109412288167125515646877738)) (node (node (lf 2886000675) (lf 3375461) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244527) (lf 136355548954736) (lf 35738356244527) (lf 35738356244527)) (lf 123159866671304) (lf 132507192090831)) (node (node (lf 6789194545579406164104) (lf 12080685108) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 8523620447) (lf 991351))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 132503030833321) (lf 102265856147496) (lf 132503030833321) (lf 132503030833321)) (lf 129206509461699) (lf 62129454243913)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550600218) (lf 119860189937736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6107603027) (lf 59930565189677)) (node (node (lf 88253503491431971867082756) (lf 3506539) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911309471) (lf 122610379350219) (lf 8855513644349823500462)) (node (node (lf 129204227498147) (lf 15301910628) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 1843297) (lf 8523833451))) (node (node (node (lf 1417361) (lf 3326223) (lf 1417361) (lf 1417361)) (node (lf 31339638464533) (lf 109963242962996) (lf 31339638464533) (lf 31339638464533)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 4093878293) (lf 3162443) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311931) (lf 138552693194836) (lf 68723839311931) (lf 68723839311931)) (lf 12544200349672429617172) (lf 130307900350669)) (node (node (lf 100616656707747) (lf 3539315) (lf 100616656707747) (lf 100616656707747)) (lf 106115691421873) (lf 68725718605901) (lf 132507057660081)) (node (node (lf 7315365933) (lf 1491079) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 1013431976446263456) (lf 139104060407996))) (node (node (node (lf 1433759) (lf 3227943) (lf 1433759) (lf 1433759)) (node (lf 4362543157) (lf 15033876576) (lf 4362543157) (lf 4362543157)) (lf 7449731143) (lf 136904835670185)) (node (node (lf 14966841503) (lf 3424599) (lf 14966841503) (lf 14966841503)) (node (lf 139101174472891) (lf 139653010145376) (lf 139101174472891) (lf 139101174472891)) (lf 8120901705) (lf 69826572574827)) (node (node (lf 31338833174537) (lf 3506557) (lf 31338833174537) (lf 31338833174537)) (lf 4765294659) (lf 139103053766861) (lf 811059)) (node (node (lf 7449485359) (lf 12080021521) (lf 7449485359) (lf 7449485359)) (lf 114912455614661) (lf 59930162274341) (lf 8523849793)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 35737416605737) (lf 15704342545) (lf 35737416605737) (lf 35737416605737)) (lf 58829979639883) (lf 131407143297191)) (node (node (lf 810733704834072708) (lf 3473717) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1116998273120764072) (lf 109964048269376) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 114912858317001) (lf 130307900137643)) (node (node (lf 11208532131) (lf 3506533) (lf 11208532131) (lf 11208532131)) (node (lf 1432179870104240174) (lf 139654620758136) (lf 1432179870104240174) (lf 1432179870104240174)) (lf 52233044189259) (lf 132507192058031)) (node (node (lf 8560118009301034123400) (lf 12483338298) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 8523604047) (lf 2039929))) (node (node (node (lf 9740205152083120300036) (lf 3211529) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8855234388183685070992) (lf 119858042454056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1053955576194228418) (lf 66528037642341)) (node (node (lf 102815008776339) (lf 3178821) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559963) (lf 128656283091016) (lf 105016045559963) (lf 105016045559963)) (lf 6107586627) (lf 62129722662989)) (node (node (lf 99517413531813) (lf 3285391) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833775) (lf 122060556427466) (lf 1974385)) (node (node (lf 129205167055019) (lf 15704563818) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172895966150788) (lf 123710025212113) (lf 8255266875))) (node (node (node (lf 1679533) (lf 3522841) (lf 1679533) (lf 1679533)) (node (lf 11363446580124630417428) (lf 125356405981236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480331) (lf 136904835915977)) (node (node (lf 10537361557) (lf 3408207) (lf 10537361557) (lf 10537361557)) (node (lf 68723570860077) (lf 126458467762266) (lf 68723570860077) (lf 68723570860077)) (lf 121510330671253) (lf 139104396091621)) (node (node (lf 127005875314855) (lf 3424633) (lf 127005875314855) (lf 127005875314855)) (lf 106115691323553) (lf 53332555767837) (lf 8892402629997261095088)) (node (node (lf 12684992683) (lf 14228185172) (lf 12684992683) (lf 12684992683)) (lf 927851487757353094) (lf 6778806339) (lf 8523604031))) (node (node (node (lf 1187857) (lf 3457321) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 16107618416) (lf 8120639541) (lf 8120639541)) (lf 14027448519) (lf 9150634525732254580904)) (node (node (lf 6510092321) (lf 3391835) (lf 6510092321) (lf 6510092321)) (node (lf 139100906021021) (lf 136354743648356) (lf 139100906021021) (lf 139100906021021)) (lf 66526963769429) (lf 69826572574799)) (node (node (lf 89464347826474012186542088) (lf 3441023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033746499) (lf 123709890928797) (lf 2040037)) (node (node (lf 7449600047) (lf 12482723857) (lf 7449600047) (lf 7449600047)) (lf 114912455614601) (lf 13134568224772871192612) (lf 8523751521)))) (node (node (node (node (lf 172037) (lf 3260675) (lf 172037) (lf 172037)) (node (lf 91882494649641645491191824) (lf 16643981329) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12175328519692063703115) (lf 127558852591782)) (node (node (lf 466965) (lf 3391803) (lf 466965) (lf 466965)) (node (lf 33539064487963) (lf 125357211287616) (lf 33539064487963) (lf 33539064487963)) (lf 123709085556937) (lf 1071986469458493610)) (node (node (lf 1351717) (lf 3424615) (lf 1351717) (lf 1351717)) (lf 106115691405471) (lf 52232909905995) (lf 131407411994831)) (node (node (lf 58827831877675) (lf 13422862408) (lf 58827831877675) (lf 58827831877675)) (lf 117111478853827) (lf 123710025195679) (lf 16712016057))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 3557187619) (lf 128654135607336) (lf 3557187619) (lf 3557187619)) (lf 5167996997) (lf 66527500738601)) (node (node (lf 837756402579759250) (lf 3162439) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104466222637210) (lf 139651399532616) (lf 104466222637210) (lf 104466222637210)) (lf 51132995625029) (lf 110016382146554406048989228)) (node (node (lf 8412526037914533249156) (lf 3441009) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9371810785588483047582) (lf 122060489179290) (lf 132507192107241)) (node (node (lf 1053944579064422562) (lf 16644087928) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56629748359235) (lf 123709890961617) (lf 8389501021))) (node (node (node (lf 647215) (lf 3178785) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 136351522422836) (lf 105015777091751) (lf 105015777091751)) (lf 14832738501) (lf 132506789388489)) (node (node (lf 14832378013) (lf 3375445) (lf 14832378013) (lf 14832378013)) (node (lf 68723839311925) (lf 138553095848026) (lf 68723839311925) (lf 68723839311925)) (lf 1777753) (lf 139104396091565)) (node (node (lf 127005875364007) (lf 3539321) (lf 127005875364007) (lf 127005875364007)) (lf 106115288670369) (lf 105181121531399715324264476) (lf 1007735)) (node (node (lf 15906250925) (lf 15436144742) (lf 15906250925) (lf 15906250925)) (lf 1646665) (lf 6913024035) (lf 17114710206))) (node (node (node (lf 663569) (lf 3244331) (lf 663569) (lf 663569)) (node (lf 8120639529) (lf 105565599039546) (lf 8120639529) (lf 8120639529)) (lf 14966972619) (lf 61030211084331)) (node (node (lf 123708011454621) (lf 3195229) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472877) (lf 131956831289446) (lf 139101174472877) (lf 139101174472877)) (lf 8120901717) (lf 61030076833839)) (node (node (lf 128104447402149) (lf 1106053) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 9298167940976811278492) (lf 2072789)) (node (node (lf 12819243183) (lf 13422362641) (lf 12819243183) (lf 12819243183)) (lf 114912455598217) (lf 15369543845) (lf 8389599329))))) (node (node (node (node (node (lf 1335429) (lf 8121098337) (lf 1335429) (lf 1335429)) (node (lf 12819226791) (lf 14630920282) (lf 12819226791) (lf 12819226791)) (lf 7969930299079227113608) (lf 108203214782563847118798918)) (node (node (lf 10403094675) (lf 3244337) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 125356808634426) (lf 136902151184567) (lf 136902151184567)) (lf 8781650092566125297862) (lf 109412288176133265261609002)) (node (node (lf 2617548835) (lf 3440993) (lf 2617548835) (lf 2617548835)) (node (lf 9298010295745849426076) (lf 136355146301546) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 123709622493385) (lf 110621361578709332299202606)) (node (node (lf 128105521160357) (lf 11274616837) (lf 128105521160357) (lf 128105521160357)) (lf 46734143692867) (lf 53332690034767) (lf 1135043460841767092))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 132503030849705) (lf 17046839422) (lf 132503030849705) (lf 132503030849705)) (lf 129206375243971) (lf 57731273498697)) (node (node (lf 50031738724379) (lf 3277117) (lf 50031738724379) (lf 50031738724379)) (node (lf 32439015923739) (lf 138551351017536) (lf 32439015923739) (lf 32439015923739)) (lf 8855378520966094717072) (lf 68727060930667)) (node (node (lf 55528357437477) (lf 3391851) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117039) (lf 104576584825608357357895706) (lf 140203773452463)) (node (node (lf 102816082665643) (lf 15033171973) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 1008928926708908190) (lf 8389615723))) (node (node (node (lf 368669) (lf 3244303) (lf 368669) (lf 368669)) (node (lf 33538661834789) (lf 12215287860) (lf 33538661834789) (lf 33538661834789)) (lf 7315529805) (lf 132506789404901)) (node (node (lf 4093878299) (lf 3424585) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026805) (lf 128657088397396) (lf 35738222026805) (lf 35738222026805)) (lf 12544200349672429731860) (lf 132507057873101)) (node (node (lf 56628003282983) (lf 3424627) (lf 56628003282983) (lf 56628003282983)) (lf 4362575905) (lf 51133398294605) (lf 132507191877809)) (node (node (lf 7315267629) (lf 1187975) (lf 7315267629) (lf 7315267629)) (lf 6912794691) (lf 8302034753247350751392) (lf 16980484285))) (node (node (node (lf 1302663) (lf 3391779) (lf 1302663) (lf 1302663)) (node (lf 12752183462) (lf 13423263816) (lf 12752183462) (lf 12752183462)) (lf 5436465223) (lf 136905372803273)) (node (node (lf 14966595743) (lf 3539285) (lf 14966595743) (lf 14966595743)) (node (lf 106115557187765) (lf 131956428636256) (lf 106115557187765) (lf 106115557187765)) (lf 6510288969) (lf 9298240007367613317292)) (node (node (lf 1384489) (lf 3416479) (lf 1384489) (lf 1384489)) (lf 869299194036617376) (lf 121510733455565) (lf 1007699)) (node (node (lf 1433647) (lf 17046757502) (lf 1433647) (lf 1433647)) (lf 99135754527523827993837576) (lf 59930162520101) (lf 8523849849)))) (node (node (node (node (lf 1597575) (lf 14167666970339222224960) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 15302008932) (lf 1450033) (lf 1450033)) (lf 8560262142083443753096) (lf 108203214782563297027211302)) (node (node (lf 5704491029) (lf 3375413) (lf 5704491029) (lf 5704491029)) (node (lf 136901614280873) (lf 136351925076026) (lf 136901614280873) (lf 136901614280873)) (lf 101553310987325458780586000) (lf 109412288176132714901618730)) (node (node (lf 3422871587) (lf 3391845) (lf 3422871587) (lf 3422871587)) (node (lf 69823350956091) (lf 138554572243056) (lf 69823350956091) (lf 69823350956091)) (lf 136354476007636) (lf 132507192090799)) (node (node (lf 8560118009301034123428) (lf 1490949) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 6376087631) (lf 8523800679))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 132504104607917) (lf 105564391079976) (lf 132504104607917) (lf 132504104607917)) (lf 129207314800843) (lf 66527500755017)) (node (node (lf 120407194837147) (lf 3473729) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178115550791936065562) (lf 123158724870216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5704933443) (lf 68726792478797)) (node (node (lf 88255274378863047984037892) (lf 3178861) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866551) (lf 122610379350171) (lf 9372026984762365821102)) (node (node (lf 129205167038635) (lf 15435874309) (lf 129205167038635) (lf 129205167038635)) (lf 7822338331541218279556) (lf 6510321745) (lf 8523833435))) (node (node (node (lf 1679505) (lf 3408153) (lf 1679505) (lf 1679505)) (node (lf 93089501971846011145191444) (lf 116560312827956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 6241361941) (lf 3195211) (lf 6241361941) (lf 6241361941)) (node (lf 33539064504365) (lf 139652204838996) (lf 33539064504365) (lf 33539064504365)) (lf 14832836821) (lf 130307900350637)) (node (node (lf 127004935774371) (lf 3252619) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421857) (lf 68725718605853) (lf 132506789224625)) (node (node (lf 90673421238059478307651620) (lf 12483354682) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007083520195) (lf 1013430876934635680) (lf 2089087))) (node (node (node (lf 1695903) (lf 3309863) (lf 1695903) (lf 1695903)) (node (lf 66524816023605) (lf 15302312036) (lf 66524816023605) (lf 66524816023605)) (lf 7449862223) (lf 9150666052579048063176)) (node (node (lf 999903581619609754) (lf 3473751) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 103916399665325) (lf 126459138850916) (lf 103916399665325) (lf 103916399665325)) (lf 729161) (lf 69826572574823)) (node (node (lf 89462576903014139050622984) (lf 3359103) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033730115) (lf 139103053766813) (lf 679987)) (node (node (lf 3154468903) (lf 12080783412) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 13134568226422340206660) (lf 8523817073)))) (node (node (node (node (lf 873787397950718084) (lf 3195139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 62125695672361) (lf 15704662122) (lf 62125695672361) (lf 62125695672361)) (lf 58829979607107) (lf 130857454854342)) (node (node (lf 954848892909928580) (lf 3506485) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 116561118134336) (lf 1531963) (lf 1531963)) (lf 123709085573321) (lf 131407411765419)) (node (node (lf 11476967587) (lf 3539301) (lf 11476967587) (lf 11476967587)) (node (lf 1432213955031851054) (lf 139654889193596) (lf 1432213955031851054) (lf 1432213955031851054)) (lf 51133398278219) (lf 140203907735759)) (node (node (lf 8560118009301034107016) (lf 12885426181) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926090784102505085681668) (lf 12913288357932669026382) (lf 8121032761))) (node (node (node (lf 756683911430455428) (lf 3178765) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8855301943827497320592) (lf 123156577386536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1053962173263995074) (lf 62129454227529)) (node (node (lf 120407194820755) (lf 3195205) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399583387) (lf 131954818023496) (lf 103916399583387) (lf 103916399583387)) (lf 1744981) (lf 62129722662957)) (node (node (lf 125906229469349) (lf 3309935) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 122060556427418) (lf 62129856946257)) (node (node (lf 129205167022243) (lf 16107044869) (lf 129205167022243) (lf 129205167022243)) (lf 8412670172896167501956) (lf 123710025212065) (lf 8255135803))) (node (node (node (lf 918828892453732484) (lf 3162395) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11363464594523139899412) (lf 126455917625396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 12684861595) (lf 3178833) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860061) (lf 128657491050586) (lf 68723570860061) (lf 68723570860061)) (lf 990910679573102740) (lf 132507057823949)) (node (node (lf 100617059360931) (lf 3449251) (lf 100617059360931) (lf 100617059360931)) (lf 106115557171377) (lf 68725718556749) (lf 1085498367919390896)) (node (node (lf 15906218155) (lf 14630838362) (lf 15906218155) (lf 15906218155)) (lf 1035937878814244998) (lf 6778806307) (lf 115457101795695841518534718))) (node (node (node (lf 139273) (lf 3522857) (lf 139273) (lf 139273)) (node (lf 4362543145) (lf 16644489336) (lf 4362543145) (lf 4362543145)) (lf 14966989007) (lf 9150666052578913616040)) (node (node (lf 10625756967207516209168) (lf 3440987) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115557138605) (lf 138553766936676) (lf 106115557138605) (lf 106115557138605)) (lf 6510288981) (lf 69826572574767)) (node (node (lf 89464347826477860678582280) (lf 3178881) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 6644359235) (lf 139103322218701) (lf 2040021)) (node (node (lf 91277957943850287122169894) (lf 12483436602) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128107668906183) (lf 13134568226422339960868) (lf 8523751489)))) (node (node (node (node (lf 303109) (lf 3293443) (lf 303109) (lf 303109)) (node (lf 97318524526761) (lf 16644186232) (lf 97318524526761) (lf 97318524526761)) (lf 113813212455107) (lf 130857387475110)) (node (node (lf 466977) (lf 3440955) (lf 466977) (lf 466977)) (node (lf 33539064422427) (lf 126456722931776) (lf 33539064422427) (lf 33539064422427)) (lf 132505178579145) (lf 129758144315562)) (node (node (lf 29139809902627) (lf 3457383) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117051) (lf 52232909905947) (lf 131407411994799)) (node (node (lf 58827831894059) (lf 14227767301) (lf 58827831894059) (lf 58827831894059)) (lf 125907571876035) (lf 140202833862863) (lf 16711884985))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 3959840803) (lf 131952670539816) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 57731139051561)) (node (node (lf 981871590655615122) (lf 3211591) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855787295844155546) (lf 119860995244116) (lf 855787295844155546) (lf 855787295844155546)) (lf 46734814781461) (lf 110016824881924623630434348)) (node (node (lf 8412526040113556504708) (lf 3457393) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9371806279240076607646) (lf 1810525) (lf 132507192107217)) (node (node (lf 1417261) (lf 16912449541) (lf 1417261) (lf 1417261)) (lf 5302198343) (lf 123709890961569) (lf 8389500989))) (node (node (node (lf 148439304618000) (lf 3211553) (lf 148439304618000) (lf 148439304618000)) (node (lf 104465954168998) (lf 138550545711156) (lf 104465954168998) (lf 104465954168998)) (lf 15906480325) (lf 132506789388457)) (node (node (lf 12684861589) (lf 3391829) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810925) (lf 139652607492186) (lf 68723570810925) (lf 68723570810925)) (lf 6510288981) (lf 9298240007368016167116)) (node (node (lf 6715398561535624495238) (lf 3187075) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7121298999747529801888) (lf 123709890978005) (lf 974947)) (node (node (lf 12684992677) (lf 15704580202) (lf 12684992677) (lf 12684992677)) (lf 44535120453701) (lf 7181459523) (lf 17114579134))) (node (node (node (lf 1187977) (lf 3309867) (lf 1187977) (lf 1187977)) (node (lf 106115288719541) (lf 109963645616186) (lf 106115288719541) (lf 106115288719541)) (lf 16040714443) (lf 59930565173291)) (node (node (lf 864779649745649808) (lf 3342685) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 139101174472861) (lf 136354877866086) (lf 139101174472861) (lf 139101174472861)) (lf 66526963769417) (lf 69826438324303)) (node (node (lf 101716705222823) (lf 139269) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 9298154428528259072156) (lf 2072757)) (node (node (lf 16040468655) (lf 13422960712) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 1062977070777794724) (lf 8389599297))))))
set_option maxRecDepth 524288 in
private def p2462924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x306e010801d181d304e60980f5134e263c4c0897b0fe6270c19a8337182b30540394c198e2e305e24d8756982b167c5c48809136d304e4c780f5134e30144e187f3137630463b987ed137d303e25584c8981b0a0c1304c0b912a05d4604c82b10e9301e3b8888f12e2250a602c98112f61f7c3ee859f0b4201cc601c20904cd30063c189aa97ff1c443ee4bbf8f1618c45df4bfd92ce25925d7c021003a2eba5fdc31f16712fe6413891a97ef09fc1304bbf803e006c5df817497eb08c41b44bf3858a0da25f8c28904c52fbe218853c97db157c29b4845908a1c1402f4899905e22625f5c291046206525f4c2fd00ad2f9e140826297cb13245f1c82d11c92f862648913922625044714bdf84aa2f764728bdb9216225a5ecc8c517af259c46f4bd596e222525e9c97112dd2f3e2e88bce97a32e944a84bcf8042007c2f98bcd970a1e625e5c3c10c0d2f262e885f2978f23244a08958978b1eac3b989be90db253c4364347868e09625e1c01f003a08ec12a4bc19062226a5dfc87510562eea5dec27f04c52eee4ac8798919720b44654bb98f161e625dbc3c909b611bc3034bb58eee267a5d9c78d0f312ec63c984b10b1e0f2426d4baf895a13225d6c65117571c443ac424f803e0074127879916bb2d744484ba98506098a5d3c23b05a609425d2c97112312e8e1c985f2974317442f84b9f8f6612b43b84b8b89062e2a5cec727090601ca5cdc1b70d412e662e986a50d0d2e5e0a786570c392e56105871300e52e4e38486a09723174c3548684971f25c44924b8b841601ca598c5d30d1d1a4e3498ae50f5a2bb45c58b310fb52e2e3498ae50f5a2bb44ec8a0b0f662b445be833116621f725bac6eb15c52d8e22a853a96631a4c57287a715d61eb45768b310fb2276450587b315a22df410282bb05da2a6c38c8b7496632cc43498ae50f5a2bb43d98ad1141627645c58b63171b11fc29a4b8b8d262b943d687df15d92d8e199833100e52cc63498ae50f4e2bac3d98ad10ada282c4d4856f00ae0bcc4ec8b6305760af40d380b9166201ca5b1c69315ca1eb45b14b898e2e1f6a5c2c90f16bb259c4a94b438122294a5a0c941123d2cbe59780028d271a4c5a08aec8d272e145758693168606d40db81af141627644d487af16ba2b44218842f0852005c0398057017615bc5c34b4196822d0c34986970fb92e163498b43036a06dc0d78a0b13b226a43d287a915da2b44218842f0852005c0398057170a02ec19980e105792e1e15e80ed0a6d2e163498b43036a06dc50589d913521e943d48aed15a210c45be8017170702ec29b4b81863a0af25bfc38d0bdd2dc6415891296db0e4c27084c496d32dc44744b4982462d225adcb53106d1a4e5a181b5035e282c4ec89a916d21a4c57687a50f5e2bac56880b9016601cc59f80570d3215b424285348d272da45a181b5035e282c4ec89a90d262bac3d48ad1017202cc5be8b5b00ae14d45b0c4610d311a4e5a18b6905721f745b08b4316da1a4c3e64b6196862da415c8a0b13b22dfc5b08b5a96ff282c4d480d9167e1a625b4cb7f16d214f456887af15da2d043f04b7f93b2282c5b68b690a7a2b443d78aed16b60ccc15e4b69968606d40d78b6915a21ebc5768b4116da0af25bdc7d905792da650589d9135214ec5be8aed0f4a2bac5b4856f00ad2db65a181b51416276415b8b6d15da2dec57587a915a214f45bec5a50b4601ca5bdcb6d15da2d0c15982ed15362ddc5bacae70ee62dd25bcc8271122094a5bbc70b0fb92dd64048ae8902f205c0014b73904e237c2634b71906223725b7c09104a52d26001812b16912db65a182b7035e282c4d487a50f5e2bac56882f500ae2da62b6853a96af15b402b4b4396860b044ec8a0b16ae2bb45b48b5b0d421a6c5a189a916ca2bac3d48ad1085e01cc5b5c33105852da65ab8aed16860ccc1614b6585ea2cfa5abcb43141626a43d28aeb16ae0b045aec7a515d60bd45ae4b578d3e2cfc17a82c09687282c4ec89a91686035c5ab80b916be2d6c57687a516ba2bac59f869e96bf1a6c35081e308aa015a5abcb4301ae282c4d48ad116be1ea45ab4b6396822bb25a1ca0b13b226a45a180b901660aec5b1869b0d422cfc2178aeb00e61e945b24b4395a21ebc5a18aec96cf081c08d4b6586622bb25b1c0e9141627644d4820b00e61c8423f8aed0d3e1e943d78aeb15a202cc59f4b5f95a21ea457587af15da1a7c50589a9056a035c179805708462d7c5b0c0eb0fbd2d7e56887af15da282c4ec80730e461a6a5aeca0b13521e943d78aeb15a20bcc214805696b71c8c390807296b3211441cc049103220e25abcb3f15d52d56375860896a72054409800296a310c434f4b4f90122a6a5a6c0931697000c5a4c0491026257c41b4b479086257c46b4b4590620f0c48c860696870aec5a0c32f14d92cfe36986d100ad2cf62178b3b8b4614d259cc2e705792cde3f487ef15d61dcc5744b358f26181a1e6c3cd166710ac1c14b318f5a1ecc5768ad10b461f6c23f853d05721f7a597c05f102e25844224b2d908a017a595c82912d12ca64a1897112a12c9e1bf8698964b055430e4b2384de2992590c4e909da2aba58fc4ed14cd2c76532826f148d2c6e58d8af515fe188c5864b1b96362bbc3158af29637189431a8afc96332c6427184e915812c6656584df15d1) (q (ReplayFast.packedGroup 6 0x2acc31f8a3a9787189c3148a3096af15bc5ab492588fe11cc3ac451d8f86258c418892512861a1428e8770977f1c5c24c8758976b0c943ef4b9587a2185a5bec6510c3125fe118836091932504464497b8286187a455c9b30d5226aa452cbd712a521d65eb84cc90c72434377883112de1f5a42fc6210cc2195402048538e161f6a424c95711d920ae5b484da868f25c44744315974a2432020c315135d000600089bb131e010413a827b13162df44cb4315972a26aa021c05f062a212449a88aa8083263c00089bb0f1a2ed44c0897b068e265c02089c3064a010c3cc882b134e1f7c3ee85a10b3e01cc38c8727136e18ac4d7482b864a201c4db87dd04c2099c38882850286218c4d74043864a2fdc4c5801f003a006c4a9895912b6209c415882d112221d4429825901460b14078826104ce0a140a1898702de083c1b24041808601044bf801f003a006c3f887e7137e1dfc4c58c31133e306c46f88e5104e20b44278897014609645e180f705ca217c4b088a4868f00044dd8bb5003e007400d87ff137e1dfc4c5877d133e306c46f88e5104e20b44278897068e028a4c9c3c30c0d226e36285630f99218e5df8986909b0a2c5fa482580be20944264001976a263c00087791316218c134826d132e308c5e28992800300044c78bc904d22ed460889971846264c60e883111361de44c58773047609844df830b182b0b4c1554c13923225c44614bc9976a218a4aec30b02860992454c4b10b0a1492431c98f0ef2262c4318997050e308c4c987770476267c4548bdd1835218e3bc898b003e00743bb8773133e26fc4318c1a90ef1dbc264486391ca0b74416889704b1214605d82c2905f1b5c02b429d92ba05d402ec82f10ed01165e9890c8003007c00e801b014a0004022875d0ed2263c02e8997176a0a744dd827b0146213c4288853104e20ac416889110ea256c12a879913161fcc4e18c151856261a14ec0a500ba265c6088769003e007400d80a3109e209c4488862808b00044c78bb5053a01144dd4b958042007c5e440459866265c022827513162df65fb832513861f9c3bf89be92f31b6c3ad48578dae1d6a022cc33132e029400e801b0146213c42888271056224443a8b7d130e2e544c58bc312f2264c1628857182601125cac27f130225ec00f801b17ee098c19083250646050c4e1807302ea05bc3f886210c62190c10789a7135e26dc24d8b950eb12df600d801d0146214c416895b109e209c4488b7d13162f0c4bc8993058a30de18c82bc8c831b6c3204b7d8f1a2f9c3cc815516fa26ba61ac32517ed30ce00e801b04f6028c427882711be306c3ff899f18631df44df4c2b8c42007c00d86310c8a190c4d7899b136e1c4430c814302de083c3ac84a31016269a60ac98112f62f9c140815104c2202c19b8c15134d2cae5958892853b263c0008bb5053a09a461589c31822265c617c32504c130b659588e0985700044c78bb5053a09a43c88c11132e308c4c98c1d1062250c3bc898b04e208ec4c387750eee098c4d5899f02aa12ac4d785d10ee130a63778c278ba2181a60fc5d10c15307646e8c1c982309b43bc898a853b029400e801b0146213c41388910ef2262c4bc82c5053a307c4e1429d803600740518779131625e442788271122007c6088997050e308c4c9829d04a9308e18c82609843055430c4c1f9826264c14e88a898270cbc15e4bb589e213945da89ba980b203c4394c018e4a1f6a5bec625180125e600f801d0036028c12c88fd109d2556103807290af010c02080a910ae205445182e491fb259c44848a9803e0074431c77904aa262a410c8c5101f259c48746418dba015a301c90b10a5157637c860e814320a44aa409f92be215a000c0a5013e02844c78c13132e000402ec05d064a0c644e187b1132501764c0897b00ba26fc3d487ab0f4a268c4c989c305861f7c133820116f901764c0897b049e264c3d887b50f6e270c4d989a30fba1f7c3918b7c8003265c4c780f10002269c02e832513861fc44dd87730fd626fa18bc6b30c462e8202ec997131e01744dd829b850e098202ec9a7132e263c02e87fd137d01760528c271316017411d8993049f0bb415e405d8f1a26044bd801f003a0954447883112861fc440389c3136e1f743ef870b0e221c645be89b3135e268c2ec84b10ee100064cb898f01e201044bf85ad01ee217442f8863102a2064410884310ae22a445e88fd12f202a405584b100020c944e1859100ba26ec12789bf003e307c3bc8ba71315093e00f801d0efe262c11d8c2080bb0c944e1805d0fce26fa02ec32513861e44185801f003a1dfc3014001932e263c00f801d000226ec1438c0d06c6262c1628c1f04b100064c78001137e3014022c7e7138500063c684b10b5a265c4c78045008225fc00f801d0f72309c4c5823b1846095414d888f112e093c418882d11d223cc4728c1b0aba00042c883130a46136c235805e80031ee43c6800113860c5c40787df00ba18ac32085830796136a613c2fb04fe0d8a611c4b1180a270c2c88c22984b08c41b34c238f1a007c00e8bf70c07262c11d8255111e2244418882711d2250c4b7895309b61dc43eb87990772180c37486210c2e26ba610cc1f04a9304e050809f003e007460989bb0ee626fc3bc898b183e0b7412c4c1f912e20b44728c1d976a) (ReplayFast.packedGroup 6 0x9bc6338a130f1618943cc895112a620c441389191122243c63a8a2718fa1b8c4f54c7d8c4a1e2c2e98085010604a45d086a30d4a286c3ab86e90c12050c4f98c7113ee31ce197826698e309bc11d82c704a11b8e26e810b0efe27bc3b98a1f18a627ec137877b141e319c50986250f161e644a98827121e285c2e9877d1406021404186e30dd21bac50d87570eb21a8c3358c708dc71374085877f13de1dcc50f8c5313f609bc3bd8a0f18e6319c50986250f161e644a98827121e25444188919142e174c3be8a03010601fc027804d0c12181c0a183b918fa04740c88c83078627fc33586e30f9a16cc2874c85847627da641c083028601fc50b810b0ef6283c3be8a0309ba314c4fd8c6714261dcc50f86250efe27bc137878b0f32254c413890f077231f408e819118ea289c0328063078627fc335872d0fb531f62e9808500fe2e842f98ba30d4a0e144ff8a1b0cd6102263cc6e90fb931d60858773143e314c3f989fa98cf1dcc50f877b141e319c3108635143631d45d5c08501062eaa633c77b141e1df4501877f13de1dcc50f878d04de285c2e9808300fe1e644a98827121e31e408e812913d6319c0c886530cb2286c4ff86a5189d31e62e98085010617c435186a5143631e43ad4c7382161dcc50f8c5313f631cc63ac7f3144d31ce085877f18a60134025830518e60cbc4f94c7398fa284c0858773143e1dfc4f7877b141e1df45018c5313f609bc16284dd0f8e31d46398953104e22443c689511062246450b85d3010a020c03280630fba1ba439686070eb60f0c4ff866b13d632060948c7f8122096263ec10b0ee6287c3bf8c5313f60134025830513e60cbc3ee87111012286a63dc15504cd31ce137808501061e643f988090f16289c50d8a130e221d5a629c10b0efa280c3bd8a0f0efe27bc3b98a1f09ba285c4c08085010601d4032806318a60b143e382ed13ee1ed411d8c7518e6289c3c48c7b04e627ac3f78a1b0eb61d5c329873298f7174c3cc895112a620c441389431122243c3b8825304a212bc25f8093024604ac00185ef10261aac40a8c77906e0122639cc7712a6209c6394c7798de020c040836704d22eca63ac0850106188431a8c6498e708ec0418081112231bc1b38c5784d22dba629ca1702161dec5078773143e1374041808118a60c2c62b836904d231cc418896f18ee254c413890f18de285c3bd8a0f0ba61df4501877f13de1dcc50f8085010602040328063144e1e243f787f11436282c63a8c7914261ccc37c87570fae1f142c185ca98f31884328865313fe27ac0948ba298eb1dcc50f8789010a020c0408c7498ef0c2c3b98a1f010a020c0408c6f144e1e243f787f10f32286c505862118eb1d6c3ac87c50dd2172c2c187d698e709a426e895118de289c3c487990c7a27ac14289f298af1eb43da8c57144d310e4f58a13188627ca638cc4f13fd31be19289f298a7020c04083648217288c0858a0b18a6280c636c77718d71ff450f4c53821612dc62987750a1d319e0aa89f298a7042c5058a23010a020c027804d0dca314c50f879b0eb6200450d4c638956317e04884c698a7288c08587fd1415313e31d8b5b872617ba085ca2309ba285c041810b143e1ddc3bc879b0eea142c50189ef183a283c4ff8a1b0ba61aa41c984ab0c6e02444b2cbe10bdd042e4b28c630f02280c51184ab0216317a4b6c4db09920ee41c284088217259463187811406042c04280810b96288c26e859b140e15244b649658216021404085cb142e288c3d384dd130201d46298a030f021e142838a0f13de27fc2e986a90f1a09d43cc8953104e243c4b285ef0be231641c4812302561f9c513859b140e2d6c6274c538216021404085cb142e288c6298549140e166c62fc7e7144d314e26e8c5298bb0f0c26d4c538f1a12ac3d38c5f18ba27bc4a98783104e283c46f890f12ca174c35484c70be21f0c045811d0ffe0b144f989fb039309fc12d410b942e288c3d384dd130201d429f84cf1406314c50f84ab0f1a25b462f89ef0f06283c2e986a918ce13142638395071a023c62e895112a620c44138943121e25943b885f10f86042c0e48b4a98bb020c04087990ffe1f9c1348c5c98d3316c4f94c678106020446f88e1104e20a44a989690f321f0c3ff8269058a0da44fd4c5f98be0244630cc6112b525b650b8a230f4e0214041862118c61e0c4f7896d0d461a9c632c75b1435318e3108083141e307431a8a1a92db3164048896d18c32f8c2634c53899e280c027804b0956314a62fc08301021e64134826f0fce31764fd89f3144e316e192836698b3020c04087ff13f61f0c3f382c505a6289c1b28c57863e27da62acb4512a1314e2678a0309ba285c041853f0ee61e6c3ba85811446283c60e850b0d52174c50d89ff0c6e31461c985ef12261312627c54d0a9e0122626c19d0342149429180a7082e104c5a54c4b8ebe04a46248bd50be131263b18091025209c412a48cd92be2332623c37f08a20ed2622c5d10ba62bfc3848b0697e7095412b826917e5215e250885698870a140aa819497d30bfc5f44c418e2a056430c4c3f850a097a61ec7db0fbe0ca45c54c3b88c2015c2bc86e4987311741d74c3388ba0ed2618c7150eb130ae3888a12983b013402780850dca1d6a608ca1b0fea289a5fac271179300cc0514bc59786))) (q (q (ReplayFast.packedGroup 6 0x237c3ed44cf899e012c02787cb143e14243b9857e91bf1c6c08548198d4a247a3e5ca070b66012c027853f0f9616442c78a271032237c2bf4c2b8cba1d6a48fc5d30be1237e46f87da908f211c02f48df8dd2280c3c6879509621374042807f00ea260428888e9185627ec4048cc71436254c4ac8cc5190a1c4467f89671282285c50988df128a247c2628b9f0c0e18241c2836d0772043c0018409103619ac4a789eb108e051c02f4c2b810601fc6158a1b121e188431586431885243e474878d010602044874c2b91d21e340418081190a243e63089ef05f631bc1b24819940e1f2c2c88a27099e13742d980850106141c2b989ff1446243c3fd87ff143627ec40c88298c4230aa40cc78d0f3225644a0891f18de1f84374871119fe32da3e5c4cf140e206451387af19ae1e3426e853f0fde1fcc3f38a1b13f6288c2b98a0319f61f2c3108cd90f311f2e042808301021d6c67287cb0dd20d9418587d71052024464e4cfb8f2a144266bc819144e335c474c27b04ea32744fd4819899e0214041804b009e2064474862119f6288c2bf87fb0a0e286c4ff8c2b8eb218bc6154cfb8c42020c03f8c8514362024645c62b0c86310c4fd481984d227cc62d8818921f288c3ff8cd513f523a6267878d140e12c426e85b30096013c3cc895112e223a426d890f144615fc3fd87ff0a0e286c4fd89ff0786284c4f987110fc70c943f1490f896213743c6879912a225c447484db0772254c4b38945124e23d446f890f0b66021403f8075130214fc2b98a03098a0e1467d89ff081233644f989fb10121f6c3ef8a1b0dd21c2c67f832f0cba285c5cf89f7141e1ecc626823f19161ab43434cfb8f2a0f7428844cf8096013c267857a99f331a44fd4c85810a020c3108c8499ef1ba43ab490992162422656c013017632b2634c9f318b3020c0408325050e0d9a418c32f0fb9209e50b870b0ead16ce67c8a2319ee209c2c1853f01060204026804b19f6287c3ff87fd0ff627ec5058a1b0abe16cc50384b10f5231a462c883111e6149405289f3064a0d94679827f060d33ce031804d0fba0b0c3858267023206ea62cc2690f1a0214041895112c633cc4f78c590d461d6c3ab86210e161e6450b84ed0d5227fc32e8a0e99e709a43c6828b13d613c43cc864519e627fa67fc7110e16284c2ec8a1699fb194432e8a130ba2283a67dc777104d33e6413806500c215a42b985a699ef209c03280610b52157c2d54cf58e621a62679c08500fe188431e840f0756283a678c05d02f1316e041808118b533be3758ced8bb2181a476c3b911d933ae0418081101627cc4fd832506c933a60948ba099cf04a42f94ce5810a020c3ac4ce38c921cc2670c6a30bdd337e048825497f32fe44a24cdd92ea24764ab891c99a304a41288bd51745318627e809118c21e62413c06500c2209c51385a90b56158c6688a230fce287a413c04f0096209c2c0859b0afd31a6041808118d1336e475896712892da64068a1a905b1e4c25583c30726136c5b484c4904f280c29f8cd1105a287c4fd84e304f6331c4a9882711be32ac0488cd38efe27ba663c7f30ffe289c511878d010a020c3cc86211012286c642c7590eb61c4436a8a130c4a283a416ccd31406334450f84e30f1a14fc0418081009e012c66c8cdb0b3633542bf8799198e27bc0488cab11ca27cc4168325112e0d9416282ed190a094a663c621010a020c04082fb06d20d9414587d913d61d646634cdb80ca018451385ab0ac6335a66cc4e3010602044a9882711be32ac4f9809113de09fc61a8369144e0bec66bc7e71445334e5018cd1143e138c29f806500c2013c0258a0b0b52160440589fb19aa334c4a9882711be32ac4f98091186a27ba66ac083010209a46344cd38f1a021404180810f3218844038a1b0eb21d6c3ec87cb06c933460408cd10106013c026804b0ef21dcc51185810afe166c51389f30fda27ec1b48c23060d3346501853f19a120ae4158caa99a31de44f7826909ca024465588e5105a225c4f98287051227ec4f587730eea288c50782dd199f04a412c4ccd8772101a665c34712a133263ac8a1a998f190c50d4cc5810a020c38586c50ead330e26e80850102142c2e589ff0a7e33061c984c4997f0b141284cbd8fd2286a4b7c59b0b9525b625584c491db1ba430348298956021403f896f12ea20c441488dd11da25b265dc6e90fb532e64f589f3108705545f84815902a210c02f4cb79326284a41bc0490832233441b4cb5970a17c2594c6250ee22ca45dc4cb382b6187a658c15b0c3932be3108408995b10d429e4cab8956131a654c7f11415329e3d387c2994b1be43034c2d985a1f0a651c801141532864068a0a993f1be43044c9d93de0bec041808113e6326e13f836899330e442f74c979016282a64ac4b316a5324e35487c29917323464584c7071a3222648c555191f12bc5a54c8d8ba61aac1ca85ee9917174c2f784cd098a1aac2578c8898cb021404186a30d4a3192644c98100ea321e0478b4a9907193c5d54c7d9002288a63ac5d30d4a18d42f74b5996b2017a633cbb513e51a3e60983e288831a3c343844108313156041808104de31a44fd4c5398aa2ee2607c08d04a522460488c0e903309ec4fd48178786182a371c819102d042e26e8a1702161dcc3bf877b143e27bc5078c5313f6) (ReplayFast.packedGroup 6 0x26f44a04935938a24d2485c9b5121524064ce890091f3263447c48f5936223d2479c9ad11e523c64c488f091ab265446a48ad934a22b2127c319049d01ce4c280728057008c0154037804600da01cc0230071006e03b801a80e725f4039400f801e01ca006c00d00e5002e0058072802f278400b494b93aa005a4a4c9d1002d251e4e68016928b279400b494393b2005a4a0c9e3002d24d64f380169217277c00b490193a6005a47cc9cb002d23d64ee801691e7276c00b48f19392005a46ac9cf002d22b64eb801680d301a400b406780ce005a017c02f002d00b60168016805700ac00b406b80d6005a024c8ad0091000e4568002911722b4445405f9202017a40fc901103d208e49a8822903b24d440e481b929e206a435c94f10d509064b08240919f2584467487b92c221ea43cc95f10f121964ab88649167259c4a2411392ce044a458c96711e922764b3889c909725c4425483d92e220f2450c97111e507de45881f6911b22c44504855916221521bdc90b06f5220e48588f89103242c47841cf9282073a3b8c94d0ee1219e4a5877090cb251c3b8484b92861dc2420c9490ee111c646a847086f722cc1bd4241911a09020fbc88303ed073e44081ce8227219c089483d90ca044a02fc84b00bd01264208048907720ec0244823907a0122001c8230005207e40f8002903b2074001481b9036000a28ec7a70a3931363da8c4c973f174c5cf4cd18c7e3342664c5d1199131463138c50976f1e4c5db4cf3865e33ca2bec62d0af9318613a8c60987b00bc61e4813803e204a60ec083183915762ec855c979f1e2c5e74d0b8c46347a674c02f1a2d31563148ce8973b09a462a4493805e2e7210ec07b043903de03c80f6843701ec10d412d803e04b2097c01f025d0e660108398872f00841cb448f80fa123a248c07d092500d603e84908037006c01a4b918f4e2e4261cc0851a1530ce0148c38895300a461943db805e0f6a1eac02f07a90f5e01783d687b300bc1ec43b380520eca252c0850949129e04284a8812b02142534025804a025204bc025012d08d604182348467020c1194239810608e259bc7f5166d03fe04080fe806f00ac01b41038102040a01cc02b007104060408100971700bc5c54163805a058a0afc02d02bd0ebe01483ae8133009404c4237810608da0a0c02702810596016816482c300b40b043b580520ed21d8c02907610ede01483b6827f009c09f413b804e04ea09ec027027904e6013813899af02046934c4788a2335a434c029188d204e2e885db0bba000c097881312be21a26afc0e10b02357602a83089ab710bc29a4d59885e1a7a6abc5110b89355624284770eb1354e3a984790eb53546217871d0d3124ae4a0892a9a9f1a5429d489392ae224a493c967124d353606983629a97038c15e4d4981d60af26a3c4a10b95351636386c900ad350e0d782ba9a83075c0dd4ced878633b269fc0cf04a520fe0248901107d34f62c88d3b8962136a69cc76b0bdd34de2a18abe9a6b170c3ad445b8ea6116c3ac4d3381ce0d9a698c0fd06c934be2e88ac29173253c45c48b792c222da696cd2514d134ae08c82ba968f2d1c02f4d29836e0aea693c0e301a60402692c2851845348e2588abe9a43128c3ac482f85860aec06b8b5e8dc31b6441746df8dbe015437048bd92be22f268fc5d10f1e1bbc3044d1d82aa097a68dc79114f534663c88b029a2f0cb45c54d15840a06ea689cb5d04a134462bb857900ad343e02980550609343626f896c9a17116c2524c518ba231424a2c9450ee1255601689549a131c6419887dc9a0f089c38c8758998313cc2568cc09a0b0cdc3ef4d038476298a5cfc393173e17bc5b8894899b704a466d8ce899f7278c0394ce58ba2174c57d4bf98786189c3b88bf90c0d336e5ea825099af0dfc21a4cc98c0e0c542f74cc38ee2336c26d490f8f96287c26785b30ac6282c4878a130fe2201c5138cd91435243e26785690f96158c5058a1f0a7e243a65ec23b04a131f626289130be5243e5078625140612ac3f88a271016243c4fd4c698f26335a5ecc62307260f8c5ec84c498530b4c608c9690f8524666348a268f971f2c50985b30096013c29f87730eee16046088a270eea283c2e8877913de1ddc5018793010a020c04085cd09ba1e6c28589ff01220f0c3138cab11ba25c448c860718521ba46644c118eea283c2e88777140612ac3c98085010217343ed810b0a16330c374870b13fe237450d863716891f2e025804f0f961dcc67249c782b6099a3e5c5b3010a02043e589ff0a1617323e5c5b319f6133c6808a270ac6288c3e58085010601344e38065009e0f746088709197923864ab88e09823185c1ea84310d321dd43ac86e68f9716cc04280810c9e286c6088a2318fa282c3f485cd0f96289a63ec64f143631f4608c64f19f6133c2d9856314163044680c71b0fb533ee08587730b660214040804b009e1734672c7770b0124464ab891097b717443148ce6918f255c463457d8ba21acc5ad44cf8b660214040804b009e133c2be8bda99b31c443ed4cd789b6181c65bcb4111dd15f63be84cf0b660214040804b009e15f264ec08501061a8c35487550e12285a2bec5cd0af932161dc84da927f250449f4c6f878612341f14c43900e286a5edc5cd0af523964038a0a91bf23945ed82528f97)) (q (ReplayFast.packedGroup 6 0x24c703c3951c0d3ba623e853a98bb1e4c62e4b358dd62cd248fc12b123d3b9e36786cd00ad1b9602980510dc932de65b860a9dcb1e4c1e186330066182c771cc1307d13b86333840e9dbf0f1c1e48b2e86070c0418180569dbb12ac2728e5c91bf12ac272809111be132276dc4a308193b661be83da9daf128c2e74ed581b20b02769c2bd03aa0b0a086c1ef021a068a768c2bd0582080c6a04ecf85ba09ac094891111263b362f88ecb8eda0942764c0e701fd3b1e19782ba9d8b0e4c2568ec39cee17ba760c7ab0d271a4c5424ebf9416003400589429d7b14dc29e80e108a6015a75dc5d7047a22ca75cc2d30a923ade1298bdd098d3ad60aa828903252d562ec8b549d671c2430c4eb184e23342757cbd51c353ab64258e929d5701f403b83eb13f93aa625085ce9d4f0d942e0875a9d4b08bc1b24ea3895a1492750c59115b93a7e117875696bb2d741294e9d821207040d24e9b813a095a74cc63514713a5e3bb8e958eea2b0a749c88f1c8d3a462ac855709d53a3e4a98e8d91fa391a745c4c91d132f8c4334e8784da2dba742c4ab14653a0e1f7837d07613a0631c88189cff0b1465e4e7d870211ec1ea4e7b895622ca40cc129103139e65ee84c89cef2dc44204e758d46370a739cdeb02522832738c53f0d461f32737c38f07c539b67368081010a16cc2e74e6d810202142e64e6b82f205d40f4821c9cd317644594e678a56148c05385471695383611d82d11c19399645e8dd31695398e1ca86b51b85398635285ee9cbf09cc1358aa49cbb02442644e5b8c0e1dac26d41ed83da07cc0bb4e598bba05143044e5786fe11441d84e5587860f8a721ce4307c5394e25684c49ca30eec72241eb83d605da727c8b9072d39362f0881a9c9708ec724c2d31c8f09c45b74e458966136a721c3471185390625888b29c7f12ac26d437786ee0f2a71ec9e50a7538ee23d84349c6738cc29a4e378dc638a22a2c5451c6d38e658385d315e938de05385249c6b00cc1f34e3381d614ea718c15d0c3d38be06a8087004934fe11d82d11a7d38b62a88b2c9c57047c12a4c0f84760b446074e2986262cb2713c3631c4b0a1c5234e2381ce16a2710c6bb12ad387e22784a49c3b27bc005800f001a23e269bc5531a6d386e2e886290be5386600688f09c2f00344a04e15845e1d6a709c6f915fd384665e88bd1c1f047c5a54e0d8126095a705cb41108138262e88cd0871720541c58b2c9c0f31dc1c68b529c0b174c52c4e0394b21bb452d4e01811e028a1c5cc7707161b8a6ffc419119f233c5964dfd88da136a6fdc5d70baa1b8a6fcc6f915c937de32e87529beb04640dc4df391be32aa6f8cb710be102ae05582aa9bdf0e4c2644ded92a623f466f4deb80ee01ec0bc4de983da07cc0b84de7898a37961b988b29bc71f3429b8de1858a0294155438b895e0e2c2624ddf95e61bb45784ddd872613326edc1ad0d35376604882569baf12ac4324dd584da28ba6e9c23b05a2374604982529b9f039c1b24dcd801e002c0164dcb806605da6e4c0ab055d371e01983ea9b8b050c1334dc3825217da6e0c28714f136fe23e8c469b7b1c2430b45518aaa154441c4dbb84e622f611d88bc897f09543b584bf0be536e608f8125191d36de5ea825497bf02445ef8db29b6b12bc5a94db389ee317a14fc68d053e149a6d8c6bf1b5f012449941138342044a6d6ca1116b136ae3228ab09b53177c6d3c4b5116522f6167812504a122d645e88b49b4b12d45974da3913e23dc62682a89b43368456084e1155d368626f84e71555367e2ec8d9d878631a2275c31316b108562758aea839f049c1648215033a073a6cdc28714f5363645885251b1a148a6ccc147028a2cba503ca07001e002c00688ac9b2f13942758ac09b2b0e6445dc0031175364e1928a6a9b2308ec4594d8f91422e3c62686869b1b136c6c488b3015208f440d88589b17226462441cf8d5a073a6c4c5d10bae361a460c5d70baa174426283931181361e23588c18796000c4604d858aa2360e1ca84c49b03206c4684d7f9582161455f4d7d9afa09e41378a289afb28bc1398a4a9af728ac1398a4692cf0b1c4b34d798f621ebc5414d779aee16342c88ad09aef2bb42c28ade9aeb11dc240840c9ae706dc4174d7184fa28aa6b7ca730d5229ba6b6c27d006605e26b5caf90c7a29126b4c0e70201359e1028209023535960ac861e9ac706dc6a2869a9ac3351434c4d2780e211f435089610371347e32886169a2f1eac3d38a8a99b712041ed4c9f8f521e9c56b4bcf8bb21e3c64f4b7595ca150c56b49e393c62c8658586a915f1279e375868493cb03ac05e49e39616277457c49e199ca277e35485ee93bb174c2f749cd939a2c143548af293b701ac03385a893b31eac3d28a9293af2c845748501157127561d3840693a70e74203498d89e226324e8cb7515c9273e31c864315e9273635386b315e1272e4de8a1f00ad27265378971148d27063d487ab150526c60e8869a934b13a44a1498d89d62ba24c4c05301792616017802d0c3d25f634c89610dcd257e08b895e92e304a45d34967847609ac094825092c31a640eb86a092bf074c09c4957824e2e824a7c62919b520b6270882c8abb1e3c2ae494d8c4a2f3a00bc9b9002d252e4d0894a929326644a449479322251a4a2c9c11289250e4d489429283) (ReplayFast.packedGroup 6 0x2edc1e3841d06f523e62518651081100a65d08957005122b60a38de90c1101ce093802982422d2a013c4ab099204a4004838d04aa09643b680d10be2206c0e6883a80470a1418c8d1c80330014016823b128e31cc46a4009824608f412a4007864a30fa002c005000e00244c8899d1c1227144cc89411ece1fcc4dc894900320a140134019800e001400489951c1227144cc89410efe23e44ce87f113523d9c4dc84a31ede26b401188f50c4a17443c88f9d11e209cc5dc895912a22d041a380191f1e0ee466d86070b8a1f442b9856309b6268425688ac8033001c0028009132a38244e2899912821dfc47c8f6f135a008c47a86251f3a09cc5dc8953101e31540948e1b089623f45eb87f1135226744c180190a0e2684048838d04aa09647c180d1039a31da011c995137a264470489c5133a00a40118009000e00147b387f30fe226e44a489a90946194420483d1136a1c5430a80730646099a4dac007000a00244ca8e09138a1fcc4a4877f11f21fc44d4899d1ece26e425182751ede26b43c88f9d1a421d4411886a30d8a23c44da863d0252174c65a87989c1326440048007000a382478289a9133225047b3880b13723c044a44f059e0a2652704c9951c123c1678289bd8ee626f2782c9910012001c0028f671e0a26e47b689489c1326440048007000a26a44cc89411ece202c70489b912920a141928f5c933b26540048007000a267479cc77d1295267679c899c9e0b3d9c4dc87f3101627144d48f071ed23c1279cc009000e00144cc89411ede26b431d878d072612ac4ca8f9d0efe23e413a80910f323cb645284c89c130024003800510161fc44a48f87138926663b989958012001c00289451e7226643ff8805137a26a470485090a1626844ca899c9c13001c0028009128a3ce44cc87ff137a38244ce89950eee252a4cac009000e00144c889451e7226643ff89bd132a0a24478828311f209a47ce8f6f135a12ac781c09117c1382600280070012251479c8999100a26a43ff89bd100626e401480231f21265600280070012251479c89990ffe26f43bc88f904da001c0028009128a3ce44cc87ff137a1de447c880513521fb44e28f03132a08ec16e87771342200c4dc8f6f135a382479687a29e7300140038009128a3e747b789ad13223e844e287e70fd21fac4de89b913521ddc1438f3913421de447884ab11f209c40488be112023e8e2858f3a9f4326440048007000a3e8400b8f67137a0a1c7c34fa19f4226a47b689909f4326441928005000e00244a287fd053626f27cfc6690f453e767ce84e513413e76278877713793c3638f8f0c9f371c6c3ee48d991b200cc6e38f5307cd3e6639f85ca9f2f194c6104be18c7e0e4c5f08e7885b30b6409582589f2b12c42c284da9f1f3dbc01480231f1d3e4e31483c3072638d27c8c4a31dc13e3e203840b094619c27c6c2c71f1708ec4a74f8985c2023412c40278cd6009a79cc009000e001479c8efc9e8f3d1c0b04f87985e26427a3c2091e8d39e60948e790eda2e8a7c2c3890baa17ca7c1c019047a2d4a7b4cf6913213e0624d87509e07264419787dd04be1f7c1048f029eff0c2c1304f7d8e421f6a7bdc55312d93de638686989d6b195c75a4f778a6a3dd624286989ee71c842d187e49edf002400380050eea25043bd89451ede3c4a7b8c5531b653dbe0048007000a1dd44a0877b128a26443ff87fd0fce25244d489c51edb0c947824f6b865e1f927b4c335066e01ca7b3c9910012001c00288090fde201c4a489c513522ed41928f0318061f727b2c20702c13d8e10481609ec305741334f5f9b8a05d27aec7dd0e323d6e0b082669eb337143044f57864a1f727aacc7708d620527a9c46709213d461c38b4a9e9f1e9c7344f038b3e3c0a7a6c4ad0a92131a7a5c6530c313d260da82c2825f20ec435812e9e8f080434d4e0f84160cf25b5c1b516d504960928e0e9ba30b6c6e84f458b2a0efc26d4f438b061f6a7a0cb5d0f313cfe18482bc9e7b02442728df29bbb13ec6ee4f3b8cce1e8a73cc1290c7e39e279cc669004d3cde0af861e9e6b1bfc40a4f3388f6187a798c8670ee222cc5f1889912a6132412a85eb0f313cbe05282bc914f0b9441188a69e5b142c4ce8f2b8726237a608c865182110661b784189e4312b47904f2986a61722171c823114e0b8a792c0b91e4a14f2793c5a50a693c9634b82c29e4716843ef4f2181223ae278fc31f1e3b0bb415d4f1b85ce0aea78cc1ff04693c5e25684c6888b110c222896c81a303440668caa9e2b166c3ef4f138ff6005a788c15106420992787c12b05b20942786c1b50d3512ee31e84ba9e172f5c45985e509893c2625885229e030c945ff44bb84e604a42e985f1121a245c5b8884b1132256412a84bb0f31009e01180271e013c1e2cf8b889e0b1f743ef87190e2e3c0e2d080729e0308c40cb4cf7841e122467b4eff8baa175c5a9487590ea246a73cc393174609543b58e78843330240b8c21902e13bf63f480169df70f0c0198621012213942558895111e225c464834717c6180c1f48c5d098e2fd424485830a7e03c42e54e098cb638244d64b358786176459a4ef98d8a1a6277bc393025231f277ac31f0fbd3bce6cc860a9de303a429e4eef8b061f7a776c801002d38260048007000a193c334866711ea23c4704899c9dd7)))) (q (q (q (ReplayFast.packedGroup 6 0x4a42e98a0f144e021404188190be2286c35187110ca21d5248ccb69143624644fd804b194124666338a1f141e2462633c04b1416310c5b4ca0f144e320c50f871116d22d6c04280830eb2194c4f5827d0066325c0418085141e289c38887590ca627ac3ab86a31906287c5b48c890be2313c6338a02992f283c513804b1416245c02e81750252202c3fe8ceb13de27ec17d8a229913283c5138c83143e012c50585d3142e33143fe8a2298cf04a43c289ee96d3283c513863b0c6e287c6418a1a96b72da44f947cb8f962d6a5b4c04b1416283c5138c67143e31644fd8c890e222da2644cc67143e283c5138c5913f6012c50581430c32193c5b44c67941e289c63389fb064a3712633c04b192d2df63888b7c941f283c50f804b195100960098024941f283c5adc7731445283e02587eb141527de206837d076926067708ed90819240e2e8860890530b0c08c82668f971acc50d864f193916ce35b8c76899f07cc59640818962164462e4075802202f2025c4cf00ea280c0258a23010a0204031806100ca39b426e85090a0e287c4ff87e70ffe1e343fd8a2713f6286c66a87cb0f3225441a385b30b96281c2c184b11051133e03a8a030abe133a414cc5d13e63c0450947cb810a020c414438f8aae0e3c2624075896e012c51180831cda1f2c50f85110ff61f9c50d8a2700ea284c32887111a4101d60258a230f96287c3f38a270ffe27ec66a87fb14361e3425b8e6d0a221394031806100ca01d4310865d19fa19ac3cc8a0f13d6254c413880f17ae2e842f7895702420e341ca8c891e9a32ac503853f0b6501d60258a230f96287c3f38a270ffe27ec633804b14461f2c50f87fb14361f9c5138083096e39b428887ff13f634843858a170f4e02143ad86a319fe1ba4255808100ea018c030898100ca160c2cd8fc30fb2281c1b282c50f86258c4508d611d4627dc4f980a519e51f2e73684ab09ca012c51180850106020403180650f96142c2e589ff0b063f5c51387e91436240c3ad87590d463f64509873318ba1b0c4758a0f101e17443138b5a9fb3020c04287590e12042a7ebc5831f8627cc62c89fb1006286c6418a13105a3f563ba8a0e920718843c884e500ea2604285865b0cd2193c4ff8a0f13d6284c7c983c31f06230a2cbc8251206165a6fec2851a3911be2378dfc9eb318ac7ac4fcd81520dbc2944835886214d2065c6e3019620d400d80a28097012c5138773143e3f34736810b0d8a1fbc50d404b8ee6012a592c64d16493f4e13888de9f9b3f347e8c773143d3f367e68fcf8ef6283a7e6c06500c601847e687cd1f9e289c3f989fb05f6387417689f704761ec404180850fde286c3ad86210eae289c3c48e6d09ba1df40858a030e12284c2e884ab1166254c47487989f9f1e54025c08501023f342e58e6d00c6018403285b30efa1dfc0858a031c3a33140258a1a9f9b158c267418384ce060c1304fcb81760b027e4c6a90be13f1e1c989fe9f8b0a141304fc380c6018403285530a92282c2cd8a069f8313b46ce4fbf895636727aec6371eb93ef605d853a9f770f0c6644fb9868e3172413c08501061a8c35488269f6f160c7dac4ab1ecd3ece2f7880f11d53ec611d8271129d3ebe13a8cbc9f5b0ee46de4e2b847a38aa7d5c6a30ea93ea62f9876d04a93e9e2068ed9081d1b3636683a30d32120c1c14fa584621d4a7d0c6a50d093d961318f6504c13e7600980969f1f06dc34f42f185de0bc402b4939904a24e25b3c69103c22d9c4174f87836a0aec105869a9f072e941a38e5b09b61c0c3b584b31de5396e5d283471cb53dbe2868f6d806e1022631c4e518c53da6105833f00de1cba7b3c4ef1b393d763528b5a9e0b1fa453d4ee988c2038402b4ee7896a206a75ec4ad09f22672722c91111263b2c2f94e098946141c2e24de98ca6054c30c4c998d7232626e6c3290fba1f7c2d08a6d0f2629c43888d8f900229d26b9c3290fbd358e39383270fb935863d98d8e9a8b27cc006800b001e251a688c2310eb5331e6578aa70fe62c5a657c7e70ffe2aa235ec04912661af24bdc6e912f5322e774853698b7293452d862d078631a43758a5898771edc4594be9872625925cec36d1c8900160028ebc860700141814b65800a3b9a5afc0051b992d5e0028d62969300146b94069800a01a259fc0051ac1019e002806680d70014035402d800a00b2017c005005d261600289848dc3001437049db800a3442417c005105d272e0028d44938b001461d4641800a19024dec00517d126e60028b5680af001402b49b5800a2d7a4b7c005167d190e0028b648b670214040896e809b1ba4342404b896e013c026804b139626d4032806100c6281c25885b30b062e7426e878d010a01fc28880911372136c4f989bd08120e142648bd712a61e64663864313f627ac1428c5a937b02441ee84b1173a1e3403a89810c421e6463089530a8e152c4078bd711fa13241b689bd058a1f343bd86a3141e009c4c189eb1742196450949bd80ea26041298259047a260c6ca49b9810a01fc475888117ae256c2648799070a32ba4dac06500c2018c50384b10b062e7426e878d010601fc1dc84db1102256c3cc8cc70c42322a4d6c00513b526a606b80bc9343074c0dc499d9166254c3cc499981ba04024cac7ef12692646403894293070e541c68b48883b) (ReplayFast.packedGroup 6 0x2d7e05282c284331f743c98a7116be08643ef8cc515fa1c643af85a115c609841438cd3900a2a7a662c79304322d7c53887df10022b8c2d0875f0412097c1438a2699531edc66248c189562302621c4ad1951278633c89e0923f1ab448f472b8f1e310a394c72900e21caa668c4b11b1933162568e66997318fc73c4073803e01ca4c1c01f130532a611d8eb8994b007c6dc4ca38c5e3f02366c7931cb5107e20f86cc994313947c94c9d84763c8264bc4ef1dc932264d78dac9907174c7d04c8184d63e32636c7911e8931ae31c8e628a8b1edc2a249578c52255a633c3751b0d0de61bc8d8898cb1ecc6d44c59890a349a624c6451ad9310e2ec8ca4983b18a47104b358c5a2cd2605c5d31eb92eb638a8de89757138c6554b958e36187a5bec2851e212da61008df49343045c4d04b5f8eba288c5adc4850fbd288e3ee875d84321e4c3ae8a71066e0c9419a8a9f0ebe288c3ed859f100a2b8a513c803153d288e19b83350ebe0c9454f871710062bf23afc04b001a002c00788f48ebb08643ae875f0e4a1c9c3888d4514ea373450fc80314c9283e2728f208ebf1de43ae8a470eee29a43ba8a6f0432283c3af8a1781da1f6a3afc7630ebe280c4aa83270c32299432b865505ba28ac533826b19a1283e10c8a1314ea1f6c2cf8a0b900229b23aec77904320cdc19283350eba285c5078a0b1495283e5018a130ef2283c50dc80314b5285e19b8725092625543ce8262941f1dd45018a13142e283c4018af2942f1ddc4018ac894271f6c32784810c2d283e5078a130c9e200c51f4a0f85ba1d8c3af826b19a2200c50786170c9e195455b4a0b8eea2a74517812913fe1c945058a138c2e283e24087da94171c943ba8a9d0eee2a5c10c87610ebe188432a87db152a167c2d1839309c22a6c69b8c7c93ff012c006800b001e252210cc7930f1a27ec4ff82190eea1ddc3b9877915ee2b345808a5f04c20c9455387630ebe0cdc19a832f15220b1c3ae8a4304d6334455d8655092620665ca8a028927012c392849312aa18723aec04b02aa195c40c4219809627fc3c689fb0f262bfc589877b0efe2bd452e8a0b157230bc5528a0f06160cdc1978a8f04322df4586875d1482196440ccc21092618723aec2c715ea1d8c3af875d0252259c4e78895111e2dc45e088190be20aa458386a303321c6c34d42198f1a0cbc5478337154a1e4c57f814312aa27dc39283d10252397c4b386171a3e225431082191619283e3c689fb13fe0982505c78d16261dfc52e877d15961dec57a875f141604a431f8ba31b16245a505c78d0f2627fc4fd89f704c527fe3c689fb0f2627fc57f8b130ef61df43bf8af5159629745078ab91416284c52089f7050a2a941638c73151d283e3c6879315fe283c509c1670efe29743be8acb0ef62bd414a832518923e6c7808895160e2c345b889cf1031283e025878d0f262bfc52089f70cb2187430c8493066e099a505c2690ec63caa501c04b0016003c006898493ff012c134878d13f61e4c3b087750eee1dcc14182890f3e1e7457b8acd1602297c521803709ca3124048889717c22f8c55d84c9070a102c4ff833704ba124c30c49ff8fba185630a826693f729e43b98a7693ef29040aa8afe92ab012c4aa49f3801a2d7a42ac85511cd27be08e83850bfd27ae4a988fd197924662ed83c70c0d243e192825e91d3154c68648e5878638d2042c78f0b1a0f0c1f18e5b1185012e0428a2300963f3a45dc5db1b31209e197825e8f9700cc6058cde8a071bcc716410b802602f2042c8e500963f52041c1170275018e0db869a80c32f5c40787ca809f203c47e8ecc8097283c513804b1416013c51187fd143e201467c404f80c22dc44ac804f1426012c5058773143e140c31288e9177101860318a2300c2012c6368a0a80ff1c2c032c31f0fb9018e3be80618bc6020c487804b1416280c27b88bb1436283c5138083009e284c2e88773143e23a4312878b0f32254c47e8cc5010a01fc41389ff00c217bc0858385081e19ac4f58c5519a501865078a27198a285c031806100ca1a8c63287cd0cd61dfc16289eb19023872413c04b1416280c27b8083009e284c2e88773143e23a4312878b0f32254c47e8bd700c601840328c4f07261a8c3e6877f058a3874048887704a5020e50188bb1436013c50985d1141e289c51188e5104e020c31086671f8e17ba041ca0f144e178c04280830eb21c2c60e48e5809631ac50548bb9176288c0258ca291773f4402588e482e322ec1cb404f8096282c48c89ff02e2287c5b4804e8f9734e4262404f82e2287c5d6891913fe283c51385e30096282c0278711188505c60b8877913dd05c65d58a1f1972283c51389f70e3624644ff8bab143e195430b83b91906286c3e58bad14062d6c13881290c72312c633876d0be227cc48b8c5900ba05c44fd4c67895602440258a0b09ee095444783471e86136a5d5ca0f144e27dc38d8bad0096282c48c89ff0bc61e540278b698ca2310a027c04b010a01fc0278617079e143c1da840e93ef2eb448c89ff141e289c0258a0b142e27dc50f8b6913d619645d58c4293ef178c042807f009e195408589f7081d2da6138804b14162eb450184f7123227fc31e8b69122e2dc444c895918921e625d6c91913fe283c513804b141602140418777143e201c5d68a1a96d3)) (q (ReplayFast.packedGroup 6 0x185c24089549e57077c15d4ee187861be46644b67809610c421480b30176015c5b380689c4b387419a8a4685470a8c15e8a48984b174425587590eae188433386a3149a13841c98fb318b92d7e143825e94472d7c52445c3890a168438c8e1c80c31de43ba87770ee6297c03085c3149a30945118485198a38741058f2b1dc2298438c8a5b1006292c7128f5d84be291a770c04b0a161fb43f48a4b14b6199c2518f3b052200dc4c04c258096142c2d080e7184a29843f48a5b1dae199c2518ee094471de42e18a4d00c21dcc52f8a230ef21dcc52f8f5d14c2167c3ee8e1d03fa0c9c525880314b6199c6904f5d8096142c3f687e91496296c3338f3b1a420a4411480371aea3872511c50b0b4229843f687e91496296c7128f3a8b8701842c187770ef2293c255877314be1dd452a83dd09c20e4c2e18f5d1f1a295c5118f93077212041ea84db070223ac5eb889d0d1e13143b2876d0ba614fc3e0854914b22944350859d0a76066470e80a5055e06d45244f938ef21dcc52f86170c3e193c52d87e914c2167c2d089550fb9288e3bc8791144629827c6c39309c212ac2e88c5d0d1e23aa7aec39309c2160c25586e91eba295c2e88d9c9ebb12147958e1d0b4216745308a510fd2152452d896d0e12238c52c8b7113bf174c4ef4f2b8e2a1c9c731ca5b0fd22982612c5a101da039c53087ed0fd2292c6128a5a8b8701843bc877314be1dd452a863f0c4e18dc5148a5714b62eb42e184850e22387453080ed01ce1fb45258c25852230922e1c7790eea29543138a570c7e28a43108c21148d018602587790ee6297c3bb8a4f0eea29547318a610fda1fa45258a5b1e4229340308ed914ae193c30c8f2b0c7e28a47d282910462053c3d187590b8600e41b4819703c604fa795c7790eea29543bb8a4f0ee6297c7318a610fda292c3f48a5b1e42293476c8a5700c2193c30b83b9072613842558f2b17ae1a3c26285d30a7e152452c8a510a6a3d162178f4388620f52795c8c507ce0f8c2448759046200cc5144ed9872613843c884ab0ba20f0c313868f11d6246c62e87d10c0d1a3e4078bd70bde1ef426240618eea1de452a8777149e3c84526839309c21dcc52f87910dd23b647a28f2b09121d1c0308a570ba20f0c313868e80c31dd43bc8a550eee293c7908a4d07261dcc52f87090e2a296470e86a901f60d9c3cf82910b9228a429f863f1b8e01844624f2b80961e443bc877314be1e9476c877514aa1ddc5278f21149a0e4c2708f2b0f361e7c01c8f4301f6172c1b183670a7e0b14118896d1452238c47088c912d232843e18a570d521c2452c4f43949a3d143748e1d198a1c5438781ff032a295c52c8bc507863d0a7a2c6e90e261c3452b8a590786189c7a1c6a919913cae1c984e10b9a171407d853f12da23745d28f431c3a1c4c3868f2a9e871c543878f2b94ae29641e186270e553c8602586670946142c79d85c505223b8601b8ee1081a0df42544ed98ef21dcc52f8777149e1dd452a820b1db238741918a469db31ba438984790e1a295c52c86a91db22934788c39307863b963138cc89db3142c79d8ecd86a6173275cc4ab09c23142736c6671cd9398e3bc877314be1f7c3ed8e6314b6200c73cca4b064a291a736c50b0809398e10587791cc5399e3bc87db0fbe1c64731c7171c87390c70e4e5b88a610d2721c337148d38d65438129145927264e48a2a9c5b14f429a80d90179388602885809beb2a343598a869bd3189c3118ab69a6f174469b4dcd99a62b8a69bc6070c52188c51f43f59a6e2b042a48ad087e30fc41fa84629b7312bc0918b4c9b5b21a429e853501b211742c04d8b8f6633be7058cee9a4f054412f4cff809606d441740df81be0c2267cc77319fe2bac580877515ee17443bc8a5f0eee2b3410c8cf91a4e1f743ef84850e161c645848cf30b4a12ac56e85410f66362c6d4c86717c636ca6c5c77319e603ac3bc8a5f047629e45488d8984ce098414482c302320582693c77315d61dd457b85d10f2a27ec1858773144226fc3bc8a5f0eee2b3419b8325066a0cbc6798aa715221c5c163823b0fb6160c2d1847d09562b742a087b70ee221944468da305522c240cc86a099f31dcc67f8aeb0ef2297c5878a791a4e36a467c8325065e362a67cc77319fe2bac5878cf914f2349c6d482c51b1a1de452f826702c234ac1308a91050e3622693c28904c21dcc6934da98ee633fc5758b0f14f2349c3ba877315ee1de452f8a43025233e410c8b01161e29e46c686230fba1f7c374872104ce33cc0a1816101d6240c08c826112360b0c13488fd197a2a426c6c3351b0d362e55382c7152136261638aa69b0f1c8c3ee468f8d1e181a6b6c4df0956188c1e18393091a390c62e4cf98f2a35b43ee87df090a1cb41048cf89adb1dcc5878cff15d61e5469389fa9a73082c3964d27864a20345534cff80961dcc580877515ee17443bc8a5f0eee2b3410c84ab19fa33fc3ed820b1a4e2e2c67987210e2e11e45848b0f0d4a188c53c8325065e2a9c548823b0f6a32047618a43070a0e4c55d850b0cda1012693c795066e27ea686cc0712cd33fe3b987950b3e03b4679833513f533f63ca87dd0fbe167c2d08cc519f3099c4fd4cf380960034007800b128933ae205840d08ae0ed210cc75d043133560fe8194998b08244f9c04b13e5) (ReplayFast.packedGroup 6 0x29840308a5d148e03b4192833514963874405859f14a51e2e3bd8a550efa293c1a58a6100c229743ef87dd090a1ba44108a5309ea201c52d87190e22387452b878b0c4a291c7d9826704d2050c3cc8bd11205226e335875a90430d2c53087dd0fbe12142d08cc51f9d1e2611187568b870d2c53087df0b861f721a9c5d313390d2e0308a5d05471e243f387ef0fe21fcc52f8a5b14a6292c3be877b149e29544108a570ba218941a5889b02d209a47aa87cd0a7e158c52884ad1fba0d4c27e8bb91eba254c3ea88b111663a8c05282a29fbb012c1a5882114ae226c0b482691eaa1f344ed822f0efa293c0308a5d06ca0c2c2718f5d80961df4527834b1042295c44d816904d23d543e6856314a2276c117877b14aa018452e86250f1227b44c58bb912a625644a88bd716822f4c7ee8393071a29342518fe30eb61ba433589030fae28a42c98d989eab012c3bd8a5500c2297431285d10efa293c3c489ed13161a8c36286410f8a296406180fd0df23d7449486850d0e3f945dc895312b2203c5a08c8d1742240c30381c103de3d527f2c4dd09f23b5c5264f5d922202846278799149a137476b416980960d2c44d877b14aa018452e882114ae18943c48f5d0b063f943e686a30d8a190452c80fd0df20da41b182310e9a0c2c51485cf0fae13744ba8911123a02845d0890302d21e627f2c04b13b616dc7f0c22f06d1226e3d687af14b2226c5284f5d86963f843e68f5d0ac61ebc5284fe1809619043e280fd0b961d341b44f5d80960d2c3bd8a5500c229744108a570c4a17443be8a4f0f1227b44c587cd0ac6276c528822f095a0da47f283610b820c2c7f1875b09fa1ba41058e1d08ca164465187d718d229344ba83c70cd624745148d9912050d2e025877b14aa018452e882114ae18942e8877d149e1e244f6898b05da1f243e389bd149210e425087b1069603ec1a7835b06b21d6c3ab84fd0dd23d742e28a4704be050c662890308fe246c2318535101e2f5c1c283ff14a217bc2f983b3095a072c1b588b3098a132411f80cf16953d762428cc51eb90d2e02589bd09421f1c3e4877b14aa018452e882114ae18943c485cb0b9e13747f087570dd212147f3826906962ee44ac8b411206050c7e74fe786ce3f941058e1c9fc3012c4de84a10f92173c2e587c70ef60184114823106ae291c7d98e1d090a11f47e8846307fe19d2410c04b10421c543898e1d01f63f8411787410e8e276c3e685cb06ae3ecc5234fe190421c543898e1d01f63f947f08a4d0ca2128c3ad87c70f8a0d9407685ca9fcb012c07d836906ce1f244de80ed1a8d3f86025877b14aa018452e863b0efa293c1c984f910421c2452c85d30f1209a43cc8953101e2f5c2f786a31fba1f344de834b09421d6c3088fce9fbb14fc2b18fdc9043012c3bd8a550efa293c0308a5d0f1220843108651149a13e47f086a30d8a1f1c320874b14b203f42e98369189e09a45e64fe180c229743c4877d149e20843288a4d09f21dec52a83931fc23f8c3ab87cd06b614442e74fe380961f1474f89da9fc3012c310874909421d3c4de87cd0a7e158c2e08a5106d212b413484c51fbf22943cc482180961dec52a877d149e018452e861707723f4435187c70c821f1407e86c514b212ac27185d31fbe12242518a4d072618ec4108c4e9fbf185c1dc806114ba1d642e582310b063e4c51484db06c618f4440826912b61e627e8c04b0ea61d4411784a113b626f43e64fc192d223844b64a138d4612243a84981930206260258189006d01863bc8a1314b201847e08a5b10a63f4270fc4731c3d3f7626284ad14a13f6e07185ca9f9f099c5234a1b8f361712030c779142629643b98a5f00c212147e78e1d1436291c7ebc2871f653f3e391870f1cc53e863f48a5a94371de4525877314be3e8450d4fb381da09827d0c0610ef2284c52c877314be1c2c7b7c7ed14c1399e0e882329c4f1e741b34a23809616ec07e89cb0ead01863bc877314be01847e78a6080c31de45098a5914461f747138a4d1cce1b1c7b7877900c2294c3b98fdb14bd3dbe025866701da01843bc8a1314b21ddc3ba831f064e387424084771aaa31641a88231002a1e8c1da8f6e9ccf03b43bc8a1314b21a6434d847d04063872713c77914461f747128a571f42160c3bb8a4f0eea20b452a4e258c9e3e4a511c7791f66296a509c7791fae399c0308a531f423f0452d877314be1dd452a86a90f4e284c24287190fb238740738a230f8620141628e271495288e3bc8e671fae12147e08a5b0e3238742d28a510fb21ba43b98a5f0eea295435485d30f4e25ac4b1892b144630960cc868694271de47eb8e670fba03b4712804b0ef23f5c733806114a61ddc5278fa10b063f0452d86790ee6297c3ba8a55090211dc5098a57105a309452686670ea20774372805708be102401b82311fb720145254e678ef23f0452d8e671fad3f6607180fe904320841f14ee587263b927ebc7791fa33f445304fd582ba18627e8c7790ee6297c7e7c0610fd6294a7e3c8b31f8725cc3eb4a238eee1de452784ad1f42160c3b98a5f0eea295435485d30f4e27b44c588a11ac2288c7514fa18ef21dcc52f8777149e154c7d04fc18ef21dcc52f80611002294a7d9c7790ee6297c40188010fba292c52980ed064e167c70e4fa180c2294a7c9c0ed0c32))) (q (q (ReplayFast.packedGroup 6 0x108423f847300ae1df474f8ff6a22b2e144f14e139c262c1a889caf10df22bba888c5a31711058e874801502c6199c32d83b282c717e40b1510f86323fde8518ff682c743a400a83b510d20ecc02a84570ca219ac0b1510d96262bac4058aa682c701c429d8535057216642d1848502c6046c0a0910b8efe44268849107a20e2c4c3f88aeaa2132bb458a87fd162d058e0b18319220543b687691078fce1fac5745105960e278457a510384661d5a876caed0ffa2c52874d0e90eee43b287dcb170b1a2baa876d0e90eea43a48708015076a21a41d9805508ae0fbc32a866d21f643b2880c7f515d543fe6728af10bb22bba87dc5990a760ae487d8779028143ee03890faa1f343e458887eb15cd43ee08d816306321dcc87d90fd961e2cdc58b50fba1ea43e659b90f790022bb287acb110fda2a8a879c7a50f4e2c2a874c5f921d123a657688e9159d34663c98d18a1db3e3c3948486a1d3005464590ed084214cc23983b107fe171487490f18efa434a877c58d15d143b6874877d0a6a166486944e995da13a458a4045808a17ba874c86921d143ae2c68ae0a1d314d429d8599056a1f3486950e7961e2c5c3f78b12a1cb2b3c56487ef1595438e7408a32a1c3168c29a90df88fe1f6a86ec8690a69436e4018801153543663c98a70a1ab0c7c19790d521af2c3c5538809162543568078a769417282c53a50d3a0222c3c589880715d543462a98a9aa19f1e3453b50cd8efa17e41da50cb88ae0eba864c26904c63512863c05708522cfa862c2070679430e580854915a943061e184ab07c6232c43350bf80a6015418350bd8f1a42ee27e8798a173249c48d50b78f1a09d43178798a16b051c37e8608a0fb003483e50b388ae11742e74cef8bb233ba858c22506420d9a857c2310ca606526dccba3099a36e426250ad93720bf42b78563049e0c6405c90ab82020d92854cc8b188e14ea853c77b162d42963ab875103f2074432f8232a14732bc55287ed16294286258858509d2136a84fc13504b542763268618a137029c5a5509981d60b0c6a481d50375425e2a08db2a12b1c643ee509382a2099a848c335066e003a847c59f0fb540a639290289e971c447a5508d812229f46218aa6a0ff380483f508b998a18726b4cd6906c942260aa9087850a098a842c9bd0f99420e3fd8b10a10307f43ab507f81da1214105907d8016003c49a4e01890a03b4105800c81e703cc7004bbd864625545de507b9552202458850798eb21d440ee823290d721ac41d50778e221f8268ec2811a3941d606d80fea0e70a0482d5071901627fa837cebf00160034836c807002d3d4e3ff8b0087d70f9c7a983ea846f06540c981d9046d349e1408d26a0d718640ae8818a0d311d41ea506782ba0cd412f4fef8b3a3fba832c4ab0f22330a831c29106c20d8c11580dd00ad3cd632287989cdf1c0479a4445888a39ba830c6531a21417e19487dca0bb1be42ec8ca2a0b7055413142f985f20bdc02b50598a6e14d4059842900ad415e4b08b68a0ab0a2401b4d4385e6350a829c27b14c93b262e78ec90b8941463da87b31505413e740904d97aa25c22bac5751395412e4b385d1180d41261948f22a08f00dc20341b383660032822c34f0fb2172a821c2eb05d2015a820c64b103140fe17a82f300ad40f62098b58a0770c6412f50398e1a1c3c0055037a06e28e43188aeea06f189431e8a3aa06b2bdc31e8a429dd32ba42a08ada8097012c774400580960012181c04b06052d960258b6496af012c5ab4b4980962d2259fc04b167d0036025800c8017012c005400f8096003a370c04b0dc133a60258ce893b7012c4ed482f809620ba4e5c04b1395271602589c48c83012c3204c3d809630f24dec04b137926e602589b8806f012c01b4039809600e25c5c04b1715015e0258056936b012c4da496f809625ba321c04b0c8540ce8188af70ee62bd2818c77b0eea2c4a817c06114ba1e0c57a502d8c4a04ac5d081cd04a140ae328871320530f4430d5027809627cc005800f001a00bc30d50258ba218942f75023809615ac2b380569f93174c7e4502183be04fa70bc04b001e385a67dc04b0b46169467d501f8fba40766628266a03717242e6845901290bc602582f0a033078c0f0825a9edb012c32a8f6ca02f012c4b7869aa02b012c02b89b9084a14d2809c04b05ea0bcc15a8057137210a429c4e198096003c70c5011a0221fec3fe8ae6a0232ba44008b0ca01f1fec3ff8aa29a9303b46a4500d8412057a805c01300220ed402a813ea013012c2b8857500ad401e3fb8aa6a00b159c29d5003a0062c5c3d48adea0071e943d78adca0032b6c3d78b149fff1a7c34c820503713ff6025800d0016003c46a4ffb840606e27fccaa10fe62c1a7fbccc716253fd653e87f3151d3fce33687a29f3f0a447cf4ff188f60e04219442d802a10b40dd4fef809610a402b8565015e14da7f6c6570c313fae39387e490ff191c30c481f903e21fa7f4c0d30b953f9e05982c09fcb03b47eec0e90a6d3f3e13d8a4a9ebb08c46aa4f55866e0cd470e4e79895a22ca721c87918ed208605485288f17018452e834b14c21e2c52f87ff0ff61ff45258a5b14a6170e2e18329064e3c1c70e478b869629843c588210fb6082c73c8a5b1712390a73cc78b069629840308a5d101239e2410c78b0696) (ReplayFast.packedGroup 6 0x383e0388338982b058c86e8fe5182a42a405d877d22ba14d4707831b063e1ddc8848599235241f2707d0dd182a058c85480bb22ba14d42c182b50efa02cc15c8fe506160e148cf915b067a383c86281fd00d20df41ce83a100ae079430f8d1b023a45043108a7b14f244843f68975231546be37c87d6a2b70cc48ad519f86560cbc8cf8599233b41f467987ed13fd4576623837f00d5305686e877d21ba30548ae877721cd38d671a8a48a2bb43743bb8fe5182a457419f80710416081c0fe875707f6467468d83850c4229ec8d091ad95ea2c1c5898ab915fe3b863548ee0a3431f9c53c519d87de187a8aed1a122ba305486e8fe506421ddc8ce8599235741f400591a999e6469e3f38e16a33b43748d08e09233946965e890b6a3472be458b8abd16423eec58151a1982a43748cfc7772211467672b8534a32b0294899515d982a43743bb8ff687df0fbc8ae518b8fae2a8437c8a9ea2bb0df41ea51058fce441286fcb090df22c0260acd1721ba058c18583850c4242a405280e921be168c3ec859b21d24574007800b1ffa33cc48588f30d52174c2f7890d17821e143c58019182945760fe833522a70c9c3ab9166a1b7436c89dcaa3100a2b9a887ca5b1006292a874c3fb08ae129286fc53521be311a86ec86921d243748a987cca1bb44ec8748869224a058c8ae918b21ba443c8ca919c9e6f195c79b519d94f643f453c85990fd246460058016a21f457488790dd10d244948c89195801e166487e519187661954336879d1ec9463e4a28efd1269462e874913b221e4574434912522c6188433386690c9e0ecc1db800f00aa14d42cc84850b061d5c119831914f229ec8bcc7eb22f22b02887d15d10d2449488790dd223635128bac945126a45a63f38940a21f443c8aec869224a0cbc8adcb3b1a8944ee87488690416081c18d833103fa0cac29d82b50f9a44ea591cb2314ed44ee8b18731070a456c8ae86670ca219ac89d515b8c421d5c30f915b16162c448b58b03157a24345d28b34a1d321a4892916322ea46448c7833b21d245a44c483ff231614d4242919523371dcc59bd197166e2c348ccc7f115cd465e5888aed100e2c528cac757069a1f328c7c869224a463a8c8c869224a46448749169131214d48c9c5992236199c87e519190d2463e59d918d8a762626007800b13120ed287bcb1721ee2c428c4c3c320c945e63f58aaf15c63e345705175a2c621a4038806d0a7614d48b483ff22ea45e48c485a923171f341a785cea31301b4434853b021645d28c3d1870f621eb4545518795261ed458551858f1a1e4458a51818f1a2bfc3c78b14a2f301b4193810b8f9a1dfc68780d702160ed28bac8690a7614d48ba917923020c848ac918394f245b63f48a74a1cf439c841d08322da2c5289ec08722794606434853b0a6a45e4036807110d214ec8b483ff0a6a458c2d485cf22ff034c07f51799a2e01b48b4830b066a0c9c2cd90d30caa45e48becb0f154e20345755179a1b243fc052917900c2298c6818c1522f722343b85179a25a12ac8bbc803152d345e68b8a910f6a2c228bac1fd0416458c3ab517395f22b3c55e8f8d1605398657b8b091cc22c3a8b8c06d22df01c42d4516d8fd22c328b5c9e3162d45a61d983b7002626228b1c3fb08ae0eda891c4570ead1cc61f7837d0765058e0b18fe5001a448c39885fb22c51cc689181630e623f9400683310efa0c6c0fe820b002a45a48b59007a286401c58b5143a1ea450a8b5c6670eae115c1d85169a2461cc43be81631fca0034198831b1fed448e0b18fe5001a080c4aa91230bf6046a8b3ca7921b629d2841c7e72105448e8a487310eee448a8acd1592289448e398806d040e080c08d8011224607f485480bd01ae034c028877d0f0a05040c383691fed459607e8056a2b30c8453d5157939a456457b5123a292058c0fe820b00da1cc400a8011188e42a429a80bd0b36014c3be83b107f61d5c3bb90d28e63058c00a912322ae17ec8af9163001a02e40768539188e10a40db83af0d36192c32e8730a2c7081c8b0c1b10235457e19883330019455e8918163002a0ed443483b300a6115c1ff91570a69457653d915ba1ea401e8038b0ea1eb1fa487a515996121a94587515781da0034198831b1d9216a28aac2b50f99454e15a853aa2a32bf43fb8a9ea29f2c5c57c8acf164225928a0d0f32281448e2fc9122a29b27643d88a90a297094c0488a68a293082c101869aa28f166c8695123802a0ed443480532245451658b91439552200c5885141a2322c5a89fc4e3159d44ee3ab8670a247448c892c0ed01d214e2891c0112245438619b83350019058e0b1912521c244ec1ff83fb00de004464580bd01a61df43bb911b0b8e442289ec0d5017944ee2fc806f02c6005400883b100a602f464551399a322c0c40b8abca26f1fac570513594a61fac530513384763052898ca5714b22cd452651258bf24492897c4ab14d144b62558ac8a2572b244488a5aa1fb43e487e512989562a02893c78d0f262bfa892c16300de21a40088015076a014c891c0bd0a7543a6434853a82c7058c3bb90e8a24343fc488891d0be6447288fd0ff222d44765788aef15620f0c39551178be6278452c8129147943a60b1877d21d2444488b911b8b32442288cc7a50f5a2c2288bd0e902c6322c88880b30a6a)) (q (ReplayFast.packedGroup 6 0x1be458240a18142134c0b19167135a0cec1be837f052a028422e83b722c6199c336865504721ca415c80510ee61604803831b001e166424342b99372015c2b290fc84730054198831f23be08e429e80d905720ad402b81e50ef204f28f1cebf13fe203400b51678bf2028422e829521ae058c1da855f0ad243f4197831f22cd435e32d866707610a562fc8294a1ab080c0fe81e4852b028414a916f21a926b61bf869f22922c9c15c853d01da26b286ac0a1052a058c29f83850c4243542b18b37065e0c7c8678b190efe1e2c59190d7201e454a86ac163052a435487351df8662168c007429581420a542b481630abe478c8844295a3be0dfc0b180a123de26e414a8f65835e1a7a14ad1ef02c602844dc82f308ba0edc335865122c6477c1be837f002a0cec14a831b1d3e003c3bf8485027a14f415c91e6852b4794840833d002a1dfc14a8f64a3df028422e83b70ca2058c8ef837f06fa458c8f291810cd614fc1c286211fee0c648f6ca771ae247ac3f391e9159947ae56791e989fa403a8f3c1e521021d14243800ea3cb0cc4199800f0b461c5c24351df8142477c2b4855f23ca442219dc0ed067544368f0910ca3cb02848ef855f02c615a48f1c31f065e29e48f0d1e1154a201457451e18ffa1ffc54d51df814247762fc84a8982b004c2188c1482c717e40b151dba3b6477457387f7153547763fa87f91545476e5768b11101a2aa28ecca451c8e29828ebc7f30fde2a8a8eac56500ad474e5eb896ca3a312ac56651cf89c225b28e6cacb157213848e5cacb151e2c1c57f8a5d095625b42ec823b1d1146c63f38a61148a2b3c139900e96bb1f9c5498b0314c22af4567809104ea2d7485b4e6180de39828c9cb0915762c0459a8b0ea2a72ba4586880d1549435e5648ac1101a2a5a807cfdf12d9356686b8ce3a01e2c344018aa489ab1fec564912d18c2296a0b1c0a102c6338c076852d2396135459389ad890a003a26ac1630142338c29691cb01da46c48118d590ad213542af852f08ba0ec41fd9153135a15a42af80ed0b46464a8d9ceed19e5454e0768d590cce454c4d6c0891359454e07687d90b463a7c8a98338a36312a400a8c59001d35660d68d590019469e074808900cd338e05084d319c5464e679800b1dda3afa8b7c5690abe434a8acc2d3059a292a8a9c337066a33cc0058ebf0ffa385a8a8d149067d058e05084d302c542061059080a287449457587f9154d44963f687eb15353f762b48efd8abe4422730c071067d218e67991d519f50e9630f90fe867701bc0748c470a79058e050838510d21cc48b184a90026058c1d2853d0ee6188443180ed0ac626e4730800f0676121474f8b369cc303b42b1916e90c703b42b189b90a7e1f642d1800f2122255410181fd064e187c87f90d90f921dfc0f2811d0f161dcc58c8b2310c62b2c57a8d1b895631f2431c79912a6203c5eb85f312da2b0a1d2c0a108ba0edc254916310d20e141d28efd01da218c8c9800e90c7160c68b830b0c42473c333865522b243fc68d8fdd161e39844318b009fbb450c3f4832114e9346e68d878f0642454277ec0a119c721a42548013182b058c29e49a595ca31d457043a58026058c29e80ed0fb2168c2cd800f212207f48a9416381b203a405e40a18bf226943be8fdd134a3f940508ce323a2472460a8163074a0e7449a894522d2199c77e43a59cae0e927fdc91d13253f767f280a119c6474419791b099c726947f280a1182a058c41a8b830a6a01a40358e570efa33cc67189350fd2005c33391a699c7058c60a80a1170620d4034806b1fca0cbc6a249a58142305443483a58d3e0ae429d40a181421dec0508fdd074a058c1d58fe5182a45241d68ce318b2002c4a289a51fba3f9460a80a12292058c1d283ab075a338c62c800b0fb2166c34d90e91d7e06e40e887571dd9338e8a485370a6a356c05e842f00a2034c7fd877d0d36251489289350fce250432d8ce2a24b356c29a842f0e16025400b85cb10023afa7eecc15014245240b18fdd01da3164007800b224a198432e801723661dec67951b381da46ae00587fb1c2d3f7660a80a12292058c41a91250cc219747ee8d5b0ef646aa6adcd5b001546ae4a28f13128144968d991cd075d028660a8163224a1df48e88163182a44947f280a10eee474c29a842f2355474e8e88163182a44947f280a1134b1ddc8b440a1a3a2058c60a91251fca0c2c59e89551ffa003c0058cf30f5600bc5ca875f0f0a1ddc268878b1c2e006486482d30142166c8e940a18c4238b429b8e57014a02f41fd82ab01a6227c2e380a1134a2ee28eac00f23a71ff475f51d1a29230525aec23b16b9473e0fe820b0eae439a892c869224a472c8e78c590a69473e434918ca39b01547ff51cb84161a628aecb8322ba14d28e4c00b08fa3ef28e3c9351296242c48091bb11e947163ff8cf2a3873a7c02b48e5956a28f44728afaa38345b453d51bfa30629ea8dec7e716122b345808abb237712ac82e5169a212166483e800f001645a467951b98e5e280a8dbc4ed09c62aaa8dad19f159d380e7018a60a36711441bf83aea363168c6a251a9951e297411d82aaa33f138455e518b96162af45888b03078612ac2ec86eb18d130562fc8c14a2b72a5454f8b351545448611d82c70555437658b878f1601431655487ff1629) (ReplayFast.packedGroup 6 0xed492883b322c649348ba805324aa3b5c17391f10576025c2cc825b06ba1d5c1028732a4ab49347fb52539dbe1caa8bacf8f22e949462fc877f22c64934873524f8172167429c5161a2c20032926c59b0b89492e38590c6a49302e407f4efb8bf221a2085c10b0ee63bea923c64f21f949063f58a6ca157057412f4efb82161ddc0858efb0766199c85580a124820a6c8df524182163bec1d986672481462e8c58acea48342ac8034cf5a41e3ddc67a4efb8eea042a724cefb1c9142ae92090aaa48b192432a92438eee0eca920c773021542ae0858777215527264b48893139148fe542880514f93abe0948eaf12cd48e65058a78a15702840858f150bf20ed41d9805300aa199c33692390ef21f7c3ee90bf0b4a3c64855523d8956137c63e523b94662a5c52786b3190148e678a917da1b645f24ebcbd7242102165748ab913ae0212637cb01161e2bac6378aba9a9b45646a68a48a46f338c91acbb514ed135626a9210821717e4085523394ee468453d52318956382a629cb0114862aec52f8b090df21764276827318a53dee5848ae51ef62b1a8e3c00d0016471a917d18115262c545858b171606291455e91b52446298411d82731e9e254c79a522d93e609927dccb03159e2af48da922309923ee446e522b8df229ca914ca91150a154c540522792b223246e35225a1de2c52911c4ab159d4296852869aa4431fac5424ddb8b3a14dc6ed80e30e86172a7edc59d1fb614e290fc22b06c93dde2178f76a43b06a490dc22103c93dd62178f74a43329841378aa8a3e7172c06991f2a42710bc8fdc5990a6944ae29b853b0b46311a872cae313262aba5a7cb4f15cd38462ed8e10a1772b044488a52a01713c42728aca834b0abc15581f1034939563d591fa9c6f169405087de9a9b0b7453e4ce78e161f824c4c0d71a9921ae5338c5d14e1171e5338e5514e110063fe8cf2825b21ac0964239940635944c2410b8b8e26b40858b451c65042e08585c70efa26b41da886900a6015429d80bd00223ffa085c5c7135a1ee411c80a10c4238dc085859b0b32461c62391850a761df487284010ce243fc3bf909306961e2c73d895313f609d485d44018f720e1431083b321ca262432c877f1ec21e2c3e682c513f646146bd84fd0f32339c4a9410b8b8e26b471b823901421884909866f0ce210043be83b510d2014c29d8b37017a1df43dc83850b464014893877f2126402c08587dd044a08240c6826913f6269658c879912a6203c5eb912b100e269290bca7b14ee48563f78a74a427484c11c8b36a427171c4d68e370b46311c29d877d1312358c08551f98122009a2e3c23923f2484c2e390e6a41f1a64102869e8b8f0cec2cd8b3d23ce14d429b83ff07f610a42e380e301a640149078056a42708e48695211959a224452f486d90da0522907c723241b06a434d520ba1a6166c87351f989a6482a849d09323f1134e26984a8a41708e405090e7228f451c904c7e5052a14d28f9cfd90b95459639387dc852b11fc6234239852a26b411c877d076a21a402985350a7638cc34c903913c90a5614a9165067644224ccc99906c945968f9829522ca38cc72b83ff2212481e07d8ed6a40b16748845165847202848b2870f20721c34662800d2407099c4a35165a3e60a5411c8699085221a472b84d107f6459488451ff8fce2a4a8fdc2d3055d459676b8e9f22c906ce0d9869aa3ef06b434f4ddb815e02dc6ed8056a3e70a547fb516b9cae19d438486989bb7376c0334f479e8e099a71acb0118ba2aea1a5cd03148d08e614a80a1070a188411c89ad1c6e45ac1ff83fb0ca219ac8c0877d10d214ec075834b0b9e1f34085877f058a0d641308a7b02d229dc6bd8ce712a61e6427e8a6899cf203c47e8e35197a29bc0948a2a869708e44d68e3722d61df43288295230243fc33580a1070a18848f98a7b16321dfc53b8d7b0f32254c40787f106962b846738a36a3e726b43be88690a760ed402989e5002203ac2d480711eb545ae11c877d076538de29a8b458efa21a211cc2950c4247cc11c86510cd646142c19187070a2d148b589bb143a2a3c57a8b0714822c4c57f91050d521be44868cc917a62e941e383c90fae396471b516b8fce2bdc4df8a2116022c2452186f904fa13c43cc895912a22d047c18903078e0f246cc4b45962a45ac5818a4516e2256413e84f1177108e614a91f323ee46142cc859d067602841c286210762014c22b91fb23fe194c87f82391fee08c43ab86e914f21f9c8828ab915fe2d14486520199ba1f5a11cd185234641f43748238a3ff16642ce86751fee477c8fec00d22d1477e38a91dea3f71664623859d23f619d429d900516fa3fda8fdc53b1ec240128fcc9f304cd47de14a9108a3eb2c8c52351f3852a479c884833b23e1277e3f38af513be2c1a8f8c3ff07f617128f7ca6f14e635bc4ee4e35950e2a2c71a85d30be5479e72b83b108ba14d28c6c12914bd0a560508295135a1df43ef909510d216942d1918c935b15a42544295852a0ffc1fd89ad014244343ef916723cb1c648efc2290ead459e2d185a510c5401600580bc9e4f335c1b249ad8b36171419dc55f09510ae62cd910c852b02845ff8e5707620ecc33a805308ae11748028b3b1e4e02f400587190473089c3ab40a18bf202820b1c1630dde1bb457d416395fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1be47da5123a416061c0a5837f0026028429d8e3313ca26a484980d322120ae47fb44ff955613fc56050b3844a0d9215cc59906ca08a4007418782960df41bf80a10a7638cc0598185030e17e43be91630f9a0bcc176805707360ae42d187dd001e1c9c85942b9857241ee1d88b15161a1fdc55243b1a3ae41ea15cc2b90ca60ec215cd1030c4243fc15c8674a207440c58a8aa50ff22ba2881d1030fe61fc454d510395da202c55442b98b06166400782270eae1ba415c8aff15723ed456542b9857243367fc87f3152a2a5c8dd8a9ea1674254337839b00ae0bcc3e650a9949e04a451943b187621c543ab81fb0c3d0ae655e8b032446328a0c3c14b06fe061429d80b31c660054050920b212644247fb91690452061c8ef84570b76410c1b24187a152424c8c2801522d2482c7fb82290b060e14310818722c61d5c37482b90736468c8de91ac8573482c8b48ff704520ae40508ffba0860aea0c3d0a9002a424c8b4920b1fee08a4050839d074219d402b90431ff6061c1b050a9a12600542fd83a31ff6015a849d20b0b46166c007910d21d247927fdcff722d2410c7bb4fdb83f607927dec2e91eef069c90d4eed959a2aac7708ac49c6f2bbc55891bb158536fe27c8aae934b12ac62e43b3825229021d8c00f046641b215cc1a7040a448c02b42958bb23fea0c2ce331eee483c007414b814206143b9814b0a6a114486b87df21fa47c42fc8e568297042c0c287731c6e02841c282951b7e3ef4719814b1e2a168c15c800d036234241d982ba8573242c4a2894310020ec400b414b821606143b982951b7e38cc7de80a1070a0ae492289a5200e43f43948599001a06c415d90430bf2052c33983ff21660d6c1068157237d052e112814a9acf46d48c549a59ace061247aca79248229ea15cc6211216251449a87e9002e196c333864f11e6240468c8ee111e90a56050810b134a0ae478a82950fba250c4a2870b1dd90ae60c282b91acf196c3339242876717e49228d670eee077c1d9866d02810ec6310865b0cce193c479890111ea1f7435483c30f261ba466442b98142042c4d282b91f7a463a15cc5f9030a1ddc4344185821602840c283b11fb60ae482c90a905d2356215cd20b0ef60ae27edc7cd24b2439a1d8c185021602847ed83b120b242a41748ce71fed0ec6050810b030a3f6c1d882b987f61144434877d20860ae47fb43b18142042c0c28fdb0ef60ec41fd8ff708a2410a7edcd290f9a3f6c5c18941128a1f9c67389349fb734a47ed8fbd1c6625044a280690ffa45a42cd89429fb714cc15e49a59f1e14cc92643fb8a760adc34f43b19eee042c385859b0d3643a40d790c705d6429214ac5a501762dac8e44185821638dc2fc90cd030a0a546df8e3307621f3417982ed0efa0ecc8b1866b02824944038848522050ec608582951b7e14ec0598e33030a0ec44d29181219a17e471b80a1070a18848848ff70b3200340d8822905760ba402b84570eae1ba466283fb0cd6468c8d687e716022aec52f8b0909da26568d28cec8e63256485b43fb8282046a0a5c14b04190a560c2810b219a17e405091e70a6a1cc41fd8295035626520c2c9a5021643342fc83b1014219c4337872907f6439c3e682f305da1df439891db10d23f6c2cc853b001a0adc0a5820d030a046a591c14d04be061c08d49a5a19a042c89580b9134a2c8c2d18d0900192c8e0509208934b042c89580b3017243342fc83b11c6e02841c286210ce219bc89392090b46166c00681b10576451c1798f1f00ae0e9c849878b164626948a950cd821645746df8fbd1c66250403490cd126a45a43f987cd05da2522866c10b014245746df8fbd00d638cc80f8946a0db11dc2428756932b0aec0ed87568e6314d429b84510166015a1d8c10b01420ec46a88f0d0bf2265439881b7001a2d1605c82c2932b1944329916a8e630ec439885f9021641b44ca8b451f7942a629a8451219941b61d890e70e6302847cd43ef8c8e439a1d8c5f907de19441d9877d0bf2042c1f7865123ce395c7198e370ca60ecc7de80a117fe1cc41d880550282446c8b0473180d21df48b443ef8216028439890a9017202ec1f7906ca42f1204242861ea0db1df487343efa412168c1f7906d001a1c9c11c506d8b3641b2398c5f9021638dc1da83b310d21cc402a86591f7a38cc29a814124be26548b084851966485a8b0d16102b2003292fc59b0b4641b48b08611047126464c88016a0db250c8368940a4bb29d47408a2aa4b72bf43f48b02982731bc60991929acf1f7c3ee85a31ace1cb28c6d18d1485496678a90d2a4af01a403580672371495658786ed162d493e0d58056a49b06dc1614e378f0a38da901ca9d0d522a824cac941132a005a8eec7ef14f538de8ee8e3707fe17e41d94e378ef238da8fdc553158d45d657b8efb8ffa2b8271bc5f9076638dc328877f21a617e41da805502161dfc8b180a11df63ef48ba924d1fee0b9c15d91fb00d206ea8fdc2e70576493c695811723f645828bac10b01423bec7de8f8f005a480a71bd1751c6e442a928c00d22c2359c0fd87569c6f02840858efb0efe3ef48ba9251167638dc00681b105760b9c8865251928225143fe8942a2eb17e41da805502161dfc8b183b301424944335924d22ea04ec08b82bb05ce3fda8bac10b01423bec3bf8fbd0bf2) (q (ReplayFast.packedGroup 6 0x38c036806f0ac626e405084d5164e2d443a281d5074513568b187331d3e440a1ffc56b02960e6c4dc82f32302158c29f80a1070a188415d8b1903a2440c856836104d229dc53d87f1201e2b021cdc56b0bf2042c050839b1e2a36b21cdc39b0ad6052c22e85f9076e0ed400983ff22c621a40858dad0a7a159472b439b8ad6052c22e85f9076e135433689ad076a458c4348e83021602846d6853d0aca02e402b8f650e52121c007900722e60e6a26ac56b0bf2052c22e83b500260edc1ff916310d2042c6d6853d0aca395c050814b08ba15ac2fc83b5021636b468d91270aca015c434853d0a7e0e1431080b91ace19c46ac904304562ed41b0900b04d20a2c53b8fdf09a9359e6b3800f0e321f8268dc14b08ba15ac2fc83b5021636b42b288690a7a004c1db83ff22c6346c72bc0bd01c6173268dd0e7029611742b585f910d2042c6d6856500ae3d948c083b70a7e02841c286210cd63fdc821822f20160d841348d1b04fe47b268dd0ff2302395c5658a4115ea29740948d1a9caf46c472b4fdb954a0b7452e4f7b84ce239647281609d4b15942df8ea500ad3dd62b18c129e3317041b24e57a01e2b32713cb0b0fda2a82711c22f2086329e14983608ad7042c05087df0ad51e8691689468ad71e840a5855f18261e84085814b08ba196c86b80130cce395c2af8569204615ac050853d1c46329c05e806f00da43a43998e9f2285329e8a1822f194d388e3d0865b0cce395c085853d0296117486b855f0ad2408c0508b2716a2483c386874503aa003c0718365228535a62e889929acf1c5c3f047a181421e8408587de994f410c7934989a08606bc6948789827a08bc82181e48443192432a83b68217052c22e810b0f1226b405082211e2a17e41db866d0ee616048be805101ba03844c44221829611740858789135a028460985630aca16dc80380570bf20ed42fd82211c4d304e3b990fc935b196c33383b68f131ddc08542b983aa1a7a10fd043057d042e3c4814b0572158c2b789b902161174050877b043e2cdc2d185a522ca003a10fc671043e2ba4586880d154a08ac5a7421f93ca465c2d185a5001e087c4d68b4f937a35a24f2c7ef2331277e8a989ad969e202c4d4c807154523961008fda8f131e240a582b90ac626e422e80a1220626f4117836520da388a3c4c14b0572158c4dc810b0b461694874800f073b1c643c442b98572239408542b9a416166c8c2814b08ba159402b85b7021617ec2ce89a9073a14fc05083850c42088c2fc83b70cd626b47fb82b906ce0be416282692016277c1d749ad829611742b280570a5e028476948e591ca44224d4c14b0ad2042c3d088e58b4a424a3d0cfdd02950e760858015029614b40508b511eea483c2fd800f0b4a039c1ce8fff03aa07441d143afa30a47ac58a43a386ca440a1cec5a5035e26e4884410b82960284085839d0bf226b21cec45d030e0ed41d7865d2415061e2978ed32045052e0a5837f030e1dcc29a88e502960dfc0c28187002602841ce83a31e2a44ac2d289e51352014406985f90f4219b48be898986ca3c643ee47a1a25627940298777076d0e8e1ce88e50296061c0508c1300e201b42d4877706fe004c1d191630f410e8e609807106fe004c1cf83a3012a1e86803853b13ca262406987a10b9d304e87e85fb8b321674007439d91ca052c1bf8185030e02841c286210a7638cc0598d6721fa45f43ee85a30dd2331400785fb22e645940ff915721fe0e741cd8f270cda0a4469682c51b42209c60990d9216617bc486891516e22e945f1896b1ef6329c2a990e4a1672b844008af28743456c550439b8bf6005409e8673073638f21cec39d074219cc8218cd7216545e68fd8ae49acf052c1bf853b016638cc4728583030a061c05086211e2a166400790070eee45e433686571ace2df48c15179a00e45cc3bb85fb002a0e14310813d1c7a0e6c8bc8acf16162be491191b514c2174c048914ea2f3401c3ca879d184629d43f489faa2e70b9c1469147857607e41b04f77956a28f452c8ac70956139478145fb8bf60e8c71ed0431eee015a472c8e5030e199c32d814b06fe004c3bb8e3ca22f08a41b24e3d876e014c71e498993122792472c1870ee6052c1bf8e33222e23948a39143a2862c5c57688051551451e0c3865b22e6052c1bf8e33222e193c33385830c42451c0c386690cb6052c00a866722e60dfc719911711ca193c05086210b0616a4038816122f2462e5af8a78a2e71ddc0c351178b46342400748e5830e1dcc0a5837f0b3a1664007920f0142061c78a864f0cd2199c32d8583070a18848c5877711ca445c8a3d173162d445e87f8eed16122aec566914716013bb63f68a9d152e2a7c7c68a9491cb16ec8a08d190b0608a43bc87570dd233148d1826721fe29e4472876f231e445c776890d068e13943b7886aa31f2ac47b38aee91cb43fc4729189222e243442584ab1ddb3bb45635189956213ec56148e5a1fe462488b890d122a212c46588e509563bb28c4cab115864624577518b8cb61ddc8b1879b0b9d45ae3f68a9d152e2a7c826ced91529061e0a5837f030e14d24efd123151e2c4c57a8a4114ba41344ef51238fce1e645488a5f15ee46344f5435f84620a141af418782960dfc0098187224614ec71989a90f9945768de8b0715fe2ae456585d9228f) (ReplayFast.packedGroup 6 0x3cae8848ff70946446c2b291990e1a1c3c795526f8942355a6dcd0ef1059324611d81231b723244459526d81222962935c6c5223649a681f87cca4cb0c2c1878aa524ca29da933ca850476294a932c9bd050a25fa931c07d00ee0f0c1f4515ba086456a930c15113e5497e27d8ab8a4a313844d2424b84961322924d11b248d0bde11682f6a48f08c414582f906c1446e250911a85ef0a2c17b8360a48b1aa4921c3931f75490627084c8a46713bc55c4db98726203c5eb8db8899b13342628093191d48be0d78fcb0262250290fcb8300aa0bbc09a81e50356069c29b853501721ca40358434a437395c6ab4ddb9946376c006520d8e86355a904c5110b91376e38781b2835b014402a855f17da20d46ed80bd207248346ad4131826206b40f25205826a014402a828b05f247ac90e825b1ab6025a8fec95317ae024426651fb81f6170481c8756a3db10c44b051eb81f621328f3cb0115762b341c99024a3b7036c2e54f8f88523e3a8ebc4311946388c1ff51d5816614f28e4c0b30a6d46f652e82d31f6146ee2b184a30b961f3406d92490a6d46d64948b90a3631c0c1e48606a3530c6c18e8e16a34b0cb41958e16a047408c82c51a3970a338270cc00b1c3100d646b8034a333272c8e1518fa29a1e945538cf320861c3c114831b14460d928adc2bd057602cc8ad46938f621a4a88dc6c70142446a8c1c2f922c61d14386870f19e629e407d8c9aa2e7051c3828902a2c7128c71e86c91d3d38f602b80fd1c79456e0d78056a2a71a8c2f8511b8d8e10a42b08462a22f1b142b187cd079a036c29b853501c610a44de80fea1d310a42314ce18c420e14670839a8107074c0414fff872a1ae42f74ef388be0e6a498c2ed0f9924be13986bf125e24c441f80931c562d4a746ce591dbd39ee2af8e089c2304a47e44dad81c645fa59ccbbd17ed231e57e8bcf160922ee5de8260904b13747ff85c90b8a03f4250805682971dec0a590e68fa7204c459414b82961f4c3c18b171526197455e865f148a2c548c0862114c208ec16982730f022b3c27c879912a623f48ec47d38f06052c8a68b390d86197432f91810c4222ec57f8b1314822ae452e8a8f05a644247fb8a770fa6231c52e8a8f0476328c44f897523520aa405281990d361ba438787d71c2e160c1918ef28fa729745478b1314821f543e98dad04e220926d6c4e1194f1e045654825878608ec1698a1d13761b3446e888f11861e045658dd320ca11147084443904a236c22148c784e20f0c463889311c208ec1698a1d13761e045658dd309c212ac2228e1110c922ee32e865f230218843c587e7137e28845808a43157609cc282879912b225445a08347078622ec3e887031b5a38d245dc3c30d9a264c30685951175314e169823b055107ae0a381ea96731e0c59c444387ce0fa42218490967318840a5865f0cba460459c8781245d2ce659c8c5316252ce63c08b38991739ec4a94b398fce2bfc5838a41157229745478acb0df20b4c11d8e8d123633b20a5c14b21cd0e8e8218c3683af0ba40eb82ba8297052c361865f0cba1b6436b86e10e961d240598ff7208643a461b8c8b16720e8c6a4831b22360032645d0430166329c076831b222e408c29d8c8b001e10d288bc5830c42457453d50e9816643a488b912b9cae442288bcd57221143a68118536a1af0cbc1988b3b866635124d6c9ad1675424e1e18abaa01f0cb4195800c82971dec0a590e69fff408c72b84fe9fbb14dc29a80b3084a015a7bdc26904bd3dd605d8b831da60af429e90231cae0384229858088073b4c2014e3d9cae0f32110c05500a23b4c71e80bb0442385a792c31914ed100e00282bc879b172c20185c884430f34035414b8442328c711814b20fa48146518e2320fa02e47ba8f250a6e0af476980e1218d3dd61968a7a8297052c1108ca31c4648148fe414b8442197c7ba87831946388c70b80b90a6e14f421491091fee395c18e814a9c2f002c70b4f79906a25127bac2211c46328c8848ff70fce3cae6798efd81720c74779c0fb01dd3a0e82c8e578ac24752711d14919fd36fe795813899ff1c3c67f4ca3885e3de2110c65d0cbe188411085831b7e2c0c5858b15148a17648848ff70b32167483e822919461e049114ca396062af41e184ed18ba328c47788810dd223245a0895b0eae44e45dc848902da0fa2710c31b222d36fe11085830cba18843c0915c9b3b13846ce4dad9ca21dac7794d67902a221410e42218f02088268dc6f918d120f608f823d028a20f24d6c42b00d51ca6215800e8bf3015471044ff89fe13d46df4221844244221d1c2bd0582080c0dd42218cba197c1d18d57094214dc05982208ad71ac45ac44d583be0c221d1c65f0ac21594110c0570f063fdc0a583192465052e8218e23057606ac0e98f7a82172bfc3958b068143042c05087df07360e8c0a5845d0442157c2b492468747042c05087df07450ffe00780b90a790e8e1cd814b08ba0e8c2b185690bf20edc3288b3687470e8c77e814a87470e8c0a5845d07360edc32890e687470fbc1cdc10b01421f7c1cd83a30ad6052c22e89ad1ee90e8e08580a10fbe15ac2fc8869029611741da810b073614f42b1856f1372004c05083ff017a038c1d18671220626f490f43a38ad617e4434814b08ba0ed4085839b0a7a004c2b783ff017a))) (q (q (ReplayFast.packedGroup 6 0x4574634866b09460ee41e38a431af633341628ea523423bcc52f827322453bce13f82f906ce16e401b8ef3080d3a9625584e3144226fc82182e70872297c139879912a6203c5eb88fd1d762d3648f8b4d004d35ee19091a0999b18841b283610b7209a401b87992346101a182cff7037a44242cc87e70b3a33cc1148acd0956138c0a58af7160217442c187f32302446c8c7870f1446262454883050cea2aec1e18cc304761e2c17c884c860b08a44c487e70c4219ac5218a7904fa0c841b282c505f2448a0dec16502961fc48c08621037a0c148818ae115c62b04349877f0ba21e2c29a841116f22b9437c8ccd155e356c35187cd05da499c91890e49ab7313c3428b8f1219333629a8b7915ca14dc3bf8ac10c4219ac51b812904e6323c3e682ed24ce3a92647c6a30c8212ec059926696f31b142149084860b06f40b2814b23020c143c4882521fe323c5bc87cd24de26f2647c789104a1dfc310866b09460f3471e85c50db613743e682ed06b20d3c8c38261069635ec5a7c79912a6252689788b28f131b7417e87cc860b06f43bf816502961fcc8c08a9d152e2a7c2e88789104a3fe45a7867512922de43e6830501ae00125bcc749243525265c191c90c82405429b87cd12920adc15a8b2314c92d3e525899713f2188433584a31afa28bc2e284dd1772254c048880f17ae23f46468026904b446c36280570f9a035c29b47898efe292c54f8a970c42014436e87cd05e614dc7fa87b1047609047fc86f9062a2a542558e0b19d90c567ec83cc84831b743e681d5222e483434d41bd82ca052c3f3918122123fdc5808af7159a09048a68a91037a0c545848b4f0cd62aec412878924de28844df862105f20cfc52f47898cd6209455d8b09159a052c57b8b01230218843c480fd24de015a19fc33f216e2e1448f49d789420284231875721021084399478984622a4451089bf06d22134134828514be2ee41a5833f0122254c1678b78862b06f43f38ff72212059488d89d700ae03f490441bd8fce0904548914d02962bdc5808acd144226fc7fb910902ca460431081bf00aa1e245848b4f0cd62aec28281bd05f20cfc52f41bd95762c2411781bf152245345668b01144226fc01c833f14be47ac8cc81bd02861a8c5e7831523cd0cfe2e8823b012242dc13a8f3112a6203c47e8c8d1ba6002464741bd845e015492381352332435419f81e5029a06f25a7c7e704822a448a6814b15ee2c042e88acd144226fc88491810c4219d45218ccd09ba09f42558bb912a625644598b41047e45cc929478980aa2a440a58af71602174456691810c421b244eb867515764814282839314be08ec3c481d5169e03ec2e587430d352d3e55d88350d922c046ed894520723a7c24490c08f131b2411785d10f1242dc13a853712a602dc25f8d5b023a48724ebc3cd22c603ec386870f19e509068848165048219ac4eb926f2392015a4ebcff70fce4424120866b157614140b2814b15ee2c044eb87491aad275e5c1823105d21e245668393243e297c85b89d712a51e2602889cb02623de2120c2970fce052c57b8b010ba22b345108ff7221205948c086210cea290c25183cd0b8a03f407d84dd04fa2ee44a98959168245cc8d88b2d0482446c3c48e3c84832c042e888fd17ae203c2558a21137e450458490df1166323472c91f904811e2602a89cb035e376c8c1878882cb052c3f891810c42059429792730ada26e42b785630dba1dfc8818ae115c6294c11789bd20da49dc9338f2b0cd62d3c25280ed210249d2795c5d10d262b047958a36a4ef0af46a4831b24eb003c75f527382ca160c29f814b0fce460431091091fee2c0457b8acd0b3216742b08e570b6e08bc67984e3105a2aec335898923420c841b28367058a0be413491229313410c18d836482cb14fc0a587f1131205942b1877f09fe2b845718ac1155e294c43ac39323f905960a589890cea059429f87e70c4244247fb8b0115ee2aec56685611cae08c4282839324e62c2443a82f924e921d655d803923fa297c14581352332096c0a1808b10ea2f3a939cabb0a0a2c0429f927324eb47f452f52738aca272c1188e570ac2491c17c884d182a04c48fd8944931305940a587f12302188433589890ac61dfc51b8ae115c62b043498a5324ce1744795c12904e63a9625f895316321e6225fc80f11fa12fc45949898a7e052c3f391810c4244247fb8b0115ee2b342b08e57045e17444c48b09234233342df84ab18c2297c17c8c9a93131584251853f0fce18848b1870d0e1e33cc07d85cd14f20c8c2558ea518c20be43c5416582961fc43f389890cea05944dc8563045a3cac8814165829619d429f91091fee2c0457b8abb159a15942b08e57046214148218393007247f452f9247051604d48cc83190636096c0b292718022025a8fed1fd216d46661458135031926263f889891372158c881822f1e5742b4536498982961f9c3f8898921fe44247fb8af7159a2c242b09043199a3a9418c91a0999b128c580866b1486188401b827d09fa2ee44a98959101e2d046708ccd0e5526260a589890cea3cac2b689b90ac61b1481f822d035e475c0988fcb12853cae8848ff72236159472b82312086272c0d7813123ae3f2c4a249898cd63cac2b689b90ac61b1481f877f035e440c8eb89891f96250c16080e91bb5) (ReplayFast.packedGroup 6 0x29743a486c50c823fe43d686f9060a160c2cc859d1c2e12ac3498a8f061e08ec7e346939fce02cc1cdc20305790c162b18fe90a6d06b60a5816515ea46048848ff7162606b418285990b3a385c349859d0b32385c2c182c50f4a2bfc310866b094629041cd8b070d521e845478b790f0a3ec452e4b798df21aa43d285d1143a26ec565900b0956275c634892912d225d41e486870f861f5c0ce8e90906f08ec42547a18df208a42e8862105d2410c17391a91cae297462a890d174a2e3c5e786850d0e050c2088199041a1cf40508462873719ac52084a30b3a166470b8229058a446c387904305f21d5c5478a5d0d463ec2182c1ad058a059458987a51fee44240a58af515fe28744dd91810c42144c3d08ab9060a2c1c35486f9106e2bfc58386f915ea1aa43d282e920860e6c72b926e906f2a3c41b839b15952d362088538906f1be435487a50ba20e4c772910507820ef44868b71171e25ac34286870f8606742ac8557106d0c167fb814b2302059457a9109035a1e8455c8b1315fe0c1476c8aca8f430b1458987a515fe174450e89bb0c4219ac73d8a4115961e8458386a90df2402c4eb892912d22e443e184110a7e14d24ebc4ab0ba22444424891d13ba2edc5e7838d1b311e8673d8acb2236410c17c9163151e2974386870f0476385c07d84ab079a212c110c53f0393237463141ad9fee44240a5816515ea07240d685990b3a385c11086938cea2df453b42218b3a166470b82290abe2c4c57f866b0946141c52085cf07ee2c1c354822115fe1be458986a914821e942e88f250f0a297462a890d05762e3c61243f784521c3c51141ada21207240b28b130f4a3fdc0a58af515fe46043108e7b0cea06b458386a90df20e6e55c855f15ea2bfc2e8853508221a1485c8cec835b08c42af911b0f4214dc1cd80fd139606b402b439b84620da41b285cb050a03a43a49150839305945898ff72212052c57a8aff0c421a4c58386a90df207242c185990b3a457470b866b094608a4520839b04432a3c53b832106c209a413f822087372b2c25585990b062bfc2e8862123520d9407e900b18d20ee4779839b08be075c02b41c982ca1a4c0a58af51596460431081c915720e4c8d641c98296059457a8b130d262c1c3548ff722122bfc8c0866b1482072454791bd02ca3fdc88484a302962c4c349918115ea07245478a77169a0f3407e80fb0b8a0fdc5bc827f13ae0d825bcc745045208bc70b80570842121a4ebd1090946052c0b28ff716261a4c8c08af503922a3c53b8b4d0b8a0fdc1e680fb01fa0d541908e1716f2015c4eb842118292de613f853508fe1d5c80c913d0a6d2d363358a4115ea2c1c3548aff0a7e395c1178b4d0b7e03ec01b900b237a08bc2518acb0c4209fc1b083211c2e2de4203839b10d2305639e848696f308bc1dc848302161d5c48d901917ae022c6554b4d86d2326c134822194ba0b4c7c541c98cd6290457f8b070df22c4c3548a1d1376188411083cd170603f404b8f250392297462a890d174a042c8b98e8c83931be435487a50ba20aec0cc8687125224447e4811d039229da110ce57045e2d3407d8f250576075c0d581d3014208825a6cf2506c91a4e0b28ff722121a4c2cc859d1c2e08a43878a2306ca0c8453b4693a21205945658b131fee052c57a8aff0d263b6455c41319cae08c42b289cb026249244269199182a47ec01647a18f4220d482c86c9245d1e862b28e571396475c9174693a236458c3a2870d0e1e385c07d8365037b0c8c53b416582ca1df40de4305a2362fb482182f901ae0c1c4e581ac837b1f9c7fb9109029646040b28af7037a19d43f38af7037a2aec2828b010c420f0c3c28a5f216e25645a08c1f0286421c53c41bd960217442af8a21137e18843358e7b0946141c52185830b9e09f4278879912a625444078f8319c20ee477941658fe2052c8c0862102ca06f42c183050f42440c5708ae315821a4c4d38a090efe17443c583fb15ca1be45a682c505da499c54284b9146e19ac27f833f155d12e6094827304a212fc44a888f12a62dc44258799097217ca5a6c3fb15ca1dfc34987cd0d461d2c5a68a370cd62abc6278d5b121a10445e9853b0fae0c2c7934b4d8d4612ec6479267186e29b21fdc6c519462de43e6853b1c660fec90782ff20091e8618281bd0b0605940a591810c421dfc2cc859d169a1e2c6668d7b058a0bb44de87c709420284231842520161e8433a91c7046242043ab8cc5187e0d2c7528359007209d40c6811d1a261e62752c5111d511e8625080a108c6109466d859d0b3219ac77984a10142118c21287a10eae275c1b38cc504ce3a923d0c229069a0d5c005800d0f413bce2dc90469af705941828b4d199a06f43bf91810c421f343a587490c8203f42e7836906ca1374134879912a22f4c6bd85111d4b19ac1494d7b861616742cc858306320c848c385fb0ebe002c00687d70df2242a666d11b0d8a42125a6c1bd0b3a1664182877f0b0605940a587f32302188454e8a97153e27e44cb8a4b13fe174427184ab199a3fe486687ad0df219ac6348d7d145e0f1c3cc8953101e2f5c47e8ebb191a2d32666c7f30d8a49ac38787cd22921a6c0ea8b6904ce2992182c1bd0b06052c3f391810c4244247fb8b0115ee2b342cc859d0ba233cc27184ab04520c148a08b0921be)) (q (ReplayFast.packedGroup 6 0x40b46078ba718ee048c64a4131a21201140428a93162e27640a58b150a260b8c3358131152629841698acf157a13e45ae4131808a052c2898005162e02144ec8a9302620b8c33582f724de0be217bc005051608c4335804523d60d8453d832120fa126c6ab42e3959e2be458185d1162a270c51291810c42291427e827d24461e644a9895912a2256c4078bd711662d041a38fff183a08fc0b283af17560e3464341658ba222cc11f880f1ffe156463b88cd095e2d4c4f0841c82630114567808515262c5c4ec814b15f22c0c2e88b152302188429f813114c20b4c11d84b9148a19ac55e84f910e904c68848045159e0214002814b15f22c0c2e88b150c42158472b82f902ca19ac1458135157a096c01c91b70726022c0989223229d05960028e57045e158417c853f008a2b3c0a58af91606174458a91810c4219d452284a309fa05942df803704fa1e644a98959101e2f5c5a08ce1080e0ee453d860704fe1ba43ab8bab011640620b2cc9b14f502160228b17000a052c57c8b1516064604310910902ca2e0c04290f316422c2c17185371cf614d433a8abd046213b43c28a6105ee410c25084550eae1ba44ca42f78f0a298455e84ed082202e458185d1216e254c4ac880f124e2d042f8868d227204740cc81430576046c18d872912690b8e0228b17029600140b2808516422be458185d1162a2b3c17b8a6105c619ac55e84f9189e2dc439842f7808a2c5c0a5800502ca02145908b8322120b9c17b823105160ad41b042f7808a2b3c002814b15f22c0c2e88b152302188433a8a45079a03f427e809704fa1e644a9880f0be2047412d81ad84fe29ea0b2d109008a2c5c002814b15f22c54581853f1cae157c0b28acf164206b453082e30cd62af48db887485c72be458a8b03230218845228c5504e613f45e641ad808a2c5c0a580052212395c0b28b2121e6157c56781bf0a7e0a5c0d682f7056b0c6453d41ad800a052c0228af9162a460452284fd04fa090c1a08b030ba2270c51286210f32254c4078bd717fa3ffc3e180d105c502165c18085106a410c49a86c71f1d059617486c9035e475c0b282c0800b052c0228af91606174458a91810c423fdc0d6800515260ad4881877f14c2486411d877d0a6e2b3c12080d7062a461c55e84f924462672257c38d097a22cc11f8b52856b158c8814005835a3fdc022814b05e640fc17a89b9202a1b6c5c18935220646ec0028675056e0ad45918a7a835b3fdc182910282cb14c405d91f7126902165c18835126a06dc69482c101d202cc4e58dda808b052c8c0816515fe2bd40d68045010a12bc4de87c90f8e02842d7847d08ee118a2d7c16523022bfc0a58af50ba206b43dc8085008a12bc3be89bd0f920bb454782fb0f1608ec1fd8b070df216bc57487b108722b2c2c18a1d13761884349867515721afc3eb830b14ee0a1461f8fb324c11afe279839312ea25cc488891f192217ca349d18102ca2bfc0a58af50ba206b43dc8085008a12bc3be89bd0f920bb454782fb0f1608ec1fd85af0f8e127c53b91710b521ccc7d983570ead16be3d88acb0682160c50e87350b5a16642ce88112016385c4bb906503ce0f2440a44af8b060b142e8862122062a943bf85990b3a297470b810b151e1ec4187823b052a3fe437c87d712ea224c48e896719da29043358ab8852b1b14387877d0d362b2c0cc84ab22f60aa2085c563207e1f1c25080a12102118c29982c3040a07e43ab4085808a06b40a5816515ea2bfc8c0862102161df417d82ed137a1e2c3e48acb151e14d41fd87b1089e2c1c37c829515d212bc55c8393239a16bc04244af84761ec456585d1143a26ec310866b148243bc58c84ab20ca22cc1e483c718490a562e58359069e098453b410b808a06b40b28aff029646048818aa50ac6042c54787b1061e12bc3be82411ff21be414a44af8e92476c32042958efe2974547823b0ac62bfc31085371bc6035c18a889f052a2ae2120c2411049042e2b182f305ea2e0c3e39015000a46ec4a082b7056a19d45918a76808b06b40a5816515ea2bfc2e891810c421df456586930efe1e2c35f858313321f341fd86a30db6190458387ad0df21e84547810b148219ac9328ab90fae0e4c022410b84762bfc58386f90f5a174450e89bb18aa24345d28b8f1096042c5e78685095e11ac6cc4c8f8b0603f41b284ab06163f1a3d0c0b30a7611f43d049999372158c3e2822f20da30544cc8a76982b03b46e749999c2e0c844cc47a1a3520af235fc1ad2302059457f814b15ea17443be86930efe1e2c5658a1d0c421e8454787b10d7e1f341fd85350d461904583841101861be43428929122227744c185f08d7f1e840b281ad23022bfc0a58af50efa0c143bf878b159614fc35f8c1515fe2c1c29f8a8f04761ec45748acb0ba228744dd86210cd6290427b90ef23964194255838d079222cc612c91b1b322f3a35fc1ad137206fc8c0816515fe052c57a877d0a7e1dfc3c587a1151e08ec3d8830515961ee433c86bf182b36e455c46bf95d22b2c2e88a1d13761cd4310866b148204a458c923d09560e54420884b16e2237462a8cab0d7e024c6d747a1835a1e845bcc7cd239219023d0c16515fe052c0d6918115ea174434989b9045e42b453b43058ac61f343a483050c811a4e3be8acb22062a942b1877f0f9a) (ReplayFast.packedGroup 6 0x2bf43fd8b009ef329d47a0c7fb14f13cae1e18cee9e4b3c945bc80049e4b2c4c91b80049d4b08ec6774e9192d23a364708c62969b1ed411d877110822234495912113ce02945a64b6196c225f2732c3270652385a6ebd1271bad38be54b8cdf1495383e23f84349a731f6c2b1853508fe34e43ef4dff80de383a1e6c563079a1f6c390872319c214da6f1ca550ba2295a6edc48308fe0e0c0354dcf80de01b43964db98e4210bc4b0c9611b5f395c29a49e78bb2279a4b0c42f12c135ee10589e081c7157c5f691f1079a038c6bd47a18fbe082c3d04133851604cc12d4b6188522d826c8c327065233ca6bdc55f17da141c89e84d69ab72b346318a5e967729dc59d87dc9a9f1c6419387e08d7f0cd43ef43b186663dd403341b38e161b0c1d886bf0d3606cc8528e9f23ca06e2689c5370b96338607180d32009325619b833519293336229853c992b44443ed800b0ebe003400786e9121633b44804c918122295a629c7ab18a509062178240990f1b148a44b5d96ba0012612cf5714ed2f361928a769777272c6514b798fbe2d7653b8b3b866e0cd48888e1696471ed441b43058b360c142b189bd0fb61f7c250904493cb0c9c84a49e1865235124d2cc3514f126661398970932b284493189fc92cb003400788f292af0cbc80f49418d5a255a47fc8ff156124d68bc8b08925f158c39e48ff95de269456148cf95562934255883685ef26e436e82f6918f2b146b48aaa910b01bc038871706721f8239ed1110fb61f7c39e87190f9a1dfc68785351fca1ca421a487594f220968888824906b0cd43ee48258fb61f7c38c87a1866e33ca3a4c0fd0b951cc61988b4900d11b4e1978b3a8d7f214c2d184a48763014c02a924a85ef26e42b6822d094a1d5a0c2c43103090b8e3ee911121c1052e19485a50fc1032e005894a800b1884289918102960014338866f02ce0f7417187b90b5e28944e18b03162a2be458885d1232e0ec4403877f14c209d4278879912a6256c4078bd711fa180c3be8acf012222446318009072a0e3417b8b0b123e032c0d642f78f72188428982f70d4625bc2f880c3025606b2349cb531109190e407855a8b5f00140a585af15e61fbc57a45af85c6052c002866f0ce246042d78aff161a1fdc3fa8aa515d21df42e886ef0efe29743218b070d4a1eb450e86210a262b2c048900b095625941ca8693151e08ec19f886519de246c49483c91a16320c5cc841903de233a349cf25030629da321c5630efe297417b877d0f8e1b444b786d3062a2b2c9098e3d151e16743d8823b1c2e089464745af8c421fbc1d889e515fa17443bf8a5b0b5e190c351877d160a1eb40b1827515fa174450c8513159213f43cc895312b2203c4938b41204a32343438685118e1cac1c681ef08d637fa321c5630efe296c13a86210f9a1df416282ed15922a3404884fd04763d022d7c77f14b609d417b877d062a2b24546809109fa1ec411d912d1e610bde2b180a105ee42122adc5d10ab50c564b7856f0c860c522adcba1130617ba25ecbd718c512e63b78cde895f09d4524441d835e3f2a1d7c0bb00d50cfe3d88d90862b02cc6a78fe685ef127487442e3800a439a120c961204506b602488ff0ab5059613a8a5a82171e1471740858ac212742e2404595921fa45664005829646043108045162a2be40028583010a042c335877d0efe44fc5308abd159e0e4c58185d11f7226944758881101e256c5d1824d0f31042e04287b90296011457c8b030ba22c544e18a250e6a46043108a4502161df43bf8acf227e0904530410b808a46040a58b15000a021433a9103148a2be458186210efe16642ce84a314c241f413981650f32254c407810b18aa2aa435182290eae4204662826714f505963be913e821716642ce907d0efe29842b1880f11fa31544b386a31526042c3e64085810a4422098c285207502160228085000a3fdc2cc859d20fa2df453d4085808a2c5c002814b162a460433a8a45010a27645498ff722122be458186210b321674251907d026209f40b284f10f32254c4078c550f0a29820b2cb03138628942898acf227e488c3cc80298ba2254c4ac895112b6203c5fe8b41068e30747ff902502ca0e343e182d7005102168848ff7008a29140a58675162e001457c8b151606460431085990b3a128c83e8131010a1e14530827318aa2dc42788bba810b291457c8b030c4244fc0428a6104e62f3462a413184521a8c590870f0ead02162cc859d20fa0c6c17381ad228d00160a5804515f22c0c58a89c3144a46043108005010a1df43bf8acf14c204c457684f505c619ac1188abd07260bdc549831507f6461c19f8b0a862b1dfc5308abd0efa2b3c57684f50a7e47f217bc2ed16f242b453d42e3808a2c5404280050efa2b3c0988aed09ea1dfc53087b902962be458185d11386289439a91810c422914120c12904e61e644a98951101e23f462a85f30d460e541c68a7b04822a4c45e8e65125e068441e424185da0c643e682bb137207448564131808a0214002877f14c21df4567814b15f22c0c2e88b15138628948c086210ac60c1412082c505da461c5858a93047613f425c8a450cd60cfc55e4085a21204c4022808515262c5c4ec814b15f22c548c08e7b157a1e14530823b160617444e18a250c4209d4282879912a6203c47e88b31932)))) (q (q (q (ReplayFast.packedGroup 6 0x230c4078ba5174617bc6b481cb0a053c963ef87db0e423642772cac110022b224b2c00b12c939263f48a8c844300a43bb8221160223a45448a5705a608ec014865b15de199c5598ac5072619a47e98a3a91d31de4014422180521ddc014865b0442214c4748af90ba22c5c4ec8a930cce2af43348a450c422b3c68c92230ef23c9453048e980521ddc4748acd0052196c57b85d10cce2aec548822110a645343c786690c4212ac3bc8a5f231a08ec77248e980521ddc1108853229a23a401486670cd2196c7ec8ab115862a1c51c87791c913f6601486671fb22a0476c8a7e9fb317443c786690cce18843bc899f14622aac4678a4d111e392a4cfc78f07863b64277899f140228cc527827112e222544478b411f061f446b44fbf94ce3b645344e4994aa08ec7244f798fda2a5a792c23b02523b96425890d174523a6014866711d21fac5578ed9158123a6014865b226d08860148777044119be89b8af88443088433788e91dc32b8c58189358fd62c02474c2210cde00a432d90ff0cce18844748b17159a2aec57590df09e643ec7df48e98052196c110866f0cce188475f88e9157a1fac55748e99b4243fc4748af913c243ac7df48e99a320e4c4748ee115ca24d42c6882c91d323a448989e29d7f2b045aec7eb159d08860148777044219bc5ae8cc996062c043f68a9e96bb00a432d82210cde19a433386210a2616b487f8d1919a62d7458b8b09137e288455d8af7095613841e190df0726332430386ab0d5a246c5decbd717792d765ae8abd0fda2a525aecb5d1b73313c57c4b5d99a643fc5ae4cd3959a328654b87ed159d313e3f68a9c93530e4c88f42218cde00a432d86670c4208843bb89a9053629c24d4c29b1a3243fc53d922b14ce29e44c9891b101e47bc534839314dd088631080290cce196c3378777044226a25dec4c51fb213224d4d0ff1a322ef44d48a70977b345c1908323177a3ff4679800d0016003c70e894b120223cc485823b09560e4c3548ec2935329ec5338a7914d23b6453742218052196c337877721fe345c33386211a3208845448aef15f62b145598b010d5212ac1c98ec3133708ec03042218cde3464014865b0eee43fc68b86670c4208845488b1716122b3455d90df133633b2110cd1900521ddc24d865b21fe19a433386211352088468c90ff15f22b0c543911d133712ac48d833f00c108863bb8c4f14622ad455e8aab14fe266c3bc8a4d119e08824ebc53f18c5266e35489fd1336171426e853513ae10448da4c4f8eee264c5ae891b158e28cc40786a918aa01824d4c0290eee196c87f86690cce18844d489e116ba2ad437c8abc96bb12ac27083931db21a3c52288c5194127868898af893532b1c37c8ace904b2b8c6698b008cdf00a43bb80290fb61c6437491110fbe196c33386210cde209419b90e121221d7c0058793120223cc4859245129519be32d86e90cce188486c8a71079b29a453c8a6f14ce35bc9214305976a0ca46c890d90ebe0034005800f120223cc485894b07861aa47724029800a00a41828853131e0f34337498f90a6263c5868ae9101a2a944c8c7db0fbe1c84732498f90a627844d487db0fbe1c8c390894986520034005800f1321250e0ec81df06c90c1600283051ab22ed453b800500520c148698db909ff356427f92588f33138c56445c78ff629d227fc32706523644006800b001e3c4a182c02910a600120a5c7e1221a353c0a58d91001a002c00789430ffa385a17bc4e31fbe2eaa071c70b02963512014c0290efa0bdc071877b0ce1038e00284ff00521df44c7865d21fe00140718b19224e0bdc31085c7060a1dfc6be834b0f32252458fca85101629f24a4c95314e61ed44a4498f80521df417b877b0ce90bde014800505ee19ac69c898f161a2ba440692351549263e69c89e1131e26a24f0c80910162b9a4d4c9a91535263e5da892f94ea22164038a6c8e872a344038a8485ef00a417b866f8ef619ba17bc00505ee13fe5ae87de85ef001401480e309fe171c18282f715c61cf64058a9e8b8f1afc6278b890fbe202c19b90911d7d0bde00282f7060b353c5c489e10fbd0bde002802901c6197c87f91270c421cf444282f70efe1ba48fa8bb912b22d04872899310162a52071c305125d00a60028f251ef21d0c01485c701c605b22e3c029000a3c947bc87430b8e1e0433a416d90ea29e2014c0051e4a3de43a185c70c42144c0b6865d14e229e468b8a630f1a35bc5348a6f131e27c451584ab09c600a46b8900b177105b679280051ef21d0c53c87fd14da00147928f790e8629c479280051ef21d0c53985ad000a3c947bc87430b8e19d439a8d170c421e0c1a58b1f14d227c45338a2b09560f0c2ec878d1082212c7a788c91682254447590b50c161e645db816d08851d0e41287ff189d171e2e38f79000a1d0c7924ff995223fa63fe8a849fcf2b8c3fe8b008e8729e43a188758ffa29b23a1c55f10ea22143ed87190e86344a43ac55f1a9e1f6c3a187171a25171e7bc80050b8e21d27ecc0cf0359171e7928f79000a1ff43ff8c4f14e2171c5364c4f976a1afc3ef9111066e27fa2e3cf251ef2197c87f866b0c422c7c6b78a6914de299c6278eb90726245429f88cb1aae12242e34f799e4a00146ac8bb51ef13f2e54687fb15213ee658287fb16113ec66e7814a9f1f) (ReplayFast.packedGroup 6 0x36e442987db0dd22fcc1a5828f17860f325aecb5d1f7f0a1c5344b5d95022a5c1668ac3158a09a453482830512293c7bc8a330476253c56786a910a62b1a182c0d500521e8c26e850b00720c145408a87225229fc5ae8a7d0ef201846508f0314592d765318a0b0fda2a4a182c0d500521e8c285803909ba2d741828d190ef201846508fbf158a2bbc7eccab3147612ac781c2711e053efe169823b0f56137450989ab141a2b0c5588af914720f0c31982711c8e3cf4447853f17823e0c29b87d52329284e169823b0f5613744cf85d10956212c459888f1236391c5098a30933f2f0c555899f159d36e65378d359f7e29ea650c231032a065c08a9021027e0da40f08d3497e7174425588b31236284c53343058a163c5442987db2222353c374830496bb03540148ca121b229c453787a30a1629a45ae8a7b0fda41325aec5d10f563c5442987db0dd21c643bc806116ba0ce41a5915901d214dc29f8bf304da3cf2650c0290f46142c26e877900c2282c68c8db919422a7c3f68b029d131fb457c4ca184761eac2e88ca1119e09b454a84ab1c17382c50948cfa2b2174411d88ce94173c5442987db22220cd419b8890919f1eac0488253112a223c5a08a13119d035606a8fd9176a29e406a8fd9176a3a24505503990062a6a7ecce8922f93b8668b8805152e154c5f94b5d86960ce45ae80e9082214f2744c0d50fb61c64374885321fe345c88887df0ef2018467c8219112203a419483370a7a14dc1a584110a7e2d745f9880505ba2b846498ae497e729f454e8aa122b2324a5aec96912d6219449584ab15862e4456348918016003c7168e0f00a6114c05e853681ab43f48a180d5050e23d206ac77900521e8c26e8d1901aa2bac5048ae115822a145718ec114a6499c16985d10956212c46e888f1122156485d80911306095a509c4ab0ba221045b883930c4e35a486085ef0dd2284a448cc6314a503567708d1900521e8c26e8fd90ef21e54030853701aa48a411d8cd716ba28848198acd162e17442aa84ab229a024442588dd111e22444c18cdf17e609c41188a4296bb154c5ae40d580c21e545ae80d5152240cc58b8d5b047640e206ac06113b21fac5498af9244608ec2e880979d12318a043c08701aa025a7eccfd92285377654a80911bb93f6668c80610ef214fc01490e504d20a1c1a58f1115d62b047ec8a84a1cb40641188ee10a7e4394549922115214396030823b21ca2bac5708ac11d8228dc16985d11d5b12ac75650e58ef2018411d8b5d21ca2c5c57c922313b20b4c2e890e98ee222648ec50e58ef21e548a687eb20661744255886717c6356a80cd01921ca160280cc4612031439607080dd06d1406622c875a9fb30b4c79e4f1194f21fac53d4cbb85a644d25aecb5d1599320628687a2985318cc51c4bbd94ae293c52a8eb9149902168728afc805300a43b9808491d33a24262422194c22af452292231ded02160428b0111d2088457e8a71176a289a474c221010a496c580408580521dd404245039c16264a042c0290eee23a46408221010a29e4537802914c60d2c53a8a690d66174433690d90f5612ac425890d148e31545154085810a08843108513185226fc5108b0f15ee2b3455d85030b5a32ec5de4c29990229bc64090d9010a23a4110862118523c445348cbb1fb13c4665d90e89853320486c808511d2088431087db0dd243a43598c2915023c4453f4c298c42088447480850fb61ba487486b30fbe320486c834b1af611fc29a853f118f231c3d585d109563ae44328c291499231e3d58a4f118e0b4c48d8bfd0f853206042802911d208843108513176a45f42d68f150fb6421c336901915222bdc5218a5f154e1e84640872122ad40666868e7795e6200c54e4d0da032343473b880314f939de35985d10f561e4c2558803221e28bc11d8e769a1b1744546912d147e296c55187ab0f2608ec68650878dd2421c19b8335222e2bcc5618a87156229543d583c304761e4c2558cef15e21c8484890e1001623ca88bc6e9208e445c874511d94fe446e3c98f10a22f1ba43c98fd99fb243ae4018a94a1d31744546912d156e296c3d587931ad208ec7055047a2ee2b2280ccac924762a02042c029010a19b411086210a2640642d68d19208e40564ec8c6f202a38f6030823b21d22c445648ed9156d19ce3f48af2810b00a4110867311d2401c80c80610a16021471e81bf0c42346487590f2a20b0c8413050f3952226fc5108b0f15ee2b345218b17231a08ec2e884ab229a0cfc3b8884b123622644869173236238346358b58a1d7346401480610442276463782d3047643ac877c23b200a17443f486b3148a488c73bce7718a943ae68c8ac9225a28fc57985d11d5943a62e887e90d662b3c55e922307263b0a872cac915e63ae455b50cd937e28845878af715762ef4856cb0f0dde2c5a843c9bf14422c3c57b8acd177a2aea823c9bf14422c3c57b8acd15762c5c3778bbca08b118437350398ba245342558e88a05b058c3758b0aa04700348c84ee39dc6181a80cc22121f93eee1c98abc977b12ac3c9839309c235a47dd891b0d6e1ad45de501595e640163f48af89fbf299c7ecc6b3248535b621485610a6931be7248a9297b32ed453c450395d6137c25587930ba22c3c51089bf15760e4c1e1848d1ada31bc5ec858b118a)) (q (ReplayFast.packedGroup 6 0x449c50e89bb0052144c2f184cf0f72158c744890d11ba17ac5868b1b0d6e14d42088db91ada26f43e6896f1dba318c0618395035936e65868aff1a722c1c8c38fdf19062fe649588408bd7158c2558e0b1cc60fec43288c7162a2c1c29a892915721be420884a30d0a172c35187cd06b61d6a267c23b15fe449c58987ab05a62b2c25588b311d621045a0884b111e237480580911dba318c12b83950ab217ac2674b4d81aa2bfc5fc8b4d0ba236e25a6c14b17f20354552912715962d346dcc77b15e92d3654784ab1b722c345a687f7160e2c5479487230e42385c6828a76969b2c342b18a8f15fe19e43528d39169a0c3c58a4db9858e08ec2558e0b13212fe606a8aff17f217645838ff710a635625fcc0d5151e2c4c3d58aa5058e08ec56584ab224e26464258bf88297035457f89910ba22bd40a5877b21a5052e2e88af50ef6174457a85d9160e328c884870b0295264606a8b1915d22b2c5478aff224e00a46dc89910e6a1fd491a919693232ba411d84ab161a430474489910ef6382c731890d11ba25cc57a8b15244a3614463906515720f242aa88450c0a18a43eb8a4124ca08c44bcc49f12f121165868a1d137638f4422455581261554263484589d620e442287d6a18348d488445519b0a1adc41c85512177024c2634991847622cc19f87b5162a264458346b78d6e04ac5d04db981aa2a945748db91be942de3d590eea14b1b0c8524f8d8c4e3e3285ac78d23d1421e07690869ad3189c6b4504d8f1e413279ac78d1e693f7e39a8fdea1631c6c3ed859b0b3e1f7407689550c3e280c10186a1229211547f840279836009a7c1c7931f05368e3d98da29e631e3479845038f26140a0d9cca30365428605d80889b1717646c54ebd8f1a3af2222c4e1088942664f990c88f9709c43e541698efe05a225dc78d09753bce2dd8ef285ef1e3417b4d6780f6359a84bc31b228d421e036909896cf1a545b3507f8f2246c2676c79319d935a63c98d68a09b18a48b9502d8ade472279ac4f91e6940562ec90b493271e4c4c950058a0a42da630c78d18c11cc639187309fbf1804816483d8bba20f272ac23b1ca93f663d591329f231e348504f6f895a425a7aac28521612ee63128bb89cdb128c7364e2b84e638aa794c59b0fb53c963e790f49e0b12041ea442d80e210b220cc43d08313c0e3e7914c9d9b1f6483f404b83c6012a744c23b1646212c58387b113222c52731d1111cca1f7a71ec1bf123e26e41fd8b069c171ed43d88b0710a62c52267cbb7143a26ec091812b107231dc5a983c70c16133c3034df5901a2c32378c6f11659370619b8ffc9b7303548818d7b81aa2de269acac110162a5a651c6c31945345e3ad8d53094903563b980d4992b094c591888e97f3223c74340d58eea03525b7ca8513431fac549433b8b9645fc29c428f94ca1fb453d428da41e268434f40d5851a2bdc5668b01152203542d680290a2612ac147833b162e45345b78abb0c4e43344cd88c696df142c5aecdc10f450cee3c98af70ba21f6c19d8f250ef22ed43748abb1a2e0d2c5fc428f851a2b3454880d500520a3c58b914d200e2bdc58083051576231c11d89818ef2297a463c4e109561e4c2e88e0a860b142c4c087a2851f33e4146c28f01aa00a4182828d15de2bcc3c988c7156218b45378bb52029231e579833b20090a3606a8305051e00a41468a89150237d463787db06761ba488e428d860a0a3c14688c7176a496a463ca71051b1eac06a8305051e00a414682870f46142c5da8de91a3238f2146c0d5060a0a3c1468de921b229d43f486b314f63c543ed86e91af611fc29a853f0ef20d2c463428da1b217443d580d5060a0a3c014850b0f4609a4146829106960cec64a8e630ee23c1444c8971147d0cee28587a3052200dc78a8c3d1ae60c9c7948ecd0816125c007833a860b0a3c73b8305051e03545ae8a891bea31bc3ed86e9223629fc2858b6f14c52d761478d0d16ba0a3c69a8de9051e401c3bc80d50b5a144c78a90870fb534d65ae8305051e436453a87e90c4629ec3ed86e91fbd2d761478b5d1a1b289c57e4b5d81aa142c5b78b5c992b44b43f4922296df0a3c01487a30ef20a246864b5d96ba09a486c85d1060a1de425587ab22b20d2c425888f16de01825aec0d50a1600a43d14305a08e0a3e06a8029060a2d7414782871e420a341488a6f0696233c5059129149228b453f8bf389ca3c0a467c4e5119d282e3d590d909ca2fca467cfd914ad0a3e06a830516ba00a414782830512233c5439129149228b42728f0314fe142c5058980919f0c14147905505120a0c06a8b5d22b2233c5778a57147612ac272823b1e063f4c55983850a163e42467c305051e0a0c8ac87ab05122d744678a9d14aa28e43c984ab0476391c447884b21fe214c74448cf860a0a3c14180d516ba09a40148c9500c2282c68c898109ca233a64ac305051e0a2406a850b09ba0a0c5ae826900521e4c2558c95119e3dbc5254c95978a3c544299111066a0cdc8708c951eee42447aa800b123600647a7428f851e298a5e1c7191ff90a3e5388a6f01aa0c141478b5d04d200a45e18d351303128c2e685c501ba395c07f806f00da26043ad87590d921cca5e1cf150fb61c643bc8061067245641a580e50b920f3629f8f3c851f436406a830516ba00a426e850b0f56) (ReplayFast.packedGroup 6 0x4bc2c1899f012e2c543d8833f10ce212c832897317c6243488385510fea2c322a8c7b9095615541e487b10e6a40cc6c288450c0a18a43eb8a4106163f1453b40978476449c2c185a319f6399404b877b212a15443da8d87160d154658d8b0d15ea079c2558aff143a26ec433884b19862f8c48683c90aa22cb204bc23b0956449c04b8b12933f02ac5748aa5025e440c6fa8cfb0e322cea065cc87212902ae09780cb0156267c54485d10eea2a1a4cfc59b0b3216742c18a0b0ee6267c580925b0ebe08a453882870eea0c8487f83f706cd267e3b9876d048617444cf8cc91e06382c3ba8ee09ebb391c51f4ee18ba23b82705c7750072090c57b8ab105a6494447588fd1c8e382c51c4f0390be1dd4770c67315ed3a4e1488ff2999317447494a0b8ee6166c664859b0ba23a4c3ba8a0a9d271dd457c4a0b989e2bda055c12f0196166c68c859901562b145448b03095608ec3d8884b111e282c749877316013a4e56284ab1a322a2458187b10476219c5f1925b10be2acc76e83931c931dd45774a0b84762b1454f82c71d0d02ae09780cb0b3616642ce858301562a4c749877315023ff41218f031c9229fc1e184e120ca282c1a54e499522217c7244e9395261dcc509ca7d0fda2a42055c7730155282e1439104904b142c76b40ab847604bc065859b1a3216642c18243104a267c0558b1709561ec4433884b110224349288abb0a16217c5878a79050e1dd43d190330c4219b435b90f290bf199c77040ab848616642cd8583104a267c11d8d190a261eac50584ab10ce220492880ab1d262ada055c7ab047612ac4208b410ee22234425888f121a0b4c2858a130c421984336885f216e28645888a3f15e641fc0948c1d1ffe383463b84eb013e02aa509ca130f453a4e3f48abc9427090c148828714ea1fa47ae4a0b8f56090c412899f0476346450586690cce284c3d582d3047612ac7c6884b1d2628c2505c7ab047634647708a0b142712ac272886711021dd447f4a0b807208ec68c82430bc6328450987a3050e282a7aed22321d13b8628584a31f3e334e01b8fa6933f2b3474a8acf0fd22b2466985e3159e1fa45648039133e382e3348ca1852232847cf4cd38cce142c7df87a2904b334c68c84ab200e20947058aa7162e2bdc3d8830f067e23ac4b992510fae2aec37490df09464292705c4ab04760b4c3d5884b111e1dd41ae4825a00e12ac11d8825154e2c5c16387b113212096255823b05a61eac7c6884b111e19bc3f68a950a16024412982691e7519be7438aa886bb3a1c54e40cb825e032c3b9835d15c62c04412866f0fd62c0a337cb0115c6168c2d2875f13ca200457e435d86ba17443b987750cdd364614882311aaa16a40768d328cdf19bc57b435d8ba2168c2d2835d1b221dcc7054e89951638f47fe4e0b8bb2382c19387dd0e462c24582880115c9382e005800f24ea00348d94d918b4a168c4f2800b001e00343ba88f286bb1dcc8be85a50b461dcc2ec85d106b92d7e3ac8c390ea50d7649a9095066a29e484a833514e60d744d0ca9d100a2b8249ac9ff24ea2014679435d86ba4252065c12f01962b8c4d08b030ee624d24d0c9a10b4616943af83270fba33146c88b5f21b136464d08ac51b222a224d0cae3153e26843fc8b02934316942d1875f153e2b8c4d0880d15f9268684a833514e1032e09780cb1c1626846094e0b8f2626847058a8d0ee62a144008a909c1726846c88e0a9c7b0c9c6c34d918b4a168c3b98e3d1b221f74662918a9c7b12ac11d82d30f561dc444c8e8924ea391c5368b7d146d382e3b98ac11592200456649a18f261dcc7058a91150a26842d185a513ca3ff2705c7731c1638f447a8775047612ac7708a0915da2bac57080910f620b4c3b8884b1132237412b8edd18c615644c14ee189561dd46cb823b0486160c7448a21162e2bdc3d890650ee2212c1e1889911ba2aec90885550cce260c66f8fd704e216a47ae8a429d1312ac11d80978aa61eac04b4e3d9d7e2b32705c5a30b4a27946a28db9850e0c949164d7b8016003c6bd40cb8f26032a480c00b001e00344804d7b801a252a5a6c6eb158d032e06584cf8ee6450a065c12f019633e21aec6c322910b8e163823b1d0d032e86d923f0f72450c1ae87ab0476168c2d280cb0956212c46e888f0486456411d8e8721a2318a065c70b0fba29a43858d8d05c64244065435d8eea0d721fec4b3078e330a1aec7ab0476052c255884b0486456411d87b912c6223c7708e871535052e54b8805158104be01480d515fe052c5a6812f0ba22bd43bd8d7b0ba22bd42ec877b16262c1c5658a8f0d86214c58a83fd111e225c5f18bc118c614fc29b80a5099e3f6455c8a770616128c13085cb06ba1d6a1fecb0715ea1b0c547877b16260b4c11d83fd1595133e5e083471fb21f5492843fd8122391c1298257148209a408e82310bfe065c3ad83fd007104be06a84cf15ea1dec06a8b4d162604bc6bdd23521cd04be06a8acb224e2a3c11d84ab0f56212c44788dd05a6133c57a8029025e1b0c2f549ef8a6e02947ec45eb81223b744f78256825f03545659127151e08ec25587ab10ca24a4425888f11ba133c57f8a1d13762c1c6bd8b150df20b4c3d5823b0122318c72382570f7a155c2ac86870382068409744cf969a052c2d680d5151e08ec56584ab15fe))) (q (q (ReplayFast.packedGroup 6 0x26140598bee99ff1dcc2fc80ab0c9e187430b8715198a06ec05c87791abe0afa5f8c3d11ed92cce1e98b32972f0a440a98225031d135626a916096a32b3c55e8a61148a2fcc57c4b459eea3ec4786800f001a00bc434499f8c3a185c104872e926b195c0a9861c919f2d2438f800c90d3422c11c485f8e5e3cda3fac6ed158d08862e982208f3f18640ac8119168a409a19dc61d198a185a06ac65707aa2e5c06a430588fe11ec30b41578c32120c30e40d587aa00b430e40ab926a02ac2cd8f1501aa0cc41998157222231ca0abc0ab126a166c06a8f150fb63bd40ab850b21ae125c23f85cd1b5a14f20abc0ab0eea1dcc49a859b01aa3c5477a859b0fb61ba419990d70e4211fc23c915706764344866853f10060212055c79500c202ac3b9893502ae332418285990b3a1e7c42f91be8f3f3efc3ba877900c21dcc8df8ca114f2432467f8868860b055c66489350eea1dcc1828f21237d0c160ab8cc90eea1de40308773126a0c1453c879f10d2267c74186c90fea388c18e8d4490d329a44d48a7b119e43cc51e82711eed1fd682c915a8f3f055c66483d98ee646fa182c15719921dd43bc8773126a32848df415782ae1dcc0a44157926a055c2cc90f5060a142c33384a30f4641547d34305926a055c2cc859d1fe6160c87a87750ee643944d48e6321fe43bc3fa87730eea26a487f8eed21dd055e0ab89350eea43d41828795221627ea0abc9350eea43d4182886921fe1de45a889a902ae0f643cf853f22d6389a3cfc49b00e214d450d847f20f10f663ba87790ee64302182c6670609055e3b98775126a3e848ce832b1eea100c87a83d904c236b43cf85cd0b92099c250853102ae0edc1c1802c96a324d47d090f50eea19a41828ff309362d4405d8dad0b962fc42b08e57029a0edc1168ddb0eb12d4629b853d1cae08b44924869a1ea1dd43b98935133e41648828e83035e1b247b28b5110d20f6c7368a79221745ac53d51058eea1de449a8e631f42003c1ed83b51fe639b4864505980aa158482c50f58ee6401a669c50b1d26334a614c5d90d0d2f1624d85990eb208bc1aa8e570b9526a65e28c291561233e87f8a6714de233c4d4890d174a264a879d1130df2233a7bbcf7715e13286334803919411fd658187f5159d43be5668b01162e2aec86f8fb4985330a45774e27959e467c8774c4f9c4e1f0c3548c4ea1df088457c50e9922a2f8c8e750e58b3216748ce50c1959a2bdc55d8a5f2182290a868ca97153e2a5488d8a9ca19b2b345808af722362aea864ce1912ca24046bd8e1d218312ac5f950b9846607440ed82baa16f078409f4fdd9cae3f72852c6c31c452d960d78b650d3d41166058a669fe70a245f8895504c13f1685c86849f7f0c6c6a24fb1941602e47ba924d00cd282e036806f14153e8605c806d065a36227c6c129097d3dce5308fa114bd26ce4d98a1516b13c464d58a0d16b13c0e037806d0172019c1ff81bb08a6087a770c22702a2065266acb0115ee174466a439b87360b02731c32b19fd396e3ad875103fe08ca6eec6a914b133563138ba2894f377454e4457881a102c22b84a6846f08dc0a88cd504c908de4f982369c1714f472d85369beb29bc53986a514e9361e0ef81408613078c18446e783c61b9a647c02d04c524d649a8d870f2a06cc6478df514da37d43b98f109b0f24d43ca81b31b0e304c18f87df1f621f742d18cc51bee1dcc91c4c8f93ca323a6fbc287104d37d649a8795199206ca6c3c9350f2a06cc6648c13063e1cc45b58f731a8936160488a4c9a1729b4664c2871845323e8888b6396d631ca415c4ab10551b9e373904516c531ce4f98c731a89321e76981ba92331e4c48c4b6b8b4a0ccc3ef49358ee624d48be43b186660ec2398c73101762daa1d8c0b9249a01b42d28a0b07612cee198833313fd282e21883fe8e631c8c0da873108621a8206fcd491da6037c044499f885e47545dd49358ee6450c3b987950366342467c9111133e169449a499f9a121f7c19989ff100a49d2022c045159d21be4e58756908b1eac3d88b168feb2be47c68abc8c0b29e414ac7ed14c906ce04b81b314ba442c14a81b3012e297461a8a768b5f398c8888cfb1cca42522a8c4890b610a560d9809714ba1dfc886428f981a29c20d9c09700c105ae5368a75101a29920a4c28f14f104be19a9094812f04bc0558acb15fe2a3c04b859d0b32166c70b8b150b5e06cc0a485d10bb22bd4583877b241608a4361870f0ea505262cd8b150f6216bc11d84ab15fe449c2c1833f1bae23ac48d8973125225a49288ab902921dec57a816b161a1bbc68587d702860c2c1338a7682d7166c58a859d0b32385c11484a31a421d6c37486410f8e323a0a4c59b162a16742cc8e170b062c4c90582d309560cfc4759251157208ec3d8884b111e25cc48d81e7143a26ec11484a31a421d6c374870f0d461f5c58387c30d0e155c2ac819d034220fc275886f079241fc048860f04ae05ac0a441b3815604bc04b859b0b3a166470b8a8f159612ac57f91270b0606cc2e88af50ef63fda0d9cb15154a0c3c16387b104760cfc4b987d71fee1fdc37c8b0d052a2c1a04bc0ab15fe04bc04b85d10bb22bd4583899f03662c543bd910683672bd42d28cfb0ef6434c39182290d8637dc0d9409781562c645748a8f04762b2c2558aff224e) (ReplayFast.packedGroup 6 0x1df4599cd632219286e3be8777241526b62d185a514052616599800e8803100493a45338e522614299814f0e4a3cca4c2c9ad1309282e3fd8cf2930b385c7898cf292fb2c1c57a86a91625258631d863d146123d60a9909c919f259c5ea8e8090bf0e0430b48518e4e1f6a3fac33522c91e7e2d185a5001d09062d1872104811e762d18c008dcf200451b429b864a0a6a1f8c64f07e11b7e2d28d728d9f0f5419d45f994fa2a344018a908a5f0c141c0833a81bf00b45b5802d0156037c3278d0922220fc6388902681bf037c01680ab063e3bd48b285a318e5037e01680ab07e2168c297865501be14ce00a800d07aa1c9c6b2452f805a0fc42d180ab0a5e037e06f841d001514be006915f0e4e1e7a06fc02d07e2168c06f80ab0a661076198916487e300b4055841d07e2300400643f181be14bc055802d083a0fc4299c00f23c514be055802d083a3004005441d86623faa1f8c0ab180200b2184c72507a6185a06fc02d1e2a02ac2cd80a19802435a016c02d01be02842ce8fd70ee623d20ffc06d07fd037e05580a101be193c26a802d03fe16a2110cc41001907fe26a8221001a07fa110c715045230c422d85bb131106c60e881ba81bf028406f87730b3a43f206fc0a101be1dcc87e80ab0ef21dcc2cc81b10cae192432a841d219106c62cc84590676233c2cc822103fd037e3b980ab0ef2037c32486550cae06c486087e902b3488c5a840df8156028426a84592372040c4288149067600b43bc80df002a45840ac82c305761dd4297853320861b7c6c38291032a0fc406a40df8156028426a84592372040c428833b005e0f3c15d80ab005a1de417487751ec204fc53d8a75172e1fa4860402d814202ac87a864f0ee613540168c410bf20032016c0ab014243d432784d50ee61de418487091b7a0afc86380b30d9e167406f802d086238cc6af8d488d9f11641109026861302ac05090f506121dcc2fcc59d22850c26327877909aa1dcc22c8309005a002c08188508613193c26a8459001e1c5408181490eea1d4c37283090575135624084850c2d1076786871f036a1a8429986e70735037e07680de87ff321c16142218e3e06d43508851086200ba0ffc59d0bf6002c016414983fe07ec30c41038402081430c40a1820602ac0a480a10c9e1c4c24d83050eb21d440ee8dae83630edc52d40a18292040c05083ff0156028432b86550c42040c0a481b10ee61dd403087790a7e43041db87e9159e2c2c57c919f04410ede564912d02b72bcc51f8bf3156d028608180ab02921dcc05087750ef200540ab8305029e056c29a84d3076e470486044038fea2b221ffc53508e6286a1dbc49717e102860558103029206c4038877321ea0edc32486df01422ccc92b80bb1eea14f418c847f0bf10ede05583050a6a14f42b080bb00d60f4c1c1861708f20fe43ba83b687f3142c2068e93006d0ebe6318ace836310bc38e89608293040c05581b10c9e0fe40a480151882003405c8e0a829302ac08181b107f2193c1d7802d1c4e3f742b081492086107477e800e8293040c05581b10c9e0fe41d7802d1fba100c20e83ff0702052220ec64f00da069c22c82ba8293100c05581b10c9e1dcc19d80b9057a0cb40a44403815606c4327810307f20ebc713853f005a3f743b99141058a076c02587530eb61c54251800f0eea02e40308403065a29e453d8c4f12d21fb447084a7152d0fe63848e83057f06bc364869a83630afc00a81030ee6107405587790eea382c05c800d22c206c432b879d0282077c84b90068363005470580b9001a05640d891610eea1de43b9899f08b21e7c0ff82bb09aa077c0a08291032a1e8c1fc803889ab005467f84350a6a14f42b280b909a90afe0818773083a02ac36786490dbe195c3bc83af027a495c87a8fdd00aa3ef417491b901720e8c1d792570cae19243bc813d0ee61b7c29e85370702395c42f81a721aa0afa367c41d02061dcc055899f0ef20ebc0178e270702158472b83ff00da11643ba86df21ea3ef48219063027916066ef8af8883b02ac20e8011002a1b3c32a83d50b02003438f82388b0302ac20e87730b0225f2367c0ab0ee61074367897d9f62233a367c4590b030c74803441d8156160432a86490cae040c3b990591d061de4367841d12fa1c7c864441d97061074005804b1e1925f64c2843112f91b3e74180510ef21b3a2c0c1030ee602ac82c8e830ef201442c086cf9416019c04c90a08b0311647ba8b45005a1b3c218800f0e3e25f21d7c0bb0b022e0a081c0ab1826193c08183af002a3104656806f0e26055c40c861702b641a419e875906a232026aecccd159933fe0298d5c999b137c57543af8156304c3278cad0e260c1430b853d07a60eba656cc130ee6040c055864f08b20c748a145f988f63cda2c0cccd1959116619d895517161862081cc130ee63dd4055864f02061c4c0ab83050c2e0f4c23a806b1a56450c821875108c214d2081c0ab0c9e040c22c8c41001a02e420144598ee63dd4055864f1bb600b471385f91e060cec00783cf04521c545af41038156193c22c8c41001a02e415e810301c214da081c10301dd11663b98f750156193c6ed802d1c4e33fc1c083ff0a7a1c5405986190b0207ec23084590ea900b6016802f0c39389e29a853701720cec1c0802e9bb73dd45a287091396)) (q (ReplayFast.packedGroup 6 0xa40d98e17125e29da3cfc02914ed14b63ff8aa080532244065859b0f3e1e74014890b0a5a1c5c5e287e08a5b032c2cd890b176a171c296490b8f3e14b48888ce2817b032c2cd80bc8f3f06cc3cf890b1293032c2cd8bb5125e27fa485c0cb036629948248d44912306cc3cf8b630196166c35f88910e2e1f8418f8a64912314b43fd80cb0b361afc53a479f8ffe14b2398c6af0d6220ea35fc32f0fbd1696007800b001a242a2d1c27d145d14b629685a32222032c2cd8bd91ab1168e29681b319e624bc53c452d8a5a06cc065859b0b4a168c69c8f07017b003c00680bc8b5f42645d945a38a5a032c2cd87df0ac63ca42d1872d001e40b432091551c15169629680cb1e52166c3ce8cd90016003c0068017101227fc77a88908b47032c2cd8563171a3ca2296c0cb0b361f7c200c5631fc906ce065859b0d7e06cc53b42038196166c794820b0fbd06ce065859b0d7e06cc3ff82031a9e2992101c0cb0b3606cc3fd86bf14e906ce065859b10a206cc10187191e51081e4a88bb28407032c2cd8d39161d06ce065859b0d7e214439a8d3914f1032e04a8207019602ac7cd871b0fb6080c4d640cb8196081c0d990d322ce214a0d9c207131e168c2d28cfb1eee1e7c36283fb0e1614b434c40cb812a081c6c68731019610040d940cb840e38f406589de840f025410385af01561e744a48b1d0b4a1b7c66c917c963b002c007800d24ea0fc48d949499ac64594393917d1c4a1f6a2d7c20721a644342d7892f025e444462345af840e32020d9c16d0365100688690d316661e7466c85af0b4a1002103c095040e24bc4a480ab0f3a1fd41f8800b001e003493a8017101a36e44ff4949840e24bc4a48bb5064a35924a4c92f13be44440978f76925f169468242078ee62cec1038b1d125e353c609492f840e2c744a48b3b012a24ba4a4c79d19b2358c3ef89491cc92c7604a82070ef6433c58c8b3b0b46169458e81b31abe1dfc4f2909912ca35ec3af8e991a25357e59d8095040e2c74497c92f03651e7e2d285a30f3e41ba58ec5a50b46358c3cf8e170016003493a8807002e280e3888a02840f433c04a8b191676277c3bf820719b22c72103c77f219e025458c8b3b040e2c760d9877b163a357c4058a649abf2b8c5608ae515c2294c7768d1392a22ee2103c9df0b4616947bb87190b060d2c867809516324594103887f1abe2a5c5528aa114fa2a742558b1d0ba6344c4a88e2717660ee4310861a9abf29dc5b5c80b14d92cee59d8ef50b4616946af8c729677025406f89df1f422dac8888b3b0fbd3e8604a80df13be168c2d28d091eef385c838927496770cc459d8e17101649d27bac38107a902f60058e0b1c5a002c05e84349edb1b643aa4f538c8e185a7a1c11902bd3cde29f8c609e6705540034dc996a6206c63b8859033a0b3c6e44f13865e29da0e9c1d30375162e1e4858a9e070cdc870909123213bf60aa909c8b17162c71f4eed950a2b842558c409d33002c007800d1ffa259470e84ab1882242a741c14f02ad39b6539904514dd2fc64e78b0d17e22bca4e7c9cf1d322902731cab907262bd2164c2c91071389e3da85d31985377e324833a9bb738745f38e188407025405587230b4a168c103820308b22e5435086551e8535ce2c18e3e860f0d841b3904305f2078c06d83069acb168c80f4d5f864e0bb415d82050fb9344e53e8b231495338650d8ab3195b18ec5774c418ba62c8a085cae515c2294c7408a36812b02540858c410b3639ea643c2230ea532060b68a76988f10042d74bed82aa40a23d3c7a70a792cf64f68e7313d1042e04a87770216311c2af859b0a0e2fb43be8b3d0a6a10a46ac85c9190238f46704c81863e456a623c77721e12fc631e8a3e90c72bdc6138b008fcb09d4523410b812a1ddc3be920b21a6157c2838bed0a6a171424b8c470216135a3d3c47b0702382a345cdcf01d21f9205ec053084a019c05e46778cee2a222b4c5690d151ca61c08cda8a672c242e98af68763296c31a8a54848300dc20440958a66025438587290fb5025612087290a661ddc1d88d6d0abe1df459e80951ab2344c27fc3270e461f821d8c7290a661ddc4c7424189fe14cc3bb873104821df41d88e1689ff1ca429988530efa14cc3bb90d30abe2cf427f47298eee168c2d2859b0efa218c2998e3d0e510ff62ed83fc8e53166c3bb877d22191a260a18c1e8a671a243be85330eee31042af853508221ca46408bf115722c1c57f8b130f4e2c32640cd4f1dea304a5f8c6890e522ed43be85330f0a3e3c2e38abb14be464c5a0895920091ca63448c410abe14d45f6877d0eee35645f884a1093610d43ed87190e5203a43ef4c4f9ea62a7a620c7770d121df48868bb514ee1a243be8777221a2ed40b64c138fb61c5c6b988908f4f17643d386eb0d4e3f1459a4bf197da157c8f94b458072064250dc6250c5e2ac2344c77d0b3616942d1877710c6286c3be859b0eee2794886467794ae0b4c58045698eca1a22299c533168a15a42af86770fbd15a63bb8c130ad22fc45a287da98271ddc2998b450efa19dc3f28bf18e22434a33bc535060a19da5cbca670c7629ba5c1cb0f0c6a2bda33bc53701d21162299c781168a33643bb916f0eee2d1429a85370efa214433b879d0fbe03a40058532968b1df42d185a50b361ddc43187770b36) (ReplayFast.packedGroup 6 0xbc43486472371229e31e8e10839b095412880cd039a229a4a3c2371c2e23544ff80190fe641f2478c03308852356007800b001a23c446a89f3140e251a478c2371c2e06cc70c8631201a002c007800d11e225143bf8e1d04e62ecc4a9801920fa1e343d8823b0efa1dec4a588f30ba23e32478c01911e241f263fc76d047a206c6cc88470e0a1822503c31904cd00660d98e19046e385c318900d0052281c4878bb312a612c400c490f8366386411b8e17001e00344f9800b04f2243c4ff4019801e003400582371c2e31fc47985d10f1a00a45038cf519e61ea445980191c3a08dc70b800f001a002c4a38c350ffe27fa67ac00f001a002c63f88f30ba208dc70b8029140e1e343bf8e1d003222cc3db8cf49a8b1ecc7344c7f98fe27fc6a289f3064a099a487c269121e251a796c63118c131fe11b8e17001e003400587ff18e71dec4a241b3800e27fc11b8e1703664712594c38511f106ce007800d00163ce463f907d0052281c00389ff046e385c3c6900d001e00344f9800b095a06cc2a4894510123cb43cf8e1d04de00643bd88f318e623543db8f4b0ebe174459441b3800e27fc007800b001a31fc83e8c7311aa251c0b381b3058e006411b8e1704de3cf2796c9ff046e385c007800d00161ffc3bf894499eb31cc46a4c7f800e27fc11b87f31c2d06460e58c7e800f064493a82371c2e001c3f8907c8da310a4368856d07f633d2003c9f3000d233e2a084ad17bd1fe680280911e5917f64a98bb2832327cc0c8800720f916be11b8e17001a003c005802f13e61884315861d0ebd0646007800d001600ac4f9902304621fe40c88901046e385c2fe875f0c5e40340028a07010222044ad85ae8bfb42246a24191801a003c005802f005627cc8118231094619ac0c8840d08121d6c28385fd119d408e007800d0016005c11b87ef1c2d331e118866b1a4123c611b87e71c2d233e22f83b48ff306541428d44846f003c006800b0ff2005c11b902920f908de4f99023001e003400582370ff2005c4ff880319f108de816907d0ff2003c006800b005627cc4a38cc713fe233c4788657051208da816c00d001e002c3fc801720531fa48164ddf8476412a467c00f001a002c0178ddf11e627cc5ca85a50ff2005c4a38c73175223544678e1c800f001c6a25023998e351280bc8e11edd331e143890e991f152447447f98ff235125f5c66917d51fe6007800d00161fe41438c8e8ff31ddc006800f0016252c8119017051241f44ff89f317523874017802b2052331c3fc90c8a05341f4006800f0016252c3af80ab140e16448148549205b1dcc4a250298f220244806800d001e002c017802b10560f0c48087f99db61fe493a4edb8a163b6a811c9f3175238744ff826d201a003c006800b00520fc44ab8a0711aa327467c5017801e00340058c8ea01b405c3bb800d001e002c8064edb8cce3b6a4eac49d13a9405e2788e16a027128c203500d89ca252a7f9c051035e405a7f5c4b30bbe22ca7f2ca5f0ff6296a7eec0e10afd3f1669c8e5315b93efe806861c9f7b097444e88fd061631c4163823b023a0aa412981990237022c08d91a69f773e9c0378d751f5717142e68fa181ba03fa7bbc4150df61a121bfc50b1d250ae602580e108ba0dfc15c80569e8318f45d98b851f913ca60148a6b15322b6456b870b1ead3c56502802914493c0e3d482ca9ddb16342c282cb94f600a453542c985960b2274ccb170b122b72712c4ab1581376e2c88e3e9b73488c6c0c0291a09344e53785d314e50f561ea906900e2344a6bdcd6f14f12c865908b169adb16443eb4d6595a62b743548ad69abf3d342648d3995760e4c57b4d238942396a689c71320f134162558d2299f72a9c2a48a9699c705246184cc79ea61c4c6ef485590aa028a623c151000d304e3d687af15ad1ad613a8bb28b671ad42d94bd9812249025e2c11d04b1198632a866116062be40948316971b15241d743c1877a0f045974b799dd22b2a5b1c3f515ba2bac2a08acc96ab23f475d8b3b84b22d4c16d8c76886b0c1421a4b33832a064c115813e963b308459283231715287e1e7839f081116a64818ba10dd23eaa2d3c5a7005216a24d8cb0d15fe2d5458340058052001224ac3d1092a10224d6c2f9213e015a4c7c479090a17324c1c77f198d25262568ade925f02ac428c84314f51e761448a7a8dbf260c264459b84da0b7418ac5491e79080e2718a96819700a453d40bd959e3eec57c40959cc62b2a014c0950196166c01480ab1e2a1dcc66c88510f3a1f6c05e87a11292200c78140bd812a032c2cd80290156336453a80bd143e080a05ec0290196166c04a80ab0f3a214485880df0dbe02f2101c02901c71dcc53c40298196166c0148f7d01c6032c2cd80290fb61f7c3918e17066e29da071c0290196166c7be80cb0b3600a418a892f01c600a418a892f040629e427fc7ff14c9038e27f80e314ea24be065859b1b1a24bc3ed870b0f3d100636489b10ea50c56014820310123d046c689488407032c2cd8f290ac6214c10187df062a1004005879f101227fc7168d6d0d224212200c40101950c5618a90130f991e7e0079022836727cc6ed40298196166c01481b316f22c320d9c02903661cd44c78b130196166c3cf8bb519c5263e3ce80cb0b3634e2485c199185122466c084188367)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42dc09f80551a2d03a652380d584da299205bceed14d900b63bb80138156195c3b980290ef2004c016829104622eb4035837f1b22406429b853519ae24941b380e9001501ae7cf8ca10a1900b60558773005a210c302402d805224ba009c0d5002600443bc80ab0cae00a4016877321fa401c148837f108600e40358197016e1354782899e816f08ac72b837f0026195c3978537060a02dc367406ba04201aa06ac0ab0cae1dcc01480d5084a383c0ca86171fda0df40a989850bf6401c14880fb0e5e3bc41b3472f845636ba0cac0290156035470787730cae1cbc49a815302920f3c01c81950522401a397c0ab0cae1094014802d0bf61cbc0378e2c9c1f1dcc297c02921f903563b9802921fa02ac32b80671d0600a406a837f200d109601484250a5d217e3b0908a8a5f14bc42f84348a5f11fc3978e0f00da14ba86ad0d500521dcc8a050d58ee6327a050c0a10fbd327e64f90d5161143be19786bf0fba12146e7901e9827304c58587b315bd439651b8bf315c143865408a7f145a2fcc543501b959a438455d494b931e11e44a54b7381ca406a079c0f30a962dcc4274dd5a1ca09c46ea50e5949609dc51450e194be290c5f98af6a1af2bac6d98acca1ab1ecc56e508d952e292c8468a98a19b1c84391800aa1972a0c5408f6f149140f620a903c9a031e445544c599f361c6c68080ed0b4e003c62c84811965359e0f48d66a19308ec4334cb7878632dc62e50a18efa29a25ecc39317b1427e25b908aa1332bbc84c8ab299d316fc674509d8aee26f284cca5717e628ea089c1450225425656a84ad158915ee02a80510af61e22848d0ff205222ca845ca6f20fb291c5158a6917e6299a838c22f1a2d08e65258a2f14fa08ec11c505980de01b439941b383662bba783cf0720b204bc171506f945a08ec514506394962fcc54b40898112019a82cd09520af111c3ef4e059c0a295250bca170fb9415600585a70e321f6a0d9ca55150e1e4c11d81b2a0970ca41b2504581b20af2816ca9304762982814d05115161edc56b494992922b3a811c88110d540365388c5114cd3fbe3ef832900153f8609787a69f7f28f43548a3883af118402581d69f7b11c43ee4ecd84ea28a2674c9db05fa3f823d3cbb520921e9a59dc00905b22cea638cfbf0c2d24b6441892c96b7093c53b4b3385f61f323d3c59f0015148607685a683ef051c10981f68a3f25645a0899287db0fb486544478b3e111a25ac7df0fba373c238c4850b4d111e2d0800a823705541338b3320e6416c1428aa905122c541348af914c22d4458585d302aa194c185861d0c32055c22c86e919d23b340748a93230e08ec1638fbd0236111c3378acf0efa2d6a223c3b91616174c51289c3112a223c4958bc105560aa40d0819d033e111c3d38ade888f369425a851f0a4211c484d84470d09046e163823b06161e34432884b113e223c1548c7104a6066408e811a9f7b09a47de4b3382aa2f9c32981550c3a0f3c55e8619002a2d4457c8a6116662aa44218b1509da2c548c2863b1fdd2cce0aa8653050a00e45994fef9616174c1a0826f195e2ecc58b89511fde2a4c591877d1b713fbe67482669f431c34387800a9c673fbc71942db85b2002412c82db1c0d2d5613581290c52174440788fd18aa17cc16c825508960e343b4876f0ec62d527cac0e504cd35b643289751ad93e3656887eb15bd3df634d847f0d3d3d261958f489ed30b0415d80e906793d462ec8ae483af0af40eb80d900ad3d2e25684fb1e9a13141c7808f1ea13ce60db82c09b4f176c6d348d586520c9c46a434f869e41d2734c4f1246539863c2900a9c2f11547f88e169c5f38bc8db8aca9c5f46dc92f4c2d9e9a15246164e1d863a0aea70cc71d0e3e002a112c31d001501ae0358e1906c208940bd861902ae1cba70cc0e51cc21162035c36906c605ec7b4861880d31bb4586406780ce01ac034800a9c2f1a4430b4d9d8a9225b268dc6c709421d4267acb5114f533ce821831d06c92d460aa86531d6512e65678a4514c22d4413884b898e72b2c2a48ada8e2b1c54389800a97db172c2e484a30a212d6e0aa826710862d6c19183371fed2d6e105884300161c9438990e6969b1c4c680807f08fa485c82b8b9294170f4468f429d853a2eca501c4ef09ca2aaa4ffcad30c7228d24f9caf70c72290a4b2c1d10469252e7d085c4928f1ec43db8945955200a454c490f866a0cdc5f6800a92031e4c7ca48f3801621a62cf8f7c8ebf12b42c88d9c8b5f164468d45a58fba2c5222bce8714c90b8e19b800a836736e4425888f036608e451741b384860b1c12881b305c642a211cc243153a2a5c09484ab180e38ba0d9c35d158500be5a68ac8801f37fc5ad87dc801b35d422b400b805e2594006800f001631cc00bc00f0016003411c8017046e46aa017c00d0016003c11c8017046e385c50581b31c320034007800b005e251c3af89f3005641f45ca85a50472005c2d782371c2e243c8068bb312a6203c740877f1c3908e64a3875f0056280c83e402b928e1d7c0d98e19046e385c806800d001e002c017802b0f9e1fbc3f387f10f3e251493a877f1c3a09cc11c85a510d223cc31e81290ba62ecc4a9880f0be60e1447c890117463ce211cc2371c2e1fbc3cf89470ebe0034007800b005e1c2411c4869928e1d7c006800f0016) (q (ReplayFast.packedGroup 6 0x8ec8a6514f900a480a8a6cf3d0eee448a1f8c64f0fea1c4466c8bff0ea20cdc23b83f0a28f1fac5904d6f9ade0a1c89fc32304c144e64e686a3227e193c89c8f80a27f1ee46bd87790eee2734143913f1f4632844d4513fa2461ee40558d6515de43fc4e682871f46447485b8b2113c21d7a89ec09110a944ce01988549f031c547c09132a273273435187790eee3774891913d223a0dfc7908fa3094644e43ad85f906ae352289ed123139a1de46ee87b907ba328489c85f9199235ea89cc7b920960b4c11d87bd1e7944de1949076a2671c5400b82290ea544a68948ae0a25f45d43fe91298d522b92891cac70d522b0a88ecab50d522ac2865c3210646002a825d0cb20963efa6eecddd14a9432e521904b84e209f4030897c9feb0be41b1836101fa397611780568fc3111c3f04bc38ca212643a84b1d8e220192509c0fb209516ce116889a895f31dc2d9812b0bed091686584b7225217e45478bc315261fc454282fd219612bc53f8a130ef62a1c1c9863b0efe292427c878d14c6397446e88e317ae2dc44a98bb3163a2a242e885f3048a212a72ec5f9151e432c2578a7f14261dec54383930efe292427c8e5c97874474509c5f9151e2a447fc8fcb0ffe1f9c5098bc2963b17e454784af14fe432c27c8bb31fea09cc58e50cb8bf22a3c540877d1522432c8ff51138e062f2a865ca810efa17e454790cb1f95444638587dd0fb61a6423e88d4a1c31ffc53e50218e123acc2008b688e87194c7d244af8e8612bc5444743a04217e454786510e8512be87085f9151e408488e8a930fde2a343358a2d0efa2a043008005150612b427184aea1c340842fc8a8f15223fe47e587ff0fce19445e1ca7d15262f0c54450218bf22a3c8708a8920422a4c8888a911ff23f2c3ff8a7d178741245e187dd0fb6167c46a4bc38e2e2f0a888d021223a2a4a810c5f9151e3fd43f387ef0fe22a445468a850efa2a0489484e3204212bc516502189463444003c7c7000d3bae2fc9020988f311c3d34bab97563bac26250e194c62dbc8708a810efa444a870c5f9151e12dc271911121c1447e19090aaa23b31bc5b74a139426298a88bc4a319c61c5440c51139522284e2fc8a8f0fce284c5495111950244a45319089145a12bc54885f9151e1fec5468f0123fd12be2fc8a8f13ea1dfc3bd8a49095e2a1c048863d176631844a9880f17ae23f476e8449004d31667cd832518b1443e14387a2a21711f42904cf199e2245a882d01521e140a631485d1101e32647c29028a1e313bc1e188c511d62ec42215029901e23f460e8f8916953ff646e84c69b83048c7f68eba98df1dcc5478c6f0e872a343a18a629af319ac6834a138fea111c6008dc10fbd0bf642282fd10d343c481448459522209c01489c085fb0bf45498f7714c50bf6509910510d22a4c6bc856324261f344de82fd085221149078ffc90d319e44345105a20a298a434d04910d144163b98a8f0d8a2a347bb87ef15252dde783870b0d8a2ddc8a48a17067143ce1428360800f08c4251866b198e1d6c36286d50dba19044e2874901fa121460a83650416001a870c5f921c23fd454950e18bf22a3c53e90cb10122a32865cb6f18df432c53145f996de298c3b98c6f216e17e4865c12f088e1f7c3ed83370e2e3ff285bc2870f4e0c9441a8fe98412097a637ca930eee44a43b98a9100c21dd43bc8b6f14c61fb46378a7d050e3e8c03590e096df42dc7f48a8f14c62dbc91f8fd7976a0c943ee8fd708e12dbe5b790b69fd33fa485b4b1da11228b2326c64d163a37f285bca8514c62a443be877b0ee61dfc5408a87151e292427a90b7145a18f41398bb312a62f5c3f88a930052432a878c029230d42de5488773151e42dc5498b1f21870a1461750b795221dcc54787f11509422e1c98edca04312bc5474fed8ece1dac3b784be9eef23cc6c690568e871cd440487ef0e8629f45499049176a0c94744c59f203d21a64348e889e0b33643298bff001e1092509ca130ee63fd2778ca6f0c6a29d26eac8dd12c6131c3e18acc9b93174465b485590aa131a246caeb091a2c3a3dac7b51b91143600e850c836737540d94c7f8ec631fa11ccdd5047103ce04780f298371ed475248c19836230265bc793196d1b4601486d08ff313f43fc45af8bb216ba345c0eb0d150ff63c983fc9ddb00a48b44e0f9c1e434a741c77521a5376e2ec8f768d6f1e446ed458b89be162a0ffc0b503fd188e31186b681831c2459f40b1805244fa033c0b100cd02d605a8066817702ec03340118022030205fc011017d38ce51a8549146538b667d8a989c1f439c700cd8d0f4d37e656c8add0fd22b7a6d7cadd0b0a2baa6c8c8051531036e4008ad881a7036c0698f389a2f332454b4ccb953212b454b40f595d603d455348f39b1a0cdc47949d9900629d24cfc98506660cc447949858fbe1f743918446926b1524534492fa1862b12422ce571c65209e42289d915211b2e3ba86ca8e5f49347008b9a8d971b2c36186cf8052439a330c6cf0cc2296a367c23b151a308c53a46618efe29d4873866104c119b66658bb28cc30c9453a446188c20d8c1b080dd03ba015a1a9c78d0c7a0d4a2fdc827065e1f7c3ee85a10b3e3312286c5250a4603141b78b4a884b03b422c422b8f222c420cac66d16223dcc3308a4482a72b8c6fc8aec827f) (ReplayFast.packedGroup 6 0x142c28484dd06961dd486a87cf1b7200a43ca8a6914ce29ac5398a6f13f61d741c985d3191d026e2e8839317ca4322017c77300d6026c19a83370016111c7bb832501a2142428584dd0b5a119486a85f90f9e36e40148775171206cc475891b005e464c1d0880315fa317455b41b38bf206cc3c9899b212106ce6868b00805f00a4462891b0742464c166802f15662b1449789a8805f1f3c147879321fe0f0c0d98d690c4e00bc4ca81f30472165a0d9caf1166a2bca04dc77514de142428584dd0052026c3b98a7103662f5c5338a6914d629e41c98d9c83671dcc3e78db9005223ac435858310a629cc533862714d629a44898a78813729c4014850b0a121f3c6dc80d10bf229d486c84dd1bd217445348a6714d60e4c1e187b70366231448d83e307ce35a404d873717d106ce2e8880f116615f41a5877f14f10346068806b065e038a068c06b06660cc400584470fb61c5c374899f21aa0cbc18f80a10f9e14246dc850b09ba00a40d98677123624844658bfd14ea289c4938bd721b229cc3538f4f13ce30a4875811114ea1a9c3168995000229ac28a841708261f0c40d904701a2070c41d467780d60ccc198800b088e1f6c38b832f14ea0284035899f065e19dc5398b3514e119de285806b065e299a0d9c4dd0366408c49041b393b20e82035c5090a1613744c2806b01421f7445587df1b9e111c2cf8209203e1de40d9428f90062ada0d9c7df0b0633e43e78db910d623ac5eb8a69005206cc4e68b2118c506ce3dc802915fa295c562892f18c623741a3886b100637dc54f406b930a43543e785091b72142c26e80290bf201ac67e87b90ef210740d98ab3158a24bc33b8775135106ce86a879319ee06cc52c9131131627b4527828f149906ce3c98cf70f72435411d82d303662ad455585d90d4e1524048884b1ba906ce3c98cf721aa35ec1e18d8b0366377267bd0d514a22ab411d8d7b19ed37765638ea5149d0a3e147891a9af718dc3168e489acb32745624cf795aa3cac56b4cb784e2291a62dcfd50fc1303656b8ac714b228f41388c9c9643152453549138a92244a4e6ca590bb2316a035c06b139a107457e491387261aa44b6891313b927362858ab70a122b244c28b050bb21dd457986270fba1f7c3748fb6851f15245eb8bfd1a8a08fc7a582d50d621f0a035c9850a161424014877317fe01ac5848afb15ae2ad456381b38a921dd457882131d7101ae5ff85f90a16142426e802903662b54035828f14ad26a65778ddd07263f043e1406b958a1dcc5808243047632742cd8271153e28ec3ba806a8b372c042cd8ac48393024455f41b38f261764284850b130a43544d481b3039108e610985491d7106ce0b386010bf21f3c2848db90ef21dd403090b70472377c0d941c98ee617e428580390f9e14246dc84dd005227340e486691dc2415a0e4c773148628cc7198b2116460722590cc0d145127361348283050e0a248468a29148641bc51a859b146526a62ec87cf1b7213744d48779069526a63c9860110ce2204777886a9157342482b441da2ca415a050c0a1083a111a3ddcd0922b2111c369c7170da61f7a2fdc033123644121f8c5090f45084e109911d139a1ee42fd897d0cce1eec90183f10d46201489484a30a161d6c3d181891f7507ce30581f30c0d084e3dc821312fa17ee3dd915c88d3014c250845d1d91084e3dc8d7b00c21eec9018213100a44a2109c213051213bc3dd92030f7200b46b2877704da448c3f68c9d0bf217ec590421389de37743c990d507ba1eec90183f121fe273439a87b91f7e412c4d48213028e05140198469141a22ac89487ed164200a46b284b121e222cc11d85f91a12111c35f48ab8f76453a234c0331bba0f0c1f890ff1156273435186a9025228548148873118a246c0bc83e919ee264a109c4ef196e0fc41ee89a90f72412c7df8ddd07861e4c87f860b124601741218b3d1242232c3dd9203139a1cd40198c9702ee11a4109880511e132de27783f107ba26a43dc8ddd21fe1eec9018cb7096235940149160a28f0dfc65051398462226a897d0091c11226e251889a9bbb0fc48aa47bb8f721eec4be87e7164244bc4e68fe11af51eee3bb91230f720fc40558d65095a1eec3de89cd227244a43f58b210ef237748a38db30bf22374684831f1142161429280a51b1235ea89cd1390ef2377289cc3f12272448c3dc80ab1aca12b44e682431af60a1c7d1911d19422fcc7df515b8bda132a1f8c7b907e235ea8accd09226f111c3ed511f81f61d1c2508cf29adf168489b43f18f7235bc1f8897c9adf4564143911f1add0fc63dc83f122b535be8ac915f139a1a8c32787510c2e11d46b7801688f7120423d85349a7b1e4469e5159a2c60fc64e686a30f72459c192920307e245628b3cbff1399186e32981550c35457e3dc89cd0e222c8438a915f1ade1fb4901515f8f72457c4e65163a4061ee48b0c7ed16412f0e3898bc2a2bf1c4459087e712f945763ff9202a2b71f9c59051598ffe25f28a8c28502aa00e48574cad943632b28a3c7b90b5a451c897897ca29b1d4c6a98732a28f1ee48a8904b048616b48a38029229a35928aacaef0d522bea8a3c7b9228d45463dc9147139a19a411d87b90d460a5c43480291aca150c40292031f4a1ddc388912321fe08642568da8a29b44a42a18ddd05a6))) (q (q (ReplayFast.packedGroup 6 0x6a486343a1a006037c41341b383662b9a1bec4e5159905663ba8159099e291457c877914c204a40ac8aed04e21dcc3bb8b17159e36e41d0902d199229ea0acc77702b106561e1889511fa2d040f990f082b306543bc877502b107d607d8cf2832b06543bc8a60832b07d433381950ee645120cac77515f2090c0fa866716220f3c3b98b17032a29ec3598b710eee0a1c4b580ab159e400c56f85490f860b4c61185f883eb142c0fa837c879f0ed428586550ee629ec8879144876b1954285829f09461dd41fc8037222e0f3c20784d3240d0cae15d832d0656002a1bec29f005e43d214fc4a30cce142c01b8edb081e0df423487750eee0ed20facd9b0f45058e373802f053e058c0fa8a7b12260a1c3bb87790f461dd4285908902b1244e48989358f72166a489c1630dce00bc39c48c5993a2b02455c90f1a391ce63b98b168ddb38fc8e988ea8dcf058c37481f5053e161c3b990f68b0f1f742c0cf930fb512e600785a6853f0a7c3b98912853f24d40b18b110dd21dcc017917d1eae29d20b1c29f02c61dcc5874163853e058c3e781f50eee1de47018f2521f229d414387750f46210c28583b6853f1bb43b9829e880728f45f98ab483eb1dcc0fa80290972251432b85870dda28fc4558ab70066286437f870103ea00a492a86490b02188427787eb130a1ddc48a8403225a2f8c4658393071e2d1c1f5429f853e2c220fac1f50b0f2c24582829f90021fa4572802f161507d64a589450c92195c455862103ea2bdc5878a43157649540198739134a290c52f918d1d0209c467841f5928a195c4cd802f03ea1b9c51f41f5933600bc4a2864903ea174c85941f5933600bc45581f5156e200455741f59296266c4a2864922ae435437486490c420a7c0fa448b986a29aa14fc0650bf200bc324880115c20a7c529802f08db30d4536429f84e2413a0fac0330dd201942fc802f0c022bcc56c8ae70a020a7c49c819f03ea11b452d8e1118a62f04486446d986a29d214fc5430916161c20a846d07d223145fe88b1124e0a7c3e1493994321f3c49c8706933725143248657115618842c084b90dda28fc56c898516e2238c4cd85490eee2b224cdcab70eee100c2568b6c930b38443bc8a5a929745f40179006928b252c489893582c6251449a8fde9297058c53a8b110dd23d5c0b18b11005e45f2455c94b14ea252c32a816311562c424a5c6551226058c4a589351615252e32a891302c61bac4a2cb03126b00bc40089d092272c0458786eb161122ae01786e90fba0c948be44b996222c2c7ef8b030cae192432a8a450b021ddc3bc80611d0204a448b8899097120d68568b008feb432c855800a8f3f1c2434d475d8bc635ac3128cf516051cde39b839b0a6e14ec23e800a8e6f02e45c346f38f1a18c46a285fc8de3191433bc27d176518b66b190568b37125c6ac457d89de020214ec27d0a0a00cc14e45158b0a16344a244978f72401c01790da88f3163c42343e78f9e34021d0c55317bd0cc60818e670ea9070e2788bb283672b647b78a5a805f1dd401740d18de61bc2017c77901a2070c01781b30e221c9c392841d088e0f9c00541b3838600a43bb877300c233e410c81b3088e1f643918719040a435487f8213051e11e44b487c3066242dc1d04479a1aa1f3c6dc80d11222219411d85f900d629d47368a6883671f3c3bb8db9043233e403080d103861ba401787df041606cc1f3800b0e4211e486a90ff0426171429f80851006434477a8bb50bf20d2c1698c1087cf01bc5b941b38386082c017871710a606cc00590d521fe084c0728337066617241a58d4d0a7e3042074c88f19bd034606881c301d2111c391872721fe435410287190fb2160c01487cf0eee1dcc0308cf9043236e48ab828f066225a44b18865114208ec2fc806b058629ac53480a50a923a8a198c7c3208e38b42a4880315b103460e180e9088e1c8c39390d5040a1c643ec80d1005e00a474987770ee6018485b8cf922ae0a3c19889690f860e8649a8a6a8663244492e8a72851f0b1416982bb0bf103a60e180e9005e3a4c01487770ee61f7c8248c3d0416002c24b898f0b8a03f401b857f08ba101a074c1c3005e1f7c10580e906660a3c00540e983861f7c105802f01d20e8438887250caa002c3d180e5066e09a42e4853f0ee6455c03085f90eee1de40718d4d21aa1f0c1988968874303a486a80610bf208ec3e787771b721dcc3bc81c30fbe082c017802919f2086487f82131a9a212c4b187c30a7e38b42e485c51006039424b84a30f3d03a603085f904761ddc3bc81c30fbe082c0178f7721621c2c19c8cf901ca35342e4853f01d23cf482343318476224c8a5428f892e3eaa0e1c7790662034401481c3051e08e43bb877300c233e410c87dd0fb6111c19383a10ba22b542cd8a9e87430c9c01489c10bf21f3c6dc884b111e0b4c22b8a68851f0a3c198c7dd0fb60cc422341c38142070c147c34b0473423c50b88350015070e85880d100521ddc3ee87db088e3e4c3fa86210c9e19545348a6714d629cc6fa875d173d034606890b714dd06ce19383290016111c5c440d194de034419a84470fb629bc0688335066e002c223802f1295034653787df088e04bc73b877315ed01ae19786bf0b423a22017c779005e01ac0688335066e111c600800a81a300bc85880d100d6) (ReplayFast.packedGroup 6 0x1eac5b687c30d5e19fc7204b6d8f721e045b14b59892e1b5c51b88fd04562ba41398ba7023e22f43c6851715c2269c01487970f72404422c88b1113a2ff43d582d304761a8c36186e10f862dd4061854d18ca20ec84d89a1055639547a788b306163f9c34190770b0614aa36bc22b092e2ba43dc910d0dae0c940b646d78f7208ac88690110462145c24b8ae111fa2ba45ac82d30476090c13a825307561b5c183828502d90eae1d58b4315812d66169811d1f5d2d1e32f8fa48ad708ac4dd8459113a314c7ec819f014e2d6224bcbfd05a61eac11580290f2e150c3e187fd13761ee4886901108b2227411d8497160e1abc5a3846516da0c2c6298fd9033e029c2b54b6d8e2e1f725a3ce6517fe2bfc8938b3589623d3a24bcbfd05a61eac11580290f2e150c3e186a3092e40421d5c65f046217fc6a9875b075a0eac2524a158cbe08c414281968cff2274632867f1429268628c8ee70212395228bc0290456145c3cbcadb0ffa2b4228bc9a10bc622c45fe87ab05a6145c2a187c30d46084c38586990822161478445178f7208ac886802911fa2ff440787ab05a62ba459a87c30a2e04ac65e879702da247c5d0832516ea3e6c7f3451797fa0b4c3d58b350f8615342a7822b15d21e344d3802908b2249c11d883b168e2dd42e988b30a2e3b9c0d0868c968f08ac57487b9221a289c4d04b358f7208ac88689a115d2178c1098a278e163d5c0b64a15a1360aba4d0c22b2021125e44e870b092d036e06d8ad08cc744ec35989a0892f28543ed422b8eee06ce331877504562ff43d582d3092e06cc57c815915be2b3c2a487c30d662c444d7c6690f3a1e8a0d9c6630eea22745fe8bd70f560b4c3dc8243005e2d8c3e186a3042626bc0d9870b0fba0c2c62981990d3506ce85986b3036526be0178ee502961c2c7ab8a68892f198c3ba822b17fa2f5c3d582d30f72125c0178b630f861a8c10989af1dca052c429870b20be169c23e8698935f08ac5eb8663092e1ee40178b63135d28563ee830b01da314c2d3819908fa1a724d7c4dd17ae36e462f449795be2b3c4a484970a9236cc57646638456198a497c85102b119ce08d8a7a8a13135421244978a122e34567447b848632dc515422b8eee19cc11587eb0eea2b82115c7cf0ce643e411d82d311fa08ac055892f0fd226bc2f18673092e1ee43f58a15146e3e7c148801304621c246de90190ea61d6423d83f31871285647e8e4a925f19cc3e78ebe8ce719cc74b8673092e23f412185e30fd22b248a384bd897a09c45194673892e08ac055892f0fd223f4339823b05a626bc3d1850b09ba1dd45eb82430122391c50a8843194229d250ace851bde28c24d7c64f0cae3d72497c22b015623f4339877505a608ec4d78657125d26be3ba82d304761e8c2858dd91c8e00e4537811d1d6a28e2339c2d30476315a24bc22b01561fb43e788fd17ae0b4c3dc823b22862a5c24b87e91546193c2f38c570f45179e285908b1529125e3ba8a9c84571fb43e78bfd0f560b4c3dc822b199638b454c9143152e1f0c2d68497142a1fb44cb83e70bcd08ae3f687cf17fa1eac16987b904562d8c7c687c30fd63afc87c89a7095a28543c885e6845723f4169823b045609a414884bd0eea19ca25ec2d30476094c5d38243012242a2115c4bd144e1eac169823b04860a5c3ba86730fd234141158fa30c9e32843d184dd0f2222cc2e98c0d0e1236f481086a11a363fc2115c7cf17fa1eac1698ac91a0a26dc11585490bce1f0a339cac3135e19ca513c8fd157e0b4c11d8e4714d6210c51a44bd897a289c3ba8ad2944f12f45138e9496431fa45644a2797ae15246314a1585a608ec3ba8ae1153a26be47e824314de0a1c7d18ca1125f391c51c44bd8f9e2ff43d582d30f7212f44d78ac515aa24bc84a87c31a32179e35486b90d76116444e88fd0f560b4c11d833f1d7617542f3909b034a383472144bd8f5608ec3c785d11a0a22ca22cc459143a12f43bb8a0093b320043f489d1944a00bc50449a9a0923e8471e913688b323f401f803b00b2016c01e89a91e2226644f4878d0f5608ec3f387ff0ffa1fec5128f1513f2282450c84b1116617442e98a11142a2d343298d6f08b23e6a4e6c3c30df23b8a4d4c4bd116b1e0450044bd897a23f42a48a05116a287404882d30476094c25b80ab04e226964f4884313e122d62a487e71e290dc61b88de4907b112c22487c28797068441e437980aa01442bf437386e6148c71f843d06f211ac1cc88b5079504ee12d87830275198e014866314f5266e3bb80aa8cc71ddc014815907df210c05540cb8eea00a43bd90e71336395c3318029162a0fbc3bd8b1701961b641168caf1aa61d6c14290cb0b820d9a4cdc77b00524422331c77b00524424014877b0aca198c37090e68cc700a42af8acf1cae0fbc3bd8b170cc62a4c3c18a61205a0b4c5228b15162e428c873822f0eb6476425184fd11fa2af44a986f08cc700a472b83ef0ef6032c58b9083214608bc18c82e91d4d0fbe014877b0cc619241f74663805200143318158931326240054985a19630fa331c6630009251613a8b149273056452282731629244e13e8a4490b7191c002482381722e02387cca3214a002c18e8d491f611b9e329800488d3175c11f884a879f208c41d885b1f9a206a064c0c9019a028a0d4c70f0d36)) (q (ReplayFast.packedGroup 6 0x19da28dcb1721be218a28cc75d0c6a2c42267c0fb0b820ece7d08756834b06bc1604159876605640d2837f0ee6142c267900687671dd40ac88510765133e4d7815887671ddc055894915be2be458185d1157a189c05e8acf02b213841e18793099e1dcc3348779162e00e4530854907663b7463e88dd023a2e943448192899f2c0c55e8777159e02ac56f8af916221ce42a486b31d710ece3ce8158834b1ddc267877307422c5c6dc8acf15da1dd457c877914c23dc45f1892f02b20a446dc8b031a3217448648a7b18462a4a09fc291046219a45f58779032e045409f402b8a0a489c378400f91fa0b4c11d800f005606941158b15148a266457c82430f02476456741a5801e08ac1d981a521450ece007822b21d90696007802b04562c5413a800f0a3600ac588822b162a169408e88fd17fa203c3d582d30476094c2a681a515f200e450a8a7a834b08ec3d584590456003c2d2802b0a362c440d2812311fa0b4c129812b0766203c5fe811d162a153411885188a9b022c89c8cc70d461f0c29f8091159e1e042838af909ae481c1c28715204a2c0a28cc0390a32065a1d9c167162a1e3400f880f0c421b9c32f866b0ca62b7c57c83b3157914661428a7a87672c0c4098da719322d2a1d6c5071dad069647e8c0f001e00ac1158944805708ac00790a3001e08ac3dc90e704561ee488385a504560b4c11d87e7005604a457a88fd1c8e329a084c6330bb22732015c22b0fce069408487b904860a5c5208a77050a00aa0d2c7e70c42169400f800f0456116444e8bfd101e1eac169823b07662b6c1d68a410cbe19ac3298af51572460457f812b0246369c2e888b319323b9c84d887d107606942a78c92875b08ac2d288fd04760b4c7238acb02521e0457a41098b4a08ac5fe87ab05a611941d687e702121f0c28c8adb0767216c37383b315e914662d2801f08b222743d582d30476153c2a68519055639540e084ea8a3315342a7822b0b4a003c22c87ab047614642b48a410cbe194c57a918115fe04ac3e94569803e04a40928af50c8e46046d38afe8213126c1d687e704561884232806f0b4a007c00784590f5608ec35187bd0ad22b6c08480a70ad61abc35c8b0715ea3e8432f865d0c8e1d5c5208ab923022bfc10782710066369c6cc817710e239a435ec347010104262d2801f08b222c444e87ab05a608ec1558e550faa0c4c0848da50a4915ae2d281cb0d4608ac00f851b08b213ac2b58b070d7a3e840948757046229022b4c6a310b600146a88212875b1f9c24d85a5023a08ac47e8bfd0f560b4c11d8297075a2b2c0488e4704a6290453b82690462063c3ad81550d461f0c04b8c72875b08ac2d287ab047629dc24d811d0ad229040948af5075a16642428adb0ea212c426a86d6875b126c36c8d530bfe08bc1d690090e92015a2b4c49b04620a140cb8d55031e1d6401c81550e1a39ec2b446d98db21b848048748805708c48658367084a03ec89c802b00723b8233fc49b1aa61d646aa804b1f31169647e823b05a61692316cfa10d35169674d8cbc8a3708ac00787b90e6a439a007c22b0f72003c28d8d588ad32cd458340179c7a005a28dc23b045603e401484970a362cd431688bd0e4a399228dc0f9092e08ac5838e010a3514b638d88bc8a3708ac53b80f9892e003c07c8447176a171a00bc8bd20921c8400b40f9801e03e43dc8fb91b1a003c2e340f984ea00a400782d317fa1fec56c89b70f1a125c22c8927113a23f43d587b904762e9c07c87c30a9a153c296883b1b7604ac0e08a3f15e60aa4157830b0a32146c7a785691f1e1ba447a87e08a5b003c0148ad9136e08ec632889d0f56268472688b281f31e3400782d30ff626dc0148ad9047611643d586af1c821eac2f086b10cfd003e014822b01f22db424b800f13ca111a212c361217e0c1a007cbfd05a61eac00786a30f8614fc24b87db064f353c38b8f9901f6005a07cc7ab0476003c2d2878d11661ffc14b822b092e2ff416986a30f8603e419388bd153e17642e8852d0d862a72193c00f0b4a1ffc24b88fd16ea167c2238bff175a10941938647145e266454e4b75892e0a5c11d822b001e2ff416987ab0d461f0c07c87da8b4b0a5c11d822b092e2ff416987ab0d461f0c07c80290dae16942d087da8daf2bfc59a9127160e22cc36185d115e9169624b85a50b3e30022d2c22b002e2eb452085870f9e08ac47e864715ea25c472f8e650b4903e629f80290e161c4438b87190e7e111c00585cb01f21b848939090801f00a4115823b0dae003c3888b35001e1c5c38c800b0e221b5c014822b04761e343ff8b7506522a7c5b68f4e96eb003c24b871920ad2db62588b6c966b449c59a4b7393762cba5b6cadb0ffe2a62007c6d7092e08ac3d5823b052e08e45b6800e966b2bfc59a8ada96db125c45ec7dd0fb60c9c223400fa19e00a445e87ff153212c47a788b3153e174c5ff800f153922f6867802915b612c47a788b315fe174c5ff8af5001f1f6c00780ed12aa21fa36bc22b05a608ec45e852d0e161eac44e86d68a5b14b45834b599ade3e0245ec49713523f8453945179b7222ca24bc22b113a1eac169823b2022125c5ac851715ca1c2c36bc69b03320aa418587dc8a2f23f4169823b0456125c57486d7146e09cc5d3811f117a145c570878d134e00a43cb845917fa) (ReplayFast.packedGroup 6 0xa1403f89fd007205ec5088155164a42bc1dc8a1902ee0fa20bdc07f0c5e0f0c1f44141864a05020b7c15700f627a40bb862f143227f436a913882af13c401e803f00b2016c01d8f1100fe01ec4f4815717662ee40bb863b142228644fe81551bfa40ac865415782ae28944ad8603066201f44f6807f00ee01e405180910efa28020abc157141201ec62389e882af01ec4f482850fe230bc512407d80fa28243fe815680fb05bc0ea84f100f627a4140807f0f1a01dc02d8059007e01e401d803d20e632245dc862512a625644ad880f1682180c051808b00fa096c3bf811d17ce28843fd814302f605f450c84a30b5101f62b48a19089e01f20eac07b13d241cc0ea44598c762eca0eac9fd09e201fc02d8059007e00ec01e8c890c5e26544648959177205be3c18a0c80ff01fc0b7827513d905be4f88c35144a05bc4f8827504f627b44fc844f03aa30d4512444f9fc21dfc1988a2487db197c42b417780f627a431a862b141a1934508407f84f627e203dc177143a09f40bb8a1d00f601fc198c7e7144107563f78a1880ff01fc3bf89ec80ff05dc1988a1c80f705dc50e807b13f2289403f8a1913e23c1c4058a0880fb07544fc407b82ee287413e83ed144228943be8a011e2a113c504854102ee287427a8059007a016c01d803f00f63224318807900fa2ecc4ad89090b62160c5da89f0889f01fc50c8a251e0e27c21f6c177143a1ff450487ff13f201fc50c8a251fc227c203fc177143a1a243bf8059007a016c01d803f00f632240bb8a1d0c62059c4f6827300fe2cf4604877d12b242f450043498efa01dc03c8a01095a150427b913c82ef09ac0bb89d9143108de04884fb17e905de02c803d00b600ec01f807b00ee01e40f089f90eea01843bb8f11140202ac50284ad0a922fcc4fe82710122215426e8f3b050e27c209cc943027105be3f88a0880ff1fec3bd8a2080f700f402d803f00b200ec03f89b302de27b411b8a1d069228840bb807b141905de13981290c7a229c6028dea80f708dc50e834914421fec50c807b0c8a27f432387fd1412128c3f387ff144a27e43888d6f19c6206203dc237143a05bc4f68273069228843fd8a190c8e01ec03b87e70ffe28944fc8711163a18644fa8143001e21cc0bb4349846e28740b7834913d90f962768bb2869309cc198c03d00b600fc02c803b0ef61df47888a01025218f46f58c0912b2138c11542b3901627e211bc23704d71dcc510423782de27b40f089f902ce09c44ec8a19046e28243f58a250e223d5c4f8423780ee01e41da877713fa280404884fb0146213c5eb84591e9a27d406f8a0483c320143f689d082df07840b7422b8c7a2eca0f0c15703aa27e43f387fb0ffa289450c8a091ade1c5445e41d58ffe055e3bf8a2080ff113c03f8a2102ae27e43ff816f8ef228720abc779143a1ff43f3852c80ff113c510807f14321fa4400852d0b3504f61e9800a80ff04f4227807f02ce1c240ab81d502de283436185ff0f0221fc6de81030d322c9c08c845107da3fc43aa83310e1e08bc0dc416f82ae27b4384844f144201fc0b38eb30206050c08c815f02de08ac4fc82dd03c108ae2278a2100fe3acc0a1816f10e611644fa8b1d144a1f9c6648a1c83c33024457807b00f209ac1a487ed06161f7451241d582ae075403f8eb316d20acc0f08bff1449078603f844f14421c243f587ed141227e468d904282af1c244f6844f144201fc02d8059007e00ec01e854d1e22055c0f083e502dd0786162807b00f221cc6048459115e27d441789b506160bac4fc826b0691055e01e803f00b2016c01d807f0a9a3c4438489ed089e28840ab814302de21cc22c89f505822e4c34d89cb0166385a0b7c12900f601dc138816e82af01fc75941418fce289209ec9ed02ce016c02c803f007600f44af84731e2204f40a08d87022a07840ab879f1431055e2278a2100fe01ec03e86b30c721fec50e861902ae1ba438f873b046e24f449d8ecf045627e470e89f488e7059c4af847314321536361879e88e7113c51087fb0eea2872227c44f143211cc4fc8809101a1fdc4e88a1c88e7113c50c8773143a201c3f7852c889f01fc0b3817287cb050c75941738e121b1434d86990ea61d4420081f908e6113c119800b137a015c3e680d91702408203fc05b00b200fc01d803d0c4215347888173143a01fc3bf877d13da28041398e731812256479a864913fa194450c407f807a00fc02c805b007615347888173143a288403f86510ff6286203fca2100fe27b43c28a01007a00fc02c805b007615347888173143a18844fe84f907263aac4648959176609e43f387fd0ad501fe01e803f00b2016c01d854d1e2205cc50e8621025209cc73988730b4a27d43f386490ffe289450c807f13f105ce310807b00ee01f4030864f0caa1dcc3bb8129143227f45108a010d660e4c6e18915122e203c465805d12760f940b9873b077225ea324c8090fde201c2b5c9f90a5b28942968a088ad320244fc82fb0d1115362a6864b0c8e192450e86210ad627b413986770ad11a263fd8a208cef27f42768a1c8ad7153432486470c4215ac73085688ad7192413e8a1c8ad3287403d807717662564604817702862e543bd90e68a9b0ee432589fd0c92153450e43e980ee01f41f48bc717651536310807700fa13b41f488c912b2)))) (q (q (q (ReplayFast.packedGroup 6 0x29e2171c33505c521162768aba907f0dd43d54163833e06843d5406982c601a241dc83b00150bc6178839a90770cb41ff406980d22c1a0e5c78f04c609840a181ca907302ec29d48238d621abc296481995d248942c2802915b5204e6978ac483970c2c409412d87262e8c2f781cb025920562c3852c9027480448147f7a0860d823e9ca3f0fd2290a3daca430fd628da01dc03b16e50f3e01d83ce88f300ec23c4195807606523d5c03b165d12be01d84ae8bf700ec2fd479f80762eaa068c03b01a11e7601d903c808700ec021450d80761432164c03b0591190e01d86428ebb00ec59d41258076049239ec03b16a90f0601d83c085b700ec16d4739807631fa398c03b1c0d1b7e01d86de839b00ec0e6471b807623c2387c03b0f6904b601d812c8b2f00ec2cb46e780761cc236cc03b16951b5e01d8db0835b00ec0d6455b8076156a221c03b0885133601d84cc8da300ec84d4689807639ba33bc03b1ac1199601d8f8280e700ec0394657807632a2326c03b1dbd192601d8e288c7300ec65244eb807613aa1c5c03b0715181601d8da28b5300ec59645a58076211a2c3c03b1029017e01d805e8af700ec41f4049807601222b5c03b107515a601d88388a5b00ec63b45158076366227bc03b189912967d08b3e893f145454d44758786138441544738c66264a227c4850b550fee4b08dab14710fce7e48af7159a14cc69c85f287e31d5c840823287d3202453a43d98cda21aa1a4c7f314f50cc63858d8d11e61f82071ca6d14ca201407142b396d62992140cae30e7a2bfa135c66b0809025e04b884483f307e44b241d583aa290a0f0c7951766273c51f822b15e507563fe8a36837b2b642a48ac883730bdc56641a98f4a3c0a0cbcc150b9905f627d8091197105de3288c3103fa2ffa013c03b09b620ac4758547101e2f5c47e802682df0bf404bc9c10f6e2b72008c1b7035e02d4056842700ad001636287730efa1dfc5658a5d020e05bc57f80050ba205dc3e691110a7e2c548c0809700a6015436884530aee117409b90010d321a7c9078ae9095a1c347d08589002206dc8d482bd014a02d4751838311ee0ee458c8849120100460dc8011032d025e36287730efe2974083816f000a05dc3be817d0d323e8404b86c50ee61dfc52e810702de00140bb817d0d323e8457f911123021f342e8877d159604dc80081a9045e15ec267836906ca44e41918292835312b429f89db00ae2ba406c819794ee093c547823b1b5105f60b7877315fe1b143bf8a5d020e00140bb911123022c543e6853f0ba21df4565841102fa04dc80084ad032e276c02b8ae901b21624291888321922d6c54741978d8a1dcc3bf8a5d020e05bc00281770f9a1df4117857b099e128c3ab8365037a3e820bec6c50ee61dfc52e810702de00140bb87cd0efa15bc5dd81a90016025e411809682df1b140b787090d32065c3e6845302fa35444dc8563094a3a7a0bec6c50e121dcc0b7874314822ae4083877f14ba1df40be8aca832f05bc38486c50e861dcc5208ab9020e1dfc52e877d159626f40cb817d826e12b45f941078f7240ca002c77315721b1408387cd02fa00142b689b90ac641c20bec77315fe1b1455c8107222246043e6877f14ba1df45658137200212b40be823b14ee2a3c71183191a5234947ad417d8a7e2ae457f8acb0726174471788e8820f1dcc3be8acb07262bfc2e8877f14ba0bb44de8a8f032e08ec09b84ad0f6e07540be8107230208c44258a41121a2f6a0eac77305da2a3c4de8197026e1edc3be8acb095a1b143bf8a5d04760e4c57f85d109422ba477484f322224604474410780761dcc1768a8f137a065c09b87b70efa2b2c25686c50efe297411d8439058a2bfc31383930ba226ec0be8757162a4604374833f10961dc448d890d111a444c30386090be60ef4083812b21361b8c71482aa82ef26f43628773093e1dec57a816f15fe05dc520866b1a2105be384816e82ef1dcc0be8177162905f6362911082ef05dc3be82ed058a05f20cbc56d07f505f63b98a8f0f621e3c11d8ead159505ee3358fa482ef1dcc62285d10ba62bfc583816f8ca21b147d28172826f1dcc56d407780ee04dc02d877302de0dfc87e416f826e01dc14886570e123cec6de823107e61d6209bc0770ef21dd432b81370e1236f41188ca116be11d43ac413780b6210c1ec407b994204fa03bc77300b6210c302815880b7195c38d858680b300bc3dc8ef50fbe1f6c2cd803f86661c5c82a403d8aae360a01dc077143a09ac03b8a1d00f627a40f089f9007628243f58a25218627c201dc077143a01ec4f481e113f2276450c8f9f09ba08c4334829100b200f402d803b007e05bc644802f06fe0fc451289fd007228040558d19032e281476c83c30a921644506882b026e02444f6416f80ee287403d89a482af1c442c34141893635542e2407f8ae23aa203ec66b0946341c2238cc7227208c438b800b01f6284c02585ca800f001c89c407980ce015a03bc9f100f201dc4fc87f3101228947838a1880f32824159807780fa27b403f807714121ff43f88a2106923c5203bc4f102ae01f44f6807f00ee01e40a08bb312b6180c05180911169050602c803d00b600ec01f807b13d2055c0bd864d19121994142817702de2864510823110ae44e40a0830682f713c40ab807b13d2) (ReplayFast.packedGroup 6 0x212c93387ed19922a6a071c4e501c6199c246815715d91236892849f01b6038c3bc8b431e9a29b446e8f01068e056424686b6893f12dc01680e30f7200a406f81590ef217e43c88a53036623ac8a18d971c7e12361dc8a6d050e347c13083230e2904fe3dc852e81c7038c3bc8a5281c712dc0718aaf0486123424f86a90156037c2fc926705a629b43ba884315c204fc51b876b1d61127e071848d095a1dd409f448d812212dc6d080e321f200a406d83f51e9a23844b4848d1a1617e2246cae71d821ee416987c30d663a0c570413f80722abc09f90e481c712dc3dc8a9b0ef2294c81c8ae71b42450c136802901b632742fc80e3025f1afc1978bff025d0ed65ec8a30875739643d541638f621a143438415082e058a0c9cb8f10961a14343823f026f105c209819d0db1016e3b980278326009c09b805b108e0ed202dc3ab00b6009c3bb81370ef2297c0c9866707422b343ba8af7162e02448e8879109ca0ccc87d848d148646341388a79050e127c11d8c231521127e12a888f068e212c26d8fad0a651236423813686670dfc1da41378326009c33381370a162d7409b80270326142c33387a306660a7a09bc9810eee2b3466680ab00b62bac74c8b63026e12b43ba8af71602174486e83a1162e090c2468a43231a18a463e838d15d62b344df90d7012236a446e882b174a0f2439c448d8eee02ac5b18aeb159a016c09b84ad0eea2bdc58085d121ba0e848a18da914f208ec6928a90804f064c3bb805b004e02ac32a848d0a162d74803448d80b643f2013c05b162e2c3c0c9894b004e0dfc88040279296016c58b8ea1161e1ddc1d0877515ee27cc0138b01106a29e414381ca804f1ddc0c9805b0ef2297c566809114861dd457b813723a22c3c4f984e5162e3a843c88271004e0ee401b894b0caa43f4285910f19d6005463840b5816a0af21f7c3950a8e25b21e0c973116225d4470854b098e031429241938eee2b3402d83ef026e12b453c87751a722aec1d08af7162e26fc01c84fb0ef2297c80d8091099223744718ba516e2210c86e8b01091a33542e88627013608f408e8a910326050c60f86090e0a0f020c9c289032640ec334894a87df1dd43bb8a7907de1de4860448d80b61ddc1d08acd0eea2bdc58080ab0ba204dc2568e8a806b161c01a44258092236a1d5c05b22850cce1448a7881eb08047a1405b80b6290c4238cf880b7016c67c403f805e04bc01f405b94f21de40b3802f00521ddc5b18d5b17ae241414d802f0052016c6d787771aba2d8c575894b01ea15443694115822a058202dc33300b6055c67c4333805e2bac55d84e70052036c2588daf00b61884334865b0c9e290c57b8b010ba2424c3c98dc918d2050c3748a790fb63d5c0978aa70bf2025c6ef8ba914bd016e4a5877515ee016c2e88b0f157618dc017802901b636bc2588f67066631e202dcb010eee016a199c32514f1016e5878abb0eea2bdc31b802f15d61404246802916c62b347e28d3911c62dc44648c0b1b8e2c2402d8a4281f301b419983fe816f21ec2d4405981261b6201fc7df007e1f6a016c7b90b0603e4016849f0b36450c402885300b22b942fc82cd016e37343c985d915ca00a456885830eee1de43ba87db07ea499c10986e90a3902de3dc914319b2166a016c0f9016e35dc4cd83ab0eea01dc01643ab8f7203e405b8d7702b21fac3bc91350faa160c3da877701be3afc2fc926704e232ec79e8e470a7e223c5e089ee83ab1f7c3ed871711a902de2c187df064a02da07cc7b90b062064808910d221223c43fe802915a212c43fe878d0f7205b41928ef520ee339c4798ff91fce2b9461a8a5324ce03e4591827505a61bcc4a9888f04a609440ea8bb9023a08c41428ae1084a0eaa479d07719ce3d447f348f18f2a26320b8c76d047a05c42f943d187a21264206487d95b62a643f98f0715bd1b4e328871102ee41e206dc0db0ee62b7206dc6a9026e00bc06d46a9826e00bc568877315ba364409b873506823ca43bc8a510d5228d4138877515a604a43b98add026e21f4708891711322e9c2fc86d3163a04bc535487d8eea1aa44ff8ad9026e28d456986210c52055c56a413791e204da0bec27102f904de3bb8abf0f2a04dc56e81590fda2a6456c887d15a21aa43ba8d0511e62ab4285866709460ed479080371aea3e9a479c77914a21aa451a877517e62b4a478c7350ee637e20fac757093612840fa800a916b1fb40ac46f58dea16a2279c4f31ded21f60ac887d0fd62b7243ec795026d1aa63b9887d0eee1aa45b1802f02b22b743f48ad90cd223c4556850b116a1e8a478c777157e1aa45b1802f02b22b743ba8ed915a521f643e8ad48d531aa43bb8abe916b0a24535487d908629aa354c06104861dd43b98add10fa1aa416282d30bf222d4017837f194237e245ac291116a0c7c1b18cd7057922d67c68adc8d531dcc56e887d0522090c53588b51d221aa245ac7732006025c01780651dea3ecc23846a986821dd456987c30d521acc56c8f29228e3e3243eca990fda21f40ac48af92be36fa43ec02f100a2b42369c5f91a121b4c3ed412f865e1f74242812f12ae03ac6c448718fba442c34c44b5864a12d2436c07100da169a431c86d0b491a765b4869d0c223d8a42dc3c30b5d215636d87cc8f3b067c0ce879c90a3017447d48479086)) (q (ReplayFast.packedGroup 6 0x2dc45f1896b010a02ac54f80db199638b43c78060810b002401f802f02b21fb43ba80130ef2292c54e80771542039c54a8213145e0a0c48a8be30bce2dc44b58917113218fc1c985d31e4a1ee425b83a10c9e1e8c13483e712e217e406f80db199638b4030cec5099609243e14013807e00bc0ac87ed01ce002454a8775153a0e4c03b8aa10ba6084c3dc84b70742004c3bc8ccb1c5a292c14d84a718a2238c47388e1153e2dc444c8969108617d409f87c3048e23a2004c0770eea084c01f802f02b21fa407384b70012004c3bc8ca1037a29d44218084801300fc00480e70ef21dd425b802f02b206cc0ad885f0f36018426e807704261ee41d08e8d11ee25a44ba87c3058a0b4c2fc80df01b606242c88ea3051e029418b41b380c200fc03b877501ce1ee425b802f074205642a485590aae1f0406d80df0bf208ec2558791036626ac5588af114723f4c7238387111e2f0442585e10e1d06ce11d82dd2192212c5f1888f1c8e0ed20adc061007e01dc3ba82130f7212dc01783a1199217e41698e910f85002603b8775042600fc01780e70f7212dc1d087790366036c2558549001243fc68c8bbd04324264664829f047617e2004c1b301b615243dc803f005e056407387e90eea1de40ad8077042612dc1d0864f00c2443c42f8591001223dc4b489751d461f0c05282c505a60a3c2fc8317857a0b0418e8b8b01ea1862147c7b9096e00fc01783a102b2185c638861d0dd204643eb830b051d0026255800914dd06ce3dc803f005e056407387e90eea1de40ad8077042612dc1d080ab01be193c2fc80610f46443c0d982d304d223ac19986170e2631c400a8213067603ec2ce8e0b0b9214c418b4333896e217c27282d307720a1c6b983178a6a14fc4e487c285bb174c201429f895a12dc4258091121a23746af918918aa0ed20c4c4ab0b2221ac47588ef17ae2d047a68d8524da32441e1872b0c6628aa03bc7750ef212dc3dc803f005e056407387e900ee056c0c480ab01b612b484c829f149a3b6452a429f807e00bc0ac80e700ee1ee43f4815b031212dc05580db095a42643c787ed07420a7c55891890122357c35e88dc853f12dc05580db095a174416e8a95146209c4094829f180e337a14fc23b053d0b7625b80ab01b612b40488bf309f6026c517829f8bf2332483e415b94b62adc57987d302b6024427d812904e21dbc6db8cb883130624073803f005e056425b87090c9e3acc30b80610f460ee420084dd050e2e4c5b480df01b615243c88591012220aa143c3051ee9062601f802f02b21fa414f828714ea0a7c143807701ce00fc25b87090c9e3acc68d861701ea06247f88b928313193c06f8188853f01dc01f802f02b21fb407384b71e4a292c54a8a9d145e193c75981290c7e050c831876f0f9501de03b8779007e00bc0ac87ed01ce0a7c6508a95153a3b6454f429f807e00bc0ac87e901ce2adc5798ed924b50a6e27d8a94852b015469142918ba229c2144c69b1cce1d5a071c255111e225c4258be30bca132a004c8e11126038c1da8129012209c4265800904b23e2416f873085070e4c31f89dc843312b484f41898e123acc6de840116d23d145c940e78eea039a09fc76314ca0b7422b40e7807e142c0178159096e039c33387a3027e0a7c144829481cf00fc01781591e4a1ee401f802f0ef2039c2fc815906fe08643f487d3096e00fc285827109ca327453a80db221e195405540e7807e00bc0ac84b70f72039c0c48cc922d908660178f7283131ee425b803f005e039c792815881cf037c28584a30ef204fc07385c50b9a3eac1bc8dad01ba039479f40e78a16199c3d181890ef2037c01785ab1a92039c67f8fdd10490626251806f1f5635540c48d74827f199c25183331e420fe42408cd281c7008400e84ca807f1de401f406591423a8a01fc03f148e12dc6cb803f0432436401683170052036c071855301223dbc46e8ba5068e29c44028a65027e11ec64e80010bf20194374882b0b1628ac1e385150eea29bc3148902827f00fc3ba8a6f062e00a406d80e31ede00fc2a987a9100a299414884ad043229c486c85d1027e36a453a8d0304620754032831f1a6611c210cc219007e0c5c141815714e90a0e40080e2843300fc071864f1b1d00fe01f83171fae1ee44a5864f02ad00fe10c8283053609a418b84b71fae137401480e30f7224d401f88052119086618b8fd7043200a406d87a9095a038c2a984db065e17e43bc877500c2353411d835d12d21f0c24f866286bb224c4328dcd0ba20d7226dc48d062d127e01480db0f521f0c3518213092f214c38588708433086418b429b862e1ee414d8fd70b3512363ef8fb31f790a6e18b829b062e00fc2fc802901b612dc0308219091a199c3d182691b2e3272246c3170bf2125c475823b0eea00b401480db0f5212b40718553096e368447f8db311ba212c2e88dcc87eb18fc279431781c61fac0ac40e38eea038a09fc5d10d66237447188e110962dc44b48317048e1f0a071c0e315ce2b843598ec1096e04fc1fa8a6d0ef2294c63188e112d2200c3e18a9b05a633242fc413f827e038e76084b701c602ac1fa848d15da1dd40308ae115c617443c984b71c4a318c5368be3007e43242fc448d81c62b8c3c984b701560fd43bc877500c22b842e884b71c4a3b046318a6d11ba) (ReplayFast.packedGroup 6 0x234c466888b11ae086c39d83df091d07260e48adf176a29aa0e4c351031307f40c4844f03922b72227c73f0e821b6c32089bd0af203f41b285cb064f082c0768485001507260fe81890e82036c56d87e715be1c6438b844700160c9c0258a12831307f406d8adb0a3e2ab489c8a3509722b7429781890a7e12e456e851f155a036c56d848b14a20724055850083932afc06d8adb1a0a31820c4c4b915ba036c56d848b14a2147c5569139146a09cc2a981890fce2ecc56f84fd01562afa0c4c5e515aa154c28f8aad09722b7489c8a3503fa062405583ad1c1203ec2274189891629440e480db15b62afc4ac8b4112a623f42458a5104e607f437489a312320bdc2ab8559024a06222f2c4b915ba036c56d85e503f9154e28f8aad09722b7489c8a3503fa036c56d852f8c62179a25cc0db15b6122c528851f155a44e451a82730a5e1f3416282ed0efa2a0c55f823b09fa391c47e8953045612e2297c0db15b6122c528851f155a44e451a8273094614fc2b989db157e08bc3ad86210cba2b4c85e848b14a204a406d8adb04e61e344a98fed18c1147e2978ad30aa62b542e880db15b618ec0fe86e90916294428f90048aa7122c52880db15b609d40fe870915ae1c5407d8711182614bc2a98add01b62b6c569863b0916294430287cd210a0b1417684a11d522a0c83084dd146a2ecc09489ea8c0b036c56d863b0f1a268c29f857313b62afc0df84f907262ecc4a9880f17ae370464684cc8b63351c842455381b62b6c569863b0a0207f4388870b15aa16c456b452f83fa036c56d85530c5e2b54388877b0a5d154e2a9845687db08c41f645538aa62b5c0fe80db15b616c42f3cad50bcb1c4428045b18916294406d8adb200a07f437485a392b22d04676455383fa036c56d877b0e1614be2808adc89f7128c32e875083fb07f456e80db15b61f9c29741fd83fa12e63bd8ad283fb07f427d8ad90aa2154c2d184b90b761d341b245a38aa613ec56c81fd01b62b6c2458a511fc61f3435186c50c822b5c07e85d306c60d942e782690462137451a859b845618f40948cb48aa713ec56c80db15b6122c52882c505da26f4541857709421b6c3a887570c4208c41ad8a350b9e09cc09484dd13d62eca2a8c551137a15dc25086db0b960d6c3ab4551885a12e4320874d1a6112e62508fd1210a1d3c78c442d9fc61f343a4864080f3122c25c4011836a06bc008800b084610b403c44fb94d6036c56d8239069b1fbc56f41fd81b62b6c2458a5104ea036c56d8d9315be15446c98adf03fa0c2c06d8adb0f1a154c1a68ad90eae1d647f186c50daa1b6c320862115ae304c56989bd01fa1d242e7858309ba13ec5d98a3512a2194c5e991af15a90d366c9834d15bd154e6c98adf0aa6432c5354225863608922a9c0db15b6126c2a941fd917a2b7c0fe80db15b60d443a7874d1fa215422a9c7ef15b107f60fe83510a5f22f456f435195b20d3606d87ef15b507f61aa834d03fa036c56d8231146a0d442238adf09f62b4c29785518fce2b72297cfe30daa1f3227dc0db15b6122c52881290c7a1f9c56e8fe30f9a173c35186c509ba2b5c11585d319690d461aa835101b62b6c2e685cb19d22b7427d85018fce2b7a27dc7e314d5122e06d8adb09b61f9c24544a7894e03da279c23105160d82273c6b90ad113966b19049117a1c9400544db8efe2b72245c48b15bd12e606d8adb04ea2942253c81d10c1127e4058ad089271f7c5c482e285bb0cbc23880eb05b911ee0148a83063e3bd4824859f203e29aa237d0a70052115e3bd8adc88072c0c0148ad486ff2b4c0148af882d7192c201849306521c440b5802f14ea0dfc53b44038c9616021fcc71510fd0fd60da800a821f08c41b0884d1f4a039438a405f8f1a0d1c2378ba500be24dc383862f0786182c3c6884b021e218c3788bc70e350f9e0cf87aa874318bc67641938f66064a1c3c5d1183e07cc431437f901229921bcc01319010d761c485ee80271e543bb801313f50d16004805a8677148c20b841302490cce7de8bb4862f1ecc4328604861b2f34184d10d0efa00d688180351e2600d44ef91030fba1f7c385847101d629dc16ec829210d00d601a8a7685370b8c3ef4035a3c240cc881802915b62b2c2568b7913be443457485e3006a316466c8bff053e38e41718a4108ee1b4c55c83f505350a7e66c871117fe186c24082e2806b2a3c14f910300522b6c3db8b1916f22b2c258881913be44345528ae915fe449c41685d1061223dc2918411006a2c1c362870b0d3100d63db88f70a46241c16e8085082a00d2184d10300522b6c3db84b1221a219411d829a85bb17443db89bb11ee24a430280851d46148c27b823f082a105c368803b0d5a1bf4343429fa21a2a94163829b8efe297201ac80d068a0c3401a85b0851f1c4450b84b919b109263e190a3005231ca10cd0670612002a0dec27b0b4506ce51a80291489062613a809119be096411e8b5305be14b20adc27d1b9504fe2eb85d50db1039e89c851081bf30d453840ab8946141c8f28447225e173411780fb1832002a042c4130a8e148a03bc27f0942126c8658ff480c3128c7f18ed6807f1ddc017815900123de2009ca6900131ee425b803f005e05641d080e70fda01dc3ba821300122a5454e8aa10ba60e4c0098a2f0ef20a0c31f8a4b122a))) (q (q (ReplayFast.packedGroup 6 0x2a9213dc6c5030a125a0d4c009030a44340c28a26830f06143858cd9169a417c2d34185866226a45328331030a29e43ff8009066229da0c2c9a90f762dda0b7c4f117710576053852c82b321e45a98e9d1f0904be004905314ed045e004851081af002455c8acb1d722bd2058c00914ed00a6197826700520574004832f0d7e2ffc22390d280530cbc133802901620024065832f04ce058469280d71ab1032e036807112ad02c608c80b102b20b0a02fc00902de3b1c1978267040234ac02f87bb019604ba02fc00902de3b1c19782671a5608040dd81171a82017c0d488e480bf05bc19782671d8e08040c2800b0e4a017a0c2c32f04ce05bc695818682df0cbc133816f0232080415b83fe82df06140b7832f04ce1844418416f82de0cbc0c281830586099c014868b01620584038901e830b00240b78185035334946ac418582de0cbc1618267030a06a4345901e83530cbc1338185138e05740058187869a1afa0c2c32f005201bc03880b102c21c9426a8f6a82df035c3dd832f04ce05bc097820910da3daa0b7c32f058600a4058815981d61afa097c1610e223d4c3238f6b0902421c81340d780121eec065cd25221902c615d80d70585016e2ff8783115d01160228c9f00524502022c009008a01e43d4900300b64334385872114f21e842d090d2812f1a6c008869880f70024886405f80121f84869405b808a01e43d48097200620c453c40458052209c02280b900b602ec0db805f0d4220bc0318b67085e0894807833c80bf0024014882700be011202dc0090052209c02280b300b606144e590e6808b0024097802900f601143d282dd086214ec0658af90a322fbc2c188270ece1d9415e8ed3030e0ae40258e5701620e0c34c919707721ba43848c69160504be004802900f610c429d8bef064e47b4895407b801200a4413807b058206bc895873680f70024014882700f63fdc0048029208610a48848b9b0ac220e203dc029104e01ec21786970d220b0c8a4800b065a06a453c407b8a7a0024014882700f61cbc895883880f706bc16081e30d3d016e0148827016614c403d80bb00b604bc59f8b60825f0024014882700bf02e402f407b801214c4014882701722e6c02fcfa121cd011601488270862011405980b9094a00243674045802a011202dc0b9016610c43658b65241e015c20f800a808b016c0048029104e3fdc8848e57008a0894769405b801200a4413853b08521cdc8218ff6808b00248018b17223201bc038842f1dda14f201fc7af0a550066004910d001200a403c87cf16261cd4553827b0b5a1eec0b7802f06622c04584803f0946016c0228d790e2e006202dc3371e45011611c8a78807f12c427885d90f1a2aec849862f176625644a88b41074207cc02f402f8e2208e2013c4fd098a131c0478730802700244dd8a8f160e029c13740098ef2009c02d8777001200bc0ac8013164100b623d8ae0804f016c0098777093d004e3ba87770ee6009c004802d0c9e004c01f8a330066293c138812f0bf2003c43983dd158642a425e863f02ea22540a18b711d660fcc563403f80260f7401f80390eea01ea016c99b068a00b42d68777149e04bc2fc823b158a004c1ee84b91a0a36846bf8c5d0f2623ac4598775102500b61a2802d008a1ddc5274045868a01143bb8ac4808b01e40178159025e17e402d800f11d615f4009402d868a01e4009812f0bf22b045298ae30efa12c4013802d001e13bc4758c5c80271ddc00983451555004e01f8045005e3f5c009448d864a1232022c777002601143b984f509b6009a022c6670ee6011227ac03f0a16443a26dc0091d7d01160138009008912e609785f90f2a1edc3d8807900520b7201fc777007d052e0148078807f1dcc013803f0012052a164c6870f3a1a120e9c2c90b5100fe01f805a825f04bc0094117822e074a05bc0b70345127e0048ee4891f048c137412f8eee1dcc01380091a2e1dcc013800910062b2409788b5004d122e037806d107511ee5298ac1146e2fcc557441388220e1423143518bf22a3a16ec159162909be20b84130db1086e7c3869f0d363da423f832a83fb09bc78740db865e1f7c16e87dc80f3036c56d807915a2086c1a88ad500f22b4406d8adb0fe207f456f44718462194c6aa44199ac630047f743df96821ce21a8c0db15b601e4568841915ba0f7c1a8843d85da0c7c77a87dd08e203ac5bd43df81b62b6c03c8ad1100e10f456f83df06823ca221ec07915a2036c3f88ada87bf0f7c20c877d15b90f7e33c843d15a6036c56d83df14a22a0c11d860100f22b443c68abf09ea3414848846f92a6115e13a8bb8887b115c20cc0db00f21e5a1efc0db00f21e5c26d43518fe22b7a06bc0d7017d0d3607580f883fb07f4535421b90162a620fec0db15b601e456881fd15320c945ff880715b107f606d8adb00f2127a0e4c5051791062625186d280f329ac0c4807901b621f20c4c0db15b601e454c880915b101e606d8adb03122b641a681c90b06062456c81fd0dd2036c56d848b14a216b43e787d9088e079c39382050e462b5456b862b0bb201e42788bb312a625644a8880f0d9a0f2410d835115ba003c23d435181b62b6c3c6877d057634145918a828437036c56d83410ff62b7423782ed15a6414474086a50c562dc449f892b0c4631d44f38419087a) (ReplayFast.packedGroup 6 0x12942e986ad00260b7428686ab0bd2346435483450f5a1dfc1a684ab21923f1c5f18881096e13542638d970b1615542754681896e00d22f4c23b0a4f1dfc1a6450d8bc603e432d42af855e0aa405384ea89bf1eb41578681007d11de773856a81ab0d3406a84ef1f2e136a197c7ad0dfe1c0433d8527020b029c40a40138bc6196c00980f98efa0fca009c4b71b2e178c252865b0d4a004c34f814b095a174c35180f90a3e14ac3ec86a681f313540a58541095a1ab435585d3098e1a8c3ee87db142e21b400584770ea218843bf834d0fb20d14416841f0cd6136c3f580b10f4e0cbc1a8401389aa052c2a084df0bc6129435286ad0d56174c34f84c70dd21c643888717068a147c00580f911d6246c0098d3b1762136c1e38629100103e60a584b1094a1ecc2638bd711621e9c65584c51d460d4428680a5020a03e2009c5e30d4a1c4428f84d50296150426f84b7096212943d9865b0d5a174c34f88030bd225b447488dd1142148c75180130f2e00d2009c351047e004a401c711068a147c48d87170dd212dc2e98609028602c41718c3f00691fae0a5869f11d634ec1e38bb10ba6246c26387eb0dd2200628a86088fd70c343ee47d989aa052c2a08cd917fe1c4443680ed00162f0c23b841f0ea21e9432984da8f4f1ecc45887a7082e148a3e9c3c7071a1bb23e5caa110162b923d3c8b111663a8c11f86d08d4b129424f86a506791a9e353877f01951a9e3538bff083a143a353c32505c61c9411c807a8b871294353849e87cf152c39842a7924e22c43b7876d0ed21a34153852882231e34720814a8197032c08843b18bb21bec5e540cb81963c1c52340cb869a032c525880b14a504461a680cb1496202452d40cb948e032c529834d0f1a262c0a587cf064a044452d818514b21ff452f877d0f2e2ed45ff87dd1b2e36e45248583185e295c3748269050a176451486310de62ecc634823f12b219345a090148197170c39c85c314b6291c065877b07620d3419283e7176609a411c8fe90f4d0f9e278834c822304441a640cb8ef6032a088c80714a5032e08887cb14920c7c3ee87df090a291c12780cb01d6002a088ca470eda25645a0834d0f1a0c943ee86e9022229647cd8f5914ad044619287dd0dd21db43b48a5512a6249c4c5814b0d4a1a1c64181990222105420b8f1f07ce29223e5c14b0f6e254c1a6878d148e0c943e5834d0f1a052c3be8f9b149e378c73c47cb9c0a39023e0c7170fc50fe64aa83f88f6b08ec64a47a98296260a3c9c947106d0cee3d9833a8bf71e4c2fd410f8ca6043a2d5cf071e09025e0318096810b1ecc042457f80a22d92289c5130b5514ee289857e817f144c05f44378a2610da219c513086501e629d80788a6b14d403c45378a6e01e205dc0bb00f110ae21580788acf159c03c456f8ade01e2298c53100f102be0578078816702cc03c40b9817201e22b6c56d00f116762ce80788b33166403c45658aca01e22b1c56300f115862b080788abf157c03c442f885e01e2210c42100f110c62188078885310a403c4791849e00a21e7c01d079d0cee00e833a8e1f08ec38741958f2606522fdc6330bf50b263d982c8821f0a2c087451b9a32146a084c79102111e9631f8ef681e712b407942db80420b6a1eac3d507ad1e8e71b833c878312b41e04333864a0cca3d0c4b110b511d63c98474837306e423d479d81c241122d7c4b10b5d0216256808482b719140ad41c984fa072202cc01d00b100ae322802a8f3700043d5429d8c8a0a72092c01f02491cc601087308f3300846ca416b8f0e05aa3cbc7bb08790f4632883d08cb3196445546f18a0a1bc2230c04b08c11e563898a0a8f0f196448747798f66376a3bbc28b1359192e3258a1e8eeb141c4ea47738a8233022c5c7930b1500460db80108ecf1c4443f476589e20cf23a7c3dd1959146628c82dc8e9b3bc4058468b8d16188a3a0c799093d1cfe0c28cf48e733f941a643b187620d32101c20309791cde8ba833c8e5f313c1a24727970611ea391cb1f06a11c867fc83508e173f2c1a847079f1e0d1236dd21905b91b6681a847a8d9f35ac16e46cb929a131a1a7c0e5069d1af676684da8d6f1c547cb45398a7201e229ec2751f9d092629e80788013002412446a98012384a186c009061900d600480348613002418440e78012039a350c00917e11a7e00488188077002401d428180120a0234bc00920f51a460048e388d17002470746618012198233ac00917d919c60048e688cd300244d8409580120252333c0091cc5198e00489de8cb700244be465580124692327c0091bad18de0048fda8c4700246ac46198012440a302c0091aad17e600490e68bcf00248c245e5801244222bec009166d154e004900a8a5f0024862452b8012433a274c00909d1147e00491268a230024883450f8012434a285c00913ed1406004901089eb00247fb44ef8012397a26dc009148113560048ae8898f00244dd44bd80122a9225cc0090a1d12960048b0685270024149449f80122c3224bc0090f0d11ee0048b12883f002455c43f380122b2a1a6c00914b90d160048afe867b002457a4331801219c2193c0090ce90ae60048b1a856f0e14812428780120614884427b847a1b6200cc01914f106a61438616830b002413d818503520d0488641a9801209ec38581a9184a)) (q (ReplayFast.packedGroup 6 0x15448f8847f08c50386351801302120824037835701621f042f382dd01c20d641a286a90b76168484e865a8b77126c6a98751046208bc24184db00ae158422e85910482107c3198fb48b4312ac310865f0cba136c20f84730ebe246c2b0904305f20d4419f834c86b3004c24d86a30e263f8c3a886470cb50d5e25286910bb2174c1a286471f0240ca104c2c5096e04240588013094a1a8c104876d0d2217642e985df0bc20d141ab853f205e40cc84484db0d621abc1ac805904e237ca1abc64709be1284842847b0fb63e02104c357095608221abc3f30f0a0fcc00983570b1715cc17d435787e60d5c351858b210a0bea2c5c77d217d15c607d871486af004c821857100a90bee3c0865a841302c4865810905f61afc61a907706a20d3428f820885f70d5c1a682fb0f06196a26fc5cb0c0a0d6c61543578bce0b7425b82c500261294351820906a2410c176865b08f60fb42c584db0aa6015404882710a7e158422e8c630b22239c1ab8899178a17fa104c2c50212004c25286a304762c8c46e888f0412196c2f58e47054b197c26d4209896e0b144de84a10aee17140738e4709b5042600980b1094a131c35181090cb60cf43488f070d561ab416e87ad0efa1dfc1f9834d0bce12ac28482c505da0d4411d90c90ee22194441888d04120a940058fb304d20aae04887b4854b1eb42c184650b320abc15582a509bd14263e689db0b6e16d47f1822f090a0996865836484131dfc1a6877d07e60c840488f07058a0bb44de83510942477c1048d191ef61ed2084c77b00261cd405885ad094a11ec28486470cbe19741a284db083e04240a58029186a0d441a6800f0bf5042623d85090c42197432383450cbe168426d82dd0b16107c00980b1064200cc0368071094a17642c186a30a2619c42398fb50212246c1f984890abe082402a826506a209fc007834c8b43129420f8013088e0b742d0800b0e3216622d0c7190b39142623d8013016212943518509068a200c86585a10dd21be43a982dd04521f822d0c0b10d46004c40184a508f614241a285d90b42002c114875b094601dc2da85bb083e0d3402a8f5506a2136c007891b08e5200e24d84850ea1168625283450b42167482c82dd168e13ec26d841f0c661c6633887a08a133e04284806d0b3a03ac5fb89c7069a1e047d9835907fe0fcc1348c9d06a10d663c0855286af1884323865d068a367c20f420d8f020fca02ac01301621a8c18c89310cb608341ab8719186e0aec059805500ae08bc0d381f50016121423f853480ab0c641ab82bb00aa128440a880c86af24c4014831920861284130826706ae0d6410488190b950836351893108f602c401482dd0b16196c00988030419082611482090ead200e82184a1126200a416e84a509621644412822923be215c1a286210cba17644014825a08612844988029104a172c1ac8c22904b410c40c8357184520763238f809033128442b875720da191c3994815845208143ab420d802602c435189310cb60c642528c37057608341178229101b06ec6958266841b0c641b280fd01f602fc10648039ece107a106c31906c20a1426d836501f603f4401880d0eae128402b81a7041a050c3a984890c8e19741a2841f0bb2325a406c0712039200e18c81f500161c4c7ad48018ac2159472e8d530eb6089478c47eb8b3a1f6e07d86748fb3126c2cc85ca8e3302e415e46e783a2088c7b446c185da1f344ed822f1fa21d6c6a9911f0b821a06710800a8bd3128c615459387e6107c50191328b17170c0098213094a131c35186e90d52191c3a98751045e128434480570186208a2c4cc6306990e061c08e3a8557227c4ba82aa886b0d341a883f309561ed2155c2ab0552029c33e819f0a5a1f5c2c985868733378429b41078c8e2d62009c013067a041c0f8c5c32061075664e834c820f004c0f882dd094a041c21a84d5206616240a5833d0f020fcc25684d52066150c357902f068a17643d984c703aa160c28f8d970b16330c1fe884b078623741cc855511721b9a2c5c51f1b2e23a22c4c805097910d60f882dd00260cf481985c30c8e055a161c2490a6e114c21a42218016088408182c28a1b1954133420b8cbe45343a9820b040a0aea0f8c013067a1dec28840b783e202da1e2c56f07890b0e05d82c288d70d4401480b084af012449986c0820f02c4009833d0f06041c1a6823b06a200a42f241078026041a032c5e906a100d603288dc8027135425286a30bc6196c00982dd0f5a143412b8351006a1dbc235877f05da24c41a6853f0162093c18c80a501b20aec66b8db306ca23740e888a100ae15b42c48ea283630c6415d903b212e0d8469581b088d71a0428643c58ada015a14ccf2f1d4500d612b83510bc6143425b84a500260b743d6865b0ba61a8c2f384ab1096237401a877f1262275c1a642578d3e12942f1865b002614342f4858b0a4e12dc16e87ad0d5a1aac2e984d5098e095c37f87011b2e179c25590c917c6155440a425784ae1ab435584b705ba1eb42e984d5098e365c2f384ab1c4e21948648fc712522f8c598855508d613aa12bc0b1096e0b743d686ad0d56174c26a84c703421c64185830f053212f42f38dfd1b2e136c2558e27025243243b88be31132155412b84eb078a016238cc67d05ba1eb42e985e709563f1a2c5c5e30cb6) (ReplayFast.packedGroup 6 0x6ae351801300aa01b432d809f0f9a0d140588f0702ae1ccc25282c51a32176425e87570942060e81f81c482af01b405880130cb63c1c351809f1a321f3419e834500aa12940ab815d012a069c3bf82270d4605741f98f0705ba1eb43e682c5097a0d340d581d30caa060a0e9c5d9038b0d341f9809104da10d20d5c41f0eb6128481f83510476231a0d3c33d068a12f426d8327052a40fc18183511d5e0d320aec4a321020574601875682bb128c84081fb04cd055e3be865a80db0154036865b0c8e055c27a406d80da03e2083c00b0e2a38c2036c4ab013e1a8c00987cd01623c1c3008055094a01b417981df0602076c1a8877b069a0cf434880ed09b6142c44d8653168903b625e8967111e179c591406d8d46027c00980550f9a129405882c500da128481f830306a20d3411d8f0705ba12f418784a100ae030c251841f096e1eb43dc8735098e03b41318269140602447438eb7111e225c2268bc117c60aa426481c50726095a076c34d0c02142c3bd8bf3067901b6351809f002602c403687570eb61c543088f950b9603b4133406d8d46004c02a809f0f9a02a4058806d044e002c08380ed18f5041e2e580e518f501b6351801300aa027c3e680a901623c1c25284db1cb608cc32386510e8a01b419e8691083e1aac35680b70f7216b426384e10a261dfc1a680d50f4a2f8406781ac816f41d42e540a980e2126c38987570ea2076c3298232813f015405880130d4614fc04f849b020e15cc2b189db07e612b40548713022a2f0c3ab833d0d22107c11684db09c21e9429340a98026041c2b1857307e615dc4ed84a502120b7404f853f00aa12f41a28d190d5216442ec84ad037e1ee43d6849b08ca131c35180a902c20d443bd903f0efe40cc1a686ab047a05743eb830b06220af401d80b7014a105c598892d1d4505762ec84ad037e131c4ba897311c222c40ae852303a2105c137875700b20f0424184cb0e7a13741c2866704d6136a0b0c4ad0f5a0c3c3eb8973116202143d3415d895a131c45887a71d460d4405282c0822b01c403787130c8e41047a98efd0eaa0f4c11981d90bfe1e0461941078212015427a40e18b22494205fcf070161027e02a80130d46027c2da80bf0ae6402427a839d088d02fe05880131e0e12940098055097a027c2c180e10f6604541f984ab0b6a14fc26386a305ba179c08389db0ef606fc19e86910d5602a405f8351061e08fc3d388eb12e61f5c2a986e90e021bfc3a8803b0ca2394420f41158026027c2da853f00aa12f408a80e18296158c07082dc822b12941a285d90a3e0fcc255858300aa12f426386a30f66042416e85130d5201b482c87570ea218843af841f0cba19ac32d833d046602a435586ad017e0d4418787a71f8504260588f070025027e058809f05360b7204fc09f0ef6041e23d805501c71fb425e40e18fda11ea04fc09f07e612ac29f8055097a02c400984a5098e196c19e86911e0e158c4ed86ab0d5a0b742f387b30b2202a405f8351061e1e9c4b987d70cfa1c0437f832f11f622340e982ad0d12057205fc4a50f661ab43558055097a02c4263865505e61dfc76982bb069a02940d581a7047a3a8c00588f703fe2384449836b04c20164134915b0eb902a63d9886511ee149429180a50cf63f1c185830f1da60d4204fc58b0025015602a83f30efa015417d83f280ab042400984b7013e19d407086a30026027c3e6865b08f612dc08480b101f601541a8881d01520c9419090cb06aa453424d865d0c0902a62f1902f094a0d142ec87cd08f612dc00782d3109e02a42e284dd01ce136c1388c9d029634642558208815303f407884a30942107c02b8237045e43cc26d409f81c212dc084801301621294351853f013e3c1c2b189db0af21ecc256822f0152041c07880fb0b8210b438a8d19022a0d84134828504fe136c1a680910b26197419e812901c608ec1a8824f1e3a02fc0d38161140d045607d8715068a17647838d190dd20b74185831906a2149c25687b3047635b2083c013013e276c1178563095a02c4783853f01c20424252836519360c64865834d06a2126c1ac85cd068a346404884dd0bb22c8c7fe40a98eb6354c2e08264813f14fc07084b7002602c435180450cb611ec04f83590c8e041c7c090cb05ba03ec1b28363045e09a413f81d5069a154c2c88c63193a23741a888a10531027e23d865b01c2042400980b10d46027c20f84a5068a176429f84e1022a02a4310865f09b60d5c374874508e6246c5eb835f06320d44007878306990d7e1b0827f0b110d5e3f18e9f05ba1e840eac5610aca015a08ac4a109361704865835f06ca136c11787470c66015c3f185650f420b72054c34509c212942ec853f0eb61d4411882290dd2136c319847312362f5c4b683850bfe045405487c105ba16ec3d085648153432c133409f868a11ec32d80e1096e042400980b1094a1a8c251865d227213ec3ad80370452147c2a983570b7e027c865873306c6052c35f8c3504d207541a8409f8dd21a8c89c84a30bb211ec35786b1008a14fc26384650f82120c16e82410b760e14061856512da208c2b4859111ba027c5e988a10fae3a8c32480a886af10342418fa6869f44e401c8ee12299082604882710f69038625b810900261a8c104849b01c2137c30285cb0cb60d3c1ad89bd12f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc5508a9d0ba61dfc52589970a7a12b43be820307e228bc31e812904560d4c4a9823d101e2f5c48f85f307ce1e7a1f8cf9718f60cb438a42f38efa1fcc54b40a98ac615cc38a8f9707361f34179903f0152128414a810707e2184c133439b8ae6158c32087c701660e6c26f853681c31ebc2c880e10fae107c37484a30cd61d422c7c33d0efe0d34362877d07e612f438482890d360d4417e819920420b1c15486210ca2194c44f866709b604a4722445989f211622c5cd0f10a90e6636285630f9a0e6412245898d8a158c1d592688b0f299c0708a6885131c243628f0d057e276c3e6903f0942346c32982888af32b1c2e98ac28aef172c6d685368ae7158c298c0b90b3a14da286c43106990f062c887af12ea224c47083f30aa60f040488edd05b21cc226fc5990015132e2ea80588953016412a443184da12f217ac059035a37ca084c563021210c42ce85991fe608cc00582f501660e6a24cc4ad0ff110c638f871d086211fe2ce800a8213158c2188ff3021110c638f871d001602e429b42fd8f620bf2119c96f046504262b18109085210c481f8057030202cc79c447da4e2021c768445386122a744058ae0851f2ffc147878705c61264369443792a629bc21acbb914e110ae37483b90c35103611e881a880f131c00984a50dd60b221dfca8d18822c121aec74f06b90eae214807905f70bec05c8fa0873b29645268a570962164482e435f8f6e0bf21a4ca65069202c2150c2a11662105c20a87aa86b30efc2c78d3a86af189457c43558ed21dbc29442a788aa10da0f5c42b03d508061008d4084f32aa413c8a4484bf1aa46b4834482b7083c0ad8143140d079616e8951038507467838b0a834749b413a84c9114a2eca09bc7b30cf2004c2638685026e1a1a0c5c3f3095a1ecc33c8013098e2104432892b11ee1a1c164854b09ed058618787ad0fae05844b9819d124e30a207fc6790a7e15cc07f83450ef6062c32986510602136a0c5c6790ef61a440d183510ac615cc1f984ad13b61b7429f8013098e062c25181d1083e025426d822d0ea6164427086e90cee2374262418b8cf21dec34881a306a2276c36e81bf0ae60fcc2b1853f0eb61d4411786e9097a1f3c26385e7031507462b9853f09460c020d1c0ff0cf202c44ed86dd0ef615dc81f83450ae614fc0d1830109b6142c116825f0a19068e32884a317861d6c0e8832a81ff276c36e81bf0ae60fcc2b1853f0c0217643c786f900c2079425185b309b60a9c07f877b03460cf207fc4bd037e03fa0d1c6290df217643d686790026131c14b877f069a08f462a890d174a2e3c826872b0d0a30a40d18375103d0a9e0f289db0dba128c2d984db0f1e17642b1857307e612b43d686790026212c486877b0efe0cf462a834c83cf189c5cf41e58ae614fc33c80130ef6035a07fc4c703160d42030c34500c21dec20f833d0df219e4009877d22360fca030c34506821ee42d687350f5a1be43c786790026176400384a309b6079407f86d50c82113c19e80fd0e92018431483ad0b0613741f984ab18d20f240f388b31022246c4bb904d0b0d079e33c801301fe190417f86d5067a001c26d87ad0df201943bf834d18aa0c8448682bb171e242a07fc00709b62ccc3e689310ef603fc1a682c506a23e2c19e41e5868a001c01b84db09461eb437c878f0f9e19e400985d9098e14fc2b1857313b642747f181bf045e1b7482c875b0ef6188419e82a70b7e0d5439981e7040a079408e8ba1121a2e945c7872b1cb21a143bc883e86ab0cf437c878f0cf2004c26384650906101c1c284a913ba0dac4868ba5209a0eaa153c3f3095a128c3d686790026131c1b2830b2102002c4c784dd064216441a887d71f8e08fc4b983c104de0a9a197c42f0a690c8618c80b086070c644e343018026129420f833d07e602548748282836f114c21b40d389362d5c5cd81b701a60bac23e8ed50b950be600a8b571736014c219418f8ac2075417c822f0d92133c1b4418d831a063c335803885f702cc1568b5701750ab62188698843f06bc7b282250a62087a14dc42f04490a662ce853483ef10bc2bf81f680c73c340318699085e10c421482250016099682180b484c71bdc37a41fb8e3a07ea12fc6531aa508ce119869884af1a6415f82338852015a113c5630f9908263f280b083f710bc34c41f783aa07c621781eb8b3214d20efc4290a6907663f380b083a702cc03c41c5848609cc35e41ab94f200a454841a7844a0af2009c01303e21a920c5c59102c100d62a580a7006a1312084c5630a6903fe13b8271097a2ccc1a640718a7e3c5c2b1405180de01c424d87170b961d5c3a880ff0cbe0144119401380aa004c3bd810909e9055e13b80330c660f0c25885d902ad060605d853682af11cc63489211246163c465805d0886067c0f581f6816f1f7c11c871705c5027e20f806d8ce20202009c4a500da0d142ec809f00aa02c400986a30cb63c1c3e682dd0d52055c038877d07e602dc2cc84851006060c310875f083d02de24d806f016d055e32d877f00da1a8c00980550cb6027c3e6815701623c1c39981830efa06020c1c4a30eae1d440ed866b0465060603680b10026196c78381570e66002c351809f1a3212943e6834500aa12f404a81a70356060c2508d0f0ea20cb40c5818104bd060e16285d90305) (ReplayFast.packedGroup 6 0x1bf446884408043174c35681270be1007e2b681de803b008400e801f1f52262a070c12b00b103563108c210d4101363be8697023612f416e83f3009a1dec19e80d51a3203b43bf834d06a20b1c11d830f05fa0d142e886c50c9e12ac44f8975067e377c15488eb09b6066407083990b3a18b2076c69702360b7402680d51a321df409b855301d904de34b804d0d8a0642076c6c51c46162406a83450efe0d343bd833d0cf21df41f984bd0e6a1ee43e682c5207e10e407681830dd20fcc25687af0ba226441f9809104da164425687af098e08f41e087d70622193469e882b11d6152c5eb88fd0dbe0962076c591095a1ebc19e85d1098e107c3338081105a189c475854b101e07f42f9812b0dad03563bf834d0ef612f4384828901aa0d44187823b0b1d013602680a98efa154a026c11b05ba1a5c3be83f3097a01341a880a91a320d1435480ed0b2212b425285d9061e1eb400984c702c23f1c3eb854b047e25cc493813681db129435480ff00261dfc1a6823b068a176418787ad0c9e12ac44f89291f8e44843428583014a104429c40a9823601341a884a501da055408d877d07e612b416e869706921ee42f38591206608ec16e84bd061e1eb42e980a91c4e3f1c21584da82ab046c29340ed82360d4416e8697094a03fc3bf858b02361a5c252877b067a1a443bf834d0efa0fcc1a48155095603b426d40a98ba603b2026c11b05ba1a5c009877d097a0d240268d19068a1aa405483f3095a1dfc1a6877b0d221ee481984a50f5a03fc00984c70b22446c20f84a302ba1f34162903f02fa23ac48d89731a7a2ec43eb83c706160c441a1826104ce16940a1840d179e253c31084db02fe25e20bec92703fa104c342415d8b221dfc1a6877b0d221ee481984a50f5a19043e380c302ba25cc3eb830b04ce0aec08c820082bb004c1f984ad094a1eb426389271d7607f46148779071a1cc40cd87aa81530d143dc90330efa0fcc0ae911b083d013608d86970efe0d343bd86910f7240cc16e84a50f5a03fc009877d07e60d2405485e707e205f426d87cd09de04a4162903f052a188402788eb009a34f20fec80f17ae22cc12585f482fb1f1c36e877b01521dfc1a686910f7240cc25287ad00261df41f984bd07e2136c277817d11d634f41dc804d0c4232c430b8d150e260caa026c3b9025212b430084c70be224345c7884b047a2fcc20f8c67009a347a0bec129101e23f42fa809105b5046e3be817d159e138c08d817d0ef62be428c877f14c21b6c3be8acf15522ecc4a988fd03fa2a4c81682c70cdd07f63be869702361dfc0be86db0ef62be428c8bb312a622c447e8bd7101e29845678aa913861b1433c87350f720a5c1448589160612b41f785770ba2190c36b81bf03fa0b6409589db0ed22e8c2f987cd157a0e141c684c3207e128c206846310b21044410417d85e613f40be419193b61f240d7821a82fb1a5c08d82f30ef61dfc3c6817d03221fcc54e8a9f14fa292c29e85d11772254c255833e84f33aec1f7857283230bcc3bd877f0d8a19e43c687350f7216243d784ad0fe6265c54e8a9f149614f43128bb912a6203c5eb88fd1d760fbc2bb85730f9a156c16281910dad05f634b834902360bcc3bd877f16a205cc6be86210ca22ecc4a9880f0fe62a745258a2f02fa2a5208dc77b04f61df456784e30efa09ec5678b0b15f2046c581827910d21dfc2d040cf9282189464684ad0ba611e42f984c9098a033c2e9807304de0f1c1bd4479871a1cc440d86d10a9611e475145a1952618942e989c30f1a1b6c8168a611772254c40788fd11663704266cc8d123e374c6da852c84f309ec57c811b1606189458585d30efa2b3c3c6877f0db629845dc8953101e2f5c47e8c8d123e09e425687b31a8a15dc6e08731049617ca13cc6970efe298436d8af90efa2b3c55489c3069216b43dc815d157a02f45d18123099a06b46e8809310ed046e13d8af90efa2b3c55483490d2e046c3678279148a138c5d9895311fa168454989670efe29822d0c697069209ec3be8acf09c6046c52282790d9e2be458580a90efe29842c9c1290f6612b42e98bb306a6254c11e880f17ae247c2f985770e6109ee3bd827a884b2ecc85a89530a7e23f473f87cc8543189437c87af0f1a164414c8bb904d2072a14cc7af12a6254449388b317a611a43eb8313054109ee212829921fe1df43bf87f315422a7454f8a4b0a7a09ea086c6f90c4a1ebc3c68bb312a625644078bd7124e37045a0891f0aee164c5e7826f10f20434598427b8c4a2a5c25689970f5e1e3410185af17660f1c4a9880f17ae22cc48f8c8d0aee09ea2c9c57707de247c2964577895a152c85d45738a7e276c03884c5037e0e3402c44dfa36e2b1c5618ac5155618943d044258efe0a6487f878d0efa109443487f3152e2a7454f8a4b14fa14f410186250476322c5d944258d2e1dfc14c83490efa05748db87f315422a7454f853d152a1be431285a3177105762b1839b0f9a40fc25085730aee16640ae800a87cf023c21242998d2e0d2414c83e710d21df43bf87f3152e2a8454e8a4b14fa14f410184ad0ba608ec1c0c0911e610d5620b835485330f9c3bf85630b1621a43be81551afa1fcc5178a9715422a745258a7d040608ec255835282ab158c32981551f2e187438a838105310f9e05487af05e6)) (q (ReplayFast.packedGroup 6 0x293452b8ba3179e04740a1818c84c309d452c4061809a0184252424b94c22af456780bd09322c0a11cc04d0d8a08c41428b7d040e3e8460b800a840f03ec191836683c3013417681a3844a0d92057c04d01f6158c29b85b1015e1902085c3930345042602687090d8a1d0a06ac4ad0a8236a2016c77f001b1dec06a80cb0f9e1e3410381c50212042c00690ff21de21a40168c6f04761df46dc85531166254c0f0402d801a013406a810b096a0422006c20702160cc402680d502122ed419287dd0dd2032c0e286a102961f3c3c68e010efa23c46dc81e1006e12e44ac8b41046a080469b802d077200341db420195c20804561402d8d4208d425c803706621e3469b83b9001a201c016423595c60804562410b809a03540848bb5064a1f7424280cb040e07140a5878d09ca358c7cd800b11e203ac0f0879112a2042c57984b1077d042e06a80cb040e071402684e511e207844a9880f02120c947cd88070215087e283840e840f013406a810903bf311c026828509190646799804c821329d43be82070aa60354442821b0572082402680cb02961f3c3c68bb312a6203c5eb8db90322203c084834b03bd086e02688bd20924332103c0d5009a139444240d581aa15f2100c54118c107e610f842f0afd072602683191e39035627880d4821304245614165809a08946a18f1d13b6059206ac77b01a906ce2c88f7f0fad066e11d85910f1a2f5c47e889d11620cfc7f585771b7602142f086570ad21b4420a86830c920ac20bec04d05da0c646118f1d0f9a0a140fc820682cb066c1fa413f9dfe12ba084cac7149e34b487140d58efa035415c81090efe05946dc8af91606298453d813f205a09d42e8804d0f1a2ecc4a9880f11fa22cc1af8563030605740058b7d036604a462a81c90be5059608480d50efa1fbc90a813f0efe1e34579912d14b62bf42e88a8d067e11ba0aec56303e104fe02682ed0632308c78e8d29050a06d47ad410981aa1df43c690ff021236e457c8b0316161dfc5308a7b08ae2c44026895312a2203c5918e811526349452241098efa48543bf87ef15e644b452d827502f903563be877f02ba03545888db914c2059410082751526013457c863514c22b3c5d98953101e2f5c47e81091ba60fbc844813f1489080602683191a86276c10d413f91fa29844e1878d152640b41af8dbb027e22ca084c04d0c6a29844e185ad0f72158c0848a93205a42246e981b3025231ac6dd81ad0a5a42d477f81fd839217c20b2cb1115f218d4530804d0f1a2c2c35a85d312a625444078b231d022a4c0118a4481ab1dfc0b280d50efa05743bf81fd04021fbc3d784b10f1a01345648a5b0472254c11a8bd704f108e684481e0846b26dc026878d12a62f5c47e83ef0aee422451f821b151a0cfc6dd813e8437013484482ed0632350c3e68f61046a081e698896e83fb080406a877d096205743bf87ef02fb01345648a5b160a07f429f817d0cc20a143508c60840709f435e40d581aa1dfc0b2c7ef02c9035606a82018fde2bca06ac15d0efe1df43f785630f1a01344db8ac9225a296c0fe8b050212060c54682fd1c3208ec06a8bb312a6203c5eb88fd1b8222cc6e985d5211228fc0948dbb04aa1e7c3988059089a370a0fec04d0ba605f4330823b050a2a3435081e1147e0bb44a981290f9a203c8a94183830601320e4c6a30bda32fc3e6419b809a0bb418e87cd057a02b44b741838b3a007c29b9085015e25ba0bec7ad0ba60e020b0c4a7039105768ee8a7482ab12c41a940db88a210ca050cbf90d0d01ae2ec82aa809b1dec035830900d61df46cb804d00d61dfc29e816102ba032c050814b02aa254c5eb8f6f15c102860ae806b0efe14f40b0815512a20d1c4a980a10f1a198c026877f01962f5c0a58577175e12b40c2849319ca036c2c18869116608ec9338a890a821dcc3e98cd082c301ac229877d009a02846c0877f00d614f40658663030a1c4414f8831051e0fec5d989510f1a1f2c620872282bb01ac0b0415582ba114a050c2b300d701343bf80cb02961df405084c707e60cf4256817d00d63c1c11c8f7702aa0d44434849f05721ba400984a50d220d1411d851f0c9e066c6778ec311ee24a40c1419b847612b4263851f0c9e212c49488dd0aee0b220bec0b1014301343bf877d0a7a028478381550572066c0be8bb2833701343bf80cb01423ddc0358c6f0476055487f88690f1a1f3c3be851712a505f610184e302f9028605480a10efe013429e814b0f9e1df40cd8185133e0d2c1af82b9176636e44a9878d11660a4453741df902630ec540419b814243fc3bf804d019614f43c6814b0f9e1df46dc819b0f760d2c43488b3086d066e29e82b91766254c4078bd714d206462bb82b914de37d42ad8a7081430644271877d152e013405091b702fa16ac0c44191809a052c85084ad216202844348c6f0efe0d2c20e8dff0a7a1e340c8871119b216ac50b8583031225541fd8bb312a625444598347190a0e920c8c14b095a032c29e878d07d22a8454e8aa30ba618d43c9820683072e6426084d909ed05fe2cf844705c6349a0bec809159105863be8d3482bb2ee414041558472107439282e2809b013430c41378a7e009a08dc6c505f6046c2b683aa82373d2481f82bd05820cb40d7800b00ae10bc2b781d281db0f1c326881b033e) (ReplayFast.packedGroup 6 0x8bc0dd40658136004403288f1009a007c003886901520c943be8f5701962ffc25886e9038a43fc81b8bb3040208d44a9895912a21b2c4598b41068e41bc48c8903176e1452054c007015221a447887f115f22c2c5308939148a40b40aa40a990d223c45708a3715ca294c933827302a9026e008806511e2007c003814b01521df412288690f16071411d809b0fe22be45858db906a6291204dc8f115c228dc5728e2506a50046032804d003e001c3be81850d8a035404d82ed0632093c0e489311a52004406c80c11e8d026e25888f1000e026c57c89c315da298449c8acf148a1b3c549902d0b0a04a42a0822b084a1edc17b895312a20e4c04988b1097e3c2c1a3864306e5026e3f88a850136294a06ac01f0d8a06143be867900ca23c439a80070f72046c122878b038a026c57c89c315da36e45678a450d9e04a4115842512a60e544078bd711fa15546dd86d70e62175c2f8409b8476001c0e288f10fe21ec45708a371c4a2b0431e8129045610944a98371072a23f475d8dbb09510196026801f000e136c002834d067a0154252869101360b741928bb517fe01941a2890d18a9026e04d801f009a001425287ad09aa03541a8824f0efa02941f985411152405c47b40d58136135400f804d000a12943d6823b0efa03541f9409b803e02a404d8350815301341768319049e02cc05c8641020224c41b2822f0789026e026801f0efa0fcc2558d970d3e001c26d8129000a129402a823b1646389c48683b9050617d42f8841f070a188401b84b90815007e3bd802d000e136c19e919b0efe0d34094801e80cb052c2588333164603ac3c88350803f01340a587cf09aa001c26d877d1b720fcc21e854106a209c411d8bde800f001c29585e70322147a003c77b0efe02a40d0804d003e001c0328209013612c40848a7b0f2e1df427288690696054c8db826082a70cf402a84a5083e0fcc0f383448213013400380050efa26a439f824a8137026c054c1a1009a007c003806505023c1c11c8b0321fe0b7457c8abd0c4a02a43bf82dd09da0422054c77d0395007e3bf81a100ca007c054815309620134104817b11e2077c3cb834b10d20934130841917fe11c42904261a1fe33844ce424d8342019400f80a902a601340ef879710d20d2c0bd88f1041212c4118866b12f22efc4de8a6f049a358c20c8c150015093687f88b312a610d20efc01f00ca29ea0bdc01f0161054e0c28a7a8153007c04dc0650595007e03281a1009a08c414280a905ba2be41408b030c4a007c27484b1013643fc3bf810983420a3c43484b105ba40b453088b312a61ad2054c04d09260c94699833281370134002877d0efe06145678a6115f22bb42a0851918c1007e0d08281051e01940a5877f06fe100c16e84e915261df453085d10c4a2b3c6dc801f161621a414f8b23157a24344a88ba3013609345d9401f809a0a14118817b1f420c8c7d98361003e26f2032c1a1009a01940a981df000e1dfc054877d022e078408484b104c1042602682310ca62eb436081090f8a0502130c591041219c467083d883c30134176839b044d02a63bf81e1015221a40d0804d03be001c0a980651a260d2c10484b10ce222cc13041e1815221a40d0815303be0134003806504621dfc2b1877d04120d2c08b81e10ca62eb40a0800b015f1674057426192a62e5c5d941e1a36e43fc6708b4e8213013417681e1044a352c00540a982a606840848a7102a601340d0877f04121df4084806503be001c0548ce1176625441a38587046701343628563044e1e240c182ff1f4208ca0efc15304f201920a9c065009a0684142877d051e0a441408153000e072c13081df151109863be806505220684140804d02a6001c0e584df096246dc67087cf04c2278437c877f021509863be806505220684140804d02a6001c0e584df19c243fc14782850ebe29fc0efc77f09be08c41ce823b04c1072e0268231050a081c003856316fa002c24d85990c09054e140806503be019414882810f9e054c0e541df8fe22b8a0e5c06505221df40d081cb0522068414780650c02077a0e5c28f10d20134142877f048a0a7c3008ce121fe0a2411d81cb1c4a140c55741cb8c0216340e587a315e10a7e0268285046219ac4bc89bd12fe0da48658cd71aaa0a56492824885230684026828502f644fc7d0417b84721b1402682310eae05ec70f8ef8851f013414282ed063225fa144ca5514a6072e312858d0395077e47890ff03bd054e3f8815283bf077c14487f115c10a2625887f1134e0a8454241df8fe22b92032c0b10efa0fcc0d0804d000a1a4419e828500ca416c1a24065809a0a1425581a1000a12943d680550462180437c911b00c2107c34f866b12f226f44bf830b063201947e341a18ef600b4026827b0342077c16e41a18efa00b41f9833d093e0a241a286ef051e004c25287ad0956013413d82850ba20ae40b38c2306a21dfc1a6823b067e306c050891b079206840cf88630cd10a3e01683f30f9e15f401684ab093e0a241a286ef009a09ec142833d0ba20ae43bf8c23069a0d4417e833f123625cc4818143187e0c2c86587d70b220572144c27b05034224026427b805a02c213cc7f114d9042e52c810b1569098625687af19c243fc50188b31096246c4a9890d1766098413c8aef14aa4014558427984ea))) (q (q (ReplayFast.packedGroup 6 0xcf41f9834d000e136c24f804d001a12943488e81121a004416e84e51b7209ec59190ef06a10046016849f000e136c2528e81121a2e3c3d6806917320664255800709b63a044868b23016207241a84005809a00340038011135208cc00280d5003e030400e8a39148a28a4519906f095a3cdc0068233095a013406a824506be001436287cd210a02bc162843909ba2ecc4a988fd1b820cfc65e82530baa038200ec04d001a004406089a9000a007c119801d14aa2b0c2568f37009a003406080d5048a001436287cd015e0b1426e80bf176503060268005000e18840b99036817f08ec747401f800e07140808a60803b013400880050c7a003411989a9003e0304567801d095a3cda00fc00d01aa09143c5801f003a29a402689db045e427436284cf06ca02fc28483230b7a3e84216401d809a0354122823b0252001436287cd015e0b1426e801d04a1035602686c5126205944ed870d1fe5007e006804d000a1e2c11986c5000e08ec00f84dd015e42744ed822f099e0da41b28293017f013428485cd0936432a057c6c5009a1f3484284a11d52171407d83f706b641b40054061899e0d92008c0070022136c1a683f3067a1a440308271001a07841a8800709b6129425580ae80c30fcc1a6800709b602fc16e827100c102fe05f800c80c31294256800709b60134006806101fe02bc1a8893101620134176864101fa38840e483031a8102be094823b164603a2008c00d000e00440a581e110d209142a980af0216035451c8a45147a1af44c38a29020628ca06ac00d0022154c0f088690296001c06a837f0182270c5678b0b205a071425d81090d46089a085c621206e445c1fd41038ba62ecc4a9880f11fa3704266833e81ab003400881010aa6078443480d5135629545618109020629ba084c00d015e078412285ad000e01343dc82c5137a1f1c21c810912a62ecc31090370e2a3f42084c23b17ae23f46dd8dd304a2094c08f81ad00b218e46f341038ac60134113844f0c8203f43ec90cb06ca1544114847e8203001c0268269038a05a206ac63d001a154c0f0824510d208ac4a9880f11fa03545638a591b82374c0948dbb197a0b143988e75044d035600685530456254c31e81e1048a158c00385d301aa293c854823b101e23f40fe85f281ab174c31e800d03c20914434878b047604a425f89530aa608aa008c00d000e013400880c1038a040c06a8a45147a28cc3cb84e50f6612b483781008207001c00880c1038a00340268af115862be43d984ad0f2e3c1c272834b0203138c06c40d58022001c06081c5001a040406a81d114e504060268acf1fc229a206ac63d01aa03060658a608043089400580fb06c5007e09484ad0c7a1ebc115895317ae23f46e0833f07de36ec2658254803b23f44a9822a80231ebc0068007009a080c0088a39147a28ac4c38a291466174c25684fd01223cc4837823b0632093c0e4810d1476007431083fb0d82040c3ca8641015a002a00ec00709fa00dc0808bb3114a0ed2008c00704060034060801115e22b1c52c8a8b0c7a13f4094823b1bda2eca008c00d0182001c10180370f5e00444d58a5515862a1c25684fd012208ec06c801f07f616440cd88eb1a7a0ee447c8385099200d446e88e711422c8c44c80850bbe007200fc23b012213f42568c611766152c2a3895311fa319400ec12504a9004600382030e6a00342d680110aa60f7431e87af0456254c4a8880f17ae23f4010801d003e293c52484ad191a11a4013854b0a5a174c2c886890531007e31e822b12a6203c01088fd0ba604a42c985f30be22a04355823b181e3194727856a802318f40038203140608ac4a98959101e2f5c47e88c9004200740088a4f149a12b4646839300660fac1f384c8802318f41158953101e00844ac8c0911fa174c02683410252164c00885f31556303c1c8801e8183001c1018037009a03045788ac714b229cc31e84ad09fa0c6412781010215030600382030182291c5378a690c7a035627e85928183001c1018037009a0c6412781c90182295456184ad01aa128c0808621206e338c36089c71a81040625184fd012201341768c61176614fc4a9893117ae113c32084c90aa203f405683851c420d94005874b0902102206acac309fa013418c82ed000e0fec5588c61176614fc4ac89311812190407e815b06c9030600382030e6a03042a983dd0c7a013412780a50456254c40788fd003a1e2c1158953116223f440785d30c7a0134176829706821ee42c981290be21a8c35587cd039a14fc1aa8170818318f402682ed052e001c1018a030456254c4078bd711fa00740088a4f149a12b414183931ce21312008c63d0456254c407802112b2302447e85d3009a0d043dc8593025217cc55585f1053a31241c8838903d208740e6840d110d00363bf800d002202c204dc09b094900363bd877d001a052c06a400d801a00441048007009a23c425880c101aa1e5c0c2834b10d2036420c8bff0e220ca42d384650902185c3108bb312a604042bc88b2820315044a9895117ae22cc1a38f91118229ba06cd03721fe267206ac01114f61fc4060ca6d00231dfc00840a984fe1e5445d40118ef6004204dc3450d5217640c54065895a1bca00fc57b006622247354011809a007c008806505da0c6412781c919ae099c71083650232) (ReplayFast.packedGroup 6 0x316251913904d61a8c15b407b800a0ee40188b010ba2189400f90930a0e128c89c826b0d460e1427885ef170a2ee200ec507198e481c7d040118062007c03d8011003a1f9c58180c9000a001c3f38a4502522c0c27a85f9101e23f4458800f18aa307470d8a930d461ef43df86b9018a0944667876f047a3e241e740c58abe03142988327019b3e843a8875309360572062c55f0a6238241d6859907ee002a00ec01d00f5004603d801d0fce13c4008407b800a00c481b801f14be463458b85f9018a001458080c9000a2c043f781130fe6290c4df84b7101e23f462a8e1b089607343b784f1177225644a88b41068e033403d87d11c69044e00286791486032400289bf101e23f462a8e1b1b7632f422582d10dad03160028b170fe646340188a5f003e03140028b09162e437c5218b01206e032400289bf096e203c47e8c550d560734066810b968225640b740cd8ba211cc48c8170818b0014521800516122c044df878d018a03264a9816e818b001c11d85d1101e23f47f58c55128232f435582d10ad6044c40d407b800a0e144df84b707ba141c0b8803706d60db480984f11a7a0f6c66d855f065d00c6002803115ee1cdc3f387ff15f2139454e4031800a01ec01882870a1d00c6002807b216217e40188b5123421cfa018c00500f642c42fc84f5003e05941fd80310fce29845228abd019a001485885f90fce04a44e184f506821cd4276822b12a6256440788fd18123e1406285d71d960b7c06440c5800a001c276822b12a622c447e880f0fce2a4c09485f90e1213d42cd85f319321a8c3de87bf0d7605f434c825104b212c4208823d0a5203141e740cd801e254c3784031800a01ec858801f14be463400286d9148617e427a8b1702ca00c2064c0330d2639aa018c00515760d04276822b12a625644a8880f11fa30241a38f8501922a44018876d1d96095400280cd09da1dac63685d7137e3bfc45182e5189208443cd403189da08ac4a8834712b230244a9880f0b3617cc01886a3038e042c0bc83e11a7903260028abb09da08ac4a8834712b230244a988fd06821cd46dd80310ed613b4636829d1ace3122018c22b12a6203c2cd85f3089600c203dc00502a601ec064908906f1032600281530a1e032403d8b1d0e42032c0aa87fd15ca065c51b4155800a032406581530a1e01ec58e87210476052c5848a43000a001c10a815482a703240b987ff02a6068601784e514c9065e4b88bd5114d05ce00280c901961e340b487270342070a0b4c005005e29e20b2c50702c90326002801f0bca17e427a80c90fce29843398b0b148a1b3c0088e1109ba2dc40b289590de22af2064c00509ea14cc5848173000a297c27a85f90bca007c521918d0db203242cd84dd108a059632884a302ca05a480481e303ba1d6438a80fb032d03260028a430d461aac356816915761bc4018c005137e0d0439a895312b2256c47e8c090c0600c428280c8834300140a58533032312c40c5c0051612254459181aa83071c240ad417d8d46042c10940c9811a333c01980c882f7194c35182130e123e9205ac0b5001505ce8448a7882d319440b284a31c2a4022018c005161e203c36b857b0ba622242f98e6b070a00c40b48033157505a632884a3043d05963288507240e00dc38a83d11a420576114800a82b7128c328875081c303841a6415389ca24d209fc0070d2203e44254125800a143a08fc0050c45046e3fd8af28233001403d410d800a1792085c70900c504260028a91004629e2081c00704a62cac3e14101863244e46638231050a30fc23082070282331207fc7bb06a103e6002823b08d503a60038c2c81c309c426d409385c215640498eb68093012429688db16a612441c483bd07c5035600287e71599030600280cb14de08ec0148a86817f02cc4e582fa815f1f9c581409985d6068a044c7e7008901c638486510946348468d84010452015c0ea80fd0e921f6423f4069808a01363f38a7a808b001453c403f84620a1410386b6805b02e43f58ed303a9007e0028496803b1f9c5304011800a2c5c57c8a45161604a47a0400d85462982003c045000b1dfc3bd80050f1a03e4002878d069a001c26d833d025200343508c4b00260044002878d069a001c26d82710ec61354467814b0bcd0046002821b0bcd00360028011001a179a008c51f00090036002804d1e0214aa002c77b0efe1df40038005005a136c1a6827100220014016833d069a0074058802d07e612ac026800d02ba432c016816506a208ec10d82dd05fa158c0c1800b000e136c09483f319be223c42585d11ec20d1200ec00d00220014016801d06a2059400f89db0f8a06bc7be401f805a05f4058401d800a00b41f9833d069a00742a9800d0476001c01684db0252024466f8bdd00e100762a9800d002200744b78007000a030c351802d069a086c16e833d09b61a8424f823b0f5e0fcc2568129098e337c5f98895111e2dc449f834708d2212c62a8dc31a7a37ec39888bf04c6085c1bb84670e750076002802d069a08ec006801104360b743d783f3095a013419e800709b604a4350849f0f9a421416282ff04a22254447889716e222844258be30aa60cf42e8834508720fcc256834d098e15dc09f8385012a127404c84630822108c21380b12196164401f80a5138e0222008c005005a)) (q (ReplayFast.packedGroup 6 0x107c1dc80b103320d441d68e091de60e9c82182b68263009400881e3003e157c03883510162041e00f855f063204c42988151029a002c1ff81eb017501c61188011068a12940f1834d067a068c00f800f1236097c5e7841f0286141c33581410575009600f81e30abe00441a6833d034600940f88351001e21cc47582c1068a01c420f81070566136c0948971112a2dc42f88f850ed6175c0bac41f0ce200cc636817502f207a401d410780e21c240f8833d03461a8c0bd869b0d32136c0cc8e7d12e2223c5e08e55014a02c429b859d020d0b0600881a3069a0d44169823b067a0b1c4a782c109b50b1e008833d0ba2068c1a68351001e246c83f88730476131c00f84b70d720b0426d812912e222b444a888f16e2074470d84b30b5222dc3718397028a205a160c011067a17440d1834d001e246c0f1801f003a107c1e1860b02860aee4c280b0856f0c6415d42b380220362158cdf103c900962af802480c3402411782e900c10abe00884b1067a17440f182312272107c7b386e901620c640aa42a18a0e382425183ad240e336c07e8fa1006e1dd48e141e380220d3419e81a309aa04340a58543024a04640c2801303c6147c2958b1d21120d4426d82d312e22cac08541e3824a061407c869100260c3426a81a30296150c25881e3027e220c4b182a10216029416282d3057a2dba06cd0890161001e00380d88367001c0d9419b800e066a050c007014103b600380ec819f001c06742ab800e11e2154c007055d00d600380348543001c4544005800a14ea143c005050d0066002801880530014014405f800a017a004c00700110a7e0038468853b001c41e429b800a424a0dcc00503710a6600390c8852700143454291800e3f1a147c0050e710a260028cfa8507001469c4281800a474213dc0071fd509e6002830684e7001c1fe426b800a1cba131c00718510986002865a84b3001c4744255800e140a127c00506f909360028378849700143854247800e193a11cc0051ab508d600384408467001486f4227800a17e210fc0051c69087600292108437001c8324217800a144210ac0050db1084600284f48403001c75e41fd800e3a8a0fac0071d85079e00286e483cb001c42041e3800e219a0f0c00710c9077e003877083a3001c42541cd800e22ca0e5c0071985072600289be838f001c29241c5800e1a320ddc0070a4506be0028b088357001c3eb41a3800a11ea0cbc005154d06460028a5e82fb00145664173800a2c3a0b8c005160105be0028b1682db001455d4167800e0aa20aec00515ed046e00386868223001c342410b800e1f0a064c005148503060028a9080631aec2734011800a004457b811b000a004457b8031015f1ffc54e4031802202bc0c2803121fe030457780c9021640dc03e8a1a8217001c0a5878d096222cc4a98765176503260028736815f00140088af70fce2be203dd1390aea0072012c0bf004a0a6c03c4025804a02fc82182bc8023001401880111fce001400880c900f6254c10a8bb880f7001c002807b0196004405787210476174408840c9800a004403d80cb015e1c84007895311e22ee2057c005005205b203dc00500221792012c5670d8e0eaa008c0110062032c01280c9015e004403d80050196003c2e380290e1502be00880310196009405580070ba2052c3c684b111660322055c005047606aa03dc0310022032c012807b0156001406580af005213fa057c0c9001e4382055c0110062032c01281850ba2052c3c684b1031605ba03dc0110062032c03d80ab00fa009405789530ce22ee2057c007015601f40c28213004a1744312814b0f1a203c5fe800f00822e848128e41000e0014091812b030a084c0a582470f8620f42a7852d16a60d7453f802914cd02ae0c28213004a0324002880f001e31545168029145501ee00280110062032c01285d100f601f455d9005030a052c3c6819080f70014008801f0062032c012918d01920014521818516120d0401285d10c4a203c47e8c55123e1a8c35580ab157640140028b09137e052c3c6895103161dbc12881cd05a20f2c23b4025800a1c1c002872f00f6254c012807d156633841f24025800a061457d8b011476229c48b88991332009203dc0051602003c012ca89005229c2008c0050bf2001427a807b0022007c1188025015e057453081670abe007455e84ed1772254c4ac800f16822a4c6b48531017e1ba4085416782ba29840578025002203242788bb9000e25441a3895916821744312823102ce1e3425884f11d762edc53d8387050a0f0c1038abd1f42331a0aec7e700f505563ab81f5094206d47fd415389da0202057c07b006202ba085c53700f2288c2cc8429131103162518cc711da09aa012c03100f61f9c58186251616298410990ff0022007c0f28ba5018a032400f855f160618945858a61042643fc3c6880f204a2e841c28123004a2af41d0835d07621bf43cd4025800a007c28384a3198e44e413584d709061b9401283da818b001c31281e5171e2e940b3878d09621de4425823d09e22ee41c3895307720f0c4078abd0a0e031203dc00500222c5c2fc84f5021600140188b010c4a1e3400f807b09e22ee44ac895116820d1c60f8d3d0286157c53c8113987e07c4865410b800a00c4580810b000a00c427a85f916021894008807b0a35) (ReplayFast.packedGroup 6 0x2c40cc82b705d2410c08b81d50942171204fc3f3009212942ec80550346178c1ee84a30cba00dc04f891b0162029c20483b90141029e1d4839f20860e8c15b80b3249e02ea050c3191b8a183a04fc4ab0bb22f5c4938f4f1dba318c088823d08920dbc3cc407f80b2025c086801d00fe2984108816f159e2c0c2d685e300922c2c03585d9148a18c46dc84e31766254c4ac895117ae3d3c5a08347047a40545db809f157a165c928409f82de2b3c2d683dd075e3b742ab87990b2e2e7203fc2a3042201fc3f3817080ff007408680590092025c06a807f0fce05b404c8bd1014101fe04b8059003a0434024806b01aa178c1ee85530fce032411980910c6206e45d9895312b22f5c47e8b41043a38ac48c84490f31012636181f7044a01247d085310ac207e40ea406b87da197c03f90430aca1b844004059812e043400e8059160605bc5308a930a5e2b3c16e816f001e254c0508abd05a6027c6dc806b1615028631784f91765016604b810d003a01640d184c7069a0d141f983510476003c475891b015a029c20f84ab09c20f0c6368093019a129402a86a90bb2157405081d103de067446e85a9071e15a2066c3f303460d3400788eb003a029c20f834524a2160c42782d30476045c79e853f0b9203c407d8237054a018205ac65f0462081c03040ad81c6068a053c1a305a60d1404f84a5095601aa02cc097021a029c8db85ad0fce07240c8817102fa05b414080c1053618bc5d9895312b225445eb88fd113a0cfc4648347088a374c2ed85dd24a21f5405682cf035a01640dc40ad9ba608ec0e48cbd05ea07040b340a7812e043410885ad003a1f9c0e4819102e205f414080c1049e08ec04f8233035e176459181e511ba223c4a8892b1ba62ecc31880c922721a8c08d8111033a08e421f81ac813f197425186c300c217a407d859d045e07542e5409982e205b411983a1035d025e3c0801c811b2af4549862f09da003c2fe407f84620fb4821820b0dc203f43ec809880c71f64865836680c31b0c06640158172122c00a82c280bb4544022404f8c8e1c242a686c300c61a644af83050bfe2c9c06d4049817e493434d869904ae0ab40da842f05d602d2017c0bf049210bc0d3401d83c60074024851f005e14aa024c5e7003b00440f1801d009200bc05840498022068c0248637003a06141308691094a0d3407c81e302960cf4263801f068a017426d80610c42189c20f84a30a0e35e422385c5225e14fc0df822d0eb21ba4027406180220074030807186a2019e01480b080c300440d1834d001e246c19e801d03c606143488261068a017426d80490c6e129407c814b003e018420f83b109620f0c0fa82b103e60e24091803a80c30614130814b034619ac25185071a0e111c2e284b10a7e04fc4b1810a80bb03e40a581290c5212c41584049802200740f18fe10161007600e801103c60cf400f80490422036426d81650c7e107a024c01d0c42004416e833d068a189c314841f09b6084402480b0809f042c081896912d60234449892b04a2123c5c8404983c644e43518cc70dd208c4008833d0ba20d340d1801f050a009410383511f4208ec00782d3094a25cc024853f0abe118428e830b0355012600f81e3198e0a1411882070a0e0504021ccc5130900962838100803b084400880b100220b741138025003a010c1a884b10b22078c1a6833d0346007c01f831909b60594094841f00660174384882f00922d240da84d100c2013c4e586c70d2a0e8c03380ad027a0e0a027c12902aa025c10782bd02f20b14027887280c31a8c3de81550d32083c208817910a206ea02ec671083e0cf409481a3002612943488e110562243448b823d068e0174728817480931c2415f90090092272c36380fd074617242e780ad0936144a024c31902aa025c1d182bd06b601fa021c011096202c400881a3069a003c475887303c60cf400f803f09b60594094809f0bae17540ba401d80220b74113802506820d3419e81a3068a007400984a50d52012426d81291c22243448b8bd3174a2e3c44c90150ef22e9c2c880430355012600882dd003a1aa419e83450ba2089c01281e3003e1644258804906a202c47b3841f0a0e19ac0804049802212c42c886a9094a004c19e83450ba20d34263823b00e20a64050853f110613da00ec011067a0d142e882dd044e00940d187e903c60d3400f801d09b612c404f835101620c6402480a703ae0182024c4db0b5a107c1e184b10b2204a42e881a3098e19c40198f670cca072c0ca8703121a230c11e8f89183a326402440a78a0e128c1d692071c1203f401b85130902272c4e982a0813f08ec4b8889903bd0076008834505ba089c01281e3034608c42c8801d055e272c07e82eb06d20a140ec401d804a004425885910cf20cf42e881e3069a068c263801f06a208ec00782d3053207440f0891b110624344b1888f113e41fc5d3812b0246007429f90090216071c0dd86c90d72029c368837522720aa429681f302b2107a00ec01103460d341a8800f11d600940f1801f003a027a012c1e300220d3419e81a3003e009425281310566136c0b281291c22107c48b805d11322e9c1a880b1063200cc7af41318022078c01284a50026007c2af834d067a068c1a286a90262136c0948c55121a245c5d28b8f1132097c3958263174e)))) (q (q (q (ReplayFast.packedGroup 6 0x258c3c080088093001400e8049009e191c02cc7110b02107202ac7110312128c0b581770fc1013e0028015019606140a5801d009e06bc055817109621e0412786f300320322027c015000a032c0c2814b003a025c2a9804f00be13fa027c7ff152e327453e4049802a046201fc14b035e05c425885d90315005600a80b1002a011402a800509ca005400280cb0296025c0248a71096229a401f8a2a8093025c02a8015000a032c0c2814b00fa1eec8db834b009201646b2804e80b30d2c25886711a8a254c0468bb280ab0054126404f951217640274049958e13f4024404f94fe2a04050820080932a2c563926d1885005600280cb029600a404b8015034603e41a88a0f07e50056002832517fe00140a580970962061401480cb002a05c4060824f035e08ec37990c3019100567f08014807f152479640158052052c47887fd118a2dba002c5e7000a29ec03080058422025c00e80490c8e0054086803f00da0c8c027811700aa01643ce800503ae11744e3805a80b303ec754867501d60e8a02ac04f012e007408680490aa600fc1a080150b5a0164122805502de0174530405580aa12c43f381c9032205b40be81af00fe0322027c01d021a012404b806d064600fc01b84a30c9601ac02789c703fd01ae086801d009200fc04b8553002a016404880c3011205bc0358a608113154c12280930112068a049c0370aa612c43f381c9032205f40d780c90b22066c4758d3d07722ca42a984b103920644060817d035e032410e823b1fa623740e882cf1142177c2f0826f0cad024600e810d0092025c036803f006e0c8c370815b0bd208bc02b83a90c2a23e2044c34d193a0fca036c6470e2a41ac7ea8f53022e002c1e9848120d217142e6875101ba1b82030c089016101561a680a706a101261088055068a0b741a681a300920054086801d0b22025c1f9854900c2107c048847480c3068c1f9854905ba16441a6865d0aa60244631806d11ba1b0c03088a1227203ec0fe80a5063a1974361924d027217fc1d4839f04c901b60d18f4d11ba2e3c2568345098e129400986a90bb203a40e8811105be0b8411e826e80ab08440248015021a007402a8a6100da2c0a042c71b0066051c0f6860c80db12c40b78781159e15246308631148a0fb41188a7b20860c6487940558546005404f810d0092005400e84a30cba1e043f38171049e164402a86c3227213ec06486e90c622ecc4a9895117ae1b341dc8241070a087202ac01d0f02093c0be84ad02e207240d78055019218c43798bb30b5e25641e483c707bd01561f691390462410c37080fd06d20a140224049809200541a881a3069a0b4c11d801d0f020c541f940498422005400e804902de2984549902d05a605bc3c08315159d0126151806d021a005400e80490fce05c404987810fce05f425681710b22021429f80550d8644e479680c8810b08ec04282cf05a203ec0b8824f04e605f40e48ed700aa19e4361809101ce032431882f71766151c4a989510a5a23f44588347119a38ac32b8bb1083502160be83cd01f6128c32e817d1dae172c02a86c311be039c1c28037081217fc394828c80db02140368350814f0fcc0d18a03193901b600e810d002a0d34053841f0346003c475834500da0b72053c1a305a608ec1a282dd0cba1e041f98549015a018425280130d52026c2ec851c81432a243178a7e811b18bc5334085802a0214006809f160602340b7409f8fce05c4049c16d0c5e13b43368080810b0844086801d0f02197400a8061001a01562a9805502de01ae549805d993a2b3a02ac5530962012411d87e7039205c40be8233035e164404885d904361ed40f0829107920b4416788f7010a13aa024c7e701810056086801d0092191c02e809300d6167405880550029024e02e834d034604341a8823b05a6024c29f855f1e7a0fca049c10d0126167402e82dd0346025c3f687db0979024e02e81a305ba00740248647021a024c04f85650dc23e04071409f80921c5402e801d0c8e04340588fd50016027c00e40938e2a191c83580b080bb0074024810d00ba024c108406b8c8e1c5403580a10aca075437080a7190e002a050c06b0e2a02cc04fc6470b320282035c7150126191c251806b03aa3db4111822d21721e541fc406b8946027c01b864b00d5027e04f902b0b3207ac0a7818081671c54323800b016606a40e940b38c8e1b840a48752814f024c323849b0b3202842b281d50dc23db408a81db0dcd02860d48534813f2eb4005406b8f2a01aa049c09301f6167418e80b901dd024e3238715012603f404f40938c8e1c54049809f8dc21d443a984a11cb9024e2b282eb0fb21a02035c64707f2088202ec05d14c22a4c816801d0092016458584f102de0b4c4e18781159e36e404888df1e7a024c12987b50892223c2ef85e117821c3a02ec2a30092043410885ad003a0d0402c87e7039203040d7809702fa0a04035816d00ba01fe048823b0de219144a9895b18c223f413d86031a7e38ac0b0406b8c8e128c3ca8ce3001603ec2ce85cb0aca07543708e1480bb017406440598c8e40842a640498092084202ac6c3017e07dc711865500163b4c0ea85308093025c03f83f3068a0b741a68059021a007402484a500aa1aa403585d909b612ac04f841f07861384239863318d2246c2c1892704c6) (ReplayFast.packedGroup 6 0x6400180390e121a6434d805f1cfa03d430f4039800a006400187090516194c02a86c9007242bc5b481a917250156384874280571224015401980aa24d403280550031019602a822680bf00140fd8b3880ab0014001865100be128c032806d030a1c440c4805502ee056c3ac8659088e1f840ee912f067203944e2867480db0844032c05f00061394032804c80d7194438a8f811a42079c114822f00ae002c22f849480cf0014663857110990196003800280bf093408680590231007e8398004800f02a40024003803e000c0038051808e047a00fc007126a000c003801980b2171a003c003003e05c4060806500d60064064800700be01140b680330a0a05c431885ad032e06140d7873502960a6c0ab86e90dfa1bec02888c3088501460a584b102e20a6c0b685050c6206140d785d90f1a2e941a3860b043e050c0a285830f36099c1b582e307ae126c24381b7054e014202fc0c90c6206140d785d90392052c3c684a30cba1e042a9805f176608fc022895916824054326860b0c0e050c3748267066a41e2003c01f02e20064064863100d616b40328003030a06bc06087350f1a001c0b685050de2256460488c916820ec414d8084800f05740b880c90c6206140d781c902961e3425184b109e2001c5dc8045047e254c4ac895112b6203c5eb88b116820d1c80a80670c9a05f460f8d3b0a0e050c2c18267066e3eaa035c0650231006600f80650032000a032c01f008e000a02fc06502f9011e0028c350089007e002878300be007c020c0af0c4a09aa00fc003030a017c109800f0006052c2a98bb312a625444078bd717fa010487087ff153a2a5c1448047003d019e3c69015019d0186002817f016d017e0028003186a29c402f90370006338403e86251df5017e002800301be003c02f85531765017e0028003030a084c007805f00c230d40a5895312a2203c5eb8a6f0082298c5348a2b183a007a030c0030f1a01f45018bb3000a08c41458c35030a43fc4a98959101e2d045378ba1023a06340a186090dd222f202fc00300bb00143fe846c80b70b5c0854059986a0012001c0050f06000a029c06f0b3201d429c404f810e14da01fc00504fe014c07e85651fea1f64865401b8f060012001c21100360114002801b02ba05c431285d102de03040e4878d04fe003c0be8281049e2ecc4a9895912a2249c5a08bd3068e0a7c83f810d044e01dc027881b0dc61924001859103561c142d24003800a05c42e8907f03921b8c324800311a6206c127828100b6063c02c803f043d016e11981af0b52067c11a40598ba241fc0e485a50e0a41340f981ab019203b42c19139035e1d244e5404f878e24643e88e3e80371f9c57c8b030c4a174454987fd001e36e456784e31766254c00d868e808f0b54085401b8f1a18942718bb312a2174414f89c3071a2d4c42e883312a60e4c4078fff12b6180c5fe8bd7068201240238c1d0d760b5407b801b0216130c05140498a5a1564013403f8b06181200fc78d095a152414f8026802b001403b827f040e1a8c1d9821280230d5c581400f8f0a0012006c243000b0034002811e801b00440078209001a005479980e0801b00340078209000a004424f834d03460d1400a814b1c0200a42e184a501f20d442ec82d30a3e12c459181e112c624a4085854f080d003e00a800f09ca0032007c51f002200540338015029600441a2800f096200141a681a306a20b4c00f85c3094a1764591896302161524106401f802200540068e010161003e0088345002a001424f834d003e078c19e82b900e2068c35985d10296131c11d800f05a6246c25882b103c207d40ef812b12d20e1414e88990216094c29f8d3f011615a426b8507083e03446b44011802a00342728010802b00141134011802201140088005044e05cc0b8862b03221e34149803f0029010e0148044802b09d40e14011800a0a3c3fd82750022089c0a580150086092c0148a74808709d464e87811591009648c8514803b14c40f8800a802b1e043a0400d824a0016002800d0a7a1432006c0050412003484486bd002a09c41a64015800a0034104908904050036002800d0196005400e800d000a3f84104401d800a00340658015001a001410482690919005629e8430801b00141048269021a00341a6827104da136c25e8231002a02d41f6865f069e1b8413c80fd219619fc1b44015821a00341a6800504da12f413884db068a0b740d18d1904120cf42e88015083e19c4313801d094a097c3d0891b020e003c775401d867a001413482090462081c1a681a31f4200940078351063200743638154804b0f0c313801f000a0824475891b0102307c2af81430225005600f834d000a09b425e827109b608c426381a3041209a403d8cc72272141c3358025094a3bac11d82d3002a050429f855f08c212c42c8830b062d00560028269041208c41038042801b0054006401d86321fda00ac275000b0074002814b030a032c00a87610ec61e3425280130092180438886470ece3d4c29580291dfa142c1a8804f18b60c9419b825d031208641ea404f83460b4c26a869f0a86042c4b489631126228412882530a8a0cea024c51f002b001400e8015009212f4027864700b2068c40284d4809f01240d180150c6e00140c28013094a032c07c814b003a0d142ec84b103a2)) (q (ReplayFast.packedGroup 6 0x331c0348231040e01dc01f856108c2012c03a8b8b00da3e7426985bf080900160348077007e00143f5805d04620132008c1a30007006400180430422006c00180110032005c14b81090429006600d80190022005c00186a1004e006400b87e70d9d006600d8019002e004400f874c8033006c0088003004e08440088003004600645cb80168033000c008806100ce0432008c01b002e0084020801719c240dc15c8003002201f400c401180421f9c00880168043005c0ae862502e1005e00d80170006010c0168210803b00740318020805b003c113802d002e0112016c00300c200bc18c8080804302fc0d2801c802f000c0108017005a24d4092831f083900b601080170006009e3dd8b1d0231008600b87e70422089c0868af91386017c585802d001e154c5678549095a008452289131e8208ac0938121004e254a016c05f0fce2be408682270422005c001800f0aa6008401b8a45122608ac4a9880f007201ac18e802c8043000c030865300fe014c11881e708fa425c01080750e26116a02fc0030422018408682270fce005c384873f01160afc489801d00be003c2a98acf005e2ecc2a4815f12a62f5c72980bd0ca23aca02fc0d305f100be0018029986e0adc03480870106019200bc003002e00bc0148935024a0c7c03d88bd0fbe1214102872c8053000c00b80290f7621d2017c7fb030a0a4c53a402797ae009a00bc017005e084c007855321fe1e3402f87e7148a2be45818913161608ac7a0895312b22544090880f16820d1c2f79015071a36e45db879a80bf0354567402f844e003c01787e70aa6005c3c68acf148a2be44e18b031226152485a82f7045617441ca838d011e254c4ac895100e6203c6048b41068e17c44568bb1006216a2017c21100060184045802f0092043200bc00f010a005c0448002802f000c030805300f20c7c043807b00de019402f80171a2a1f7200bc185002e0492042c0850421022e18d81b500f502263ff802914c9021600180610fce089c15a8080800b063c002400d801a1a9a040c4f3000901fe087800480ef01dc002407b9e36001203ccbfb000901d63bb800480df04cc002406d909a0012034c27f0009019612d800480c70bbc002406185ce001202fc1350009014e1458004803b075400e8004806b1a8c0c18212803b02fc03c801d08520bc200cc00504620b9c5fd831f1e4d000e01a811f0032000c01a812f037a018408c4035800a006401a8003186a35c201ac0050f0600d402285c70032014c01a8a6f029601140078a690a9212b40c284e500fa46dc109900c80a700d443a8044806b001461a8019844e01a400c8003006a007c0de40358032000c84489130fce09f4064401984220014006800304d200640e48171018205bc13e80c9008a1e0c0ae86250ba2014c0b68505021a003c0be828305020a6c02f81530b2223ac416821b006a203c2a3823f0259017e002828102fa08c4103807702da14140b8878302ba174431281c90f1a00fc02e81af0466026402d905d04aa246c3568583047e2f5c09b860480bb3e844374053800a00640b8800304fa03243c1815d0ba21894022823102de03040e482690f1a04341039139198e1a8c3748fa1035e003c0be84fd0502016c2c88053124e058a02dc5d100ae1654028891b184e240c0a1818d023a0ac45d0823f121a2e3c0764051901e2dfc02840578ba231a41e483c700a2014e48d8973120625740d54051901e249c0e685ef022208fc44840198032000c3f38912809b001401f8229045e01240ea80570cea1fac1ad800b084214e40298087027501262cc847e8033013400287830462043400182690f1a005410380190fce2c0c4e18a9315f21744258862509e2003c567854918a22af466391390dd23e8458581e700a21ddc21c80491236181c3048143031a047415885f1047e24343268b8f033e046a028c08b1e9a03a446e82d70325013e11f879a803300143c1810d0462005400187e716062be42e8862509e2003c6dc8acf00322af404e8be8803300140018269021a08c4007803f0cd644e400c8561009611843bb884d2196021c2db82948033001408687e70462000c1348207198e3e8458586e922721e0c00a8b0315f2003c5678db909e218942e88a9313861e3403180190872117c22a8049123603142dc853480931e345eb89270d1e073408d838d047e06745a980488033001401f9247003216648654047807e006421085348033001402787768007006402d805100b60064001804702d2046202dc0050006016c1138019018208440b7810d0f060114002816d09da057431d8bb312a20d1c5e9895918121e3413f9089019201740d984b10b220d6414f8e51006607b43cd405d800a05b4276815d0c762ecc4a98bd70f0a05f402a82830a7e25b202dc019044e0844001800700890066002878300b624d4001801900b604643ff81a080b7006400184e500b900ae2a7805a803300ac00c800f0fce2be45678abd017a18ec88a845880ab001413f80770c0a16742cc87f4807302f44f1402b800600e40158185042100ae001802b0073089c8588500805700ac00c8003030e003c8db80390fce1cfa01cc3fb1766254c5eb87e7159e02f46ce402b8296089c00287a902960064007803900aa272c08b810d0fce03f42b285cf157a291405e802a80ab) (ReplayFast.packedGroup 4 0x21240f0892b03262ec411f86fd071600ec0ce84170389005e3c080030162000c0088005002e003c0c28013068a052c1f9854901ae005428f833d003219ac2518d07088e02da00cc00302960fcc25e8345094a004c26d807100220004314854909620b34085896912d6258c488891d039e228414f89dd191a4054155401782320056001800500b202c2002c01b0422000c0028015001e02c40308028802b000c030832101010016001800506a2003c00a84db0022000c16e8591068a0cf431483f3095a15242e88d190aa61f4c00b8c690792006402781e5168239643cd40198626413466e81aa802f000c0088001068a0b742c88d19067a15243e984ad0ba21c0c382804f048e074412c88f7121a0e540fe8c1d0209005600180010022001400783f3095a15241a8810d068a0cf42e882dd1a32014c1188591105a005c20f8015040e331c2a986e91f421f4c252809b0cee08fc46e8963103600f4085802b05aa15aa00bc00301610016001810d000a02c4005c01d00c201a40d84005800602c4000800306a2003c1f9810d068a0cf42e882dd1a3201a400284a500261aa400584db0c52154c25580570b2a014448d8025179d002e000800300d20d441f9833d0462154c255911b00b6107c310801716fa01a411882070092011c0054017a272))) (q (q (ReplayFast.packedGroup 3 0x42242c884e109b61bb40e381bb1ca618fc1dd80c711c62dc446485f700e610ec6e34007800e001200ac05905b9004e47080110006003c1f9800b0a92001400380950aa6394a006c011000601a4002800f07e6002c2a484ad0d460984006870916a2001c16e841f012a085c03b85e70ea23a7c2c884e112da1bb446e83b9114232cc30f81bb0822308c34e400b8296084400180b10006003c00280690026002c01f80772112013426d820700ba001c180853f00a9004e0a5810c800b000c1a28005029606142528013002a147c00b855300e20044000800307e6152425884bd0bb20b3400480e912d225ac4b1808f11c2) (ReplayFast.packedGroup 2 0x1400f821103120462000c0110006001c25e800f000a09845a8828709b600d420f809500060044000833d0c7e003c13082870b5a1ae41f9800b0a921cd42a982770066394c07988e30062232446c4007800600540088003001e00341f9800b0a92001c20f801312d2042c47b8095095a0cf400287cf0bce)) (q (ReplayFast.packedGroup 1 0x47c00180b100b2089c000c01b000602c40088003001e0fcc0058549000e12f40008005083e025408c84e11ca623844b48009059a03fc1084005800e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462924 : (runProg 6 (evenMask 217) (s2462924,get4 s2462924 0) p2462924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h43 h58 h64 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2462924 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3278 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1148 71),Z3993,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1841,Z2594⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3531,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1403,Z4079,Z1403,Z1403⟩,(R u71 Z2002 71),Z2710⟩,⟨⟨(R Z787 u76 76),Z3756,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1525,Z4156,Z1525,Z1525⟩,(R u12 Z2241 12),Z2821⟩,⟨⟨Z984,Z3900,Z984,Z984⟩,(R u65 Z1679 65),Z2381,(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3326,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1191,Z4011,Z1191,Z1191⟩,Z1880,Z2647⟩,⟨⟨(R u12 (R u11 Z534 11) 12),Z3596,(R u12 (R u11 Z534 11) 12),(R u12 (R u11 Z534 11) 12)⟩,⟨Z1439,Z4097,Z1439,Z1439⟩,Z2051,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z849,Z3791,Z849,Z849⟩,Z1565,Z2294,Z2846⟩,⟨⟨Z1022,Z3918,Z1022,Z1022⟩,Z1724,Z2418,Z3098⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3380,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z1237 u9 9) u27 27),Z4045,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,(R u6 Z1915 6),Z2664⟩,⟨⟨(R Z631 u69 69),Z3651,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4115,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2128,Z2779⟩,⟨⟨Z897,Z3830,Z897,Z897⟩,Z1587,Z2330,Z2889⟩,⟨⟨(R u6 Z1063 6),Z3936,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1752,Z2476,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3472,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R (R Z1371 u75 75) u89 89) u123 123),Z4062,(R (R (R Z1371 u75 75) u89 89) u123 123),(R (R (R Z1371 u75 75) u89 89) u123 123)⟩,(R u70 Z1951 70),Z2687⟩,⟨⟨(R u70 Z679 70),Z3710,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1500,Z4140,Z1500,Z1500⟩,(R u43 Z2225 43),Z2801⟩,⟨⟨Z947,Z3868,Z947,Z947⟩,(R Z1635 u128 128),Z2357,(R u57 Z2921 57)⟩,⟨⟨(R u70 Z1102 70),Z3972,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1803,(R u57 Z2506 57),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3282 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1155 71),Z3999,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1848,Z2616⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3550,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,⟨Z1410,Z4084,Z1410,Z1410⟩,Z2011,Z2723⟩,⟨⟨(R u1 Z798 1),Z3762,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1533,Z4160,Z1533,Z1533⟩,Z2261,Z2833⟩,⟨⟨Z994,Z3906,Z994,Z994⟩,Z1696,Z2385,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3333,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1198,Z4032,Z1198,Z1198⟩,Z1886,Z2651⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3606,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨Z1450,Z4101,Z1450,Z1450⟩,Z2061,Z2758⟩,⟨⟨Z860,Z3805,Z860,Z860⟩,Z1570,Z2301,Z2853⟩,⟨⟨Z1034,Z3924,Z1034,Z1034⟩,Z1731,(R Z2433 u107 107),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1275,Z4049,Z1275,Z1275⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨(R u6 Z647 6),Z3656,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1483,Z4119,Z1483,Z1483⟩,(R Z2141 u58 58),Z2783⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3839,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1608,Z2335,Z2897⟩,⟨⟨(R u6 Z1074 6),Z3946,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u43 Z1763 43),(R Z2484 u128 128),(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3488,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1375,(R Z4066 u27 27),Z1375,Z1375⟩,(R u7 Z1967 7),Z2691⟩,⟨⟨(R u71 Z726 71),Z3716,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1509,Z4144,Z1509,Z1509⟩,(R u43 Z2229 43),Z2806⟩,⟨⟨Z953,Z3876,Z953,Z953⟩,(R Z1639 u128 128),Z2361,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z1116 7),Z3981,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1824,Z2553,(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3290 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1164,Z4003,Z1164,Z1164⟩,Z1852,Z2627⟩,⟨⟨(R u12 Z437 12),Z3564,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1419,Z4088,Z1419,Z1419⟩,Z2034,Z2729⟩,⟨⟨(R u1 Z809 1),Z3778,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1543,Z4164,Z1543,Z1543⟩,(R (R Z2273 u76 76) u107 107),Z2837⟩,⟨⟨Z1000,(R Z3910 u27 27),Z1000,Z1000⟩,Z1705,(R u43 Z2394 43),(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨⟨Z141,Z3341,Z141,Z141⟩,⟨Z1207,Z4036,Z1207,Z1207⟩,Z1895,Z2656⟩,⟨⟨Z612,Z3620,Z612,Z612⟩,⟨Z1454,Z4106,Z1454,Z1454⟩,(R u57 (R u43 Z2076 43) 57),Z2762⟩,⟨⟨Z872,Z3816,Z872,Z872⟩,Z1575,Z2311,Z2857⟩,⟨⟨Z1041,Z3928,Z1041,Z1041⟩,Z1742,Z2457,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3436,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1291 u58 58),Z4054,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1938 70),Z2679⟩,⟨⟨(R u6 Z653 6),Z3665,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1487,Z4132,Z1487,Z1487⟩,(R u122 Z2157 122),Z2787⟩,⟨⟨Z929,Z3858,Z929,Z929⟩,Z1618,Z2340,(R Z2906 u128 128)⟩,⟨⟨(R u70 Z1086 70),Z3954,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1778,(R u57 Z2490 57),(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3508,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u12 Z1389 12),(R Z4071 u27 27),(R u12 Z1389 12),(R u12 Z1389 12)⟩,Z1979,Z2695⟩,⟨⟨Z739,Z3722,Z739,Z739⟩,⟨Z1513,Z4148,Z1513,Z1513⟩,(R u43 (R u12 Z2233 12) 43),Z2812⟩,⟨⟨Z973,Z3881,Z973,Z973⟩,(R u1 Z1649 1),Z2366,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z1124 7),(R Z3985 u27 27),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1829,(R Z2563 u58 58),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3320,Z35,Z35⟩,⟨Z1181,Z4007,Z1181,Z1181⟩,(R Z1874 u5 5),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z473 u76 76),Z3570,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1430,Z4093,Z1430,Z1430⟩,Z2043,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3784,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1561,Z2283,Z2841⟩,⟨⟨Z1004,Z3914,Z1004,Z1004⟩,Z1716,Z2410,(R Z3076 u58 58)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3373,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1214,Z4041,Z1214,Z1214⟩,Z1905,Z2660⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,⟨Z1468,Z4110,Z1468,Z1468⟩,Z2119,Z2770⟩,⟨⟨Z892,Z3825,Z892,Z892⟩,Z1581,(R Z2326 u125 125),(R u64 Z2868 64)⟩,⟨⟨(R Z1051 u69 69),Z3932,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2468,Z3158⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3445,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1295 u58 58),Z4058,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1946 70),Z2683⟩,⟨⟨(R u70 Z668 70),Z3690,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1492,Z4136,Z1492,Z1492⟩,(R u43 Z2175 43),Z2792⟩,⟨⟨Z937,Z3862,Z937,Z937⟩,Z1625,Z2348,(R Z2910 u128 128)⟩,⟨⟨(R u70 Z1095 70),Z3964,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1797 u107 107),(R u57 Z2499 57),Z3257⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3517,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1393,(R Z4075 u27 27),Z1393,Z1393⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨Z769,Z3739,Z769,Z769⟩,⟨Z1519,Z4152,Z1519,Z1519⟩,Z2237,Z2817⟩,⟨⟨Z977,Z3891,Z977,Z977⟩,(R u1 Z1659 1),Z2371,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z1139 71),Z3989,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1834,(R u122 Z2581 122),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R u64 Z3279 64),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u71 Z1150 71),Z3994,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1842,Z2597⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3543,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1405,Z4081,Z1405,Z1405⟩,(R u71 Z2003 71),Z2719⟩,⟨⟨(R Z791 u76 76),Z3757,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨Z1526,Z4157,Z1526,Z1526⟩,(R u12 Z2242 12),Z2823⟩,⟨⟨Z986,Z3901,Z986,Z986⟩,(R (R Z1687 u105 105) u113 113),Z2382,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3327,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1193,Z4012,Z1193,Z1193⟩,Z1881,Z2648⟩,⟨⟨(R u12 Z553 12),Z3598,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1440,Z4098,Z1440,Z1440⟩,Z2054,Z2753⟩,⟨⟨Z854,Z3792,Z854,Z854⟩,Z1566,Z2297,Z2847⟩,⟨⟨(R Z1025 u5 5),Z3921,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1725,Z2422,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3382,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1269,Z4046,Z1269,Z1269⟩,(R u6 Z1918 6),Z2665⟩,⟨⟨Z633,Z3652,Z633,Z633⟩,⟨(R (R Z1480 u89 89) u125 125),Z4116,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2135,Z2780⟩,⟨⟨Z898,Z3833,Z898,Z898⟩,(R u64 Z1594 64),Z2332,Z2891⟩,⟨⟨(R u6 Z1065 6),Z3937,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u43 Z1754 43),Z2479,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3473,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R (R Z1372 u75 75) u89 89) u123 123),(R Z4063 u27 27),(R (R (R Z1372 u75 75) u89 89) u123 123),(R (R (R Z1372 u75 75) u89 89) u123 123)⟩,Z1952,Z2688⟩,⟨⟨(R u71 Z714 71),Z3712,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1502,Z4141,Z1502,Z1502⟩,(R u43 Z2226 43),Z2802⟩,⟨⟨Z949,Z3873,Z949,Z949⟩,(R Z1636 u128 128),Z2358,(R u57 Z2922 57)⟩,⟨⟨(R u70 Z1103 70),Z3974,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1820,Z2541,(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3283 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1156 71),Z4000,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1849,Z2618⟩,⟨⟨Z421,Z3551,Z421,Z421⟩,⟨Z1412,Z4085,Z1412,Z1412⟩,Z2016,Z2724⟩,⟨⟨(R u1 Z800 1),Z3763,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1534,Z4161,Z1534,Z1534⟩,Z2266,Z2834⟩,⟨⟨Z995,Z3907,Z995,Z995⟩,Z1698,(R u43 Z2387 43),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1200,(R Z4033 u27 27),Z1200,Z1200⟩,Z1889,Z2652⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3610,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨Z1451,Z4102,Z1451,Z1451⟩,(R u57 (R u43 Z2067 43) 57),Z2759⟩,⟨⟨Z863,Z3806,Z863,Z863⟩,Z1571,Z2302,Z2854⟩,⟨⟨Z1035,Z3925,Z1035,Z1035⟩,Z1733,(R Z2434 u107 107),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1277,Z4050,Z1277,Z1277⟩,(R u6 Z1924 6),Z2676⟩,⟨⟨(R u6 Z648 6),Z3658,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1484,Z4120,Z1484,Z1484⟩,(R Z2142 u58 58),Z2784⟩,⟨⟨Z925,Z3840,Z925,Z925⟩,Z1614,Z2336,Z2898⟩,⟨⟨(R u6 Z1076 6),Z3948,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1769 u3 3),(R Z2485 u128 128),Z3204⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3491,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1386,(R Z4068 u27 27),Z1386,Z1386⟩,(R u7 Z1971 7),Z2692⟩,⟨⟨(R u71 Z727 71),Z3718,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1510,Z4145,Z1510,Z1510⟩,(R u43 (R u12 Z2230 12) 43),Z2807⟩,⟨⟨Z955,Z3877,Z955,Z955⟩,Z1640,Z2362,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z1118 7),Z3982,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1825,Z2557,(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1168,Z4004,Z1168,Z1168⟩,Z1860,Z2630⟩,⟨⟨Z440,Z3566,Z440,Z440⟩,⟨(R Z1425 u76 76),Z4089,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2035,Z2730⟩,⟨⟨Z814,Z3780,Z814,Z814⟩,⟨Z1549,Z4165,Z1549,Z1549⟩,Z2276,Z2838⟩,⟨⟨Z1001,Z3911,Z1001,Z1001⟩,Z1707,Z2396,(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3351,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1210,Z4037,Z1210,Z1210⟩,(R Z1900 u69 69),Z2657⟩,⟨⟨Z616,Z3629,Z616,Z616⟩,⟨Z1456,Z4107,Z1456,Z1456⟩,(R u57 (R u43 Z2078 43) 57),Z2764⟩,⟨⟨Z873,Z3817,Z873,Z873⟩,Z1576,Z2317,Z2858⟩,⟨⟨Z1043,Z3929,Z1043,Z1043⟩,Z1743,Z2462,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3437,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1292 u58 58),Z4055,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1940 70),Z2680⟩,⟨⟨(R u70 Z661 70),Z3670,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1488,Z4133,Z1488,Z1488⟩,(R u122 Z2160 122),Z2788⟩,⟨⟨Z931,Z3859,Z931,Z931⟩,Z1619,Z2341,(R Z2907 u128 128)⟩,⟨⟨(R u70 Z1089 70),Z3956,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,(R u57 Z2493 57),(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3509,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1390,(R Z4072 u27 27),Z1390,Z1390⟩,(R u71 Z1988 71),Z2696⟩,⟨⟨(R u12 Z751 12),Z3733,(R u12 Z751 12),(R u12 Z751 12)⟩,⟨Z1516,Z4149,Z1516,Z1516⟩,Z2234,Z2813⟩,⟨⟨Z974,Z3882,Z974,Z974⟩,(R u1 Z1650 1),Z2367,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u7 Z1129 7),(R Z3986 u27 27),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1830,(R Z2565 u58 58),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3321,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1184,Z4008,Z1184,Z1184⟩,(R Z1875 u5 5),(R Z2643 u113 113)⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3589,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,⟨Z1431,Z4094,Z1431,Z1431⟩,Z2045,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3786,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1562,Z2285,Z2843⟩,⟨⟨Z1008,Z3915,Z1008,Z1008⟩,Z1720,Z2411,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u57 Z1223 57),Z4042,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1909 6),Z2661⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,⟨(R (R Z1476 u89 89) u125 125),Z4111,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2121,Z2771⟩,⟨⟨Z894,Z3827,Z894,Z894⟩,Z1584,(R (R Z2327 u105 105) u125 125),Z2882⟩,⟨⟨(R Z1053 u69 69),Z3933,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u43 Z1748 43),Z2470,(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3446,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1316 u89 89),Z4059,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1947 70),Z2684⟩,⟨⟨(R u70 Z673 70),Z3696,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1493,Z4137,Z1493,Z1493⟩,(R u43 Z2191 43),Z2793⟩,⟨⟨Z939,Z3863,Z939,Z939⟩,Z1627,Z2353,(R Z2911 u128 128)⟩,⟨⟨(R u70 Z1097 70),Z3966,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1798 u107 107),(R u57 Z2502 57),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3519,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u12 Z1394 12),(R Z4076 u27 27),(R u12 Z1394 12),(R u12 Z1394 12)⟩,(R u71 Z1997 71),Z2703⟩,⟨⟨Z775,Z3741,Z775,Z775⟩,⟨Z1520,Z4153,Z1520,Z1520⟩,(R u12 Z2238 12),Z2818⟩,⟨⟨Z978,Z3896,Z978,Z978⟩,Z1661,Z2377,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z1142 71),Z3990,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1837,Z2583,(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3280 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1152 71),Z3997,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1846,Z2600⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3545,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1406,Z4082,Z1406,Z1406⟩,(R u71 Z2004 71),Z2721⟩,⟨⟨Z792,Z3759,Z792,Z792⟩,⟨Z1528,Z4158,Z1528,Z1528⟩,(R u12 Z2243 12),Z2824⟩,⟨⟨Z990,Z3902,Z990,Z990⟩,Z1693,(R u43 Z2383 43),(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1194,Z4013,Z1194,Z1194⟩,Z1883,Z2649⟩,⟨⟨Z580,Z3599,Z580,Z580⟩,⟨Z1442,Z4099,Z1442,Z1442⟩,Z2059,Z2754⟩,⟨⟨Z856,Z3801,Z856,Z856⟩,Z1567,Z2299,Z2849⟩,⟨⟨(R Z1027 u5 5),Z3922,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1727,Z2424,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3384,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1271,Z4047,Z1271,Z1271⟩,(R u6 Z1920 6),Z2667⟩,⟨⟨(R u6 Z638 6),Z3653,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1481,Z4117,Z1481,Z1481⟩,(R Z2138 u58 58),Z2781⟩,⟨⟨Z902,Z3835,Z902,Z902⟩,(R u64 Z1597 64),Z2333,Z2892⟩,⟨⟨(R u6 Z1067 6),Z3938,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u43 Z1757 43),(R Z2482 u128 128),(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3477,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1373 u75 75) u123 123),(R Z4064 u27 27),(R (R Z1373 u75 75) u123 123),(R (R Z1373 u75 75) u123 123)⟩,Z1958,Z2689⟩,⟨⟨(R u71 Z720 71),Z3713,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1505,Z4142,Z1505,Z1505⟩,(R u43 (R u12 Z2227 12) 43),Z2804⟩,⟨⟨Z950,Z3874,Z950,Z950⟩,(R Z1637 u128 128),Z2359,(R u57 Z2923 57)⟩,⟨⟨Z1105,Z3976,Z1105,Z1105⟩,Z1822,Z2547,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3284 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1158,Z4001,Z1158,Z1158⟩,Z1850,Z2619⟩,⟨⟨(R u12 Z433 12),Z3555,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨Z1414,Z4086,Z1414,Z1414⟩,Z2028,Z2725⟩,⟨⟨(R u1 Z804 1),Z3775,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1536,Z4162,Z1536,Z1536⟩,(R (R Z2271 u76 76) u107 107),Z2835⟩,⟨⟨Z998,Z3908,Z998,Z998⟩,Z1701,(R u43 Z2388 43),(R u57 (R u43 Z3002 43) 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3337,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1202,Z4034,Z1202,Z1202⟩,Z1890,Z2653⟩,⟨⟨Z609,Z3613,Z609,Z609⟩,⟨Z1452,Z4104,Z1452,Z1452⟩,(R u57 Z2070 57),Z2760⟩,⟨⟨Z866,Z3808,Z866,Z866⟩,Z1572,Z2304,Z2855⟩,⟨⟨Z1037,Z3926,Z1037,Z1037⟩,Z1736,Z2435,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3390,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1283,Z4051,Z1283,Z1283⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨(R u6 Z650 6),Z3661,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1485,Z4121,Z1485,Z1485⟩,(R Z2143 u58 58),Z2785⟩,⟨⟨Z926,Z3841,Z926,Z926⟩,Z1615,Z2337,Z2901⟩,⟨⟨(R u6 Z1077 6),(R Z3950 u27 27),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,(R Z2486 u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3501,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u12 Z1387 12),(R Z4069 u27 27),(R u12 Z1387 12),(R u12 Z1387 12)⟩,(R u7 Z1977 7),Z2693⟩,⟨⟨(R u71 Z732 71),Z3719,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1511,Z4146,Z1511,Z1511⟩,(R u43 Z2231 43),Z2808⟩,⟨⟨Z959,Z3878,Z959,Z959⟩,(R u1 Z1644 1),Z2363,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z1120 7),Z3983,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1826,Z2560,(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1174,Z4005,Z1174,Z1174⟩,Z1866,Z2639⟩,⟨⟨(R Z468 u76 76),Z3568,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R Z1427 u76 76),Z4090,(R Z1427 u76 76),(R Z1427 u76 76)⟩,Z2038,Z2736⟩,⟨⟨(R u65 Z821 65),Z3782,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R Z1555 u15 15) u27 27),Z4166,(R (R Z1555 u15 15) u27 27),(R (R Z1555 u15 15) u27 27)⟩,Z2278,Z2839⟩,⟨⟨Z1002,Z3912,Z1002,Z1002⟩,Z1710,(R u43 Z2399 43),Z3052⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3352,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1212,Z4039,Z1212,Z1212⟩,(R Z1901 u69 69),Z2658⟩,⟨⟨Z618,Z3632,Z618,Z618⟩,⟨Z1457,Z4108,Z1457,Z1457⟩,(R u57 Z2081 57),Z2765⟩,⟨⟨Z882,Z3823,Z882,Z882⟩,Z1578,(R (R Z2323 u105 105) u125 125),Z2859⟩,⟨⟨Z1045,Z3930,Z1045,Z1045⟩,Z1744,Z2463,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3439,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1293 u58 58),Z4056,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1941 70),Z2681⟩,⟨⟨(R u70 Z664 70),Z3682,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1490,Z4134,Z1490,Z1490⟩,Z2161,Z2790⟩,⟨⟨Z933,Z3860,Z933,Z933⟩,Z1621,Z2342,Z2908⟩,⟨⟨(R u70 Z1091 70),Z3958,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1794 u107 107),(R u57 Z2496 57),(R u64 Z3221 64)⟩⟩,⟨⟨⟨Z315,Z3512,Z315,Z315⟩,⟨(R u12 Z1391 12),(R Z4073 u27 27),(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u71 Z1991 71),Z2697⟩,⟨⟨(R u12 Z758 12),Z3735,(R u12 Z758 12),(R u12 Z758 12)⟩,⟨Z1517,Z4150,Z1517,Z1517⟩,Z2235,Z2814⟩,⟨⟨Z975,Z3883,Z975,Z975⟩,(R u1 Z1653 1),Z2368,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u7 Z1130 7),Z3987,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1832,(R Z2566 u58 58),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3323,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1187,Z4009,Z1187,Z1187⟩,(R Z1876 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3591,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨Z1434,Z4095,Z1434,Z1434⟩,Z2048,(R Z2750 u125 125)⟩,⟨⟨Z845,Z3787,Z845,Z845⟩,Z1563,Z2287,Z2844⟩,⟨⟨Z1013,Z3916,Z1013,Z1013⟩,Z1721,Z2412,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u57 Z1225 57),Z4043,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1912 6),Z2662⟩,⟨⟨(R Z627 u69 69),Z3642,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4112,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2122,Z2776⟩,⟨⟨Z895,Z3828,Z895,Z895⟩,Z1585,(R (R Z2328 u105 105) u125 125),Z2886⟩,⟨⟨(R Z1056 u69 69),Z3934,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1749,Z2472,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3469,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1353,Z4060,Z1353,Z1353⟩,(R u70 Z1949 70),Z2685⟩,⟨⟨(R u70 Z674 70),Z3707,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1494,Z4138,Z1494,Z1494⟩,Z2223,Z2794⟩,⟨⟨Z942,Z3864,Z942,Z942⟩,Z1630,Z2355,(R u57 Z2919 57)⟩,⟨⟨(R u70 Z1099 70),Z3968,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1799,(R u57 Z2503 57),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3521,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u12 Z1395 12),Z4077,(R u12 Z1395 12),(R u12 Z1395 12)⟩,(R u71 Z1999 71),Z2704⟩,⟨⟨Z781,Z3743,Z781,Z781⟩,⟨Z1522,Z4154,Z1522,Z1522⟩,(R u12 Z2239 12),Z2819⟩,⟨⟨Z981,Z3898,Z981,Z981⟩,(R u65 Z1670 65),Z2379,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z1144 71),Z3991,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1838,(R u122 Z2587 122),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3281 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1153 71),Z3998,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1847,Z2615⟩,⟨⟨(R u65 Z399 65),Z3547,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1408,Z4083,Z1408,Z1408⟩,Z2005,Z2722⟩,⟨⟨(R u1 Z795 1),Z3760,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1532,Z4159,Z1532,Z1532⟩,Z2260,Z2831⟩,⟨⟨Z992,Z3905,Z992,Z992⟩,Z1695,Z2384,(R u122 Z2998 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3331,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1196,Z4014,Z1196,Z1196⟩,Z1884,Z2650⟩,⟨⟨Z590,Z3602,Z590,Z590⟩,⟨Z1445,Z4100,Z1445,Z1445⟩,Z2060,Z2755⟩,⟨⟨Z858,Z3803,Z858,Z858⟩,Z1569,Z2300,Z2850⟩,⟨⟨Z1032,Z3923,Z1032,Z1032⟩,Z1730,(R Z2430 u107 107),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3385,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1274,(R Z4048 u27 27),Z1274,Z1274⟩,(R u6 Z1921 6),Z2674⟩,⟨⟨(R u6 Z641 6),Z3654,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1482,Z4118,Z1482,Z1482⟩,(R Z2140 u58 58),Z2782⟩,⟨⟨Z905,Z3837,Z905,Z905⟩,(R u64 Z1603 64),Z2334,Z2895⟩,⟨⟨(R u6 Z1073 6),Z3942,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u43 Z1760 43),Z2483,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3479,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R (R Z1374 u75 75) u89 89) u123 123),(R Z4065 u27 27),(R (R (R Z1374 u75 75) u89 89) u123 123),(R (R (R Z1374 u75 75) u89 89) u123 123)⟩,(R u7 Z1965 7),Z2690⟩,⟨⟨(R u71 Z721 71),Z3715,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1508,Z4143,Z1508,Z1508⟩,(R u43 Z2228 43),Z2805⟩,⟨⟨Z951,Z3875,Z951,Z951⟩,(R Z1638 u128 128),Z2360,(R u57 Z2924 57)⟩,⟨⟨Z1110,Z3978,Z1110,Z1110⟩,Z1823,Z2548,(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3288 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1163,Z4002,Z1163,Z1163⟩,Z1851,Z2620⟩,⟨⟨(R u12 Z434 12),Z3563,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1416,Z4087,Z1416,Z1416⟩,Z2033,Z2726⟩,⟨⟨(R u1 Z806 1),Z3776,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1538,Z4163,Z1538,Z1538⟩,(R (R Z2272 u76 76) u107 107),Z2836⟩,⟨⟨Z999,(R Z3909 u27 27),Z999,Z999⟩,Z1704,(R u43 Z2393 43),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3339,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1204,Z4035,Z1204,Z1204⟩,Z1892,Z2655⟩,⟨⟨Z610,Z3617,Z610,Z610⟩,⟨Z1453,Z4105,Z1453,Z1453⟩,(R u57 Z2072 57),Z2761⟩,⟨⟨Z868,Z3810,Z868,Z868⟩,Z1573,Z2306,Z2856⟩,⟨⟨Z1039,Z3927,Z1039,Z1039⟩,Z1741,(R u64 Z2449 64),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3433,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1290,Z4052,Z1290,Z1290⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R u6 Z651 6),Z3663,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1486,Z4122,Z1486,Z1486⟩,(R u122 Z2155 122),Z2786⟩,⟨⟨Z928,Z3854,Z928,Z928⟩,Z1616,Z2339,Z2904⟩,⟨⟨Z1079,Z3952,Z1079,Z1079⟩,Z1775,(R Z2487 u128 128),Z3211⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3505,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1388,(R Z4070 u27 27),Z1388,Z1388⟩,(R u7 Z1978 7),Z2694⟩,⟨⟨(R Z735 u75 75),Z3721,(R Z735 u75 75),(R Z735 u75 75)⟩,⟨Z1512,Z4147,Z1512,Z1512⟩,(R u43 (R u12 Z2232 12) 43),Z2811⟩,⟨⟨Z972,Z3880,Z972,Z972⟩,(R u1 Z1647 1),Z2365,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z1122 7),Z3984,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,(R Z2562 u58 58),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1176,Z4006,Z1176,Z1176⟩,Z1869,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z469 u76 76),Z3569,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1428,Z4091,Z1428,Z1428⟩,Z2042,Z2742⟩,⟨⟨(R u65 Z824 65),Z3783,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1559 u15 15) u27 27),Z4167,(R (R Z1559 u15 15) u27 27),(R (R Z1559 u15 15) u27 27)⟩,Z2281,Z2840⟩,⟨⟨Z1003,Z3913,Z1003,Z1003⟩,Z1715,(R Z2406 u15 15),(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3372,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1213,Z4040,Z1213,Z1213⟩,(R Z1903 u69 69),Z2659⟩,⟨⟨Z619,Z3633,Z619,Z619⟩,⟨Z1462,Z4109,Z1462,Z1462⟩,Z2117,Z2766⟩,⟨⟨Z886,Z3824,Z886,Z886⟩,Z1579,(R (R Z2325 u105 105) u125 125),Z2862⟩,⟨⟨Z1048,Z3931,Z1048,Z1048⟩,Z1745,Z2465,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3441,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1294 u58 58),Z4057,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨(R u70 Z667 70),Z3689,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1491,Z4135,Z1491,Z1491⟩,(R Z2165 u105 105),Z2791⟩,⟨⟨Z935,Z3861,Z935,Z935⟩,Z1624,Z2346,(R Z2909 u128 128)⟩,⟨⟨(R u70 Z1093 70),Z3962,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1796 u107 107),(R u57 Z2497 57),Z3237⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3515,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u12 Z1392 12),(R Z4074 u27 27),(R u12 Z1392 12),(R u12 Z1392 12)⟩,(R u71 Z1993 71),Z2699⟩,⟨⟨(R Z763 u15 15),Z3737,(R Z763 u15 15),(R Z763 u15 15)⟩,⟨Z1518,Z4151,Z1518,Z1518⟩,(R u12 Z2236 12),Z2815⟩,⟨⟨Z976,Z3887,Z976,Z976⟩,(R u1 Z1656 1),Z2369,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z1132,Z3988,Z1132,Z1132⟩,Z1833,(R Z2567 u58 58),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3325,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1190,Z4010,Z1190,Z1190⟩,Z1879,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3593,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨Z1436,Z4096,Z1436,Z1436⟩,Z2049,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z847,Z3789,Z847,Z847⟩,Z1564,Z2289,Z2845⟩,⟨⟨Z1019,Z3917,Z1019,Z1019⟩,Z1722,Z2416,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u57 Z1234 57),Z4044,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),Z2663⟩,⟨⟨(R Z628 u69 69),Z3644,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1478 u125 125),Z4114,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2126,Z2777⟩,⟨⟨Z896,Z3829,Z896,Z896⟩,Z1586,Z2329,Z2888⟩,⟨⟨Z1057,Z3935,Z1057,Z1057⟩,(R u43 Z1751 43),Z2474,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3470,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4061,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2686⟩,⟨⟨(R u70 Z676 70),Z3708,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1499,Z4139,Z1499,Z1499⟩,(R u43 Z2224 43),Z2800⟩,⟨⟨Z945,Z3866,Z945,Z945⟩,Z1634,Z2356,(R u57 Z2920 57)⟩,⟨⟨(R u70 Z1100 70),Z3970,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1800,(R u57 Z2505 57),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3524,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1402,Z4078,Z1402,Z1402⟩,(R u71 Z2000 71),Z2707⟩,⟨⟨(R Z786 u76 76),Z3749,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1523,Z4155,Z1523,Z1523⟩,Z2240,Z2820⟩,⟨⟨Z982,Z3899,Z982,Z982⟩,(R u65 Z1673 65),Z2380,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z1146 71),Z3992,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,(R Z2590 u113 113),(R u64 Z3277 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462924 ok2462924)
