import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2440934 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2072701) (lf 286739) (lf 286739)) (node (lf 101716705222793) (lf 126456722931776) (lf 101716705222793) (lf 101716705222793)) (lf 869299194305052832) (lf 121510733455565)) (node (node (lf 954862087519273109) (lf 3178789) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1450033) (lf 2064508) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 13134568226422340206628)) (node (node (lf 981871590655615122) (lf 3473751) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772715033) (lf 7449747535) (lf 128108474212521)) (node (node (lf 11476967587) (lf 128653061865496) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 1540278906820018198) (lf 62129856929895))) (node (node (node (lf 368669) (lf 8389402689) (lf 368669) (lf 368669)) (node (lf 129204227498147) (lf 117661971955796) (lf 129204227498147) (lf 129204227498147)) (lf 46734143692867) (lf 9298167940976408625308)) (node (node (lf 118208171548823) (lf 3391797) (lf 118208171548823) (lf 118208171548823)) (lf 1080969475564863656) (lf 119311039013001) (lf 13208364209916567371846)) (node (node (lf 12684894365) (lf 3539301) (lf 12684894365) (lf 12684894365)) (lf 106115288719529) (lf 16040845519) (lf 109412288176133265261609034)) (node (node (lf 99517413499043) (lf 131952670539816) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 136904298930389) (lf 1080995317645164718))) (node (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 1753174) (lf 4094042157) (lf 4094042157)) (lf 117111747322053) (lf 1004422578034032798)) (node (node (lf 88520954929301) (lf 3277119) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 120410282221763) (lf 57731273498665)) (node (node (lf 10805829783) (lf 3391859) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433594008) (lf 5839167571) (lf 59930565189677)) (node (node (lf 30239724216359) (lf 1474612) (lf 30239724216359) (lf 30239724216359)) (lf 11732417495893935505438) (lf 104576584825608357357961242) (lf 1085498367919587504))) (node (node (node (lf 46732801155093) (lf 3260687) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (lf 12027664488512367419458) (lf 1013431976446263456)) (node (node (lf 50031738724379) (lf 3457353) (lf 50031738724379) (lf 50031738724379)) (lf 11437233557518980268054) (lf 6241755205) (lf 66527500509225)) (node (node (lf 123708011454623) (lf 3416479) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637210) (lf 1531270608053633044) (lf 139104127639757)) (node (node (lf 1035923583082487970) (lf 116560715481146) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 35738356260897) (lf 68725718605909) (lf 1892535)))) (node (node (node (node (lf 1597587) (lf 14020088513050138345532) (lf 1597587) (lf 1597587)) (node (lf 8560118005452542083208) (lf 1572928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 139103053766813)) (node (node (lf 30238650343447) (lf 3309863) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783085) (lf 12101532530700077023240) (lf 130307766132933)) (node (node (lf 2214830101) (lf 3391835) (lf 2214830101) (lf 2214830101)) (lf 35737953542169) (lf 6375989319) (lf 136904835670185)) (node (node (lf 29139809902627) (lf 1245208) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 14564384919) (lf 61030076833839))) (node (node (node (lf 1679517) (lf 7584096321) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 126458065109076) (lf 129205167055019) (lf 129205167055019)) (lf 55531042021443) (lf 52232909938767)) (node (node (lf 963870386017198226) (lf 3522869) (lf 963870386017198226) (lf 963870386017198226)) (lf 3557187603) (lf 8560262138234951729288) (lf 16040927463)) (node (node (lf 14832607389) (lf 3457383) (lf 14832607389) (lf 14832607389)) (lf 136901614297241) (lf 12396716473473078771788) (lf 130307900137643)) (node (node (lf 125905692598437) (lf 100067638165556) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 136903762026649) (lf 62129856946225))) (node (node (node (lf 82814444134824463330082835) (lf 3178761) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 128657491050586) (lf 11611234469) (lf 11611234469)) (lf 954875284611965122) (lf 123710025212065)) (node (node (lf 101715631349909) (lf 3547567) (lf 101715631349909) (lf 101715631349909)) (lf 103915996881045) (lf 129206509461699) (lf 66527500755017)) (node (node (lf 12819095707) (lf 3539315) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 6107619411) (lf 62129722662957)) (node (node (lf 56628540203047) (lf 116560447045686) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 121510733373595) (lf 1085497268139327664))) (node (node (node (lf 117108257235091) (lf 3227925) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 131956831289446) (lf 7449600047) (lf 7449600047)) (lf 127007083520195) (lf 6778806339)) (node (node (lf 10404368998033204142098) (lf 3178833) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819292327) (lf 13758980293) (lf 128108608659625)) (node (node (lf 123708011454617) (lf 3383707) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 121510330671253) (lf 132507057823917)) (node (node (lf 1384489) (lf 125356808634426) (lf 1384489) (lf 1384489)) (lf 106115691421881) (lf 53332555767885) (lf 206716307046456)))) (node (node (node (node (lf 40134926082057) (lf 16980345020) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 123158724870216) (lf 58827831877675) (lf 58827831877675)) (lf 5033746499) (lf 139103322218701)) (node (node (lf 47832446984211) (lf 3522857) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607919) (lf 128106595147973) (lf 129757943210180)) (node (node (lf 6241361941) (lf 3318163) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 14027448519) (lf 9150634525732254580904)) (node (node (lf 29140078370853) (lf 105564391079976) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 119311441764505) (lf 132507192090831))) (node (node (node (lf 148439304618014) (lf 3219847) (lf 148439304618014) (lf 148439304618014)) (node (lf 1053944579064430763) (lf 1736788) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042086981) (lf 123710025195727)) (node (node (lf 13745439023113) (lf 3473719) (lf 13745439023113) (lf 13745439023113)) (lf 3959840803) (lf 58829979623499) (lf 128108608413863)) (node (node (lf 4228128799) (lf 3391851) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 132506252353743) (lf 1071986469458493610)) (node (node (lf 1026915284316102818) (lf 116560312827956) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808193998979228) (lf 136903761928345) (lf 132507192074449))) (node (node (node (lf 84672462880915) (lf 3195149) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 126458870415456) (lf 12685025453) (lf 12685025453)) (lf 1026937276964864197) (lf 123709890961617)) (node (node (lf 101715631349897) (lf 3178821) (lf 101715631349897) (lf 101715631349897)) (lf 103366241058964) (lf 1053955576194228418) (lf 62129454227529)) (node (node (lf 14966841503) (lf 3449251) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550600218) (lf 6107586579) (lf 110016824881924623630434348)) (node (node (lf 100616656707747) (lf 126456051843126) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309471) (lf 122060556427418) (lf 811091))) (node (node (node (lf 99516339658901) (lf 3408153) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 131957099724906) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 6913024035)) (node (node (lf 102814874558611) (lf 3391829) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 14832771277) (lf 136904835915977)) (node (node (lf 2885984291) (lf 102264782405656) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 118761551593620) (lf 139104127590573)) (node (node (lf 89464347826477860678582308) (lf 138550948364346) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691323553) (lf 68725718556749) (lf 136904835801273)))) (node (node (node (node (lf 110512261243017) (lf 8389599329) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218878664867) (lf 131954818023496) (lf 96218878664867) (lf 96218878664867)) (lf 13624713411) (lf 9298167940976811344076)) (node (node (lf 87421443301523) (lf 3178801) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 128107132035269) (lf 129757741613220)) (node (node (lf 10537361557) (lf 3391845) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 14966972619) (lf 67627415085163)) (node (node (lf 10773132750418941878306) (lf 119858042454056) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557138605) (lf 136903762043081) (lf 131407411994831))) (node (node (node (lf 13825851550) (lf 3326211) (lf 13825851550) (lf 13825851550)) (node (lf 3020251173) (lf 126458199326806) (lf 3020251173) (lf 3020251173)) (lf 125907571876035) (lf 122610245099727)) (node (node (lf 10330428900450345598996) (lf 3391803) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 29140480991253) (lf 12175328519692063703115) (lf 1908841)) (node (node (lf 4228112407) (lf 3309935) (lf 4228112407) (lf 4228112407)) (lf 136902151184553) (lf 132506252353737) (lf 62129722712165)) (node (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (lf 35738356211759) (lf 9150593986187843141784) (lf 132507057856689))) (node (node (node (lf 29139004465171) (lf 3326221) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906349229) (lf 1835104) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 1013431976714764496)) (node (node (lf 7969822186296669536392) (lf 3227975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 30239992635415) (lf 6241755211) (lf 57731139051561)) (node (node (lf 10625756950164884652056) (lf 3187075) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105016045559963) (lf 46734814781461) (lf 132507057873069)) (node (node (lf 100617059360931) (lf 138550679928886) (lf 100617059360931) (lf 100617059360931)) (lf 864796144030826654) (lf 1810525) (lf 2040039))) (node (node (node (lf 810733705035423890) (lf 3277083) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226791) (lf 138554572243056) (lf 12819226791) (lf 12819226791)) (lf 1035945575462789314) (lf 59930162520133)) (node (node (lf 120407194820755) (lf 3539285) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136309) (lf 15906611405) (lf 132506789388489)) (node (node (lf 3422904355) (lf 117657945423896) (lf 3422904355) (lf 3422904355)) (lf 35738221977645) (lf 52232641470535) (lf 9298240007368015970476)) (node (node (lf 97318121824421) (lf 117660629778496) (lf 97318121824421) (lf 97318121824421)) (lf 106115288670369) (lf 123709890978005) (lf 8389615675))))) (node (node (node (node (node (lf 548899) (lf 8389501021) (lf 548899) (lf 548899)) (node (lf 6789194545579406164104) (lf 131954281152576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194036617376) (lf 139103053766869)) (node (node (lf 1237015) (lf 3195173) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 57729259986953) (lf 13134550210374361710628)) (node (node (lf 1286173) (lf 3490135) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 5302214727) (lf 136905372803273)) (node (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (lf 95507501207548606221221916) (lf 1540282755446259734) (lf 62129856897103))) (node (node (node (lf 630829) (lf 8121098337) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 119860995244116) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 1826911)) (node (node (lf 118209782161559) (lf 3424565) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 8560262142083443769540) (lf 13208364209916567371814)) (node (node (lf 14832378013) (lf 3359079) (lf 14832378013) (lf 14832378013)) (lf 106115288719513) (lf 8781650092566125297862) (lf 109412288176133265261609002)) (node (node (lf 125905692565667) (lf 136350717116456) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 123709622493337) (lf 1076488969238724782))) (node (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 123159932829786) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 1843297)) (node (node (lf 101715094462613) (lf 3309887) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608667668) (lf 129206375243971) (lf 66528037642343)) (node (node (lf 12819112095) (lf 3424627) (lf 12819112095) (lf 12819112095)) (lf 9150418326558640242840) (lf 6107603027) (lf 68726792478797)) (node (node (lf 56628003282983) (lf 102266795671606) (lf 56628003282983) (lf 56628003282983)) (lf 11732417495893667069982) (lf 104576584816600607743361050) (lf 8892402629997261095088))) (node (node (node (lf 46732801187861) (lf 3293455) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 138553766936676) (lf 4228243499) (lf 4228243499)) (lf 12027736546106405347394) (lf 1013430876934635680)) (node (node (lf 50031738740763) (lf 3490121) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835849238) (lf 7315497029) (lf 132506789404901)) (node (node (lf 106113677893785) (lf 3441021) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 1531274456545656852) (lf 139104127639725)) (node (node (lf 1035927981128999074) (lf 117660227125306) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 4362592317) (lf 51133398294557) (lf 1761463)))) (node (node (node (node (lf 1597603) (lf 139104127525053) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123400) (lf 116561655005256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 123709890928845)) (node (node (lf 47830836387863) (lf 3375401) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849709) (lf 12101532530700077006856) (lf 130307766132901)) (node (node (lf 4093911069) (lf 3490139) (lf 4093911069) (lf 4093911069)) (lf 66524816023605) (lf 7449731143) (lf 9150666052579048063176)) (node (node (lf 55528088969251) (lf 98967321215016) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 999917878962077846) (lf 13503521126143666798638))) (node (node (node (lf 1679533) (lf 3162371) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 131955623329876) (lf 129205167022243) (lf 129205167022243)) (lf 46734412161093) (lf 52232909938719)) (node (node (lf 963870386419859607) (lf 3359031) (lf 963870386419859607) (lf 963870386419859607)) (lf 3959873587) (lf 8560262142083443769480) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3506535) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703145) (lf 114912858317001) (lf 131407411765419)) (node (node (lf 125906229469349) (lf 102266661453876) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 136904298930377) (lf 132507192107241))) (node (node (node (lf 10134659219) (lf 3211529) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 138553095848026) (lf 12684992683) (lf 12684992683)) (lf 1026932878649893058) (lf 123710025179345)) (node (node (lf 119307817394325) (lf 3359043) (lf 119307817394325) (lf 119307817394325)) (lf 103366442524836) (lf 129207314800843) (lf 66527500754985)) (node (node (lf 14966579355) (lf 3252619) (lf 14966579355) (lf 14966579355)) (lf 94902964506261946789871642) (lf 5839151171) (lf 68726792429645)) (node (node (lf 10846928735012546469922) (lf 117659958689846) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 106115691372719) (lf 122610245001371) (lf 1007715))) (node (node (node (lf 99516339626131) (lf 3211543) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 136354877866086) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 6778806307)) (node (node (lf 87421711769747) (lf 3211601) (lf 87421711769747) (lf 87421711769747)) (lf 12819292311) (lf 14832738507) (lf 136905372803303)) (node (node (lf 864779649745649816) (lf 92369177608216) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738222026805) (lf 120960776315076) (lf 139104396091597)) (node (node (lf 22542605918217) (lf 126456320278586) (lf 22542605918217) (lf 22542605918217)) (lf 106115691421857) (lf 68725987057749) (lf 16712016089)))) (node (node (node (node (lf 145138219417609) (lf 139104060407996) (lf 145138219417609) (lf 145138219417609)) (node (lf 58827831894059) (lf 125357748158536) (lf 58827831894059) (lf 58827831894059)) (lf 6644392003) (lf 139103322218653)) (node (node (lf 47832447049751) (lf 3244331) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 128107132035271) (lf 129757943210148)) (node (node (lf 6241624093) (lf 3342687) (lf 6241624093) (lf 6241624093)) (lf 35737953443865) (lf 14966989007) (lf 9150666052579047833768)) (node (node (lf 55528357437477) (lf 109962437656616) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 123709622509769) (lf 132507192090799))) (node (node (node (lf 1433759) (lf 3227907) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 119861129461846) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11953940561512800755778) (lf 123710025195679)) (node (node (lf 31337759301653) (lf 3506487) (lf 31337759301653) (lf 31337759301653)) (lf 3959840787) (lf 50033081278531) (lf 131407143297191)) (node (node (lf 6375612447) (lf 3457387) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 123709085556937) (lf 129758144315562)) (node (node (lf 1026919682362613922) (lf 117659824472116) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1564735) (lf 8265118743802991411352) (lf 132507192074417))) (node (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 131956428636256) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 123709890961569)) (node (node (lf 6789122479188201341064) (lf 3342661) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 1053962173398221003) (lf 62129454227497)) (node (node (lf 8191210140627843104918) (lf 3473785) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178115550791936065562) (lf 1744981) (lf 132507057873125)) (node (node (lf 127004935774371) (lf 128655075131446) (lf 127004935774371) (lf 127004935774371)) (lf 864796144299327662) (lf 999920078253801626) (lf 811059))) (node (node (node (lf 117108525703317) (lf 3490073) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 138554169589866) (lf 11745452199) (lf 11745452199)) (lf 127008023044291) (lf 7181459523)) (node (node (lf 120407060603027) (lf 3424597) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558581) (lf 15906513101) (lf 136904835915945)) (node (node (lf 3422855203) (lf 105563317338136) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 120960574849172) (lf 9298240007368016167116)) (node (node (lf 89464347826474012186542088) (lf 1523770) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557171377) (lf 68725718556701) (lf 136904768684216)))) (node (node (node (node (lf 11275534473) (lf 8389599297) (lf 11275534473) (lf 11275534473)) (node (lf 102816082665643) (lf 136352864600136) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 8265136760400524181660)) (node (node (lf 100615582834835) (lf 3211569) (lf 100615582834835) (lf 100615582834835)) (lf 864788446912544936) (lf 128107668906181) (lf 1892455)) (node (node (lf 12684861595) (lf 3424613) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 16040714443) (lf 59930565173323)) (node (node (lf 10773348923201055662114) (lf 125355600674856) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557138589) (lf 119311441666201) (lf 131407411994799))) (node (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 128657222615126) (lf 4094009387) (lf 4094009387)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 10330428896601853558792) (lf 3522875) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608782372) (lf 113813212455107) (lf 62129454243941)) (node (node (lf 6375596055) (lf 3342703) (lf 6375596055) (lf 6375596055)) (lf 136902151184537) (lf 1008921229322191048) (lf 68727060930667)) (node (node (lf 25841275035683) (lf 128654940913716) (lf 25841275035683) (lf 25841275035683)) (lf 35738356211743) (lf 1794139) (lf 132507057660081))) (node (node (node (lf 46732801122323) (lf 3162383) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 126459138850916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576584) (lf 3342663) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638307581975) (lf 5436448837) (lf 66528037642313)) (node (node (lf 10625756967207516225564) (lf 3219847) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 103916399583387) (lf 51132995510293) (lf 139104127639781)) (node (node (lf 127005338427555) (lf 1490998) (lf 127005338427555) (lf 127005338427555)) (lf 860289795624386718) (lf 53332555817045) (lf 2040023))) (node (node (node (lf 954848893111279762) (lf 3440925) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452263) (lf 1966192) (lf 16040452263) (lf 16040452263)) (lf 1035945575865450695) (lf 59930430971941)) (node (node (lf 120409073901723) (lf 3359063) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558569) (lf 8707854109071898132676) (lf 132506789388457)) (node (node (lf 6644129827) (lf 119856968712216) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 47834326425623) (lf 9298226494919463764140)) (node (node (lf 128104447402149) (lf 119859653066816) (lf 128104447402149) (lf 128104447402149)) (lf 7121298999747529801888) (lf 123709890977997) (lf 8255266907))))) (node (node (node (node (node (lf 141841429446674) (lf 8389500989) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118009301034123428) (lf 136352327729216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869298094524989600) (lf 121510733455517)) (node (node (lf 30238247673875) (lf 3309861) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446953) (lf 12101532530700077023300) (lf 13134568224772871192612)) (node (node (lf 2214830107) (lf 3539287) (lf 2214830107) (lf 2214830107)) (lf 66524279136281) (lf 6375989323) (lf 136905372803241)) (node (node (lf 93469629776035) (lf 136349643374616) (lf 93469629776035) (lf 93469629776035)) (lf 95509714830349899919622172) (lf 12617996332616565440534) (lf 62129856897071))) (node (node (node (lf 147339658756124) (lf 8121098305) (lf 147339658756124) (lf 147339658756124)) (node (lf 102816082649251) (lf 123159530176596) (lf 102816082649251) (lf 102816082649251)) (lf 46734412128323) (lf 53332690034775)) (node (node (lf 819742003801809042) (lf 3473717) (lf 819742003801809042) (lf 819742003801809042)) (lf 3959857203) (lf 7969930299079227113608) (lf 13208337187768711561254)) (node (node (lf 12684861589) (lf 3408231) (lf 12684861589) (lf 12684861589)) (lf 136902151184567) (lf 1712209) (lf 109412288167125515646877738)) (node (node (lf 125906229436579) (lf 138549740404776) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 136903762026697) (lf 1974385))) (node (node (node (lf 3422740499) (lf 3547567) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 125358956118106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125908377215173) (lf 53332690051153)) (node (node (lf 119307280507029) (lf 3350935) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447573) (lf 129207314784459) (lf 62129454243913)) (node (node (lf 14966595743) (lf 3473779) (lf 14966595743) (lf 14966595743)) (lf 9150449853405433495704) (lf 5704933443) (lf 68726792478765)) (node (node (lf 56628540153895) (lf 105565330604086) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405495) (lf 122610379350219) (lf 1085498367919390896))) (node (node (node (lf 10182981046451145187346) (lf 3326223) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4228243495) (lf 1867876) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 6913040483)) (node (node (lf 50031738707987) (lf 3162443) (lf 50031738707987) (lf 50031738707987)) (lf 12416639127) (lf 7315628109) (lf 136904835916005)) (node (node (lf 123705863938201) (lf 3473789) (lf 123705863938201) (lf 123705863938201)) (lf 103366643761306) (lf 121510599237829) (lf 139104396091621)) (node (node (lf 1035927981531660455) (lf 119859250413626) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 35738356162593) (lf 68725718605901) (lf 136354878636214)))) (node (node (node (node (lf 13020446866) (lf 16980476124) (lf 13020446866) (lf 13020446866)) (node (lf 8560118009301034107016) (lf 117661166649416) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570601027) (lf 139103322218709)) (node (node (lf 47832447000599) (lf 3408169) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783081) (lf 114912455614661) (lf 128108474179749)) (node (node (lf 6241394717) (lf 3277149) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 7449862223) (lf 9150666052579048063144)) (node (node (lf 29140078338083) (lf 100066832859176) (lf 29140078338083) (lf 29140078338083)) (lf 139101174472891) (lf 123709622509781) (lf 13503521126143398363182))) (node (node (node (lf 13691617436) (lf 3187075) (lf 13691617436) (lf 13691617436)) (node (lf 837765199746654370) (lf 136353669906516) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505183301) (lf 12913153249393756454942)) (node (node (lf 963870386419851410) (lf 3408183) (lf 963870386419851410) (lf 963870386419851410)) (lf 3691405347) (lf 8560262142083443753096) (lf 15638257863)) (node (node (lf 1302559) (lf 3539303) (lf 1302559) (lf 1302559)) (lf 106115288703129) (lf 123709085573321) (lf 130857723322570)) (node (node (lf 125906229502117) (lf 105565196386356) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 123709622395033) (lf 132507192107217))) (node (node (node (lf 10403094675) (lf 3227913) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 1785946) (lf 15906218155) (lf 15906218155)) (lf 1026937276696404162) (lf 123710025179297)) (node (node (lf 101715094446217) (lf 3457347) (lf 101715094446217) (lf 101715094446217)) (lf 103366442524820) (lf 129207314768067) (lf 57731273269289)) (node (node (lf 12819095703) (lf 3375481) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550665770) (lf 5839151123) (lf 68726792429613)) (node (node (lf 10847144907794660253730) (lf 119858981978166) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115691372703) (lf 122060556427466) (lf 1007699))) (node (node (node (lf 117108525670547) (lf 3277079) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 7181492323)) (node (node (lf 102815008792731) (lf 3342673) (lf 102815008792731) (lf 102815008792731)) (lf 12282290327) (lf 15906480331) (lf 132506789404873)) (node (node (lf 1008894837821505688) (lf 98966247473176) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723839311931) (lf 990910679573102740) (lf 139104396091565)) (node (node (lf 31338833174537) (lf 128655343566906) (lf 31338833174537) (lf 31338833174537)) (lf 106115691389105) (lf 53332555767837) (lf 16712016057)))) (node (node (node (node (lf 145140366901257) (lf 139104060407996) (lf 145140366901257) (lf 145140366901257)) (node (lf 58827831861283) (lf 126457259802696) (lf 58827831861283) (lf 58827831861283)) (lf 97322144410151951708749891) (lf 139103053717709)) (node (node (lf 10256632915856673923090) (lf 3309867) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 132503030833321) (lf 119310502125705) (lf 1062977070777794724)) (node (node (lf 85837127663781805736280084) (lf 3514795) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023593) (lf 16040730831) (lf 9150666052578913616040)) (node (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 136904298930391) (lf 132507192058063))) (node (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 123159664394326) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 112713432342723) (lf 123710025162959)) (node (node (lf 31337759301641) (lf 3522871) (lf 31337759301641) (lf 31337759301641)) (lf 1482805) (lf 58829979639883) (lf 15503777959)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 132505178579145) (lf 130857655943338)) (node (node (lf 1026919682631049378) (lf 119858847760436) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356244535) (lf 9150593986187843240088) (lf 132507191877809))) (node (node (node (lf 29138736029715) (lf 3260685) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 136354475212896) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 123709890896033)) (node (node (lf 7969714099905612644488) (lf 3162439) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 1679437) (lf 66527500738633)) (node (node (lf 1318945) (lf 3506553) (lf 1318945) (lf 1318945)) (lf 94905178124557991190806554) (lf 51132995625029) (lf 139104396091627)) (node (node (lf 100617059377319) (lf 131953610063926) (lf 100617059377319) (lf 100617059377319)) (lf 864796144299327646) (lf 120960977551514) (lf 679987))) (node (node (node (lf 117110136316053) (lf 3522841) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 1917034) (lf 12819226795) (lf 12819226795)) (lf 963883583378350274) (lf 7181459491)) (node (node (lf 120409073885339) (lf 3473749) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 14832738501) (lf 128108608430249)) (node (node (lf 6644080675) (lf 109961363914776) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 990910679573102740) (lf 9298240007368016167084)) (node (node (lf 89464347826477860678582280) (lf 109964048269376) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557171361) (lf 105180088500219139439820828) (lf 8389615723)))) (node (node (node (node (lf 13423018121) (lf 8389533793) (lf 13423018121) (lf 13423018121)) (node (lf 129204361732267) (lf 138551887888456) (lf 129204361732267) (lf 129204361732267)) (lf 111063963566275) (lf 9298167940976811344028)) (node (node (lf 118207768879251) (lf 3244337) (lf 118207768879251) (lf 118207768879251)) (lf 1080961229026328744) (lf 128106595131529) (lf 57731273252903)) (node (node (lf 14832345243) (lf 3457381) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 14966972615) (lf 59930565173291)) (node (node (lf 99517145063587) (lf 126455112319016) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 136903762043033) (lf 1080995317913796814))) (node (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 131955757547606) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 1008928926708908190)) (node (node (lf 10330428900450345598984) (lf 3178813) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608782356) (lf 120410416455883) (lf 66527500755045)) (node (node (lf 6375858207) (lf 3482023) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 1080978823360118984) (lf 68726792478821)) (node (node (lf 30239321546787) (lf 136351522422836) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148527) (lf 51133398278171) (lf 132506789224625))) (node (node (node (lf 29139004497941) (lf 3211535) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 128658162139236) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 1013431976714764448)) (node (node (lf 7969822190145161560200) (lf 3375433) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579666835947558) (lf 6241787981) (lf 66528037642281)) (node (node (lf 106113677910169) (lf 3375485) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 1531274456545771588) (lf 130307900350669)) (node (node (lf 127005875298467) (lf 105565599039546) (lf 127005875298467) (lf 127005875298467)) (lf 1581121) (lf 68725987057755) (lf 2039991))) (node (node (node (lf 954862087250813074) (lf 3178785) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16040583343) (lf 138555109113976) (lf 16040583343) (lf 16040583343)) (lf 1035945575865442498) (lf 57731139018789)) (node (node (lf 120409073868947) (lf 3408215) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558553) (lf 1695823) (lf 136904835899593)) (node (node (lf 87650737709102135901454371) (lf 125354526933016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311925) (lf 1540282755446358086) (lf 9298240007367613317292)) (node (node (lf 128104984289445) (lf 123158187999296) (lf 128104984289445) (lf 128104984289445)) (lf 869299194305118384) (lf 139103322218715) (lf 8255266875))))) (node (node (node (node (node (lf 1335443) (lf 8389369917) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 138551351017536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 139103053766861)) (node (node (lf 47830433718291) (lf 3227943) (lf 47830433718291) (lf 47830433718291)) (lf 11216124835161333678124) (lf 12101532526851584983048) (lf 13134568226422339960868)) (node (node (lf 1946378261) (lf 3359067) (lf 1946378261) (lf 1946378261)) (lf 35737953542185) (lf 7449731147) (lf 132506789159081)) (node (node (lf 1351717) (lf 138548666662936) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 14967054551) (lf 61030076833871))) (node (node (node (lf 1417373) (lf 8120967233) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 125358553464916) (lf 129204361715875) (lf 129204361715875)) (lf 55530505150531) (lf 53332690001999)) (node (node (lf 963857191877664914) (lf 3506485) (lf 963857191877664914) (lf 963857191877664914)) (lf 3557187619) (lf 8560226109437932765320) (lf 13208364209916567142438)) (node (node (lf 14832345237) (lf 3424615) (lf 14832345237) (lf 14832345237)) (lf 101717107875993) (lf 62128917192777) (lf 131407546245323)) (node (node (lf 99517413531813) (lf 1376296) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 119311307448473) (lf 62129856946257))) (node (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 126458467762266) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 123710025212113)) (node (node (lf 101715094462601) (lf 3408193) (lf 101715094462601) (lf 101715094462601)) (lf 101716973625493) (lf 120410416439491) (lf 62129454243881)) (node (node (lf 10671579287) (lf 3506547) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 5704933395) (lf 68727060930661)) (node (node (lf 56628540137507) (lf 109963377180726) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 122610379350171) (lf 1085498367650955440))) (node (node (node (lf 99516071190675) (lf 3490067) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 128658296356966) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 7181475939)) (node (node (lf 10404224882845128286226) (lf 3342667) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 14027432139) (lf 128108608659657)) (node (node (lf 123708011454621) (lf 3506557) (lf 123708011454621) (lf 123708011454621)) (lf 104466155389082) (lf 119311307415701) (lf 132507057823949)) (node (node (lf 1035927981531652258) (lf 123157785346106) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 96716463925156082222497824) (lf 68725718605853) (lf 2039929)))) (node (node (node (node (lf 1122313) (lf 16980476092) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 119860189937736) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 123709890928797)) (node (node (lf 47830836371475) (lf 3457321) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849705) (lf 119310502125765) (lf 130307497435301)) (node (node (lf 4093878293) (lf 3342685) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 14027448523) (lf 8855486620552901755048)) (node (node (lf 55528894275619) (lf 102265856147496) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 136903762043093) (lf 132507192090855))) (node (node (node (lf 385055) (lf 3195139) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 138552693194836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042054213) (lf 123710025195735)) (node (node (lf 1253401) (lf 3424567) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 1663051) (lf 15638257831)) (node (node (lf 2214846487) (lf 3359083) (lf 2214846487) (lf 2214846487)) (lf 136902151184565) (lf 132505178595529) (lf 130857723322538)) (node (node (lf 810742502202319010) (lf 109963242962996) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298010295745849426076) (lf 136904298930329) (lf 132507192107185))) (node (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 125359358771296) (lf 11879686309) (lf 11879686309)) (lf 1026937276964839618) (lf 123710025113761)) (node (node (lf 119309428007061) (lf 3490115) (lf 119309428007061) (lf 119309428007061)) (lf 101167217803412) (lf 981897982156300482) (lf 66528037642341)) (node (node (lf 14966579351) (lf 3408249) (lf 14966579351) (lf 14966579351)) (lf 94905178124558541550665754) (lf 6107586627) (lf 110016382146554406048989228)) (node (node (lf 96218610196643) (lf 125356540198966) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309487) (lf 999920078253801626) (lf 1007667))) (node (node (node (lf 117110136283283) (lf 3375385) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 1884262) (lf 12819243183) (lf 12819243183)) (lf 118211393151171) (lf 6913024067)) (node (node (lf 120407194837147) (lf 3375445) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 14027432133) (lf 132506789404841)) (node (node (lf 2617548835) (lf 100065759117336) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 120960776315028) (lf 139104127590605)) (node (node (lf 89462576903014139050622984) (lf 131953878499386) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691389089) (lf 68725987057693) (lf 16711884985)))) (node (node (node (node (lf 145140367032329) (lf 8389599345) (lf 145140367032329) (lf 145140367032329)) (node (lf 10994736874783114616866) (lf 128656283091016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 139103053717661)) (node (node (lf 10256777031044749778962) (lf 3506477) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132504104607917) (lf 119311039013061) (lf 127558718357668)) (node (node (lf 10805813403) (lf 3375461) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 13893198023) (lf 1925227)) (node (node (lf 55528894341157) (lf 117659019165736) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 123709622509721) (lf 132507192058031))) (node (node (node (lf 1695919) (lf 3293443) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (lf 117111478853827) (lf 123710025162911)) (node (node (lf 84626873552489231146975240) (lf 3359035) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 33538661834789) (lf 58829979607107) (lf 1071984270166769830)) (node (node (lf 6375596059) (lf 3285391) (lf 6375596059) (lf 6375596059)) (lf 106115288604825) (lf 132506252353741) (lf 1941613)) (node (node (lf 1026919682631073957) (lf 125356405981236) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356244511) (lf 9150562459341049888920) (lf 132507057856721))) (node (node (node (lf 46730922074131) (lf 3293453) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 138553498501216) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 123709622460577)) (node (node (lf 7969822190145161576596) (lf 3211591) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772698647) (lf 5167996997) (lf 66527500738601)) (node (node (lf 35736342732825) (lf 3539321) (lf 35736342732825) (lf 35736342732825)) (lf 105016045559979) (lf 51132995624981) (lf 132507057873101)) (node (node (lf 127005338443943) (lf 136351656640566) (lf 127005338443943) (lf 127005338443943)) (lf 864796144299262110) (lf 122060489179290) (lf 1666398938913718322))) (node (node (node (lf 117110136348821) (lf 3244315) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 136355548954736) (lf 16040452267) (lf 16040452267)) (lf 1035941177416278210) (lf 1876069)) (node (node (lf 102815008776339) (lf 3490133) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813337) (lf 15906480325) (lf 136905372803301)) (node (node (lf 3422871587) (lf 116558433779736) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 1761367) (lf 8855504637150434525356)) (node (node (lf 89464347826477860678565896) (lf 116561118134336) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115557105825) (lf 105181121531399715726917660) (lf 8389615707)))) (node (node (node (node (lf 13423149193) (lf 8389533761) (lf 13423149193) (lf 13423149193)) (node (lf 102815948431523) (lf 1638472) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 9298154428528259072156)) (node (node (lf 100615985504407) (lf 3375413) (lf 100615985504407) (lf 100615985504407)) (lf 1080969475564880040) (lf 128107668971721) (lf 56631493189671)) (node (node (lf 10805813397) (lf 3506533) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 16040714439) (lf 58830516477995)) (node (node (lf 125905424130211) (lf 128654135607336) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 123709622493385) (lf 1080995317913796782))) (node (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 138552827412566) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 1008928926440472734)) (node (node (lf 10330428900450345582600) (lf 3277117) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363446580124630417428) (lf 129206509478091) (lf 57731273498697)) (node (node (lf 10805829787) (lf 3359091) (lf 10805829787) (lf 10805829787)) (lf 7084382990303170461848) (lf 1080987069898670284) (lf 59930565189709)) (node (node (lf 56627600613411) (lf 138550545711156) (lf 56627600613411) (lf 56627600613411)) (lf 34638576148511) (lf 104576584825608357357961290) (lf 1085498367919587536))) (node (node (node (lf 46731190542357) (lf 3244303) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 1013431976714698912)) (node (node (lf 1269787) (lf 3408201) (lf 1269787) (lf 1269787)) (lf 11437260579666835947542) (lf 7315529805) (lf 62129453998121)) (node (node (lf 123705863954585) (lf 3391869) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637226) (lf 1531274456545771540) (lf 130307900350637)) (node (node (lf 819750800968704162) (lf 109963645616186) (lf 819750800968704162) (lf 819750800968704162)) (lf 35738356260913) (lf 51133398294605) (lf 1892567))) (node (node (node (lf 954862087519248530) (lf 3359011) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8781505959783715651750) (lf 2031736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665) (lf 13134568226422340206660)) (node (node (lf 837756402579759250) (lf 3424599) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023607) (lf 5436465223) (lf 136904835899561)) (node (node (lf 11208532131) (lf 126454038577176) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 1540282755446358038) (lf 1957999)) (node (node (lf 128105521160357) (lf 125357211287616) (lf 128105521160357) (lf 128105521160357)) (lf 869299194305118368) (lf 123709890977949) (lf 8255135803))))))
set_option maxRecDepth 524288 in
private def p2440934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22d2627c6650e8e2ef2626c33707f5312e22d8c498afa1a84623c92912013116229857c98870e4c4074c418dce2d6a58bc6f916b523de0d586e90d2d23c647b8b17057920f641e88f0987f1ce461b4c3d952a23ba61dc6f90f9130e61b4880e986f199c34042db85b61a9a42fc85f006130d622d858098671b8c3484c318efe1f12617c00901fa2faa616c7370d252b563eb81f315aa24fa615c77f0e6e1f125ecc66517b130a63d0872c984f01d406e4c258f02308e33686a098430a8c15d4bfb88a62fea60ec0531839307e03782d0983b107c2b84b79832a2b9a455cb791155306e37287a098331cdc33f4c178aba248c4774c1580c20afa609c1c50d452cae0e287d70d462cac4a048af92a222ba493c951124d30460ca82bb16222ba25dcc06117721fa2607c903181b24544594c0b91fa25844a04c098a82116c217857d155e15725bbcb7717ed301e0ca82c2980b0c5c6004c0391f62532600c6e10fd12ffe046857e97f32fe415e4bfd8a8215725fdc77f0d412fe647d889e97ef15042af483d907a2fd64a787e897e72b3c3404bf18d7a2a163eb8a850fd12fbe2fe881097db190432f4beb89a2175a5a7cb4f10112fa63ee83da97cf0aac16f4be588b61a925f1c31908092f86216867e97bf02345eec3b505bd2f6e17887e897b307143524bd78a8a151c54c4bd58cce1cfc218867e90df22ac4b4886e97a7199c39c86cf0cfd2f462c0848101752f3e0ab805d017120be4ad882e90a321440184bcd811a16025e5c2a305bd2f2602e82bc9677018459d4bc786160a941b582ba909f213c0124bc58c46197a5e1c541178301842af4bbf8daa2ef6217867e95432c7433f482d905a2a825ddc45b0af92ee64aa88430abd2ede03082bc976b10bc33f8bb3923a1572472c95911c90eae20c84e9089d0ea61d5802707512cc65d88b1f0ed62cc25d8c811101e185c5a84b578a6e2d5a58fc3a1163d2ebe27984ef0d212eb65d686110ede20325d6cb33101a203c3098b1e97572b442674ba989f200b4309877a974f13d42244ba589ea113a5d1c7db14812e7e5cd876f0ee22e7a5d0cb9b0eda1dac5cfcaad005a2e761d0881097372034407839f15592e661868011017d2e5e5ca8a150db226725cac6bf0d82264a556c60915592e4e28d850f0f8d2e4619b816901b52e3e2d68660971b0e741664b8b8c6a1962594c16916512d1e09184f9168d2e2614c83fc970f1f245c2c2710f7d2e0e0e7820891c324f44704b818e6e1a422bac4450ae92dfe589894e96fb09540164b7b9626158a5bcc969122d23fe4a888fe96ef2abc2be48fb92d223ea5bac28503ed2dce49189169183218449b88c096e31db41d1880e96df116c3504b6d8ad20b425b5c32b16812da61958b2890cb0e1c165483b806220ec4324b6786e60d3a5b2c41708ed2d8e1c9881296c303f41b34b5f871a2042448c76700592116422889096bb2c745744b5b888a1a425acc76b0f912d5e3b387c896ab1d944074b53878a0d825a8c76b168d20fe41f88a2969f20fc4794b4d8cca1a925a5c279007122f645e8384914325844504b498d921fa248cc96112312d1e3b6802c968b2a544454873922a21ca5a1c39d10212d0614c8402967f0e4c1b04b3d888e00b259dc5410ac1223e45281f3108321044474b398fae227c4b4893e966f0e341b04b35887615aa599c77100592cc630a880c92bf25844af4b2f952a227a596c9190d462cae41e8924960b2c140f94b2985321012593c39d06560b2a592c4cd0bad2c8e2fc85d0915321144544b2186720a641054b1f873e00b2421c84311ed2c762b0891d923a24f447a4b1b857e2c6647b8b17922a229a58ac8df162725844784b11957e2292587c4450c1a15aa586c1ab05952c2e491894c96132b3c3f44b0788b21a8245bc8e1127a254a443c94b110d211e42388b6960b223c4208b00960725343f44b0192a61fa257fc955090e2bf642188e295f71d6c4074af988be15f428686a091b3252c46c4af78eca203257ac5490c52117c2be4af38fd22b3656688a095e30e744074aef854a0dcc15d4aed85460bd40e282bf0d4a227c491c96912452bae27a802c95d310bc3414ae78cca1a02572c7fb0a861f5a568c4eb15a12b8e34b869309ee1da40164ae18d2e1a4c27b844895bf08ac39a4add8cce1ce43914adb8f1e1cd256cc6670e7a1c82497c969125d2b5e276824d00592b564b4888a95a71734568c4ed10192b3e48c8acd92c2253a565c09301222b1a564c8b1125324f44944ac7838e0724544ca8900092b16029855e95870d840a885d0958303f42e84abf9082247255ec08d05bd2aee3e68ab9885e157255bc1c505b92abe55788fa956b13e43964ab3951e203a558c83d11420af2557c84711dd2a5e0028197152d2ab6303802c95570e5c5474aa9872e0e540164aa78e5e1cd412c8aa589da00b242ec2790309214642e8831804a20c44284aa38f021a8a550c82b00092a7e2668732953b20944fe4a9b80c62a660028a97804a20ac4ac884e91d30014474895910552a564b488aa95271b3c3404a91849a0d7a547c7630ec200b2546c38706c12a2e23284c708392a26018882f12b62172543c85d006120fe41f8962950b24fc4b4894c950710643964a6180ea15c2361c6c314c229ac35d8a768d872a0c52d86c314bd2a0e35e86cf14d1) (ReplayFast.packedGroup 6 0x1d463a88025126935de0ca8c1c9aeb1b845094c1d923222843418c1d057d35ce3ef8a6e9ae319cc6b7c54f119d35b634b869104ae06ba6b5cbaf0a7535a61b78d6783220aea468c8d511a12eae3ad8bab1acb31c44064bab8ee2203c12a824b0d321cbc399843f0a362eaa6b1c2bd06d220526b0c561057e107c0c386969abf1d6c406880f0d2213d46aec1290c35356e03085db0abd35663ad8693101a203c12a8c709aaf19b46254d5586761fca6a9c6f70d2535463ec8a6e9a9f1f645004d4d81ca2a626a5ca751a8e28226a4c3b51411351e69f86170c2a35165478b1f101d234e46685c11a8a16fa002c433000a234a6a2c57d0afe350c09a88cf01ce0a9c41988769a87199433588da9a831ffc5264d3f901a20441d08a8e91b7140c231800511b534f633288ce9a7715242bf43159a760c54185898a9a77264418789ac9a7334e4181830f135134e64c582f9131924de1b589369a6f29645208625149934d615582dc9a67144c28e84aa9a6301dc1cd82cc9a5f02342c14d2d9a5a263418b896e9a5b0c14181896a9a570c5c00881f68bbb29642ee8a4c9a53299436b89a69a4f05140b64d258eea00b422386989a4709dc13d81849a4308ac665872e9a3f332c3964d1d806e146439a89110459346e3fc87f513d902ae0a780aa9a33147423e4d179a1a345653a873d14c9344e53a8a7b14de34463c087209a1f052c07f4d0d94ea297c5324a7198c21cf433f4a5f8cce19fa4b0c96114e21cf452f4bd994ca269c5378bd913b5342e29087a11a1300cc31f4d078ff227ca682c14f014d33fe3e687cf0afe317660782e0966f11042524969886e12924b0c73b0e8e29724adc9cf128226a24a8c571024e15aa4a5c29d04a62526123872e928f106421d8942927f001c49f4945805203fa2bdc57b05c1250e39689110ef9242e0c0890a92830654577493f80de24f616782cd04aa06c249bc2a5060e065415d4915899a1072488c72d049a1cd2485c249035d24260c98ae6920f0a8c67f49038d823172462c3c5166d00964628024800b23140024031922200c241bc911106d215649b8854907324dc41c4835926e20d2419c94b106521a64a58868909b252c426488392b6220a43dc95110f5233e4b08940919b258448448b992c222e2433c96910cd21664b4885882fb25a40be48c992d2241a45dc8c9117521d6464887490c324544304049922a0122465c9151215225e48a8902882b24f420a47d792921f5a43fc9470fad21ee4a187d690cf24fc3eb4863928a1f5a20ac8cd08292186467841490b3232c20a4245912e09120bec87f02f9045643d81148093219c024403190c600c242ac8610061009642c802490a7214c012483990aa0092002c839000920de41b8004906b20d4002483390660012681c4f900592b963338ae498231b646084b738cca2dca5dac6bf1769313e3628c4e97730c445dc4bcf86122f3a652c33d1949326619e8c9896f31b045bc4ad98fea2b6264fc249193d3406197886498f70cac63d4c5b89d2316a4acc19d034e08ba415c6650cde19c4002819b105625644404cff8fa60ab40cc868099fb006406d4cfb8996173267cc4cb0e6533de29584a499eb2d1c2024cf3871a2fba678c65f0cb205a42db4cef8eaa203a676c163080933ae29085130f8d33a63e085150f91339e26587990e593396265852299c7003c1054ce185ee2af2499c93d1265337e07a85d099bb13b42e94cdb80320372451c951114533660d48692926325844984cd7822e0ffa66ac75d0e5a13a43484cd3823a0d82668c14b06c1333e2a48a20999b14dc32f4b47901e2d1c4084ccb8eae1d640164cc984460d7a42dc85b0061331e25f872c998b09341174c8188b63202611c45b1845330e134826705b9330602e83810579044608882bc997f06041af4857804a244442b4cbd8a9215f265dc5dd144532e632b87c8996f1f0427987c6996b05142014cb3871a203c4088cb187fa0ffc12984f9195f048c0164cad82ce1002417c82f000932ae1b48ca980a60af2653c38d101d32963848ca38b621fca646c18719193286026811900fd327e0c081b4993b00640694c9b83060d7a64cc0190b62036a64bc08d12ed2306124835e8f0b071c33886a28f071e0c3c283c1806223041e04c9584560d7a649c4390d2132461c383fe991f060c0f34c8d8372080a645c7db1441322609f811702d9321e0b080fb02a5321608b8360990332043504c838a92288a640c7d10b0131fe29c87c698fb1d5c3964c7b8356219263cc4430d2122461b3835f02362a9a3bac76911211dce3b9802b0ee923564ac88d498ef00a4013877698eb180c4088c738ba2173412c83d582362b4401643d387aa00cc1e94c718c2e18540164c6f8c22184c0164c6d805200ac1d34c6b859e0b2c092807a98d313cc29d4bb58cca2ed2633c2fb05560ed416e494192821f5a632c19f0d2531460e28c510d412ae62a18ab898c70a9415189c295cb10bc572867f157e251262ec19518ba2de2630c6650cce299a62fc11b0ba9216e4ac885a98bb2c4415d4c5b883213425b9c6a116e619fa62cc12516a1302e3eb8c0b0af9315e018809510c224dc4364c55854a0aea629c55d123a1a0a628cac905b92c5635d842f090a2c542ae4c0d8d7619fa479c95111e5246e4a8891a91c7303447148b59192)) (q (ReplayFast.packedGroup 6 0x227c5328a9516660b741d08d489577269c7498a6f13b60714151880f0d220da453282bb0d822294420892903e63a5c5ec43298fda3a444d38e930fb229bc3ee89db038a0a8c15a87db14820bc4194880f101a329c3488369072a0e5c2ec8a09067e299415d8aad18de31c401680af0d8222944538d3714621354420884317fa30240f88bf708520a0c6d743299d22269c3ee89db05461f6453782f10e6e0ca41b4839712062ccc53243299d221fbc3f682b50fb229bc3ed8a410fba0bc44088abb1d3e28c4532895117623a8c5598a7b065229d2748c7d914de1f744ed87db14821fb43f782f106720cf47488a089577176439b854113b60a8c15a8a6f134e07147498e9f14ca19943608b79122e247c490892310ce210c4228bd9157607cc2298e949d3f1a5c599890b1d3304741b24e93830e065474f4e9185460ad44c4808d1d223a844f98ea510e222b416f83b31d2628c474c80b907c20af2752c9891d220ad458988a1057a0da440788110bb23a8c5e18a309d4715c46388de5049a0d92750c2a3076a0dac558c2df156222b274fc69714c93a6e3f789891d221f6c52087dd13b6023415182b50fb229bc3f682f115023a6c44f8e99152a28c417082df0ae225440e283b31bca269c19c8e9d14120ed44f94e9d86c20d9c12583b09d371f744ed82a30fda0bc415f82bd030e0df434b8a0914ca0ce40ca89a69d33150444f88a711f621cc2c080bb1d2f114c22d8e95801e12a450f4e938ae215ac6f28c711d1f0d841258366987f1f744ed87d914de0bc47478783187d3a4602980610ae228c23c1c2a30d7619945bc8903038a245c1be8923152a1a8c17082dd02721e0a747ce8f13820cbc5964e8f8fba276c15587d914de0bc41b98903187f269c19c8b2d903e2822194c7810d76199c19a833d065227044d389db187e07145964e8d86c20d9413a8cc49d1706ac3494e898cce38d461f4e8785be09941dd885a9d0b1a04741c7d305753a060a2816a9cff10bc2a18e7d9c6a19fa54bc18f152d39ee33582a7119d39e62c6856a9cef0dcc2f08b19857a2c642af4e75865a2192739c1470149099616f826505c139c62a584550b0139be02a82a9057939b62b7857102522cf2735c701003212a2734ca7514de2a8e3368aa28d171a2c34684fa9ccf188c32c4e6582d20372731c54910cd2e2e2988b8a9cc3107c2b54e5f888e30ca72ec5370cc5396e0b4832301b9396620086550f91395e14b84009cab150c2e04e53852e1f12728c62f1c4d2b3656682bc9c9f018405d4d7b82d20c8c6bd4e4d908621fa725c1690cb92ede1848bb69c93143c29e4e4784b20e9a722c491082e112a721c5f90add39063698c3e9c7f0da462a4e3d8836145c23a4e3b8cba198c289853c9c7319d44194c3f832a30fa71bcb190ac12eb65d68613173938ae69f86131c5538d655f88629c6706540f94b338ede2cca718c11f0cc538be21584849c5b18342b74e2b9a7e2acc714c39f18dd389e2fe8c729c4b18344084e2390b638864248014961f167c587425d83ee07cc12e82869c3f19b44674e1d8bfa18bc32e4e1b8bbe157270cc9371489385e35087d10af90986130826703e938560fa81f3047e0a1a709c671037e1a8a6f4cde90e5d384620c84e90895383e6f285729c1b0bd46d348dd91ba1212705c7e31481382654184489c0f19cc4194e0588aa37ea701c7e113b5025e01e809684bf097c0fa4dd18c0615ba0bdc17b1ba131162a08c449c0313a42ea4dff8d261a6437e84489bfb0c345db4dfb8a9615f246ec8fb11b937e62a0857c9bef0c345e48d69106137d62d28dca9be737942e84df18a2e13426f3cde70b9937be3a986909bdb1a646f5c90b0e6537a648586929bcf052c2ea4de58232013403c4111854a04421b8c75b102504461b881109bc7062415f4bc9854a0dc45e44de18e9a24226efc4e70a7532ee2f58cba9bbb1f6c69b4ddb93b61f7453f4131827204c405e4dd9827a189c543490d8cca1b0434145f58bea20e44864dd78b0615f402380949bab00f42a6857e9ba70a5c3e44dd18e3a085a6e7c4450d29373645388730175372e222856a9b9331546b48dc783122a62021c54d008615fa6e2c43f0ad5370e4508ca9995215ba6e0c54700b6157a6dfc92910c536f63328c109b77142c2be4d458c0620344088d4518e536e6408880f0ee22ab26dbc66b0cd220ba6dac5450a8e20ba6d9c183045936c644681f09b5f018c02d884f10a620b4426c84d037e00540f94dad95f61d6c37e880d0d2609545564dab8a8229026d4ca09076a276a6d3c7dd13b536964788bf69b47219c48b86809b432afc3404d9f8fc6276a6cec26104ce07c26cdc40f119d10962a284250ab9366621786869b2f08843974d958a8215fa6c9c2a506e2364603182bc9b1f05142004d8d802207d26c5c7531b0d3626008848a9b0f1b8c3494d83832a1a1a6a2c3a1163e2b4427b85d51b0615ca639c81118e6203263acd3f0c0e18246a24c5f8c062044406825918ea317c3ad876f005a046c09285d50ae6361628c8c5a98bf180c408880d04b231d462f8125005a2b442ea8d83809a343a62fc2590c0615bc2b985a509ee112c016841918bd36061878d69854a35a22acc2bf0fa215643414d7f831206445eb4b1b80c22c6c5e04d7d8a8a151c4164d7b8146035a6bcc5511065) (q (ReplayFast.packedGroup 6 0x141c52685491a9229946ac844514ea287c33687fb08b61b3446789250d4907be05b83290fb229bc3ee89db0fb629043f687ef05e207bc504808d083e0a8c1dc88a31462150403083bb0ac223bc47c8a9510ea0b7c1f080b891472994332841f0a0e29342a488a313e619ec407881117621cdc6388a7b0ec61aec53a8d0d0ff638d233dc395072e19ea451c3b51a820b7c34ec8b50fad19ee638802d09ee2032283cc5f0c0620444068395072e13dc01643b9811a107c15183b914623564222844714ea287c336845b0a0e15245268c5f155236e2283c58111fa228446787fb149a36e46558dd087730234151854100c20eec2b0836906d623bc407881113e62a54599811d05be0ecc1b041ef8fb629043ee89db011a02dc194841f05461f6453782f1067207bc4d38a1f038a0b844568b131a9229945cf8bad088a293452c8a31022b150c6ad40b78652107c3ee89db05461f6453787db14821fb43f782f1150202dc53281150e6e1a4c1dc8989011a141c19c81ef134e287c0e2844505c228c4456854100c22c4c2b045079312061c20f89db05460ad41788a09067e0df40cf81a907760aec518889f088a111c21f88fb143e00b4006845b179a01b42a4856f0a0b181452643b9816e29943f681150e6e1a4c0c38a810fba276c15182b50fb229bc178833d0676269c4858a09038a0df415d889f152a0b741d983b513e60d9c1af825515750456540811514f6141c1dc88ad016e29945408329083e1f744ed82a30fb229bc3ed8a410fde0bc44c4808d05c207144d3833914120df428283bb143e111451843b9816e29945408329083e1f744ed82a30fb629043f782f1162619ec4c483b9141207bc50f8445167628c21dcc37d07720eec518467b822a29ec540850786762cb208ac0b714ca2a04194841f0fba276c15182b50fb229bc3ed8a410fda1fbc1788115143e116c0f78a090a0a0cf44d381c50d9a141c492892b16260ee457e8897146215045fe84850afa17642f585250c4f188c32c8a588a0f1a9c352877f0cda29d43a98de88a0b0df422d82a3056a262404683bb14620ee445688fd05c2099416f85811ce234bc0e385490a9a20bc3118a4d1bb2296472185f91be50ee61be895f1142141465441ef8fb629043ec8a6f08b60ca420f87dd13b60a8c178833b067226244d3808d038a1b3400882e111c6121a08ac0b714ca0ca420f87dd13b60a8c3ec8a6f0fb6290417884451462150408a8a0906760ce44c489a7011a01840e282e1187a158208ac7db14820ca405b8a65088a28c42a084431502107c3ee89db05460ad43ec8a6f0fda1fbc178837d0776262419e89a7038a045402980630a0e061c48582bb114a227c1dc8841152a08dc14182e105ba00b40f7808307660ed400789f301aa045c1b345078d262b8c3a98a750fea19b443d8963101220842ec8a590a72059433143b98a82227c4538a9511f6210c17082dd01260ee42ae85d90be217ac4188a59150e14e422f86590c4615f227ec7530f7d04561788a410a8204521ddc54100c204564788560816f2a04194841f0fba276c15187d914de1f6c52087ed0fde0bc43328d4906720cf4504898906fa023405b83bb057a229444f8abf152a23ec170867b14f6045433f86bf0d3a287c28388af001e212474384fd0c4e161452c81578a7212aa08aca8105e21f743ec87db14820ca420f8d49067228244ed833d13120234151837d0fde29bc05b83bb057a227c54a82df076a27cc1d988a710e623ec4518197031e1d2c08a88af143e116c5e68bcf0a9a055a457c2f10fba1f643ed8a410652107c6a481e908fe005c283467b8e8e30fa2c2c41708f9141e3ee89db05e21f643ed8a410652107c6a4833914120cf44c4808d05460df46e682bc882b14e433143bb832e063c046837d0cca0a8c029806100ba0154518856f115e259c459892b0a0a099416f874b0cf60eec429883110662a1c2a5845d0d42141c286841512021612457c08d0cca225c0ab850512c6246c457867f05c20b7c34e83bb11ce189c52c8e43149a1fdc6d7c54910f5189e3138d2e91cf225c0468ac70a961602282c5d910121fdc4108a4d0bf229620abc8970cca1cf43a5802510a6213c47388330a9611742c288610a0a3a1c25c88ad0fee233a05bca41011a2a04504837d03d229bc332841f05460bc415d88a5113e229c4518abf152a23ec43986850d060b8413282df0e9a1d2c35f869d038e0ecc1da83bb13e6045400b80b71062213c543815700aa20b42a584150a0a16120abc2f1017502de02e8157016d04561be82b5109620c4081805d02ae3a7406f88030229352653786650cee276c15189a7038a0654360890d122e24844918a95108a2f6435182e103e6116c22f8cc30126023471143298fba276c15182b50fb229bc3f682f106522a0474d833d0676269c50481c51d260df415d88a5113e21044948a9505ba0ecc1da89f31a92299433289030d821cdc3a381f10d4629ec140877f0f81352634b8d6d0346242c1af83671577046c1d843298fba276c15187d914de1f6c52087ed0fde0bc474889a7038a3a4c19489f315761cdc6a488111b5e29944818b7906d6245c5048a9506760b8404689889b5f1dc457d8db90eca31c453a8a4d1a8229ec518866d0a86233c3638781124a1a8a6a4c737038a0a8c1b482bb1206) (ReplayFast.packedGroup 6 0x1864014861c91a7152446943e185f60f8273bc2a51ced3c763648c4a9aaf1e046ab4ebf89763c8a749c2a51d252fe617b8bf89cbf199c78e4d43860e3afa1bcc30706f1236e3b38e5e8823104446d44138826350a6b8c7fb1ae134762908d1c9a571b846954de18d823782612c6c518492ef63338bbc9bb30c846ec423d8b1a38b20bdc23d02f536ce1398db29e93145c7a44eeb83023baa739c04f1ce52c760278b1c9ef70aac1704f79800e06946354f7786fa30861798c209eeb2c4c5fe4f7380aa0afa7b8cc5b0b993dbe485835e911f00444478c149edb018417b82bc9ed701d47b4c331059d15ee2bd8bfe9ecf0a8c7b2ce9512593d8e17a81951b062c4462a4f61830206c27afc22b0e5d3d76003807e97cf0ed45f34f5b8662169c03a8cda9d0b24644508e849eb30a8c1704f57865a228a5a2c2e1168a07ca670c2a319c13d5600480789ea70ee42c284aa9ea319943514f4f836e06127a6c18705953d2e106820b02fe06d27a4c41b08ed3d1e3aa880c928f10fc4a34f458be210ac2ae4f439076244c3164dbb8a1a36ea5bac1a505a10c4e36f801106262dd27a0c07b05a13cfe26685cc9e7b0c341dd4d578d8a355a79dc0fd06c93ce639e86808103033c0404bbd8da22ef279bc0fd0ba93cd63118f3391f62eea798c2f512053cbe48c88fc9e5b233c4568abc9bc70a9c6f14f2b883e1a42794c0dd01b6012c0564f2780ea15ba792c4ab0b0a12b2791c75d087a1cb428f841c9e430c641664f1f85321f0278ec7390e4115ee3ea857a9e37002403d4f1984561cca42ec2cf0596049442e4f1785963c561c7839100593c4e16782cb0d261a5c09284f710bb096401647278e4e095c42e88909e2308a41af827d0e5d3c3e1b083670252092c0164e17924623ec70b4f0d86660cd400d4bbd8e722ef26bcc4f9025200b22a7c54f1af13c2e783861318de2d44784c395101d3c1e408880d072e2d4276fcedf151d3c1629c859f0cb12f863a58be09e070a643e44f018bf22aea77fca81126b206c504474f804a24d43a74efd80de01dc0804b2d965a174274bc2a31d2d3bee09280789df3126c5d34dfb881237ea3c1c2f50f0530fe61f8bf69def13dc2254ef5807a20b2779c11b01fd3bc611a825a9ddf18344064eed8e8e2b9a775c24904593ba62a18a849dcf0e7409188109dcb047c2004ee3824605b2770c11d02013b7e1d288109dbb049c76dc2cd05a20ccc0d84ed9824e0b3254bc43108522a5a76bc16b0cbd21863c786b689732be422e84b910c13b4629c86ed094d14262c085090afd242657389091da136760e18d9d0d453b56045857f026602e25e2c57f178a02e2769c1931da3062c54c4ecf831e0a9c15f4ecd86420bba765c08d01712dfe5bf85609d93018436c4ec78e0a1fca762c79b1b993b0e3e58680963b051c05348bf8f5a197a36cc6d9085e2c7445f457d88b61524312857c9d83022c3158d9485070a0c0c981f09d7f0dac152890280bb0e0402e82c29d7b17f44064ebb82c2100a45fc195117e1f4c5744eb9884619a43414eb78a621efa75ac5490c4a15fa759c5eb17f93ac62e685210e593abe18d82ce9d5b05dc0b782ba9d570abc2a388ce89ff13fc2944ea988422a625e2c15517893a9e1c982d09d4b176432c4ea38fea387a6b3c5430bc2157a1bcc3791acd371e2c885709b2309f41ec41918322371a1bdc37b1b213a860a080ac9d3f18945ff4bd180c215041dd82bd113e229c47d887317a123c603088f1178521be05d886f05c1356638187f2917f065436c8d5881cf00fc073467d90fe1f5c46788431152253c2b082bf0cfa1fa21c2c385107222fa74dc8b512ae1fa274bc665181539962d78e6487d30b3c1f482d09d2b22d41704e938a863a4a1c1c839117e0e0a744c6d31d113a4e0308e769d23219c4a64e87870e0d7a734c7810cda2caa724c271053938de2a1855e9c47136c26e8bfc9c13044c0878bf69be7150c5dc4de982d2197432f85ad1c9137660ea83cb05dd37460cb837905753736114872e8cf32c4c46786790ab936b60b484029abf0a641064c31850214946184d5b8cd219ac4164d59885e2ba415f87d11c6d3526334866b1531343622d80110d7201842a088a5113e229c47088fb108621cc2448bbb0abe2e6429286230bb2055432f4d0390fe225c5e64c2588b630925fcc54100c22fe45ff4cab8eaa1cb2654c42f032a314a61fcdc1032e063c61ec063186f10c42148a98979f15045ff8aaf17812cb628c85d495d7095c6814abb8b1a15ba4b3c197186d239e3af875d0059238e0e2866f05c2024441948af866a228e03a82cc8c8b00a4013877a88bf16041f2cc470d490f860e2808d08b61b340088bcd120224144208875116a07d405e83e505c50ee638184ac8653117422f8a8885bf0e8c1d2802c83df203c40683a3074a2baa05bc7d914de1f744ed87db14821fb43f782f105460ca420f80b703de262419e89a7038a0b7c51885411a9229941dc8a1f08860f8453a866d0c4e2ccc3b28a7b0d8e39a449288cf0ff629346dc87fd072e27ca313c80f101a1a4c0948b7c87c336b43ad8afb1abe2034349825518dd0ee6518841f08fe116c36683b90d4a1a9c336877f14ea33543ad8e0887731504492892b16262bf444b8bfd090a15f42ec85250c8a189a16fca6f13b6269c0e2841f0546)))) (q (q (ReplayFast.packedGroup 6 0x17541ae90a1036e2d8c851d09f1501428601b8eb2a13f207453d4eb3830a0ba40f2481d903a29623faceb314811abe3fa8a748d5700d484f868d0d562cb4222844706ba0d6407a8185005a1abc0ee908d04b60a4c38946aba13e1a3435586390a32428485185d4a1431754357835d03091aae84f868d21421aac37390a49d6729647598a30a14b1744851c7e506ba0ba40c246b19e32187429146aba1421a3400584490d6213a478c85d30c3a0d743558184a1431a3401b800b0fc617342e887df097a0d7422481850e02079284fc00b165a428425e85cb0a1e112c24d8659213e2cb2850c5cd0baa18c484fc359102622f284ec2cb05a20cc403d509b8d5e061284cc81f103a27f284bc5cd097a2aa440946b18d1a002c22484e909de174c291835d08f21ac40c248bd917a29e453e882314ad42562778448a12713642fa5091805a131468f508f8e5e1d5c6658fc59e2a3f12846c27907b1422e0a3804f0159422639c86671cf9421e22d8541090a2bf443f5085805200ac1d75083832a0c1c0f95081877a0efc543507f86222d2283ec1c30f121a8a83cc1690b2e0cb483c840516d20a4414b907b0cba19845c78537003e00b409380dca0f718dc31a8038a0f30cb42cb816920460e6429b8e5d0cc235e431b863500720a4420190490f8941de27784f50cc541d614690738796100a462c2990dde082a0b6caad073e18242fe88c5078a03ec1fe8401064605b2821c80d208620422bdc8fd115a15ea838cb2d18b61752837c6031b7220343ad8b3302360494836cb2d0baa316c2b94825904a205c5048b9f1501410e5a182df14121dac821506b926a29fa834cbfd0aba150c5195067886a129c273841ca0cb00b48119026a0c706747d2506186ee202282fc4f520452e3e29c8b8ea0b3167c82c505d8566219a461c1a705a50f0e01888c3078535360708d4c9b8f01d46e3505b8756129a82cc6e715d5415e19182eea0ab0a34101447388e60032829c6630c6a14f2828c53d0cc5413e40b8a7aa09b09bc3e2504b895e16fa824c52102a2411e13e8038a08b2824821c82514f541063e387bf04a60a6a81fc4cd1fb540f64fc8827146940ee4248016a073049c03d44ff890e13fc2455037803612aa81ac02d088e15aa819c24f053914462888474a063168c7ef856ea05f007c06d502d835a217434c4fcd8c663f32815c33702d2035a814c6bd05f21fa2717c5411815334e27c8cd30802048c548802c99a713e41298cd3005932be19c83fd07fe0a4c6574e239c4638ba813c071059940962f085c2a0470e6c1cc802ca04317442e680f5098a00b2664c39519913a063318e810cb1407e3fe87fb13c9404e5d89013101e203430a82dea03b092c118435186aa0d4415882b306ee0dd454c501b873a0b2c4078b4304ae13e43bb50198c1e332a80bc19d05954056408880d20271dac16f5011926e199459c500f80361292806c227007107760ee81d10e25402e1c58389005921462588850a0133c1c5d8839518e1401e22d8c0aa00b1e44801c79300714006800899b0d96296a800c6bd0dae26727ffca630dae2692770c36506be05247704ffd8d7a065c573824305753fee376879508da1ada7fcc6650d7a19fa7fbc6050c0200b27fac12111453ce63338f389fe709540da4ff185be203c7f7c25705a13fb60d58e8b0d2e13dc42e4feb92462a547e787d305c13fa632e866109e214f27f3c25502520eb27f2c25904ae0b4a7f1c071065a0b32668c11d1f1522f645e88171032294a45eca55103a29da052c04b014921160a88cd087bf0bd40e286c10cca065434189171242248c54a884511523d4435282dd05c236740f882bb057e142c09c824107be043c42d88bc9fc315bc2b9859f08953f7e305860f00593f7654087f714993f6e399872d04ee08b27ecc27504593f5e303860905be2aca76fcedf10193f5677f8a7c9fa71d9463c86269fa31c243f94aeb888a372c348869712a22baa7e7c1c50d9a1a92763c3391d8d132600584c9045d3f36262802d0bfe03bc2e84f8b828e3e2a7e5c1511f8d3f2636a842f09093f1e0a485d09f8b03d41b24fc38e0e3c8a7e0c30513513efe14c8cea833307140e381989f7b20dc442413782d21982073c5c30b7e04dc0734fbb8e0e1f227dcc66715093ede14b84049d230aac7484fb582a2197a7d9cb1f10293ec60a680509f5f1cdc29287be9ea73d4c100801a9f5b0cf466d4ddf8a1e377a7d5c09900193ea63e0824705353e9e327816719961f127d2c1d304113e8e28e8b4a9f43133426280f501fa00b4393800c9f3f10bc2a08665177623f47cec919162619fc401855c9f371c0c29c85ab1ab2196419d833900360ee4255841717493e662178f9788b61afc5b94f958a822ed27c9c9ab055626a25eec2f317b93e464f48195131d256e4ad898c9f1f0bcc183898c9f1b009c3104f8b809e03fa7c4c6bf0d76286265dc665197530363328c0c99771a8436086bb1341290e65d8a250bc2290a7c3c50f09ce14fa7c2c3ab0bae173408e84f50c4123762a086bb08b610bc29388dd17753e0e23e8f81895212ac277844e9eff065458d4f7d80320832791c01904153bb613d80388f071d1c3c14e698d8e39a273bc5431ced2fe61518bf894e31c5c53849678d763bb23cfc74112cd1e7608c802c8c3b1e7401b879e8c33) (ReplayFast.packedGroup 6 0x26aa87dc9451f96440c1ed827d1ee2442413790faa21b276c17c89c0a20744248808fcb0796440c885c6310071440e4a291091e0a440a5b9ca651502290450f8d1514de116c5b951099f9644141ed90af806e09f413790aea20f29944f98989134e0c344a051058fba42ca881ce110b9944061e987dd1fa943fe2b790fd94f241c287dd0f920e229e472150f98c961f127b8c0371ee1435e20b8474809f013c05350af94ae1f1284cd09914062084529509786620b3252bc49909de14ea4a2c9450756435c52b83ab046242bc84b86b1007142be03c894514ae43e41d5823121c2107c35c87030e0a1bac228801f007200ac2ea85cd0c7214840d887c505360fc41e28d01215e422c65080d3217143e61d58231212e43de85b8038a12f0eac2e64aa3838a2a8a52bc945075609f41e3826f079e17542e683591026438420f86b914ae425c7ea86f10e12434a84bc7030dda1c1c84b4a578d721f1452b8fd50fb2439e53a8a7b21c629045378a1f122e248c6124945875608c4873894521eb2e6c1eb4eb394f629644118a7e928b0eac1188eb3128a00e42e690f38c6242dc878c703214538be22d8e2ea1df0fac33150e7901a439a876c9f30ffa29d25e9ca6514ea29ec5e98a7ea1cf00cc1d585d5128a107c35c90e721d643363788709219943ae54090a9a09e29fa53cc04d2151295e31790a2940f29e4503882914ad346e68d89f10ffa29ca874c5411cd1439e137827d21c21f12872ca651462287c5378f9f1481438e68b8a80928b113422880091289438624c84ef08a1437627787c4a1ab00a401583ac83bb124420b844c80f301e47e5803903ba437486890d4a1bb1a3486e50d583ba01e47e5803920e20d6440983c704de09f400590d521b6432a86fca651382276c4d38a6f1412345415182f506fa240a86dc7030f8a13bc22550d583ba41c41ac881300f23f2c01c83c71fa9077603c8fcb007209d45a581dd0d1a06120eed0d103b9433686583cb21a5077601981dd000e433424d856f215241c2866c07918b6002c866844a92c3258486d8a6283bb01e400581dd21aa1a3486e803901f605442e78c5b098a08ac224872f0dce1be43d050dd84f243661128184a1ab077403c800b083e1ae422783ab089a00ac78c85cd02a200e45a58225078e0f3c86a90d90e121c0c8698b631e9d436e539873914f143660a88039078e3f5486bc5d506b2205286ac2250de21bd40c281b716c63f52869c9a7150229bc53a8a7b13b6345c0e2891712462a8a867c6af1501077603c90cf0d1a077462d90d1007205448688fc70071434613e82750e5d07760ee90d302a24342869c5cf01de434601c8b4b04ea0612867c00b089e0eac866c02903b9432e54090c99412207c53d50978f8a1c320eec1dd046305440a485ce83bb001c84b407980f20774118849b006a001c596856f2153046407f4231806a01e401b83db07ae077400390c90d1a111c7d987e1219618e428c86310a421cb48508b2d215203fc0138230a19733ec01a803707b61f840038b2d01fe1f743f18027046242a2864c03500f2002c003844b005203fc5964be5948229bc5f28a1ea15b126c2b74b67854a2d9a7b1c3731ec5077603c8037006a002c856868d03ba12f428785191bfe112424d86f907ae3ecc863c6591179431606c80db023e01fa861c66d0d454306515854114790776856868d00f200d4005800703ba37fc01480ff0ba618c440690a18dee428a0eec079215a00d401b83db07ae1a3485085cd0c62148439681dd08863ecc45e50bfa04642f618c82caa177278c2a089e083bb002c22481dd030a00ac11850a1806a01e4856800b000e1be48508448a15b01e401a83ab000e002c22790a18052425e07f85d49d670eac2ea4079806e01e4596835d212e1a3437d86e31d65425e84b8b2d06b2204c03c800b083e1ae485687030e0a1bac225802b09d23c642e68639214206dc45787dd2173287c4d38a75150229945208a6f13b6262422d8a71038a02341808feb122d42863758705006e4282856cb2d06b2204c85690b78c6242ca857c3ed0f8942b603c8b2d06b203d400585cd097a146c287844b0dda00b48578813215a3f52858cacf1a2d42be01b80350fc6394c1ec509780f2002c84b87030dee113284bc079001642c437c86fb0dc6112401584ef215e01e4858800b0df2112427486e30df61a3401b90970ba60d740c281e5078a3f568358fd4a16301e4005844f0756113401584ef0dda1c1c85850b594fa295c4138a06a1671aac54050b18b9a42be31c8521006e42ac856c3c50fc942ae14d87c4a153061417487e48d57296440c8a7e80f300dc3558b2d06ba1f6403c8de98d1a1bfc6304079965a0d6440980790d6318c4851429f8666405a03cc6ab0d621f645968359102603d41ae8347006e00d40058007083e173425e844b005a1f6c24d849d0e1215bc14f81a100f21f741ec90a71bd2427a853ca6314da26944ec89bf07bf0a8c1ef4783934e299453789c10f06276a14fc037006a096c14f83ed07e20f146808f2900f11ac6355803700161ac437e868d0dca1bfc22484e92141355e6ab8a40a14b29a422d8a189aaf287c53d8a751aae29ba850c5d506ba31863ee81e503091ac6355800b089e0eac226802b09de1244378870921421ac252ecc6114ba19b452d50a18c62)) (q (ReplayFast.packedGroup 6 0x2816739858a93fb42d44fe8a05104229524fec819103627f25f4c07917d22e92893d0d104461cbc399911f89961e8288bc14d00710dc65568315872a36e2118c07909ea08c4346831521a20dc488b86f7223b43c46ff4371801644741b84be9974e1be41e985fd21d512462e2872d0a421e821e9cba70df20f4a1ebc58b0fc90f4e8598b9f10510ea60a1866086e300242668370862b08c4346807909ea12440a88315087e43b41eb86f70dca1bfc3ed8be90c6217fc2fe8039005a09d4137825b07a60ea41e590e887a71f7481183d297d305445f4482994b229ec4148a08a1ff269c4e08dfd13110f5e118849102a201e487f911f0bfa18fc01b8b9f07ad447e87581512166446e3188647209a00e287fc23122361f8c87f511ba23e1242850c5ff00590c5603c8231062a17e430190a1222f01e4896831580f208c434684f50bb21ae45d38dff0e021be487585fd21fe1f8c18a50ff973e0f4a879ca2f0a8228fa248c07921e6124287ac2d105960c7403d4acd93e629bc4c489c1143e28c40308311159a41fa77cd0bf1fa933e60938cf8892301e42488ef921e3180c81ec5f921453f1e01a90fe9df301e42488603046217e437b90b2892308c4346807909ea176435c8ba71df237fc24887010df243ac2fe8609224e0c5268ed02305950fbe1f7866099f304a41684315973e107c0f78cf9062a29de52a8a771052281218ad03d062a339a67cca2b144a20a44fb4ce7907a2ff2672c2ab1cd1306e18e82ce87d3148401c4231846201e460d85c507d205446728ff70bf243c40a88cf91a3a18fa672cba50016446a60dc23100f213d47228c1b0936127424c8fc70bf218142b48ff7086e44cc6728ff719ce43d2672cce70fba3392673c035006644bc88b8d9699cb339413e83d70072339c265870d0bae0a4c1908f8b01b23224202913584961cca67cc22119f200e2672d0d119c944ce30185f90e0642ca897c14d225d3396672803886db0dcc1b689aca25f0524894c051001943c6118807921e205442e283e90fc60f6a878c23100f213d472290f109361f8c2c5814d21eb43441ed50f189ea114470886050aca43d2118c079046217e48788151225e2fa43ed912ea09b09f482650f180f208c430185f9225e43c48945131a0460b32897c079046244b6301912b8bf242ca894c079183713d47088c1b0895449e87a87e30b16316c0a690ff806e0f6a87ac58b1f16175a879c00908320dc2866c0350292316c2eb423180f20eac5d280090462433487985d697d318fc01b8be8a1e7054487a81510bfa00dc31f87e317360f4a866c07909ea1144870841f21fe054486690f30071433635c91210e064332891c2ab1cf94486137827d0f8a43aa88fc62f216543fe03c8fc787562e9460dc00906e3175c118c11d029203fa03cc0790462447c7e390d106e2306c21f8fcb224a43fc0064e319c6215ba88bc6a90f410dc61b88395072e0d5c01684e90e65306e1188fc721a2445c0a88c1b0dfa43da60dd11702a208c47e390d1222a1cb42908c1b21ed445e1188fc70d1a3cfc2e684c5222a37fc88b51019e2a0b427e3d1231f96447c7e3910121fe08c403c9121086e0032890ce1122411e0e3c18a7aa24b2b040065123a23e08c41d591218e660d742ea4c1b8dee306a88fc23121a201e47e3911d82a2446e68e80389f8f08c48688fc719f733ec01c4e01a22a380422450ad8b9a17447088a79215944068688230959b0a945664e0180563f6a1f4c27d0e5908c61f4823110260d641ca83971c0200b2457d0710d6303f4006423180f222bc34683e9220208c488d86f700721ac460f511b80f222bc34683e9220208c4887d0f7183d440601b827504de316c79b85d5001a0d6407a843d221d43fe01c85191e6d307e56091030b990fa6406823107d2307c3ee83db006e316c2e687db21fe18fa7b8c5a12141307e87588af07d2111c222843f220208c43468079083e1ae437d86e322360f6c13e826f001a3dc460f90b30c5e43e42b7806915fd307e8118c1e9ee308c47b883daa237440411883cb21ee01e488088af07d2111c2e6907118b6146c287910301e6431e729802c95ff29fc50f89a7138229bc520898908b641fc0088afe87d3346c8808231115e1a3486383db006e316c88d86f70dca1bfc3ed85d514f20fa48744c5185ea3142874c9f314ea28c453d89a7138229bc52089db054a43a288dc231218e0f6c01b8c5b04de09f488088af0d1a107c2e685d514f20fa48758d1b0d721be437190b30c5e1f14292911993e629d45188a1f138229bc52082a50cda421a863d101046222bc1e587dd21ee431a88bc6f921d5445627484190891431e2e68c5b09d21064287844909361be48635113a0460b42888ce4d17f944064069100a21f096c01650fb94ea287c53d8a4114de116c2a0866d0f023122118c03518b608c24a2c2a506d60d3a457c079128a3f2c87d907101fa0d6407a88132206173445783c7220a442c884c63f001a1484289843b005a394c85151058c7200e2457c94521f601e483880fd220617341ac881301ea0d747e5841f220a0f646c8803704de003421b843b005a096c8848fd50fb2432c35c8705036622bc85c51098c5e1f7c52b87db0f8a1c2a882c3cf22164412881c419001943ee40689451f9643ec85190eb21ff168487f4f919f22) (q (ReplayFast.packedGroup 6 0x1b9437b8d0b1b8621bc7b88d1d0add21be43785a1214521be3ee8eaf1d6214f42b7805322a2174485186630c5e05a45208a6f134e287c4e089db1312071400882f5011a21ba6e1cdc301f1347689f907118b600d453c4d0b9df2111c07c868d1a160cbc68e4d0b9df203e437286f71a1630a46f38f00985345647588c289a1703e434686f70dca1bf477c84471a16316c01a8f01a0e229e43f5856e9a17132c29e87eb0fb61fb42b78f27059601dc8a883ad1d0217441258d0b0e5d3be607c86fd0dca1bdc5d3915b1a361bf45d386ff0dca1bdc6e18ef90fb61f748744ef98dfa4454346832f227e0b3a6e1c6f72195319e3a38f6295ff296c4ce8a01126e26e21daca01076a2742503d099140d0f4e8b08a3e84630b44165833500f503e611880f915fe180c2fe83d295ff03e411890b321d617e437c8ba6843b071463340f9901a08c407c821d21d61b8c57f8dc30fca3c048594e0194fe29d453789a7143e276c520866d0606116c7004dc3846243ac37c91151b86400c8594e01a2da1fa26e1c23121d62bfc37187e4983727cc53a8a6f134e276c69282ab038a19b4700886295ff1f8c11890eb183642cc22386e30df61be4346841f0d723be453f89f31502269c4e0830f06e60a943f48aff129e168c6e147bd8f7a100a8a0c5a302d2188c32e50fd8b463c9a60dd0b3046243ac37c844909de445437186fb043a03e4346807918363cce4f98a7f14ea2a0453789a7143e34944e082a5061e3a8c4a78c009837306c53c85cf0c623f5418c803905221f147768d2300960bba6cbca6f1462287c5208d250ac23ccc4774c1b983616dc6cb4d89916e3622780d0fd1e01400e31785cc9b5336a44f94e0192522f924f3c9f113ce17ac4f0421d81f208720a3c14f028d36ae4a9898911c236220a3c1470b9d34966d58a30843b00d462d8de681f308c4700844721d61a3403c80f921663ac47ea90030e5e42d410e85d11a4a394c12582970c9e1002692c22d22820a4487c856e843b458c692821d007103e61188e01088e43ac85986330ba203e409f87b10cbd380611890eb0df24454700872d0e661e446f3900ca2fb0a4c200517b80e640c2758c4cb1d6145e610e91778512096a8bac9c122e70c2c5045151a2a229e28a5c5d10cbe045c8a5517186360b2a8add11508923804396873322b200a4003915b006a1e8254ec4cb0c621732529ca9d14a545be1a9834f04c6085a8a2c7f92289335e08d8cd6a2db254c4948fcea2d7116c7e75169938e2eec4e851678556302a8b2ca2914422eec5054ee5824a3b928b1c0f30019458651a85eb1441457e2a08bfe8097012c0064231a19a08c28aec32b059d456e07f900d0a42174a118c23121d5456639682770e65455e17c831112dd455610e800d039e06128a9c2f10805454601987a101f1453e10e872ea29b069c165514b8cbe04fc0b551498a8239f21aec35d20e23a842b750d58a36316a6cbc2cf05a243541fa8662846308c46cb90af1e8d365e6cb83712165365e7ea8d971bce384424d90b3228f058420a51438c6642ca6cbc2311b2e450a8a2c37306a5450e1189005046244f424d9143088242b4397856f227e132c85a9141043a43da85ad00d0e5d3e4e11087329b2f42d43838029005613a47c9911c81f303bc07c8d970059450e1d5872ca28300b4036c06d001944fe2e68ea10ba944f670887110f1e1cb27c9c5d51a1e001c7ed4d979b2e0032757cc631f253a860a58a788463433411841fb8fc21c4418d8eaf03f60bba118c6b9216608c424d84990e0e0dc420f8a7f21c6269c55f89531faa198c0b48989062e1fa2118cea1216618bc3188633083e1ae422584ef227a1bbc5b980390efe08c289ec6330e223f5487b8a558f2e2952750d11d21660dc489d493f81ba24fc75080d8960329fc4ed90e313122afc1828b00a277126c24c8658a23b384422584f50b99446e0ca89bea19b2034857c6031749295614887c486e317e45d2435d8b9a42b401a8c5a84630a3c3e240798d720ecc03c84f504620dc486683e914aa0d7434684390dee1b9437f87dd223a42bc1ec8d010fb6314662889c0a15f0f1c88d839521950d7603c913b0bf2180c851823106e2433403c913b0fba3fdc2b485f907d229540058705215e0f641c4835d0366442619782cc86bb01e489d8ff704620dc486687dd07d2295420c84170bf242bc1ec87db0c061814005800922120d7289dc231219a0fa452a841708320dc403c84f508a2438438186f1223a009c30e8f090c42432c1e38039225f18c4291511d955a00b42ff90a2a19b01e427a837117d24334346911c98a329bc50f8a7b13b6290453a89a70cda116c3c082a318a1433603c84f506e22fa4878844e97d31bdc381844a86e308c403c90cd06e22fa4875511b84ea09bc12d4be9a19a1a341188be907d2295420b841900f213d485985ff005a446c1aec5d706ba0d6412d87bd225d0fa620c873321a22a0c1ae85d702a20fa2866c079046244848665139973620a2866d0eb00f244b4866513784461cca866d0cd046201e4890cf091559433603c84f508a21bb41188be90832105c870849b219a3e1489085d6a26728c46738a40a25f096c82687b30a4600e2890cfd5078a04dc50287e4a19b43840a890b7224200e25f4c079225a2fa285ac6fb0e0e112a52ac1512199) (ReplayFast.packedGroup 6 0x2dca0dbd0eb21ee3f5414881b700f2281e805835e83ff28ec87b90eb1faa0a4403c843708761c44016900b140e07fc1fe4a3b8d1a10f40168a079faa43dc80585ca93a70df460848af8712172e10d917689d3457c4b9435b8a822eea0edc26b06bd076610d835e836f086c13b90dd0059051e6f38eb122b200e207cc0f903b620340a38ac10b9a349c2748be9214606dc89d8c1f18b638443ec821f006e37a20dbc0f909d22fa403c90cb001a0e2464a414781f2076c406835b1b0a379c79b862300f2107c35c800d0fb2051c86590a30c3a18c43178039044a0d7c80581b70b961c3c24d907707ee09fc0ec90d28b970a347b441b78d721bf42238d1c828f03e40ed841f028e20341ad8d851e6e00343ec8de70d721bdc381870517d200ac27781b70b960d1c11280390fba18e48538d17122e248c5378a1f1482116c5ec435b80f203e4503835b115d26064e98a3b17f226022e5cd23006e31821adc0f906b6324403c80f9028e13a42e583ab1c22402c24d856f024a3a72648c07901f2076c0a386fd06b6445427485cb06ce402c11187eb1d3a049473641db80f203e40ed8c91101a0d6c7ea84e92015324664a9125192a22be45786a8940f3c642e581dc915f172c1b0435b8baa0d6c39941db901a03e47a08d850baa03d46f38c9103b622bc503814700f2107c35c90b31faa18c43178039044a0a441af8389005a13bc3e2877f1dda3d3c3838b729e83281c07c911d0b9a44ec1d58f4121653da60e7827e940f20340ed868d115e324407c8079213236142ea8de7140e087c1af82511ed21f9487d909b8a2614843e24f69a00618e47b44a0781ea00b42778a07216542662e68d2718b6435410f850f06be09443e24f6994ae348a693c5cd0ba213a4664c0f5005922be45780f88d533cdc00641db83b6349c35486ed0dde44f2354c1db01f201e487586a910263324396839709d200b2225c6e321d5076e07c81471a4e324437686ef1c22112c8388f37005606dc00681db10260d6c84d41db9a4e03e464886ed223a38446f381470dde3cdc006844b005606dc85b81da9ec70bd4008808d16893d0633d881483b743340ed80389b87087c0c24d278dc6324640690ea96c729bc4d38a1f1482276c50483e11311230653d89a713b60a8c7344715a23626922c3d169139507761158366828f03e403c81dd028e13d42b48ff703f73c544609100828f051c3f581470fb6051c07c81dd16c607ec2c38f2700f215bc84c911d1c22428c03b8d27089600ac6f3863f006e148438287ed21b6324414d458783ba051c2d08e4300de01dc03c90fd01f207ec6e18e11089644746f384ef0c62003401c822506be0e1c74041fb8d1a111c3f68f16828f03e45b181dd1e82126c2b38f631c22112c88e8f37005613bc0a381fb001a379c2c385b90d5218fc01b89fd0e2a06747b44715a1561c524fec3871ead07ee38881fb033a00320fdc71122ba27f20a3c1dd1e82126c07c85671ec6447422584ef1c22379c5b1814721d618c401c8a551fa9051e03c81dd01f23d0424d85671ec6163487e8e111e6e051c0fd87e49ec71a3422391009e8303e45b190b303ba15bc03780771e4e03e45b180791ec63d0488786ed1c22112c88e8de709de0034318910300720a44740510f80f203e40ee8b631e8215bc7b1806f221e384438a911d1bce18c4006819d03a64332887c56f213301bc03b8dc29e8315bc7b1806f1e4e42647a08e110e22007488e8de70c6200340ce8039044a073c147835f058a080a7a0c56f00ee11047a050999ec601bc03b870b1b87110478a802d1b860d7a7b1c077088e3d0678a802d06be0d8410d821f01f6443a0eec0f900f2077427a8ba5174e3c541b080fd1ec5161e2c385cc98cf0b4406782ca940f18c469141dd81f201e46338f3716c64264227844d21c207740148f410e061bc48a8800d22b60e1c503515b86be060411851519e6e2d8c86c800d1e3218748978039044a0d7c1c390ca9e834264227802901f22d8c03c8c671e6e3f54006838706be3cdc0c08f40a20700e40ed82250d5209fa691c039219a348c13687c4a1f700e40ec90cca1b303ec31985cea13303e434690990dee34045b190caa1331a3407c8b632132361c87550cda1b200e284cc0f900f2319c5b190991e6e1a3437c844900523f547a0c3871cea3d0284cc0f916c601e46338f371ec61c4c63d8fd4a07b3c640064f718e5a45643d04f638d1a110c78a910106be0d843ce8dc3843e0032633c4e907563c54346835f06c2440407e879d043e440a07cc86f219a03e20a3c147014d03e607c8dc310de3d8c6334d09806e34227b1c7031c222fa427a87eb1e0344fc2b74c6798ce428a77cc7ed1a1609541664c6781f2370c2d08e4310de0dc463387031df1319e07c8dc30b42390c437837118ce3be6708913e98cf03e4437841f0d721c2477c87dd14ca27cc5408a7b134e270463389da9df3370c22080f90b42390c03c8077005a3be4197902307fa093c1654ef981f2370c2d08e4300ee21bc1b88f2709323a026e1c86f01f2113438190a301f221bc22686f10e060eac5d2841f0d721f7453289f3150229bc53d89db0cca1d1c68382ab2006349473e486f90de41bc43780f90dfa2e9c4064d1da1f628c2437c0f90dee3be481e886e9a171fb4167486f9df2111c07c86fd0dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x321b1c53107dd0d763f28699078a06b47b74315883a11bc0d9423584aa0d8a061c0790fb2030a0f1c32f127906ce01c80fb0bad030e07c8a53018644ac07c40c3818603e427a807908a21bb487540c3889601e60d9807906ba03e427a90d30bfa171203cc35d01860eac07c84f5089e078c0d985d70bfa1824556800900f208d407f813f062a1c3452a8b1f22f90c561ae80c3075603e427a844f03c606cc2eb80090c1208d407f8033006a17f4556831521c21e8c7298a54846b03e489081b383660d7407c84f5018611442278009093643841d581e31f0a175c2ff858e83670d7407c84f50186114411a870921a6113c87083ab1c8a078c03c8f850bae17fc07d802d226e18742918039219643340d94713834e427211ac0f909ea0d74061844f03c63e142ff83ab0bae0024228849b21c208d42c7c0ff027e198211ad0eb046a03e427a835d0186078c7c285ff005a176403c841f0d723f5480582970b1e0ff211ac0f909ea0d7406183ab03c63e14228849b21c239143f1858b0bae39cc09b8fd4818703e406185fd06ba08d427a90d30b89030e07c84f503c60d74061886f083210e411a90d3001201e42eb811d01fe00b43108035027e432c7f487f107fe094420143d78fd63fa218aca9f0496203a11ac0c310de002407c82350c1210640f185d701fe00cc01a85fd155a10e4005868d09ea29545d08b1f0e263dc41498ef0846b43ac061886f0832078c2eb800901f2047407f813f06ba13d40168439082e002c34680790d7208d45418a9f0f66092c2008fd4846b175c08e80ff006600d427a802d083e43b411a87a3062a3f5414b87c504b614948119118862b13d408e8621005a3e2c2c586511ca63f52061c0c30d1a0d740f180f909ea0f5c37f86fd1bfe445400487dd0bae04740169137104e0c5487250f79a4a2d8a872d0cf0fb629bc53a89c11a4a2302413cf1504610f5e06180f9104e030c87540cf8caa1002061c6f706ba078c07c84f50df244542248009082e175c08e802d01860c5487240c38d1a3c5488090f51e2e01ec06780c307ad43961ae80f909ea1be488a81e30bae0474310802d0df6176403c841f0d723f5414b900b21b60ff43f1858ea1bf26540e289c8a1b70a5c805840107fa05a41a14be98a6244ba52bc1a7059d0d7607c85f90b8a0d740f180f909ea1bdc5f480090e0638442fc86031fee181403c85d721b6437c07f80350066295c3d18e531c5d437e7178297201610041fe833b1911436e1ae86f70e0638440f185d701f213d45f485f90c063fdc03c8a83153e45643c887b3049600e409f84011c5d34263328b6e8b9719b435241e381f213d42e58d0903c61b94378845083c703e427a85cb1a12434c03c85c521b61144227870903c5436e2e580f909ea342486985c500f21a3437f81e31bfd171689c90a283c7002c2e285fd0bfe18c43248f4f219600b47b8861d03c5434e37b870308a134262e580f90c0617e486987db1a11434e37590a29a1303e42fc86031fee171403c8e2f2146342414b909b14ae18fc72981450f4644d42004f6994de269c53a8a0913b627cc5518ac90439343e805836283c70a243ee840103c6092c13f4a7793be264c50a89c7043a27d22e5c0f90b96294e2fe8b9b14a9209e2fe8b9f14ee294c41388231405171e2e38f0e8b9742cc875862f01f213d42ff802d0c923d3c1ae85d900f2107c35c828b1faa100c2c7c2f1036d0d7689680f8836f44cc53f40f981f2106440681b70b9908ce2d0865c836f172c2c780f90832051c0db80791ed200dc019823321a50a8603d893c84670d7420c80090466438415042339ed210640058009087210f411942a1a1b6432a119c0370a7a1bfc37290db0c3a1754687802704660a8413f87dd03c5436e86d85d4a1bb0cbc16550db9a1e3ac408b87f10cc53da67a790a286bb10fc3f5835c9e9f18c431980388b97163c7a790a283673da400581b30e1e10d42e550d38fb618fa7a7c0f90832175407a8de70b1e188c0a381b700f21ae4318862f0072432c7a790d30e121bcc68e50d582d22622869d0cb1ed2002c86681b30b9610d485b50cd870e0cbc84c50aba156297c4dd50b984a20d7a85bc7d90e1d42ae52f8d83133d42661af826b07f93da6346843d0b97402c2e5802c9e9f10ec503821b00593d0614884008b1f03e420c858f036e1c0c37b80091e8206dc3f581b701f210640a3858f0dee0d727a0c4510052343c2ea4eb199ae343a2c7c80d0b1d38be5408a59104228222c7c1b70dee163c37587030c461ae45188a81143e29945378f9f1745163e07c81b70832051c37587050e061bdc20f86b90fba38bc2d4858f217138be07c84190baa03d421d81b70fba051c37587050e061bdc03c841f0d721f6c7178a8121723c9c86f4e2f805a402c14b87ed07f937a68728a809a4f284c5138a371c5e296a648c2a3120506de07c84190b9a03e420c8009036e32442ea8de71de6204a648d0eb036e03e420c800900f217546f38d0f1de6045c8598c911fa9348e55f8a5e992318c42008c1f852200e20dbc80d036d2dce8228a7e94ab29fc51dca59104e28220ffc9b1032a26520dbc0f90832051c2ea80f51bce01e487590b31faa43dc14881b714aa13bc327900b080106de51d90b30c5e43dc8758fd50522107c35c81ff21c21f143bf81b7086a) (ReplayFast.packedGroup 6 0x461688d9182a3030a548c0518385320cac81183fca23714dc88d518186560e641fe517f8ac615740318bd6a2f30e3c8a650b5943642d401c503f801640fa85ac793216933ee0d3802b204645748bc8cfaa2fb004c245517782c219548b6d0050f8945a619b916182d210128afc4cd122145760b08b68a2b7048432f5151898a3c627d8cdc31f6200e28a1c4cd143633240d9513d9db200b27e2cfc50059440629b9100a2770b7c40851399e323254262900aa2672b3c03c5103a016440a896c18b03ed44ae3c98291078e3e9c20051259e2a440e1b0835f01ea440a88dc7570186440288cc4e50cfd443e3ac8e52993700b40b38c9aa207088c01651018eae13142fd84faa05b131427d49a38b3e268a03cc6b9083e306403c4f6184923d827c5c4310e9619fa779c5fd20293af60b48b8e9c030e3440a4dd7827e365e08b816a990314e42c9865895e717e47824a61878a0d7a489c467001923a6015902c8c5b14dc016408f811e29fc4128b9f14f618b452a48e380de15ca42ac6330ba118b63b28ebc811f023c87542e58c46365216dc5a714c108d604d800c81e7116c16d8c80811f08d473986b90df61be4047875313e6269c50f862d0d32061c0d681a51fb61314266802d001a03cc035805105ca020c53f8a6f13b61f9415581c5060602745a28011131118b654089f30df61d4c73989c1054a0dcc34c8a7f134e270418786b9030e2bcc15d42e585ca0b341cd8fd489b701dc7c543c3907623b426d43518276215212fc373054a0d3209ac67111c503e60e1825e811f1be437d801f0f4a08d435c8d1b01f242cc7ea864314de29fc4f98a8114ea269c50f866d1c020b5418c87e31482116c88087870f120f0c3168913131205a47998a311a4a23a4041813b026a023c0698bbb1816014c47e82b11b2e2c4c45c842108562fdc41683510be6084442748e988b619b461a845f11fa240444b81bf16263a8c47089551e8a0acc3f481ed090e122421088e90a51244e18b801101161fa44a6895511f621cc2c18855826602f2316ca1f148229bc22d86430b7620ec42a88ed122621b43168ef31312375c79988fd1202225c5188b1311c2255471187e90a52122449481ed17c93bce18b80110fd2254c47084db890e122426d85288787287c5208a6f08b60c6416a83dd07660f0c096813d0272160c4808897125225545f287e903720c5c1778989013605a420183ff05220a5c7799023007229ac25e85d4a203290422d866d1846249449589291626225c4a987e9062e26240b48f33146234947518c3518920ac4159808302764402700ca6f14ea19b450f89a714fe0f743d28e0113b641e418181c5131200443f48953129a21044948a9503e607d483e8fcf218634d411f850b077e223a880c0d300a602542b0886b084220ba799c5f921f939ce344807881f31be437d8235220239cc34480f89ce71ae411a86fb0df2440453f89a713820c3c7398bf514fe27044d3830f150227cc1b982a511420af402987e30ae63cca739ca81138227cc1b98a7f0d723f5485991011c0218bc801849b0ba23d24739858b0b1a2b32880d101216617e43f18f32a203176468d8eaf216617e45378a7f13e62a0453a89a7143e27044ed910d146219b41b98c01129e257c4508ea31d5620246c985450e86372211ac23521d543ee8058b52a1cb0e2454850db89da13e42e64235846a1d4c37d86f90ed21d9c3ba80f51faa402c86d8b5321c92cb65968038a1cb1ae4859862f1c01436e07a85d121a729ac85950a19616308a11ac23501861a644068aad04aa36e21e7c3d1079e00e20d7c1af04aa3dba82bc4cd083a1cb428f8f709f1b3c64115818509961cbc13d87a0846b08d48754f8b9fee15ca78ec467083939162e885cd01ea13040164dc381fa2b0474783610bae3fdc535812909d6188264dca6b06292a2e545800c893f0e2464d8dc2862b197c24f865c846b030c37d83151436332401c91431436332401c80fb046a1a640d681a50ba2175c26284cd005a3c3c722800c846b286c664803901f63c740ee82349e3b0f247ea42358d32242c11a81ae9de30cb48324e45829a049c0284dcd8a8230d269cca6b204133263c98dcc94d717ec8504a538b2e04da50dc4cb0f221cb218ac6f90df6030c35c83150c4629bc53a8a7f134e19b48598fd50c6218bc31980391c020f3c1488a1b1a4a17e42b585730b46193487c840104ee0e1c516cde506cd286e5378a1f1482116c5dd8f1d1202225c3bf88e1125225543e28be50fd214940f6848893af0f1482b49bd878e3d024d1c5f90ad50c5618a90b2930b15ac2b980750b7122660d68698911f216c44c82868b8b09547fb4315862a030c2fc8b23158217342b585730b46379434c81ad034a17143ce417d83120a9c0df817c90df131c01c458f80563e3218ac31521650d761b0836504ea08ba18ac6f90df6030c18a8fd506ba3f5418a8ac10df21bec06186b92006126c2e880f50fc61a640c3858f035a069401685c5898200322c7c5c51a7229bc51889a7143e276c4e0858f13110d76678853720160d7466485d08b8b29ac51689a3143626f44eb898505ea163e15181c5111d126e2cb8e4a88df09541d843158df6030c2fd85ff005a3f54805835d0df6030c2fd900b0bfe00b43f18699034606b448590db06ca0f1c07e85c9062a)) (q (ReplayFast.packedGroup 6 0x1ae47ea83c704fe1fa4178840307fa05a41c389890622270213fc3c7143e29bc520845b12a6253449488fb1c2e2f9470285830efe06e4041827f1d9a08a44ed8a750f0e2b2a18dca4121fa15ac4c4801d21f2023439b89db0636239225cca81036e023c53f8711134e2b3468389f31faa42cc5328a6f0cca1ae431786310c6614e401c829115e62c0425c87e9129e246403c89a28973290453785bb1462349425c87e896030c5c181898913b605a41e59152897319944a78953129a255448c895f119e24a447d8de11f163fe415984b9085220241bb8908959b42cc7ea808f0e222a040db8a7f0c6218cc29c803905222bcc4d38a6514de1ae456691a913812bce14887371a2a1e4c3e24acd8c6218cc01c83c714ca29bc33286b9070e42648998bdb0632114c4a9892917b106de8ad8ba1036d0ba640a840502c62d420dbc1b7216507ae2d38f26836f06dc0f589f31502341c8ad808f14ca29fc2fc8af30e22287c17489c10936392c4c4449b854a0dcc2fc8a6f0cca1ae418887e9129e246445088cf00f22f847fe8e6f17922bbc15e884f031e014c416856d0a96163452042e995e617e424d9023073614dc32f816105d2002488e88e291cb29bc332894f12a624644948681191a2f9224dcf3313120cac14c85f90d7245745b483fd02ce126c55f89530fd20c144ed83cb229a0b3401c802d14f212f42e7449b8bf22994537866500f2238c174c0ff164506de85982e9146207ac4f98a811a0e456c0478a6514de199453f86b90b7606dc3838a1f085e23944e082a5159a126c8c78a40959b27cc4e0837315992396518808f14ca16ec8ad8a8103d6341c4f982e9036e1c1c50f842f14fe29bc33286b911ca2afc4a987e9199a408c88d85370cbe33c40b487e3160133368ad832b05321c1c53f915d16d245a41fe816713120c144ed83cb007214c46788a9d2326466c01648e5946229943838a1f085e1ae45df90e30e6e446c67d9023005a059c5b441b794622994537866514fe1ae438889a7062a14e40b486591312164c18b8a411a4a1fa44a78953129a255448c8b13119e24a447d8f8b1bc20ac425c81b717ee10a402f86af8706213a25cc665119e0ac415989191f1617cc42788e5235620b453884b885d328c40f589f31502341c8ad808f14ca29bc3328a7f0d72176417489c1054a46544d38707143e10bc5bd89890ca642cc14c8a6514de1ae45359169049609643f1918b13b6438c56790288ca728c45208d2522210ba617490b2870735f482e882c85d328c48ad808f14ca1ae42fd8a6b20460a5c1c18707230645a450f801d085e465c8be82e916010e0e8ad8a6b052e17ec81185d9146207ac4f98a811a0e023c5328a6f0cca29fc35c8711134e14e41c181690ca6262400d83170fd2253c4a98919162624a403c84a508a62f6435083190fc61dfc52087c517ee014c7f243838cc22f8c202859313b62f6c6928e9083d7456c0478a7f14de1ae48598383216a29d40f585d115e617343888a1f1cf2384414c8a410d5e27046d6900b199a14dc27681690f8a26243bf90a120fd36b635791691c1d1abe07d838706560ff42b99179078e1e7425e803883d72a04047915b070642d468a90b314ca29bc3328a7f0d7228c40f589c1235a1c1c14c8a1f177e2afc4a987e920fe0bc48868989078a36b20f5ca311502023c8ad8383216a34543578ac121660d1c53286b9070e07ac3838299065645a450f907907f907ae518915b011e2994537866514fe1ae438889a7062a14e40aa816902ce19644c4807b0b260c5c5208d250fd2253c4aa89191f3a21cc3408de1030e07ac169855b06323b2c4ed4383a1662a048ad808f14ca29fc53785d90bf629ac2fc900b052e46945188d15070627048d6870722d2287c4c4842f16f546b65328a7f14de1ae44d391a996f20c3c58443839502023c8ad90b30bf629ac8d28d150d5e17e45188297046e402c2ec834714ca1ae41c18707230245a450f9079878a10bc5804383a2b6023c5328a7f0e22269c0f582f1062e435420241eb8a72269c15a83dd14de199435c87e9129e254c4aa89191626257c494887300f23e2c34088090706042c0878e09148241e42c98989003602fc25281eb08a62d3285acac1216a3cfc805800d22a31d5c8a851a587121d64111914323520d928adcfd522b646928d5c4290aaa233c15982b1105946968d28fd4a353172407e8f93001942d65608f3f001a08ac64a8365029203d466590b4a2b729542fe880d0f6f1edc8ad8b50984317f47834b118d062c446104d8f82a2363a8d3c559124946965f78a54a34709d41b051a1854a219a8cfc92f0e4133361c4900b14d63332291c4bd0a4613ea8cec2910f263e9a8cdc02b0b9a146c3e2919984ae2172291c7ab0a45247648e8b78a32f0a642ff8ccb22ee2da2836c60317623d1c4068b5118b2046c8364e4b8b46392a8cac195061e15645fa500f8c9a05a480751338d7210041fe864d02d20bc400d87e9226612928c9c29906560ff48c984ed2005464e29b80c309f61f1482684bd0f45464608d85d0a31f33c42929086a31b402c1e38400a317165c09b87b10e5d156648c88a10ab2233a8c4c00700f52dee83f806116f6253a8bec32b034e080a425c84b22f9461e301856a9cf317e48018e110bf239e27e4c50b0a023f2215cc2b90ac1) (q (ReplayFast.packedGroup 6 0x295e471806f14ae3fda767c915222211ea16dc8e9009e08cc16d8e958ee6030c682cc9b21451e063c08a7485b708cc387804f05b6030c220877d04ae1fb442e42db846610b4027870f0b4a326c16d856b0ae2006c3008ff700de1fb474a82cb10ba092c68290570e661294265847c9d2b095c0d090570019326e2fc8beb8b4215aa496d02304fe0ffa474c04f125a39cc11990a30dfa1fb43f588e914d6173451ec6590a1e139c29e492d809e1f6c496493d809624f24eac42f143d24b65408a65125a08cc02786b913aa1c244f7ca31143e10bc87349d5846624b4329804f0e1e28ac86585ab065e06dc64d9023004e3be4165824f07fa10147e3816902c201ec53c800917d524b64968a64930727bc51e90c1214a260c4ea87f9179a3b3c47e492d846624b48654a2b8fba013a496c23313e6013c49687090ca61ae43ee8d070cca28ac3a38a311a4a287c4ed842f224528ae3328a2b218228648308c31898a17ec2e6492d809e194c119870f219616ac19781b71936408c165824904ae093c397873307fa101413e84cb1207058401c4653a14608ce537804f0e061c1400f86f70d72269c50f89f31502299433282330fb6290422d865313820a940ca89030b521f744ed8bd905ea454a481ca65134e06544f98373054a116c4c4910700220c34452890310822384494873703ee12246188d088ca729044d387dd13b624fc5ec82ab038a26244968301011a3a52119c04f0dee08cc53286651502341c4f98703143e1c144d386b91462194c88d87db1a4a452481689c0a293290422d8d251462299433289a70fba41848a44653809e28c45408a590bd61c0c50f86f714ca10bc3328d0713e61f6c3ee89db0556194a49fc075066a16a449f5153983a2492686cd0d1bf9340e1558d02a29b225c43f5061865e408c5ae4f63932a272486f89b103fe3d8c4bb47bd8e061c1400f833b02d216bc06d86611e5205343de502d854a0654433891715d1346e0b485af01b63ca40a683fe96bb10bc16682cb00a6061c5ae45ef82fe0032216c7db009d08ce5378a810466013c37b8a5d1a361c1438186b914ca287c4f98a751a2a29643ed8a410fba116c4d389db17b240b41558925125210b421188631232257c2a689090bde41828a4ca091592276a816ca71122e248c5ec4233809e1c1438186b90fb608cc8a48a40846717e459185a1046640b42b751498fba44fe2bb8a679a36306a39eca5d1a3627ac533873d14d930861278255080120f641e8bf697b72f6c5a149d18ede308239eca5b145228e450a89d10e7a10bc1559148a26714dc8114cd18b9a33442eb5131811a0c0417051198abe38760318e1c9563024402d8ab0933f26744cf866d132a265c4cf898b0a823bca888c0350012131c07f85d6a1f346441d350e389c2446286ac1a722e142b628f851b083a0032850ca6b0ba141e653585cca0e329ac7e685cca0bf04d44294d118cda344282ec4cb12850eb6553824b0759415619591309d9f430476789d4956b131455a504385260fea4dfca2f147e2f0c4df4ac9843a2b247e7503b827e00e2816c13f14f13f5e17882cc84bf1fe412f4f09955a1db47844f3185560dcc7984f339996286a779c7fd23413b3e15588ce9d970c3c4a04c8d991a284a728c6a505b2219a646ca5b144e0d6c51b4b0193d6278c4ef90bb17752b2e4cd89ff043a273a411c1670cbd1c3619b84028e1742b42e88a790ae5051e266814689b7009c26d410d80e2425a047c09d0019013e35c85bb011e013c386870b03d211fc565880114de29fc5328a7b0cca3acc82288230bfa323482189891ca227041888a410fd2253c4aa8919162622844398079134628c40308b3b17863b3c2188429160229d43cf849b0226043473780bf105a40ea748c369071a0af415289f29603200435c85bb16021cdc54786810206065c24d4e79844633ec54f800c9c3b016c54b4159825e05626a2cb5f1a89385e3018811101a0e4c16f84f709da44fc2b94b018bfa030c5808fb29c0b19947024e0f951e182455588109c0b2b9c54b867e9b5b37948384d059f0e14fc28a872c99f7088c79d4ccd955a0a4c1fe4c8f84e6323a646c337003217f40b485ad062a387431886331e5241d401c4c218c0e2032601c0731c852f6e195839d229a2ab25e5c4bd098211f2580c53320592bce7eb8ede959b069c0164acb809e43aa487cbff13b523968a6802c8bef371c0f5905f1ead12e60e790548937009448785f685f30be45e5427f823e048416641b78bf614cc32c404f809e2e84027906d04fe1c1c50f804f036e29bc53f86b914aa28c43118ef30c5e45d452087e918060d6a13fc04f1742023c53f804f14aa269c53286b91de6270418787e9129e09fc5d08a0886373164406427f9de627044508937184227ca027d0b309721c1c50f8a81036e188c0478a6514fe29bc35c862f0c6218cc52080391f3e28c413f8d0713e63f5418d87e905e2013c4e0910d0936435483a404f8bf218c431980390c5e43f44c4830513b60f2c6ec91851a0a013c83888e2863717e4318863300720a3c3838a1f14de18bc520845b0c46199435c894f129a246445088fb1c2e01e45dd85830efe1f54041831b1bb22704886837309360af44c480530b4640aa13fc4b9036e18c43198039051e1c1c53f862f0c46023c5328a6f0cca) (ReplayFast.packedGroup 6 0x25f4509808d06e62f422c7ceaf12fe163c85d89ab131e25c476489de8b1f19944ad8a0d1366163c4cb495b8cca1fe45cb854110ce233c4bc8917113e23f44928fe91f16256c57c8f852102264c6fb89ae92ff28e44dc899d12fe3ebc50a49d38fb61f740f18fe514620bc409f902d13d627a485d89dd1386199481f85af066a0cf482b89ab1d5e263c4e989dea07f27744f189eb027e25c481f89df0b563d4a81fc42f08b60f845e6898f11fa0ccc5898b3b135540b65378a6503c63f948168a410cca1fe4518813f0a8240fc19a833d1d5e233c456892520ae3e1453b50578a722e3c32c80d1077212ac20b8370a07f19943fc813f1a063d4e29c86610cb2048c535816b006a00cc7a9903b8f921f1c3ac87a2a05b19943fc81e30b5616bc6814f918ff216bc7c84fe98a82199446788ad124a2af47c289c69fcb078c09f87f30b5616542d7801d1fca27ac4f089e912e2278c85d89df0cca116c35f8fe913ba1f744f586571386263c04681c508bd3fa63f985ab13be16544f185af12e200747f48ff38fba270a7f4c6bf08b619940468bcd07c2117c47e898f19a306e448c8cd104113f960f1813f0fba3e4a7d7c5411d930c347644f938fe616542d785ab14de29943fc8f9099730a64105820d02fe3fcc0da840504ae32e232bc299041608340bf81e704f609e43e3865708053e463328d039a4a287c520898913b6116c68149798cca25d44bc85411b7f36fc7c24cd1830e2ba2119c2ab0d3a08720f1d0a31c5e078c767823305e20ce4192833b14b21f6c5188a810bd63342119c23314b13e162a0866510c62afc21786bf1a12421c33f877f1f5d08ce3ed8a6f027e078c76787dd0ba217341198ed99db22a02119c7f31f0a08cc2d8829919122e4c2028403023605241d78b4b04aa08127c2ca811d5e341c5188a651a4a39ce7398a1e9db317ac5184ecf827e0cbc3ed87f30ba217347c28ecf2046131427684e71db13e162d98119059a408c26284ed0a6a3b6625e87bf0f9209c43d14119809a046403d4ecf859a032c53c814907fd2b163ea8ac50599194e33286c10ca5078e0f18e2e9ce719942178d0483c717643ee81e305e20cbc19c833b0fb633420f1c13f03c60a64608c3151ce6188218ac4f91821078e09f87db062a1f742ec81e30466299c6dccb9714c9078e09f8315156a188427c84eb09e2175c3df87c904e21e8c01a8a7901fe001c0f14315827e0c5414c83391b7239ce0948123080936e66658621182313c43e443158fb60c522c7c37318210c5609f87dd062a17642c7823305e20cec668ceaf14622a0459190bb13563e4458d897084671f743f985b11d5e28c466890bb131e26ac7c8897104662c6a668ceaf15022c8e4e08b2313b6269c17a83ac96470dcc4e0458f862a04fc00f858f162b02dc4e0458f8fba163c3f985b3162a1884799909109d61e4c2eb8cd1207632840694b1582c604a409383ff080a034c7e38291222d0c5609f858f065e1f6c3f98f85062a16c400d8ab519961884799903f0a6a11f42534ab587363b6218ac7db065e163c2ec801f0b664194014875709d62ad479991590bae33443bf903b01a6014c5378a31062a2e5c50986cd13350c565208bf711de248c7678a64827f013c09f8c5f0629149e22d852716291ede4dc89b1136e26cc7ca89ae8ba727fc4fc89c513ee26444b981950a820bd458d4315827e0c542e985fd17de20348c88b328ba704fc0278315173e1bdc414442d9b72274416f4315827e10b459185fd17de20343db825915a631b41d38777023604842e9865f09960c5429e4ad397de17f45698b1e9647013c3ed8b22995310147e3814316952c8e216813f009e1ae459187090e0a29bc53d8a651ce620a2591c42d027e013c5918703195229946868c75105132a66548a6896472c8c5374e738cca31d487689c10f0227cc5208a1f1a4a0a9424c4d0da1da27cc4e089a71a4a29d41528e889a0b39342ae4ca9809e2c8c3818a7a964704fc21686b9164631ca5edc993135e350c4fa4b2394ca2bce2ec8aed8cca28c4515c9c1143e269c6928ca8885b04fc4d1842d053e2f6c41449a38bfa2fbc40690db05bd10b6027813f053e1c3c216896f105216ac5f781b705bd25be14f870b865e406a216caf3027d0a7e5b88aad202904fe09f8a6e84670bd4186896e827f10b4027813f1ce608cc6828a81053e013c09f86ff0dfa007c11990a314561c2c26d90ca8e173abc4e089f306e628c45208a1f134e34344c444db8b5e05a419d8fe9006a3ca224ccdbf16dd04fe1198aed09b6428c2fc89a30932197c591813f0e153b3e6848a1e95db08cc26d804f214617e464d870b1c22379a26dca2b009e136c3848aec9d2b27cc53289a70876276a71ac2a514ca19943a389a71a4a38d45bc4aed853e08cc02787db15023abc35c8a7b14af341c53286650e8e28c450f8d25085e39f226dc29f046628ac26d49ef93de29924dfc9bf130d23a627c877c89b7136c5404653832a018457644db93e629ec53289a713b6270421dc7471e610eb65188a4111e2262216dc27d07b50a7e02788e9053e39cc64d8652853f013c16d88e904663a5402783330e1208cc14f8e11223a030c2e6843b0efa15a47f2429f809e1c243ed83330466136c7678a57001a067414f87eb0ad618047fb902310ba45547c9911f0759)))) (q (q (ReplayFast.packedGroup 6 0x188c5978a3117b629045408541054a1fe45794bdb867616c46ac4b2f9742188c51887dd165d2e5e5e18988965f29045408541054a1fe446788fd121f243c4c4499f926e2cbc10e40c7818e20a2184c5b100321c24699863f029e051464c40c793e63fac31182b5146238bc520830917b628242a08b81054a267c38287dd018e43b4579cc0b08b6287a4cfc2b514ca267c5cb8af297b71c0c7674309948238bc5048541054a0dac4c48309176e23c444f85d91de63d1c53a499f972e0ad44068f47133e1cdc48b8bdb085e42aa81bc89f11f60d6a4cfc2b5101a3d1c39b8d43133d2e0637b8b80a05b3704702502589e614fa807c7050f813fc62ec8a6b0abe370411b8a9a9fd7033453f49458b5a057c32e43b7876e25127f4cba121652d6629a8b589fcb018c2f6855e9fc7018c2af47498e92065c5734e358ff238d260dd0ed18352426360890881e71b2407945278a82149a7cfc6bf1f3d202e4058ca69fa71be47e94d0987363f8a551c6bf1a111b1e3638aa28fef150c3fb4baba0de2eaa7d8cb7118de40527b1c6bf1ec531863ec8c609f5f03f47d84d39804e34e27d0c64f201d1ef63de895a99a70f1c84c480b9016334a394c7291f413eb60158ff09f2307147f5472784561c9a7c7c3c7219907ee01581fa9efb19b483e47f78fee40925eec2a317b9300e2d18c029ed30a4c8be417d8ce205f2789c2a522892d9e3fc8b669c4f0c8483a4de38d7a1fa26bdc5971af535e61878de2999b0c645c644c9806e1322654c2591af1325e19b8f7c94371e240e490c283cb1d4c50d40ff807e45ba066c0ff1c4e03fc0668c7503c92b4e5378f690d8e269a54fca4113e626245048d2513b60aac34e82fc934713b43bb45d3835a1a4a1d6ca31075a29ea066c0ff0ba61f7406645d38bfa268c5f7880d04b22b4c87c40cd81fe31cc07f813f0c0e18240668b330c4d0eb65328a4114de29646928527143d033607f80cd075a25bc41444a194ca1aec7b443ad819a03fc09f81e509421f6c1d644a1955a2e6c12982570c0e2c7c19c8ccd195208121d6d0ed21d1079641480cd81fe04fc64b8b810fba031e3aa880f1e8e2ab41258a9f0bfa3c4c3ed825119d211f43e0879304aa42bc1d68ca50b6207943f984a9018e033439981850b9244a21d6cf470eaa203c556829f1d5e17f478987db04a209541b485d91742174c3e483ad0fe612841064c9781fe325c2fe8bef101a46445a84c978fba03fc14f813f192e31cc7678f138c0e18245568b51101e09446f54ecf8b623a9658a87f2992f1f6c64b4deb8f9233a429d4c9781fe0a7c757813f17022e8414f8c730bb218245568b51101e0da412882550ba61f0467487a304f608141d6c2f1075a27022e9c9c10ba63e3c1d64c31857a3bcc44f4b8193a21d943134621992e288207fc7db01fd16162c286cd0d8a26822c2ca190d8e264a0f1c9ab03560834104828d03cd03fe0f1813f01fe1614197862112b61fcc2d58b81204617ec2e6911509da1a425c0c2cb059a06b408c90a08c43188485149ab834a3c4a310c13f03c603fc2c2832f1d9e2ad43ba86210b1f13d434845858fba03fc0f189ab150229042c289f3138204fc5188eaf06e6256c4ed858f1312107c03082f7011a1a446d28bd111ce176450f81670b5619722c2c9f31a0e161409f895b21d230c419c85ab0fe5161609f8585170229022c2c95b0ea6295c50d86910b5614e42c28d97206d2e0609f895b1a0e3abc4f98a311382276c618898906e616ac29c82f71d4a23c24d5ca811356428a591c5b11f5926ae07f81e3027e0f4c5c08a6e87a73abc3a986910d26107c0c38a5719ae365c1e9897113c2279c85d89ab13860bdc58d43d39d5e163c1e98b229b2f3b1c14c84970f91163e51889c113b6163c4c44cd78b6235525c0c9f3148204fc0f18eaf1a0e28c42a08b80972730442e685d1222a2e4c3488d6b0eea1f1c66b827d0f45322614c8339182217342e88b931912316c202869102361dd25c0ca59138229d42f583730cda3414433841f12ba2e0440440ff81fe2a0252bca5713590db62d7836c81ff078c71780ff219604fc74a89dd1a071f746df90f6986329bc53a866d1a0527762d783350fe503fe07f90ca9377197c6cb85ce81ff38bc0f187dd01fd26b63a986910d2644546f540ff827e3a5452080ff14dd0db619e87f281ff3abc6188f851942422c07f89bb13ba27dc4b989f5138a26b41b6808d05ee2f4207fc5af0fe60cf400f80d502ca057c3ba80ff0d22002488a8ba70b993e162e885d714d644543b4869098631d4c52b8c310d221a4c224890b153d26ee75789f306da28c44ed854113120bf445688a11d462edc4dd4e958b5614e43f986610cb23d4c0b28a6b15c61dd412787c89b7f0ccc7f64bdf8ea61a443499115035a06947ed4a578ea61a4434991150352067c7ed49d3a22a1a424c1d1591dd61cca0f1c1e3150125fe2a086651b7d25e62d587f320ae3d4a0f1c7db14ca27cc0f18a6e92b716bc6aa458f85560dcc17b83ba83c71f7433281e312b6163c09f89791f123e443f9832f06763abc52b898292f319943fc81e312b6163c09f85ab0fe60bc419783391d5e34944e087d71d2a22a44a089a085fb0aac17e8bde92b7432c2c7c1e3027e3f941788a3113a60c947cd832f06720cec3ed8eaf0b1e27a44e78a37136e) (ReplayFast.packedGroup 6 0x8ac7b8908f0f2200e407d836522a23c521abc54116ed02ae07e80351f2602ac1648f3b108a0d5a055c0fd00a202ac7d74f9380ce02640284f718f2608a4847435781fa40846e185d706ae131489e4f338ece31e278bc029004e1de2784c027035a2b8a75fcf15005a03d41ae4c299e2a3c5c16681ad02320d72248c75d098a45647b88c2909223afc2eb80fd20793b3e78a8f17059a06b4038802c99471bf46514e278d32030c3494d0b8dee37ba681c0f506cd21ee151887a93a327445544b39967220a263ad12110192f7e26681b296731f9c0a28e2f1e123c1a553ce1d057524b62d586fd0fe51cf606686330c621f7419786f716721fcc5ef864d0c961cf4148840304fa1f1a39ec7a307b624b2113c0cd0c6618c43ee86230e7a00e41138a6e94cf101413783fe844f25bc5ca832f148234945408a6513b629ec63a866505561d1c35d85ab1bfa233c4338e7d0fe6269c47e8925122e107c7348bff17b2304c4b38a751312114c3bf8187122a342468582cb154e019c113800c8e7b25bc06686330c621f741978b3914ce00e45368e270e7a1ae47c94a678fba28c40668631167225bc19786331a0628fc51b8039141a1afc7138a670e0a3e4a713c2910f2646742029023223632da681c0cd0c622ce44b78b950c46150463aca65143e276c3328eb098bb16bc794429f853e27ca59cc703153d0a7e4e0829f085a432c06686310dee27746818a9f8b5614e43f98f0d1e49128619986ff1fd90a7e53789c1019a188c59c829f0bfa3b7c8768a5d14ca29ec35d8d1d0fba12846528a9e967329045ca8b390cca29925cac7f915012ce68658a310fba150450489db153e0aac4ee88cf0e0a22b410e89a6828b051453f4af386563fb24f3c1ab135609b6106820904da079a0a2ca6f1672389c0a28af313ce428a579c7dd1672389c0a289c10cda19943e987d1019a299437b8b2f17461bdc066862315e62f6c5ef8a7495e7276c4d38989121e0714180808d18b9051653789c112de428c4f987dd148225bc0a28a80925b1bdc19787bf0ece24b43ba4145828a033431f85210a2628c43118af30dee33ac3df82970ece3bc463a4af394621fe42a080cd0c462e5438189db05562bca5caca31028a033431f896f0c462cbc63a8bdb1a123ccc89f8b9514c931d62a08c74828b28c44b7832f019a05440a287dd07fe100c1cd902307323f445208ecf15013f4637b87750d22110c88a84f51bcd3b3e14c80cd0c463b3c35c87030f66424489f4ecf8ff2150463a8bdb13b6299450f82ab12fd31d63fc89db197226224b7cb9f18ea25ba758c2ab200d389e59c8e27105138d64be89cf05fb2ffc60782fc9c4f38bc14f89c099730aac8a68bfe9673031c53f498185221d4c3c987c0818f3fac0638b3913e618c43198623197226045374dfd86723f424c0c2b513ce28c4338866f0cda19943e987d114822a0401c8a6514ea0dcc4c08b87143e0d6c47e8b1311423d147f88dfd0eba239c29e81670cc616bc4c490ff17f2389c4ed4dfd970e1f4c15a9159028e131488a8dff0d22061c37f8e83003e43fc17881690b5e1f747944b878b561bf405b4981970e260265cccb90bfa203453786650cda350e532875b14e932e653782b50cca19b465c8981219532e63188633219619b43328cb89a1b295c01c4cb98072299453a875314ad2ce653789f31fd6031c3188623054a2ce42fe880d102209646868b9f18ea2e8458f90ed134613dc2798a31197218c42d5866321de0fd43f987091f42175423e80091d6134362fe880d102209641b482a5056a31b41d38121024a34345188d430a7a198c2d78a41143e40dc5804d438b56350c6928dfc9a871cdc8768a090eb629946a189a70e1202da6feca31054a219c3eb889f116a37f471a433f8fe61f7419f4e359412269c3ee821d13b537f61528b23160134362fe8811056a203412c83a702420a943aa90ed146232d465cca410a8221fc44b835b143d32d62d5841496733fac0638b3915012e1e03f870319312ce631986310c462e1c51882a50ff232d4520854110fe225c1ad8a1f0ff20a941b985ab16721bf43848e3514f52ce64ad87f3056a0ce459c4cb58ff20ad45c38a31054a01fc65c86f70e0a1c0c6868cb5146d34363fc8373054a29042a08f9f10ce25d44c9889f1bf932e63fc82a51932290465ac54110fe302c44b845b1b2a25d43ee808d138d2ce66928b3921fd32662d585391d8e31a600d8f2480ff256c0b4833b0b5e2f6c382801f1e52037406d809b007201fc14883cb1dc9318e19c8cb91d8d2e1e5188a4121962a042a082a506e61fe443f8867112e227c1ad8b010b5e287c5c0c703016f02dc3f94b0194122edc4c44a578e0614e45c343d3851e403a063cfeb018e29bc58089e713e619943368b012146188c5188a5717b60f4a52bc2b51303299437b8a5714e90f4e5d082b514ca1f7437b898107a62a024c0ca7306e62602597c339053233ac31f815119692c0641486651c5e2e0453249e7973e31d452e43098f8e31a43e040c794de3fac0638a4113e628c42a089e70c460ad41528b0121462e7c63a90ed119e23f41ad8a7b14ca287c1848d0c96030a942a090a318ea43b446788fd0fba243a4f3cba10c462cbc4f189f1217627844f38d07193225c45ed8b0111fa1f7463188ce99332f3c7f94b2f9742)) (q (ReplayFast.packedGroup 6 0x12464ac835e87d30204055803507d21e8c07d87051e1633642ff8a6b052a1f04126895906c90fa6055808101f600d438285d120e20a5481d82258ca23a92066c0ab01021bdc3ee80cd0c6218cc1f48491007208943d08d9104de09d45ab87c10ed23f123d0c7a101ea04643ba81fb005a14dc5c28b568f430d841b38f1504d62d5a112c6330dee0cfc32582251b22161613787c689230fa405580cd0c6618c43ee80810dee27744d68039044a364413787c716ae1f04323877501ea175488a84d1001635b2112cf0b044a03d4571846f1edd089674e83670bfe08942ea91151ad90fa605580cd0c6618c404086f706da007401c828f16ae0fa407a89ef010202ac3ee80cd0dee0db400e85850c4609c65188a4113b627045fc8988819b1f7404086f70156033413880370a620f6424887a1229617fc535877519d21fae12390b8892314c437b836d229617fc5358775052a33a2138c0ab0102033413887dd09221e843f58039129617ec2ff8a6b185e250a4a5cac1129631840d281ad13752e9e5608225043626ee722800c92973c541c885371dad1fae3d086f71e1600e419f8f8501ea1dd4571869108de242c88a835f0b9a194482647a1803e1bdc78585af13ba3e1407a908b19421dd457180d50d2211bc485911506be17346c883d904de19543e3449181561bdc1b6801d00720a3c5ab83e90bfe337a1f4c28f0dee1dd401683d303523bb410342719a161d4c88a9143174e112429b86590b5e26ea066c6f7015603ec7c2408181561f9c04080c7053e27043ee80cd044f089c4f940cd81561f9c063829f13820cbc06686330c62188c68d801d1ef216143f583e9092209c413790d1080a059c473427187fe0ff40b3827104d6239c397449187b61e844a583fc87d3408c1cc84c50eba3f6a040c0ab010218c431983e9092219242fd8a6b00722306144918c892302041f4862316be124451888c115011246040862309221faa68dc95b067605a42d78f290dfe007a62ec33b02d23172627c11f080912461f48081092202ac319863122060f1c01c4a3d8676346a4f7c3691735274611188e70e650fa604086230fd60fa486548c194de29046928a1f14f629945dd8f2f189d1fae5378a1f08a329ec3628d1c85f7274440840818156020422882fb13dd136e0b485af0cb90bee22880ab1c9a1f743f585fb14d639e400f84db118239e43ee8a3d07660bea73cc3390dfe0a4c0d4895b18a300741064a3da01632bc872835f048e242c1fe87ed0d251fae2e885cd01ea445455287eb14792a966cb8aa50d2130a619d81690b5e035a460c32f1ef230a217dc2fb18a11c9e53a88c11381114672680ab010239e422885d101f61c9a228c5fb14d6402c22883c9078e00e4518912720ba1cdc3bf8e0e88a329ac67d8c9508a13afe1518f6c9cf302ac72684911cf23cfc2248ebf099614f432f865902ce1fac6cb802c9d7f3cfc560903d1f26173a73cc4910bfe29ac4738223224e44dc2e48d0e9c9b02ac04090ca8e4f2b042e68a9d2042114401c87271e2209547c64943835a209a228c00d099a3cfc2fd845112862454856847a9c1f29bc5208a1f1f3229926cbc69704ae1a424f7ca6f13de3e245324cd981f6215263acbdf01f6370c0ee800c97bf00cc01a8bde810317f45f78c7516be0e5c55484f315a2197c32c90d90b5e05aa028c0fd007201445cd81250101335e4d389db14ca2f6417a81950546469a3bcc4f90ef1305617b8c1481571f6c0554c8983aa082a59cca6d14c6199459c4c618462304607a8b9ba3460d925c9c7c90f7e09c414d4a2f945e298c50e842f214d2ce635f8ae8965f0a3c1054a8b836a09b2534c7750d2114fe25584a909de14fa4f3c8810335161637f833313cd0bee2c28a69133a1b7c50a42f385e60bec4c5496f8c122ab45998cd892b309641d8449d89ee11421f4ce0f18e902ae0558a4082db39345e041459ec20d7a055ca6f1462150424e8b39065e1f9c0a28387059a05b47c78d0101560fa44ac836502322f6c532880b143d25664ac8f6087d30e1c680884507d206c43ac8e789017199435f8b5c893b29bc24e8b3902da2e8405587dd146229642a090cf14ba2a042f58a651382276c68a82a3176a219c50f88ef17b62e5a24eca6f146229642a0816d0fba02ac59c8ba10fce051454085eb07d2299433289c1134e276c0ca86c105ea0a8c5158b1b17b626221f4cba105321c1419c8b2f182242d20b6cb3902da25bc85143ad90162d7a0b6d0a314622ce43f3814516be2e6c556825302da17640558541138229944ed83ad05460fa417883390676269c7bf898887d32d7c5cd8aad04a605b41c6824d1e76095c1fe840507920f1c0568ee3007216c465287f3218a318424e8a8a81572ce43f38145173e2e4c6808387065e06940d68faf0dee1f747c780ab06ba3afc07e87670d2210f400640ab835a06940f28d0b0ea60fa400680ab00712e4e59c8faf173e1f9c0a28d97172628c45378a810a821bdc6d389c1054629d44d3866d1d460bd40e288ad124a3d64046898919ae287c3668be497272ce437b8b9f05320ce45978c8919ae2e4a6cbc6f703ca342c3a98cc90d26365c4d6890b1e6610e48058f3b007200341e491389b2f1bdc14c8d971ad61f227d7cb39173e428a7c9c0f511cd0fa621e83e922492dde1578832908b) (q (ReplayFast.packedGroup 6 0x3d465a812106c10516055805100fe1c0c3ee8539034205144bc8633039f36442c283d8828b1c0c74a86330289068605580510b5601fc38187f31e1614e4040814512f218c479281a101a30cfc0688cb50bf6171a0d0c703040200e43c987c6828b07943a98d0c80ff02ac03f90cb0bfa0e4c40840cd8cda1c8a03fc0510156033486587dd00fe02ac02885fd1022203465283690e6e29bc5048a6513b627044d382f31921033606690ca81fb14b4232886f225d03362d585fd10220e5c55485331d0102a64fc84e9138902063198c7480ff02ac86585fd05f501ee7b7869680a302ac3f3808100a2031c14f89c10e7a089a028c0ab010201ec0288d01070e0cbc166807f078a02a407e801d02320d947b08705019903f64ad8a3d0e0a007a054c32f00fe0f141e483871a02346c0d281ad023229ac1ae85d5222a342a03fc387151a0ffc0b4811880a301ec04080ab1e1601441e483c5078e02a407e801f06b200e47a783e9039e1e440ec839100fd02a605586f7007218c403f851b028a33a43b4877514d6059c45f407f8a6218c43e3829707e229ac32f4051810202ac785807b015200dc019807f00a203f43ee83e903421e4c0e7ca5d219e36e41e941a1810201ec0548051015603f401b803300fe3c2c3ee83e9039e1ae40d08a5d219e0f4e5378a41143e270422d8cd6839f0a4465b87c7201646343278655174e0d7a028c29101561bdc0288b5704ee281a054c08101563c2c03d834701521dfc0e780fd003e1f7451783591e9e0f4c01c879112b20fa64e489b1054611320fdca371426296c4e7916b1335073e05587dd0dee256c00e80cd135a1e8c318851b028a2d5c674900b195a1dd20a2c29720f102a604080ab1e1601ec02880fd003e05143ee81fb06b23d3c6e180a9190e00e41c8864507d2073c503444d944228a45058f63144d073e01585fb039d0e462988e53018629ac722865f08f2059c291802c86b31ef43198c5c83f7446c881414581560144785895b0fba3d3c6e181450152321c01c85310f8e1efc14b8a6b0ef6073e72284bd03f505167a78c75007214c40ec87be81fb1c14631836d0039014605587dd0dee256c00e80cd00a214dc80580fd1ede354a07ec53720161da43ba87bb14d6059c07a8ee5025501463e387bf052e1d9c3ba8a6b2016059c07a812b0cbe198c1ff885500fa02943188050819b0ce432b8ec680f702040558f0b019a01ec32580fd04ee09f41af8f150a6e17ec226862308f503f60558081019a073c32587dd01fa14dc78a835881fb02040558f0b00f6192c06681cf0fba03f47b8904d0c8a2a040a2862308dd0d665378a311a4a287c53290f7066a202a0a2c275028a3cec5cd823104ae29ac32c865f0b5e375a0a2cf1506b232a466e40fd815603f478a8537028a188c1c886b91bd111ee540846f94de28c45208a1f1f3e29921c8c0ab13ba43da07ec36106be03d407e8f610461068611481a10e5d0a8632284908343340c6654145889a29ac10d828b0f8a32a41af407b839e033404080ab1e163d3c03d864b0fba06843d882a107b2370c22685fb0bfe3c540a2882685431eac06187b1006a0f4c23d87a30286211488d89150cbe3c540068cfb14d506860558081019a073c32587dd1e9e01ec0d085370a6200e478a80fb19b20d942ff8a6b1ec2088c617823083433c2c32881a107b2370c237844d0f8a17ec2ff8a6b04ae209a0d0c0350722050c32f86610bf617fc53585af0fe230bc41381a105410e4607d846f06c23a3c1b387c5072229ac56b90d88ca3211488d81d91e2a1f148a1829b19f60032325c0ab01023c2c06681cf068e1f745178a6f1462287c5048a6513b627044d3837d05e60a8c6de444da29616bc32c43e9998a2b5c005803903f711e45f441d99a72332a03dc1cf019a02040558f0b03b21f7403d83d9006a03ec0fd87a317be21142268fcb001a44045358f1519f507ee82085371e2a0d947d4824d137501ee055808103b227740e780cd1e16370c23783e907a600e42988ce90f22452c3228a6b00f607ea1f4ccb70f823c54892877b0c8a095c11841d9839e02040558f0b0c960cfc3ee81d907b200d407d85d10bae29ac328904120761e8c395825106c9076623781d907a600e42988ce907d2452a325c0ab0b5e3a92237c7eb05350fa65358ca915210f4e01a8c750f4507668208cb70a621e8407d8038839f0204055870506da00740e786310c6600e414781d906661fcc105864b04f61f1a0ecc08101561f74382836d039e188c318863300720a3c00e80cd03b23644846827507a632dc1038257005a03d41b2836904e10766785828f0e0a11bc1e98cb703b23a741b382290c89073e05580810e0a0db400e87dd1e160fa4019828f12960ccc105820d211a073c0d38dc31285252e04083e9051e00cc055870506da00743ee80cd1e16252c6c8908d07a632dc1038257137729ac810877a929702041f480ab0e0a0db400e8f0b1295256668a8e0e92970a3c382846f07a632dc3d081d981ea00b44ac81d88f433c3c2e8446f806600dc13b8eed06ce0d7c10380f508dd0fa605580810e0a0db43ee8f0b07d20ccc3f987a107b2370c63581a7033a250e53589ba8f4300d407d85d114d6194414a903a87d302ac040870506da1f7478583e907b200e4298914b0bfe29ac14a8ce9049a) (ReplayFast.packedGroup 6 0x28cc521855e9467150c2a08a3285cf14cc2528ba50cb508260ce839d2139078e35a80c5066e006410480350142027c0ae81e31eb60b9c0058f8285cf031419b820902ba336c35a809f0032053413682c907fd082617686b5018a0cdc00c807500ce01c4060820900960b9c254846508ce00e4056828d19110826005819d13562e0c01c820908d63e02173c04b086a408c016829305cd1ad6062833700321bd46568cd7007211b435a80670fc21f7c0564cd78dea0cdc00c9063018a02640a6815d001a336c2348071095612a42778cb5a046410c0164cad83ae0a341054ca188da326629584a699231c1c45e4c87873a42ca525c3371719031606285ad0b620cdc5c690b29487290c2ed8a4a85cf230c10583fb05ce079a461c03700660a341058b4b07f51ad619b801919b612ac254816309de0fde81188c30059082600680ad033a074410442ed866e0b3400c82ed07ee082a2c4cb8d11790bb619b82cf033a0b341c39055003207e464880d305da16240eb86b520ce003464383db0805324619b8169171a32948594b23801202b22c4c33700322c8c0698cdb0b120bb43f243f7971a0a641fb8ca519b616b445e4c878132057464e4c7786220aa47b94c758fba2b4a635c5150a421982634ceff1f624112631c041021e2a625b1c4a118c22d8c1978d3098c31bf4626c5a515d52d8e3ee83e1003e037603b83350b523fd406e43e1943e28244c489db134e1f643ed8a6f16c629043e883e0985f0a6c135826f06bd30a63488ce90f92125c6b54c118fb202aa5fcc54314992fa6407880d17bf184416f46d9832a314c36c805b00c635225e5c33316292e9e3848dbe972f152474f4b6d91ce1a640d681a51fb613ac0164b6196c229fa386c3b302d21c325b0ca7b21d641145cf8eb316da17f45a1862f0c86188c2dd89db14ea29945188d25148244344e086670e721b3c3f482a3129e253448c8b13114223ec5e9868117aa1e7c2bf84291c3a063c5b08b859c120af25b6c5fd1a89241e7de890693ab28c44ea8a6492931d644a487c096c3126c4278ef517ed297e3748e8a93df1cec5ea89ef14bd2c2e2ff8a6b15ff06a45714ad782ba1c32118ccf904612b0644b8580954f1da43e1434b854a0dac1a54a9f883e158a548cb1311422a9c2ae41838306077a528cc97147b05fc0f346dd90a619cc71c436f905a20cc427887704220dbc074835284930924117433183560cc416546db8db61b744c94a3592522d32517c9390f15285e57181a90059281e7c3905a875f0ff4201900b2046096409083ae93df10a43698ed31e7126fe3448a1513771b5452d45078dea141a32bc8110cae20324d6ca51144a28441ad8a3492f30a5c3e0495985161f024a5c6bd040e08340dc82f10d462c2c6f140c9880203241fe49439dc6100248ac019040d22be3ba8b1690df0064792485599523fba422c3410409209e8ab8fc112d9202e19b8cfc8fdb069434c47eb94e6199c53147b188d210723d5c01b094d1e86016824f8eea1f0c1278ae28f270a540d3820c8e7b007c06946d183461a4a344c6bd0d92284a33dd0231ead195e63b8e468ca319ec408464fa0160d82325c6890185171e0ae8c4c8b0b1b5436b89928a4711a4251450783ae1ada274c66505463f3c0ca9152893f01a42b844919952095c5b6447b9c221cd223cc33322f10f861d487d507c111be500897313f227d44c883a91389113657f89ea87e3141c8c343ef8c06385c40885071df615ca1f4c05301750f4e1d4845b0fa22f321d4c45b038a0c040468f651f9d02a605489f687231e6c39a435995a23cda17dcf6106c90a8653d8a650da2287a14fc7d900f5089e52089c113b633844c44201885e06544c941e594622e5c52041d984461d6439741a19e7206820e7c6b30f8506de10f83648343366450b4145936e0a8c4e740fd9462034650f89c1134e26247648a64818f1c2419e8f228103116c74b407fa0160ffa03dc7db00a302ac3f3805100f6031c14f89c1065e24b4113407b815601442d5807f010235645ed87030a720cbc64c86311f360fbc03d4081815601fc02885ab1bfa02046808387065e3e3c819892d080a0b347b0816902320d92040c0ab00fe33cc02885ab0fba37f41a3808107920f1c06880390c6214b432c86610bb229ac0b480fd0e6e449c4b040fd828a2702068c3c7079216ac496910b078e0f241f7852d00710206055807f00a216ac6fe83ad01a202043b980fd0c6218cc01c81a1036e030c3f68cd3201617ec27d866317963e820dbc5ab1bfa256c63441a18a66193c80588c1182200b207ec07f015601442d583ad01a202043b9861d1b8606dc80587a106be03ec07a8c9f005a127c457800d01fa00e2040c07f01560eb43ee80810342188c318803904522d84056835f06ce0da46508c2904e10686055805100fe16ac0db9102828b1e0c5368a63134a24744df40d1815601fc02885ab1bfa1bf44ad801b00f618c43198f250a66193c805840106be09ac01c407b8b561bf46fe81b720161e8403d835f01ea10e4485802d21ca37fa03fc0ab00a216ac03f87030a721fcc3ee814501a22a7c4ee86311ea505160e78633075103460a280ab00a216ac03f87030fe63c2c29c81a112f218c43198f2501a21c0c10080390f8e1f2413b82a083431c0c74a86310c6634343b4877514d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13dc2b5404d87262044026823106bb180c14f404d8726203c40884f905f6001c1268ab3005a3a340268fac849b009c76e42318726203c40884f905f63b841268c71005a08c409381811db50bee1c9880f10222bec5998771023a33e40d2835c81530cbc4fa897306662644008831f138a0bc405489f912022414046884110ea02ec029854107263a9c0c385ef14062d5417d45ef93ea1b7c0f981c51a9d15064fc89f70a8217ba17ec9df141a25d417e89c6959f0afc15d810f04860e12566c011078529463a9872e82731fec70f40f98eb637b2079c94d152a0714181895312521b2c35187d305c20b7409c866f0d4e384c47d884101e602340488329105a388407c405580aa04fa525d07f00c22dfa51ec5390e0e12aa430c2990e0e31fa0fec6ef10c1015655581fc80930a942a480e5010e01547378049114d28ce1529010940f1c1459043d3838a0bd4151808d07a6303c7ac41578b56055a489c60d1e8d055e3818156918701cc0b280d4917b14cc59b48138a7212923b1c32f0fe51c4e51e820c8e0304a430f46b589de13d432f463f8faa0c4415e463d873a2d521ebc7db0fba256c0b487bd18ba00d41eb45ef93b629044c48a0905fa27ca0b5cf25006a34cc32c8661024605aa2eec4b50f0e1c822e3c5ab1bf9106665481290831162665481290d32106627a8419226a00b22b3c6d70fd22b3c79c453f8b520cec3ed8bdb0fb21fcc7638a41143e29bc35c86f7134e116c2748a648a6b051c354452b89ee2c7a269c64b193512e60a780da893f42dc4ad44938b42390a247c2130699119e2ee8a8085f73c1c1c9880f16a233e408e82fa85db0bb45198a2088b334545404449943a10bc5314435885e2a821fdc91f108641a2176ca3319050bae318852d0cb10b9e2d4849e851b29347ee8dae84db28c42a18209853e29320fec8110ec631ba0f5c57d1499078e4ed8a6f038a3d620e7c1ad005906d637886fd14de29940ca89668367115c22c8a8882bb1024230413f901e20341ca8c6e819719d446740c7891e112423a8567157503065188d250ac102762348439094d026e0168b3318f1026600c8337195a0a6464b803902ba026412a8404813300640338299066e231464b81d3013205740168ad7080a053409280d2813300a40158535036a110c3ba81cf094d019e19b8019013206cc06586f5195a418c063802d01360a644628c97013a00e40ae80d300ce030423485ee813b14d4650879509ee1f0a04dc0cb0dea026c03382ec813706cc063802d01960cdc00c86f520c6027404d84690019026e065833700321bd4831800d0136006406586f50b4e16b447b8a070f61031e06586f5018d032e04d81e3027e0cdc5c680cb073a319c1ce833703fa101209fc1e3073a06cc04d859b0b4e16c404c8337003204fc149828d005a292c0338209001a07ac63381f90fca0f34177413f83c60cdc5c681b3192e069c016819d066e006410581e3073a026c03380cb0bde230c09f81eb886a00e42328c9883c7026c2d685b1216504fe0fc813f03cd06ce04c833700e2058c64e413f879a171a062c3370032294410540c1866e00643c9802d003214d4253809d886a003204dc099066e006406c8b910366202c033815d0136027406080c5027e078c0f580c10132202c0ae8019066e1bd4656803883d707ac79284a90a7e13bc3c9802c83c7026400c809b172207ac04c880b00320cdc06c806701820574062800d08d200e46ec828d04da082c1648b4b019104fe489858a818f069c1498c968183329404d809900320cdc06c80671722324445e833700320a64297820b192e12ac0bf84650019027604d809900322e4404e81eb1a65027604c880b02ba006419b80d900ce2e4431f80c51226006419b8099101605740628b910366027406040c5833a12e401c40c180320cdc04c80d90147019c006409d8c7e002c01c8dd90fbe1f6c31e804f04da419c566409b8136026400c833701b2019c03a81b304120034405815d08ca00e46ec828d08ce11a404e8b4b018e1f9204ec0991016006419b80d900ce01d40d98209001a05742328039051a0e74064409b80320cdc04c80d900ce01d40d98209001a0e745c8809b0e2600b204dc43509521294383852b204a13c44094099866e006406286b503c61c04384804f013217dc04e81b301360e74104800d08ce2e3416580c1034e07f401683fb086a028c09f84a481470264050809d0d6a078c384804f018a06cc08080a3066e0064173828d04f2080c7b4819d005a003421a84c31e390b9e01c83db08d60e1c1b28223045600b4006843519ed06ce19b807102c6336a09fd0e1083a139c28784d281370bac0f14099866e078c04c809b027e06cc03880c105ce0bae384870721d50b9e1ce90f503fa0bac1fd41eb8e1232420d9c09903c61c2438380c5066e336c6668169117904fe062813e8133031404c813f80ea15c40f584f520a902660f187090e0e031419b801901323ca40b480c10b1102660f1870921161c1c35a80c5066e006401a8033013205340ae814f19b601c4173849308fa106c5c18137027e06cc59f8618827f04fc30c839d07fd2e0e0a6814f0cb622f41ce83fb03fa4272173c14d196a1c2438382e7009610d4252853309e213cc45e839d10250b9e0a68cb5029e1c2438087070016082417388bc9487) (ReplayFast.packedGroup 6 0xbf2278c0ab0eda31c455687db1a8a1d545d487d916a2049c08e8ca90bb21cdc2978cb5093a093468682cd0016006c3f7847d095112763ed82ed1a6e1f743ec849706c20ecc45589c0892f29748768eaf0fae22d467d8bdb193904a6654849d174a125c00587f3049a2c52055c7db0fba1f64406880f0bb23514055802b062a1844303861509e20bb40948af1009a1cf45c9498393060b3a39ec9f3196a29945188a6f13b635041558e7282531f6c69b87dd0fb20da42ec8d4502520a64138c9a714ca28c453782710d8219945ed8a2a844b1cf42d9412982522e4c30c83a6815720344078129005a0b7c12887c9044a37ac055861b0b4a3a92055c7d920da02aa6a2c7650dee280a6a1c6f91e6534fe21f869883b7076c14e439f873e31ba69cc169082a40ba1cfc39f1f6d34ce14890729a3b05a42d6866297bf19c446781770d492ad61ce8d3f156a2aca568cedf17be27ea3b0c76115a1313e69b8d1c95c3002c5704b6d873a2d443dc8c4f05990e8e4068d5d101d0bee68d83a3074a2ccc637880c83df0bec3ad8edf15f607bc0948b6c9a37203c408877118dd01ae035800c891b123484a4c29853230a2686c335204d342e1ff840504de0a72681c33305992ad61978ab495a31d6c57d880d025200b412a85891bfd1d863b0880d01f32b4427a80f899fb15f45124ca38a3a053c01c4ac1958221fa5cfc5a1016d213618882f71bb51dbe3608853109a30da04dc09b175a2962228c7dd12b609c204dc45107420e7c3b786fd01351dbe2288b9f071a27cc6a08b1f0ede29343128543143e1f643ee880d15a229bc4ed84f508b6459c34c866d130629d2228cb9f149a18942bb855315f629d46518a1f15f61f644078a6f0eca1142651cb9f149a18942a18cb50fba269c3ec89db1fa629bc53d86c71256225c487833b194533ee5a089c08a8300d42a048ab94ca29bc4ed89a705ea22aa213c82f084e20c2455c2a316f222ac55b4cf785561a7469a4cf38e5e146c3994ce19bca0d8266fc073025215ba66ec5a9066a01d406c4cd98bb6293265ac709196a270466c8a310b4a02da66cc553053e154c3ed8709196a27046578a59149a34dc2ed87dd194a2d0265ac709066601343ed89f314821f6465287dd0fe629bc4c489db0b4a16ac692807b174e34dc6a08a650cca32e2608cc111a6d32be2d580b682930d941af814907b1186665a87db0fba32bc14f8619009a27042ec8b40995f28c414f85d90c32013465a8caf0fb60bb438287dd194a1f644ed8a4d1382287c5208a6f05462eec60488fd14ca04e45698a74995f32bc4144c399626335c5fb873718722a4266bc919162640b20b6c66d05461fec0b64cb5853e3772657c29f149a296414f8ddd196a02bc14f85d90c32013465384f9071a32bc1e289c10fb62d0265ac98914620a7c2ec86190fb2329c27c838d0672186c0918405053229bc65287db1a6e290465a89011252287c6048d43184a29ea65ac57d143d32b64d7835b1365327e302807a80db16845a7856f1b8a01b260ac2a3182932765378a0913b6269c10e89f29933150c6b3855d1e8a017c02b8ea8990708ac1b24c679eae01d481184410ae12e363378d6e969f3f7c81a4b3d8d261a440d68b3c964f01dc307856e91c7095c0d847b19ace17845a746ad87920d7a13acfd904ea11ce1e4803885d311cc17486ad18ce2a3a174c39d06560a645a88b6902460ba2356c32b164e06ac80d4473873a0cac2398b8d059601ac0d58a8f16a2406a239c39d06560b34238903916850c164c4830513b511c619588e509ee13b427984f911c6320c1ce82cb1146067400687b1083a007423884730d5a32b401c8c990fb2261264cc1611f6a0ffa641c8e509ee13e4471832b1906074c0ce8c890fb243aa644c6ef05320812641cc8911ca13dc276832b001a1ec46418075059200743ec90eb0dde357a644c8e509ee13b419582cd059601bc0ce800d083a1ab43ec88e509ee0cac45184ed0f6213e42b582cd00de0b2c0ce841d08e600746568471007232248754c9190fa056a644c7d922ba16e2472c32b1a62408c4724c8386560b3482a8ca918f313dc2b94c6780520b7c08647f593aa1fd2273c78f0eae1f0c273872c97231d5c29b87be96ff1f7c52044759ed626220fecb7f216643ac7ea878f0dde0a644308f1f196e1f1c3a98ccb0eb214c40b38b9103fa1f7c23a800b08362b6c633803904ea2cdc5b5801d193e081a633c033170608b25c8cb7f21d63f54859878f10c2287c53f86ef1e3e1d4c53286d51996059c14c87c70a621d6465b87e1150206e40eb8039170627cc6d98b91073632a4092910d0fbe11ec39a8a410ae63f3451889d5167e339a5c8c9db05324574200910d07663a6c69a4b83a0160f242004b7f94fe2dfc3c786ef0eaa252478f8a3b18de3d1a5bfca7f208a38ac75947138e0a16a43ee801d0e26082a5aac7370e8e329c5404b419a4a29040f28aaf121d2cfe51885e1149924563cb87950071211632f865d0a7216da301c91510890c7e18f832f0c0528f62d68019147905fe0bf81de966f0cdc5a043978a92126209fc13f1666184c1cb88109643277487e80751df23f7a569c75b14072034348862789ea189a4fdc8110c262aca4c8c9fb1c3226624b9c7db05d9180e51b89ff1c6a27a22f7cad314f5150601b83d88463)) (q (ReplayFast.packedGroup 6 0x262207ec0d1009a020402887030e0a35145138a0b132a27244bb89e10cca0aac1d48c8a81a3020402887030dd61c1435c80d101fa40245058995145227244bb89b103fe437c186801105462d143ed862081fb01443758a6f1d5e034404081230252014438187050d72199407e8a0b144626544bb89b113c207fc86f830d00221ffc56a40fd81a2199475781230252014438186eb0e0a1f6c07e898d139a270c0a289a881fb014438187db01a21994757812302521c1407e89991326265c4b5898f08b602343ff8ac081fb014438187db01a2199475781230252071407e8a0f141a277c4d78975011a1ffc17a869d05c103f63ed80d10cca3abc07e896d075226ca07ec0510dd61c0c3ed80d10cca3abc09181290e0a03f44bd8971028b1ffc5198b3108dd03f61d48a4081a3014438186eb0e0a35144db899b1426296c4e7897d0fb60f4c51b40818246014438187051a8a154c10e80fd01a21f7404080510e061c1400f87db02d20cec62e85af0f7a0e7c0a78d3881a3087402886eb0fba02042a981290e0a351406887db067634dc0a2880f045e2032068cd4500a21c14381812301a20876028821d010105163b587b9163e33d2040c0510e06287c0408145009a048c09480510dd61f6c3ee8fb11a6e29044ed8a6f13e60aac18d40818fba048c09480510dd61c146a280810fb634dc7858224843b0cbc1ce8b6d101d048e09489730fba402409480510e061c1400f86eb0d723514598821d0b521f6c091893f0a9202045228a0f133226d44e68a470af20bd4274421d9662402409480510e061bac38286b91a8a0a0c3ed812393f228dc50689cb132e28e44f1821d0246404c4d942838faa1f442a48a0f133225ec4e683a9148d09c65208549149908be2ec836904e107ee52e831f119d05166a28a6481031f6c0404123916224a442088ad123219940e28fcf032a420c240890c810304a402887030dd61c146a2812320123abc0408a13141a277c5078a1514ee15243ff86650d39020609190090252014437587051a8a02044cd89e9146e273c4ff8a4514b62b2c22d88b31592225c52e857d1e8e183452740818246402402886eb0e0a02044f189b313f2272c4cb899f1471020609190091d5e014437581290e0a351404089b913d6291c500844d076a15243ff836b113e211c4648867069a29741078f470eaa1ccc2ec904a8103048c804805102521c1404089c5135226344e189cd0a921ffc51940819a8a01443828129024640240a2845b0cca3f3c4cc898f131615243ff8080828b249445081450a9226d44c889e4828b24ac44b8bba8247014437581290e061c1435c8d4505da048c5108a271416265451489c922ca071422d8a351201048e1178f070bb201443818f0b068e04a41768123015e1bac38286b91a8a1e944008145142626bc506899313ea271c50a8a1105460bd40e283df0cca10c40fd88a5113e229c55f88411252219c4218b7905063d4438c8fe50ea107ee218819506f20dec15f8c3900b622343b74145845e3c1c2ec80510e061bac38286b91a8a0bcc4db8145133628dc4e789ff14b6323417a845b11fa24044828357162622844708929116a018c711837920be07ea179c22f1e0e176402887031e160d1c09482ed0dd61c14400842f20d223bc47a88f911f62afc454858705e62eec65683df132d0bce028842f02521bac38286b9137228044ce82a31b060de417987370db213541d1431b8cca116c6048c0b0bb23d1c18f422f9a8a014438286eb02520bb4112c9c114ca27cc50489a714de3504519412980a21bac836807a82470144382870307c102ae5d8860d063638b2054c03500661e8a028c12301562d44054881118b20e8480a8f070eaa35143ee80510ade16942d483e080a31f7475787d914ba43b43ed805105da1f5c45a8c9c824732d4055875501523c1c87690150fba3abc6a2876d1022316409187d914ba1f6c02882ed10fe225c094836d1a6e45944d68cd90e7904a6055875501523c1c87690150fba3abc6a2876d1022316409187d914ba1f6c02882ed0fae22d45a883a11b52089a091c7d90ade16942b987ef0b52007477b800b151502a6055876d18e22ab46a2875517521f6c05487dd0c320bb42ec8d450fb21cf2054cd4501561d543b68ba9155a1f6c69b8c7105da04a43dd8b51024e048c08e8ca90bb21dac39b87d90fba08941668f0d065e1fbc14d80371e4a02a2112ca5d1a6e0bb42ec822f044a0c7c24b88cf10c621fc3db8db91a4e23f455f88431cfa1a0488c9164844b17647878c2f17360892117ceaf185e2e6c1b0822586ca0fb41e4822f0fe6001c05682250b6227044d38a6514de24740f243b993e60a944e0431fa03e27b43ff8a4885fb2fe4518412981562d44093876d18e22ab46a28755175232a42ec876b0e6e1f643ee87db1a6e0bb409482fd049a34341668d030152002c00d87ef089e0ee217ec1290f8e02ac3b68c71155a1f6c6a2875517521f743ec8b510246047465485d90ed61cdc18f849d0fb61f643ee8db905fa1e8c5cd8c1a863f0bb46a285d9063d04a6055876d18e22ab43ed82ed1a8a1d545d48d370fb21f745a881270246047465485d90ed61cdc09484f10a7602a417e831f8c321cf217ec7db0fb21f746dc8b15080a15047878c1a8153013468682cd14620c7c0548a6f176a) (q (ReplayFast.packedGroup 6 0xb32032c065000203fa058c455081e39c405884868ec318a4315885e8bd717ac58d44ef805a3f7c32c84ef0ad507be0f787609097178464c47f18b421fca3f7c5490c56022c2bf47bd8a3e1e8a133c6a504ce1a82061c0c319351ee614c85391f751ede7298fde8f6b1524542476f82c21ed429b8b828ebb24545a586b68d131a244dd475b8c7644123a4c7c119d21e8a39ec2971fbd1c6648a8eb7122a00e414887c081970ab40654701922a1f0a375c5ad08291b6658982d887970f2c1e68038853b2c4c14e469fa0460ffc1fe81670ce30a5c016464985560c0c1f246218dda14bc3df44278046139426e84271b06212a30cc6e9009d185e3778f1e8c2b168c2b6461182d22cda2eecbf70aba370461e45c5864a1fca2d9c7db0b65161e2d48d548a5718342d0856b102214ac406457d8bb6149a2bcc7d30d3e0b822bac18f097239ea2a0c1690646100a29ec23d13f620340928a8e8a771f3c0318b848a470c841fe4515853214e438388610f921d543b2876d16a22ea4289c82302ce14846c790470801143e5ab8765163e361c40a81a918dd13c6154805b057d12e63e687d10faa156224ec8890399109e6db86810cfe063c213448f855620cc417885f2102123a228c5a30ade3714034436f8c163f7c32488c086771ff41b742ed8cca252a14ec553148507fe1518ab083f719b42ee41298d761d22080cc69147501be3f38eb2801b01bc00640f181e20032075c0eb001903de07b800c80d301a4006403b80760032004c0090201001e0038100814f001c05340ad800e02b208fc60f1576047c09441db80e6183c2ba40938c56024c6ca41218ea61d6c036827f02c604843ed90a30dfe1f741b682ed219629bc2e38a4d150228c452085e11382276c50f898903ca116c47788fb179904860b185230dfe313208bc121022e320a0b1c7dd0eb609fc3a9816321462c54496416382c612e43ad806d1fba09fc3af88e70eba1d4c39b849d02ce13c45378a81138229344d389db05fa28c450f85e105460bd455b88ad1626257c46788090ce20da41bf8d0b19320cec4c441638eb61d4c85181db02c6150429d83b3097209fc03688e70eb6059c0fd8a31053a32a40ff8cb0853b1d4c036827f0a7612e40ed87db07661504473816703f61d7c3ae829d06d2144c22886230cbe14f428785150e6a3bac570822c88a31f6c228429d88020a74289c037006614f45f641fb8ebe1d743a9900b192a10046b6829d1c9209ac88a873483b7058c2a0853b076612e413f806d0ebe239c3ae875b0ea607ec80581db190a10020fdc3b3146207ec85181671a1607fe1788a8103fe29320fdc701024215e420187f1214607ec33185130cb915e614e8037006614f485186630cbe165432041638ea6150400f83b30972239c3ad816306760ffc0928e65214515063ad87530a8216ac85145418dfa09fc752453b98c2148e25c875b11ce1d743a990a309e3183c2d081671c7512e63ad84b889d306940c244b98ea6432a13fc8e70eba1d6c3a984b910ba09fc25090cb20460f5e20283d707fd12e63ad8753065e432a24ec75b0ea6428a24bced914b101b63ad875300da428a249c5eb178101b63ad875300da43aa240c9ab08df01ac1664391972a341c4f8407d872200e2036c75f14d601f4003806d053d01f6473807d0fb201ec03b8492872340341c8407d91ce1f6403d8c030926239c08f875f14d62a743ae875300fa37d42d09050889b07748248ade87df10e429143ed878a32ca1f2c6d71f710ba61ce82e9101d0f861ce83df96860f7c684861a87bf2d0c27c880e87af09bc81941358606254c4a680f312522a5447d8f911f9e024c3e887d3026a36ec661885e866b11c452f42d98fa6116c2a188fd124a0d6c57a858116de1a94315804505b2099c62b42e78efe3e5a0a0c7db067605a462e84b907ad037603a8335003e03740a087db127e111c4518b7d059d050666e83350b52309c0a082e71b8e02b21dace11128e3bdc39643a58546199417a86c11aed0e8e0e282f50d8238ca1d0c38710ca3e3c8198404872b17042df810708162a621bcc379072a2aac6b243799022185c5594359874a0b3219ec2a3032a368a199c3570e0a0a7c2d087f3053e0cf4199835886131c1419c8ec705321694389803706110d7619985a900ea3c9c84b85c5059d0d5e14f822f0ee60d5a1acc493193617e46d64357a146432c2d08c9b0672030c3f9431f922a1ada18dc40507fa050c771422f845e0a7a179ca7b054229944ea9088850729d44e08a7b14ca3a244d3422f845e317a10ec21d219e43b4117c35d053e0fc440885a915520d641f7421d94ea1fec52641ff9312270474989f283f742141fa870120a105b666c8a308253414c32e412393b628c4526898905fa29d44e085db02d903f60a6858a81a312d442840518fba0142040c45b07ca2eea028c1fb010201443828d450e06007c06887db127e1bac804812302520892040c1fb01fa020409480510e061c146a28a271416288c4ca89c913ee1994645845b1f9e2b2449589e1112e3c2c67e41fb81fa0204091812900a21c0c37587051a8a1f6c5988a271416288c4ca89c91442199422d8fcf124a24ac44b857d144a3c2c7158fb11d5e07ea07ec0510dd629ba068c08100a21bac06880fd202628a207ec0d1202603f20a2ca410752) (ReplayFast.packedGroup 6 0x1b4c0b541579312006c4ed89a70d3605e41a38209044a1c0c5cf8157170e28c4229865314c9089654082b5170e1e0a104c05100aa01320bcc69b0b560ad44f981791502014410e804d170e35047158225036905e6400820913e6276c4d38179170e2994798843b0e6e29ec52b8703173e41ec7cd41799482276c17a81c5056a0ee44f9892d07a622b450f88a1170e2504532416382f201344e0824d044a1bf422281630d2109366a08fdd06f227ca112ca6514de269c504804d219618341bc853d13e609c451941b585fa08920b5c5ab0fe605ac1048be9162905ae0da816a843b0fc403d416b82d614cc2d58179043a0cfc89d90ca84770f3c1af421d9952006c0b5852d0b5605e43ec833f0fb60874254847d0476365c0b18d1b0ef108ee0058ca9049a238c1688f1b0c1a432a10ec7d9195214cc11d821d0c3a09fc4fd844f092223a211dcca9001610e421b824d11c63c6c168421d8fb2087411d82fb174908762968533043a31840b1807b1e2e187a10ec77311d20dc4267891082d716ac0b581b58b5606d43f94209a19605e62d587030fe605e40dac9dd162905e629c87030b5605ae00d87d90fb605aa066c29f1fb9030e1518866809b29ec53a80c312c6246c06689c102f2082450f8cb5134e390453286fd195e01320bcc7db036a349406689c114ea030c4b1821d0fba05e43368d50836b428c06689c1150229ec0618963123616841048a1f2196171c4d381b5016d08263ed8a410186258c4938a75094a29ea0bcc87b13b504fe2298bcc819b030c4b2893312c6249c48d8a7514f6240410e87d90fba1f6c53789db148219b461286c7143e269c65a8ba715022584532835715b203344b386bb149a0a3425b823902e20abc48340c394ea29ec480821d02f228c410485a1027e2994333828915021dcc14187d90fba1f6c53789db0d760bcc4d382df18261d8c49280c3123209c479c8ce5030e34044f942f382f228c410485a105062c9c3ed87d9027e0ccc13882df0b8e23946ab802b0c4613ba16fc28921950a0e09f82890ee605e451882090b42270453a80b701861ae43ee89db054629943338901043a1f6c3ec8a4104e229bc14184990e12287a144c13f02f228c410482890c1a14ac5f586510cad0a261048179146208ee3068beb1c4a2fa427b82de827f082411d82fb0fba05e451882090b4208ec4e080b70dfe04fc3ec852b0bdd08ee0bc8a310412168410e823b13821f7405b87d909a61bfc53787270fb609c211dc17914622d8c10485a1169e432c1cc81ad21b90826851804d94ea29ec480822f0fb229bc336804d134e32d43ed8a1f148209c469b86c518950136537822f0fb609c40f487dd0099022e0458087151105e62a981790476428c3ee87d905fa29ec537804d196a287c3628208809b276c53a8a7b043a01344d3423b82f208bc851404d8e4e339402689f284131f6c62741798aa605e44a38a81149a0bf4104823b051204fc37286ff0fba17ba144c2090aa629d453d8901043a299414489c1064a1f744ed82a305e50c964808a7b04120a2410e86f10e12239c537428994ea08740268289143e1bc43848c74851301344f98667177a10bc48b891f125e210c56e8e5f0aba084410a84d9096e178c357423b8aa60bf41048a4d14ea29ec480821d0512287c3ed8a41047604fc3ec82fb14de0ee433686c5072d0a263ec8caf196a27043ee804d0bdd08ee5208a7514ca29ec39c89010475082653a8a7b1202087410487db1482026c5328739064a08ee50f87d91f3229ba104ca7514f6240435c820914ca1ce43ed8a4104761bcc3848a6f1f32287a11dca7514ca199c53d8739043a269c3ee89db067a1c2c4e0420981362e8a0bcc55314ea29ec480821d0e764324104880906d20a7c52682fd05120fec35c86e50dfe1bf453789a7143e19b426d8925162624c468980cd096e12c411d87db14820e5c2af817918c5239e3ee872689b719b46098da687f7154c17e87db07f623bc49184db0b562e1c369c7631381136e3ed8a4114ea29ec50f84a5984a35421fdc95b0aa607942af89c100a64422144c55321920a7c17e820914ea29ec39d821d14ca0a244b583258cce171c2d589a70ec61fcc36989c1064a0cf44ed42898aa6432414f82fd041229d453d821d12da29bc4b8870905120c9419787268513432410483690aa60a7c17e89710e12269c2d58a7b14ea25b45378801043a136c4c4801b12e60a241fe83fb0fba442416589db02323d8473482ab06ca27ca1fdc21d13821c9c1b983c513e50a262d58709134e29ec53a90c90412154c17e896d14de1ae45328a4d12020a243ed83fb083e12942298cbb124a246458988e687f70fec538428982ce0584299852d005a0a2401c4973880a0ffc685826f0056009c30f865d12e6198a26dc169080a0ffc685826f0056009c30f84db1a3a25ce83d81510a5a19024b8ca7b14ea25b45378a650e762ed450f496d94ca154c378896b943e27545d98bbc8413154c104494b806e435a4a3c22f150124fe6fc8f7511f924b6520913113b524766078abc92031f643c048e79ace015c02f89ee8f0329ec3c08a6e8413178410448a38fba43aa446c6770fce34a435e888983fa29ba42ec85d17362cb242ec0fb15852146365813917e90f5e1ce83d70595115618b8011160903fe16781ad1cda)))) (q (q (ReplayFast.packedGroup 6 0x17e45858a3102ae269a10ec2170fb23fa210bca7b104a1f6453f4157950206ac2ec8a6b046e0a5c3b487c10f921c643c7876f0a7229d486789f3143e0dcc600894f1626257c4508dc110122bbc6c981570e8635fa0f5c6ff009d06ae0f5806d035629fc02687750fb2327a0d5c1eb035627040de87e70c3225bc10b8a6b03dd085e0d589c1037a1f9c30c896f15021da485441ef8fce42ca0f5c1ab138206f471381a9155a29ac7fb829f216506f600789a7061e29fa0d5c2f103de07ac0d681ab155a29ac0078eb302b23f5c0de8ca90b1d07ae0f582d283df07bc53f81f18942003a0f7c1270fce07bc0d6802d14d613e427a8eb302b21a420f7c2f1059607ae6548e26837b3f5c78a8ca920463f9c713417993b60c0c4d3416d8c962ab43b8862682b31b8c02741579626157446784e30db90516377804e822b19ac087c2b110cd042e41c885310f220cc20580e6820b042c08780be810314cc22184ac801f020400786fd022a013456981052146045600781151382041404080ff0fb2014452c87dd17b61f6c63089db13122904518807b1a86023452690231d6a442447e8053053904560288081020a04545048b810fba2f6c3ed85a513b626245208a31092e30445e7411580a22a04082882114b1003e040814513821f6408a85a502b228240ab80510e062a043ee837d14ca29bc33289a70d8206544ed8f771622229420f884112520e8c5ec800f08a612a20abc1591412020408a85a514ca1f6453789a70d8205144e08a7b050a055c6d34159810204542d2814513822e0402681591a8e2a020acc081028a270408a85a51702041484f411594ca1f645378665134e1b040a289c1032a02040828a59146201ec526816d05fa03fc0ac8a8121462f6c4c4830d0bd6045415482a718a623d447c843108522afc45488331bc201744294159820a03fc3ec807b05fa28c44d38a65028a27040288e0d14f61f740ac8d4113e6014453d87d9028a270453287dd075a2d541d988aa82b329bc33286c1032a276c06182a3038a156419e888b03e224943d48c12828b1f640a281051c5e05140828158828b1f6c0828081028a2f6c0bc4145865e29945378665134e1b04040810513121f744ed8301038a05142d28d5902f329ec0268ab5103a2a020a2ca41011a29641978a6f1462349403d816d08be34dc2bd8cff1626233c65c8ac5070e27ca040c7d9134e287c04089890fb6051206ec6cd02f1020608289a70fba276c04080dd13820bd40de41a3834600b20dec1bd038301340a08828837b014429f8e2e81031f6c3ee89db020a287c52089a7146234940e08051092e06f437b87d914de01ec36681c508b634dc040893f0cda107c6f78a74837b01445408a41143e06f452c41c19462296450f8a4114f620a4851809b045e29940b685271aa106f63fa88ef11f61f64537807b03d503fe0ac8e2e80eb01d407f415980a220a20abc1c505ea06541d28db08283351c8514105934e055c50f81bd0fb229bc36681050fba03744c487db02f104160ab8a1f134e041453d81bd0fb229bc36680511502007c4e08b9f0dee29940ca87db1482116c0ac89890fba276c0a08bd9141224944508f76837b1f640de8a31020a29ec0288a8102ae29bc03d8a4d0bc207044e087db03de299437b80b683df287c4d386cd15d9030e06189da83831f6c0828a7b0fba28c40288a8100f629342f082fd02ae287c4d38a6f0d9a29040bc845b1312277437b89d5182e2f620dec157143e269c2ca85af131205663ec814594de1b343ee8178820b1f740ab8a1f020a29940ac87d914de1f6c3d2804d028a269c36f801f02f2262486581418b4205020bcc9db148205e43e887d5075105663ed87dd1a4a055c50f81591312269c36f8d5102f329044ed808d08b607145e6845f120a1f4c45a892c82b31e94026810514ca05140ab801f0b5e1f740a087a5219505165d581ee820b1e94026871702ae287c4d386df003e190c0a28a8100aa38ac4fd8ad113e628241b489c1050a06541838937114a227c4508abf10822a5442388c71d720c4c0f889890fba16bc3ed89db1b5229045ee81bd03820f9c041809102aa03544168837024a21f444a83a702b208dc0828217069505163ed87a5219219dc0ab849f0f4a432433b8145043a0cbc680838722120e847b0836502c2046477e8179193508763d28145068e200433b88a30fb21e0a0a2c9f302ae287c4d387d914de19943ee89db055605120dac41f0cee013450f87d9076a0b9c5374179883e1e940ab8a1f134e1b7c3a388010cee16843ed8a410fb229bc3878c0d08b6245c4918bd90b8a432a0b5c1611705058e20f8677143e08a423d877f0f363e5c53741578fb229bc4d3817914ca1b0433281570e0629ec026816313821f744ed81c515a22a043a3816b065e1f6c52081b513e60e44155821d00f628c417e8a4d051a178443389631012245c1b48f4d12cd08765908989125a22b448c88cf0cfe09c420f8c9a836b16ac1978d011f1e0e1c1d08f6122120d94356816902323bf401c85f905d505ae0ab870302c627040268ad12195058e0ab8703009a05e43ec85ab056a05ac865821d00aa058c0da416b82ae1c0c0268e2b0fba276c53d817914ca1f6453789a7150210ec11241578fb229bc2d5816b0ec6256c2e28157138105e62d586fd170e) (ReplayFast.packedGroup 6 0x262450f81b90506276c0308a310b1a29040468f59116a255c83f8a6f03ae2b8c0b3820f01be1a5c2b2805302560b9c01c812d1b0e1cdc40481fd14ea22cc44b8e71007e038445c82ed091e008c28485bd06750c1e14e8a7b0112299437d83730ff224644af82af030e01e453f88a1054a0af41898a1f00a60a6407081e911722c4c0b483370c220bcc10283b31696097c0a681710472035c0cd85a30b2e22145188d251e8a215a044c3730ff224644af82af030e01e453f829d14f6228415282bd0626287c107803f053203840cb818f0daa0cbc0448989066e1844179820507660f2c0dc89db1d360b72044c2a50ff201e4157829d14f603840c788a106e60af4107803f032e0cbc48c895f030e29fc1898a1f0daa0a64057801d0fd20834103894d064206e454a89db1eb20b741838089077a0cfc520431380a60a643dc870710c21cdc64b8809131217640308a31042a167c532856d228e107c48a8ff914dd083e4508373054a0af402980e1053a29ec03c8a7f055e22e44af89190ff20d3c78983b3041e05c413182390c222624737806114620c4c0b0832f06961ee443082150b3e1cdc48a8a65101229bc2ec8ff9083e15b21a5c1670766184414c8187143e0074106820706420fd44ed83bf060e29042c6833f14ca2d3c3ba825a867f06e436a87e912a624a46b981b316990cbe0f489190d72051437d87070dde2934532832f143d0c4e45082bd0c2226240308a311cde014c14c81e912be246420184010642276c1898a4d064a287c17686b90df61bbc532832f94de20ac5c68be115310bb6192829914fe061c176830714810c963dc8ca906190bb62c682ed0f7232a420a42ed8532007455d85d90c1e32a44048f1f0efe0bb45718a6485db29fc33b82ed11123452189c29914fe05142fc830d060e2904317858d0cb90c362cf8414860f262404681e9030e287c00e820703723d6445988b5112e255c73887e9105a1b544f340e1853a29ec03c88b911421fe41b98801054a41ac859829901c20af45e4810713121c341a740e1853a29ec03c906b053220048598a7f11720ad41788311221a262416f83b307962d9c17980e1028a2932175c7531c4d0b066168808855f01e445087f906e60a9462a82c100a60abc1758a7e851b17c42ab828d10a50bee3c78a5085eb034c06b85ad003d0bce0b482e722c10bae40090b320d60bc415a830f0622269c8868989053235ec16f816922c20f2c17381450df61bbc1388a651a7a29ba173c53119d21f1c6758ca9117d0b7e14c8540855f01e4854429d80f220043d290ea851b381c46741ab8ff219d43a281aa850b1bec78f42838df60a64190820c835722e46b8871d1a9a0d4a03cc1ab00f20a143fc82a50506003c53280b70de61f6c53782711a7906ae03c828512be1fe41b981ab14ca003c5268a310bc220243a38a7b05131c14143cbcb0fe506ae03c82851626293451882fd0bc22f042ae89890b62275203cc7d9050a29940d5891914de01ec33282830ad601e405b4283914220042d090a30b5226242d08a590506003a142c8a110020a14143800f0fb201ec2d085a914b226248518283909a2bbc410818705062822143c2850ff20dcc4af8b131002003c52686ff050e119c404909f1c5e1cdc61442878b4216542d78a310bc20792142c00f0dfe02da141cec70e0a0ce414c85a90b4a314210ac4450b3e15c20f9c40d1b3506ee27184e1101105f60f4800f14fe0c5c3f4894f11422f246b4895311c225340088df710a6213c44d88eb02fa29bc0dd8187042906ee18b87e9129e22846b489531082004463b8d2b03e62f1c41681bb050d085653d86e31b0e1d9434b8a81083e206427f417d854a21442a7821502f90876148816922c2100c654904c841700ac013861e83d7103c2df8df909ae104c281843311a2118a0d5c1ab21e20a7a0d5c29f0fb206ac2fc8051001e16947638e2e8357013c5328a6f0cca1f740078ff7052a17e4028870513b6287c3ed86bf02da06ac4e081eb0b0e38ba0f5ca411312007417b808d041606e47b38be483571c141ae801d0f2505b65e5800e809f06ac3ee816d21d6087453581eb14fe013c0b68a8103561da414a893519d21f2419083cb0caa100a10ec16d2165085e795855c83d705b40f590b283e31b2c3708a1f188229ba0f5c16d0bfe07ac3ba90ea83d717e45188a6b009e05b454081ab03d627cc10b89c107720dcc83590eb052e33a41e589a714fe2a0483590eb052e15043e4898921fe14e44508a1f129e30120f5ca6b009e05b40d58a81215241ac14b83c507123962027c16d009e1b94225416d835605b43f0804e8357055c02781ab02da2a02027c04f03d6003a0d5c1ab02ae07c4854807b009a3fdc03681a91c4d07c6400800f21d506ae400815703e206ac4e08f0921a506ae0ab81f114fe200453789db03560a8c10e90b314d60a5c3b487c90a72287c36487e9129a2a545358769052e1f2432a85ff02ae29bc4ed81ab16162b8c4d38c2107662ada0f8c00f03e201ea13fd18d007108764008157043a01ec83542258d96269a10ec5f91c5d055e0ab87d914fe087451d416d955a05b46cb421d82ae1f642fe8fd483e33fdc3028afe82af055c21681f12166085e53585fd0bfe06b4713806d0eea0134875415793b62704151821717421b8c3ec8a7f043a)) (q (ReplayFast.packedGroup 6 0x3c7a0b8c08d05c20b8c3ea813d17fd05b61c68cee82c714c401c41598c163972091c2990245051637d8af282831ee428a876b163d048e19b8fc2824303c401641118bc22ff207fc5a3206201cc5a740e9929e378a072c6d50fd103865d78dea819b0e745a38b6881871bec5ab40b7873e1052058c6231d79026e1ce90bc811301845cc407b8dae1fa203ccb1f19dd01b61258c6e80cb384c0df8b4d0a16118202ac32d22c101361958864801f003c032804d0b56171c65a80b72195013602a804d150201b400786ff04da28c450f806501360db43ee85951312276c52087d9094229bc03d89c108b629340308bcd155e359a026c00f0dfe0144569804c80ab01b44ea8a651462287c032800f0fb61f645208d2514de01ec35f8665149a01e43828a7b009a0224540805515a227cc1dc8d41210e12643d38e7e811317843a38f9480f329943ec8a6f00da1f6c6928a410fba276c0b68a3100ca003c1b68665143e1afc22d8989003a02345e6845f19a223f2036c06d00ca030c026824d00f229ec2d08a1f001e1f743ed87d902da276c520827114de1fcc22d86c50dfe299433280b113820a8c24c887f0efe225c396872f179a38444c4856b0c1a3f7c540824b048e0222058c7d914de299433280c314f6287c36287db1482116c03682710fba276c032804d049a01e42d0800f17d22a043a380b1036a0aac2b589f308f23f7a061c0650b4202de144800e813705b43f9407980da09343ec8a1f00da29ec03c867705421f6c5208271013627045378da700f2199422d86770e6e01942d0800f01620aac4f9820908f223a4118877c8163219c43f8917112e1a045e6818708e9026e03c8a6f0cca116c39b8065001e1f744ed82a31cfa21fc20f889717d62f343068fdf1952262454082530113207c8b48a0880f3299400786ff00f20192036c065001e01b453286ff00f305b43f8406d80ca326c2fc85a1001e19dc1998e11153a3c046f39003007229040b187371e3214d2032c06500da0702032ca310fb629040078065053e34dc143806d14f6296400786ff0e121bcc5328a1f11ba29ba036c065001e3b1c07f40658fb201942d285a9003a003c07f833900da0a64503830904f61c4a036c0ff00da019607f800f00f232d40668a810b6226242cc8d25146229640328a650112270424988ef0fb2349453786650fba030a044c00f067232d424b80cd131234945208a3114b21f643ee8a6f00f6276c3328a4d1a6e2e5c65c88fd13e62c4c4678387158901960078079196a2a040328ba7138101e6518800f01fe16cc2ce8a4100f2026c54080650942270203cc5b30b3a290450f8a3114ca01e4028829f092e34dc6048d5080f3290450f8a3114b229ec851822f0fb229342be8a6e80db0504026406590020ad437f87dd016e276c151806d14b2427c71780650fb20a6419c81210ece0ebc53787db219e29d43368079143e1694652807b024501e65208a6f06720a6423f845b00f20c2413e871280f3290403d8d251a6e302a036c7dd13b60a8c37f80b710022e1c1b685a10b2a287c4c48a31019a290469282f7011a2f4440381e511de1f6454a88fb10ce29bc2bc8bcc80cb200437f909f185238ba02cc7750ed245ea011c7f906e62004152895f114222e403c829d055e061c53f8a7b0046269c0de90b31d96062415e8a6500a60224032810302222f246c9810700b21dd4404898914620d3c78981f102d2168c10a82631c86287c00f8d87149a035472d8a6f0106276c5c681e3038a0efc41988b10366224c494817b0d49019604488a106e60a9401181bd057a014c03c8a7f134e3b2c53282af0312360440090b3053a29ec0c388b912be2c4c3fc806d01c2215c429889510d2153c46780e5101217642f08a31042a287c55d86e114821fa44a9894d11c223ec074916f00ca02c46a640e980a62aec52082a51ae206440be8dd522822622072c1ab0e9d03862dd81bd057a014c0dd85e510121cdc26f80e114620bf42ae40e1837a269c10a81f1143e007c6c380df131205a42d180d51cb6020c74d81e281bf3624602406d91420dcc1528023037a0af4029807914fe269c7658a65100242cc14e8a7b055e061c4af87f9149a01b40dd80df101217c426e8a31042a390c50f85a30dc236ac3f440df8e860bac53a406d914201e453f8023134e3b2c532829d14f629340ac8373055e061c4af87f905820abc450807914fe008c4d38d81107221e442b8895109e3b2c532829d14f629340ac8089100242cc3218373054a06f415e818911721fe42fa8d7d00b6233c0c8828d0cde29d48b78a6f00da03a40968718811301e4835402380f20224011906a811301e43554023853a29ec14c80e100f229fc15788b90ff20a9415a802305e20c44886898905be0f2c1d982f304be2d9c0a2817104722934072832e80470a7453d82af030e22841b982a5057a014c0448a65060e26240308a31004615bc37d860f15c5008e0448a6511420dcc15282bd060e26240308a31053a29ec15781870ff224644af807914fe0c4c00e828313b61bec14c82070372287c107864301c224c42c68a41011a3d6445a895720fe29bc0fe8d8714ea1cdc4048023031a05d40b888cf0e4a16f48494023855e061c14e8a7b0112299437d829906e61fe448c895f00f229fc45082a5057a0c4c183801d040e) (q (ReplayFast.packedGroup 6 0x1e2c41d893a809f0e4402780fb028e1ac411581c10e6a22447af872909960ea41e783d88383003c1c8804f01f610320a3c00f0722013c07a81c1028e332c875404f801e104c20783e7099a17540278a65111a2c9431183910f9a1f2c1b383611d1e08a420c8ca914d61d6c20e872d1d662904229877f0f1e31245374413801e103c26685d5164a41248af90d2881f003c1c8840f06ca088c869885c881f003c1c8840f1faa003c80584c521662b7c2fd86a8881f003c1c8840f09961cac1b383a91fa9103e2eb800f0722103c22690d30d51103e111836504b21cca0e0c39101ea17240e0440da00a43aa0e0c0fb0382102e00790ea881315742af805f186d0fee155869d17cd092601188ac83030604124423189f208c21fac549229a15fa1f8c4f909d61cc21f5ccc700590f9e0078a7e87c712dc2588a9886170c2c6e843e1855220ca1efc80f16b22c7a1ebc38705a20b3419581b087a70e74677419b9106066a1e0c5390df21f1a1dac7ad0f5e1dac5a88b1f0c26144a061c29901850ebe29c86f90f7d03b6076872c824301ec36b819517e503b6114822301da00e425f84c902410ea61e38472842b08543f443a785320cac1fe4241848234aa1d2c74b10610d2e08c8b5285ef0cac17b42ef9c562bc45a182571751029e472860b064a0b9472e865902c20d2c1f5828d03a21f8c05382ee851b2cd414643a3859215ba1a5c8e505320ff41e5823121350b960b485a302b219ea170c6e915e509ce47d82e4839b1f8c037415787421b9c51881cd0fbe34942dd89891382276c520815715020bf413982e1115909ce4ed8989148202340078a7f104e2704113834b04e50bf647e82e1962622845e188071d7d09ce4ed8989001e29fc046890f0a1204f440c8f4282af276c4c48a4102ae2704030800f14fe0a8c413827311f6243c3118c72839b27041d08a31131201840078a7f13b60a8c41386e70d3611fc52682fd07460e9413988fb0fbe2904113808d121e0b841a585090b0234dc3b0888711b2118c0018409175a073479e83e314110e9637383a11462270417e800f14fe262441389db0546018452683a315022cfc40d8d671cee23bc47c88fb10ea1f7c4e08a31131201840078a7f104e276c52082271682023476a862906960f021d1ca9504e50e863738b5b07421d9457585a520b242ca1d0c6e715d6169482c8eb2833f067c3748fa4823f00a42c6811e81ab1e3c3e1406980d203520a1c29907fa2da478f8143122905de47d8dbb124600c449c878d0d92116c352886702ee072c60288b715990df605a83c286f31b2461143718cca2d3413381ca86db108c33f435d8eea394a1acc3171b190c760b4831d070e0f141ff435791420d4e4a7807a869f008c5fa434b8546099219fc6f9088a167c29c8339095a06a400d43398b3e3f7c6e543338962177c2df432f866e33b2192c3190a6e14c41e5869e86370a648b443138372117a093c1270cc5027e0af809f01b50c2601c85310c6a294a183c19518290bde58688f70886408a176c92f10ce1c8439182b1096e12c41088a9884e723bc44f8d6081ef03dc1b0418384e6060a175c7670b1d0b8e02d8a9a85bf20dc24e42d79582249416b8b4c858b286c19442c18d9603cc3f440d9811e0362157c46d0a5e12aa0b5c7c50a6214dc0b58038855b049c1ac41cb90be221c0e5420f8faa1f3c49188fb041d03560af8fab01a90a861808ab6821302ec05e885b021232420f3c035006611dc00581e6853f05447d1429d8c1a2d0a146c00d0add0a265a8881518e20a5c18d4287801e29f2127c027049d073e0e790be850720cc3b042719fbe15ca136c077113200b2131c6f91b9d0936039812a84733c545cd422f8e8a1d0c4274221834a39d210ac94d11f6254c494820f9ca21602105c2210059082616482c5041907be01591988383401468f41898eea2cf20c2c5851aea266a0a7c5ad0f5502de7ef8aba815b1c1c251406f815a01bc3f380b6826f05a42cd820f082902de05b859b065a062410790ea80df07bc03780ad0bee0f82056c0ad026e07bc037cba100dd04de05687e7038204dc1ef90b2826f1f9c64340ad816e1f9c875832d042a02dc1058533049a04dc1178d1d09d613e42d6816920ee198401580ad0f7e128c6358ca30c82035c0a7878f1a32002c7ed414f8592407405484690d66061405140ad865a02dc10585331a3a182c0b485ad0cc2176410480670d721be411c805301ae053c59180ad12790936196822f016e082c29981690b5a198468e84f90fce0e1c1ff83c90072148431087e48473290441e8a30841716b48118f57042a05a411c841504163bc211cc7e721d508562d681690fce08e410a8ebd20462fbc8754239865a1f9c3188633007208bc11c8b611c5643aa11cc32d0c6218cc01c904f045f16b40b48539043a105205bc5ad016d085629985fb0cb50826104830313b504de2d68169082a04dc1ff820f1f8e0544320418982d20cb432e81891a3a18d429980392046299a107c539026e087483d40b782d2019c19680b707ad082603389a683e30aac68241e382d21baa0e0c5a718cd06ee29c8861122a058419281b59b1e19820d5c2990dde143a0c6c5390df213f20c4c637128905f61568b7681db08ac11180f701da130c016417b806600d411d814880a3014453f41758e0e) (ReplayFast.packedGroup 6 0xa9c1f040e38ffe038c1db461d8a2e133a1b6c4a906d9186e213832f0a791866306859f0c31046e092811b0ae6384429e46198a7238c474040ab8b1a02aa0bdc125023605ec2b9460994ca27cc53a89db14821b5433382ab0f69087e50f86d514c906de35e8a6482f714f46c28534800f087c0db817b000d17ae3128a4080671b5450f400980163a340048033198a05ea263c4c70bd50a36146802c8c0f10dc2b74601801e3ec430046059f62003a301c4c10019180680988288bff05a42d181588a830f140b485410b46396c0ac82970f3a43ea2fecb0307cd14663fd866707ce0ad41dc87b487ab1afc572422b901a204412c849307aa14d208bc5311a422b7c11581170716146474c865e8bf7002c6908adf0052133a093c02d1de20b342198126840b13742e79023052e1d648bb84048407080c1028707003916e680b800c81db03b4546427b870e09ec76283a90b7117e6262872c8a671d340cb8680852731ac0b5414b852638a468e8533163d01f613d84271fb614f4249814b00f9145611191370752145468745e989960ea21c2c5ed0bd20e120e4c785036619bc41941b38f0a1a8c35081c9036517de3c281b30d4d125e24b89d3092517d626585650be9177e7628f5f0e5a132c2628427075200e480580f684f71e6413d404b82d216b402545d7813200d42ef4293a2d220541498c6e89e71cb40ec84270059125e2908c650a590cbe07d900501d90316062817484af0a64197420d80321c1c7a582570419067e0b487730bee1ddc27985d68097006466d880b033e012c23484968bef0a4c12c91688beb173c2f7c4cb0bd713fc249438987120e2c5a7427b89961cb2062c1230e0e0a6413d80c50f2a02622efc707053200dc29787010189175e6378662865f1dac5a88b1f065d175607a853c861f0c3c4d344e987520d8210cc00d164e13a410c8b4e8ba7137c24945d18bb238dc26f452d8a5a14d2137c26f04fa1f02087c10f0705173e26e84ef00591736255851f1e4917260b089148a3714c428d8823218d171e25e80388b8b1b8c38c4277852209dc3e2430189ba13bc33885c483eb004418081f48b8b33a43e483a9019d170688a8aa48b7b03ec28185348b7714c427f865e8b7300e407d83608b6f0d0c1ff45a98ce616a2123c6e3063d0526123828b029116d64de80388b6714e461d45b18df60a640b08b57170516be811853714a516ae07784908837106c6f845a98cea0b8a2d3c4df1019169633682328b4319d4416459d8cda116c560459b86361bec14c8285003a1d2413d82068b33350c78490648b2b1b8c501404585320114644448d8dd21e5c0eb828f0d6e1f0c24686908a231bec3a487c104fa09dc1af41af852a2a9a0bfc3a111b61b8c29087e12016361c0d783c9078e24540bf831f0a221efa0d7c6e31b0e32fc29081af06c203c459e4521887e1a42287c5210a1d0b2e16682cb02320602289c3191a62073c223856b162e1f8c21b450f8a2600b20c0c36517360602266c50f099a00e22c7c80f101a144c58f458789263a8429e45858a9e214a2bfc7fb119a15f425b85be88bb1174214893e8afb23344678e55056235322bdc057186d0cfe36d89a10dc2286219cc5e3186d098e3368787160d076e13181db115d098e19f83390ed2098a01fc6750ce62c4c4668bf717fa0ccc72a803f000915e63368eb081af0cdc202812501ad0a961528c3082cb0594277865a8397168c05540018d4a099c0e5800118ad000e360800282871bbc0a1420f8fa6083a09ac45b026903b67af80ec86671fec1994565804e27422abc5bb0c81154e2dd861e8a7f16ec30d40078b76001a004c5bb0011133e2dd84ce8a7b175452645358ba22932296c6b1149914ae8b18a4c898f131c52645278c022932290c609149914562e48a4c81df03bc52640f581ea293207dc0fb149913062608a4c8a27181c526450f8c762932281c633149913fe3188a4c89fb18bc52644ef8bfe293226fc5fd149913762fd8a4c89b717e452644cb89962932266c639149912f625e8a4c898b13345264427898a293219dc4e1084d0b5e152833a80cb1afc16b400380060192181ca911631050e195814285830c0c16040a78656029a20bc7fd0c91031e20b80c689b312745ec44a38df6285a199c54306650d66370835881bf1b8406f417b8d5a05ea0a7c14f09451156370845481331bd404c42af8dda0aba0edc5a703b50fbe37383ee83f71fec0fd43f786560fda04ec6e70139135e2cf88bc89a7168c46144c98bb62ae2261c02b118112fe3af85d2895311fc34444a5911a0f9a250d10d07cd127e8ba83e6850f3ffc143449d9a520f9a246c4170919125e21c8e6a8927173452644918b9e2932247c5d7149901ae016806b222641540d8400f801e2dca23cc00f108911de007860283fb003c0fe4475801e2612239c00f14a9119e0078cf088c7003c859444d801e3aca225c00f17a511160078fd4868b003c1a2443b801e16d21a0c00f06810d0e0078342886f003c2dc4433801e16da216c00f0fc9106600787108827003c361440f883e3fe2022c207066e0072021cd3b0a920114021887f11961702206c83510d90f66383886e85af19942a487b508b60b5a1e7c023129d085622d821485af233c16b4391906622720e0c533094d013e867804f1fb903b6076872e828f))))) (q (q (q (ReplayFast.packedGroup 6 0x387474885d11021026e518800f06d6001c2a189f3082e0ba44d34007801e001c5af4093801e38ac0f88413023e003c321880114ba28c453d8a411a4a2994537878114ea1ce47cc8a1f0126270404d81291bc606f4188814b131104a653d800f129e253448c8ef31c8227cc4d3832107d9026e4e08a6514f629d439c89db09420a8c814894f12322c4c4508139119e112c5ea84a902520a72049c11f146229ec39c8f99143e003c1ce836b0ff6024c666809b0632014c0c383ed15422b9c4f98917123e0454497886710862b7456282b304220ce2049c7fb13b601bc18287e9129a036447d8092833f0f141d6414b8b5a067c0a5436b801e137c5a141f18fc207c2193c2b9129d07c60078e2b03e10bbe715800e8597150c66741f194f607c4250811f0c8620045188a7513b629046928a651382199c39c86cf05461fa44a7891916262284467844b09522f543cf87fb053b14ec1f041f18fc207c40078e2b023e01bc1b5800714f643b44f98a7513b63494532830505561b3c7dc41f1801e07c4177809a83e3003c715811f06d6176400390ed146229d44f989db1a4a29944ea866703e1001e309800f1c56001c621411f801e2eb408f87e30596003c6a3860d16be43b41ee829d064e104c52e8a7b06f6167c6a583b9148229942a487391cc239f21bdca5d082643b41dc8a4114de1e041cb8a1e864f1f8408fc60d001e0c9c2c6856b06f62c3c223811f16663eca1bdc60d064e16342b5841f001e351c14e84a10fbe104c584844a86d72d0c0074327864e2eb40074355923a2ffa193c2cb001e18345af8d47053a29ec53a89f30942290453289c10a92199c3678ef316050a7614e800e861715241f242cb801e18345af8d470b1e2eb4712825913462c7c2c38c7881cf150c589855f0aba370446687fb01ce109408540e78ff6150c58988cd1b82157c41983e310ee039a162c345059508ce3fd85c30e3e0d5206cc66d01b1083e02f857a830340541c98c4316a233e408e8180801f003c2394095881a02520a3c50d028d038e2a3854512a624a44a78919109e3b4c46a8d7d15d2000a06cc94f119e254c494894d041e3aac06582c481572f541194097a02a2dc4287400f801e0f9a036c5430cda1afc1ea842f176a19fc15985e305da245a007c0d9001e01b453284a51f62270424f80ab146228243aa8717012e1e9440087e9129e2c4c450861f13e60ee46c9830b0fc21f8c5378a4101c6138c3a840e38cca228448c86810cfe381466b8e1d055217646b1406d8eaa01b206cc0ab1462003c07187650b4e150c78589f321da29d450480970c0a127c1dc89c106d60dec537866d0272214443382a5129e269c44f80530fd21bec6328bc716021b240c38327143e1a5429c83af087216b400c80d90b990dee007862701c50bfe2158421021e213a071c0ab1462003c53a8a6501c629bc30f90ed1f6227cc35e8667093e0ee44e08de3129e246445088cf0aea2f543cf8d9317ad09560ca87fb0a86199c3f483e5129e0a9c154891916261e7c341822b186d092e3f48ce7129e17644508e3f102908ce3cf884e8457150c2f18fe283371cdc5a886810cfe040c54b40e38fc2025e04b83e680db203403684de812f003c0558233012e3ec4250824b045601b451889db14de270453285430546199478589f30ffe233c4a7837a80db3ec43aa8f0b15f620340368c6d04aa31ba036cf4700da27ea04bc2330aee003c055861f1b5243b4125822b141228c44ed8a7513e629bc17f854305561694336813910ce1f5c67b83fb129e227c45d81c706f619dc7d889c106d62f1c0718bb7054a0d3404b8211033621aa1bdcde314c908ae26f84fd0455092e3ef8233801e08cc3aa8fb106f63c2c57d880d18da31bc26f824b04ab095467987330b12133a1bdc00f04663ec425087170f4a02ac400861f1b523abc5048a3114ca349452089db13e627041b584a503fe1fa44a7891911420c0c1bd830b126e269c0fe8a6f0cca381487187508467003c05586210eca3c2c6d490ed0c5e18c45048d251482276c53a89f314de19b415582331e5a233c4d38989129e1bec3f486c9143e14e41d780190b5a1732318cfb1094118be00786210c4f1d942ca46218156188452e861f21da28245328d2513b627cc53782ff05562fc2310c00f0c4214e405586ed0c3e36a48768a0914ca349452089db14ea27cc33382ff0556105c79689a7131216b400c8a3d095a114c2349167174a399a310c0ab0c0a200432184a1143e28245188a6513aa349452089db14ea270436a866719ce0a8c3f4894f12322284467879f17aa0dec3fd849a8c3f3c2c00746198a86105a304cbb9131118063f084a089c7138c2728bfc8ba71f8c25044a98cce2a4a1f0c49b187d00263118c44800f0e4c63784df10aa001c00480a302310ae648c8b13119e0ae4574423d8a86292a0e5c503007107262a184311c35046e68884af09fa174a08cd18902323a32055c0ab001e244c23940ab8156003c23981cb0c3102ae00784730c1a2bdc1f38a09143e02ac2548a5d0c0211cc0078f0b21da270424f8a7513e60ee41b58eef14ca183439b8b5102361ed4520823d0b1a014c2b582bd083e348c45240ab87ce11cc777800f16a218042398f0b21da287c24f87e1023602ac304411b8c1a046c712403190be00c451781c8876f) (ReplayFast.packedGroup 6 0x2ac1f340cf87160dea055ca3114ca27043f080cf094226240fe89a70156276a070c78f0dda14e463f8b9112920a4401685cf02ce208c2dd81ca819f2704518800f0942299453a8d251312276c33382a3019901460038444809f03ec2de8e8f0b9d00ce0038a8114ca269c53a81950acd003e0278007801e01445d683e700a200cc7d8800680670f9c00780331662001a019c339001e014471583e702ea00cc53289a7006627041878a3114ea1b5c12a89c0819b018433e40c5875200e40b083fe81570d5c18340a9864604da028c44d0152014203cc3bf077a4204447912d105d01461f3800f000e01e431e800f00a201e400380ab07a605d401989a714ca276c5188a750c3227ca055c00f07a6060203cc3e7001e001c59889c1000e01e40668765015605d40198595018901e6003800f1662001c03c8174812f400452e8a8480f3296406782cb001e001c02884a100660f7440085eb14ca29044ed89c1134e1274518809700f60a8c0ca85db0eaa253c4a68ce7060620f403c89191626228447d84311bf610bc7048dd5068e2b3c76188d2819f1f7c02884a1000e033c38b803320021e9440087e9129e246458988a114ca276c4e089a7146229bc151822b03922de47fe8750819f00cc800809794ca29d44e089a704aa28c2028c00f089a014418c80cf001e025c5a18af1055a13e429f40cf801e0e747ab8d31051101461f389c1089a003c598844d00a21f840668765015605d401980c4819b003c0198afb1e8e03e458f40c5861e29d44d383b9146229bc2a188508157329c00740518fc6003c0cf805101560f9c01990ed14ca290453a89c1037a269c1dc830a81570f9c007844d16621d54028816d00f30b2c0198a65148229644e081bd1462269c24e89f3077218940ca85db00f6092c3ff883d129e2534217806300b623342ac867911f6335c0f5405182ea1132019c00f00662eb4007833900661d9437d8f0305320f7c0674033867200cc7d8805109420ce4007803300f229941778f0b13822cc45188d250355014619c800f006605040cd82ef14de29741f38a65143e1af40ba8fb100f229042a48339033629bc22d83e714ea033487682d503d20ee44e081390f6a0e5c070859d124a0c443c3862b000100ce19c80790156290403c83e700a2128419c823d050a15240078a6514b2276c53a89c10bd60a8c3fd866710fe233c44b894f121e1fa412b80c500650a16007807916620f4c0fe8755146227045328a5914de176c2f58b411812031450f41ab94ea199c4ed82a307ce0ce400789f321da3bcc33e894d00c2378c072898914de287c12b85d680a301e452080790672003c14c832107ce29940cd8a6f0d7a08f452c85eb0a92014452e80e1073a2f8c05483a71dce28c41e58b51035633a43838a1e81c30ce406690ed0a92066c53783e7001e0a641dc89c1119e0fd4605894f0106116c3f48dd9143e0c44383898904ae1d22028c00f0532014459883d301c228c44e08a6514b240142ed84a5079a2b5c304423d82ea0ce20d5c00f073a2d720cdc00f06420a64377800f03362c7c3b583151019066e67a800e82eb0e4c00740e185de1d5400782990f8a05d46ef8caa819b003c190838d078a2e22054cb31001d01e60078339053202ac03c87650df62b4c78180cd019e0e143ef80a8819f1d9407040cd801e1bec5698765050a06ac06740ab819a003a03cc339001e2cc411e87df0672003c0cd825700f229741c28a5907ce299450f8a3113aa26fc3f18a7513820f9c00784a113b61fa4151894f12322c4c3cf8ae917aa063c8bf85d90bda380405590ed1afa233a1c2c7e3018901e60cd823d0fbe0ce40288079137e0e1452c8a65143e28c42648b13129e0e7e2e987e8870b003c12b858e833708f43ef8339001e0f74400839f00f22974054873716a2040c53a8a5907ce27045328a31131229bc18880610d7a378c4a7894d1232228466b819b1ff21e7c15e85551de60e12054c00f05321c1c5ac8b1f02ea1d2440a80a904fa250a0cdc2a9033501e600782990e0e2d6403c439f8fbe0ce400783e71382299450f8a3113aa262453789bf20fe292c5bd831100c219944a785470bb20f5211ec00f06720e7c598823c873f003c0b48257066e165c1cf8e5d1f6508f619c800f02821f7c1778a5d07ce27045328a1f146227544c48a6f137e08f4525831100c2378c26f8547129e0f5648c88a103363a4440a43b5830e06e410140cf801e0a641da87491e0609f429b8b1f019e3eca11ec9c1143e28c44ea8989047a29ba1d6c161079a100a1c9c58f0eda2d442878b9c86f70ea4200436b8dde218c67b8abf03721a140c3804486730f9c003c00708990ba65fb8e0a853b2a7c34b41f1887e14aa0e6c7df086d052e1888e4e825314542658564823f106c2ea411b8982161a04dc18f1839024e24985351e922812003c00f175a001a025c3370095001e0078e2b000e1f8c04940078126047c3218801146229ec5328a7513b61b3c39c809b14de1e0400384a11382378c151894f12322284498844b17aa12a43cf8e1d057a04a43e68543023504a658981390abe01b6089849a800f276c518800f06d6001c3fd854313e60aac0368139143e253c0e683051bc5026e5328a7b14ea1ce436789db023e28c4007809b094227043f4894f12322c4c450844b0952)) (q (ReplayFast.packedGroup 6 0x1612056c53910c22fec056413d808e033453786bd14ea270468a8a5d0066000452085fd12462a5447d819701d2000426d8a4114de1af453a89c11a2a2974321891900463fe457389f3083e061c0c7819b143e0de422d836d04c61e245a681b9027a067e18d85ff201504f652082991312080c04583210b06089c09e8f428337001c000859f0a7221843dc8063015a15b428f86451eaa11f20cbc00f0d7a17f447d892f124607a42a481fb10ce146415182a713b60f1430889890fde378c1b8894f08a6116c48c8a1f0b3e065629c87b9015a1cdc207415d801e11fc3dc815d08c21cdc48b84b7233d024e2c684db09fa392c78287e30125057623f87b902ba30620b6c0f920321ee2085c59f10c2451c8024033808e00040668033138229bc08580e882431dfc6098d9e8217001c00789a7032a29bc222840b12322284466802316f2378448689f30e6e200c402874b02420aec60387d505460a9c15489db02160e5402e862313123af400f85408243136c09085bd02c7106409cd0050f7e1f042988c1e8243136c2de8f05061a13fc8ce80388227188c782403380662702083c0f91fbe182c3ac8297020e45dc5c19004820f14e43db80f8808f29940038463008e07f40038047081611140008105030a03344e089a7143e058c5bf800708161e3c4f981d91fbe065422283dd0f4a01ec4a78953123222844208eb9020e1f4c3358e83057e0dfc40280530272360c4c4841f0c29041e003800f00f6253c46688a1123227cc0ca840b0f1e1114090868317c21cdc40188050e9a044c39682bb0586152425782a70552170c083810a82c7008c1a94139802231dc1c8825c820b167c09c4047800e0004231840b088a03344e080330532011c36a8a1f0b3e06ea023c0330fc2276c1518a7502c61fa40078a1f0fc2276c15186ef14ea199c4a7894d123222844678a950f3e345c79c8be103e6061c0c7804503720b747ac83b3008e184441981051311058e00786670fbe058c52084db1cc617f209cc6ed0a7204e40b68fdf04b2094c3e3891502c206d20c0c78f0245044e39b81131a2903de07b803882eb44ac83d416d8dda04e429c8dd31fbd058e18685c910c105060b380ce813f0c8c0b485a31a6616ec04f803882731bb42cf81e3228e006c48a82af183e31fa091c5390dda1efa000c0070816001c000846282271e3c2ef40ab800e118a054c00f057a20fc404406380c61ee2000c00107cd01b600787b080c70a6419b820c804b0e042f98063163100060008a30802b009442788ed105a14a42118457090900060008a64802703d4665832e8003270400a80a9137e00040098a6f0cca287c4ea806d129e174c6f1406d92322c4c0558f8b177e2ba42a2874d1006063c17185628027001c4df8a1d089211141cf800714da1994321894f12a6246445080ab11c22ce45df85430a8e15140ca818f032e13f4416884900da261c0098a530a4a122a036c54300c22dec31f84e500d900064df80cd14de19945208d25143e275422d8f9f149602ac46f88fd124a253c2438dcd15f22d343f49029027607b400040ab801e0ae2054c0150226001c0078015138202ac091853914de19942228ebd026e02a427e907b066e276c2a18291134e0a8c19e8c2b1655048e4e080ab0246005406681130271048e8b9830f1d7a28f4091829f0c2104e6007800714de290469286651bc6253c48c8b13004615d446789f3054611144ed81e3078a176430885dd1bc2269a066c007150102ae4e0801501561f8c25080cd02271af453740cd801e11fc0668a6f1312276c33280610546378c33e894f0a8e151425c8919114215d441981971f1604166608852819b001c007898714da276403086bd0cca40a4151894f12aa03342ac8919162622842ba8eab10e6151431f8d7d032a065c4198849002e04144298a9721c6158a07cc5930a723204331919d20f502ae003800f150229bc4c48d250d7a19941888061177203346f185f30552253c4038f9d11422a5c161409985320c841d68203200a07540b187c4802b0f9c51887df14ca02ac00a89c10c0202640fe84a5148227544d387e919ce06544a78803100e3a12055c0151382026405580f90226299207cc539015616b4376878f01f1044e003800f0a721bb423f86010f1e11143df81e31d7a03842528a41134e1cdc66585d90c461fa441e81210206253c4a6805b0cd2008c47d88d2802b001c00789c10c0202ac0578a3f14c643cc3f089d90546005450e84490daa0394673894f12a6246458988a11cf6233c47085610cd2018c02d833b05c6065c74182430d0d00560038099138218043f089d90f1e02ac057847f0dda16b429c801501f3006451e84ad08d20eac63e844e802b001c00782a314c60a1c4d287150fd2253c4a988a1119e21042788d5b109200540fb82810f8d026630087df14ca001c00780f91a2a2704055809902261bbc3f0844505320cdc3088a751a4a27544ed82f307660ea433382a306d627ca089cd15030a1fa44a78919034208048554099800e02ac04c803281f3001c4e080ab147e29cc3f590f30c02001c0078a630c8603e40898449143a1b5419380e48227001c04cca3d08da026422240f9800e003c5318287134a1c543f4825502420f944a7873f0e820a9c48c8b1311421774341849b0ab6044c60340ab8fbe) (q (ReplayFast.packedGroup 6 0x14c427f80ef035e173a077c6e3092e14d407a87748033245403980cf0dc614e42d683ef0032350c12781dd0b9e00b40b285d501af13fc26840198b5a14e437187e1147a006423684ad0072075c246828f0d1e11da067c0cf009f0f2402740cf8dc62454067816701ad033e3718915019e035e3ba87bf0f8214dc33840cf89de0e2c2dd85b48113030c805831a810f01440948a41019a27044f98023129e23f445683730772005400286e30156011c53a80891312021c50f8c05134e1f844ed808d17a23dec51881b9019e188c2818d2f08a60c7a043ca41019a008c47e887106e614e41d08a311a4a01841dd88f1004a0af476a82a509c2176444f86730cea2f14423808705ad022600a80ab000a011c53a8129148203344e089f30046253c456837307721b8c34d808901de28c46928a1f1802269c3f0861113b60ecc69a81ff037201140c38aef113e211c77980d70ce619d410982de80e7236c26d85a300b215bc6c3845100e6068a094c7df000903de5fb8bfd085616a2077c5391d7a078c28184ef0b9e24541ae40cf89b6236c25181670b760a64371817b0a6a124c20080ef08361d72044c4db0dc6392c02c85030e31011e37182fb0ea626047758d86800b0f9c12e8047015600544e08051019a28c453786430cee03dc53a80cf0cda269c3658089148234943f4894f12a625344aa8b131d4624a447d8873054e0aa47be8af9000a287c1ad8f43027630d2002cd2514820334518864308fe04a44c481e500c22cec2f88ed5000a3d0c6fd40898d9603dc53a80cd1462190c3d2823b04ee287c4c48b4900c200444a7895312aa2284470892910e635e47be8263011202ec09783c3150e217c22b8db5076e3a8a092c3c502d20c8c4eb8d3301a60ffc0f081251eb904a675e816903c613fc28185cf098600e207bc7530bea0ea407b90050b7a137409485ce819f030c37d80cf201613bc3ba830084ef13f40b48a530b2e197429b85310b9e402c1d48e5684bb011c055801514de27044f983b900a228c41f380cd0046253c5a48a1f0df20dcc11d82591a4a29d433687e9027a0a94365889f00c2269c57789890532061c64b42598df214e43a981390b66058428182970b9e197a11dc4fd190208ec2778774847713f464085b3052e173a023c04700a1086e36586c91325011e1f380cd002a02ac02381db14de270404fca1f13e61b241a7404789b6011c06781db003e024c216825909b616f401c82910282027c1e28775043614dc2238277145a15ca10dd00b005a086c11d425989b614c427f882309261dd425e851a819f0a64061900b0a221dd40b385bb019d095e2dd83cb080504e63a9813883bb0bec4858d8a81ef004c0ee872f0e5a13cc2fc822909960e2c07b42558026123c26584e8849b093421642538b222544534424d8df61d4c6f78c650a42111c25180f121f5092e0ec83ea802b00541f3416b9fbe05a42ff900b005a134c845824c80ff0f140b485ff064601fa04bc59f0a720c348a381e31e0a059c00d85570a3a332c4b4809682bb22a40ae4037806e1e440b5416d9b4205b2121c4db008d025e2cf8f050a720c348a381e31a32059c802801b09ae431a007c00f012d036600780d8847b003c17f410f801e043a10ac00f0af900fe007803e800f001c2a9420d801e15e2021c00f0085019600780648403003c10a40cb801e032a0bbc00f02ed07ee00782ec822b003c08a41f7801e3cb20f9c00708b107b6007839483d7003c5c641c9801e2b020dec00f17bd06ee0078d04836b003c4bf41ab801e12620d0c00f0705066e003840a832f003c774418f801e3aaa0bac0070c8905b6007886282bb003c3eb413d801e219a085c00f119d03a600785be81af003c1a6409b800e0ec204cc00f0e45018e007880880bb1d341d24015802a2992023c013008e17a429e4015800e005423140478026193c29387570c3500ce009836117360ea426684cb091d0056003840b000e11140668033008e000414c8063027a270400a84db0216287c0498a411bc6253c4a98023125227cc55185bd00261dfc06b4015938204f40318033019a000407486650d7a2464450802313e6067c4c4815d148216340b680a9143e41fc5f08953129a238402e8533002901764c48cc100ba0a8c0c3809913b5005600786650f4a190c429809b1cf6233c15483b7002a108c22b84b310b105760ae8de281371f5404d415d801e253447d89531252199435e829903d215244338e7b15f21fbc15189db06e20c8422d83ad143e4014430413d808e29ba06bc5350a7a3e9c27f842704fd02a62c68ccb0c1e059c1c581750cb9026e04d854e80c7011c000813d0126000409e858d008e033453786bd14ea270468a8a5d00660a640c788ad124a253c0318a1f20fe26243f1831b02d217fc308819f13b60da41d989f307720be416e8083038e40ac06b8053005a0a9405482370a9e17942f3885280c7001c000858d0aee29d44e08d1510c21ee403180ad0efe262420f84410d42345c3bd8917124208dc49788a90fc607ec56c89db02ba12c415188d7198220c20c7c6bd0f4a190c48c893100462b9c3cf89f3031e067c4c4819b143e21843f1877f13b62b6415184b1032d066e00786bd12322b9c0c7893103f61e7c4af8be120fe065c4a982a9056e238400a85e71011065e4508ea31982) (ReplayFast.packedGroup 6 0x290451889a713e629d41b985e10046369401288fd129e016c6008a1f0a723af43118cbd08a6053c20f8bfd037623bc47c8673119222a41998dc8808b00540558009008e0164757800500c2012416586e300960c6c3088369076603344e08a411462276c4f98a75143e178401188ad1a6a06e402281870576227c45388471de6210c12f821101ed0126024805080b31f8400440498012005446d80ab00e6058402c87e1009216c41e4900b0b6d01261f3801501560024039805900920e840504049802a02ac00480730fc201641d081e91d5e0054004804700c21a6c00280cd1382290450f89db14ea26244f9807f0a9202341de802306e622b447e80491ef639c416f867502ba3ab202cc8db0b46016418d8cdf094501662d183a10dc6007c02c80ff0a421b4403440738156005400488db00c20014039808f0186402c0bf87750c1e059c4de809f00721eec41186230a3a091c3f0818306be0ecc4e08a4113b626242a482a306a9030e047801500120e84055807307ce028606689c1143e269c4c489f3079e3012047c01500120184055800500e6245446d86e30fc20a6425187c70c1e059c29880390aae05040eb865d063e031c2b98ee5076601fe06689c1044e09244f94073922a1b8c07f805912f101863ef8008803312bc074400987ce014400c80050156190c00a87a514de27040308a410a9201cc09685b1134e1b2c0048a1f003e116c3f48953129a04d442088e1125223ec4ed8af5186a020c040898900fe0492004c549019a14e437c81db146217846738bb90fd2107c4c4894d029e3af447d800880e729042a480cd14de01cc50f86c90fd2253c4a9894d16262104470892911f62bd461a8bbb010618ac0478a310bc220f40f2805302d2022417a89a7064604d44ed408f94de290450f845b0c861e9406a80d71312269c040cacd0022070c13086a680e729042a480cd0df2076c09c8a3114ea17843368073131207945dc88ef0d9604f44d382a301860a644ed900b078a148a039c0cd03b628c42f086f90a72290475e80890aae14744d3814f0d96107c6734061938203345378019000a02ac00a8035143e1b2403083c90192028451889890bc237ca030ca6f002a02ac0028019006a287c36489c1019a018451885e10a862d245dc894f13122c4c45087e302d20224184822b1e8a37042ae89db134e26f421082a306d2064415d406194de287c36489c10b1a01840398389134e183c7ef808f0eea0a5c53a80810cda262404f907f0caa254c72989290241035e061824d0532402c077860f02ce463406b40ef81861dd401681a90b35035e14c86fb018600e4251853119d6208a06ac5a300fe067c0b485ff003e402c0b589bd0ed20a5c1498038814318dc0b085970142294c32e81530a6e047400340c98c6e05842c681590cba1cf45c1409f880a10041e28342810305a48b089bd080200e483d836280e716341c48b8b0ade00e41d4829101920ff43f1834280c316341c486fb033e01845c5856f0752338201ac09b0df201cc01a8081003604dc04f900b07e60c52040c0730b26076c37c853909560204235800700720a440a0409f9d7a05a44de907a806b01cc2c981db01860a64430800702ce31ac0a0401987ce014400c80050156005453780cd138227cc1dc802306e6253c01a8b49143d00d60668a6f006a14e40ed809b146229042f088f10fd2262436585ad07b2269a04dc1610a7218dc2c98660803300641f3408f8c1e1dd47ef90051ca614c48a780388033006406640618b1a3f7c14b860f0eea04e43e487c119d21d2403086551dda09f400e87e30806308410383428033270400c809f14dd01867ef82530da214843e48ce9011e191c5b2858a803303344e08019015600540ed86f9013617640028a6f13e60ee45208a3100460dcc4788051129e26243f48ebd0d96155c7df89a6803302ac00a81db013617640028a6f138227cc518854300a203341b981db14621be409c8a750cda0a94779806112ba26240318ebd0e6e006483d409b9382026c537809f0199026e02880ab002a076c00281e3010f270406689f313123a4c51840738b2614e420a865902ce41ec3ba8019852216ca002c3e7002a001437180ab010e0064039850301f6026c2de848f09b6057a04dc0fb0a0600d400a85390b7a137427785cf0eea123c04d801b03020274268409b8dc60a540d480d518b61a52039c0190dc62454039809b09b613bc2e787750292256401c409b80e6007448a80cf0dc6035c01c80ef0fc20d0408f81dd013603d40bd8b9a823f075c59740d78dc614c427f81290a6a236c07a87a080e724543718539027614e448a86e300e6006c04e8d4303ba093c01680f50baa035c29a4073874224540398039091a141c3a987750ece047a039cffb09fe131c0e9852c8033033c37180730032140c07d812f0b7a123c0afc4ef0b8104be0af80fb0a0600d437185390b5a0fbc0b2865b0eea13742e78e8f07a204bc06a84d1091d006603986e3122a00640a4803901de13bc2e7877512b103be48a86e300721f8407780cf0fbe026c07a85d51c7a1adc3ae818306cd026e37187750f8209bc145826b01360d7a0a4c6e30a6213fc094813b849e173a097c251029104a629a849301ea1702077c9150fbe1b8c077803903ae123418f87751c7a13bc2ea40ef8dc6)))) (q (q (ReplayFast.packedGroup 6 0x44f98a6f001205144d386cb002e276c1558075015601fc5208d250fd2253c09a8ea3143e096453a407f934e071415586cb0f4a0f7411d8a1f003e2d244a9894d108223844948a95156e3dec1de83bf010602144c4807f08a902160008169065a165c06d407f86b20214008823f111e17dc2858501091101d6055802f0859005e000800914de005c05587e300fe0c940448a411a4a287c0e78b4909ba253479a8466802f021c00b8074805329e42484027800200a401381670736049a04dc001064a0c640a286f900f2006c04d80290736120434f843907961194253409b8002051403c801b0df20c943ba81cf075e16cc2218291094e37bc3de409180020c641928d310eea073c223860b0fda15cc27d800d09761a641e582c907fe0ff40b08c1e80ff022403f40218122023c3ba809b0002111c21f868d0041026e00084db0d3215cc136800d0a6e130434540918002136c0b3839b00ee04ac2b98b7503e1023e0c480008113000418c802902ce13bc34f85bb079501fe000814500f2006c03f86f9064a1dd40e785b3075e13742218291038213ec28b87a2810f000419283191a62136c3ba81cf088e1fb427d86030ae501fe00083190df226ac25f8def1a8600b421c902308dd01e600083190df2166203ac001063234c43ba81cf088e149c58b847480e7086c50a86e1133900c637c809b027100be000858d164e2d3c01581cf073206b43ba82971a7e096c6479113043209b483d85691716240c32e40178002005c18c8d310eea073c293851280430034889401780020cb42c88074801301440668001006202ac0cd881714de29044f98a650cca1af400489db002e2624172806f1a4a005450f4017855602343f4894f12a625340858929152a23ec2a6854b157a3dec13283bf038e2b1c19486a11a5e1e1c0a340098002299453786bd0cca27cc0188a411032066c0558319064a00246928a310fd2253c4a689191626257c7ce810b022a3e2c21489d5002e17645fb8021005e1d34024c37500c500be08582b31626102410a80b11311008600085d90b9e081411b8d1518c6018a00bc6bd0fd2253433281150852068443e8849129e042c159882f11f6254c4948af9085e24647c5895510e6257c58983dd03c62624024802f00b200846f0874d06ea056c00b80630ab602fa02cc84f0be61022024c42f0852022c5438d95178a0d4402f80171bc230da004c001033602ac192831905aa299453786bd0cca27cc0188a41102e206417289890fd2253c4a9894d12aa24644af884111c224a447d8873009215240048af50fde042c08a8d1514ea345c1598ae7030e42f485f82cf06d2182c0298063178a179c0fd878902ee022c50f81131bf501260008a6514de1af40188a41033602ac17289890fd22554439894d11f6254c494894f1232199440c84db0092345453a8d1715ce107c2b9856b00a6167c50f845b06da098c5a6826702de022c05c858302663d0a004c001063234c4520832505ca332c4c487ef15ea00241d6916c8013000417289890f4a190c5208299052e269c7ef80970012287a024c00109b617bc1e583191a62332c34f80010a4e109c2c38982806300c4066404583de173a018c7e3009229bc51889f314ca276c33282ab1bc6253c0188543021500c602289f30fc6276c1558a6514de1af433280491462066c02880ab129e253448c810b152a00c469a8ab7038e269c6be888100b2287c5df8ae90e9a066202cca650cca27cc4ed82ab129e042c04d805905b62182018c953125223845328a6f0cca28c44a7818f0556042c48c86bd0f4a0ecc1df83bd00b2287c4ea81b314e23f24018405980022994332894f12323e2c4af84fd0aee016464085d90b9e018c11b918106ee038c4d34059800213f468a85930a72026c07c866100b20fe4102406980ae1022030c001064a0c641d680598e6e45b468a4049819a000402c9001015615dc028819b1036205c02482e514de27cc53289890fc6378c4ed82ab14de299433289a7129e254c4a6891903d6042c4208929152a37842a884d918262adc134850b077e01e4543885f002220bc001c8d90005016600080ab0b1a2c9c02d87e300a2066c19582e5053201647e3820304f22d2c83d809b03ce03f202dc001034e06747ef828c80b3000414c82e5065616348c183a716d614dc3058231074605845c587c51dda080a025c1b714dd012602880930335011615a80018002066a012c36f20f5008e00282230b9d00162de85ef007100061f389c101560014188830f22e6262414c80050942184418d816907960b9c29886fb0002168c635866319521f1200ac6c90401002622d8080800b014402c800500c201241658009002a03341f389c1148228c44ed85e10046055c4c481e5143e023417e8bb911f2160443a84830295008e06689c1000a018402482cb00b2276c1518a3107ce290401285e100460d1c00a80090dc61a6c055808903ba269c53a80450c463af450f86e11802065c4a7867500961d140734045934e033415183e7004a178402288fd129e34ec65e8c010122114c50f8539029e107c5fe81bb11de19d4464841101d101162f082a3119a042c022804b8bc2257c06580e706fe018a022c71b01d1008e0248005010e014400a80ab0012011c02c8eaf000a018402482cb0dc6011406683e71382) (ReplayFast.packedGroup 6 0x190c3d282f10efe1f146658a750f0e1e2402288df11fa1fbc1be8c34808b116c35e86651232042c340836d0562061c0458313040500fe000800d028a02ac14c806100fe019c17282cb14de299450f804714610036000814501560a64030807f00120bc404f8a6f148229944c486650d7a00346928a31007e287c4ea84351f3a02cc47e8dcc807f000400482f101561ee40228001015601fc14c800905e20eb4430900514ea1dfc3dc814500c229bc5208a65001a28c4692809f13121af433289f304ae00fc26a84f709da00a449280ad0c9a124a014cb1312623e74085809908520acc1588211105a0162006c0010d7a199400482f1013e0a641d6832509b6029c00688e504ae193450f845b0142245c49186a10efe1f1427b84ed005215ca050c00905e21af47fc8ae7083e061c2b9820314f207542e38490811319944a78953123224a457383b50d4900fe044803e813f000414c81691652095c26e902280ff002403f87e302f1026e4d38317131101fe055800905e21f8c18280010b2e05a43088b2900fe05441ed90230a6e087472e407f800216bc59440478bc22ed201fc00120464354016400d8002239429382990e0e11042b9856b007e0b241048203092a074400684c1083900fe00088e50a4e11042b9811b0b7100c637c8c92803b14bc3c887c28013033402880090335002e17080008013002c01f800900fe0074010c9a70dc2287a00ec009001601fc01f80310dc6008405589a713e6287c53a8a311802253c4a68b1312be22e446688fb008e17842a1855d1e8a021c210801d00c60da41ba8017106208f44ed87d30cea35343fb8233096a4202023c0010dc601fc00f80490b9e1f843ef8a411a4a011c3ba839b02ce01f423c8623121d011e3718691222a011a043c7371006085a023c6e30d2201242e2850302c2011c35a802c80ff00043718af280430024005803f0fd2253454a88fb0002008446d90230dc60124016807716ea3c8419a80ab13e6269c4ed82e51fbe02dc0b382ab131215cc520812b125a10fc2a48bcd01d606e422982468043000446d90230dc60124016807716ea008428282cd0ade0cb40e640318dc601243c782fb1b1637bc6d98eeb0fbe252c35b401d8bce00c2005c19b00a2002c01f801d14ca287c4ea86d52162039203ec001065a01540b48291052e16ec1ff8039029a140c069846700e218b203cc9d51a2d0076005800900f200744f98a6514ea269c3ef8a410a92105c70140798002002c01f800900f200740c287e9129e255448c88730156287c52089a71a2e0b9426d841f131215cc008805301760234701401d80020024377829908e202ac3e491330285002e028819b001600fc0048079003a07f40c287e9129e2c4c035ca3113aa0444520401d800201e400483dd001600fc04d807f0156206417289f3143e269c52089db131230142a482ab011a00444a68955152a23ec43982650fde1424084400b83360004080803f001201e4005801d00d6332c03e84330156059c2778663143e269c4ea8087131101f6684800080d7000403c803f0012002c00e81850fd2253c589878f0e5a1cbc2138f6120460b4402989d501810076000803f00120cac377829909ce408c03e8ccb0eb2027c00e88c520c636cc56d84c500d5027e086800080fb1e3c30b400b80021e3c04d807d0eae332c3ac902300ee141468486070bde15cc7f0816708f6002c11682751e8101f6000807d0e5e17e47b0911300ee082c006409b80021e3c2388616810f149406f403f807e066a03ec02b0a4e01f201fc03f00a101267848000808f173c28185aa807f00040558009010214e4376807f00de1f7c4f98a411a4a262451889db0556012453282f7008e3c246a1801b14ea00b404e81030136021c2f0803f11de23cc04f896300c500fe2f0808d055611fc6b3855d00ae107c76884530b02072447e89050ce619d401f88b5105e18a48408abc813f0dd404682ab152a23ec4648abd04ca1fbc1a480d10fed021e00086ed1e12350c01684ef010d026e0008737100608bc6198d87083e06940dd803b0ce61682024c0010556012453a84170cce269c0fb832b10c20a641d98ebb122901260408a310f1e038425281230bc21fa441e873719ce253c4a6805f00ae257c08a8049186d021e00086ed1e12350c01681670fbe020404385bb122a00e414883c0812b1bb448a871918fe05d41488297005a00e427b8ca0810f05842818478810b000443085c916d10206000810508e21ee203fc7e1001101e63ef8008807b116c57a803c80eb000403c806e807b1fbc040403186ee018a004c051019a00240cd401780021784790805305d10026000801713e629bc0048145134e1b2c03a8a310bc2150c01e89db055602ac0188a410fd20b0442881350efe29d40c68a1e8063269c4ed81c5055628c42a18031143e007c5a4894f129a21445898a9514ea15747bd8753083e1a640418187010a11544c4403193b60aac51885430062214453a403d8002005c03a8a310a8617845378009028a269c36587a505aa02ac32187e30136290450f8ce7107a2d2422d8421129e254c4a6884111c224a447d81bd15ea32f46e6862b007a020404a4075800200240a289a714de01d44ed807f148202ac0ed82e5143e262409a8c0480ff00bc05540758012024405540178336)) (q (ReplayFast.packedGroup 6 0xc00a800d146217842a189a714ca262404d8a7500f6003c2b3894f02e6064c58984090082359a012c05100121e94001800d002a006c0038027103202ac4d38a6514de026c53a807b0ace253c4a9894d030e246442088e1125223ec036803b1a2e136420f8453004a00f42cf8812804b0034003858d019215ac05280250b15002600a80031a2a002452e800d003628c440c80ab134e29945378989013629d403d8567129e254c4a689550326062c48c892911f621cc33f80791efa107c21480291a4a290457c808b1b2a3d0c1078ed48053164c3f1881308a61362004c051000e000c52e8d15002a003401b8d2d0fd2253c48c8a650cfe107c05589a714de262404984db01ba15ac2cf8a1e8007066c02280030012003400a8a31134e29945378989013629042f08ce7107a01ec33284310852017c02b894f12a625347698919108224a447d86811b3a3b0457a805d150d00260288007004e015412a80290155000e0288577008a00540068007001228c44d38a6514de262404d85430cca1fa44a7895312322c4c7ce810b125237847c58d67085e017c0208c370006214a022c04500a100f600689a71312290401e8a1e808b001c00a800d006e34b405589a714de26244ed8243008a290406e87e901e6287c3bf8539012e443c7ef4045815203240838162806f009c5308f6100d90056028804d001a001c01380191462016c01b8a5d0336011403f8d2514ca29bc4c48a4114ea0a640aa83c513b60c140468de3002a25344aa80d9143e2a5447d887302e21c1c05e81b919c5016e003804d0032009c00680371a2a066c055807f14ca29bc14c83c5060a1fa44a780891232114c03c8593032900de00c8007004e01540cd80ab008a0a640628167199600da02ac3c7045201d2026c05100aa10b40038019009a009c00683c516a62c7476681f907f9015600380510156006402680550b1a016a000c2c50001026613d8000810703b4000407f874e000203ec3d7000101de0a1800080eb3a1c00040739e420002038cb75000101be2408000809b0134000406da17a0002035c4bf0001019e238800080cb0fdc000406199f2000202ccf15000101566988000808f31ec000404596d20002021c077000100fe546800080770b440004033859a0002015c38f0001009e1c3800080470b1c000401f834a000200cc32b000100162e78004801b00340284005800a0002009c0131736008c1b24005802614f40028427047100360cd8001001a0cb40038ecf070e0b3411080a3087a014c19889fd0ece01d46198073015605a418e8537137a0ffc06283c909760c2427d85d9148228c40bc883c801b066c0008007001a0064055831d02f100660668001000e00344fe832d070e006400f81850fd2253c58980ab02d201544de83ff07920c24035803e80330004003806f063a02aa006c001000e0cb41c38b290155002600083870065001e0cd8051000e00340bc8008800f0064006800700120bc4055830500020a64377806705ca184459490230a6e32dc18a891502a2119a00cc7df000d00363f0800780a20334004800d02f20034004809b000202ac192803b001a01fc00482f1015e0b940b482cb1a66001c0398043004e1dd40e7802b09aa29bc4f989a71482287c51885e1003213d417587ed0d3208b40c3804505021ecc1f88a750cda016400b836905920bd404180471b9a1d141088897048901664778b1305b204f2023c66d08b6020c11a8dcd08be072420388fd038606fc15982830afd011600082e5146205a419283ad22c21f14164877f200a0bd453a808306f2311c6e6401988b6197c311835b127e23f420f88cd003213ea021c073083229bc5208a65143e28c403586d90369001e000803b00fe02ac17282cb02d2003400482f1171e01d40f186232002176453789f3134e29045328a310cca1174022800709aa011c1bb8375042a213c47e810f0086245c48440478cca018c036896312ba246c47f88c9022a37847fc804303d9001e00081692046001c03882f505a6020c0c38d3b1e5e1a02022c00100120bc402381e30bb205a45c786230b5a01d4192873703e61d343a58045042a41dc27588fd1bf2114c0a787b30e59011e0f18169171e34cc1d69161007232a484d404580020b94811869f000e0f2c0388cf31ec20b4a01dc00d001200ec0bc403f80020b9414882970052173c03e913308cd00ee00680ab00120bc404d8001064a05a469980290cbe13742e79023052e0152014c4ff03950036004800d060a0004014800d028a01fc0378a6f13e6276c5208a65143e0aac0324029801a00241828001001a01fc055800905e201bc172861116520e6c81184dd0a6e119c311850307b641346658a6f13e6276c5208a1f1a4a083453a400d8002051414c807f015600241788061075a003401f8a6f13e6290453289890cca152435e8045146217845da8a1f10c21ee43bf900514ea05d401d83f709aa00a447e89250fde1a8435181b90406061c0b6868105660ac448b8329125e084c04c403b80a63c6c8c48d6700da00ec477837703f50116000898914de051453286bd0a92199419286430f4a0bc40538d3111ca167c26a8a1f08b601145518f97189606ac49584230c520acc1588afd112e20bc61a88eb016a14a42444045800229bc22d8989028a299435e85490532) (q (ReplayFast.packedGroup 5 0x8c00580491a8600b40038059003a006407881df06c23fec1d4400980061ae4011800b0092350c0168005001a006400d80070fbe002407a843b0029003e00e80230032002c0038013002d001601180190016000c35c800d000e0e8419f88db001e0164019801d000a0d12011c019093a000a00cc19b000e00640288003043e001c0058027010a02aa00ec7e10015006602380508017002c028401780061ae4006800700d61d4c6a1803119921a4c14d8059005a007c00e80f100de00e41b083d10689002e0058003000e011c1128a6e8023000c35c805300460a72007c043011d002e0258002800b001c02380270742003437188db009200b43ef804302fe00ec34785710ae6183c21b4003819a000c006800700a2066c0558989004e011c00d809b134e002c51887e9129e254c4a68b1312be210447d800514de1f84371801313b629d400485e10a86359c2ae80870196014c20f80630076061c0078a1f0482212a007c7df1da204fc5204009819e001a002c00d0006001c02880470136066c055800b0fd2253c5898a31134e009c4c480050bc2150c6b380170aba014c4ed841f007607140c38455143e1be401a8def001e29d2002c00d0006001c02880470136066c055800b0fd22554439894d152a254c4948841134e262440d8817000a002453a89db0cda3df40e28c130b961e1c007823b143e004422a81f508ae385411f889d111e05f409882a0801f253447d8a9514622904692800e8017001c02389a7001a262400581db143e0244537802f01b9002e40c80070016009c37188db009200b4021803b0fbe05fc52c868f04e1004e00582fb0dc61d4c3c781831bde026439686b719aa2a0c30e400f82e20362004c007004e00341a58072800b0014015801280070334001800d00a2066c0558a651312002453a8025001e28c42f085430032269c04d856700f6064c0c5894f162601a46b3400f94ea001c013800d131202040078a1f134e026c60280110ace25540c3887300da00ec4ed8053017602345bf402580122994055819b00a2000c0068007004a006400d89a7013601ec4a7891900f2013c04a4019800e009c00686ef00ee006414c81750232334c06280650f2a32da012c00914ea001c0288027001a262453280ab0336000c04087df001e287c3f08a41134e026c3f4801113b602342b38955030e21cc1f4803a8013001c02880270156066c001800d0f1e07f40ec809b000a00940d8800914621fa44a78b131ace014c01d400983b2002403e80431995009608b85fa802b00fc15783a8801f001c013806700ed00260ec80831ebe0ea403e80430495000e0cd80250012) (ReplayFast.packedGroup 2 0x1f380cd0336000400c802100050006004800f0046350c0038059003a001400c800d0001002600186b90046002c0248d43005a001c02c801d000a003400c801b001202ac3ef853902ce02744de806f1312276c5188a410bc20234009801f00e20184008882304e623ba009c0030d72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440934 : (runProg 6 (evenMask 217) (s2440934,get4 s2440934 0) p2440934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h63 h64 h123 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2440934 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z994,Z4096,Z994,Z994⟩,(R Z1637 u128 128),Z2360⟩,⟨⟨(R Z473 u66 66),Z3488,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1163,(R (R Z4167 u63 63) u127 127),Z1163,Z1163⟩,Z1803,(R Z2563 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3721,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1383,(R u7 Z1968 7),Z2689⟩,⟨⟨(R u65 Z824 65),Z4027,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,(R (R Z2194 u44 44) u59 59),Z2807⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u64 Z3280 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1037,Z4113,Z1037,Z1037⟩,Z1695,Z2381⟩,⟨⟨Z507,Z3564,Z507,Z507⟩,(R Z1215 u72 72),Z1843,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3783,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1406,(R u71 Z2004 71),Z2721⟩,⟨⟨Z876,Z4044,Z876,Z876⟩,Z1523,Z2261,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3335,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),(R (R Z4131 u63 63) u127 127),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1730,(R Z2434 u127 127)⟩,⟨⟨Z554,Z3610,Z554,Z554⟩,(R Z1294 u58 58),Z1883,Z2651⟩,⟨⟨(R u71 Z717 71),Z3835,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1424,(R u57 Z2067 57),Z2760⟩,⟨⟨Z903,(R (R Z4062 u63 63) u127 127),Z903,Z903⟩,(R Z1558 u63 63),Z2299,(R Z2907 u128 128)⟩⟩,⟨⟨⟨Z437,Z3386,Z437,Z437⟩,⟨(R u7 Z1120 7),Z4150,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1768 u3 3),(R Z2486 u128 128)⟩,⟨⟨Z590,Z3656,Z590,Z590⟩,(R Z1346 u59 59),(R u6 Z1923 6),Z2667⟩,⟨⟨Z775,Z3875,Z775,Z775⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2141 u44 44) u58 58),Z2787⟩,⟨⟨(R Z947 u67 67),Z4079,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1590,Z2335,(R u123 (R u121 Z3040 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3183 u58 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,(R (R Z4101 u63 63) u127 127),Z1001,Z1001⟩,(R u1 Z1644 1),Z2365⟩,⟨⟨Z480,Z3505,Z480,Z480⟩,Z1191,(R Z1824 u44 44),Z2579⟩,⟨⟨(R u6 Z644 6),Z3735,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1387,(R u7 Z1976 7),Z2693⟩,⟨⟨Z847,(R (R Z4031 u63 63) u127 127),Z847,Z847⟩,Z1509,(R u123 Z2206 123),Z2819⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u64 Z3284 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4117,Z1045,Z1045⟩,Z1701,Z2393⟩,⟨⟨(R Z524 u67 67),Z3570,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u57 Z1226 57),Z1849,(R u123 Z2625 123)⟩,⟨⟨(R u70 Z679 70),Z3789,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1411,(R Z2035 u8 8),Z2736⟩,⟨⟨Z884,Z4048,Z884,Z884⟩,Z1529,Z2265,Z2863⟩⟩,⟨⟨⟨Z391,Z3351,Z391,Z391⟩,⟨(R u70 Z1089 70),Z4135,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1741 u66 66),Z2465⟩,⟨⟨Z565,Z3620,Z565,Z565⟩,Z1312,Z1890,Z2655⟩,⟨⟨(R u71 Z726 71),Z3841,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,(R u57 Z2076 57),Z2766⟩,⟨⟨Z916,Z4066,Z916,Z916⟩,Z1563,Z2311,(R Z2911 u128 128)⟩⟩,⟨⟨⟨Z451,Z3415,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4154,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1775,(R u57 Z2496 57)⟩,⟨⟨(R Z602 u5 5),Z3689,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u123 Z1366 123),(R u70 Z1938 70),Z2677⟩,⟨⟨Z784,Z3881,Z784,Z784⟩,Z1481,Z2161,Z2792⟩,⟨⟨Z951,Z4083,Z951,Z951⟩,Z1614,Z2340,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z3207 u122 122) u125 125) u128 128),Z161,Z161⟩,⟨Z1013,Z4105,Z1013,Z1013⟩,(R u1 Z1653 1),Z2369⟩,⟨⟨Z490,Z3515,Z490,Z490⟩,Z1198,Z1828,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3756,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,(R u71 Z1991 71),Z2697⟩,⟨⟨Z856,Z4035,Z856,Z856⟩,Z1513,Z2253,Z2835⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3320,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1054 u69 69),(R (R Z4122 u63 63) u127 127),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1710,Z2410⟩,⟨⟨Z529,Z3577,Z529,Z529⟩,(R u57 Z1234 57),Z1860,Z2630⟩,⟨⟨(R u7 Z694 7),Z3803,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,Z2045,(R Z2750 u125 125)⟩,⟨⟨(R Z894 u66 66),Z4052,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1533,Z2269,Z2891⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3373,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),Z4141,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1745 u66 66),Z2472⟩,⟨⟨Z570,Z3632,Z570,Z570⟩,(R (R Z1320 u89 89) u122 122),(R Z1901 u69 69),Z2659⟩,⟨⟨(R u71 Z732 71),Z3861,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1452,(R u57 Z2083 57),Z2777⟩,⟨⟨Z926,Z4071,Z926,Z926⟩,Z1572,(R (R Z2325 u105 105) u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z459,Z3433,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4158,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,(R u57 Z2503 57)⟩,⟨⟨Z612,Z3708,Z612,Z612⟩,Z1375,(R u70 Z1946 70),Z2681⟩,⟨⟨(R u1 Z798 1),Z4018,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R (R Z2167 u105 105) u122 122),Z2797⟩,⟨⟨Z973,Z4088,Z973,Z973⟩,Z1621,Z2346,Z3098⟩⟩⟩,⟨⟨⟨⟨Z187,(R u64 Z3276 64),Z187,Z187⟩,⟨Z1031,Z4109,Z1031,Z1031⟩,(R u65 Z1673 65),Z2376⟩,⟨⟨Z501,Z3545,Z501,Z501⟩,Z1207,Z1837,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3776,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R u71 Z1999 71),Z2702⟩,⟨⟨(R Z866 u2 2),Z4039,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1518,Z2257,Z2844⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3327,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1063 6),Z4126,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1722,Z2419⟩,⟨⟨(R Z550 u44 44),Z3591,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1277,(R Z1876 u5 5),Z2647⟩,⟨⟨(R u7 Z703 7),Z3824,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1419,Z2054,Z2754⟩,⟨⟨Z898,Z4057,Z898,Z898⟩,Z1539,Z2274,Z2898⟩⟩,⟨⟨⟨Z427,Z3380,Z427,Z427⟩,⟨(R u70 Z1103 70),(R (R Z4146 u63 63) u127 127),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,(R Z2482 u128 128)⟩,⟨⟨Z577,Z3645,Z577,Z577⟩,Z1336,(R u6 Z1914 6),Z2663⟩,⟨⟨(R Z761 u8 8),Z3866,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1457,Z2126,Z2783⟩,⟨⟨Z935,Z4075,Z935,Z935⟩,(R Z1585 u127 127),Z2329,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3446,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1153 71),Z4163,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1796 u67 67),Z2547⟩,⟨⟨Z619,Z3715,Z619,Z619⟩,Z1379,(R u70 Z1951 70),Z2685⟩,⟨⟨(R u1 Z809 1),Z4022,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1492,Z2181,Z2803⟩,⟨⟨Z978,Z4092,Z978,Z978⟩,Z1630,Z2356,(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3172 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z998,Z4098,Z998,Z998⟩,(R Z1638 u128 128),Z2361⟩,⟨⟨Z474,Z3489,Z474,Z474⟩,Z1174,Z1809,(R Z2565 u58 58)⟩,⟨⟨Z633,Z3722,Z633,Z633⟩,Z1384,(R u7 Z1971 7),Z2690⟩,⟨⟨(R u65 Z830 65),Z4028,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1502,(R (R Z2195 u44 44) u59 59),Z2812⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u64 Z3281 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,Z4114,Z1039,Z1039⟩,Z1696,Z2382⟩,⟨⟨Z510,Z3566,Z510,Z510⟩,(R u57 Z1220 57),Z1846,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3784,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1407,Z2005,Z2722⟩,⟨⟨Z878,Z4045,Z878,Z878⟩,Z1525,Z2262,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3337,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4132,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,Z2435⟩,⟨⟨Z556,Z3611,Z556,Z556⟩,(R Z1295 u58 58),Z1884,Z2652⟩,⟨⟨(R u71 Z720 71),Z3837,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1425,(R u57 Z2070 57),Z2761⟩,⟨⟨Z905,Z4063,Z905,Z905⟩,(R Z1559 u63 63),Z2301,Z2908⟩⟩,⟨⟨⟨Z440,Z3388,Z440,Z440⟩,⟨(R u7 Z1124 7),Z4151,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1769 u3 3),(R Z2487 u128 128)⟩,⟨⟨Z596,Z3658,Z596,Z596⟩,(R Z1347 u59 59),(R u6 Z1924 6),Z2674⟩,⟨⟨Z777,Z3876,Z777,Z777⟩,(R Z1478 u125 125),(R (R Z2143 u44 44) u58 58),Z2788⟩,⟨⟨(R Z948 u67 67),Z4080,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u64 Z1591 64),Z2336,(R u123 (R u121 Z3041 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3204,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,Z4102,Z1002,Z1002⟩,(R u1 Z1647 1),Z2366⟩,⟨⟨Z481,Z3508,Z481,Z481⟩,Z1193,(R Z1825 u44 44),Z2580⟩,⟨⟨(R u6 Z647 6),Z3739,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1388,(R u7 Z1977 7),Z2694⟩,⟨⟨Z849,Z4032,Z849,Z849⟩,Z1510,(R Z2218 u105 105),(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3317,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4119,Z1048,Z1048⟩,Z1704,Z2395⟩,⟨⟨(R Z525 u67 67),Z3572,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u57 Z1229 57),Z1850,Z2627⟩,⟨⟨Z682,Z3791,Z682,Z682⟩,Z1412,Z2038,Z2742⟩,⟨⟨Z886,Z4049,Z886,Z886⟩,Z1530,Z2266,Z2886⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3352,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4138,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1742 u66 66),Z2466⟩,⟨⟨Z566,Z3621,Z566,Z566⟩,(R (R Z1317 u89 89) u122 122),Z1892,Z2656⟩,⟨⟨(R u71 Z727 71),Z3854,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1449,(R u57 Z2078 57),Z2770⟩,⟨⟨(R Z919 u3 3),Z4067,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1565,Z2317,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z453,Z3424,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4155,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,(R u57 Z2497 57)⟩,⟨⟨Z607,Z3690,Z607,Z607⟩,(R u123 Z1367 123),(R u70 Z1940 70),Z2678⟩,⟨⟨(R Z786 u72 72),Z4015,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1482,(R (R Z2164 u105 105) u122 122),Z2793⟩,⟨⟨Z954,Z4084,Z954,Z954⟩,Z1616,Z2341,(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z3209 u122 122) u125 125),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1019,Z4106,Z1019,Z1019⟩,(R u1 Z1659 1),Z2371⟩,⟨⟨Z493,Z3521,Z493,Z493⟩,Z1200,Z1831,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3757,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1392,(R u71 Z1993 71),Z2698⟩,⟨⟨Z858,Z4036,Z858,Z858⟩,Z1514,Z2254,Z2836⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3321,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z4123,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1716 u2 2),Z2412⟩,⟨⟨Z530,Z3578,Z530,Z530⟩,(R u57 Z1235 57),Z1863,Z2639⟩,⟨⟨(R u7 Z695 7),Z3806,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,Z2048,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z895 u66 66),Z4053,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1534,Z2271,Z2892⟩⟩,⟨⟨⟨Z421,Z3375,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4143,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2474⟩,⟨⟨Z574,Z3641,Z574,Z574⟩,(R Z1321 u122 122),(R Z1902 u69 69),Z2660⟩,⟨⟨Z735,Z3862,Z735,Z735⟩,Z1453,Z2117,Z2780⟩,⟨⟨Z928,Z4072,Z928,Z928⟩,(R Z1582 u127 127),(R Z2326 u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z460,Z3437,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4160,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1786,(R u57 Z2505 57)⟩,⟨⟨Z613,Z3710,Z613,Z613⟩,Z1376,(R u70 Z1947 70),Z2682⟩,⟨⟨(R u1 Z800 1),Z4019,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,(R (R Z2168 u105 105) u122 122),Z2800⟩,⟨⟨Z975,(R (R Z4089 u63 63) u127 127),Z975,Z975⟩,Z1624,Z2348,(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u64 Z3277 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1032,Z4110,Z1032,Z1032⟩,(R u65 Z1679 65),Z2377⟩,⟨⟨Z503,Z3546,Z503,Z503⟩,(R Z1210 u72 72),Z1839,Z2594⟩,⟨⟨(R u70 Z667 70),Z3778,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,(R u71 Z2000 71),Z2706⟩,⟨⟨(R Z868 u2 2),Z4041,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1519,Z2258,Z2845⟩⟩,⟨⟨⟨Z368,Z3328,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4127,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1724,Z2421⟩,⟨⟨(R Z551 u44 44),Z3596,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1291 u58 58),Z1879,Z2648⟩,⟨⟨(R u7 Z704 7),Z3825,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1420,(R Z2059 u72 72),Z2755⟩,⟨⟨Z899,Z4058,Z899,Z899⟩,Z1540,Z2276,Z2901⟩⟩,⟨⟨⟨Z431,Z3382,Z431,Z431⟩,⟨Z1105,Z4147,Z1105,Z1105⟩,Z1754,Z2483⟩,⟨⟨Z578,Z3651,Z578,Z578⟩,Z1339,(R u6 Z1918 6),Z2664⟩,⟨⟨(R Z763 u8 8),Z3868,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1462,Z2135,Z2784⟩,⟨⟨Z937,(R (R Z4076 u63 63) u127 127),Z937,Z937⟩,(R Z1586 u127 127),Z2330,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3454,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1155 71),(R (R Z4164 u63 63) u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1797 u67 67),Z2554⟩,⟨⟨Z622,Z3716,Z622,Z622⟩,Z1380,Z1952,Z2686⟩,⟨⟨(R u1 Z811 1),Z4023,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,Z2185,Z2804⟩,⟨⟨Z981,Z4093,Z981,Z981⟩,Z1634,Z2357,(R u57 Z3122 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u64 Z3173 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z999,Z4099,Z999,Z999⟩,(R Z1639 u128 128),Z2362⟩,⟨⟨Z477,Z3495,Z477,Z477⟩,Z1181,(R Z1820 u44 44),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3724,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1385,(R u7 Z1973 7),Z2691⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4029,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1505,(R Z2196 u59 59),Z2813⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u64 Z3282 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1041,Z4115,Z1041,Z1041⟩,Z1698,Z2383⟩,⟨⟨(R Z521 u67 67),Z3568,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1223 57),Z1847,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3786,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1408,Z2011,Z2725⟩,⟨⟨Z880,Z4046,Z880,Z880⟩,Z1526,Z2263,Z2859⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3339,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1079,Z4133,Z1079,Z1079⟩,Z1733,Z2437⟩,⟨⟨Z557,Z3613,Z557,Z557⟩,Z1307,Z1886,Z2653⟩,⟨⟨(R u71 Z721 71),Z3839,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1426,(R u57 Z2072 57),Z2762⟩,⟨⟨Z907,Z4064,Z907,Z907⟩,Z1561,Z2304,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3390,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1127 7),(R (R Z4152 u63 63) u127 127),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,(R u57 Z2490 57)⟩,⟨⟨Z599,Z3661,Z599,Z599⟩,(R u123 Z1358 123),(R u6 Z1925 6),Z2675⟩,⟨⟨Z778,Z3877,Z778,Z778⟩,(R (R Z1479 u89 89) u125 125),Z2154,Z2790⟩,⟨⟨(R Z949 u67 67),Z4081,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1595,Z2337,(R (R u123 Z3050 123) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1003,Z4103,Z1003,Z1003⟩,(R u1 Z1649 1),Z2367⟩,⟨⟨Z484,Z3509,Z484,Z484⟩,Z1194,Z1826,Z2583⟩,⟨⟨(R u6 Z648 6),Z3746,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,(R u7 Z1978 7),Z2695⟩,⟨⟨Z850,Z4033,Z850,Z850⟩,Z1511,Z2250,(R Z2831 u63 63)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3318,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1051 u69 69),Z4120,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1705,(R Z2406 u63 63)⟩,⟨⟨(R Z526 u67 67),Z3574,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1231 57),Z1851,(R u123 Z2628 123)⟩,⟨⟨Z686,Z3792,Z686,Z686⟩,Z1413,Z2042,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z889,Z4050,Z889,Z889⟩,Z1531,Z2267,Z2888⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3353,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),(R (R Z4139 u63 63) u127 127),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1743 u66 66),Z2468⟩,⟨⟨Z567,Z3627,Z567,Z567⟩,(R (R Z1318 u89 89) u122 122),Z1895,Z2657⟩,⟨⟨(R u71 Z729 71),Z3858,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1450,(R u57 Z2080 57),Z2771⟩,⟨⟨(R Z921 u3 3),Z4068,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1566,(R (R Z2323 u105 105) u125 125),(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z454,Z3427,Z454,Z454⟩,⟨(R u71 Z1142 71),Z4156,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,(R u57 Z2499 57)⟩,⟨⟨Z609,Z3696,Z609,Z609⟩,(R u123 Z1368 123),(R u70 Z1941 70),Z2679⟩,⟨⟨(R Z787 u72 72),Z4016,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1485,(R Z2165 u105 105),Z2794⟩,⟨⟨Z959,Z4085,Z959,Z959⟩,Z1618,Z2342,(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z3210 u122 122) u128 128),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1022,Z4107,Z1022,Z1022⟩,Z1661,Z2372⟩,⟨⟨(R Z495 u3 3),Z3524,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1202,Z1834,(R Z2590 u113 113)⟩,⟨⟨Z656,Z3763,Z656,Z656⟩,Z1393,(R u71 Z1994 71),Z2699⟩,⟨⟨Z860,Z4037,Z860,Z860⟩,Z1516,Z2255,Z2838⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z4124,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1720,Z2413⟩,⟨⟨Z535,Z3579,Z535,Z535⟩,Z1269,Z1866,(R u123 Z2640 123)⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,Z2049,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z896 u66 66),Z4054,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1535,Z2272,Z2895⟩⟩,⟨⟨⟨Z424,Z3376,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4144,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,Z2476⟩,⟨⟨Z575,Z3642,Z575,Z575⟩,Z1322,Z1905,Z2661⟩,⟨⟨Z739,Z3863,Z739,Z739⟩,Z1454,Z2122,Z2781⟩,⟨⟨Z929,Z4073,Z929,Z929⟩,(R Z1583 u127 127),(R (R Z2327 u105 105) u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z463,Z3439,Z463,Z463⟩,⟨(R u71 Z1150 71),(R (R Z4161 u63 63) u127 127),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1794 u67 67),(R u57 Z2506 57)⟩,⟨⟨Z616,Z3712,Z616,Z616⟩,Z1377,(R u70 Z1949 70),Z2683⟩,⟨⟨(R u1 Z802 1),Z4020,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R Z2169 u122 122),Z2801⟩,⟨⟨Z976,Z4090,Z976,Z976⟩,Z1625,Z2351,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u64 Z3278 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1034,Z4111,Z1034,Z1034⟩,(R (R Z1687 u105 105) u113 113),Z2378⟩,⟨⟨Z504,Z3547,Z504,Z504⟩,(R Z1212 u72 72),Z1841,Z2604⟩,⟨⟨(R u70 Z668 70),Z3780,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,(R u71 Z2002 71),Z2707⟩,⟨⟨Z873,Z4042,Z873,Z873⟩,Z1520,Z2259,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3331,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4128,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,(R Z2432 u127 127)⟩,⟨⟨(R Z552 u44 44),Z3598,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1292 u58 58),Z1880,Z2649⟩,⟨⟨(R u7 Z706 7),Z3830,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,(R Z2060 u72 72),Z2758⟩,⟨⟨Z900,Z4060,Z900,Z900⟩,Z1545,Z2283,Z2904⟩⟩,⟨⟨⟨Z433,Z3384,Z433,Z433⟩,⟨(R u7 Z1116 7),Z4148,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,(R Z2484 u128 128)⟩,⟨⟨Z579,Z3652,Z579,Z579⟩,(R Z1344 u59 59),(R u6 Z1920 6),Z2665⟩,⟨⟨Z771,Z3873,Z771,Z771⟩,Z1468,(R (R Z2138 u44 44) u58 58),Z2785⟩,⟨⟨Z939,Z4077,Z939,Z939⟩,Z1587,Z2332,(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3469,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1156 71),Z4165,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1798 u67 67),Z2557⟩,⟨⟨Z625,Z3718,Z625,Z625⟩,Z1381,Z1958,Z2687⟩,⟨⟨Z814,Z4025,Z814,Z814⟩,Z1494,(R (R Z2191 u44 44) u59 59),Z2805⟩,⟨⟨Z990,Z4094,Z990,Z990⟩,(R Z1635 u128 128),Z2358,(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3174 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,Z4100,Z1000,Z1000⟩,Z1640,Z2363⟩,⟨⟨Z478,Z3501,Z478,Z478⟩,(R Z1187 u8 8),(R Z1823 u44 44),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3733,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1386,(R u7 Z1974 7),Z2692⟩,⟨⟨Z845,Z4030,Z845,Z845⟩,Z1508,(R u123 Z2202 123),Z2818⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u64 Z3283 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4116,Z1043,Z1043⟩,Z1699,Z2387⟩,⟨⟨(R Z522 u67 67),Z3569,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1225 57),Z1848,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3787,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1409,Z2028,Z2729⟩,⟨⟨Z882,(R (R Z4047 u63 63) u127 127),Z882,Z882⟩,Z1528,Z2264,Z2862⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3341,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z4134,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,Z2463⟩,⟨⟨Z561,Z3615,Z561,Z561⟩,Z1309,Z1889,Z2654⟩,⟨⟨(R u71 Z723 71),Z3840,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u57 Z2074 57),Z2764⟩,⟨⟨Z913,Z4065,Z913,Z913⟩,Z1562,Z2306,(R Z2910 u128 128)⟩⟩,⟨⟨⟨Z450,Z3408,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4153,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,(R u57 Z2493 57)⟩,⟨⟨(R Z601 u5 5),Z3670,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,(R u70 Z1935 70),Z2676⟩,⟨⟨Z781,Z3878,Z781,Z781⟩,(R (R Z1480 u89 89) u125 125),Z2158,Z2791⟩,⟨⟨(R Z950 u67 67),Z4082,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1608,Z2339,Z3052⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z3206 u122 122) u125 125) u128 128),Z141,Z141⟩,⟨Z1004,Z4104,Z1004,Z1004⟩,(R u1 Z1650 1),Z2368⟩,⟨⟨Z487,Z3512,Z487,Z487⟩,Z1196,Z1827,Z2586⟩,⟨⟨(R u6 Z650 6),Z3749,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,(R u71 Z1988 71),Z2696⟩,⟨⟨Z854,Z4034,Z854,Z854⟩,Z1512,Z2252,Z2833⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3319,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z4121,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1707,Z2409⟩,⟨⟨Z527,Z3575,Z527,Z527⟩,(R u57 Z1232 57),Z1852,(R u123 Z2629 123)⟩,⟨⟨(R u7 Z691 7),Z3801,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1414,Z2043,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z892 u66 66),Z4051,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1532,Z2268,Z2889⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3372,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4140,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1744 u66 66),Z2470⟩,⟨⟨Z569,Z3629,Z569,Z569⟩,(R (R Z1319 u89 89) u122 122),(R Z1900 u69 69),Z2658⟩,⟨⟨(R u71 Z730 71),Z3859,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1451,(R u57 Z2081 57),Z2776⟩,⟨⟨Z925,Z4070,Z925,Z925⟩,Z1571,(R Z2324 u105 105),(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z457,Z3432,Z457,Z457⟩,⟨(R u71 Z1144 71),(R (R Z4157 u63 63) u127 127),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1783,(R u57 Z2502 57)⟩,⟨⟨Z610,Z3707,Z610,Z610⟩,(R Z1369 u89 89),(R u70 Z1944 70),Z2680⟩,⟨⟨(R u1 Z795 1),Z4017,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R (R Z2166 u105 105) u122 122),Z2796⟩,⟨⟨Z972,Z4086,Z972,Z972⟩,Z1619,Z2345,(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u64 Z3275 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z1027 u5 5),Z4108,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),Z2374⟩,⟨⟨(R Z496 u3 3),Z3533,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1204,Z1836,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3775,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R u71 Z1997 71),Z2700⟩,⟨⟨Z863,Z4038,Z863,Z863⟩,Z1517,Z2256,Z2839⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3325,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4125,Z1057,Z1057⟩,Z1721,Z2415⟩,⟨⟨Z548,Z3589,Z548,Z548⟩,Z1274,Z1869,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z701 7),Z3823,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1418,Z2051,Z2753⟩,⟨⟨(R Z897 u66 66),Z4056,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1537,Z2273,Z2897⟩⟩,⟨⟨⟨Z425,Z3378,Z425,Z425⟩,⟨(R u70 Z1102 70),Z4145,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,Z2479⟩,⟨⟨Z576,Z3644,Z576,Z576⟩,Z1330,(R u6 Z1912 6),Z2662⟩,⟨⟨Z751,Z3864,Z751,Z751⟩,Z1456,Z2124,Z2782⟩,⟨⟨Z931,Z4074,Z931,Z931⟩,(R Z1584 u127 127),(R (R Z2328 u105 105) u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z466,Z3445,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4162,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1795 u67 67),Z2541⟩,⟨⟨Z618,Z3713,Z618,Z618⟩,Z1378,(R u70 Z1950 70),Z2684⟩,⟨⟨(R u1 Z806 1),Z4021,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,Z2170,Z2802⟩,⟨⟨Z977,Z4091,Z977,Z977⟩,Z1627,Z2353,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u64 Z3279 64),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1035,(R (R Z4112 u63 63) u127 127),Z1035,Z1035⟩,Z1693,Z2380⟩,⟨⟨Z506,Z3563,Z506,Z506⟩,(R Z1214 u72 72),Z1842,Z2610⟩,⟨⟨(R u70 Z670 70),Z3782,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,(R u71 Z2003 71),Z2719⟩,⟨⟨Z875,Z4043,Z875,Z875⟩,Z1522,Z2260,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3333,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4130,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,(R Z2433 u127 127)⟩,⟨⟨(R Z553 u44 44),Z3602,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1293 u58 58),Z1881,Z2650⟩,⟨⟨(R u71 Z714 71),Z3833,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1422,(R Z2061 u72 72),Z2759⟩,⟨⟨Z902,Z4061,Z902,Z902⟩,Z1546,Z2297,(R Z2906 u128 128)⟩⟩,⟨⟨⟨Z434,Z3385,Z434,Z434⟩,⟨(R u7 Z1118 7),Z4149,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,(R Z2485 u128 128)⟩,⟨⟨Z580,Z3653,Z580,Z580⟩,(R Z1345 u59 59),(R u6 Z1921 6),Z2666⟩,⟨⟨Z772,Z3874,Z772,Z772⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2140 u44 44) u58 58),Z2786⟩,⟨⟨(R Z945 u67 67),Z4078,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1589,Z2334,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3477,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1158,(R (R Z4166 u63 63) u127 127),Z1158,Z1158⟩,Z1799,(R Z2562 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3719,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1382,(R u7 Z1965 7),Z2688⟩,⟨⟨(R u65 Z821 65),Z4026,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R (R Z2193 u44 44) u59 59),Z2806⟩,⟨⟨Z992,Z4095,Z992,Z992⟩,(R Z1636 u128 128),Z2359,(R u57 Z3124 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440934 ok2440934)
