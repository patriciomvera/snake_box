import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2438390 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3211569) (lf 548883) (lf 548883)) (lf 4228243495) (lf 118211393151171) (lf 62129454227529)) (node (node (lf 100615985488019) (lf 117659958689846) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 15906480325) (lf 139104396091621)) (node (node (lf 14966579355) (lf 139652339056726) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 122060287959238) (lf 9445818464107210014896)) (node (lf 127005875364007) (lf 106115691421873) (lf 69825364451359) (lf 2072701))) (node (node (node (lf 13691617436) (lf 105563317338136) (lf 13691617436) (lf 13691617436)) (lf 62125695672361) (lf 3837319128084159954952) (lf 136904835915977)) (node (node (lf 119307817394327) (lf 125356808634426) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136281) (lf 16040714439) (lf 62129856929871)) (node (node (lf 2617548835) (lf 126459138850916) (lf 2617548835) (lf 2617548835)) (lf 106115557138605) (lf 119311441764553) (lf 8389599349)) (node (lf 97318121824421) (lf 9445602264933595545776) (lf 6778806307) (lf 2089087))) (node (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 1080969475564863656) (lf 8560262142083443769540) (lf 9150634525732254580904)) (node (node (lf 87421711769747) (lf 136352327729216) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719513) (lf 6107619411) (lf 140203907735727)) (node (node (lf 95119098552483) (lf 138554572243056) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211743) (lf 52233044189259) (lf 8523800631)) (node (lf 8560118009301034123428) (lf 55530505183301) (lf 129757741613220) (lf 141304358969585))) (node (node (node (lf 954862087250813074) (lf 109963242962996) (lf 954862087250813074) (lf 954862087250813074)) (lf 101716973625493) (lf 1053955576194228418) (lf 59930565189677)) (node (node (lf 10805813397) (lf 1736788) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594024) (lf 118761551593620) (lf 141303419363565)) (node (lf 30239321546787) (lf 105015911309487) (lf 12839352759550854397980) (lf 140754200363192)) (node (lf 4094009387) (lf 1026937276964839618) (lf 130857454854310) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 963883583378350274) (lf 57731139051561)) (node (node (lf 819742003801809042) (lf 126456051843126) (lf 819742003801809042) (lf 819742003801809042)) (lf 855785096552431766) (lf 6376005711) (lf 139104396091565)) (node (node (lf 8191210140627843104918) (lf 128657491050586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311917) (lf 122060220711062) (lf 9445818463007429755056)) (node (lf 1035927981531660455) (lf 106115691389089) (lf 122610245099727) (lf 68726725247036))) (node (node (node (lf 1695919) (lf 119856968712216) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 110514274869385) (lf 132506789388489)) (node (node (lf 88520954912905) (lf 136351925076026) (lf 88520954912905) (lf 88520954912905)) (lf 31339638497305) (lf 1513254010252525640) (lf 69826572574799)) (node (node (lf 11476967587) (lf 138553766936676) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 119311441666201) (lf 8389566565)) (node (lf 101716705222823) (lf 9445602263833815416992) (lf 4280131071041755430980) (lf 69826371108926))) (node (node (node (lf 86321931657363) (lf 119858042454056) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 8560262142083443769480) (lf 495455339820105802)) (node (node (lf 120407060603027) (lf 117661166649416) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297241) (lf 48933972369429) (lf 140203773452495)) (node (node (lf 125905692565667) (lf 139654889193596) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705591) (lf 14832853147) (lf 2039929)) (node (lf 8560118009301034107016) (lf 117111478853827) (lf 61029942616103) (lf 141304224751809))) (node (node (node (lf 47830433718291) (lf 1474612) (lf 47830433718291) (lf 47830433718291)) (lf 101167217803412) (lf 6241755211) (lf 68727060930637)) (node (node (lf 14832345237) (lf 131955623329876) (lf 14832345237) (lf 14832345237)) (lf 9150449853405299277976) (lf 52232775721031) (lf 141303419363537)) (node (lf 56628540153895) (lf 140200551833759) (lf 139103053717709) (lf 1153058409375531192)) (node (lf 12684992683) (lf 56629748359235) (lf 1908841) (lf 3260685)))) (node (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 1035945575865442498) (lf 66527500509225)) (node (node (lf 963870386419851410) (lf 138550679928886) (lf 963870386419851410) (lf 963870386419851410)) (lf 31339772813353) (lf 14027448523) (lf 9298240007368016167084)) (node (node (lf 88521357631641) (lf 139652607492186) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187765) (lf 48934106603545) (lf 958515)) (node (lf 31338833174565) (lf 141300197744801) (lf 1144036915530088654) (lf 17249050845))) (node (node (node (lf 10403094675) (lf 128653061865496) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 119310502125705) (lf 128108474212521)) (node (node (lf 119307280490633) (lf 116561118134336) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023593) (lf 132505178595529) (lf 69826438324271)) (node (node (lf 55528088969251) (lf 136354877866086) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401697964) (lf 136903762026649) (lf 7852564533)) (node (lf 128104447402121) (lf 13624729795) (lf 4280131071041755185188) (lf 17249067231))) (node (node (node (lf 117108525670547) (lf 128654135607336) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 113813212455107) (lf 15906726059)) (node (node (lf 981871590655615122) (lf 126457259802696) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 4280040988602572242964) (lf 8855513644349823500462)) (node (lf 125906229469349) (lf 106115691405495) (lf 999920078253801626) (lf 4464643554372395663416)) (node (lf 102815948431523) (lf 125908377182403) (lf 4353900032388126785574) (lf 1157564759124410560))) (node (node (node (lf 47832447049751) (lf 131953475846196) (lf 47832447049751) (lf 47832447049751)) (lf 2287648496959042666518) (lf 14027432139) (lf 132507057873125)) (node (node (lf 4228112407) (lf 119861129461846) (lf 4228112407) (lf 4228112407)) (lf 279255615845777434) (lf 4353854988144777773078) (lf 132507057856689)) (node (lf 100616656707747) (lf 9371810785588751483038) (lf 1135028616763703452) (lf 2072763)) (node (lf 15906250925) (lf 56630687948871) (lf 57731273498665) (lf 3260687)))) (node (node (node (node (lf 147339658756124) (lf 92369177608216) (lf 147339658756124) (lf 147339658756124)) (lf 8781505959783715651750) (lf 40136939708425) (lf 128108608659625)) (node (node (lf 84122774184073) (lf 116560715481146) (lf 84122774184073) (lf 84122774184073)) (lf 35737953558553) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 88521290514584) (lf 1966192) (lf 88521290514584) (lf 88521290514584)) (lf 103916399665309) (lf 66526426865737) (lf 811091)) (node (lf 3837138962656239321096) (lf 141300197728433) (lf 1144036915261587614) (lf 141304224653533))) (node (node (node (lf 15944596496403) (lf 139648178307096) (lf 15944596496403) (lf 15944596496403)) (lf 864788446912544936) (lf 114912455598217) (lf 136904835670185)) (node (node (lf 7969822190145161576596) (lf 125357211287616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974313) (lf 131955422773448) (lf 140203907735783)) (node (node (lf 55528894308389) (lf 136355146301546) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 1117012018962530456) (lf 8121147479)) (node (lf 128105521160357) (lf 55530236715075) (lf 130307497435301) (lf 17114587327))) (node (node (node (lf 117110136316053) (lf 139649252048936) (lf 117110136316053) (lf 117110136316053)) (lf 4279896855820162596884) (lf 120410416439491) (lf 68727060930667)) (node (node (lf 10805813403) (lf 138551887888456) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 119311307415701) (lf 62129856913457)) (node (lf 1026919682362613922) (lf 106115691372703) (lf 68725718605901) (lf 141303956185273)) (node (lf 1053944579064430763) (lf 125908377247941) (lf 131407277777063) (lf 3162371))) (node (node (node (lf 118207768879251) (lf 102266795671606) (lf 118207768879251) (lf 118207768879251)) (lf 4353710855362368028694) (lf 14027432133) (lf 130307900350669)) (node (node (lf 12819112095) (lf 128657222615126) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 122610110881991) (lf 141303419314385)) (node (lf 127005875314855) (lf 292768064666533936) (lf 52232909938767) (lf 1925339)) (node (lf 8707709976289488486564) (lf 127007083520195) (lf 66527500755017) (lf 3178789))))) (node (node (node (node (node (lf 141841429446674) (lf 3342663) (lf 141841429446674) (lf 141841429446674)) (lf 7449600047) (lf 127007486173379) (lf 62129454227497)) (node (node (lf 118208171532435) (lf 119858981978166) (lf 118208171532435) (lf 118208171532435)) (lf 104465954168998) (lf 15906611405) (lf 132507057823949)) (node (node (lf 12819095703) (lf 1785946) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 122060287959190) (lf 8892402629997261095088)) (node (lf 819750800968704162) (lf 106115691421857) (lf 69825364418639) (lf 68727262249052))) (node (node (node (lf 148439304618014) (lf 109961363914776) (lf 148439304618014) (lf 148439304618014)) (lf 62126769446953) (lf 114912455614661) (lf 136904835915945)) (node (node (lf 101715094462601) (lf 126456320278586) (lf 101715094462601) (lf 101715094462601)) (lf 35737953542185) (lf 16040845519) (lf 62129856929839)) (node (node (lf 2886000675) (lf 128658162139236) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 136903762043093) (lf 8121131109)) (node (lf 101716168335525) (lf 9445602264933595545760) (lf 7181492323) (lf 69826908110942))) (node (node (node (lf 46731190542357) (lf 109962437656616) (lf 46731190542357) (lf 46731190542357)) (lf 3691421747) (lf 7969930299079227113608) (lf 9150666052579047833768)) (node (node (lf 102815008792731) (lf 138551351017536) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184567) (lf 5839151171) (lf 140203773485287)) (node (node (lf 99517145063587) (lf 139654083887216) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956087) (lf 52233044189211) (lf 7986798679)) (node (lf 8560081976655523119240) (lf 55531042054213) (lf 1062977070777794724) (lf 141304358969537))) (node (node (node (lf 954862087519248530) (lf 116560312827956) (lf 954862087519248530) (lf 954862087519248530)) (lf 103915996881045) (lf 1053962173398221003) (lf 68726792478797)) (node (node (lf 12684894365) (lf 125358553464916) (lf 12684894365) (lf 12684894365)) (lf 9150449853405433594008) (lf 120960574849172) (lf 132507192107217)) (node (lf 56627600613411) (lf 105015911309471) (lf 121510733455565) (lf 140754200232120)) (node (lf 3288703013) (lf 1026937276964864197) (lf 127558852591782) (lf 3178765)))) (node (node (node (node (lf 13020446866) (lf 3277149) (lf 13020446866) (lf 13020446866)) (lf 16040468655) (lf 1035941177416278210) (lf 66528037642313)) (node (node (lf 963857191877664914) (lf 128655075131446) (lf 963857191877664914) (lf 963857191877664914)) (lf 104465886920854) (lf 6375989319) (lf 139104127590605)) (node (node (lf 1318945) (lf 131956025983066) (lf 1318945) (lf 1318945)) (lf 68723839311901) (lf 1777753) (lf 974965)) (node (lf 1035927981531652258) (lf 141300197744825) (lf 122610245099679) (lf 563013732344234044))) (node (node (node (lf 13825851550) (lf 1245208) (lf 13825851550) (lf 13825851550)) (lf 106114751783081) (lf 119311039013063) (lf 132506789388457)) (node (node (lf 101715631349909) (lf 138550948364346) (lf 101715631349909) (lf 101715631349909)) (lf 66524279119913) (lf 1513271052884099148) (lf 69826572574767)) (node (node (lf 11476983971) (lf 139653278580836) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 136903762043033) (lf 8389566549)) (node (lf 128104984289447) (lf 1597507) (lf 4280131071041755430948) (lf 572022031244836926))) (node (node (node (lf 99516071190675) (lf 1376296) (lf 99516071190675) (lf 99516071190675)) (lf 3691405347) (lf 8560262142083443753096) (lf 495455339820105770)) (node (node (lf 102815008776339) (lf 119860189937736) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 51133264076821) (lf 140203773452463)) (node (lf 125906229436579) (lf 69823216705583) (lf 14967070923) (lf 545000433883349080)) (node (lf 58827831894059) (lf 125907571876035) (lf 61029808365607) (lf 141304224686273))) (node (node (node (lf 30238650343447) (lf 125356405981236) (lf 30238650343447) (lf 30238650343447)) (lf 103366241058964) (lf 5436448837) (lf 68727060930605)) (node (node (lf 14832607389) (lf 136353669906516) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 52232641470535) (lf 141303419363505)) (node (lf 56628540137507) (lf 7084410014100092207262) (lf 139103053717661) (lf 2089213)) (node (lf 15906218155) (lf 47834058006599) (lf 62129454243941) (lf 3162383)))) (node (node (node (node (lf 11275534473) (lf 3252619) (lf 11275534473) (lf 11275534473)) (lf 12819226791) (lf 1646665) (lf 132506789404901)) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (lf 31339772813337) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 106113677910173) (lf 1867876) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 66526426882121) (lf 974947)) (node (lf 31339370061861) (lf 106115557171377) (lf 1004422578034032798) (lf 17249050813))) (node (node (node (lf 10403111059) (lf 131951596797976) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 128106595147913) (lf 136905372803273)) (node (node (lf 119309428007061) (lf 117660629778496) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023577) (lf 132505178579145) (lf 69826438291535)) (node (node (lf 55528894275619) (lf 138553901154406) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697948) (lf 136903761928345) (lf 7852433461)) (node (lf 101716705222821) (lf 111063963566275) (lf 130307766132933) (lf 17249067199))) (node (node (node (lf 117110136283283) (lf 131952670539816) (lf 117110136283283) (lf 117110136283283)) (lf 2213861519564692815892) (lf 120410416455883) (lf 1071986469458493610)) (node (node (lf 1286173) (lf 128656283091016) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 4280059003001081724948) (lf 9372026984762365821102)) (node (lf 125906229502117) (lf 106115691405487) (lf 1810525) (lf 545000433077911608)) (node (lf 129204227498147) (lf 117111747322053) (lf 4353927054535982366758) (lf 1157564759124345024))) (node (node (node (lf 10256632915856673923090) (lf 136351522422836) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 4353710855362368127014) (lf 13758980293) (lf 132507057873101)) (node (node (lf 6375858207) (lf 1753174) (lf 6375858207) (lf 6375858207)) (lf 12819341499) (lf 4353827965996922093590) (lf 141303419347153)) (node (lf 127004935774371) (lf 9371810785588483047582) (lf 1135028616763637916) (lf 2089195)) (node (lf 12684992677) (lf 12027736546106405347394) (lf 66528037642343) (lf 3293455)))) (node (node (node (node (lf 1417373) (lf 98966247473176) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 48933166964745) (lf 136905372803303)) (node (node (lf 101715094462613) (lf 117660227125306) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023607) (lf 14966972619) (lf 1957999)) (node (node (lf 105563922088092) (lf 2031736) (lf 105563922088092) (lf 105563922088092)) (lf 139100906021045) (lf 48933972287513) (lf 811059)) (node (lf 3837174991453258285064) (lf 141300197728417) (lf 6913040483) (lf 141304224653501))) (node (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 1080961229026328744) (lf 128107668906181) (lf 9150666052579048063176)) (node (node (lf 7969822186296669536392) (lf 126456722931776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974297) (lf 131955422757064) (lf 132507192058063)) (node (node (lf 55528894341157) (lf 138554169589866) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 1117012018962432152) (lf 8121147447)) (node (lf 128104447385737) (lf 55530505150531) (lf 129757943210180) (lf 1153061708313116862))) (node (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (lf 4279914870218672078868) (lf 129206509461699) (lf 62129722712141)) (node (node (lf 10537361557) (lf 139651399532616) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 121510330671253) (lf 508967238281003088)) (node (lf 1026919682631049378) (lf 140200686117047) (lf 68725718605853) (lf 141303956054201)) (node (lf 1053944578930204834) (lf 954875284611965122) (lf 128108608413863) (lf 3195139))) (node (node (node (lf 100615985504407) (lf 105565330604086) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091751) (lf 14832771277) (lf 130307900350637)) (node (node (lf 14966595743) (lf 131955757547606) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 122610110881943) (lf 141303419314353)) (node (lf 100617059360931) (lf 292768064666533920) (lf 69825364451415) (lf 1925307)) (node (lf 3288719399) (lf 118211393167559) (lf 66527500754985) (lf 3195173))))) (node (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (lf 11879702699) (lf 127008023044291) (lf 66527500738633)) (node (node (lf 118209782145171) (lf 1490998) (lf 118209782145171) (lf 118209782145171)) (lf 104465954168982) (lf 8707854109071898132676) (lf 132507057823917)) (node (node (lf 14966579351) (lf 125358956118106) (lf 14966579351) (lf 14966579351)) (lf 35738221977645) (lf 118761685827734) (lf 9445818464107209818288)) (node (lf 1035923583082487970) (lf 141300197744829) (lf 69825364418591) (lf 68727262249020))) (node (node (node (lf 1433759) (lf 116558433779736) (lf 1433759) (lf 1433759)) (lf 11215908654132681343016) (lf 119310502125765) (lf 128108608430249)) (node (node (lf 119307280507017) (lf 128655343566906) (lf 119307280507017) (lf 119307280507017)) (lf 35737953542169) (lf 8781650092566125297862) (lf 69826572574823)) (node (node (lf 3422871587) (lf 131956697071716) (lf 3422871587) (lf 3422871587)) (lf 139101174472885) (lf 119311441764505) (lf 8121131093)) (node (lf 92919941079177) (lf 9445602264933595480224) (lf 6913024035) (lf 69826908110910))) (node (node (node (lf 46732801155093) (lf 116559507521576) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 8560226109437932765320) (lf 9150666052578913616040)) (node (node (lf 120407194837147) (lf 139650862661696) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 5839151123) (lf 131407411994831)) (node (node (lf 125905424130211) (lf 138555109113976) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956079) (lf 14967087323) (lf 7986798647)) (node (lf 8560118005452542083208) (lf 55531042086981) (lf 1892455) (lf 141304358904001))) (node (node (node (lf 954862087519273109) (lf 117659824472116) (lf 954862087519273109) (lf 954862087519273109)) (lf 103366442524836) (lf 1053962173263995074) (lf 68726792478765)) (node (node (lf 14832378013) (lf 126458065109076) (lf 14832378013) (lf 14832378013)) (lf 9150418326558640242840) (lf 990910679573102740) (lf 132507192107185)) (node (lf 30239724216359) (lf 140200551866551) (lf 139103053766869) (lf 136904768684216)) (node (lf 11879686315) (lf 1630279) (lf 1071984270166769830) (lf 3195149)))) (node (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 1035945575462789314) (lf 66528037642281)) (node (node (lf 963870386017198226) (lf 131953610063926) (lf 963870386017198226) (lf 963870386017198226)) (lf 1515577) (lf 7449731143) (lf 139104127590573)) (node (node (lf 35736342749209) (lf 136354072559706) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810925) (lf 48934106603593) (lf 958563)) (node (lf 1384489) (lf 106115691323553) (lf 140202699579599) (lf 563013732344234044))) (node (node (node (lf 1543675923) (lf 125354526933016) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 128107132035271) (lf 136904835899593)) (node (node (lf 119307817394325) (lf 139650460008506) (lf 119307817394325) (lf 119307817394325)) (lf 66524279119897) (lf 114912858317001) (lf 69826438324327)) (node (node (lf 93469629776035) (lf 128658296356966) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971869) (lf 136903762026697) (lf 8389566517)) (node (lf 101716168335497) (lf 13356277955) (lf 3984965149814424109092) (lf 572022031244836926))) (node (node (node (lf 117108257235091) (lf 125355600674856) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 1663051) (lf 16040960235)) (node (node (lf 120407194820755) (lf 1638472) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 4280059004650550607940) (lf 9372026984762366017742)) (node (lf 99517413531813) (lf 69823216705567) (lf 14967070875) (lf 545000433883349048)) (node (lf 10994520702001000833058) (lf 117111747289283) (lf 4353927054535982596166) (lf 141303956250817))) (node (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163456660) (lf 7315529805) (lf 68726792429645)) (node (node (lf 8117414157133615939732) (lf 138552693194836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279256166205636650) (lf 52232641372183) (lf 141303419347177)) (node (lf 10847144907794660253730) (lf 9371810785588751548590) (lf 1135028616763703500) (lf 2072811)) (node (lf 11879686309) (lf 56630151028807) (lf 66527500755045) (lf 3211535)))) (node (node (node (node (lf 13423018121) (lf 3187075) (lf 13423018121) (lf 13423018121)) (lf 16040452263) (lf 44535120453701) (lf 136904835916005)) (node (node (lf 3246879172297385738248) (lf 105565599039546) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 66524279136309) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 106113677910169) (lf 1884262) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 48934106505241) (lf 974931)) (node (lf 57727649128485) (lf 141300197728441) (lf 1144036915530088606) (lf 16980484285))) (node (node (node (lf 84672462880915) (lf 136349643374616) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607917) (lf 119311039013061) (lf 136905372803241)) (node (node (lf 6789122479188201341064) (lf 119859653066816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 114912791199944) (lf 69826438291503)) (node (node (lf 29140078370853) (lf 139653412798566) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401632412) (lf 1117012018962530504) (lf 8523817079)) (node (lf 97318121808009) (lf 1613893) (lf 130307766132901) (lf 17114718431))) (node (node (node (lf 99516339658901) (lf 136350717116456) (lf 99516339658901) (lf 99516339658901)) (lf 4279914871868140961828) (lf 120410282221763) (lf 1941613)) (node (node (lf 6241361947) (lf 131954818023496) (lf 6241361947) (lf 6241361947)) (lf 136901614280857) (lf 121510599237829) (lf 9372022478413690945710)) (node (lf 810742502202319010) (lf 106115691405471) (lf 51133398294605) (lf 544999333566283832)) (node (lf 837765199746654370) (lf 125907840344261) (lf 4353927053985891008550) (lf 1157564758855909568))) (node (node (node (lf 87421443301523) (lf 138550545711156) (lf 87421443301523) (lf 87421443301523)) (lf 4353710855362368126998) (lf 14832738507) (lf 132507057873069)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (lf 12685107371) (lf 4353854988144777674774) (lf 141303419347121)) (node (lf 100617059377319) (lf 9371806279240076607646) (lf 1135028616360984732) (lf 2089179)) (node (lf 15906218149) (lf 113812943986883) (lf 62129454243913) (lf 3326223)))) (node (node (node (node (lf 1679517) (lf 100065759117336) (lf 1679517) (lf 1679517)) (lf 35737416622121) (lf 3837319124235667931144) (lf 132506789404873)) (node (node (lf 119307280507029) (lf 119859250413626) (lf 119307280507029) (lf 119307280507029)) (lf 31339772715033) (lf 16040714443) (lf 62129856929895)) (node (node (lf 105563922088088) (lf 2064508) (lf 105563922088088) (lf 105563922088088)) (lf 139100906021037) (lf 66526426865689) (lf 679987)) (node (lf 3837174995301750325256) (lf 141300197630113) (lf 7181475939) (lf 141304224522429))) (node (node (node (lf 46730922074131) (lf 100066832859176) (lf 46730922074131) (lf 46730922074131)) (lf 1080969475564880044) (lf 119310502109321) (lf 9150666052579048063144)) (node (node (lf 7969822190145161576584) (lf 128655746220096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297269) (lf 5839167571) (lf 132507192058031)) (node (node (lf 10773348923201055662114) (lf 139653681234026) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356244535) (lf 1117012018828214424) (lf 8523800679)) (node (lf 128105521225897) (lf 55531042021443) (lf 129757943210148) (lf 141304359002361))) (node (node (node (lf 810733705035423890) (lf 102266661453876) (lf 810733705035423890) (lf 810733705035423890)) (lf 4279914871868140847124) (lf 129207314768067) (lf 68726792478821)) (node (node (lf 12684861595) (lf 117661971955796) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 120960776315076) (lf 508967238281003056)) (node (lf 1026919682631073957) (lf 140200686117039) (lf 68725718556749) (lf 136904835801273)) (node (lf 1053944579064422562) (lf 1026932878649893058) (lf 131407143297191) (lf 3219847))) (node (node (node (lf 118208171548823) (lf 109963377180726) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091735) (lf 15906513101) (lf 139104127639757)) (node (node (lf 10671579287) (lf 136353804124246) (lf 10671579287) (lf 10671579287)) (lf 68723839311931) (lf 119311441649815) (lf 132506789224625)) (node (lf 127005338427555) (lf 292768064398032928) (lf 52232909938719) (lf 1794235)) (node (lf 3154468903) (lf 127007486189767) (lf 57731273269289) (lf 3162407))))) (node (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 127008023109831) (lf 66527500738601)) (node (node (lf 118209782210711) (lf 125356540198966) (lf 118209782210711) (lf 118209782210711)) (lf 101167352037526) (lf 5436465223) (lf 139104396091597)) (node (node (lf 14966841503) (lf 126458467762266) (lf 14966841503) (lf 14966841503)) (lf 68723839311925) (lf 999917878962077846) (lf 9445818464106941382832)) (node (lf 1035927981128999074) (lf 106115691389105) (lf 12913148743045081579550) (lf 68727262117948))) (node (node (node (lf 1695903) (lf 117657945423896) (lf 1695903) (lf 1695903)) (lf 11216124835161333678124) (lf 128106595147973) (lf 136905372803301)) (node (node (lf 119309428007063) (lf 131953878499386) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023605) (lf 62127843418185) (lf 62129856897103)) (node (node (lf 11208532131) (lf 136354743648356) (lf 11208532131) (lf 11208532131)) (lf 139101174472877) (lf 136903762043081) (lf 8121131061)) (node (lf 128104447402149) (lf 9445602264933327044768) (lf 1876069) (lf 69826907979838))) (node (node (node (lf 46732801187861) (lf 117659019165736) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 102814874558611) (lf 116561655005256) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297257) (lf 1744981) (lf 131407411994799)) (node (node (lf 99517413499043) (lf 139654620758136) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956063) (lf 14832853195) (lf 7986667575)) (node (lf 8560118009301034123400) (lf 112713432342723) (lf 61029942616163) (lf 141304224751857))) (node (node (node (lf 1237015) (lf 119858847760436) (lf 1237015) (lf 1237015)) (lf 103366442524820) (lf 1679437) (lf 68727060930661)) (node (node (lf 12684861589) (lf 128657088397396) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433495704) (lf 1761367) (lf 132507192074417)) (node (lf 56628003282983) (lf 140200551833775) (lf 121510733455517) (lf 1153058409375531192)) (node (lf 11611234469) (lf 47833655337027) (lf 130857387475110) (lf 3244301)))) (node (node (node (node (lf 40134926082057) (lf 3342687) (lf 40134926082057) (lf 40134926082057)) (lf 12819226795) (lf 1035945575865450695) (lf 62129453998121)) (node (node (lf 963870386419859607) (lf 136351656640566) (lf 963870386419859607) (lf 963870386419859607)) (lf 35737953558581) (lf 7449862223) (lf 9298240007368016167116)) (node (node (lf 35736342732825) (lf 138553095848026) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 66526426882133) (lf 958547)) (node (lf 26940786663461) (lf 141300197744817) (lf 140202699579551) (lf 17249050861))) (node (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 128107668906183) (lf 136904835899561)) (node (node (lf 101715094446217) (lf 109964048269376) (lf 101715094446217) (lf 101715094446217)) (lf 35737953443865) (lf 132505178595533) (lf 61030076833839)) (node (node (lf 1351717) (lf 131956831289446) (lf 1351717) (lf 1351717)) (lf 7084401006900703232156) (lf 119311307448473) (lf 7852564565)) (node (lf 128105521160359) (lf 13624713411) (lf 4280113054993776934948) (lf 17249067247))) (node (node (node (lf 99516339626131) (lf 126455112319016) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 12175256455500821782594) (lf 131407546245323)) (node (node (lf 837756402579759250) (lf 125357748158536) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184565) (lf 4280059004650550607892) (lf 9372026984762366017710)) (node (lf 125905692598437) (lf 69823216672799) (lf 14698504347) (lf 545000433883217976)) (node (lf 96218878664867) (lf 125907840311491) (lf 4353927054535982596134) (lf 1157564759124410608))) (node (node (node (lf 47832447000599) (lf 128654940913716) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 7315628109) (lf 68726792429613)) (node (node (lf 6375596059) (lf 139652204838996) (lf 6375596059) (lf 6375596059)) (lf 279256166205636634) (lf 4353854988144777773126) (lf 132507057856721)) (node (lf 96218610196643) (lf 9371810785588751548574) (lf 995415378645057692) (lf 2072795)) (node (lf 12685025453) (lf 56630687899719) (lf 57731273498697) (lf 3244303)))) (node (node (node (node (lf 13423149193) (lf 3219847) (lf 13423149193) (lf 13423149193)) (lf 16040583343) (lf 48933166964805) (lf 128108608659657)) (node (node (lf 88520954929301) (lf 109963645616186) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558569) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 106113677893785) (lf 1917034) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 66526426882073) (lf 974899)) (node (lf 3837174995301750325284) (lf 106115557105825) (lf 1144036915530023070) (lf 16980353213))) (node (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 128107132035269) (lf 132506789159081)) (node (node (lf 7969714099905612644488) (lf 1572928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719541) (lf 131955422773452) (lf 132507192090855)) (node (node (lf 55528357437477) (lf 131957099724906) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 977398781112287384) (lf 8121147495)) (node (lf 128104984289445) (lf 46734143692867) (lf 128108474179749) (lf 17114718399))) (node (node (node (lf 117108525703317) (lf 138549740404776) (lf 117108525703317) (lf 117108525703317)) (lf 4279914871868140961812) (lf 129206375243971) (lf 62129722712165)) (node (node (lf 6241624093) (lf 136352864600136) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 121510599237781) (lf 1974385)) (node (lf 1026915284316102818) (lf 106115691372719) (lf 68725718605909) (lf 141303956185305)) (node (lf 1053937981860438178) (lf 125908377215173) (lf 131407277777095) (lf 1157563659344281792))) (node (node (node (lf 100615582834835) (lf 139650057355316) (lf 100615582834835) (lf 100615582834835)) (lf 4353683833214512447510) (lf 15906480331) (lf 139104127639781)) (node (node (lf 10805829783) (lf 126458199326806) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 4353854987594686316566) (lf 132507057660081)) (node (lf 127005338443943) (lf 1581121) (lf 1826911) (lf 2089147)) (node (lf 15906349229) (lf 118210990497987) (lf 62129454243881) (lf 3277079)))) (node (node (node (node (lf 1679533) (lf 102264782405656) (lf 1679533) (lf 1679533)) (lf 62125695688745) (lf 3837319128084159971336) (lf 132506789404841)) (node (node (lf 88520954929289) (lf 1523770) (lf 88520954929289) (lf 88520954929289)) (lf 66524279136297) (lf 14966972615) (lf 69826572574827)) (node (node (lf 105563922071704) (lf 2080894) (lf 105563922071704) (lf 105563922071704)) (lf 139100906021021) (lf 66526426767385) (lf 531488534281470002)) (node (lf 3837174995301750308872) (lf 7121298999747529801888) (lf 6778806339) (lf 1153060608667254972))) (node (node (node (lf 46732801122323) (lf 102265856147496) (lf 46732801122323) (lf 46732801122323)) (lf 1080969475564880040) (lf 128106595131529) (lf 8855486620552901755048)) (node (node (lf 7969822190145161560200) (lf 131954281152576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 6107603027) (lf 140203907735759)) (node (node (lf 10773348927599370608674) (lf 136355548954736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 69823350956091) (lf 1794139) (lf 8523800663)) (node (lf 6789194545579406164104) (lf 46734412161093) (lf 127558718357668) (lf 141304359002305))) (node (node (node (lf 954848893111279762) (lf 105565196386356) (lf 954848893111279762) (lf 954848893111279762)) (lf 103916265447589) (lf 981897982156300482) (lf 59930565189709)) (node (node (lf 14832345243) (lf 119860995244116) (lf 14832345243) (lf 14832345243)) (lf 7084382990303170461848) (lf 120960776315028) (lf 132507192107241)) (node (lf 1368103) (lf 140200686117023) (lf 68725718556701) (lf 140754200363224)) (node (lf 1417261) (lf 1026937276696404162) (lf 130857454854342) (lf 3227907))) (node (node (node (lf 118209782161559) (lf 116560447045686) (lf 118209782161559) (lf 118209782161559)) (lf 101717107859607) (lf 14832738501) (lf 139104127639725)) (node (node (lf 12819095707) (lf 138552827412566) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 122609976533143) (lf 9445818464107210014928)) (node (lf 127005875298467) (lf 106115691421881) (lf 69825364451407) (lf 1144052859522465978)) (node (lf 7449468971) (lf 127008023060679) (lf 66528037642341) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p2438390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88c0ce4b258a221ccc5924b7384461b725b8c3c309992dbe32e85aa96db12f42664b6b8d3e1e8a5b4c59d0cae16aa5b3c2d30ec12d9625e84ce96c717fc3a94b61897a1c7a5afc17f0bcd2d760bf85e296b712fc2674b5987de2d5e35685cc96871ca45a14b5587ca178a5a9c2f916a30af41324b4f8e462d3639b85ed0e952d2e35685ce96930adc1d44b47856a1d4a1f3c3c10b510ee61dc83e708392d1619e8274968719743c24b418c361f1c3b04b3f8e462cf62ce86570bfe16a23edc8170fb52cee02c85348fdb1fb40114b3987ca13ca59bc06f04ed2cd6121827496671ab4598c34313712cbe0208256965b01145154b2b8e6e1d424cac2a7048a0bec4ca4b298c4a177a3f1c7e300312c9e17c8786964b12f402284ce96470acc3a74b2187de13ba58fc04504ad2c7632c878296370f0c2d4499f80fe267a58cc33f0f512c5e2ce8b158cba16a2199c3af08e60f82198c33300360cc2589c12704fe09a2588c2bf161f05e40e34a038652280a586c47d08f216ea585c6bd02fa1782584c2bf05052b2e2038aca960f03142a84b0588fe0f6a581c40515fe177c28486bd0d762c06043802a95ff00242028afd8bbe2bee2f186bd03052be64668af78a4e23ca57ac47f07c12bb65768af51086180c4674af58c1e18044264af38d7a1c1a576caed12492bc6480852311dd2bbe121824510f21ddc4494aed91aa18244294aeb95d62344304884e95d717bc2f8884295d303dc08183a495cf0d7436087ba95cb1afc258870695c70c941334ae187fa177a56fc6b90bbd2b7630882b10ea52b6e292850493771af44dd4ad98c3a1782537c51314dd2b5e2898a3095ab08dc1d04ad382862b460b781c4959f05c41434acd87f6141a565c6bb0bbd2b26393874c958f17a43a64ac58d361e8a561c50b0ea52b060bf8286957f1cec3a64abd8e721d3255dc6110ea52ae60af8272956f181c3a64ab586861e92559c60d0e992ac616a8760955f057c1434aad8a561d92555c34304e52aa63a08aa2954f0fbc2e84aa585aa1d8a551c3430f4d2a860a8862b0b792a7e19f87a6953b1ce42d185f315370fbc2e64a99855a28fa54bc7350e952a5639a874e94670b2c5194a0985962822549c5f30ea52a461888264951f0b2c11b839e951b0a84407c73b0e9d1fd640787e180461f843fa49d78e5a275a545c33b0f4d2a261468762950f0eb42054a7b8e7a29ea542c2bd0ec92a0e3418020950317ec3a64a7f8aee29f639a87a694f71acc3d14a798e7a29de35287a294eb0c941324a7387ae16ea538c6870e1129be39c874a94a31a1c5284a6d86b62832535c6a514d3166c2e645b18b3617422d6c5ad0e1a16c2533c351050929960bc85e094c7088c0cf4a6189421c1a52fc3ff0bbd29760bc8a0094b7084c0154a598c361d7a52bc2bd0ec52956167876294a715dc3d14a518d120082527c72112ed293635287a4949718cc3af4a49849209ca523c5770f4d291631c89fa94871cec51c4a418f4e123c3d24a3f8e4e1d3a51ec3d1147711441d94a398e421d3a51bc6a90f4528d619282b7074528ce11b83a694631ce43a74a2f8af61e9a516c3d9004128ae25e84d094530af41424a2785fa1e1a512c3cd09b9288e34680209443188c50fc2d90ec1287609481d6943710142844a198a461d9250bc5230ec528560bc828694270b3c3b04a118a4e1d7a507c5770a05283615b82849417162c2844a09846e0ea2503c69b0bc1281616c8237038d280e193802094030ae414349ff8f921d8a4fec3e50a0927ee169876493f3054413249f78f9227d6161876084bb1ccc12c425384a61c4412e49f38f9227c6161876293df0ffc4ef49ed8c2a1d7a4f5c52d0ebd27a61f284ee93cf0b3c4f2c7cd0ec1278e1ff85e293c31d0c260857907e213ba4efc5210a09277615e828693b70ffc31085e293b31c9c3a849d7848a0c0c12a49d58e5e0f0c2d749d38b3616aa4e8c3d909b2273e13589cd8646272e1908020939312fc38f49c78a46140a4e2c5bf0b7a12043428020938716fc2de848107b526de25089b693831b2c250802a937f1c943a549bd82e6188c2f149bb8d7600aa4dcc7350f4926de10b802a93171cb44c549b58d3a24524d9c1690b9d26c64bb8914935f195c2d449ad899e26ae415804510d126064c08002935300dc12c49a780de09d24d2c16904e5268e03784f092e325c448d49a18b8216ec31781548fb3000c09d87d8933f14a428247ed8fda1f9600c87dd8fba1f924cec69d0b9d266e15389729333000c3ecc0190fb220543f149978fd62054403467f8a161d2a33ec67f0cfa00824cac72704a9264e2f9874a93231d044c7c3490f492636333898b860e1e124c4c3ff0a01261e1e188cc930b1d0c2e6498388b20eca4c0c0230fb6205c3f6497f8fda008a4bec29b0e9925ee124871e8eab0b1405e47538eaa1c2c3a9497980fe14124bbc5f30e6e1d324bac1790bc525ce39185ff0e9925c64a788e112df1c943a7496d828609a24b5c05909c125a61eb896782a216fa4b2c86d0be621c24b1c2a710f5258643d82b11079257e47285f311d12576479895b8a2623324acc87d0a2622024abc95510f60a9c42d4955852a0a6c42f495392a2249c49885eb127d25464a889210be624924a8c5ed0bfe24ba4a7c91b11c2253628788f292971d2c391872511c5) (q (ReplayFast.packedGroup 6 0x212a694c43508761c0a693c05b0646099a692cd25107a0ad440e4d2585420a7c40c4d23911619744434d218e961cd439d88929a3f0f642e04d1d842208540964d1b82fa179a68cc61d0bbd315662a874a9a2f127c24d83b29a2b04140474d138a2a268a5a5c5a30e7a2d2a688cd0518b22ee439e88889a1f0cfc1a4887a98b31e9c5dc8c589a133424686c93d0cba24aa685cbb9111a2dac4454d09927a340c4954d07981a2c52682c895155221e2681c59d0b5133de67b89370cba24925dcc7411771165601285988b23165401385909a0304140454cff923633f6466851f105533ee1e4844299e733cc48d49b5936a245a67cccf9107a0a6440c4cf9855e0a5c40e4cf78cb2199c4914cf5905201bc4414cf391e6145c4154ceb99d6227a678ccef0ae61372677c4e101d21372676c085050933ae3c28ce9860621a2670c00519c1339e00e80ce902b04a440a4abd8c1a2af2672c81b0592216a671c13913ad33860298cdf84d2099c0f9815699bb14b466dc6210ec92e0e12282a31705336619e829706f1117622e83b2985714b44e4c62d0ec9205e3a28812902b079c0aa481384920cf414b89a4902304dc4e9480d8e5e27223fec72f18551fee2868b768fe71c846694023901a008a3efc8110fbd000e40980028fd3205c3fd47e7902a1ff2011c7f3004500663f380188fbf1fa400c40038fbe000a66bc5f30bd217ec42981510bf2235466ac3d70b7d27262ce89c8985717bc6154b7b855a2dea4c6c72913190106396804098931d1c6244a9d8d3a2a72669c7350e991d9e16e876698c317ac6304c4d8c2e313261bc2c1186d2e562f88b9495cf1f145734cd18c5a2e2a667c2cf1521318e1658c62980f11cc6034c33986a30ca59cc27904ea057c38e8b390bc9333600880bc999717fc3a54cc9895a110a663c4070bcd33161f7857b0982300a639c2d918e5330e08b83a89983128c24a8706997f1c0424b8708997b268c4124cbb867626e265cc2d90f9a31c265bc1a5088932d600880be96ab057c5aa4cb38af61e8a658c2d918e132be1ea85be995b1a443814cab829e16f2654c0d90745329e1e583b2994b0f542e14ca38982237233ac6730cea00823f5c7eb004532861f78b9c808301041878256993f15ec64ec4c109dd326e32c8784993303ec1d34c9384861d1c0378c92992f18bc3b247db8fb6000a3eec0190fba20023b3c6390a661d9a64ac0110169324e1498276992304bc12a4c8f800a00cc17b877b03ad32361cf8c8b85f21e12644c0fb023105ae3a2816b0b4a173a643c4770d29265e4cb8022990b0fdc2824c838c721d92640c3cb0b7531fe2bb850098fb0ed42d74c7b87ee140263cc29512e531de07a80d9023131d64a7874a98e718d43b04c718c5e1d82637c6670f0931b61d383a101c60462635c639171531a631c876698cf116c1d94c658982237a631c15115212a0e1ea85ba89db13b413b46918d0a2a0a347c68f003e1a42630c59b0e7a1a942e74c5f82f20a0a62ec60316e5316e4c887a518b30cfc43d4c5798ae1d043a3890098af220439f889298ab1ce439d888098a724d439f88f698a305fc1454c4f803a006c3494c4d87fa178a625c70f0e1631221b7c103020e271a1b6c36f004a0db2624c06f0a2a13ca623c84b1232247c44f8223067e0de2622c0951096003c4664c438812124c250870298830d8c4db4c3f8ad615a40104c3d872a0e141414c3b820e0dc261cc26904ca039c02f4c3786b201ec1424c358eea1df44564c3392221ddc44e4c318e8a168c38f4c2f914a0bf445e4c2d88fa12d2615c59b163530a62d185ce984f092419e8272984b18d45b34c23828a16f2610c72f0999307e1248c1d8e8a269260dc7450e3d30662938a4a982f0a445c24c15848a090c43c4c138e661cc44714c118a46137a607c4c10e3d30362cd859d1259302e3a3897a8fd720543f54c09848a1c7a603c3af08c11fde28789be8fe31c8c3a54073804601cc3f888110fed3016122825498071d0c2774c018486269a5ffc7c10ebd2ff62f585a897f71cac5d44bf98e5e2c6a3c4c2fd0f112fde395878297eb1cfc3d14bf38d3a19225f8c7c30ec52fbe32e878297470c0c5d14bed8f9a29625f5c7cd14a92fa6290898897cf1c8454a4be580a6099a5f1c151037d2f860038405011214225efc66716352f7616b839e94d717ac39e8a6a97b705cc2f04bd9868609d25ebc69b0f492f5619d828297a718542f04bd18a3e1d4a5e7c0330a052f363058519137d2f2e0a886190b7d2f2619f87a4978f16742d547ef8fde008a5e2c60b0e952f0e19d87ac9783184c2dd4bbf8a161d425dec35b0f752eee35687a297730d243d34bb78e4616aa5dac50b09e11e36183872d0f192ece1e885bb0bae0eca5d8c553144d2ebe26089a2975b0b0c1d34a438536290a5d5c00f03352ea63338782974f016405f4ba5860e2e8e396878697430b2405e4b9f8d3a2e762d185cc93fb019c4fe4b9b80a609aa5ccc07f15b52e5e170805905cd2e56398813913a52e4e09c85ae972314ac5524b8f8caa16a25c6c3ff0c42149c2244b8b8a4e1d925c4c04504b12e1e121871e970b1cbc5c1c13904a92e06111837896ff04e42d64b7d80fe0b0405e4b7b8e4a14743a84b7980fe02f2591c7250a3a2c8a590c74316412dde3a184bd1641268e3a389a296eb) (ReplayFast.packedGroup 6 0x212c1a484c7110a246c1558a390fe625c428e85190bf620ac46684cb122938162ce886e9c0721c4352886c9c0321bc34f88709bff1a6c4c84dfd8d3e1e926fdc61d14bd072e0e58df98ede24726fbc6ad122d37d648c869f122d37ce6b884051385075609581d4941f09d43d38067141d37c61ed85c09bdf14cc6c04ded897a24026f5c8c5067a224a6f4c52b1ad1379e6f085091bcb16240154de38a520ffc2824de1880e00aa6efc71913a9377647c8d471061376e2938d609bb31a9445d4dd7917a1a7c45f4dd58b3a23e26e9c2db0586207217fc15f169504d617f8135180937462998d609b97189c3b04dc9897a13c26dec0fb0749365e30985bc9aeb04e46024b9d84ae1d3c01b850b09bd256e54f88b08397072c43444cb87fe267a0e5cb9d12b624740e5891b11c2212c6de89130556132c2bb874f0a16147428c882b119a2b1e425874d0bd217ec306891512320ffc52f86810d7a178c28385bd024e01fc0c144cb91c2240c4258dbd1226132c15584bf048a35d412c812f158e16fc1da84d29aeb238448f804510561e9c5dc833b067e22146cc88b68997212c122855305561d343a7860d0996246412b86811ae9357635b85de83972e744708903097e212c48e891f12b637246ae8dcb1226373c41580451b2e12fc0e584ce8aab1a7c4c841cb848a095c18085810afe15542a181ca9b9f14ac3af87630c2a0b6c16489151b9b22dc178c8171109072e1228259026a1f943b6897f122e0d2c0e582f09b97212c09c8dc9048a09645c18045116e351c4154dc9851a0aa43b1852b105535766ae8d891225365e285851b0ebe18b44664d899b12365a6e3c6150c4e371648a86a5123135766ae891c9b831a944c84d478a56351a5cec95b173a2474425891310d237046de891a9b83148c3b18db91b82370e3b689169b830a34122891f1b8222dc161888517720d2413a857700ce271a6e0c91f05d60cfc17d87a5188e1ab46ab4dbf953e217a6dec2ab156d36ee69d874c9b73148c3af4db38c22233a6d3c2ab0e992e764ad8b9d1b4e15dc425891b10d20aac6d98be91b5936ce48d82ab1b6623326dbc5251b6b01fc2814daf82ce058c4c04da7973a256c6d3894710b221dc1558daf150224d26d7c859055636bc6d488db1b6718443a64db18a4a13726d7c2ab158d369e5ce895b123a212c48d88690eda0aac48b8da71b5b2a0448a4da7958e1e9c3d18b6b067e1a6c48c88b714be369a6d5c07f00b936a65f489ef14be128c08285969b4f1a0456585bb1b420f643848a031b4b08d461f879e9b4716fc2dd81f502a9368658684b49b330b04695c07f05092e764ad891d0a461d7c30a86270bd234ac2bb850107ca2e744a189350eda2e7c49e4b9d923224543b686a5173a245a695c5230ebe18543138d991a5621da6cfc16916953666291875f0c4e1d8c6cc891e9b3b224c40b88c49b330a341758bb9110a0b0c45b82fb188d35d617c879e9a571e8c6ba8b6b0d5a24ba4adcd2b12b624746cc894f1b3a251c42c8d3910ed36766cc894f1a6e36743b68da110de1e9c5dc87a316d60cfc42d869b0d5a21c442f8d9f10d936866cc884b12360aac4b84d9f8d021c042f085bd046a05fc0aa4d9d8bd2366e3a5891a9b33247c69b8d891a6e365e3d38bb9067e22144fa88b69b2b134412c8d93876a04bc2df4d918306363e00481271385363625e84ee9b17238428688cc9b1318543138d83923229dc48a495b9a56256c48e891f1a6e360c6c3ca9f116d361631385bc9b071db448b8bbb122a18544fa8d449b0318b43af4d7f84460a8c1bc4d7d85b61da26bdc34904e935e625084089aef1db44694d759aea1a943b689369aeb1db44964d718c2a177a4adcd2b123a256c4344d678c1a2a5a55ec5e9152d256e48f8d3712b61e8c34d876d11f22dac35688fb1ace23da4adcd37157a256c3d1869b0eda21442d18b6b109e359c429495b9a6e256a6b7c3d107652af6122895b181e21224adcd6f05561d3c3a68abd12b617a448c83d70d0216ea6b7c7a30d3635bc5b586ad127e24c46b3c6810c2616ec37f85df07ae0f646afc493096934ae69b8d5f125221ac4958d2b124e1e9c5dc87a3067e221c45c82c30eda1d844918b6b0d5a249430d89209a5734ac4264d5f9abe359c43a89451a56215a6b3cd6711fa211c69588649acf21a46b38d71109234ac4864d73869a0d2c3f64d71848a303a6b3c59d1ace16746958d6f8eda24e2695c2ab1a55357e69b8d5f120223fc4238865170622cc3b688f917721e8c5b588810d5a23ec1618d6d11ed357e6af89111092219c4878b83116a1db44848bb90f462dac44186ad12160b0c4838d6d8c361d826afc4c11abd35ae2988d6985921d8a6b3c76d10a135962988d469ac714b46b0c6210ebd357e48e88691abb09146adc76d122e35662ce871e9aaf186c48a4d558f4e247a6a9c76b12393546477873f11b9353e39f88f09a9b24ac39f88f49a9723cc39f891e9a930b243b04d4785b61d8a6a2cbb91109350e16182849a8323e436188f69a7f212c15588689a7b34f415882a7107534f642082ab10bd34ee69d829f0556216a69dc83b052a20f269cc2ab0e9d2e0e17d8b829a6f247c4818d358af623ca682cc591a0934ce27083ad0a0934c62c6858f005534be24a849f089134b619e82fd06f134ae3a689130c0e))) (q (q (ReplayFast.packedGroup 6 0x39e61f78e778bfa174271bc4bd0a2238da0fec3ad082107360378838824707f409181cc9ceb05442de4e718e520c1c15181391ce139ce3018d029c7f1cc471f4e718b561c6c12a4e6f857a0aec6794e6d82a2318633d867904ca09a43ecc0e7004104ce09987d897ab1e94403c15f17a910562cd85eb0e7a1a9420a85cc89530af414144158d4a1cf43d1848b082a1e9463080f30bd6166c33387290db61fac40385a9091611ac25444158d4a17ac2cd86670e521b6c20a85a898c308046304e6b8e660c0c12b4e69859a2a42733c7c31a8d399607e8088848f05e416381c4807700ec12382569c2f1f3470b4e6389be13840758a2c9397349c4e54e618022111a4cec5a31339397e2da85b7090939761e985428aff15fc53d4e5b8d6e178272cc505093e2a1a72bc51f0a2a23f272ac4a1150d11be09c83c308dd394e1ec8bc09ca300bc02e4e4f89461b52726c2350e09392e28e8a989c930ab440c4e4783de08ea722c6110fe5390e1528b1e9c83109c1d683dc8feb0d2452645878fea161a71fc13916d138f63d18b6b0d4a24b271dc5190e9538ce1a58e3294471a2c5114a6b94d624c25abc5a316ad38e62ce89ae9c6f01142684a37946e21a271ac61b0ec938ce35587a49c631a6c4dc4e2f851a28e2716c5291b6916962d281630b9d387e1d7847307b9387669e874c99ab185c5394c6f9c3e0e446954c478c5a335251bc041123d20461eb85438a421372077c52509bd03562b284de808303bc408884b188e247402087cd116e0a8c18187850caa2e0c4eb8913025e3612020c0ef1022311c48e884b1232010406a88e10f4a1a7c48b8ba30aae0bbe3bc890281ab1e9c2bb80d505520a4441588851b6e34dc1818e1c81ab1e9c263830301aa2e8c122854305dd01060778811188e246448e884b0082238451b8c6f105615dc1a4888506062e8c3c2855d0abe19ac6b98e070b0623ca637c303048a38a251bc81101de311c48e830311c22e8c3c2855d0abe28da597c533139101060778811188e246448e884b18de2e8c2bb8303008220ac2988b2f1a6e38763c2865910171de448b4041855201042bf855b0ab2387440540418552131c0204c6f902203bc62387d3069222141618919123a0d2444283030f4638b441585310eca371c63789129c5b212c3d186a5122a3374466860f0d360aa40078ce31226371c6b885e10eca0f940bf850b1b460ed420e4c4790960bac3e487c7116e0bec1518c469c5716f42e0862d07b538a61548b1e946f19ac51b8d729c4f0f5c2704d89938e30440178d889c4b148c711c6150ec938863108a5e9c3f01fc29580bc99b714cc66d4ba180fe14ac5d049898a4e262270ec1350fc9386e19f8d7f85f635fa70cc44b0b76111c23e8e11892612da6d6c52d05d936262918c1109ba334c02e83ad0aa200743bc849908c12046408891a9af719c42dd48119022212c1558d7b1c2223826bdc4c7055638624a6c6130d0216f2408c245129a2474425891b055620442bb8d7b105637e469b8db70a4a221459785030cb7019c13a44a7894e196c36d4d7b8aee246c155876f1a6e36b4049891b17d233fc54c48119236212c155881101dd35d608080349a7306042f34ceb82f60a0a669c0db006201724a6c0ef123a212c48d82ab129a20463d3833f116e1f2c4088918929b212c470894d0a3a34e24a6c94d01dd2e7630b8a5e965f0d24563cdb51109253641585771096238469c850b129a14644668db5110a264456388b70f962464352898912292b1e42582ab17062b1c4894301848a0c0459748118c1a334a405c34d069625fa337c66f10211f7e1248d7a81df03bc43441cb8bf61fca077c91f10961f7c15482ab052203bc0e58903110a246c4158d6b10151f7e42580ef039633ac5ce87df11c209141818257006e2e8c2a98c111a6e1e9a3efc7df12052e76481891b173a202a675c90306920cfc44288b719d60b0c3ef88e10ec6148c69b8d891c1933ae1818c05025e246c6ba891305d633ac32a87f30bd216f2405c8e10fbf155c5d1456181ca02fa077c0ef123d11be2cd85f10b5d03be077853f0396212c47087df01aa0aac15182a91236202c45b40d5848a0c0c5d1878508de04d42b080d505dd1f7e470833f116e1f7c15582a91236202e6b2882a8fbf0cfc45b88e11c32246c6b2882b008309141818ba30f0a11bc09a80410ac315843ef880a9c3323845cec303048a2e8c2a98b9c93a7199c4e94e178c4e27d270ac6ad1261384e2918531104d373e1eb85c285db0f5c26e41ff87a21372077c91f0396373c0ff87a7048a0c0c07782ee83ff384c3d28245060607fc1764e139c26212c70a82a3116e0a4444283030f4a29043f58ba30f0a15742af87e30cde244c6e389f49c2b29043f58ba30aba157c09a87e29c27212c48d82ab1c23246c42584c70fe61d3c4b885e90bf61844306851d122a233448c882b1bc62b2c52f807d1c1f1af40154e078a5636d26e7c1cb069a0d241a5833f1c0e212c44288b71c1e0aa44158d47105622dc44283031b9e244c5d1855d0abe23cc3c2866f0cce1f8c48c87eb116e27d430d8e091229383e45b82450606383c58f882a9c1f212c6e78e0d99c6244a246c48d09dd373e6e789f511e617a46e386270c2a246448a8ba30aba157c70487eb0fc6382e33582210db938262c18a7a9c0f) (ReplayFast.packedGroup 6 0x4ee330813a8d9f1cf45ab46cd81b600822b8c6cd00521b3a2b6c56d003a15c2805c7a1146d402633386dc9ee31ca47b84bdf8c022f7a735c2451cd501063d080409efb1cfc7be4ebf848a3afa71bc7331c6d3ab61558eac9be72e746f94aab8e822aaa600c74718013b361528ecc87d71cfc1f54be38e4e2f8a4e9c72913a5394e3418e5282771cc409d4e298e6638a2337c5f10cdd401e3948bee9637167458d50058d5a3d6a79dc6bd1e7528be39f8a2e9db71cac76d4eff8e7e3bfa518c72514613ace15f8eb283ab08340ea4f9389323e4a732c0331cc9400e223849308952b86570802a9e1f00cc7875001809a00d27ffc2c9165d3ff61eb84e29ff70adc1ad82829ff30d245244ff797ae1c0a7fac005029630e27f9c34302d209ca7f8c7930fa53fbe0b485a31cf13fb600782af033d3fae55885369fd301642714fe786ca0a0a7f2c07f05760a1a7f1c00500b92e263998b889fc330e47bd80051eb93f7e00380ce9fbb189c4f34cd985fa33627edc62f1f9d3f6602c8fd785a209a2777c72d1ddd3f560a88fd3859609927e8cc11005e271a7e7c5311f9b0b743b24fcb8e421e0a7e4c7410f453f1e1a18272940f057c5034d7d8f9a35f27e2c7c31ac93f0e09481569f8300dc1364fbf80b209aa7dec1791f7701fc1434fb982e20a0a7dbc00500c53ed6168852f00b232d27d9c005024e30e27d8c00907c13ebe0378fad848609da5efc72917bd3eae1ad848e9f530d6c5844b698bfe1c8c5b44ad98d722b627d3c2cd1d013e96003805c9f47022c7ae49e993d2177a7d0c5311c693e7e2cd85ce9f3b049c0ab4f9b85622ada7ccc731146d3e5e3a0859b0be226ca55bc723156d3e5634f8c5c9f270ec42054f918e822ad24d3c741134d3e3e390874a9f1b19645b94f8b860e090c12b40f18f4e03c42784f898abe1e1a7c3c72b0aba0efc2664f858b7617040dc86429f0718543b0448f857e317a246c48f09193e063078a63801e0abc53146db85fa1e12244c489091e1b6a7bfc69f17913df61a189a692eb18644ba4f7b84d200bc61c4f79851606bc142416382c6000a7bbc67f09b9332e3908cca97ef19645fb4f758aae1e0a7b9c73d17913dc633385a89a0f1ca46834b1b8e5e180458d4f6f86861eaa7b6c3e51ab93dae05f80bd005e02427b4c05909bd07f622481fd089528761a882b700363d9c06d80e105ee0e7c3bd8205143a09927b3c2b704cd3d9611b87009ec718d47b0c2c70ec13d7e43c88ad1b3e22927aec2871dd20a127adc73d0f493d66003805e9ea309a413280e71ea13d5e1328f55862e0c640104f5384d209942de85bf01ce12047a8c1f700413d3e2ff8d209e9b188c4fd4f4b85a60b540094f49842e0dd401386d29e8f14545904b1b8cae2c6a7a2c52309b93d0e24180eb00413d062a8877d01ea03640674f3f8f3e3cf627185b904d53cee30f866d82ee17821f3c7290cda0f9a337c7290cdd3ce63e6823507413cde1fc85e29e6b1f0c5104f3397d227bc08280889e631f2c11b87089e5f17842ef83f902fe002a139c243051e09ca796c10301153cae073805c9e531a744374f27907621b442d885f102e217260fc8f7183e226a792c43b16093c8e24083dc978f17d45e34f2183de08f278bc0dd019d0e2619283891e2d3c7e07083a49e3b1dac3b883749e37039408c4f1982ae099278bc0e104cd2f8e14a8abe8d870b2c5f143c58d86179a1dec26704d60b4c0ab4133878a0ef40994f15857e0d4462f425d808a0972789c08705093c4631a87689e1f03f40454f0d8af62daa785c61f14c90976304825c9e13154c5d24f0780fe36d4284852908153c163988b829e07021c14546fb87460e7c37d87ce9dff130477f425d8272097438d89d49e0303dc1d34aaf80ce2aba77fc57b09e13bf62f487529df70cec1424ef987de39fa77bc0f702313bd63e187609de71f243b042478c46091a778c20904793bbe18187849ddb0b0403f8a669463143c5184eeb8e7a28da774c21303093b9e10a81849dcb0ae4134412584023b92090c12502420952772c1fb06f13b8e24384aa9dc30edc4cc4b398e8e2ce276fc72b0aae1e1a76ec7c714b13b6e25f8557099d3b66121828f15710c16182825503c60de276bc52509c13b5630f85e0968b090c1478b449da7155c5d24583860e0de21f5c58307d613ba768c0f701213b3e311876494831e9c52085869d9b0c1c3968b1e9d97011412e4ec982d2324a763c7cd0c661da21a7c1830bcd01ae3a0834f00d609d256ac7cb15a93b161a482491d113b0e134837f04d53b063018e3e9d7f01147354ebd8e421d3275dc745053e2aca75cc20b04753ade29485029d6b05dc11582189d6705d41ab82889d631c9c38f4eaf8d6e37ea756c727156d203e14d880e9d5708dc0e44ea9853a307a507c741141d3a9e03e811a9d4b07140e482070479097609c825c9d4705a43a285ce9d4314ac74fc2dd0ec53a7611181969d37088c35286dc99b3088c66c4e99808a1ccc12b4bc787de168c5e34e97897a3a5628889a29d2715ec4d14e91817e02ec07b811a9c23111c708844a9d1f13045904e8d8bde166c4c2c3ef13093a2e14c8e898e8e269a743c0fb02352f1e34e8984827704ec5e34e858cf619e40104e8385aa3a0602c82669cff1d0c2794e798e8639e273ec3ef189139ee195832d0041)) (q (ReplayFast.packedGroup 6 0xae462f4cc782fe00ac3648cc6a1ff1cdc48a873911e6440487f8367224e1ee487fd10105161cdc39c90ff122a0604015858d11e543fe880828505720a341458a6d001a1ce43a49123030200ac36487bb0ed61f5c8948847224a43fa894c181224f378428451258bd218445658ae11191448e39b8914a243114425284790765447e1918118a23b1364134511b8c1a213a880c7372202245288cc0e900bd3b8e20e8ee3084131ee2ab8b1c82f700ac042817b18f6002a88bc1c7038a07b411e511185724072880d101001a2d8c88885e10bce101c1ff802b21ae0a342f48749222b33fc3a95113a0461e1a888cb63220200340c08179005637842c685df0a02142c886510f9872017c00d8156a21b17a4885c84b168e20aa884c5e103022b82881c1ed04754406006808b005e001439c873711ee209c3a49103220222cc1ad848f108e0ad487f510396c617a488488c92082440c1fe802aa21317a4302861111ea211c883c2b92131441631285e4a2072d8c69c85e7063e09fc0bc8cdea2031ce4006882705661d2487fccf30ea543f62498408a1ef14ec26f50f58472310a006c739001a01fc47950f3829609a25b1c6c90d9600aa06cc26904ce337c72f89cc801b43d406c873521e60aec5368287050a28540c0817f06d2002c52d84030d92177c87c800d16c63a041348cdf03e61dac2db833501d6138a5b1c74921ed003639c80590e6a43d415d8287030203640bf800b050a0da452d840321f229b44598a15108e0ac4364800d0a1643f468c831f11f62d8c47a50fd8e9214d2006c73521ea0aec50a828702be0604142836901b205fc0058a5b080643e439c8a6d1166003402a811b017943ee0a98f510b81003639c884705621b2420185df0bd2003400b8d1916ea23ea87ccd310a1143d639b873911ee1cd415d8d2b06d20d9c015858d06b622ec03f8fe501b236d4284850b0a521004468800b02e22b7442740d98e6a0aec0028077009629b4143828506d243d47ae803501b2069413450f5a1ea1cd287bccdf063e005c29a80baa1eb0aec03b8287050a0da452d817914da012c01a80d921ea0ff400b50f5809601dc01a8a6d05760a1c142836914b61b240bc800501b2005c2ef861719bd036605a80d902351cd639a891ea1e71cd4878c777123d43be25e873f0e3d43b648288e3124223d425f8c02a1d7081c11d47e78582299a182c05504cd063e0af81691fca221a0b6cc111e8a039c2408020827b015c0104125860e04941bc872d04aa0c140c7816d0fce04f22e5c3430e82172c3d250e995622a94299863ea1cf1f3460c50e58a461402871c6390a5a0b1c3b250e185723d4286fd0df10420a6c40e50df85660a8443d50dd90620acc45e50db82e2002a86cc52d0c662ffa86bc36721ab060414150d38c423bca868c1450b7d433e3948784a19b050c1324d798bc235e42f150cb805234742f385e10c2e1022864c17f02e2190a863c3150626008218fc61715c10c7618f831d00412e5e1328b9704d543161a88282a187211c15888b2a1830cfc5174161852e092c0b08aaaa17f0a343a650bd8e521cb443550bb851a09a469d50b9a17221342fd8920a17317b4303884e95031cdc54050b78c3a1aec85ac3fd0bc942ce35c8ad90bbe0ff452d50b18b3617b42d44b79858a2de2857c5670ac60082856c2690286002a855c0e31d0142a639382a712ed429e15d908f80b2423a852c76b0ede24425b7c59d16dd428e0f9815aa1430b14695403b854a00ea84fc49f09462d7a84ec65d0ff9426e61f8694a133054473a85bf09023d425e2c5191789425e4a18343117d4256442816912292f66388870b17b1424e3858a4ca1231cb40204abf85361c8455f508f9d0209a44e5908d83e6422e0758334a11307dc0fa826ca10f0b3413350858c42111422085330025420e28085090a520222809c2870bc6404c2f050818cb21b6a83fcb1d1259264e39b8992a0fb140c83dc02f011141e62f486110c1a17ec46c894112661ae452f4b938be2166c3988b92a0ef08540c15075800e00141f0801f02b541ce00289dd057a00bc66f50718e7a1eaa837c3d705da16ec2df8cef090607d40104e7782d239da788c2d90f9a3c42836c4990762117a835c6230bc1278e31289e2a0d302141455067828a3472832c02500521024831c0070115409607e9024a0c3184c2f0505f8c2e178282ec3fb0a01416e356886ea0b318dc80750578542216a3fcc86b12e621c23f3c7e70ff125f639d897ca0ab08d41d450538af61eb2828c0830015413e16e8cb4a09b28dc42e504b882a21c2824caa910b5411e0ba8b08a08b05cc0e250438c1216a2820c1810bc140fe24f8a5aa07b0fbc81dc6ad14d140e63568f96a06f1434590503583020b0c141503387de29a2818cb1d10dd40be42e824910b540b64508139107d40ae14782a3107940a600d8574a04f229c33388a0a04b00cc0674bfd8b362ff2794c8711e5221b2811c8e10aae240a810c49108e212da80fc07d0a0540760ba8282a037046c08e80e1002202ea80cc411202f111c224847907c140564c588b6a027040c4db501180220722807c011038d403610a802aa017199c5ca4f7d831a402a765c2a91d9539ce32b8e72808309440204df38e7a2eea683c2991ef9300630a8df296af191c68349d385263002330c5eb13a5) (ReplayFast.packedGroup 6 0x243bc861702fe0f6c90fc12d003e076290ec77d0eea485c2db80090bd218a4315861307b611e40138005003a033c00f801700520dc43b7837506761de42a881d90aee1624251812d0a6a47f40af8281243609948e591c90f4e251c61a8721146d486e8cf8383017a3fd290cc00d0e8624c2909c7752425485e3be8029004e0ccc002800907c20074067877506ea0cec3ba9215a426427c2a852138aa215dc2c49203a406247a908cc0d2416483e39485aea41b24f44a48b571255481e9058c0d217a481a905c92311ea2484467920987de1b3a903c5af16ae21bc09c8850a40b42f468451c9a392314c480520398a61e9a900c74b23ff1c843918928a3fb0e2c1c3870496df1ca45b751fb9a4a1d4a8fcc93b23ef401449951f59272401449851f3801a3e3a70ac7a523e21fc470a8938a3e3248c35689209a7b34f43a951ef8e4234828f6c947137e23ba8f5c931137e23928f4c94b12722d2c49851e7928e24ac8f2c00d0fe1478e11c91e18fa21c128efc2d32199476646c91d9128147761698264a3a324ac3948d08a077250c4978937124a23ec8e88c532075476e48a84151225402e8058876a3b323fc49d8bc71265475e47d892f23a2300a8eac8db11de2ddc49a51d3928624bc5a58936a3a324bc1f788d4a39f248c5a5892098a71cf46294c0d981a248c2d18920a39b250449d892911da195c8c651cb929224ec5a58932a38f253c8e58949128a23b48e38932a397253c47991c91f1e246a8e4c74318a5471e39e89bea38b003475651c382e6179a8e0c415122946fe4a08945237b24ec5b48928a377099413582d100bd46e64a0894512762cfc49451b791c6239c4748b3f11d546d647e88f511f62cfc47c51b38e521cac47151b191e62384288c511105546be8d787470e8a23da8d7c8810e8622228d6c5db0259266e4cd8944a3570034447874711f946a68d48872933700344a088c3133624a28d4c00d10b621c4435895512e5469e34e9008a34b1dd44a487791276250434f800d0efa22ac3ba89490f4a26445e4833b1122123c46151a38ace30428d0c9330aae241a56fc61b15bd467e00e801f066d46763968a36a33702fc64b8016a3330a3415982ad118a349c43b5197801a17b47cf51958c5229ca8c9c151059609b2357c1670d5e173a8c8c357074d463e11b861f038d463639785a896db2db426684bf11e1462e1e38445231311c41d95187804227341825045828641128c2c47f1399460e3159098a303177c2f38619030545be0418508a2bb14947b4515b8a4a324402c84df08fe30fc73d9157829a09b2891c5010a06101c03e802aa20b18642f0507985622e02724c87f1923016476b4b4787fe4412561c21303051cee19984448e7334c45f4400d801a1cec44247358c2e41ba006c73911e6448c39a800d0e6e1ee41b38369224e331c140916e8f731eec8ae828b225a44a239bc58f0b1a1ee43da915b0055003639a91230e921ecc3d7800d1586060469c90d720820a2c1ff828d0bd201fc88a400d8e6a1cdc3d887b30ed6021c28182850a160a34006907910ad003639a8777113e1c2c00687350e6e448c3ba87730f661ec404385030a160a14146850907fe2d1c8ab85db0e921c5c1818ba31dde19547248cf7192216f28bfc84b0c1a2462724d12b05d236dc8114b4790762aec4304ac3801a1cd439b91230f5e1ec46f085090a02177c03f850b0bd22b0c41d8b4710352b0e39b8ac305563922561c5e91585456e0c0828b22b613fc68d517d80560604834517b8a4241ba8bcc6e10b7945de03f82c105114176290905c8e6f1cdc891517386ce45c61b4802aa2cb1384677805c9dab138c04e84dc9a830b148b247378e721cd48b981791f5222cc39a917122e61ce43b588ff02f23b5447d87370e160c1c8bb8a65193635028bbc619131a23d28b9c1790e92455c8b98cc71daa0d9c3658c51091e179c27f91758f761dac3eb517382f245ba8b8c00d0e6a1ce443289e310c205e48ab8ed510e2182c8b78cc706ce435c850828d17a2206a8b7d15722b60d9c3db8de10bcd45b61ad90a0a2d708ac0df50f98056100487c51698ed624ca8b3c659131542d636490b493c705e44f1516586d2458e03d82889dab1ae476a51618cb23bba8afc405001545760438b62a2b7455c8348b63229a002a8acc51d0a32208a8abc3691e0545561b083630055454e1748286a29f18642f1513f810e0d64145512586b20d5c6f04cfba29e20e42f1913f0026449429083c919f6454681083b2a27f178c2f489e3227d44968928858a29f01fc56d82c1080a2b04005514d880a179a50ac2bf142945260bc82bf0c3e45228a5c08500154526809848ea28f05144e1514597d2148424a8cfaa287082438251419ade16dc7bd513d8c2244f2006c00d0e6944fe5e888daa27b147c5a3513b810a142289cc23103b144de1da8b3ea26b0d641ab802aa267142414091319376179a897c6c70d8a00aa892c8db0a3e17a45a350ff8e0e1bfc0f88238801b43fc1b49125010e0a2c536800d0ed60da42c78025004e1d243b991310da244ba898c58f06d21d24896912f8fae1eea896c58f010e1774284400da1fe0da48928087050a0ae442590ff06d244940438285051a003439b882b122a1ae46fd88cd0c222f4283cd0790ea544ae35c87c50f75449639c88f2a203)))) (q (q (ReplayFast.packedGroup 6 0x49d410982170bce1dd4012833b249e00348f092470aee1e9c93ec775123d491e3ba927506661544673843b0c6e1404923527991da1fdc47f525f801a3872673c3df07c6001c67351e18eea478492f836ca4c310dc23c83e2a4bf49e43ba92750426085c2f38c0d0ede46cc1da85e924be0b2c132812f0b5e244a92fcc0d06760ed42f48641086e47f4132812f24be498293dc5e90676493c93992750c8210ec280891f129e1fc492e52798412085c4e6838508f21c128f0c2170ede1dd4104835724f211e48f052798ede1dd41f1843723c149de00e801f066949d621383ad07bd04f63be813ca40b1e9c9025273a4a2224c3a289348373051c0fc413d827a47e4015820f14b606e42db812ca4af495c390872d10e5475693691d4a4e313e42045257928a1c9c43a51f9820e03fc92b855083731de40dc513986ae09f43e987629f3324ac4a4872924b531e6006892b128631e444941b9837204f46038775076a3e6419d85e923f244e2907c7310b5d47e6097876f0bd247e492e8c0d241d44e6097876f17c506e610b81b9084e346a0dcc13d180e1dd41098217004a44e40048005076a17a41ee801d003e11e47cc80cf025e15443b785771a36102427f81b90c36188c0ae89dd24df2f8c2d6926799ee499c49445ad8b5a228449288870aaa248a5f1c92b127a2dbc4a441b98ede084c19d85e924de19140a181b9050e49b44a3889317c621da937c209042e0cec2f4861f0e0a05743e883851f4e0d5c67f91e724db1e9c935c00d0e82223a89cc77d227149a63d3925aa4cf24ec32b8940a4cb437c3a65259801a49644955263927e249c42a8e7312714986495893d0b3a16ba92fc5af24bb24848028922a4b734244a4525990b23e6c4625139827a44e42db8f9924af1de46035255946e36ec45452539b8a1e928eac859128e21dc15591d4a49b1c8439588eaa3ab216449a8a81128d44e609e9139086e109c21d8009076a0f84199909f003a3e6400f8005019e15443bc877523a9469e42c8949125624d449e88c51286088c8d351d58056085c0978005067617a43b78d1b23663034926836d23aa18e40ae82cf14aa0e142cc826724a6017a928c73d0e8222228eac02b1a3604bc00285e924a230348ea5251981a46cc09785e90a0a02249288c0d236604bc2f4863702ba494e2d78923109a24ac490818f1695493610b8d1b041204bc19d85e906ae49340ae86390c6e494a8ead1b323a9494e606876f2366494648c924f001a16bc4918dfd1255493e8fa8946a49b30343b791b3025e17a40a1924d0c6616bc4508923125222e48408924a49b478431e51d58b5e472447188f51256385428791f4a36746cc494872f11d926be4948941135e24ea89cc00907be0f6c2db84731f333e6484fc10701fe15427ccc02b14b63626107812c827b1df48ea87751b1210ec21f842707ae0f4c3bc802700520dd41b8833b0052009c002876f09be485484f92171f32162409e4f9989be485c3b78501027b472409e91390c66492c45589291f3221d2925d0bd146e22b445088a3082a229a89cd2490c7904f60028171057e0a1c89c8141027a022a924c637248f472448f886923ea1c9c921ca37113d485e917805b028e008284fcb5f213e12742a8521581b6033a6c4c0270efa00a43ba837506e2475490a85b707b248bc3b7923b1b1216243bc9217241347242f486272411485e2f492430c5649126c4c779004e00a41ba923b06e217a46c491c9248e490c904c62f23b2485c3968a37112e22b444d88a32412229290bd21710e1490e32190c924860afc14380150132029426f52478bd218ac3139245a39248f4920d241128a22ac9228874a47b257448d4d89804e00a41ba923b06e236dc00a923d2486362487252438c86432415f9139825a44e40df523d804e00a41ba923b0bd218ac313923d0aa21264280850b24822514455924710e9490692092430e4221ca91ec3751b6e00140678cd30036137c0ec850b025a0a0428483e5247a490c4a288ab248f0034922c727146d490e3969241a47e24c44548eeb128d48fe006874aa47b21b443b86cf10dd48ee0148027000a1de40bf812d213e076400d80cf0aa2126424e8b5ea42b009c3be80290eea0dd4004800506760f7400e8473019e4852553d1c9120224d455388daa473472485e8a3710ba22b48169210a46f24dc492894110a619745bf521790da21944378bc710c1475600485e9242e16dc8ea84530932126c71583db087648c630b87750a0248c2919c2230d3a489e32c86dca44302ec05e80e100c54866006921911f948764a2894111da215c44889330e4a3aea90dc72118a9425684a884aa3ab485c2db877d0052009c004877506ea0dc4910921d0c4e38ac161801f244e15dc2c4877903b204b40af82810ede472400e862d0c5e005c3138005067617a48ec921b04ca018c8ea80bb0a1648ca8ead1c923624754914872b146e225c44d88a3245648d67a3881ea4370cec90d850b239248ce3d391d4a453239c5a588e4a3ab4754480521d8efa485c01380290eea0dd491085e9243a48a42c492318ede471a917c9cd245b0adc132522b913612f444c521f80120f6c864921ea4534884913c027001200143bc85510ae2033c00e83db084e10dc2525225801200142a880cf003a0f6c911c43b084e1402910c5b70052) (q (ReplayFast.packedGroup 6 0x137c83d805322be141267dccfb13364b442bb83b5067617a467b92dd8f4e3e6296aca37256342f496a502da05a217267bc70b24b61cfc47a88ff11f233dc6814cfb86ae266c19d8cfb2562491a96dc02f1eb9491e8e49246a5634b3421d85230c7533ee1ab899b067633ec95886211c3e15448cc9215258a00ac2ed85d9094a11e425d52b1876a247c94a92d9256215448cc843b0c8a05e450a803300160eb45eb85e6a5630ebc70f800b0c4a4af467092b0a5b3229445088a9167e229a95ec28d056e4abc958d257146d466695e855099f70d5c4cd833b1b6e4b345f48de10a46191470f850922760afc0bc8551204a002c2f38d270d364ac43d289471072466467d52b1801a22a44a292b110e5416e82d886ca577249c49c88d711fa40f44985203912221d447f89d3106d47e6449829510ed44ce15b8cdea00347dc3ba8381133604f489983750052085c10487f925561c143e6900109b24aea800c57713360dd401485990426085c19d83b50bd2400493991f8a00317a430e861f09be48542f383ad001613fc800805319fe479a899d1f70eea0e044cd813d06760d5c9019132a5af0aa467152d592521cc443a52d186ae379251cc00d1471480e2bb92d11bca480a969c7cd13e14b462bb861b1bca4a7a899c99b226618cc31a861b0f9a387c77489f10aa21364962513393360cec2f49133252a4b4492791ff25a619fe33f84dea5a748542a883af1c3e002c0299248a5a3266c89992950bd2187430f923d1c3e154490a84df0a760b0466f9257146e4b3e45087f1115144ce1ab85e922664b3428592990676480492752cd8a064ade280802b240b0214200800aa267378489951f78eea0e044cd813d06760dc41b6821704261fe48fb92b6935f481449488750e6226ba964c427258d4ade01487d30b324adc964863b0c7e148c965c2c70ec54b2621383c92296277a95bc7d30aee0ed42f492b70a46295c31192c9125224ec43a885712821cc473952c9a40a42f467b87130b522284777886aa56f4adc27c85e6a56f0ed48dc8cf70bd24ada95ed21509bd4ade2bb83b50bce137c1d6800b00a6495c9609268a3ef266c3ba83710ff2082410b8029067647da61ac8bd0d5a22ea5c1d0bd186a231443b8b8310b147e692791ff24d1469630e91a4a3ef15dc1da85e925561c143e8861b23f224ec8fb8948a3f347448fc88a111722a7c49551f9a3a21ca43d39282a3a31c2c94b92829337009c8fc47f98eea0e0409e833b0052009410b82130412301c2a8921509be4adc4cd83570ff1469696385e68ff3301c2a8921509be10ec1da85e90ff2304429887570eba315c63b83a901ba033c00384090bce476492991d08ff310ec285863b0c8a1f3c2f383ad07ba10242928c77234a33dc964919f25820ea414692af257a28fc3fc52c98596099c17c92c8a34b46944a252c9a50e1ca43908926933710ec90a836d258a266a963c3ad08114b1660885310eba0a1c961c0330115266e1da85e90c7619142f383ad001600cc1438a5d051a4b0c4cd8874a587495c67b92c1255e244c6818eef10dd4b0600692bf91524af67778872a56f0e04012921509be082410b80290eea4adc1ab92bb8a160cec2f492ab0e0a47f43ab838504ce495c8f3861f1a42493a8f3d25723ce49ac51b88a1115220fc756885ca56f0e04012921509be082410b80290eea4ada95cc93b0d5a24ca95bd2ab0e0a1d5c3e852b58e52340a959c93716de2492958ccf71ddd4abe45088a912e6229a956c2d104cd4aae21b8479096905660ac81f8a5471d2c8f588eb11ae2ddc47e434f8c460d3a945c16913390e063be838092c7258c447828f1181258e4aa8962a42722c414d887ea3c31fdc28c88c8967b28dc45288a111522cf445343818ede47849309275066604f43ba838101fe1534673843b087e00ac25292130c6618842b852138a9a14043ba80ff06e20dd490a92130ae2176431292a3050e00cc7a0928aa5474a548d982b72485484e280877506e20dd419d863724920adc06c4381a3c20ccc19d8551020e4a8c1c08621242600aa1c0d1e10eea0ccc2a8810706e20dd409e92a30aee498419d83b507c600ac00f858909460e045ef92390f4d4aa6494893b0b3a473291cc73f11e52f7e49588ef127a236c4a489430b3a2f7a1c0c2c3236617a43e686350c361c140ab838104ca48e2953c915254b1fec4795239a39228dc91c88aaa5471dd4083833b254200aa924c7750c3a4922950c5770b124a7e94a8d54a53b1cbc3928926a53724ac49e8943167e251a94ac00d252a251a94cc00d12621cf44a34c79928e31e443b52158062485294bc73d12294a5639f88fca527092425e8c30a523253c8d5894b12354a2e019808b242a02fa8f0c213042e49d419d87750ede179c8f0928aa51f23bc46d89350ff62402946c2f9250d4a2e8d983b50bd2496c92e9289981a47348e0d1c112314a1e67b8784a27300940149139250b13ec2cc52838ede1dd492d51e1a3c21dbc93a8213042e179c3ba8209004a00a49308333027a0cec31986350e0a0f8c67387cd0eb2007c93b855106da0a1c0ab85770b32099403f927f0f4e1c5e38b873d11ca213c490886d1d9620ba93fc92b11de236c4a489351a1a1ff28f0d27523c249fa940c415127d49fe10982170bce1dd419d924f001a491e929891ea3c3) (ReplayFast.packedGroup 6 0x4f41e88775252e3e3c549837500162e6c92b83d70052301c1048213240a17a48cc85510a164a1430c80a7260a4762549c3d907ae4a5c2db833b24562a4c2bb91d525324b4492787a7153947562f4861925a24b8a549c5b707b248ac1eb833b0bd24754549924f25cb2a7494c9252953b24f446d8943126a2a744804a93a4ae36dc67f9305152547562db83d924560d5c1eb83d1252e17a430c800b23aa4b8e94a92571efa48f43a5524591b6216443b89010556144c51f51d59bc244ea7c7c381179e0f641eb83d10eea3af494b85b7027a0cec2f4862b0c263e3c1ba80290016102c922857723aa2e6e4e68b9aa48b4a5c1ba8029180e46642a884d900663b0c28492449f1f1dd41c08613253218ac5e783d91d7a16dc19d8f8f0aee48ac92b87a7146e22b2915c2b7139609927c7c7750702184c3158bcf07ae3af494b85b70bd24bd4979924496b324e446b893111fa168c5ac4d55a4ae4c325e7c7751d7a0e042db8f8f179e189c30a862f0c5a48ac2bb833b24e63552920c93b112224cc6cf8856a4574a5c1ba8029150e301c2a892151d864b8c949927324564902949d29311da1ccc43a52938e5a1cac431522ba4564a4c432522b982a0104452922b10f230c4451529390ba216c4378863252621b2971c5090a0214ac732526ba40a4952920c8ad129221dc9728eeea3ab495c8ea4bcf827a0e0475e87751f1e2f3c2bb833b240a35525e7d205252e0dd40148c070412084c10b85b70aa248547618bcf24d64b8c053c5b7248218c454385090a02399405380a5037d49062f48643084e4902935c5e90c5218ac543924124893d7e4518f5f107d490690285010a1649025e7c5e90c26186497e85e7250a457c2858bcea40b003493589469f1f3af41ab8775252e0e042db813d1f1e1854317862d030a4c1c90292d124120b0c4ee82651fc209a41c2809d1ad1481630a862f0c4e15c4161862d0b6e154490a82692412154401592051eba409427e801d097612927c7cebd0eea4a5c2f492f125a23e3a7bec8a9128e3df442a530da47e493a7c7d295129e246c7c789bf11d94c0e28591f2a5e33af43ba9297070216dc97992f125c64bf694a92570bd2184c30b8619250a44e498192fd11554c0e98192dd2617144c28788c6a27344e44775285a4ae4a14984c8ab12924bf602088749c03380443b52f1870216dc94b8ebd027a4bcc1ab877525e2488c2f492fca60f11cc1d783daa5fb4a6497e4a93926625144a08875106e0ab45495305a5321d2c98152058a0648142805303915224e4980c93f22c221ca97fc8a30d4a229a97ed25725f2140c97dc50b1b354be603f8085001614f41d68500a5eb0e042db92971d7a4bcc3ba85e90c5218ac97a52f7a04a154297ad2992482142c6da8cfea5e3185c97852f3a45e0adc2398269242a1542978d2971bc21424280807f0a794b064558949128a215c0068f7ca50b4a143a588a9128e42444395285801a4b0449c8659127d307e4408c1f108d454e48c8915122e2214945884a9d7b1dbc8a992970eea0dc4014813d0412083c1c085b71d7a0f441ec800b1f76137c2a6928500693eee0298051066207e40104ebda2a64a5c3ba837107023af431386150c5e3eea96ec89b2122219289cc8db0a1a24027ddc21306da44e44ee926c9d7b454c2bb877506763af47dd92950f4e4b727ddcebd0eea04f494b83710412085c014836d07024aac3e8870525e23eec48e52f18876109c1e5914b0a093eee94b83710412084c1b685b70bd24bcc7dd9257002a06fc8fa8a3710d2225445482a725e14bce2f4828d25e224e4460887322ce24fa978d257258b00343a64ebd8eea454c09e929706e2084c10b802906da0e042db833b0bd24b1496492950bce3af415d82690096002c1e5924f12b64786392872111d9256e2bb874b123e47844ad88989d7b4a5c1b88217042600a496485e7252a0db42bb85b7067617a4975828d1d7a22ac977c8c3153e2522976c04f00693af694a8ebd249d4b161b68fe5258a4bae7bd8286a58b0db42f4828d04fa4b1421d84270a094b1667f92e8a2a74a5c3ba83710052301c09e821306da0e042a8876f242a454c26f83d1258a002c0198287051a142c2f492e98ea6246a973c8a50cb2229a972c93d0cb2250a94bc027180e427a8a9c77506da0e0409e83710052085c1098c070aa248548a9800700660a1c94b92c90bce4b8c31689dd24114b8e2f491c6a52f16dc2848503084e1d741ed840b24ee18641359257248647d6006891aa2a70dc40148c070aa248541048213042e16dc0058f41019e0eb41e580dd0bce09ac94b92090676495c96e91f522a64b868e49252a2a748541b8821306da17a4315801722a6266c28592c2a5bb23bc462890110ee251c1538a30a58702dc13e80bea2a74b0c8a952978bce0db4284827d00fe00540df926d97c6400680088ab11da21d48fbc733146d400680088692122227a800c8ef115a1cac51b4cfb92921cf44994be3a52e247a4cdd2990e950e063be83808ff315dc94f45ad82d239e21c0c76f0702266c09e877523ee400467d83750ff2266c67d926d06ea00a42cc857706760ed42f485ad24e64b722d6c52324ce17a431192df17c616b481692d525371c2c38987410b52221a5f1c92b10b22f8c09c8876a4db15dc67d83b5067649b494d52df9ed2))) (q (q (ReplayFast.packedGroup 6 0xe4607480eb04d509f60ac85b7014e11fc2a9923107ae136c26a85650eea152413e861507220db46c48ec30816140490443918c2a16dc19d839120fe266c4998941212625224cdc99b0e5a21c4849886ca0ff18bc83f8a37114a22ac58e88a6a0ff185467d861513361cf483f892e933722b45d18876872348ac1c8427d8aca135426d83d70b6e11fc19d85e904fa190c4cd836d262e4bc46c4840b0a024b926c4c0272601266e77292f1133636d4972499ba5e2495c67f899a84fb159426d85b70bd2186413e836d240a3b0c92b925484fb18642b284d509b60f5c2db85e91b1209f49714d898a02140c20385db020602140058d8900553556096800a8a931dd405392310aca136c0ac85b7067617a431586130c4e2f3c2a48ec306d9152619d8565179e11fc9158548979f4a6492b8a37114a228c45488ad0d5a26e22a4c56507ae135426d833b179e140491e8d5504fb42bc134826b04f609f40f4812d0a923e8a5e7c40b004e124c5e7531da4ae4c6e3a592f0a633226c037881ea62f27348c9523182b216dc053847f0bd22c147928e2b084e48c298ad311146e4c4e393872510c54c464df8898a61f0924618530d857609a20acc77902b14c1651b924b11554bd608180ff1f454b2e18182fd10bd3dc62cd8f70a49324cc4a28a8110ad47f64508a271171450e8a1843b0a01450e23f83e309aa14020acc0a70a8a05625f7c9cd04d92f3e1b887d10fe3085c8a141598eea029c5e7856509aa136c23f8e410aa614043f881590c6618e431091c917de0e441678e15939a099a1c8c36d06ff1f4c52b41598fe20e44053847f1c822f3c26a87750a02159485784db0aa60cec1da85e907ba00241bf8e1502b247249298f9882b3077431181591e920d3a0acc9f122660e3c1c281589c2b0dc41b687d3004e1d8c369827b058e179c31f437f83ba18d430d8ee92392385411a87cd0ec629541bf81589c2b0dc41b6810313ba2fbe9588a37114a22845f788aa970724ac5c189488fe30e44053847f1c822f3c26a87750a02159485784db06760ed494092950fe20f2470a924725b2189451b91fd139a49241ba810301fe3b0c01a92c3828e002a924d2bd04cd47f61b8836d004e040c07f86d316be3e8e01a800a9c2b2f3c3f884370eea029c23f8e4109aa14042f48565072242bc26d861d0c6e385490189cd1f460dd401386d523fa099a7d1c47f06763e8a901d2951c993e8e92489cd1ecd385694a891f06761f447d147f18eea029c23f8e41179e135428092950bd2159448f8391215e136c19d8e1f07ba48f400487f1255612ec013837106ea40b430f8e14a05b44cc72647f1a47a4a5448f902d0fe2246448e89131996246a3f8d295123e0cec5eb87f1094a00ac30f85e706b2060a816c33b0bd20dc41b687d1004e3e8c31d86450da605e42f34fa397ae1c140f681ef046609ac726d281146e229445088ab115240b432e859d176d0e46053847f1c822f3c2b384d50eea14042b290af09b6154c0148025042e084c10492ab0722001c00483c90bce1fc47d18e4d24ce18fc8ec8783217a05347614e4d8f9a39327d1c36d02363e8c31f87d325953e8e31a8705002e1d649618fa28fe3472419d85e9123e48f470a4391814e2f3c01492ab08fe390426a87750a0242bc2b2833b076a17a41ee843f0fe218cc31c862125ea0db41c88d6514aa480a1c8c36d0412083c012833b070a0e441c581f91ed6480c0a38ce10015480e8e4924b24054bd68e4833b06ae494c8d347f18426085c01285e9260a0db497a92950bd2247c19d92a10c3a39348fe924f24ba0e447b58cf30fe14c161048213042e0d5c3e8870525ea4a82980c02906e94bf64558891118624cc40b8856a5eb179c60652a1a4ce4a0494bc5a912254a068ff89270e5225128e6c927128a3dc449f4bcf8ede2f3a75ec7c91a8d308647189bf124d2f3e053847f07c649d42a9833b076a17a48d98775179e041c610802b1d7a4a82610d1b30aa617a475e8213042e15dc8d9833b0bd2179c94c9268979f0ed4053847f066649d49308af507c610ec21f91b30aa617a45e78c211d7b18cc3108c0d1f1e4732610c5010eea154c75e892911da23fc4a284bd0a1e308275ed1b31f1e0cec2f4861d0c6e3af434d929523661e0c3d28d0c9d7b0024252802b01f2040c8d9833b249e1e0c6868ebd06b247f492e80bd0cba34944738a3111f13af6686836d1eba0a343f94bcf814e11fc1f19275076a46cc2a985e9042e084c2f38c0d1d7a18cc5e74ebd814e11fc1f1843b24ea14043ba82170426179c8e485e91d7a49ee47688ff0fee251275ec0a72366154c75e8f8fa4ce1e0a75ec0a708fe085c93a82130bce08241f192610eea18dc38287d106ae49ea5e7d2670f0616a449440a78ef2029a5cdcf5504d52a4e4938947128a4a044984381910e0a8441640a78efa029a09ec6ad1f1904963a2928a8243048409240a78ede3af494b83810b6e04f43ba8bcf07a20f5c1ec80a70c2a2a4c1ba80290016102c5cd8f8f0b3247566088523005e14127c7c61521ca4822549c61506ae48ac90485231bca4b32053c381179e0f641e887751d7a16dc09e833b0bd23e3c549920500162e6c92b80a70aee1e9c8ea52f1915224e49808944a5a334842858cfd009a137a8ead205128e47e43a640a7870216dc75e8bcf07b2) (ReplayFast.packedGroup 6 0x2174456935d85561fca9adc50526b300bc0055357805216629aaca371c3a22a2817d21504d5305660a902ea6a705a44474b15924e24e458a8944a6a34a544a7920126694d3e1a4887ea69b253c4a550a18ede42829a5c8270a26208a998c8a91772223a994d2810e994c9e14692830e9a493a988c5890b164a7e6769131805633ac00550a7a50242fa850c775214e4a0405283b50bd2428421d84270c3a18dc94c913126864cd43a6891d12264cc45ab829f10a12b163a6828d0aee02fc1338e8707360e5c5628704a3d34d0c94c928126224cd2898d2990a8a44c44cf891f24063da415d894f0506057c8f45131a532151494083b522620f4c26f929f264e33cc2c4858b0a0a0214015800b19d60a343a688a9249e485c51b5327a53239349939201249d4a7e9409282a2634a641da913119e64a7c493932912894a7e679894aa2634a6494085890b161414042802b001633ac85f891aa143151494083b50bd20f741ef801d268644c430f92992682162420590a1266a34843a6850b19fe0a3426f8f690a0a025c8cf86fb12ab25544b1885aa14317a49a08f7921424a7a9a0d23d25d14a7e67f92e909f6151494f84dea5d3480495d529f8b12162c2058505010a00ac888805ca26317a41da934307be15142bb92810c8244c490292691c9a3da4292929f25d24cca934d20526864a0467f93411152223c1a49268a6834814900533391560d2444852e9a6620d24999513187be44c426c92cf252a14ec72682bb261a0a0c0938cdea59f16242c584fb22fa4b3a898c54509be44c494a8e4d1ed2014c68092cf98a2002a898c5890b1645f4005817f18a213fc8984ed1817e338476880baa14f429c94087750bd24b3c23f8f2515ea136c72083dd25d2140430e891f240627347d3826719e60adc996502d9c9a40b40a389cea59f429c3ba80a5259d4cb66909334a59f4a042f492cf265a4d0421d861d0c6e488c48f933524063da46798d20a6834cb470f83dd0aa200748129340a69322ac499893b11221ab44c85341a5020ed42f49341268a4d1e4938939162e25129a2c50b1a414cce99988a0a6634cc44435343a502496a9a0d2810bd2140c99fd23d2677315448d5333962e2292998c88b1a46340a996d2cf0bd24cc40d7843b0c6e0f4c26f9203264f485c968c05300154b3e2f483e107be0ccc00e861d0c6e488c2a890252532247c4a78e4d141a252c99a524991420cfc45c51a5a17e0a120d7ce1f07ba154400e8479204a0a2c14281af0c8231442ed85d90302002c25280cd0055429e3ba9281076a17a494192d1252a429c8d2843b0c3a18dc99a9249240649949968f69076a4c9a8d2d0a725a217a41da877525024a0c1ee83df247a007400f847908fe49dc8d2861f23cf315499a51a59c3e154491e92950bd20ed4940928323ce190499984d904d6055c0938005019e009c96791a4a667466401291e3259f2f5c68792cea14f029485392e9003a11cc23f91978aa240947bc50a78eea4b4494a85e9076a4a0494180a5266610ec30e924f2406465c23f8af5214e4cea99ec8ab067e230a8cbd24f252a465c7b4933b99e6480299cc6ad1791493e45488c1067e493a99bc8a5067e22f28cbc3b507c20ccc00e8551204a0a2c0af9327125224cc4a2893b0d5a465a999c0a51c3e0f74320801d003e11e423f8551204a0a2c2ec818123c54b462f483b50eea4a0494180a52446387c1ee83df003a11fc93b8551204a140c28484d92662142c29293330c3e102c01380cf25a24cd6454888f0692493a999d1e705ce099a998d22307ba007470f847f0aa240947bc8e1f07ba190400e847f0aa2409428485db05154cbe0028156a65b154c9965249928a215c448829f24914cb69409322a657009c603532996ae480449c5327a432245c5ab92f8a64b1fdc47a5323a3fa1e1c8038c2e814b1df405253218f4a4c7e98f86a50d3e24b298fc92f0d5a24da989c2cf04cd46de6f290e4a36b189c31983dc841f083c10481f897ef23ac49c893f17ee251271cd2951843253c8db929d236a30843fb89391c7224fa988cd250e994c0649389390b3a473297cc8e311ea1fdc49352e98c5618dc1ee4dd59baa23d2973d005122948ce9198944a5cb040c01552e3a53224e442a8931127e4a2c44752dd91161964446523392722154498893f24662302960c69d16e502963bc80a49d9321e441f885d1146226c764881ea48b2f3c7be92c10fee4b744804f2589aa3c928fbd25724d540c63e18a54814f0a7c54040a5814e15140524549915a23bc8fb88768a1b4c4c3a5427d929e4ba20acd03125ce1e0a052c1590b6e029c23f855304fa001c00483ad07960f443ba876f0a92029430a862f24aa14325e7c89911de0104431450d923e400439e8cfb11ca24bc5fb892c814b1dbc3ba85b708fe154c19d85e924aa4914321850d0a021424972810306da3624044837514b6029416b8209037d143694c9293249e14345e79031974640c443852458bd218644cd850902064b8c7a48d8914b6179a4cdd29325824a547be92450a1a4b74020886313362182971d2e325cb4be42845255872215d2918c26b04ca0aec02f454984fa029c3b7877502b20f442db847f067618ac30986270a913b0e02f82cd04c9143644c88972622143444d4bcf91da236447f899b8a1a26fa2a4c575179e)) (q (ReplayFast.packedGroup 6 0x2d6491e91e723d92d6671c91e3253248f48f68a0d262a2d628f1c025003e009c36a91e2884f228c19f88ba84fb1de40138c071c721dd40d780a50bd209f41eb84270c32102c7bc8a0b25932a7499a937123b1487e94c8a9d235b4c7c9c04e39820a46b2213c779004e301c05281af0eea09f41eb83d90b6e190c2138e392592162c2a88b07019a03f4010800b0a12176c3e7921f03d204b2964c3d7250b17a491e933f18ea246a71cc643245638e489f858b010e176c2844e39a4ae190c01380250da617a494a92c91efa38e404091a4884f06bc05287750ef209f41eb8643004e301c1ec80250da616dc2f4823f084e481499d858b0aa22c1c06680fd0042002c28485030bb6142c26c90a725094cee91e891b1a424876390891c98eb1c843a98857053e2242213c027084e10242ed8f02884f00945af8e3903ba03340408fbb006909f60138c070bd209f421386190c62102c63a4a9d953a251a63acc750b1614248d6c0fd0aa1109e13e8027180e16dc2138643235a0f6a6f6cded11dd46b6012801f03b217a463a858b0aa2033407e800b235a142263ad24d129e348448d442784fa48140138c07004a16dc2f4861707aa062490e84270f9e4ddc90f858b18e94ace95987a2a43f154458380cd01ea008400583a503ca04b263ac94f2436246a213d2050bd24cec9b58c7484fb009c60380250b6e17a4213921f001603340408551050a162c146827ca70b2dac45344278bd210ec2138617238e162c2805363a45e495c51b9362a707251c3908948a70322dc9bfcbc9113d06f637d81bd07494df64c8888e98eb493463a4dd99bb222fa9bdc2b904c94de64628abf11254dde1eb863107aa49344e69242a6eb23dc4d1882ea6e7268c4184b2d91c223cc4348b2d10554dc691e921aa6df0c1c44a4ca981ba32a251fc00d147d0b8617080b4a6db1c84540536987de39da919c74d24654d9e48d91f50e954d5648b899d12293c7e0738f1ea49b49348f08944a67722a442a89311182205c44741af8ede06ba68dc02b1a36002a995c72311c54c9e1738cde967f221c445888f167e22320d7c779035d4b661658268a59f0a54156881ca5674a84352888d1772229a950c8a317722222923c9550e99470e0a0812ca373033400550a18cce3bba717d20125e12bd636581770bcd06be85080a5076a17a457a81af08fe0f743128c0d2541340e0a682649613249c6818938835f4acc3ba83b50bd206bc21d84270c4a0f4c26f8e2f0a02277c2c5858926b600ac0b78b0920f6015c0108141039e04b2584d29925024c4458493269c5f491c48f92d906920cfc71790db11124ccc8d4c887082a223286dcf79161200bc86d4e2f917649244618dab882a22fa0d7d2b30eea0ed42f483dd0c764d0c0d785771b56142c7178c5f259e0b1429d4e2f8bd2481490093309b5715dc8dc85e9268618ec933928109be36ac91e929525b21b6c685848f18be38bc4604dab8aee00743e785e90b1616240158dab240a4cc4994828d23863da48cf91a904560e828d4c9632351470e1468c8921be08ac1d34daba2023de48be8daa835f0f7400e85e90eea18ec70f92b3250206bc2a89205204a4bec8e153019dde21a28e1c55109be46642818031004e0094964800b0da6470a959c77507be18941da8c20a55f4c7c3d14c218bd230828e0cf7905720a0c0d38171001600bc7724c21a3724d0c59ed1c112252bd685080a50eea308457a8645084e10ec31e9281076a17a459e92230a0a162c2c485450056137c017935b1a3634740ae801b03e60174265809b012e481437d9354a52312746034c2195ea1914213843b0c7a17a4610854509be3da402992911c72176425182830da6002c1308d1ca5233ccc63c4c2195ea1914213843b0c7a4a041da85e924464a5494884db215e4c0461085d9214e42fc66f50a7828e04b40f4826a98434c0494a8c21214e3382610d301252a002c71c814718414a462f484df1ed2016c0298c791c721764145902501164cac2a84e3996be002a63cccf325024cea610d0bb26512bd61f0801f076a308457a815d167a18f42ec8645084e10ec2f492230a0a162c2c4857700563474005906900f2481463c93311a4a4ca257ac63d1842176434d83e115ea1914213843b1c72128c3698025042216642829291000a00bc9b45291876a15dc8dc92810bd2002c096812f252248143d19342a52344c4146891725664b144938e7310a938e600e83330c8a4a042f48551244640944a7891b05163152610cc2107c2007c31e8645084e179c7ce801d08764a041da85e91c72001459e8505010a48147be932926b642ea59ed281252a2cf271cd2810016018c0bf92051efa28dc85d92ae98431914213843b0c7a0ed42f49291184200149ad8e389843109c2f383e1003a0ccc57a843f08760ed42f4800b00be05fc90293671842041407d80bd214e246a610d205076a17a49118c20a6cf481490a85510aee247c68592d8a52318f432284270bce0f8400e833315ea0ed42f49369000a05fc9b3929126d7162c9115369803e499c94083b502ae09ac17c878523714d9e2f3800b019e05fc68d802b024e1544902858904d2253c48d8e2f255142863bc90a0a6cb24ac3918946a6c71d2c4545361912a0d0c43c41b980b6014c4e680210372002a9afd299250228dc454883f1156) (ReplayFast.packedGroup 6 0x6f4135826500620af42a8891f0aee3442552c2cf154a0e6c7b58e390179429e8e48c3725e615dc48f85d71c7a475a5bfc66716fd424e490884f11763c144364dcd851a338a6c5c6670e521b6a4aac95510a622fc409888c92ab3dc442688b9102e221a11fc23f03f1175e6c588f284fb373442541bd84d6099416a805e835f1dbc48d8775035e06f413e8617160a136c30c8f2508fe16dc052800d0bae273c8f145d7801a18642f485d724ae38722ebd0af0c2e17a44aa826b03de07a42a285030a02176c2eb84070432429c00580830055255691e921d247d06f63ba827d1e4a11fc0d785b70bd206f4314862b160a136c48d921d232e159c94c8955139e490a4aad29912aa4a6485f8268837b246c3ba827d1e4a11fc2a981af0b6e02942f492a3160a190c2b384db215e1f3c84992c904624c5c92b81bd05f21e1c48e41bd837a0e8416b81191912009c574840b0a0d4b2690e9299259225563a5874d19fe0a344aa807f1b6a3a1c05c52c9a5323b947eb9264a1274a6491e874b24ae4e0c7729092a54716dc2f483d70c62493495192991b354a8e23f92549b771d341588dbaa50b22c43fb88b2a4d7233447989151942245a923c787259621745d28894a44b4b2c9b7885ca38f289c460513980f600aa85dc7870f0630bc32c88a7144e22fa75dc83f1146229c75d88789b77211c3fb884484fb1dbc13e4d9b946e489263ac8ef227226fa5dfc6a5179112ee54f8dd90f4509f63ba81af0bd21de425d86290c2618ac8e3827d123e48ec48f92410e4231d494c8dbb22ba33fc6904b2b928e24d442c88db112624049c1829f0a262caa13ed1c7035e12ec31586130c5209f43bc87750b6e17a46cd92472476491c926930707b6007494c80a70aee154490a90250a0642ec5df40a7a5422eec42880a71115491e9268947126a21640538892a47724e442a89311b3e223a553c93d126a216444981690b462a9a8e3c775035e12ec30992990c56471c8f1d2572485471e3ba81af0ef209f48e380a50b6e12ec31486130c56478c1ec9299245e247c91d88a9127224c499c88c0a47717a43ba81af097618a4309862b238e02942db827d23c60f64917929922ba33fc3a587530e42230c1588856a46724548fdc89f267222da8f1d2990bd249341ed91e30b12102c8fd8a371152489641f8da710b947ee00e91e705760adc29e92770a0a021491851e79a563f828f1c3db003a4c1c9128551204a1424145840b005206128e3c775035e12ec30992990c5618a43bc85b70bd2366c1ec923d26c6465c9278946a32f48f494c921d0e95395e141809b0515379e9a58e570a2e23226f2c897067e22ba6cdc775035e12ec30992990c5217a49268d9a9a3748f492692a28cff1e9c99b86ad084d12ee13e87790eea06bc05285e90976481433f91c71bca0f6468d87cf1bce495c8fb861925e21d343a5828d0a1633fc26f8057004208c41d3809715b6140c88ac49f0815379e68d83d90b6e478c2f4891f1bce22a48cb89389bcf457467f91fa9a3748142f48de70c32346c88a9257248e4bc288ad31f222a4df44544d1b9a36251a6f3c5e91bce47dc88ad15d21be44526f2d1c70cfe48142db85e9249a4c1c1ed801d23ce48cc3e7891f1236487c8cf81bd02320b5c1d0822b1bca154481293450a0548ce1ed801d249a48142f4891f24d6487e87b93070aa24854812850304d20b3429e51e7a49a48142db85e924ee246c92390bf04c9471e33f85e9238e186496451e3939a3f4a8e3c67f2509465e49f8555111d43de2bb8d0b9a164e1445250938e42250449993332125379e90288a91272251c49f8f7f1181346e9bc8948953b22a449c8945127e4204460467fa40a16dc2f483d70c2e18c492692e30cfe4ddc3a6828d04ca34ea33fd1c70c2e18c41eb924d153a481433f9222953b250c4a3893510b23aec449467f8aee341225dc27d0ef21dd40d780a5097619fc54e8643253217a47bc807f2382495c67f931a953b16dc0528a9d010a002c91d8c070056347468d84ff09fa46649124a9da3ce379a33fc5b70bd20f5c30b863107aa488c988924d25320a3433f922f262919fe94c924d246512ee3ba8779035e16dc05285e9252a478c25d86190cfe0f6490f922b21b6137c285931c8cff4c1c1ed801d153a4c7c94a87a30a9b15dc8cb44bb8eea4a540d780a50b6e09f48f1924507b212ec91592571efa190c2f4854d21ee48ec9ac867ea65b229c0208870a34b2294020886ea1ef190c94a85e90056432e0c090bf05053eee2bb85508a9b17a48d244bb835e02942db87750ef209f48f1924507b2190c25d854d1f7648ec005935900ee43da7ddcc070b3200ac2a881812196153e019800a8a9b31448f3823f00560774005828b1f76176c2ec80350a9e153425253158e9a3df2922d24d252a17a46cdd23d1b35479e0c0828aa3c71dd40d791c78bd20f5c30b91c696b3493494a924484fb1de43ba81af014a17a40138c071c7209f431486130c56102c5058b5923ce31d691e91e3266a31d491e932d23c537ae6f588aca3cf009c60383d90c264a6431586291c7216dc05285e90516057c8f3922b24ae48f451b91e323db22945a588a2a3cf184c0138c071c720294142828d0c5217a491e91e30ea6493a8f1d299128e4e0c3a54b59804e301c71c840b14164a6492683db08f2))))) (q (q (q (ReplayFast.packedGroup 6 0x346a0b1c88b068622f200cc163003149be0068da6966f0a4459b525d893e128c2f341d183a204b2618c2431861425e84b888ca4b322ec1a18888a46f253c9b352118efa06e28f6c3111f4d02ce13580b304c9476e4a791d79236475694a9200a3834be48d985aea34b239442288e7207221fa792d259128d323643f872b112106e63b781b887bf492492e427d84fa227a0dcc13d0eea06bc05283b50bd20f7c0dc86210c36188c70f83dd003a007c23f8f25191a148c95883b50bd21de483f8cf72075323626f877924ce45f48d28b7f23820b6c0268c8d23ae15dc7cc4c8d96fe499c9588c57146e342c64688aaa383334c2a885771a161d0441e8891110e216c43c92d7103946961618285050605fc9ac517d89be1de495887d320fe40ec3a0917d246e20f4443885b1d82222a8becd6b00ba334c67b85510b1616248be503b946e469499688a1107e3b0442e4f258c42387c1ee801d08fe007c30d8623076a17a479284d90eba09a40978f9d09521de49374f2589be014c79291d70b1616240058577005605f4254903aa1b7499c4958949256a24f281dc77924ce41fc7ccd29b1a153c9626f877924ce014c7b48cf71f3226bc1678b8314523c947ddc8ab128222442aa893a9e4b2cf46858c8d8aee46647a08025047632325c1ce39011526be93389af1252250442b88c31f2a24ea4d7c9af167b1ca448949af9232244c4258e73122d06e60d783df027a1dd405283b50bd206e43198635236a387c00e847f135e467c59e87570a62148c3ae8b8320760e8a5c1c77912aa2e0a59ed2b109be2cf43e689f11aca49cc9648ec9946e3b2259ec4df17062cf48eb85890aee102c28291d500ba01fc6884b3d8ef22e0c9588b3d1caf481c9204b3da3921de459e8e5702be28dc8f64b3d80ba334c002802f0aa20a2c0c28595805216524d7c633236a007c31a83b50bd226bc3e682cf0ec61364298852304d204bc7ce84a90ef2483490888ab10ae224499988ff106e269e12489a6935f11fc00e8e1f076a49dc4d784d90eba099a4d7ce8309be014c4d791d70b161624205850501120af49884955a39225524d7d1c90ef217a483f8955a702245c3568914837306bc1ef813d0eea02941da85e90372387c1ee801d08fe25548cf89af167a18fc16c85e909be1de486d8dcd2592475c2c585890056102c1158505012e0e7a4d7c5e90fa626bc59ec5230ef241fc59e91d8935f18fc2f484df0ec60b1c16e92c919a63eec4d749559c3e0f7400e847f0c7e0ed416989551e4a13643ab853125b206dc1d3903b991231dc2a84f258c7e17a426f8f690ef247049718dcd9f3247648ed903a92ab49dc3e9826709b21d8a0dcc13d0eea06bc052863912aa06e49589305239249cc91182c3262106e64aa83df07a606bc31c813d059e273467081b909b642bc961826c837325541ef83d3139a06bc167843b09be016c010826503ce07b40dc4955835e18e421d8775027a1f4c4aa92b1260a3c9467d873d0ec6228c490884f1b9a21b24aac775035e04f431c843b0fa6295c6ce8f97076a17a44aa4f97926624a44a0885711221a947cb49559b3a49cc48a891912aa10544505237a46e21c283fc779125625243949282935f1de4958925b239230344d79249267a109c20a903aa0170d247444b7f925625244a1885916fe21da792c92b129224d44a1900b10b10f7e0d7813d07be188431985e9076a46cc3bc9267181a4a5a5f7c88706924972552c92b129224d47b88942827b1dbc0d7862f0c2a189c2db8775154a0f6409e8f2509b62fbc83f4dc1915624cc4a08dc111214a8e848887110da370442d507f8c4e154c316862f0c2a17a43bc8545241243941f2907f0e161c3411f931f1c7a17344994e3d8e5a21a25f7ce3d059e2fba71ec7d314ae4a8a715d31f18b504f655281af0c5a18bc30a86270eea02942f48e2b027a1de471e84df263a49cc6aa92f32592015c8eb8577047e4c7c98d9240847f08fc4a452c999a64b242a8531d8c5a18541619209050a33b469592f3010e334c2a8858922614c6e93987a3047f22b48ce8876827b38ac55281af0c5e185431387750bd21de471e823f027a4c569208948827b49cc6ce813d21223ca6436883b10be205c42d4e3d8c5a18542919208847f06bc3ba86270c2a18bc5528e2b0b6e18b41ec8779066202942f484df047e334c6aa92f30aa215dc7948cfb128238f44a44f29827a3ca498a873d125e24b445d916710d94c564a188c5127a459c43b413d907e228c45688a7112a04f44524f29946e1cb443b8f290f454bce7c9854b21c908fe02b804d0592395c010800b19d604ac11f4e2b954a0f640d785b71c560b3c978c9cd04c9269e14e89a6a5c7475c964c58b0b1241ec20585049c5706bc3ba85b70c4e18545528e2b0c5e4a8e3bc9229a4e646b46cec8ad126a367442c4e2b857a09a426c837e954b06bc2db8775014a38ac3bc8aa5214d38a61818e28a17f49cc80050a78c5e18549364d558c2a18b49044aa5803e00743169307160a18bc30a86270b6e17a485f82cf04ca09a48539273154a1d5c6aa805f006215442bb8d0b123d355602580ad074e08ec10282071aa92a96939891f154a43dc8ebd2f70a052a9648f9273002e2a9402f803121ee1542853c2cf23ce3f8425490a702be37b49149197897a23ca85fc01d24ee) (q (ReplayFast.packedGroup 6 0x15dc78c8b591d7233dc69086390c4631545ef4d218bd20ed467b92a90012001c6908f250c4206148e484a924953c968d983b52552499c1f18f39003a007c0ab8c8b24613ae62c4858b005533de004862f0c2a06141e58d21095248225acc577075a0ebc0048007076a17a41e883c91e4a2d6483f8cf70c46315267bc7d31e3217a431f834f1ad6340467b8a291d712d6679285e91b363c9478c85e90c7e0d3c1618b59050a1d5c5c18f691e713df6455894911fe3de639f8a369e734ac493392430e2616a46a64f258b1646da78cc4a30da53b2686d826719ee3ae6958903a9c5f0b1c80e4d9b8c463732690c3ad00120d3c68dcc55123d31e62d4920a98eb315c9a24c55a3924aba610c623259103663b780d896b327c41618d6b0a463404142463b939a0b3c79c8f1881b3029c0529211000e00241d787790efa036430d86270aee0ed42f487750c7528ae4558cfb146d18ee90691d10cfd036630d86350c66189c1da85e90f9a18ec93083e30eea2cfc3ae80d9050a0a0c71c84fb26ae061206cc75d0a1649fc00f8157236617a4939924116b2036461c80370a5610de6108bef086e2d5c51588f8984322945ab88a096b300748cf9207074614ac6444b3fa4fe46cc4f88a5524e6490451b88a5112e228c450909d113118ee1da85e90c761dd4906463b8bd21e8431d85310a461d7426c8c531a02337c14286fba5623b2231dc7a10ec627c416792730ef24ac451b88a5114620fc6cf8878886f40f447340a7a42202942f480a70eea1dbc21b863b07960f2491191da8c770ebc3ba876f0aa21de43be8007075a0ed42f48b3f0c76191437d8b590a12140471c850b19ce149404491011c5d2d662f4843a967f1dd43b783ad0bd20f4492691f5248a2cee97d8500958b27344ad826b04ca0314166805e8ff32f3c4df8f7c886f4844053876f0eea1de43be80a5076a17a421b8629078e0f24911861d0c6e253c9af8d1b165510de1d7876f0eea00243bc877d0aa2001c7a083ad0bd21fe421b861f002e2b140138e392556282c94a923d1c9a2cac5068c79059a036459d80bc96574a048ea88a9128a24e449388c1162b197436d4b09941a27347d38c78958b4a041da80cf0036055c4ad8e4d0e26003458a44378bd20ed43b7877526864a042a88f412532190421b8e3914163de491e8c55257510de94c83b526864a0478b921519ce137c2858ac50a1214940448437046e0afc1cf4ac58a164a6497493428ff30ebc3b7877500121de43be8551075a001c2f485b707a2184c315924d0ff2256c0128e39030a282c145923d1656348491d495b9e2e40ba3fcd299249a490a21bc74b249d029e3b7877d242202941da85e90eea1de405384370ff20f2494b91db0b1600ac4ad8625158a1c4c00691cc958b15dc7928ac5257a4352562d28116122cfc9948a9d853e212a4adc7750ef230823fcc3b50aee0eb42f4863b0c8a4d0c21d85890b1600ac0bb85e70d361e8c37dd26725021c4c00685a9124d10ee9409346886f1de43ba85770bd216dc1e583d1079e493421d861923ea10dc37d85890b1600ac54e924d21964d2a37dd1f5249a256c48d4437a3ea247c2bb83ad086e162c92686fb245e490a37dc7cf23ee487c4e7801b1d723c7a21dd299258510de94a8c75252a2d649178d0a814f1de43ba877d0aee48441da85e9014e1fe430e92991b3617a41da87750ef2029c30e863726be0f241e38437087e10ec1d68009014a273468d85050df6428c5629342a147267c89980e119112b169af9299250215dc8f49331012e045c5624d1ba532303448f9351238204bc91747f9a4221df43ba8779014e02942f48d1b0fa2428c3fc83ad0b12162c955931b00551fe61da934325021fe458bd249267a2c5c99b50a3876a4d0c2bb92990cfd346e2f483b50ef21dd49a18577075a428c68d861f23ae16242c5802b0d7a179c0c0920526624ca499d926990960a7c43f51d7a47a475a68dc5e90ef21dd49a185772532190468d92830b1600ac823933126762382851c7790eea15dc1d68007076a17a41e690a30c3e4a6c2c4858b00561af42f3818124d248142928f691c994a6e2bb92951c9a27347d392691a022832851c5e9076a1de43ba93430aee0eb400492990c8208dc94d85890b1600ac823933126520a34900850b19fe137c2828f690132025c9b390a3266a06fc14a815f11162d2c444529ba5320ed494d4d9b8cfe41fa053c5770bd216dc1e883cf0c2618ac94c891f0cfe4a6492680a7115224e44988855146e2d2c9179352814f4a6492680a7245e366a68dd2991a35498e4d1882a9e4b4a04792936b001a498a9b5cd87113d4d1e94a923d0e962c2237dc6fb250217a49a3828d001a4ca29b3c5e92532190411b839f051a0afc9a1932926613ae675c90eb0bcd31d663a89468cff19fc3d1536390c604e44224b099272249c49f865716114d2e48f93458f4e4c145b59096a67f04e45b7503d91ba231c81e88e4a677480499cc51911994cd6435887516ae21ba4b0c96105360a7c420531d8a2622ca98dc6bd0e0a081c2f35311892a128c3825305917a2aa444552f9922e42545a58914a5e749cc95752e3a41624aa96cc92d127a234c47c931f15354b26906931f0f4633ec39e892d16ae2482961d2af123d4ad611c8704a5374d049a152978b12476a941c5770b12) (ReplayFast.packedGroup 6 0x387689a828496771d2c2858b3b09ba06e26cdc01f21f530d63b7877d253217a46cd8b0894171dbc3be87791c5e4a6470e8c35263e38ec0a885c114163e66870927726f538ee3b785e9243a38ea7bbc2b10566206271dcf99116d0d2e9208721069530d670e876f1c5e17a431586291c76170434286910fda493461a4e3b8ede1df43bc81531c761c844998e499c9224ea71dd299186a42bc7bb4c358ef24a6471d8f9918693ce645186ad114938ee79c8bc9116238ec4574f998e9a3e16158884a9e731dbc3be88ab112a20fc44b82b11c892a7654e92409c3b1dbc3be8779253217a492b8e1d0c564c7c726889f1e7219545e4885f1dde230a79cc6310c5638bc2e08f85034e0a0c792c33b1a4138763b79257253217a470e4ec980a6138a761c8a713222232505cc5b141514360dc850c90272144445881311793aee19f90049caf14bc4b54c6182a239b42e045b580ee002a2c3c50b129e25ac679434d8b6a31821a5c53f24823aec3a5874d0a1634944b5931f255e34844c8834b069a223496e887f0912143c2c34bc5912e2f1445349598e96264443e89590a3e20725e2cbc5113139363a68cf790d20a544424809a4ae4a6451b932d114620fc42e82ab12ed1fb602d8cf688d71f84404846a89570aac15a881a88d7107420f846b0955043e08787ec9c934cf48024a9da3de1fcc6928a9d12b321f44ac85191c9138be2d9813c9b374a643f98d9b1b4f0aac4254d9ba4ae4132690d31f137133de85784e297ef0fdc1d94b3ba15e06e2595c577255d2c2642b8da710e92a960af899c939f0b348c349af8e961d4c3908857056a20da4cdc4dd09c6016429d47f983721d2a2bac01f205106e699c88e0818b0ac454040a792621b3c49c40a58bd20ed4053847f018a04f405286150c42186c3118d211c820f7426d856521ca00243ba87790efa06e479c843b859e337a0dcc7750ef226bc83f40a58eea1dbc09e80c5014e11fc2a980a5076a17a43bc877d0372001c1d6857522864a543fc84db215e0f2421d923d0c3e2cac7268b09139a40b47d3808c8ff34a5494085e907c61874933878324f515d6003847f0aa617a42db86130c2e18641e88575252a266c5fb83911b36273476189ce8aeb184c1e883ad0aa614042ba800d17ed15d628583d10c3216dc23f85e924aa49343fc413d8ede04f21efcc0d0b5d06be1ef892a827b1dd40d780a708fe04f42ba8cf7076a17a43bc8aa48aeb06bc09e91b3014e11fc1f180c50aa617a43ba877924464a642ba8a9324ce1e0c93c4575835e029c23f813d07c618dc3bc8c0d0eea4a6406292230efa0ed42f48575240647040978390827b1dbc3ba813d014e11fc0d7877d0b6e15d41c890a6827b1dbc09e4b339a1e37aa505c8a5115a228c44a8b3310f10b8600b82e0827b1df409e83ad035e03142f487751676282a715cc3700552cee94c924d1675373642388f711f222040b48c289b3749346cd4dbba38e22a26cdcdbb2509255600689310e8a223a37dc84502d221fa0d7c775035e029c2b280c508fe0ed42f486fb1b36390487287790efa06e41e48dcc8df706bc053856509aa031423f83b50bd2189c31a8e4121ca1de43be895523921f344f88d6517d61bea0d7c775014e1354062847f035e366c7208500835f4a640538565076a17a46cd92810ef21df492d81af07924d026cdc3d12421348630a862107c533de313863307c532a69398ca899cf23a44388733265932a649a8859127a4a2c4494ca190a624bc446816923a530864a0872912492dfe3a18ca096b3304c431872f10d52cfe1d28759073d2b1644b884311a221f440988ae954f227c51388b69417493491b495b909606f614f888481b34a7499588ea818b1514053c0a5076a17a49088009075e0eb405387790ede03642a8877d0eea06f4062895b14161884552cac51549282e3ba83b50bd2339c5ef8027004a38e43698a0b154e188c562d28912252a9e2f4863f1e7228a41a7495b875a0ebc00385b70c2a0f3c853891f12b62b1471c8a0b1452472431dce2b113d03160de83af0eea00243be8007075a0ed42f483d1079243946cd80c4886f033c90a8f1700360ef2062d0e50aa217a431f8437004e00940628e390da60d3c1428a290eba0b0c8be44378aa217a490a8f1723321d7476441bd875e1dd4004877d0aa2001c7a083ad076a17a431386330c6a186c31d8ce707c600940628e39003e0614505815705162a9c21b9277037a395a21bc5e90c4e18cc31a861b23922a9c3e68b3f059e09a401b85d7236610dc9204b3f8bd2467c1d1875d167d18ee30d8627075e1dd4004877d0aa2001c7a083ad076a17a487283cd0c7625564aa907e8c7718d431387cd1aca18ec66984df0eba32a41d183a703de008206cc77501b12c5e48b8c9b123103663be80d90aee48443bc80a7075a002400380a5076a17a45ac8029004a30842cc8cf7162e18849644b17876a0f8c58b86231c5e4bcc5ef4b1797be007c00e91b30bd218fc0ab8d2124ee06f45bf81810bce1a6c58b4d21923a46cc81a8b7f251a06f267bc5b70c2a18bc8538cf7057a479a67bc91f24e6342a63ccc0d18f130865ac8025005215dc1d68009076a17a41e883c90b32308429180250bd218fc67b818121aa436c2f384a905861a6c9588b17962e1ea267bd2df16ff499c7cc8b7e96b3))) (q (q (ReplayFast.packedGroup 6 0x3e4c8f091fb857a14041d9875708b2115489a8021139a30d41d151f78ef2008c49b862d08da40ea8facff51eb92a9655289dca3830af48e051f1a6b2337a8f7c3c311b547a636d88c4926f247449b927ca3c3212c45b89b516e524de2368d2112251ad620a91db126d11b63bc86b4883f424c451401987de003c1548b95033604d4180841f08da0062898c553248d3b4602c82d50a623b424d3c349134d38a61228e28a067305438f474d878627543a684d09c93049c0054d09909623cc9b48884962b44d48984813853a292235ac0230c4e1ad43e6881311462484496893311761ca458a481380461ad43e68775102622ac4a48cfb25722f2446148138d6a1bb405280230f9a1d5c3ba86271a1213742a988131256401c49e4b77a3f6245a409cb770e524c8a35ac9150eea247c48b80230c66233435685e9004618cc31386350eea1ad47248c0d102640cc8f051e79ad648ac2b185511706033c07f8a28a0671ab439e92d523b640cc6e651e18e7a2a6c44d51db969640140af833b0951204e39e852321ca0f9436788a525aa295c5f588129c9324ac450873d17de4b5452b852324151ad648a80230c4e1dd431986b524fe342472451c19c0e3f82684c0230c4e2f568d98fc296ef248c92490048d6b1ad448e4a0b96ee23fa35ac0230c4e244c0118633119a17a401186270c6a1dd48d9863318f22f5460683c31a121cf427386b5114a214451b8a55059e14ac6ee8ea91116282c7f04ea986923aa2684c0230c4e46cc3ba85e91a112f5644c88e7108a23bc8e0873d146e0b3c6cf8b4b17aa21fa63cc8e1119a244c1e1891f122e46cc32e8c789027204c45251d7800e02228ead34f1131474e48086ad11f1474682d8876a39b234c35688daa38f47c449551c191ce1ab447751b783da07cc1d251858a1e23a24e5c9cb1a0545f61488872a2d748645b088fca28722c442f8b89104143ee24e8460a1c3204c4964ee582a23b9286dc8f70d3a23ea865ca311165429e0f980dd0041428e2f492c4929700344a55089829a4dea83fc4a1093a0ecc00546d1804e0094368503d8bd248fa81dc919119a23cc48a8bc7122d31861658c6097e7168c5f9503581f2040c05e5027a3fa1e0c3c390270cce0bf445f4e1585963852817c231073d40b6006927892f725ec447502989c6337c1348147215d008e3ba802286d7009c01486bf06d61eea7e1c89f1226245c32e8fc18db622da7cfc2d7074d1fb600d87ec9f1301e400540238ede008a756c51d11c139360f981ef037d38ee6da8fe51a5616242c58a5a8047008c48f4dbfa11242ba6deceb300550d2e6488b2b230a3e9a0b7c16f22d5008e011834b122a244c48e8d21882a24625dfc94111862efc4554c3581c2038c1334bc5903e20845138836977723a420a88ec971f23ec20a88fe96771f2c3cf83a9022e2942011c023123d2cae2978f689613041c6de4a9d8d120c9c3cf4a0b825e27524acc00500bd1ffe165814d037d1fe654f88b280471dbc0114201857e063e7dc8ced001504f644f824510d104ee2b284dc82472eec46940238ef2008c48a92991bee1e8a053cdbf10b9008e1a5818f253217a409e8927128a1de449c865d0ff221cc0118eef1151008e49c813b12621ab42cd82eb014e2d2c3d2848b040203cc01187ff0cba048c32547f992621ab494c877d11522f2446082cb16961e944c8815f06760a0c44746b587862d5a09ec34b12261fe43bc834b25024a641a58c0d031e04f42f4874b0aee18dc35a923d19fe36dc7264809862e340a403c8af0a3222c23fcc34b2502063c31b92990bd21fe23a6c12f1f811ad6285896b19fd063e0c7891a8c832d2c4039004831f1de40c7454d9dda2172187c2b707f60fdc89a929e82cf059c35a8f9e83230c3c7c4418f8322063c48b413d8bd20ed45c7813c89d3079c7e1419186961dbc8ff418f922a0d2c94c85e90d5a063c0c887a30ede15dc900850b0d9e0f942748501108d06463a6876f169606445b7891c831f1dbc1a5884d0a9a190494c85e91252063c3f982b1056a22e44168fa71cae2734240813c831f238c40482b5105a2d2c0c7932490131fcc494454d8ede0d2c94c85e925022c241a586410bd22024505929912b24a643568a9d0a9a1b3c90087a309d2211c75688648a9b1ab436787a307ca15dc2a64a9d909a4d744354809a5322024491886f1d5a2142505c85126ba21ba404d29910122566427886d1d5a2482404d299269a1ab4367894b0f460f942858c7e8a9b1484280434b923e0d2c48d450d87ee002a1a5c76f0efa1de471792990bd2282c54e834b0c62143416581511b36170413482650d2a3d0c073847710121df43bc8d21255e0cec2a64809a63e202426e850b23de22ac4c8889090134c7c94c924d12b22f12286c34b0c621dbc71792990bd2495c726850d0e96142c4ae84dd0a8a36dc67f4587a2b2209428f88c686971dbc90e8e2f0ede1df454e87791012282c2f4929906960adc6cd8643165642bc2a185870e952cae505876f0efa2a743bc88090bd24a64717834b056e190c59592990e96142c3bc877d0ede0d2c2c385010a0636d41fb80851fea002a54eca0b0ede1de471792990bd218ac3148b3b24ae478454e82b71b3642bc26e84e30a1601644d74b3b8c5218ac505876f0ef238bc94c85e9186a2a7415b8d9b1675) (ReplayFast.packedGroup 6 0x4a4c4768b1f10e947063ba87f5019e1d7c2958779133933ee55291c10eb633ea8e0c0cf0ef21fd43af852b0eea3b3648e899d997247dc9088899133a22c2703c7750fa533ee3e0891d154a1fd494989150a06019c67d8e07058e32e454dca9b0e7a0104908889899f74a4c9398cfb05ba490a67dd273242222644588863168a21fa65ccecd11dd2a963fa89e5019e1d9466887610a56005465c925b0eea485c3e6877923c224cc4a088d919f624ec2fa928924aa2a948e08dcd09fa002c0a99283190f16ec64383b2a51348cc98a51e1922a1dd44f287f519a2033c3b092170f9a1de465c925b0eca14ac00a91e111c2246448b92550e5647046e68153163a326c2a982f904ce40e402f8551003a4c1c34a85baa5074c1c1e789cd0042099c06d80e90aa149560a8937b24a70e640e451e18ec21f343b2852b19a2005491991e1249f493c2fe85f510a5493e46a85f7108548ce92d815103920714115818aa42f1dd43bc8915123e245c39e9232a1c3229445688a310f20d0c8024d0f8e7a49048708d0f200932e63fa89e5019e1d843b2852b19a2005494992171dea1f343bc891f263e32e4499894111b233ec515893b0bea4d24614815f038e0e3c1414cb9819e1d8490b87cd0ef24a4c4348cb9113d485e3fa80cf0eca14ac90b891d24234a4c44f921110553b364628877129222b47668838a42f226447288b10eea23bc3bc899d867e401447347f5819e279490b87f5249e4a0c92a899d1ffe1de481d499d859e3bd43bc8919122e24548e482cf24a60cec50684a91ef6057c0a8899d250b17dc4255255913e245492792552507033c90b87f5059e49ee77a891ea4f305449bd525b82963d4a92ac9190d4a4912927c0cf242e279c3fa524b88fe16ea3fac91d10d2227c90b89e50fea385c9498779197324641818c9b122d1fd644f891519721dd48d7891f110a1fd448c504f8a66413a922c991110924de47b88fb108e17dc49b4cb9913e279490b8775235e4a4c65c8a36a46f236491b8890a48305441698f528ed30b743b44e9985263a6291dd1fd0532206a91bce7d106d48ae0258266a45305447eb52238296270a90fc2dd0ec1485e3ba91c90ef2245c919891ea42304f496588b71c8621a2906c2d5165d482e745882aa4130b745975207857a1d82901c86d105e2344427825d85520972745c33d1d1547f6147829310413a2e1248e8a93cb1dd44f251fb91c6218c6718844963f230c4558b1f106e0b7416492fc963f0bec122828d163d47de45188e5117621b4766882ea3cf22dc8d3c98d10d127964f28d21923a2eee48989151a42247a5bbcbbb11c52d5e2f78b5693cb247c48a89e50ef21cf45bb50a7a072099c1349277214d3b0e0f9802093cb3b0c4f2828d05b22474489889f10d2338c42549e5819e279281cc03101b6017a766c2451d9940063bc88a49f2f224442b8ea9106d3e56489891f1096245c81c88849caf238472b88689e830b6c29b875e9d87033c4f34e5f8bfa2132684c913119a166c6844e5791e62c9441540cf8ede033a6e6c0851eb935a643b88591d9620e2673ca371145304e2998d68977f2284435892b182601024e5c6571f29033e0678914926f46bc6e6446d85220aa440e40cf8eea008c49b862f1c5e033c23685e913962efc29189c71e8a13842a98779005e45947039315194338f40ac4bbf819e008c49b862f123e1cf480046b592861cf435a4a9b90ba3bac43b49cb804624dc31680cf0ef2482235acce71285151e848886a835f25043528948819f1dd40118bbf035e38bc3f6862f0c5a11b42a38ec909ba1d743ab8d9b0042272c2a886b5019e0cd401382650972397a4e5c4770b82052c22a800a8d6b3d042a880cf004a03fc11d83a68a8f1ad401181af0c5e11b45df8e2f0ef242bc6cd82cf245106be3ba8023035e0b4c31c86b5177e11b42f492730ef21a3c05285470a463d143b18563215e272c3e94547981a4b8c2a3931f119a2a6c5c745479286236c480869d153506be3ba8bbf004611b431f852d0d6a17a43bc868f014a13742708053035e0b3c2b181af139a42bc60692730a8e09940a3800b19420eca0d7d1a7035e4c7c7cb84151d8532861f28ca10b9a1a7698f869d12791ad65df8023057a1ad4717862f0fda366c85780211e8a3b2426e87570a62395c19a826502963d7400584551705395e15e8d9b215e13742988ec91e8a1fb40108e570296170423b91e69caf0af47ae91d901151ad60118bbf08da1dd415e87790d1e029435a852d21c6395c26e84e114ae33842b187d3242e3d748ec808b061e43928ecc02506b23e4e0c284a88d6b1de434780a50bd218fc35a8f9323b11ad635a8f938a463d1452b8563215e1f4c0a6922a8d6b30348e492e325b21ad44a188db12021a7454d4bbf8eea008c49b862f0bd21de47c9894924821de47c9893b0b46252423689410d4a33ec01189370c5e47dc71785e9057a381c8e08ff502a63d74042800b0b9a0f948fd8bbe9f271de401189370c5e11b42f48f9323c349cc8a94f93923e17a42368023126e18bc3bc82bd23ee4c7c39e8e071fea3d74042800b2382054c7178f930e1a1cac44c8bc9116217341f291fa9f2717a42368023126e18b43178779057a47dc48c8e071fea3d74042800b2382054c71789170cb21e143c182f90aa6099c02f80db0aa2)) (q (ReplayFast.packedGroup 6 0x12da8fac2d515593dbe8fa92730efa15242bb8f6f123d4aae44f88e1116e20ac9558868a69f0b74556534d8c5e0b4c389534b867e35a29a2c9131232233458d89169edf3dbc62c88949edf4a849a28c591edd4d1662c88a6a3eb4d2c3b7877d0a9204cc9a6852b09f634849a282bd23e94d369a5876f0fa61df452b9344a6971dbc3e993411a414d1e9a389dca68b247c47088690e664d1271dce3b00fe0b246e69220a69328049a3ca5b14514d1644f8eeb12294d0e1638c8293cb22b44778877048a2792927d24f125e213c30788d0a663239499888e680cb03a40325341858e31c280ec36120392cd61478b34a67b053c2e15329a65249649948df302c54cee10581c6959f01fc56743e389020f8a99cca5b050d04ce3a4877d02654cd63e6863313e931ce3e68c72a6631bec5a5532d85b62cba995c7c118494b062fb92c0a5e74bcc49a5329a63e1eaa992c363010228a25bbcb7711c94c8e2598708a6371a0c5415315803a006c34a52fb8036054c4e252f3928624f4449812510b14bbe16a92e8a48318bc92052e99eaa3d5c133815300aa0082970c8911ffe236294bc71b1555172e121828f0b962e1a941c845054621fc37d82431555498e2998fcd8c723f328d4c5330c661d925c7cb8f11e940068d4889096ef2ddc4774dab852e2aaa684c62f1ce931e66d588b8826704cc48d4a0b8c624262389c15124b6096e0e481c5040e062a099c13304b624543898775141615248e4857725064a5c2a44a0b8f9a1dd43b785490aee23846848e1713ea27c42f486330a161de463c8a0b11b134267ee87752392279c31a86331a11326693188848e2715242bb885d10ca1d0c38988710eea29dc43b47138ede4a4c3ba8a370c6a326212dc91504b6168c800825b0a9215dc3ba88b70e264b7e54f891e8b2b4dcc445425b8a9215dc2ca825b114516562ca889ea5b3361c48f529b923e4a2e45b8aa911092ed6420812510f51656099928b0ede24742ca88b705fa1cac3bc8b168b2b15243ba876f0b292d8605388768b2b165461d91c90aee21a45b08a2900ce0af48e488f3097a2ed42eb84f0976b12f40338633176a1d925b0c91d0e5623cc5b0824911094a2e2a48577116223743a18775253545ae0a88f7a826704cc498928b026622a412288eb0e6645aa634c2d918d1172e2e58aaa8ed318d43b452cb8c721d7a951c8c51c8620e2944c8b91c8620b2099c1332512245294bc577123e48ec48c4c998f9a0b6411b8cc10b32041c64c52898b46202a71bc707185b30b438041338266239447b8e371145096e45d8775126a472454f4133a51215dc94b81330eea472412d9283920229dc47d425b913e096c71bc4bd0e661dd48e48c0884b71dd48e481330aee23a453b88ee82674a8c44f825104b604ca2afc2db0a663b1a12dc2db0ede4a4c3e68775146e08dc31a8cc10b32041c94141338ede15dc47092c911e6385c8d8824504a24a4c2bb882b123a244c02283031b92096c71b8b2500d2157c09952c991e620ac74b8884a52f4a5c951c77523914a5e944929725461dbc4554f6f8d4a3dbc43c52bd96422332951d289254615dc3ba84bb123d4aee16e8c709ec318e47b052a3a546227a955c2fb1c854a8e94492a30e664a5c2bb82510eea28dc955921f25dd4aae3998251123a28dc3e38f631a2233ea954c2fb048a390c7828818a5474a5c3b788eca43f1f1c31a921ea53b18cc2998bfea52f227c3ba88f3252e4a724c6c98d12254a7e23e84b6a53b15dc458929b953e23ba94bc2450e5a2d82946c231029e381a945c5a30ef224e2944c549123529c62598a70a50704541d352718f424b820bdc08702f545061d791409b9b00146e641678e7a059a092c5f70249456e168915a8d3b1b5c34e416d9e7205b250ec31914390066304801898a7314c9905265a4a24a8a758c00d1d6149563d09344a2830eb48a0523b8e7e29da90bc2b724a931563d08c54965b46c45964b15856e2c524d7c00d135d48460069264959300345645201801a01028cdcb2f23353d3e3918f4e92df00344b74bcd801a2f32721c7331c85059e2f8816683231cb40c851e1801a48028a2c3fb22891abe2d186ae9cef1d1473b51c18e563dd2859c61d21653dbe3a08f6e999700346654ab3801a2aca5bdc00d16f538ee15d8e3a8fff08c43ff469d8b8a1a720b6c1f702d9392e0068e4aa137120c84d47f7801a1fda858c72321611f7e3a087de956f003455b4f9b801a3e6a870c1811bc12c8e0068b229533003454c49d9801a27623a8c00d0ea11d3e006874e937f00344df4973801a25ca599c2eb1665411e1bb923a953b1f2c54e501186ae411a4b1c25112c53d6e15b8ae29bcf1d246f34f43893e49c2629c7a118a53ce60fb8f429c0f0b5c80845498ede15226b4c6a51eb51e6e3cd8ca51cf5343e9ba888899f724044568839118a3a2c4494b1f88ee1a4a552c09d1eb927966b4892a8feb14cc3af46b58e1232fc25a45498fea033c55289e505860b3c16c92930eea49cc6738b1f0ebe14043e683e50d6a152451b86a510f220fc0b485f70ba52c7e55289e505861fd43ba82d9059e149c4d9c779252649cc6738549146e229444b8f3910f220fc2d185fd1365279606789e5163e2a9415e87790eea343c67d89149a1f438444a4cfb9a1e247a58fcaa519f62c7c70391c0963f) (ReplayFast.packedGroup 6 0x49c0c5545d93262452a2dcccb122551660258ee4a8af24545a78912a8ab289c43c54539cf649e2a28c9bf11c11e6e0a8879b26f5513e0f381d69a8305441688264938325d40bc944d1a822702a26c17922094fde03d93f6a897253c3a754498c161834421544781b2253c91f88eaa88b4f7c49f93e1924a181446a53dfa7c24f7c46b498791c2261c4895441800e5102a21c89f110a0cf445b53e18bfe4f82a20c3f7210550fe0088712a87b24542f98918a87727140a780208e77408439d54398c2a4ce2a1bc6230cd950d648a899312310cde36d889883ef0e841d390c7139a07dc0718336a86723945a788e2a86324542fc88cca85f252ca16d3ed11a250ae3028920a85316746055427857a435a4bdd1ab12f54f669ec889ea7a318949e85425a7ea2344305892ea847254c4a552a5922a238495288cca8434d14470541f91c22d9447940ab874a02ac1d0541d9e360e92a0dc17921692a665a78a99105939862978e60a83318740115417a1724b12967c18115b1258e3489194845b0b14008822c92af258c4ab8872a1a318c48685057a59e415c40d54158e9e1c8c9dad3b51171504e30b899c999b0b5c666541182961702a07c29512e550362f489aea8170fe41d9540990e217fc4355407802611121cac39507363daaa02c50b1471500e302923ea80324cc4c98940a7ff23cc7468912a7cb4f9444453fd9b421c0a9fdd3ed0bf217ec3388e7510854fe63908992a7ef0aec14253f58be617e446a47e98fd225fa9f9c233029a07229f8c01701694fbe0a485bca7db17b42fc88cea7d7016413653e9846607240fa8702a7cf0b4484c53e59176290c4994c078932301c2dd931518f14f8e86f874ea7c3182c46753df8c02249a9eec231073e068c0fc53db8b6602928ded1bd12814f664428c27116d4c06980889e97bb04545ee53d79272249c32e8944a7ab18143038842a7a705dc88253d182ee17929e7c6010db94f361d885dea79710242ef53c98f8235b29e3c2a310314f1608d80e101ca137a9e1c59b1ced4f062cd85aca67700ac806933a9b7f0134270496b8a623da402c82d51b7e14c416a896b014a1d929dfc8f3277b2214905889ea7771ca447a53b98a5a291274fc5311d3d4ede7828868a76b20b444388a11d1623d29d9c8bb116622bc42085ad10f54b2e29692ca93d718b44f553b18b5a0fbc38c8c489a8724b4760886c8d8f0d6c6a1466d8d8e19b29d7c40926714eb64e18da302aa007c1ed53ab82f20b1c9d4d01318bd4e9e24c83b12671443e8878cdea74b1cac36d53a38caa16ec933537da6fa21aa66dc2d519b54e8661a811aa73f11ec25b539d8d924e6e20185dea7331f344fa5397961600aa9cacb4312914e4e62b87a2a723127c25185dea71f082c10385e0963724ac58d88da8423083410885e0a6fb238c9be9288a71b1774381538b85b6336a9c4d33914b626dc2f0538787fa42129c2c40313054e0e3e48a20a6fb21ac1218886a58723bc46d92c310ed4de62f185df042a1b4a9afc62302ee178a9a4c91910d24d2448b535d9bea247a9a4c84b1d82244a99cc5e3201a177a24cc49d0932177a998c5e10942178a807c63905ba403a961c92b10b2097441c51cda39a2342950cb15106d4a0e99092f28c97168c32548ab9292230c4558890a4ff1154242526da6f2252272fcf2103912bae57588cf1cbe248291bd28310c5480e0fa815aa3ef01bc41050bf8012368a84ec2670042400607083a89d33480c4904c79933a16ec23b8020971f2e3c47b4bef84863a6258ac82f1066105441649b398f222ea4cec5bf03ea16ea455d31f15691ff644990011111152647f9237126504ce3ba81238266267409190e71629048e3bc81330efa15242bb899d162a1f343b78c731a8e26cc8fb90bf13ce17a4455927324fe4cc49508bef0ffa4d7c091909d114a3aa44284bef97de22828fbc99d162a04cc3e68d470efa15242c58589058631b401549b3933a2c54639876f0efa385c7ee89b2962b2c547cbc76f1a412c563be87790a9215dc8fb899d0ede04cc3be85490b1616241618f971b9a49b458a934709f613fc3b2854b1c5e0eca7cbc2c3192e13ec6de48ab926625247cb88aaa09721b443b8875209621aa636c22f06ae31b28fbd27325853dbe0c581c69d9b01fc16493391a5508b61168a9b82ea071a4cec99d24e61df42a485771a0a247a4cecf6f133a1dbc099877d0a92162c2c48577057a2a6c3bc8ecd268e13ec3b28633122a49fc39e867e9d9b0af4313925b0eca13ec7ae4a9b8c6a27ec27d9348933b04cc3be85490aee3dbc4ce876f24e62a6c71d8d11047d38ee31a934e9537344465c499d8efa3dbc099899d16b21de454d8e3b1f8628aa71dc6351d992a6e3bc899d0efa15242bb8f6f02661f1c9ae8de913ca1c5c33f499d82661df47b786270ede4a4c3bc8ecd145626747ff8cb9153647da4cec77d252628ac0998017133a14ac71d4ecda69e3b328d2d1a511c54de649988751186215c7f98890a6ef05a455553758e121bfc1058238a6e7090c765537191da20dc43a892910ae097446c4c8580160224642536fa3661e149b5c9170cba244a9b4c22d038d4d9e1218343051e283a3fec88710fa348c3fe535f904620c484e882ca6bb1f1c7b15357a6ae49643d353579be64c129a9c6910b754d46224844708f2)))) (q (q (ReplayFast.packedGroup 6 0x33261ae802b07f63322107cad300660e3457280750c620d2c03e80790c6e0b5c008868f041e002c7b5814324ea05bc0158d2119931634280420f806642b403a807f06962b941c68639004618c4008800907ee332422183c7139a00840a687ff041e062a856c2d700aa405e08b8cb4999349841d984710922118a569c07500fa01e401982d7002233247b583f70886462401982d715a632d408b904e95a70b5c02a809715a53dae005814302de00ac1fd8443095a4bc2664c07500fa01fc03c8ae505ae00446648097022e3dac015904f078e002c0a1816e9ed700a48568009078e062c3ff8020999301d41c686310c722b94011803305ae32d402a8ad3078e4d640a1834b01b2099417c9113123901d61c6803305ae004403a80771ed6405c02a809728b60c9454d923126b205340db8021073e0f1c89a83f51991516e7b5838d280318e480cc6370c623ed280bc0751ed60e3431c86370c623d6c7da4f6b80663daa03ac03300ea3dae02c84e1165611fc70a4075871a18e431b863100660b5c00880751ed6025c4a78ae315a101d61c686390c6218dc01982d700ea045465a80550206253c5688325073e06dc8dd4fb5929e2b4271cc4bf097a23c2568c91b1232516c48e4a9b82862a4e19291ba871b2b9401982d700220e34013807d00f604549198fb51526002480c4a93871a00cc16b8115196a4d640088ae500aa52ac22383b1004e01f40fe807b04b60534010847b1c72040c1318a8f1f6a48cc52280d9129e2a4c3b5877328012a4e4a78a93082334dc3b694a8871b2b9401982d700222a6c65a94a52962045c522841100560fec69783f50942124ca51844b000a01dc571825b031605340e38021046e0e741c683d30f762a4a208c033294a2b9416b80110456381c0e3814302ea104403c850c95372b9401982d7002201640258055012e2b449ac94ab088e0fd41fb802b012208ac54d4ad18012050c92d8ad10056528c1fd9016a9574d641e389cd004208c4a554ae580660b5c0088625296a2b9401583fd294a1124025849714ca297c0484ae58c4a0b5c0089045006601d40818115001632d41fc80550892111c23c8ad3939a40bc010403385ae00445698625208a00cc01394ad29662732019c01105ae2b4c31294b515ca027405085290a5e14cc01583fd00662734a5b931704d952de4e68625296a00ac1fe91bf162202440038ae307c20ea422284b10f9d00ce5698625002200cc79b54b582ee08ac0e354b380ea527c00554ad813a2b4c31282d700224114050826d294e00ac03a810300160e7c1fc93178342178a79bc3fd066712b42224033813a2b4c8df8ae50c4a0b5c0089045014214bc29983c7090211fc00594a100ee00cc57182670666189428582f906223cdc0e3817706ea0e9c3e789bb1a513cde11b822b1e6e00ac9c88550a37f46fc98b4ae595a61894297809d0a66142c16b877515ca09b470382f9064a273411b8f37237f0f545e54f37a96624a44a089450bfe4782572c53315a6189416b8011208a14bc09781511e6e0be419291bf0456068457251bf8eea18940e38177295a0d7c082912b0ee646fca59c0d9222552b65b18ae09e6f027416b826695cb42d401580751e6e002a569c2d7013a099c569801105ae0274a5880a10a5214bc299850b064a52b409794b3296a08dc3e28ae520b228cc1af8a5aa96b48644a991e123d624fc4a28661124d52ce2f491e1123552b604e82d704d12b4e00882d7013a52c4294852f0a662b4ca56826d064a2a4aa58cee50c6248caa56c2d70a660274297852915a605445718a9295a7028416b8011046e18dc82c8e07024e52ac4e6814302a214a4297809d0a6652b400594b1078e2b4c54954b1813a52be16b8ae295a7004431b84b315a61112a56c1510a5214bc04e853305ae004403b8ae3152618dc2598ad302860544222848115c62a4c11b8703038e08540c54a9392a62e3c5bb87f7152552aea5381c7073e0a040c554a78052009411581c714b60e7aa52c2d7002232d42248447022e11e4827c9cd22ae0082569c2d70022413c03c83fb07ee01f40058ad30055413e16b8011209e071c7038127082230dc03b817500560fd4a514411831600a40128410a09f529c1ce904f294952a648b9423128e37cc49854a796ce529611b82d715c64f9c4a98a93171e1fdc5bb8fa7072e3ed25c7cb8f1201528e0058091028605c40e244118822001c0485401923650047c7d0231f1d16c61f285b0a94301d408a8c94a93f0fe48c5549d98be05e4809549b8c2e16eaa49c4c12925525e1678d26a157016c16a8531215602fa105d4990b7600a410594970dfd52662dd8cbf0e12525e21a8da0a92b12fc48852a3a54623baa49c4e71a6e268aa48c30717012c962ab8b24a91f21e4777885aa91b1dd42c484f926f1522e1659098a9131c8c96254879166143c45851ef91de47bc4955485853220d2a41c1530b79520651888faa8ff182c55f547d8c3239d2a3dc841056a2082a3cc8e70a1e23e2a35d46b11d151de47488bf28eb2c8c41954738bf61d427cfc1151f3d47ee8fd8898a8e3188c5b3546f82fe2d743ac8282a8db1e0c476520b91e6221490588b6a8d720cc7258870a8d3184c2ef4ead9d5a20aaa33c07d1d6d51960dc923e84fb09f448a4275910a510c13a54638256060aa30ce0728bf) (q (ReplayFast.packedGroup 6 0x16ec3ab879e8de71a048ca41cd898e14c40e68af087d30fa41f689808dd3019c13b46c38f9a292a25ed02312391186466851b105510ce2198016886b188c3b0442f8c4652721cec2c91d0635ac02c85311fb21d940d381bb050630f41ce80be88230be476f43f38c464eaa1e3c72f0e990e7681a93a0872f47a445643958aa22c1c064802b02fa002a1c6c3b106f71264230410f86f20dec10e810e80e7041405540018fc2200c25e8dc909de01cc00083f286671dbc69b420f838e0714118815a83cf29944ba8359136d062e3d5894723f21d3a0b7c3f90796111206cc02114462a0a03ac01105ae52d40198237231e381c015811500ea006c0fa81e703e6053c9ee83a9206a040c29780b500c641d406c85dd08564fa206cc4450dd2346203ac011006608dc16b918f1c0e05cc03a81150042056c06c8e4907f20f2c222816f1f3e0ea408180e7016905be379949a81b30b5c02494a080eb007400f84b302b60f54348938d088900ce16b801100661ffc06c8625296a41140b7802100ea08dc8c78e07031600ac08a80b500960e341fc8e48831712cc79b86bb09021c0a03ac0750a5e14cc0c5924d0ffe05bc010803301b2004416b8625296a083c02594a1005646fc64a839507fa3cdc39d812f09020ccc0e3839705f20c440ea83c70ca60e721e3c39705f2004406c862505ae52d4107804b294200ac1ca812f237e01d4299818b0a5e4934362839d92364a1c8de439785ae48ac1074333872e099a107c0d905ae0044312904500161ffc0b7802100220364312949e83171ffc0b7802101b20b5c0088625208a01d42178435295e012c00583f9078e11120b7c0d90c4a0e7206cc7ff00ea14a42978533006605bc217818b0c620b5c5718023064a142c16b80ad01b208ac1cf835d0821036602580ad064a142c16b820f0666008c3618d370bd21db406c9219247e4abc4a34333815a0c9416b80b3036e3c741cf420fa462069c500418b82de10bc19287ff00ea14a429785330a160b5c008818b046208ac01094af009602b454d800b086a0f1c199844507ca259c361876f1a6e083a361c7bf06be0e8a0c5c16f05ae2b8c3ff8e07029a00840a182d70022071c0b7832500ea012c0568e49294e062c1994435864a10d4215902104ce0ecc2ccc04b001510be19287ff00ea14bc16b82370c6e1dbc5288b3b1e6211ec2b74333878e00ac1fa8332872b00cc16b8c9504da0e5c703416f80ea14cc28582d7002205bca589457123505be03a816f084a10bc299850b05ae004402580ad072a259c3b3814304c6002c1fa802b031616640e3418b83421b0c0c547678a66142c2cc8e0682df05bc2c9c63127cd05be03a8955015a012c3ff876702de00a4299850b00660b5c00885930b32071c2868e07024e29b4131838d0f9e2d224aac7ff0ece05bc01480750a66142c01982d7002252c464a85930b321434506838304cd1ffe01982d700aa045c64a476785ae282c019801105ae045405a802500ea14cc28585930b32381c28682630d870d645ee4599846e2b42286c2d7002251840e3416f80ea14cc28582d7002205bc025802b2962413c1158593038e403456884b30e06120422243958066004416b80b50456529c1318e0682df01d4299850b0b32004416b816f00ea14cc2858033071a2b446de9232871b0b5c00893f3004200442598445078e002a03ac03305ae004405d90ad199a0164025811500ea0e341ca816f0a1a1b0c3b383950066333408a801105ae1894a5a802a8ecf50040fe844726a211e49f980208d8700cc00882d70176012c1c68ccd022a0e540b7850d00ea0164a008033199a004416b80bb009642b402c8075071a0e5408a816f0a1a002c1fc802b1d6607f412d9233029a00842598fb51dea3482286c50d0a0d0e561c68033159a0e5485680110c4a0ff422484ad00420e760a682311c0d0e560148033199a045416b80110d8618e49a18767072a0e748ef8f6e8d8701d4019801105ae02ec025805920321b0c9f38fb48d870b5c00882370962071c7038449024e0fd400545998c62164e31b8ad0871b01d4019801105ae02ec02c838d1a5e127c24a85e90c6218dc3128639088603641da8d2114da16344aa894f247e47ac49f89451ee2249a1c6c033199a045400882d70176012c055816f0a1a00cc6668115071905be0a1816f00550e3628280ab8b261dd42cc407580220b5c01980bb009601648568a9b00160c94666811500ea0fd4015822b0ede02ac82c821315a902ae019801105ae02ec0258059215a2a6c0058ccd022a0fd4015822b07ee0fe41f280ab06ba296c69b86c3201e253c107d0ed129e508c4a38a6b127d02ae0198ccd00220b5c05d804b00b242b454d800b022a0fd40158eb304560fdc1fc83250ee202ac3e4894f041e05444a980d90eda3034a2394231c7225ec454420f80220b5c01980bb009601648568a9280eb004416b80330176012c02c90ad1536002c1928075004205348dd4075878e111c221863722a100ce0198075069601e403f807d215a083c54d800b07ee420c0198ae5071a18e40118075069642b410780791536002c1fb876b00fa01fc0088597005212540c584430ffe0f1c010420f95a6083c03a807d00f200cc856807f05ae00446648f6b0456084c0df87ff0286008400583c708ae2fda7b5c77b06e9) (ReplayFast.packedGroup 6 0x2b34296825e959b43f42048af303064cc212fc61b0016490401a9207072a1d843af8ab101064bec4f385372636008421283fd085616fc12f8af30056060c87f8ad90d36315c5668103191e117a579d38f15e50e5657d9468806b1f04041861b0016490497d89e7006a00941ca80c1159a040c040818318ae178434d86b703ae0c6422fd381123d0e5601a8025004e1f043e380830c36002c92092fb0d2200842dd83d508e610246ae85e303064c945a2877e806b020c30d924125f6279c06e8395006a1a4401085bb07aa4b1c62183db805208e21cac5e12662383a06ed4690d7650e201ac61b0016013c00e87c10f8e020c92085dd01ba0af416a8183011e00a41088035018e032422f877f0ce2194a06ec5dd009e00743e087c72482186c97d89e71c46099c7aa80dd211600d41ca920d15c2023c10990d4872b10247a180290932154411c877f0ce2310a041c61b00162b2c1ed8083267200ac9c4900d07fe4e3c10893fd0d021a443388683009e0dec71b87c1072a1d6c27e826701ba00d21cac61b009e43840af91f513ce38d41468bb300ce399427f83190efe468c1ca85531866247c62d87df1129316e3a0834304f130ce43d8891191a515218cc31905ed2ece01a85030192165a041c61b1596490497d89e7004a020c11c8bb3159a2e746d08cac87b7186c00589e70bc2178c34d86b90d7a378404189dd159a1a4461983da959b030497643db8c3616ec1ff8acb23ea490497d89e71b424dd43e383db159a38d21edc0830a461d6c27c83db003a047c08480cb214d30ce041833b06da0dbc08380ff0ee2140c01a850b110a00dc1758bf7129230cc76d88ee97ef1d043d24bb3810617740c18bf722dd2ce635b861b0b764a4435e86bb1cea4bec1d683cb079e00ac2f180170042060c54282bd186a2ce45d98b03010e2fde0838a28967301ec62d4b07a8d21aec30d85e3201a2cd435c869b1aba4bec4f388f3123e2c1c59c8885057a481c0bf86e10b764a445fb83cb079e2ecc00b8021022301ec0888c5b80aa02d25fbc8f30e7e002c992938097672ecc1e58536968b02040668a29006a427c027847f00412ce6a3486b9123e1cfc30d89e7116e1a6c55a4b35984a1b8473a4b1982be23cc3a3826f0c36279c45b8009075a0fe42018bcb0b76368442581830d060a5c9c78af30f82247c1a1827927b201bc977882a960f2a14442876517fe247c16788b70686315c5eb4ad5950a22143b28bff123e0b3c45b834318ae2f5c3b282cf116e2a145ff82d5051a2b52578c82b11e601bc48f88b7068646c459c4ad5910a20ac479806f123e0d0c62b85e102be09e2569c77d277d2b366cb8acb029609840058a83267200ac1ff86bd271e4ff2541c0831aea140a353c63513f50fb60b483ed0d4e174a535c1751f511e6607180f502350a267aa83d3192106c606a8577138e019c541405d8a46017426f84e108fe0f7400383ad1a660224082850080bb148c0d8857721ca271c017916500ba0eb400e83dc8363148c3b282d9116e02942918765051a0b6401b92b103620a243cc830712391e6612b824311090a26824885e8363231443b88931f16252206ac8850e823412052cad50f220a24052934f15aa1ef42918765058e06c406a89fb0f9229ac7a28c110c760eb41ee801d00ba3f442bb87710eda1e6448f4a83884e1d044424799a4aa4c143a0888d10f621e434f8b188c771414280810515050a260528ad505120f641e8863b18221e640a781450f3b0084028c05100151e663c785bc8c7730fc3cc8caa8363148c0528765058e4d3c56a81b105120f5c5688791182217ae54d907a8513029456a8f45187e1e6499e41b1814a4d3c29189fb0eca0b1c09d8ad50f7a49cc3e48a6b0362277c4e383e50aee1db43b88d11128624ac49a85eb0d3a29a20d8c067014a148c4fd8765058e2b543e487bd14d61db43b892730c7606c211ecc5b26c21e920d8c8c510ee224c5a288ac8277148c56940a595aa1f243de8a6b0a4618bc31c87590c4602948ad823d00fe36dc5cc8ad1093e33bc09d8e870b2e2e841b781b1051108f63e487bd047a30fc7a283b515a2019c3b6879d128624ac49a8877127a1cc432b8bfc8f3b49cc213423d8f7a49cc3e48523047a14042bb876d2652247a213c869116e22141a18b34847b007c720823c814b2b54052823d8f223d12052c62315aa1d6431c862f15a22b3411e80a5187e1e7468140a58a462b543de87c90c721d643118ad1010a021c21385011822016c0528e7b15cb340c01040a589020f3405287710016165c7dc80291875109e1d68a87001600a47dc877106e108f631c862315a218bc5668085047a4394720801d0ad20174608423d8a4618bc31c876f0c462b44566808715aa1d642f487c90f7a29ac2bb8597005208f43c884de847b021400a805d003a006c1ee823d00121dc40ad81bf02be1db448f931f084e2d2c99b9070884f109c3d44ad18a462b4256ac523259636e43b18e9f0c5e188c16982c715a7292c5668ad19cb2271a566c52315062a6e013810515272a1c8724a83a0f6022426f80070ad20f72535c6350f8e36e2525c4e122ca00bc0038a01938e445428240d59e6627bc5f4802f010603542cb8d2f094606b45a3497b8a6236fa4aac0451007146c26847ff8e5a1e0a3d5c15300411d9e0938d788e9b))) (q (q (ReplayFast.packedGroup 6 0x70a502c635140938d629686c29c431cb41478f8a9c1f15ec5544ded9bda1d8a703c2d303d137b63b286350fa537ae270847f18213726a2f81c895fb38dc57e90fe9b7f01f403c9397001530b6579938f0d7a30b26dec4ff020a4ce26bad391267204142824d33859e12a4506817f13b500b60f48165057a00b2691d103073d344629182d5215601645c180bb017e1f247534d0d85aa2e8469580f92741340e1ff8b8d1c42125c9bc4cfb9ae2332683b85e2995b378c6fd807d137532564ba840502f21864998944d20d2002c62890671601323e449890111de3a5441c4c65858e325a404c2cb1011316e60884e107b215ca5eac57b24752e0e29890ab12d632447b48b4188fe15ca57fcd71080a2e7430a8c01024e068c9d64ad382ca00d430d89e715a52bf625a801f04712b5600d857295a7319448941e9806a2d040f491b30c3605944f3891d116e289c44f80351226059462d44f582fe13be809828283d3186c71a93c913ce3e8429181e9116e221448f8aa9116e2b4c69b41e995fa07a221bc73f09e907a671a85231f42186c5a093c902ca00d44f381e91a6e10dc45b8913123e247447989030e52289c44f84c10e7e33842858eff09de019c1f28a2916ba0d8c0058cdf274e13641d944378a1610dc44989011072524c48844379a6e4a2a1cbd3bd116d07a671a8fa10c362d049e4803513ce07a421b869b0d761af435b8397001200ac670852319be135c3be8b831666315c3d28cfa872f33742918ce1001635e40bf877d18ae247459993b50e521e941cb443799c2148c66e84370bc2177c7248f430812099401382690efa3c5c26b8550886f148c00485df0bc20eb42018ad50156338481484d70efa10dc2a84ad599c2148c01281831706135c81441e99c6a148c66e861b03d24f3424c93ca83d338d430d93c913ce1a6c3be8c9482cb00d430d89e70aa6059454282bd27922b547d0852315fe33845ea81e90efa2e0c647869b192b247c29192392701323e2f085df02fe0ec40054b839706427c51441e982ca0af401a8ad515fe33845ea861b19ba3e845a093c913ce323c809836302fe002c66f805b0efe357435b86750762194c27481d503d20992647ca850a160af42548a2902fe019c66f8037188b22dc425882b055e31125eac165057a00d456a8aff19c2186c54285231f42022c9a382870d7605fc9cd800a95ff059457ec61b27552b560b282bd1682186c01a89e7097a1df43bc8ab997aa24724edccdf005e443a406d1f1000e34020b2c0350c36279c0b282d313f62d044068523236612f43be89db02ca0b4c5a0861b13f620342918885097a1df444f82492656279c599934f106e230c4a482990e821e9434d8ab920d520360b282d31682247430d816513f62034298803505a62d0425e877d2366279c4edc7791f8520360b2932b0c36279c40689fa82cb186c0b289db0eea4f243e090d905aa36e4442882b1206233447984c118920f9456f49db8aa605944ed8e3505aa186c4f38035116e221448f8ad506861d0457f8c111e8a014c0058f3316163c8c1ee801f08f208e47fb49db8c36279c0b285230a622036285880c932f00246bc480d916e221448f882b11e62b4c0378eff12050e5e59a83968d1300241d68afc890f1f1c3cf868914a21a1c02d84e3077a00241ee416582ca1dd43b584bc82cb00d448988e1110a059448f876f0ee21db43a08903113e245c210c249101900b601681651dba149c01a876f0c3647d4470891312061cbc25f8c8c82cb186c4f38035236600b48fa86d7123e212c4708913123a323c3be8c650aba221444f82490e8220ac45b8299122623849ec806b02be05944ed88cd130e11840078609083a10847718487132d323e30d89e7123a00d448991b3097a3192646c8e1130e11842664c65954e316e803877b122d00b630d89e7005a1df469b929a8b3f2aa4440402d8c36279c038802d19b60fae905889e80e3465c470402d806a186c4f38c5b05aa2d0448f88f32366175c62b884b119a23844898987110a227c12488b7052e1c7c26893d902c21f7c1f5859f005a059400180710fdd316e30d853715a930ce2bd8d8c983337b43ba8b4496db0f0c5b64395881243f40148394968b30cc71c88dc966737ac59993609673348c448427994924c6413c4b359a1a252258ccedb09a223641e18928960f017c074879e95e323744128c331345097e4418343116900d612f94690c3600d4004814b1b2e1b845838db91832270a12fc25f0c3600d40a585bf24822c2c00489e70ebe10944e18db921fa10241cac6bb21fd097e01a814b1b2e186c92d82d5057a0a344e2839113ce1f043ad86e104be300402d8c1084bf0e4412f805b09bd097e5788884806b186c01a8007168a0e5454282bd2756097c6b890611e5e10141d68403030214dc00b85bb00560444348425f84be00d43708b38872b00d41ca840504be186c01a8395075a16ec3709061163222121cac61b28d22cd41ca4c339c7231925d9c3cb07f22f2c1ca4b4584be00d430d92fb1ca60f4401085bb19de016c3ad8afb89c63ce4133425f806a186c4f3920716ce2bfc1ca83ad07f2100c2dd869104be1fb46d08af321fe1a6c35c8c57123e2b3669b87a284bf00d430d8b67240e0e541fc875f15fe3faa041cb33149100d630d9241010600d4903875f072a) (ReplayFast.packedGroup 6 0x3d440fa80210d2e16e420d800708ca1fb4091441b8b76195415e925b02a210647ae8a85240e022c29181330f1e238448191c11239106615e8f5d004a040c7c9413f8c1e063430a813f0eba14ac291882b001e106445b82af14c62dd40978fe121291066295882b0c2a24540c686d7032e221484a8745053a4d540cd812f199e227c5248349082f1dcc48f41978a561d742918ff50c2a04cc3ab8dcd1fc247647ae800b02a616dc27e83b30332105c1ad8196882f12a41f6d0eb074d066661a8118832f0d4489a835708b61144881877f1cf6427209fc6150826063400b860f0a36247c6e38ee1059e295409f888518de065c0af8287050630f489a826504ce052c2db93590802345c28041978c2a0b3c6e68915123e1cf46e393550ba60d341f28197029616dc8ec800b07661174280845b0b2d065e7f08d1f245d04fe48a891f0e7a183c2d282510b4e104c0c6801702d20fb475185d30e1a1c6438d8197043e08840cc882b001e0a740cd806b0fd204fa0ccc2cf13fe29546888133097a23840cc8037099e105c269419994aa0b3c8cd839b04cd065e48a891f0e7a05a42e98ea30e361c6438682cf13fe247452a8413031a005c0cb829d1056344409984bd11c23fb409781990832106c2664fed8f0e3e1e17c8264832f05a439e819d134a065c0078349025e20ac734889e9dc3146c48f8dc70c2a2454307818d0dae22dc1118ee1110a425414b92971d453b8645b8413031a005c6868a57057a20ac7f6812f1fe2099228dc6150826063400b860f0dae40c445b851b110a343452b82bd1056003c1578b7502be1ecc141451b922a0634137874504fa1dec8a940438e5612fc28d8edb099a3e1c021803d1dc143b644290d19772227a856d117004a4cea847c3d721a138e60a08e3923853f4e1e484409b7736ec4a24f499066145c47d4de78cae2dca47ec5051b7a140246bcde711fa20d428a88d69d5b313c285873519fd28b62de85bb02a628b2736cd1d1e321b4c25085008ca300241e88650989f3ab448d4b5b8c2e2c7a59dc1f502ad2c7e9c89338942b186484c4699942a1de416586230eca142c11580530d3219e48d9801f097a477c32a83bd006e51b48d984bd16b6240a34cca1504560b2c1328e6d03ea1a6250ac22b00a619541918e8505f246cc4a5c78512391a4e0db9316834f177c0d385e68cfb0d540154421803a006c191805523261a62115c4210cfa1db4115467d864a0b2c11b87cb14a228240728b3a84571e3c1154651a2be177c83f937884570b2c21083250ed608ac0bc8a5d22023d6c9bd8097202606dc1d4422b80a6194411586190bd20b2c2108033064a2b8c132804b03ea050c0058693163e12041d9915f0bae252c48d422b84560c947e9422b864a0b2c3b8822a88430c9402982cb0f1e313c5718265009e00bc33e8a51142a1dac3b8842104573d2484783a104560684853c5e126621b4a847c0f91b124e227a4c3a9074606847a485e0989f0c9416582670f1e0c94029805f01c21db48478a090c32313a847c32505961db4133909900be313c61a8a0888431dbc328920502a217a4312908f124e223c49c890d11d61084454508f8b0e252a845c88d21070a844194ec98a12140c1ff853c9d573d3c1c0874e99eb420c4a546518c4619ca029c2cb15ca120423b84831d92014c19282650286002ca0583b309ba457c328899b0ce71f24509465185960c947408cf480a72b9424084831d922f2c165805302e6050c09684370ca21a3a21bc61f046e0702029c05306222b942408bcb090611dc165800b28160ecc33984dd0806457c02c82630a16005470a908b086e187c75544378d1e1dcc3bc8436a1170b2c31192531425385689a9100886f423c4a3405395ca120424184770596099c1328e8100a6050c005940b076610dc26e915f19eb188c29d4437859609940a1826700a63a0457284811796120c23b940b076613741f2915f0a163854347877321164eac3bc8d3718ae247c4798c9d19ea10da845cae509022f2c1658e8108ee502c24184dd04ce014c13281430766457c70a908aa11f420c8f0508b8d1e1dcc940877b293a1de44a38dc921074f7c9f04e15859607a429d4ae58596349c4e68ae4928f251c486888f115223f42bd8bb89b93379c91f46738596099c70a8f390902138a238c6b7003e19cc38184711b9141de4808a3111dd37263bd865303aa396a57ac6350a623d8c00a8dc9038d1ce61ff8af50e7141d693393009a330ff468c50718f4234dc68250678f8627d2824c9130c06212a814d3d10055406e47185ff11d140660f2823aa01f0aec6954ff78e424b127f5c605258901e656585010a0601e403e939722bd3f4635c8dfa9f6b102c5438fa9800e45927c5c68115413dc609381829edf3da4648847f211d3dae30287509e870d9c1b4941b00552de60088db500fe2de407d901a936f513464a817912ea26dc08182869e6f2ccc5074f33859a0c941d14ee38c5e3bd25aac63114e510763078b7516aa10725acc25116b20bec12a8ee325524d8a791c8b510923c144824f1784a222e409c91429dc74a24471411d823a03b276ec2cf13fd3a9e24084dc9d2b00a41b94e87857a099a72cca2f110539267678e2309d129ee19d87a88ccb34bc9a8430d8cca0c343c246b3801e11aa245ca7b0d66122c2e94e3983ca)) (q (ReplayFast.packedGroup 6 0x2d628fccf051131390e432884711363c144594e059c0a4df42ce88bd1062390c47351eba54621da838c9a3103540ce60690329c0b38144354c8f968a34dc62b9071191d174e434884b119a174c41540818102002a5dfcd4d177d47a643491b39096244c45b8f05113d374e42d8887107a374c765887ea3235254477507fa4e630344c4c04b0e3d0e4e9f88536841723dc2bd89068367189c3e3875f0a16262431386810b7a07b42dd83b50f8e1dbc3b591e90ec206cc0aa820b00120b0c16d83930f3e154c26a804b160a149c69b8b4520fe13348d988dca0ff012c266882493131a0431387c729321d7a105d499041616f234ec5270c420ffc4c484a311f91946043807f010a0a040c0817f21c200ac00586510bbe51a48a08d9b076643ac22889cd004230d41cf4651a0aa002c01589bb16c6176436284a30ca21a7282ac00b00560c7c1e5907e98db00946364f2d8c524c6a51ac285146a03dc0cc47e7845e0d741d341e58e060e6437f4077873e3cb400d81e505ee1df461b87e700ee0342796d0eb05053a96020883e99930c9c82a4a83845e46423cdc4a91e5a2772399c853107e3dfc428472f9992177a34ec53d0a01012e02591ea84771954324404b8096238411cc72f1225012e4708733009621a20f8c2d302a251f40e481f11d49012e8fc877100961e6c11c86150c5e08ec00b8b910f921ef4686876d0d39158602a856084732a0c90387bd0ce61dc43b682390dae1c2c9ae845ea35b4dfc48f4a83809619cc3cd91f50ee22a0c3b087bd23593a960a88ea4a35b1db411c86d71e97247c685c89f110a32a69ae89908f37012c3b882390dae483466882cf1e960af4169879b0f7a2c1c3b68b3304721b5c3859282971b19942804b078a4e18b45c683ff173a125c9a84a838ede012c11d8aa50ee21db43cd875b0f7a0b4c14687110e161a7467d840522be101c4e182611506165c281806704e91e6e025823b0ebe149c16982390f3604bc45b882b119a3e04425469d84721b5c927869d19511e6e025823b0ebe149c552876d05a61dc44e185bf075a33ec38582390dae493c3cd4aa58012488a11dc77104721b5c38585e90c2a18bc11d8ff5059e0af43b6879b8ed61e6a11dc77104760a3416782bd0c5e2a94a21884b0e221c2c4d28884954b185448a479b96664c846544793827e212a34ec7a116661e4a11dc23b0d391e4e11c86d70e164c8234ec62f0c2a17a43b882390e1a1dac3b68793126a2164449869d1d451e4e11c86d7263e1c2c442898f113d08ee02586150c5e1dc411c86d70e163d74033876b0eda08ec52b8197235a247a22dc263160d08ee317862d0f921e4c133803711c21184622404b9a160af40258ff504761854316862f08323d7429b808b14ae00bc22d423b9a160af40258ff504721b5c9038a850a6e1e6c7a9801302a642fc00e832d04ce08ec02785b90016450c20d423b8b7642fc1e591be8097342c15e823b24b62a9402a804b1446002c34685bb079e0082552c2bd240e116e3c9826684771dc422d8d0b0476185409987a11a6e1c2c3b6867e84770af419287c913ea3d6c4f88cb104ca1854316814b154a14da059c3250f9219cc31789ff04ce02cc056815304763cca685c45b0ee21dbc3b687a11a6e08e436b870b1a15436e3b688f8926f436c49b445b88b618549189233240d48c6919845b0c2a1c3c3b78ab10ed634dc647445b84721b5c91892330eda1dac97992bb08b549363b5891ea46348c4919c7bd123d48c609992070c5a1dac69b928e847308e448c522b8c5e2d9a90cc2cf21a508e6470872f0472244a905c32514a21bc48008266847308e48fcc8e10e56247211cd1f911c21ccc434420b841607b411c51f9a3d247ae4708725123547a67c586811fba1f1c313875f25f652641058238a3bf08e438151d980aa0aec13351c38e162f228dfc04f00151a363469482a37b2c349ba51bb9b461d8416f8dd119f64eb420192c68f1319643c451b3934621fa8d1c33b1a6647526c0c5271b01466e422887f0df636aa8cbc6f10751464e3139206a3131f2465851658ee61f4a8b1c2d3192d45463d5826494c7183c0978a62a28705bc1fc84b7092e35c288ac29d175536163388d84a2270e8c11dc3a9041208ea887c623269d43f65ea88e8a17f18b406c509d8e1a2612530c40921fa29827f8c49f020a00aa7f6c1790c3e4ea27c9c2b920264402797c2c522c53b86296906e9d2b1d943b186330fa5347e99885e31af24b1c85f4c6f8e5e16ba5aec00516ba3cbc25086d2987b03e407b828a93071f4c3b047e9945e23ea3edc0271d291d764338f7510c50eee3ed83bb0fc91c6e25e87828d2f17b496245d384ba23822a5c05701d6137a28dc53105aa016405d44d3880e4e44872449b8a620b6c3b2446585b627fa22ec02700520dc222dcc190666323a1d8c8d511b2233c20a88d0875f31ac00a41fda73e07f20fac0df0041048e23b878f024607d42318465005200240c282830f660d443bf41f582461e3c3ba877d0266152c06787cf0dea0ebc23b8f51139a07d413386970b72008402780e124b60e7c00591350762260a1d7d29923c5048e3c781230eea04cc3e841238f1e11dc32a84bd08c641b423280270052126c0038009075e06147ae828301161ecc28087d10eae149c0918da325261e0c9b8412388ee) (ReplayFast.packedGroup 6 0x221443485950b36186c93984c7009600645c344c39092220c4838911116a287c43340198ede165430d86350e3a00645a2876b2322131433f86df098612fc441816909aa3af46d588b489ab130c25f86df0b2a1dbc3b5861b0c6a1dc45ac44c38dbe165430d876f003219fc0d984d50ed618d427588b1098604bc9b186ef859e29d2275d1910e3a466a261c0190b2a18d430d876f0cfe1b7c37d887f0c6613ac2628b450bd21f1c6a3911509851b7e2ca861b0ede006431984eb0366135431a8b450bd21f1c6f486df1c0a0af47f0812f1bbe238236fc76f0032165431984eb0366135431a84c50e3217a409c89d50b2a18d400c876b0e2a09443b88bce8cff241c25f88e489d7232c25f88c689ab241425f88e2898b212425f88448987209425f8828890f007c00d856f1539116e7ad920b08b630e200cc5950c6606cc3e384eb0cfe27c400c8f5b064a121a00cc76f0cfe1dac27587c713e2148c285876d058635ac3b887150b2a18cc30d86350bd206cc00c88f711f2474c26183590506057c61444c38cfe13ac16187c71ad6165430d863509aa130c50184c5153a138c3cf80210de24002262cc3f1e363322261c6870ad21e7c2718f2b000a4b6a00cc70f0982130c2628905119621244338829113a241c09c801889ab13ac33f87c71ad60b0c636802b0ede1dac4f885230b2234dc60f87150b2a18cc30d81b309aa387c36f879f0652280c08c83cd08f21034252869b0dce2f0c1d346df8dde1a1c36f8e41094919fe27589a50a461f1c0d985950c6a186c3198d6b14ae292c3b884a10a0215dc3b6924d0e2a19fa250cfb51c8200a42508493003e1a1c95a49a58ee21c543b785950c361dac3b68c1f1a6e19fa2cfc8f7169623e2275c7710ede16543198635002e186c0d9859f134a32646ea8ed10982020c48288cb1092220c48384eb27853266298859503661f1c5c88763010615dc4e385010136137c27085691c8126963e385950c66186c0d985e90c6a1dc42cf876f193237543b6876b0a461d8c146863b07ca269444488930d9e222a4d2c91516661c7438a8d9d134a390e36788508c771404282863b020a41ec2704dd59166220442388f7102e226a2cfc76f0b2a18cc30d863503661f1c2cf8c991aae21946acc2cf14aa0c94133848789ae121a6abc7c71aca1654319861b0366148c5f5813a99331c6426088cb1092220c2d689068b3f1f1c6b2876b0eda1dbc2ca86330c3606cc128813b183e167c44084c11105167e3b785950c66186c31a85e90b3e211c47b8d9f11f1167e26088cb1092167c4144c1f920213044884c0f8b2a186c3b580830c6618d42f481b30f8e303c3b68771181a35947af891f048649541a482932016307a607c5950c3618cc952486ba3aa23ba041c5950c3618d40d9876b24e6020c435884d110e22e44908ff31255020e04188799aae1652041c5950c6a186c3b5927310d221e4420887b02d20a440418771112921e62ca8635181e1dc443c4c0f8b2a18d430d876b15521dc46ce4a1f84860a449bb487990f6216c41e8f0510f1281e72188f493d3488c4674989a3f2238a2cfd3b1120d16560d987c70ed61dbc3b887610ebe0a344c485230a6234dc2ca8a1f1ec6309459990a50b3e396469b859f182a20ac805889e8b2b1dbc3b587c70ebe26242918d370a62142c3b08595057a0b3c48189e91202167e2cf88b293d3130464c45958ede1dac3e3875f1312148c69b85310a161d840d989e90586281c2ca88f5110e20b45d78904940f219c432885b175e206a2cac1b30eda1f1c3af850b1312148c298876f0ed634dc3b089e9058616543988a068b2b1c646ea859d0b29281e0d987c70ebe262429185310ede1dac3b089e90586429462b8771182a14b4146876d140e22046078882940f227c62b8d370692356441388c9108e18240078139183e066c50387ac9ab3305462b900b105220c42608d58a14b1db43b8876b214a21dc4958901127a22b44498731098250a24f4c7c70ebe2624291850b0ee21dbc3b581b323d627a490f91a51255487e4898d37014f1cc405351eb8ee21dac6a691a50e7e390a8d2c7710ed648c443b49e98eda1dc43b7876b246634dc4f48a371136130444e49e9946e226c33f87a30d3627a24c4c7c70ebe1d843b8876b0096262416a852b0592487c44f907f98ae28da5e7c04b179d26263e387610eda1dc43b7876b0366262415e8c25005a374c754d1a511dd374e0168b59110a227c25f824920fd2d664888849105222744418ea9120d26263e38b590ec21db43b8876f0ed606cc4c491eb058630546e988e11056244c425937310d147ae48991eb23f3218c45891f9108947ae42588cd105609744344989943e3d8c60a91eb110a26244709261897e240a702c867097e218a4c4c869116e1d0460a889f05f638144c451eb90ee22b446282fb23d549564138831104620bc647c6ad13092d663e3875f0ec21dc42938b59057a0b3c1f54b598f8e1d7c293850b0ec21db43b8876f0ed606cc6478b59123d323e3af8527143e3d8c6474b599a6e2d14025828d16b20b0c60a8c570e3e2d146ea85951e2f16744894b599e2e1e84025889f16b23de44324f1790be210444a82451e2d494e01380250da948ce43b892b246322b44628f0510b127960d9876b13c9488e430889710863c144574b59848a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc460a80a7026b22148238aab123d029e00c887b118a22546eb8990813b34c478c4083918a1cfc45940198f8e06cc2ca861b0032020c05389f1013a1dc409d876d0ed6148c60691c9026a248445182ff10d904d63b780830f8e029c4f8813b0a461dac69b85950c3647243b8876d0366359404e850b003218cc31a815d119e210c6bb88c911b6208c4308897239a1cc460182a90f5a0fc409a8301172a197c6b9415d8c3630340b3819f02ba20b47a388f4833f48d444d416790363d1c432415d8c36472417f413b8ee2027404187c702ba00642ca861b0366012c47188e510c6166c44c8245027637a446e87430e3d04ee0ae8771113202740d988e30b2a18d49b188630c3623944228633118e012c05383770bd21b5c41289e50552003c2cd819f02ce483c09a8301044e0f043ee409d8106029c16187c713e21dbc2ca863503663d6c252832516a2121c7ce89dd20e6027422d40a7810605743e3813b014e295c29188e0814f165430d863503661dc420f87710f8e020c09d8de90ed605742ca86330c3618d42f481b31312148c52583b50eda128487281d90aee303405341d99246228445c8ebb1255029e053883b107e21643988eea814f029c09c8868814f029c46288771e0a22b2053c73d014e16ba09dc771113e0574470813b0ede165431a81b303b2082c7918866841704ec0ec85950c3618d40d990930ed6082a17fc7311811082e0d985950c6a04ec0ec8a070f8e020c6b59233198a145441541d98f8e020c6b580190ede165430d86350bd206cc15e8a5719c2142c3b5876d0f3634dc0af89151642167c480413b810605742ca86330c3618d42f481b30f8e23444638d6b13d20af4670876b0eda1e6c46d82ff11a5020e1e181d90b2a18d40d98633002e04ec1058ed10106186c3b8876f1baa1dac919857b098507661e181d9027605742ca86330c6a06cc3e388e3118e211443f88b10b3616b446e876b172248dc47743c383b204ec0ae85950c6618d40d98ebd0786238c463884510fe4f0446e43c38f8e35920ecc13b02ba165430d87c711ca35940ae85950c36239410581d90785082e64c813a83b305742ca861b11ca04ec3b786330c6a005c0d98ed10416020a09dc879110a04ec0ec84a50b2a186c3b592730ee218cc31a8ac5027607643b58771094a165430d81b30eda303400c86330c6a17a41ef840d276637541f78c4b1032205c40f44a58f8e165431981b31ab110366069273081a12942d68900894b05a46069255053a12941f78ff9113512966068e76881b211c605883e87bf165430d81b303b21db4606876b0ee218cc31a85e90a46355c31d83e51b3a39dc72141d98ee205742ca8635108a21fc41288990df61d1414e8a490ed621aa09dc77102ba1dbc2ca86330c3606cc0ec886d1112239409d8c0f04160f0e3b5893483b330540ec815d0032166c1e1804b183621fa1e1c1d90b36305400c85950c66186c0d9813b235e0f0c1ef885a8787165430d8633036604ec8d781d90b36305400c8635078620ec1efc7310e3d0f0e2ca861b0c6606cc09d91af182a05a41e188c910c22cdc41143c38b2a18cc30d81b3027607642cd83c30b5a21921e1c5950c3618cc0d9813b03b21dbc2f48139181e0a441e18829104e15ec3b58838878705a45d541d982ba1654319861b0c6a06cc42688cf1242238c443882d02764ec447a415d83b21dac2ca861b02ba49cc263804b003206cc3b8876d206507662ca83c3098e012c00c87c7059e0c94905879f04ce154c52a80370a16133a0aec3c3098e1dbc2ca863503661f1c4f882c3090e05740ec83251eb6099461a80ad265e017a0ecc76b0ede1654319861b03b2165430d81b30eda1dc43e3876b003218cc31a8de907bd05762ca861b07861dac3b7863302ba3af40eccd37098e4a920aec76f098e0f0c24385950c6a06cc206832502ba280c3b8876d0f8e0b0c54181d90c3627c43b586330bd214dc96184e71b9a1c5c252815f05060a1c096913f067613ec27e800b00562f5c89044a59d32131c9618717181a244c09e85cf1696416c6ee8ecb10a110363e3859507860b0c26a8a8313e2131c3b786330c3618d43cf83a307520d6437e86e7005613ac074856f08ea103429b8dcd00bd10361e182c30f8e27c43b5876f0b2a18cc30d86351d7a02742c88f5d094a002420644eb87860b0c3e383a30676165426a879f0aa61db43b889f10a161dac00c876f0c6618d430d81b31eb60f7c75e91c91a6e493427587ac87bf3034263804b25861c5c1ef44eb898e012c8e68b71238d13563ca919688df0a14141846f1a011316045821508df00140c243df827a1c7a1e1c76b0b2a18cc46684c708de13141e1804b0b2a186c31a85e90366135427582bd1fc204bc3b683de89d711bc3b8876f098e13542ca863503661db46e944d588de1dbc2ca861b0f8e2e4469b92a6898b06cc489446f8366244c3e384c508de37a42ca861b0c6a1354436884f04ba20ba26ac595003218d426387c7098a11bc6f483c30096135441d89551031135626a886888df131c3b785950c66186c31a85e9036611bc27588771256216449a91ef0272166c637446f898e012c4828849120e11bc43344eb8ee2165430d84c7003218d40d98a070af62efc81b886d1176213c78288a2898b131443c44d587862e4a262c1b31226) (q (ReplayFast.packedGroup 6 0x146e28d89428fff331447d46e98dd202ea3eec07f0592005c6e68d0d2441146e3ba890a8123016416a80172156024428d8ed107b23a0476182688a3734445c840918a360b542988ba701ee25ec64880908f8f0164986479b8a621d920c3c127030d0bfe2cd82fe85130a24740443380fe0b244bc879b08662ab23d6c32d04cd1e6e14280bd017640d402b811a8f2b18546a489ed257618546f78531156246ec6c78d1e8e3b14c43b14719880a23f238bc009080a33ea37ec62117ae297a36fc2c90a5636d44bc86fd19da1b7a37ec52b12f2101c6da81071d991bee89283590bc62c7c14091288de30c8c1cf46dfa2be13fc628469d820e4e2233fc77324cd197e006893f0e7a1cfc49788fb0cbb18841ef45af814a083a2cac1330eca1dbc3ba862727b6165426e85530cba24f44a489430b5e21da32ec1330eca4f6c26e85530ede1dd43b186270fa630ac64b85950bd219743be80cf1aaa3ae4525835722ee057c65091ca8cbb17a497c45af8cb21ffa2cac1330eca4f6c26e90af0ede1dd43b186270fa649f4190815316a22a4493990f7019d086e10d863e89d7016474844d58a5a3a52268c915098737dc48f4399819a1ab434d821b005e130c1cc88ba898718d416c8f110f9a08dc2968af5005238da1ccc0cd0ede4ae43ba91c70d5a0e64066865d0db61df44514399a5721ca48e3438fa77623fa152c5230d4d047e6f9811f0d9d086e06687751f2d083e2918db90eca0b643e9411f8aee0f9487240cd805e1dbc3ba8623094203342968015023e381c5b382d3208a499c34787d3296a073410781c904360be418882a51f76433c48942a5927a4e54495421b97ca05340058267215e016c26c8021270a12e493f420f8eea0e6485381a104c90736587838f2201047e01784a1019a14b400a85230c46047c16c81cd02f2188c01780cd0a4614b42508015023e0b640e6815f18e6083c0e4812f0a461dbc296891d10d2086c15284a59226180446642a5906623ec649888c8437245c5b78912841f00bc066811f18e6086c3ba876f24ce14b49ae8919119a4f3c48941cd932e083a08fc02f0942033429680150a46188c3b78775039a265c123891d054a047a218c9bb0bc90a963ba85e10d3609e63be805e82b7480c0ad801f0d69091e31182c7048d0736066802f0942057c0bc88690eea1dbc291813504f2315c0e688211f5e22ca0e6c77504863eb455581cc826b04d440e885b054a21ea13cc8911672216c4c5887a835b217c1a18876819b033434d802f1d9e0b1c16c8f4d0ede247413c84c3035909e6066876f1d9e0b6434e82c7123a1a6c7a681ad8eea315c3be9381023f231443b8b35131503360178ecf058e0b64146876f1e9a188c3af84a10eea129421881ad00560f7c2f085df02be05cc0d483f90eea315c3af876f123a1f4c06684230e0619543be8b3304f2523a066c00b019a1dd426e84e119de4d6408f877d0a8a0db408441ad87fa17940d6844909621f4a252c02f098610c425244c39d9e0b1c7a684a10c461dd402e44a5805e188c76782d90ede3d34250891d0bbe12940138409258e3ea2252d2b100564e4424c877d22624662250c53105ba3b3a218c17720d500be3be802f0ede2ae2217c23d123d0f7e34e8a5e805f04cc017938b18e604cc3ba876f0efa0f7c01782dd085d0f7e6858bde877b012c3c1402f805e31cc1de4247848e2c3c0f6815a878317840d48706877b1dbc3be8ab8805f1dbc017877d094a2474674889e80bf2ccc62b87a4805f04cc31187751c0e3d34169802f00be4e44a4693790a6e10c41fc90450015017e017805f0ede04cc70382d30986154488c84a080bf04cc70386230eea0f041de801d00be0f7c00544c3a07204cc1698e070ede12862618266877b1dd422a83c0805f1dd448f81330942001426883bd005e29743be8885113e04cc703891906921d0421a44d18ede04cc70384c385f21296933804b12951286099862316ce381c3ba876f003e05348ee89cd0fa5116e1d483a101f23c6a21acdfd122d107e1248a0e881b23bc49e8b1b12850fc64348913182e22121efc2d312d90f061e093cd06f50f0e20285de8783127436990fb004a4e9a197c0e703e6098c19743af85ba10d2180c62717fd089e3a285c510be21dc7018ab4841704bc4e141d98c5e451a0d9d0231749068e425825d1225067e4d988c282cf4a8441c415d82ba20849e3881a82bb057415482a51081057642f82af107504ee4428c31122d0276317934f02760274004800718d6149c1fb82c70a0214140828c84813b029447080a5013a04cc93080a50c5e4d3c8c4924108c2012c41588b710d2011415284d1076a16fc097886917121dc409e413b82ba057c00c809d09ce246448a813b268231943de8af9123e17d439e876d26a904ee31780a5013a46249a780a70ee204ea0aec0a5013a4624317934f0ee20574053813a82bb4d3c00c82c718d600540e39117041233ac834800a826b411c8fe885e814f18bc9a7934d05a60eba04ec771231218bc9a78019014e178c6b8935f12ea26f40af869d002a1db40f888b7013a30540ae800b22de2d8c09a415d97c2009c3b59378814f029c317840717a64d3c1ff8015003242b416380a5080a270c0a8813b982a4aaa053c3ff014a18bc20289c302a24d3c0af8179034610d477987bd0eda) (ReplayFast.packedGroup 6 0x28347dc8087229600ac20083cd14751b563808cbf0da935de39f92d49adb0af40f44d598eee227a6abc775026600b43be802f1aab4b5444f4d0b86be44aa680c407010e4e5c8a54cf5828610da676c2c51f7933ae282850100fa2c7a674c47b0969338620284071b7d332626887a48b0b0f4c27040f18b0a03c2650c7cd1ad9326689a900e99274dac48e4c8d80b214c48558e90990b055c7ce89dd0116148c099877e86431f34190823503322d22638c235004131be1888a1d056e0d44533828301fa0bdc106812b289e2a4207ecc6f01fa048a637c54f01fa018261cc47f07b930ce31280229863144c44d45818b020d1c3d34c1b858e26da60bc52707fe2e3400982d91d9d303e6688b0705b2004a604c4a10683336c048410d868204341be411b857a337425085311ad601647418017017642ac5d3807b0736046a601c2bd05062774081906297cb0af40bf828313ba2f86081808a97af44bc3294bc5824e055220ec2af001e10746c98f808d5f1abc23547dd8a561f72223c44b088e124c94f8a72978714c46be49e195a21382235c51507de13043a184f313c201b42354bbf858e37b20d8c5230d4e31cc0d844658a6611924b7c51d12dd2ece30592c4975705e41454a458a4e2914009862107fe2e325c9c2370f8a0d6c5368b89146603dc88f4b8986b60afc1d04b87806e3e8a5bcc17f0101079e30c81e7091d2dc6162852916f12d9e44385ff11192d667428a2c96af16f4516815300b6137c2b590af0efd2ce62408694966f0f2ca054b3580a639d2596c14b25a12c6e0a983d5139d2bd61658a0a8e331c648284ac581022ae60608fa2956b0afca4e4a83858a5272087c2af021d172e3a285ca8fbb1b7c3ee46fd8e821bf20c5d20503151d76025875c84ab1cb412a448b8e7a122a53ac009176529360258c8c949349449ab4a2b8b8a2d5a50fc74919e922a615194908eaf04f4955469980962cb210dc21b0045076600481d88ca317ec6cf458f9c0e1a6227dc73f1e190c36396830c82f71cfc61940d1a7f64fd2065c73f196500b6703802c818f1c9c900400b818e002a060c0c10015018e065800a80930124005404d809a002a018c0310015001e003806280c3001c0684005800a0182091c00501a10226002808881170014045408d800a0232042ca071fea1dd4042858f0b1a34c40cc8a5b0ca2435c103828519da004c27d84ff00161dac3d8877714ae0e9c09183cb088e110c1d986292041048e25e804b11510216503804b0eea02143288757050a021c015900d21ae1ddc3dd876b024605ec3e287c1097a22a66dd8bc51152213c89e88d09153012c454884516462102454c5fb056a4b120bdca070ed605ec3b5891d143e1dcc4544a1f8eea408a454c04b12361f0c85d4587855e3a720bdd24f0b0e26ba091c0850eae0a14043900d0f7633b43b9876b0056435c5038ff50016194466883f702f60f2c28583b3024616ec2f489af12351d5e1b48a5a8ca305440ba8f7b22e20a12042ca071fea009c014808507f644ec82a8c3902a20612042c029004e281c7fa87750eae02147bd800b02a210040c285010ed61ddc5b1939d0a1635c42f48651135e22a2486c83710ae44f446c48a9918222a44a282fd12191d5e50380150052009c7fa8a6d0a0644a47ae815104ca14f4638932b0eae397a486c90d11d63b7c4a24a07a01e01fc7f2835b06d20d9c1b290f914b634c428189e9225214ac503818528b2002a503c14b21e6496c864876b04ca015434892771be127a61fd85290a0d2796025874e8fff1ffc49741c1828a06fc0e08631002927564bb87ffa58a17ec429475580221d522d9d1c111e1013e33b891d0cee1de402786550835013e0d7862f0ce2013c3b985ae809f06bc2d9862f0ef219c40278c650a16279483389d5128624bc48587ff11a927960d7804f268219dc338916493ab240c48a88f3137b2f5448f404fa35e06bc3bc8671009e0b647718d370ef64acc48f404f809e19dc32a884990d2405448e45b38c5e3b8211fc7a309764bfa0d7c1af0ce219dc7428773134a013c3e9877b109106be33886771d0a1dcc11f89a5009e0b0c4bd924f0ef616cc4de8933035e28ac46c909d11fd16ce2918cef0b661d92424c849123a26f671e91c92485269602586770ee6013c4d289b38ef628aa4d2c6550cee1de420d49898ef6227a4bdc62d1dc108fe3b992730cee013c33886550ef608fc9808dc08f1b1e3445b446188c223824b6cba510d125563e189f09297212c5b988b6929333e44108841053a21ea027c773009d21ae025941e869b15ec44083431165013e3bd8e85009e525c0278e850cee19c443582bd069a260a435c91f16661f4c93888498a4636e42d98cee8e371a944c2441b80961c6a027c04b0cee1de433d8e850cf219c432a924110920d347a885b910d627344e78267097a013c20d878324e625244999333035e1e92488c93317aa243a435d2411306212602582cf057a367497e8783122221ac2ab890b109217dc4a5486ba4e621aa4a5c90b10923a6c45a4911a342239243cc3a910f20e8a3f4c7e91215241e7e0889e920b227c4348eef1239233e6e8938b0fa50326064800a915b496c8df826690d723a4477886b149a239244ec04b2079226615a874e90f30824881481f879a0eca115c619045639d240ec05328f9))) (q (q (ReplayFast.packedGroup 6 0x1274311884b093a185478b869f26ba127430a926708de0d3c4158fc528410d3e34d8919120618541a7850b20621c5e4898ec110d10d3e30a86230bd2244c1a78ec110d240c438b88f30a4623844c3918c8e2f0b3c2bb809309ce13044d1888514da2f94406434f81261ddc44f87c30f760cec1ad835d06be221414e8249069e1bc674488f2869f00ac3dd9127080e02241a7469f922e1a7c48c46bda3ce244a34fc49d0d3e247448f88b70c2a19ae4898d8b1ab119a616a8c8c893b26d448c446f893a2462039c95505860d6c3e185270f7611bc142802900e5127631089b4877b25441bdd1ff25890cc630a871681db2214654891e81a718542dd4005923203b432c891705de24640768659122e212c295882b0a462384002886913561dec1548e6b113d0016291891901da196448b8667122619a43358655123e00143c0804b0a56149c15e8ff50ef6227c198837b122a3d747f0873d2296054c51388b7032e16ec1e7857f0f4a00840698d7286f71dec15e86151ea616ec4c18153260e1bec2548a2903aa021c5eb4331857a246448f869b0d4a371c48a83c30bbe260c8a584071c3903b629183bd000b1e04291852b0a4e154c466891f20461df41bd8005123203b448b86590d3e0cc4425860f16e622dc48282c3093a009c0438e1c893b0b0c0998199093a44d486a802a893b0b0c3be80290b12101c2848f7b22061af46dd849d0aa240e481283231d0d1af6161877d1a661bc430a8c0725ed0cc6811877d113e0596922891e81db148c70240058a46408c099861b02ca149c295837b0efa227c00285e1078603b40bf88e11056212c09e8869275a0aa41818b85122503b6811813302ca0dec3be8c01113d0016291902302660594293852b06f61df444f80051802149c29190230266186c0b2837b0efa4e648f4400586f6408c099861b0d7a3ae458189bb02ca1df444f85530f024eb44e18005024e300461e8f03273203fc84f8331260e03b463c4c01923e012c6a6888486f7408c3be889f0266247c2a9862307e6221470f8779019a07645658da11bfe1de40668f3b0c462b2c0158eb920c20f0c60091b903421544381868306f5387e811877d113e247c09983f3110a0d243a08919086a38163bc902297332e646db849f226a34aa701c625161d21e6192887904c9367630886b1856a1d421a2c3450d621e925e8c26902a6398c133485f8e421c8c39388c311721d3442f47ef8af215f43f7444787ae18b429684468e9b1d343adcc3f065636723a6c74d14461d6602d832d1e791d363ad805910421d6426e85c10b76054413188410e9a1e7c3b588c1227a22bc31487d48eb31d6c02c882100b60f641eb8e7b004222bc3cf81530d1a09942f4828d0eb22f44460475b89be138c28583d907ae39ec45782670f3e09ac146875b02a2230455d88409b3b30fc0a98d9d04d537c61e885c09b3b30fc0a9856b1446136c2e04d9193de2fa41ff8105163d2d6e6f1852900fa2d6c2804d778a5627b43d885029a9b1d0451b42278f42089a484cedf1211344e0b98e3899cb3e947f1935a991f41ec8eb83dd09c1321693992f3176b2ed443d883d1112222c96e92c0976b4c8492c8343176a058a636d273113e36740208f28844f21b4113885a983f205c44f4937926e23e25cac21725c92d4e2608d1294d34dac777434f8f6e0d3a532c6592581206e2ab8a2688db11b440d829d10b521de41d88451d7e2062373cd1f0dce00a4012817d275e50e438ec3ad1b451b9e6c88d1e8d8f239c418886f1c522142021c55700851756a388aa50e5d13b63a1816909da17522a3d2b11232227c3d08f7d0a8e42846bb88648a8f1e846a685468d5f188c53244338f42217c041804086432214219939925a638d463985e90c36148c60686ad25c60c8442788511086211c6478858864310cc442939918e64b4c29186ad0c3630342f4936b0e520c8449685ab172a1e140978b5310dd1ab630d87cd058631b41ad86c7050611bc0c287bb01161b9c7804321910a4e6430d92d30a4617a471a86ad06424cfc43b4321910a4e6430d84331c6a31cc3e682c318da4b4c28585230d5a24d446d890107de30343c086af06a20d641908c8504d239e40af89dd1806022c96846af920224d416184a9145211bc0c2812700ce333c73f80cf183d1ab62f48915119a1ab48ed933f10c91ab63568e8c8c130f9453445ef801e1aba219d36b086617bc2af887b2352024c16a898b19c917be219888701264dac43e85ef05b60b7416a887b107a33943048e708bdf10cc43e8887111616749b58fa1111217bc6f8887b0e3a1f0444986ad130a220471d80911316216a6f8c7cd1f8a351c4498c8f110110ce298936b059235ac9698fa10eca46a43e08c0d0bd218d400b8c8d1be2380c6fb88bb117a23143568985086622ca701c53105921d942f491d110da261421988649bef4dac4c54df1915e262c4304def898215f403684f089d70b4427544c98992388205dc5990b6a02ea6f4c5ed1225377e1fb8fd29bbb0aec740405d8c6a0a9471d805c97871f346b58bc30c6a02426ebc52317d537565f58a4a96fb013405d422d8a5200441168b7d022a36d4697802a9ba7142c3a84dcd8efa227a6dfc53114b1327e39f8c9e9b770a042f34dab8c3e05e42f24d9380c60bda6c7d3ed285535f65729011057e) (ReplayFast.packedGroup 6 0x211c71488268483247c3bd889f24ca0b0c51b8cd12391017e051805f0fa6360202fc05f0146012c48f82411bea0d343be832d0d1a10cc438886510ce13ec437468d921e250447f84fb127510ce219868d1966242a346c8b70d1a239c27d88de8d1b0c1c8b38908886723744598ed311e10cb639f865f01060cb447f434d923e37d444f8f7d123210cc5e4873f065b21948b388f884831de402f80a30096247c3bd889f1efa2464219833f04822f3c020881b10cd090639f88651152211a02fc2410026028c316891f12a20cb46fa834d02661df421a805e869b247c1968df50c5a028c4a8824100260d3421a927311562ed484b87a4886b18b4681434d814618b44a88c57123e0cb46fa843504bf1e941a6825e886b0cb448f80a30c5a254463a432d8c5a028c4a882410026247c1968b070ef2262462b8d3718b10db61ea844a865b1dec05181330096247c44f92fd16660cb48118a26865b21ec6ec8bf68483483405188cf0146058c7ff804b0ef631b2051c7710145086647488e71aa22daa0c3c0cb11e5028e0258187113e1db40518013123e28dc39e873f11e62c1c48a40a3923e28dc7ff862d24a2315c0518b2e830f1dbc31687710eda247c34690bf065a061c5a885bd04ca0b3c599878f0ebe149c21a41878c5a1a3485f801d241a004c0a58187228619cc10c8a85057a10647ae852720c5086631687710eda483400982190fd2247a10cc52707ee2e320c3c7710c5a1a343b6814b03b642fc196920d237e4c4c743824106da2ccc48f8435002618b42938b8d160e0fec0c38571043200ac55cd05115711fa659984358fd2315c21a498188f6110a445cfb313b5220e16783591116418c441488b859e0a1c7ae8fb3024e14b45a8838514a9220e04591f08ebb189c39ac69114591a8e3bc8d368d4301645e8409b81362b422d5c6791d0a27342d4d1bf26251276711803517da0b7a20dc10520f637aa206c52317da37521ddc52321ca14140828c8e869f057c5ba43098c2a10720b1c91f069e131c18483bb069e131c184891f021a3ffc299862d265a058c441887b02661df471180a3113e315c5e44163923e1d0448c834f098e012c184810d1ffe14cc3169209190a336c71180a302c610343be889f179210ca206c659116a459c3ae43bb809614cc20992e1121e1d04099877d19b63f3498441639116058c5fb434f84962382184c4c70096246448b8c7b1239028e1ff8d0326f2028c9c889e8827704ec48a424b93d6092c99687d2849727ac61587d305b2004c223406d8c5a0f5c50c80af1dad01a60368069130104663e482cf064a0e841d480f907120462086c10d081a23ca086c10d08360c2424e891926ba1dd479a88b7122e2e1443493b9009605668118b1c821b106c184849d069e04349ae88b710961ddc3e18a3520ce227c6b18dd110d211b44708ebf105504de1619085270e0fe489a90d505060a145bc802a821b212c20d891906121274111815926ba043466d8869110a40ac5eb410d88361e0424e83090e6a0c2c933837702b225249ae87751232088c48b8885120620ac48990490d461a843a384c10b3a1ca457f855b0e3e04342d485ab049a092c4bf813707752bfe48c887708351cd69ae87750836012c811877706ee42ea0acc37708361e04184849d1bea0d3c0ac87750fa6358c3af92070efa14cc65c41599bea247c20d8377061212741a7869b02b20d941b3836900560c7c85a827b19ba1b1e0258fc282b31274184869b069e106c3c087770bbe17848208ae107f205fc0408a2902b20c2c83a41598836012c81181588cd73d0c880441b98022472185c52d0e690c2620688f326ba1dac48e89190d8e4d743ba834f0ed622dc18489170cb22e1443482d50f36106a184c6c7116e4d743b5891d26ba1dd4481866b12322bfc34d849d119a245c442882b0d461a8428a8747189237bc1f287eb1ae2244c5a1900706160c242ac87e295ff10349ae877511e61304481466ba6ba1dac335804b26ba1dd448c84bd123a21de58e89168cd72334363869b069e12749ae876b0e2e1abc2068919123a23cc45b882b1096145420e866a8e2f0b243cd46c7881a0d3c363935d0f863d0477a46c7893a37d43638f35123d1b1e1a7849d093610346fa869b0d8e35c42f083e502be1c5c14682c3059e21dc3ba88f3110a20ac46689030982312243bc8391202224c62b8faf1c011c5e1a78ef526b91b1e1a786c726ba28d443446c784a22bb434f8918881b0d3c61e8c8d093a30f45ef82db069e305c57f82d9059e0a3448c8df5081a1dac3bb9371113e21dc38b86c697bf12741a7869b14be0d3c50c8c3d1de62bfc6fa8ef517bd2ab616d8aac95ff0d3c61e8aff191b36e43e1935c95ff1a6c1a7849d187a17846fa927b059e2bfa61ecc01123a12741a78c3d191a3e0c3e9877714321dd425e804b217532361a78c3d14321d942939420987b4d746008c8d1232245c3ba84bd0eee30f444f4c8d869e36e49ae8c8d0f62271a646d35d093a0d3c34d8777113e17840af828d00ce09fc45b8271910a0cf41248270987b22dc3c4891c98031dac9ae417d82fa3e225ebcd2d1ab12e168b38916946b0b3c77a49518fa6481a482c3e5193d203654f889e8d3f212c48b89131c7e21a21a7d35d0ed60d3a237ca3510f20d640cc434f869e1dd49ae434f922e)) (q (ReplayFast.packedGroup 6 0xd742c68529069600cc16683a3073e1f1411484b70042015405c826d09fe1104573925b079602a2573cfb102ad0f86294834b059a1404a3394410a060fec7c4802b24b62b9c1f084b70896026413347098bd227941a5804b037a4b12182c3050041128e0259416813f128c0544023813e1d244f2834b009614a40de8033059a354428083ff07ee505c054802324b502a62cc8f890171027e3a489e50696012c0de8033059a02a4a0c809f07fe0fdc69189e507fe045c1a5804b037a00cc1668709139a00841368153282d1c2608a89e507f600ac11783ff0e92506408b834b037a00cc16684b304ce012c1cd87090d22505a04fd4190a5235ec2598449013e14126bdc2cd139a099c29480970a0902a64f28d5101520ef6294850081530b340de89e5090e02a46a8852907fe0fdc1de90f31f12140a6a8c8850aee1df43ba90d1123d02a63a4834b009614a401982cd0152025c6f180231d6e19941fb8d238b32128e92d9416890f1dbc19289e50a520d2c166876b09461f2c2438267139e1a1c259879f08fe348c79987f11e3a34ce083901e9a4714a408a80a9012e110c28183fb0b2d128e691832513ca14a401982cd0e922b8c13280a9012e354401483fb13d23dc469784950946110c2db8d329aa3348c1668ae3012e0c941328115006627941a5876b009614a40de85970a0e0ffc1fb8d510b31348e01989e506961dac192804b0a5206f4166877104ce09946918d7b004a407c8818107073d35ee2948597288214042cc83ff1aa3052ca0b4d23805236246914d4f8e922de65bc92c49a67179c31e49e5837a16144f24d038e92512a65cc59904cd081610290189953461447d458580b214bc7d385851399329655b891293cb1d244a789e49463012c5188847156623ea518c04b14624b14422860d11d106f60de8c8f8066212a646c7cb1ca6184c5018da50d69321661b8c839376442263dc3ff173a185c36485e3225a4ce263ac62507fe14a46754c6d8c42305e9c58c1698b30b041ad8d2a959f0b145674c49859627e431581510646271261ec6831949297e318906e91fb373c0a78c3e892f185c1ff8a5f0882125c47e4af38c3a2bca600c87f0a1e22025efc13b10d103260648fa297af05e47c94ba1a616232428c88dc96f317a42dd895296eb18dc7b24b659c6e124c3834b5b9dde227a5a0c5bf075a270a57fcd3122452b363338912952322dc639891894170ffc5ad4a058e461d3a4d9c75b09c60f6473d826a931f08dc4c749698c6225a24c7c2d720b126061e48cef097924ee15c8a0a92230544487c3252459242e02592c49213005c298866901221f2452b40fb8a6236dc5d080fb278923c62bb8db691cf0af47a948df87a210ca467c3c909b922ae8db815491534dac3c1488b8caa1e12239c67108e635ea441c741212111ce35b87790ca611cc8368d5c907b1c8493748279a4a4b1240dc2cb15211fa616e80591d023da44b584e10a962d023ecc62f2131056e16c87cd046e18d45028c250392049c0ad451f8a3e367239dc62b1ec91a8e1ad8ae70f761afc715469d87b21ad234ad3910d391a3616c8c968cbf0944236883d052620622d9c61f1ec916ae7f28ee91a5516a62968c82897b0f247d284e088fb2fa44f78105011111962908c910a861384677801325a200841fb8980886b16ec4ce869488671d6c7f444258f3e3cfc02d8a22869b435489c8284865b01342704279a4ca370212fc1f30fb106be0d784bd0146017c025891d204e1dec4898241a00e245a0d7c0a30fa6247c09986211bb625440d787791be9086612f87a2835f09e448f40a380be028c3108d21059e1f24232811902c70c9443c8265033204de01291028147017c33982cf17161d942858533014604cc0b38b45026e220c254888b145104de69b8b8f13461ff2051c2cf1716028c02f82cf0eca14cc28586731716012c48f81630d36177c2f0842508563ecc09b843b0ef2315c01b8d37097a1dec3d3889f23460d245b2888082c71a8c0d740a3923e37d402f8673059e028c9c58a130026058c3be889f043215dc4c8888517ca34cc89989db226a0e1481c89dd07fa09947ce873b0aea154210cc91f014637d40d7c91f0f461ea462b833b1a65058e48f805f24ce012c25e87830d19028e099804b24ce2e3c25e87831222250202fc91f00be06bc10c82cf19a2058c120805f04320b3c6688163014606bc48f8df5065a34dc9c941638432017c1678cd1014606bc0b1891f1bea04cc3be889f065a315c1a688851096269c415434d931e2202196c62d059e3d4c0a9832d293604dc23e86948433028c0d781630026012c48f821902661df421a889f146e3df448c873f10ca458447c4219814606bc0b18013123e0d3421a8d3704320f7c6a780a3035e058c009834d086a247c3468df507be032c32f88f90cb216ca1efcdf515990d3602f81af123e090466882c311c221a40258903097e04ea120cd3718a906be120805f035e028c316804b13660f7c3bd8f7c8483017c12081af8c5a0b3c92d834d035e16f42dd815307aa0f2c4e685a900410d3631682cf24b6388c1a68cfb07f210942d5949a869b18b41678f5302a6388c196949b026e10ac94f86c51ae10cb631682cf24b60f541e589cd004246fc743424180be18b4025891f04824e2c1ef877b113e28dc39f8d5110ca) (ReplayFast.packedGroup 6 0x117c02580911b3a012c22f809102fa3af469d417d8096117c04882a50e1605f43b687710ed60434217417d8e1605f4721841b0eee1cb4793417d8096148c2268d6913da1f4c3d78aff1aee05f45e9441ba4da1ddc97e42a588be012c00c82a51c76024469d42a58032012c20d82a51a75106e00c849d1be90eee02585230a0a0eec20d8500893b117c00c8e5f0096148c313849d0a921cd4568806712921c4438584a31109117e025852308be39dc3c98627150a34ea3c9ce7708be39e402582c31432148c63288cd1a761e4c48c4e799cee012c291845f18ca02bc3858e79057a295c71287d30ee61ec487283e51d06214c4288b9f109d3a0e02585231cf22a1422f88cd1cff04fc48c4e799a7639de3b5891f0ee2227c00c876d021a012c29189f3238622da22fc04b0a461c2c6fa80190eda1dc43b589f3021a117a738c50313ba28a42828107207d39ae8a58f5c95372a6c5684c0b8c5a302a734c47f1c820eea72fc7cd009638d46eb840d1b724ac41ec83d12369393638680af1c991526025870f25620b7c43486271856286439685489cb3248439489329c9b04347514e43923e1c2c113872d24d926864d08e3f8a620b543504731824a2484398886c9527165c549406d814a0064223806d002523f6318856b144623f2715c58d20b938a601486bf23bd2b5600f8ad4924721bc39889229c3f0b448ab4e05a5a2137a6ffce8b116d37d659e891c9817302c0254def821a15dc6ea4de3805200949d74dd58e161e8c48f448790e21cc42434dcf909a1cc441d485b910e1cc442d4c4b809627341ec85bf04c6138a3acc52515fd18061f28c4a815f1d3448d804b0eb202bc300891f014a370600c870b07bf1db43b783de8f3704343d14427905623cc442806f084d18063b58758815f1d642f48019015e27dc0b2c76d021a1dc444f876b02c902be0258759003218040578013088e1e6c6d9c0190eda043438587710ed646b2647cbc9123d1e6e6478840815f012c3ac85e9003218043cd8cfd009614c400c83d7088e02bc2704da5821a1e92036c06d088d18063008d9d92261cc44344d5180b24ab211aca510f3e30fc11a845a8c031d646a8804b0032244c6ce852d119a180448c4d9d8bd200644fd8d7ba09224623acc91d0eb22cf26b4c4051add1ad602c922887b74dd435a83db09691d663ac8d518e9a246a2e1c3d90b851d663ac92411a7738f448e4d078e22341a697cfdb05b230ac00a8cb117e6485c9a64d239192183c47d4c7193ce21a23acc759123a348c025872d0a5a31c261ecc3d119917f646485fd11ed348e025852d19f9323e457860f117d1d663ac8c8f19fb2334425860f1231323e48e87590e5a31c64348035119a212c61ec5fd12291cd60258cef0e691d662f48758981714b43ac4bf382a23d34169911d17952f4602c82bb0a4a2f425a5c62b220d1eae3d5922e957705c4726497f9e72138a3a6c7210e9a24723acd06f00951d36393844d009612e43a683d710d210b6352842c8e9b12e4571804b089a1a9421683d91cf625fc1e88abb0e9a1f2c572875911991d360258ae309721d342268abb16963e2c4668add10952d2e02586a50ed61d2421683d91cf61f544bf4ae38e4e21a255dc4b90e4e21a4285804b0eb63da467e432f89c60cbc2e0497f80961d6c4bf47598eb20a345718aba965b2b2c4dd904100552aee55d88528d4b012c3ad86a495c7012c3ad87590d4a0a34165842d0ea60f5ca24497f8d4a1e7a3acc04b064a2b8c59682648df3182c43046a594461d64025464b8012055a25cc7231225121629784e4885b012c3ad84e300b628b42e081530296098c01092d10f3e12146b786f9085a124c25c44698b72138a0f0c4810b7248ba06bc5f301ae1a9439e84890f45035e39e8b6b0be62d2c6b480f312fe1c843528bf30c961e143c180d703c211a43f24b4b8d4a1b740fd8b4a97c31a6ca26931e977b054415c8c3d1ead170e34185c296f325843a74ae78286206a28bc82d0a2e23d2554d0b9135d279686f8a3892171f145de4867958a438242acd3b10aa45f444747e7829639a22e5c72d0b951ed670788b68e132aa445944ff8a6220aa251d09504ed078e125805e82d721942608866808705a4007829d033606740b581e30085125e2cd8c0a890f249400c892884f309e444f43e1909e213420a8852877b196412c829110a10d2e9ea8db3109906f61438be10505022e4ee84a906d2022a04fcf5926b1008e4f2834b037a242c01189cd006606f44f2834b013e3cb44f28529006606f41a58023139a027c1ea8497191e09b630682298bf624ba04fc04b013e45fc962409f995a128a04cc7c50fcd008e16682650132007c4f2834b009606f401982cd0e92008c0ab8a0b07aa32e41fb83b31e5a11dc5bc402393ca0d2c01181bd0066052c093809f094614a41ff850524ba179c03e87b50b2d02a608a807d0171027e0a589e50696012c29481bd006614041ff94168133027c4f285290a0a08a44f280230e1202a4294807d0b2e34bc04c90868453027c1de89e4813f279401187090152121c1a5804b0a5206f401982cd0e920ffc1fb83fb0452027c08b80210a06025c7c4814704d9027e166809e84530b342cb84ff022a041c05c83a3073e015463887ce81530b341f08d3106ba02a408b802104521ec41d040a99a62)))) (q (q (ReplayFast.packedGroup 6 0x25742858c3f0042247423d8ff70bd2112a275c05701ca32d2256c74919e6253c4ae850b095a212c00882d1006613ac59544ad8e92253c679895d031a12b43a48cf3129e016428584e10e9233cc4ae8023031a25844a7856187ae32922a4c01105a213ae2b084ea88930ff425884488a8b17b456444f185562b22256c50b1ed239bc35080591d024c3466f84e101d6051c1e9802082eb004416281c7005605d40e2802107a6112c23d84dc80f701ec3aa41c780220b14256802120060f240e281710b6a2df20e2c1c503da071a256c3d3095a112a25dc61d0d722bcc87f437f800a0dfa217cf45085e3042251c5231e8a33bc2b942078ee622a20ecc2cf19a21f343e4862f02a24d3c00a921703921c4c1188bcb1cea163c59c40b183b205448b18207002a02c47eb449d8ee62e12243cfff0a56319400b80fb0fb90c2e3b9810c84e71d0412d87a502be1a6c830425b8e8209ca06ec627061600d46cb881508761dfc06e844d02fe134c59691551e05037601a8d97102a05540f981ed01ba0d8c6c940dd8c4e03745968c42840f054431782d3038a072410381f11e422d4412d4473821a2642237c029004a02aa22fc0e90f5908ee3938e0110de02bc386823b19a90e76379839c889b1d9c2de443b8c2611ca216cc6107b22b9220cc29d18390f7e0ea86530bb23b9a1ddcfe309c50ec66fd8be913de187435d8dbc873b1a04646417d8c5245ea057c74d12360e740be80af009625ec3b6838f116d0e766d9817c871f00643c0804b0a5a27cc3e48edd1ac24b2c42d848712461cc46e7417d809602bc4bd8df4815f05f448f876b015e34ea11fc62718e108f635c87c115be41046af90fe82cb0b6477140af82fa247c3b5823f02ca02bc47942198f82464a057c23d02fa247c3b580af0f820eec90340af82fa247c3b9876b015e043448e8219116e245c4258f8d123108660be891f0ee6043446680af0432427448a421982ca012c10c8531047a2f9415e817d123e113451a8a6d1ff60e7430a85db139a207c8f8423d919a0e3c11e817d123e1dac6fa817d123e28d43b980af0e1a3f7430a810d130a24521c7c17d123e08f451a87730ed60594440838f108e3f7430a8e4d11ed08f60b288f3043205f448f8777009614c41cb421982fa247c3bb889f0ed605948188219047e37d41808919047a220445988ff19b2211a11ec17d123e1dac3bb804b043208f4818839684e337fc442423fa48237d210cc17d123e1dac15e82190fb237d210cc2bd02fa247c52b87b3050a019c54290310ed6059402580170cd237d430a88cd11e61c3c41589150a2a3be20bec1650e161e840be8271047e35b41ef823f043218546fa421982fa08fc1f982711ada0af43d0816500961c5c542920717ca08643e98d27073a0e1414280671e1e0ec421d8a2d1e72312a1d8c50b089a012c387870b09ae312c20d84f1071d0e765f283f31ada0af4226804b262648b426c92d10766300c20181811c3a44d4015910301ee0e7a11fc2710f420594385839d076200643b787710ce634dc11f43b182fa09c41ce920700961c5c15e87a102ca37d492d83b1248210647ae87d320c64d6469387ab04ce28b42418c4a876305f413882bd073a05940258df524b61c5c3d0844d27322d2c3ae801d00b63d741338f5500ce3c3c075889f0762106e2bb85511a6d0ec638587f9150a142c387870b09e10e761ce83b10777189c6fa43b18f420ec43bc877d1bde033a1d8c39d02ca02bc1d88dc70f42059469b8dd487631c341c78c211cb21c6c1d8439d84e205f402583bb073a24221ddc1650f421dbc69b8771113e00640be82710e1612ec0dbc019057a243c3e48119036e11ba138cd3b04331e840b28dc082fb0594025870b02fa09c400c876d0ede043410c82a58f923592138c17d009634ec11ec5310fd202420bec16511e61c2c442827102fa00643b68771047a043444f88cb0692414a0bec17d110909c6442876f02fb05f448e423d8e1600643b6876f0ee2043444f8349047a414c414423d9a0e1dc444f8349047a274c434423d80321dbc11e87c902320b3c3778673036e058a11ec5150e1e3a4c45a417d82ca05f469d8729122620ac47988b7248201bc67c8bd882fb059469d870f059e2cf4920882b119a23cc73e89150c2a496c300872e82cb05f469d845f054a05920bec17d08be012c291844d047a09c43b687710ed61d6c352842d18222d5c30a842e84e30eec22f804b0a46106c48f8777206209f422f817d0776012c291841b123e40c44a48777113e08f4388870b13da1ebc3d88bd3138e057c0338277129209c443d441b88be22141dd884b0f4208f40be82a508be012c291841b093a1f4c4f68db9094633bc26e84e104c2170424185730efa151406744a38096148c71785b715a22a6c83d8c110722316a24ec04b0fa6285a217c5eb15a1106e11e82a500960b3c712841b113e1dec7268914883737144c8423d8096148c11e8edd1be908f6217891f0096106c50b845f054a1c2c3e9876d0ee2043411e441b883610be3b58df4883737d422f82a5059e247c3b6810d0ee21c2c11e43bb82fa0a9422f804b0a4602bc386870b014a106c9208f4d077639641f2842f0ee604342e6442f8096148c20d8f4d248202941528d208837012c0528d3a82fb012c291817d014a3f6c3f492b082fb) (q (ReplayFast.packedGroup 6 0x16f2120c19502ba34dc3e088b70482469c48c4241848204bc0238915032a057469b87c10cc22462120c2d3032a057469b87c112323e1c33390ce808f05740ca8d370f82011c0f88241122507c60a881f084830654481836b0a8234dc3b9824086d7011c0ae81951a6e1dcc48b87c1021a1e041cc815106d50e66023815d032a34dc3b989170f8204343c081f106d7244c933859d0c9107c631189fb03e216fc5f9843d0161011e0ae81951a6e1dcc3e088b712322e14434403f807e011c4cc419582ba22dc3c087750fa6247c3be889f032a221462b836b0c6a0f0411e88691f8e49140af869b1cb644141cc8916878305743c087750fa60dac31a819518ae247c0998fcf084e0dac0ae87810eea1f4c31a81331f9e065462b877d113e22dc9dc8015269a1de43ba891f122e0e645e4436b8efa227c0ca88850eea315c45b815d0f021f4c425836b047a11aa0cac19510150dae8ce8868832b22dc3ba891f0efa227c19f92e7032a1dd448f877d113e05743c087d31ada21a4147c72d247201020cac19507e604ca0cac15d0f021dd43e988b7123e1df444f833f0ef218d47e790e3002a1dd448f891725ce0b1c31a8b0f0dd61aba0aec15d122e1dcc69b8dcd02ba245c2b58559032a1dcc48f920710d21cb47b183ea832b22dc2b5815d122e1dcc48f8d370ab2221462b836b10963094434828f032a04cc74f842686d715ac0ae89170ee6315c44288b7123e156414b846b032b396c0af8ff882bb15ac2ac88b70aee0f04425815d110a065469b8777113e0dac3b085d90f76307c48a823d0bc20b7c1098dd115f9176644288b71a6e212c35c846b902e24520cac15d110a15ac45b8775123e0d0c0ca886925ce08f601a8b3d15a506560ae8885116e1dd448f8343078215ac2ac82510bd6401448a87611b7e0b7a0aec3c10ab2481c434872d0bb215649038d370eee489444f8601078235ac0ae856b0e5a30143af852d119a212c6b5882b001e23cc4818d37240e05743b086d7116e04bc09c89130b8608f419d917304f60de435f821d032a41842358914847b2334479884b0aee1eec11e869b122a30f45bf46018ab2481c1e0804b0bd634dc8118777248d17ae02585d98eea1df448f889f07d748e451b43c18ad63d8c45b83eb0eea247c2ec889f067e15ac32385590f02315c2f581331aae27b47c192bb0a6e1e9434d946908560f022f5c3eb0eea315c45b891f0bb2227c19f856b0c8e156496587610f4a401434d8399122a394ca348d5f078117663be83eb9a6e35642b58f630ab20bac3b082dd07d515ae2ec8647021a15ac44f85eb116e1b6c057c70d015e19222f5c9190cb2176648b85b18ef21dcc69b458f8efa033a2acc5590ad71df43bb8d368ab322dc2bb889f0ab234dc067861b0c2a158648c855b9b16244a2acc8b7113e156c2ac89148ab717a430d86230c2a2464425891304460c2c804455991e622dc3c08559123215846fa8c0b119a2f1c2ad4561916e156448c88b72102156e3b989168ab30bf43b98627122e2d0c48944f184fa0b741cb4387870e44aa262cc130586419c7b086ad05060a1436884c4870f0d741af802b0c362b7c8598ca1273a0e1c53044eb846e187c5b285de895b0d7c7cf432d917e0a6c4464327859a4faa129c8cd27fe2452112d05704a5077e2008c66829f015c0a741d397d20ffc2c58b1e8283074c0a0818d22fe12b4278886883a71d244a781d303be07f448e86550aa612b443487270f0507f62b58a5083bf1d24256886902820aac4a7895d232a32920e9c1d30e9233cc4a78057028212b4434895d238a258c48941d38e9212b443481410556253c4ae850b0ac213920e4c6971229053e16b90168283142c3a4894f1096053c0a084dc838f0b142da828682831d24679894f028225741e9802100ae142c425814f09bd0506285895d0e92253c425814f05da33cc00884ad10d2071c48e84df09ba0ed41e4804d028207243bc877b0ee6074c48f8d37025a05c487641c983be244c425874926d607f471c8c330392240a0fec17303f742c448a41c9922e212c393800d0bd218dc3128919122a26d46149227215207ec1128783100215642ad87e4838f1dbc4798903038e22dc3b58771123e430444f41c791e6240c0a7801b153a0c9c48c876d122e071c3df84fb123d071e3a4894f0eda245c285879f1446137489b8912829f23cc3a4894f19e6053c16b82c5110a071c2b289030982257447e8913095a21a41218727001a356a0e3c8b70aa612b44348ba51239053e2a9874919e6257400884ad10d21c9c4a7850b09d6053c61f8021123a0f4c23d844b0c6218dc4898ba91231053e0a7850b12ba1d244a78cf309d612b44348231039224641968915038e18c4619891315aa07f4a07888483fb0c9c4798903123208c44de87bf1711071e00881fd0052071c286432d8462007c008800d0c4a380c0e28e11110a057c26d8243052a1ba20e4c14f0e9233cc4ae80110a1618dc0e4844900e907260a7895d0e9233cc31b928d122600440e4812f131e057c4a784ad10d21c9c00689150b3617b463e8915122616c4730414f8a1625743a4894f19e613ac00884ad10d21c9c45b82a71d22136c2c785d90c6e0724730814f0282244c19683f90a8a24522ecc01f214638420e4c637046607222c7c749095a21a445b82a7129e) (ReplayFast.packedGroup 6 0x244a01fc03f0aae04fc5fd8912827f04fc3d084bf0e5605ec3178615122a1cf42138a37113e3bb43bd8bde82f7131c55685d711e6109c48a80cb0d3635c41f2817a827f155c25f872b098e11844d6403f8aae1cac3c18667122619543c382f9097e233401f882b02ca034c1da9313006e200a01fc2cf0aae1cac3c1866712261954684878705f2131c09f803f0a56109c48a861501a62a94a418cb9079e273a01fc8cd0eca388c01f8427122904fe42582cf119a142c2eb813f0ec900fe26381331206408c25f872b099e24542fa862f10961cf436b8dc50b4a382c26381331206408c25f872b099a18bc42583b7077e00fc09f8868884f2f544794197a65a233416d84c70eea1f0c7338f830bae2d144798003164224520b2c4c70266240c2ab8197123e059421e8427086910f63e1862d1b0228d472b4197922a131c36b87a11b8a1cf4021805f0c5a065c1bfc0030f45010e46684c70266240c2308042832f139c263813312064d3c0b2868d123e142c0218af8800b233426384610f021b5c002884b087a18bc1638c1b123e260c09980431205001646684c708c220ac36b818d032e1854002841d116d001630a82c320ce0014711419786fe22dc2638133120623342308043123e065c21a437f898e04cc0c687810dae0ddc0d98869032e0dfa213c4c70eea408c3e19031084e14da21ac4c708c210d221ec775098e408c4668bfb12261b5c5e6891b02ca22dc05881b310d110d63ba8903097e131c811804b1359065e3ba902300960af40428ffb1fce2a9a021c4bf0aae2fec48989150bea20ac263804b0dae1e846e28bd511e6065c26789ab059e07644258043027e22140028764832f32c44258d81119a351c41584c708c2155c25f804b0086133c44289ab14ae065c90344279a8e0b3c3b086d714aa065c7c187730dae04342638133120618b42f484c700961b5c3c18b1d122a4b7441888d30086214220ad2070ba90fae490884f1a8624ba1f3cc6d0fa6376a1e0c77d078206bc2a343c18ef200ba1dcc5230f9a1034734875e8737300c8f8420f8c46083a123c2c30a4639c40438199048e14041cd83571b7644d43628f188737148c04382470a02525c1618a1913e24354a37802b2296345c1e6922f139a00840f68b3e848f449487084a8839b0b6431181cd048d0e665298db4872b127c143810714b50e4e3be880c870f0b0c70b81e719ba017a0f1c6c30d1a078a147c20d28c509062cd8ea280e701cc3b9835b0f861312110c1270309087e83387c10d722b7c8208afd032b100c1ca41938f82186c35c93c9159617846168e3703522bf20aec7c10d7229643dd84f915bd056672383a282630024201918081e7258451840cd8d06492a01cc021139a03a413340038f0215dc02385b10006033401c80f31a6e04cc3be8615180e04c443482cf1426496c3b2924100be14dc0ae80d30b7e10d498a84830aa240940ac9025270a3f7c70e80251ee2429a0aec1330c2a0b3c3b2853724b6284c3be815d0aea2c1423f83ad139a00848ec8cfa82bb14dc92d85511ea6054c4e7801d079e40940acc03119720e6c1c94131800603cc69b877d113e04cc2d880cd123e246448b8555110a0fcc079891f1a6e1df4147889e81e7033448c8003009616c40798916807316c448b80cd1232000c0258039123e03ce3ba8158819b000c02585b1008e1e0406687a11a6e04cc3be8ad3113e21a4181936f0f9a385c658907e819b011c001891f0eea1ddc811889f019a3f745d18868819b000c48f87750b62408c02588a8800716c448b80470aee03cc16780030f9a38d46128ca11fba35944258aeb122a0c843a281691b3e247c3bb889f049230a434d87bb06761064415400381e616c402387810aee000c69b891f0072092c3be82cf019a1d9492d8d2f12d6525c516813125a2135c26c899d18f2321c2a88f0f242a009c0128e1d081e060c8534131859e4c4c1348f3908d1033630a858e807316c406640038b62245c48c865901e6011c3ba9031146a3f14481850b0a5a17a40ca8f350c2a212c489815d11e6088410f857d0af220ac46687ef0fd6003c2ce8b6f07ce0ee409881930fc601a40018039012906562d8903a81e721a40798d370eee227c2d88a6910d2011c2bb80f31a6e1f0c3bb889f048a3f142d8891702ca27ac4258195070e385c48a91af110a197c2d18169183a0cec3dd869b09da17f42e7419581e634dc4348777113e0c0c39685b1162d03ce43485b1122e011c0798c73123219643be8b5a81e71dd40798dcc819b033448940f3923e21a439683ea819b1e8469b8dcd2472246420a89150f4234dc066884b0c06245c2ce810d0cce011c3c092d51c6611cc16788851bfa0cec0798489095228a43f0817f100a47c40ca81af11c22fe44664195875624642448047059e1e8469b853f19ba2334253844f0c91057636b830b0db9011e0ca8d370ee6011a057c43f09c9011e0ae81951a6e1f0448c8047109622dc08689170cb202bc62e8912815f245c0ae81951a6e1f040868047109622dc32c80af0aa6408c5b98dad19f902be48b865902ba065469b87c1021a02bc43b4047832a057469b87c1008e245412089130c5e23cc48c839910d20b4c0a89163009e142c48b8bc7119a09a46158037204621aa1ccc8b702ba065469b87c106d7127448c404f809e))) (q (q (ReplayFast.packedGroup 6 0x2732002c72b098e1e04002802d123200bc316803510d200f402f9209105626ac01f888504860a4c71088b703c60594607850b00e2365201fc02f000a00b4263803d00be48243c08919268200fc3e9403d8ee6245c01689190cb200bc3ba84c7204600d4434803d032e1e3201ec775098e408c01a8869005e001421e878c806b0014017802d241a00d4442806b00260104583803d11e50106035884b005a0014017862d008228d445b8035241a20ac48c8915212a17dc058804f025e161a058c885122a1d1448c884b0bee454a035c005005e00d4442920d22c6149c01e8af6808300bc002862d005a131c3c081af2456054416989f90fa632bc4e64035805e0014906862d005a24642638781006a06bc4a8803f83ce059201ac005005e18b43ba8a350162240a017c913098e00bc0998034807b20ac0018e96805f244c263802f006b408c0168bfb123100be01680050f021dd41f3802d0f021dd448f84c707820012016c005098e00bc016865d026500b6002802f0c66439c0168b8b057a21a41df88b6805b221401e8249113e0014319802f171600d443482d30a4e2ffc263802d122a00fc3bd8f94807f221401e8249113e1e0426380050c6600bc2938bff006a21a401681330ada2e2c169891f21ce22dc1a1874125f63cb47aa8021007e2694664403fa3ea2e2c2dd85bd0796052c130800b1572047201ec4c7000a18cc017852717fe00d4434802d17160b4c425891523ea20ac48f90e7116e22141a18418806b0014319802f0a4e2ffc48f90e7116e22141a182511c42096c4d592630dfa4252017c035123e1f04263802f0266240c00188f3000a18cc94e876110564b2415e8b2510d100d6263802f0266408c00280350abe46a445b82d512d900d63d0802f122a00f426184c70266408c00286330e5600d445b8a27131100f6479802f122a1d0c1bf403593ce395a017c8f3000a00bc48180350a22336c2af817b10d100d6263802f2046001401a803d123e1f0452c8dd115be10ac25d932b1cad00f601a88b7005e131c3d0802d077e21a201ac02f12060014319855f13ce26ac76d402f898e01c400188f3000a1dd43be891f113e1cfc6c3855f236218cc2af882b13464e644424005806a00f43e680051a8e00fc48f803d098e00bc46685d711e6000c020873f0c363db46c6403f8ee600ba01ec02f123200f4481803f082d00f63bc802f806a001416d802f007a01163e68dca807b00f44798005006a00bc0cb891f0e7e010e001891716d62462020c44f122900be01e8917122616749b584c7130e175c466872b008200bc821884a8083131c395902316d900f60028035007a1f346a3403da68a0014295803505b6131c7118765032e04cc313891f120600fc48c40058086240c3bc8041268a131c02189030efa227c02087750266246401a803d10d20b3c7118537000a1de407640438082246401e8869006a1cac26384bf007e247c8188a350eee14dc44f8773122e508430a8005122a4c3c4424041806a00f443482cf098e3f740f481331206408c25f8a4c807b20ac01a80410086240c3be889f06062fbc4428e170079010e4158045098e118476d404184a210d448c8251105600d4466872b123e00fc02189030efa227c09e806b110a0fcc425804104ba1cfc489800511e501ae1498ec5069201ac3a08e33148100f600a882b119a056c0d14035898e22dc01a8869007a00d416e8919098e06740b081b303360eda0d9c4c7006a21a416e8919033a05843e088b7060e233422789150c3635241d788691096221412183f082c31f040c9852b0ed21f740b0419d898e1e0448f81b30a5606744428bbf0fb9067601a886926ce22da0cdc03505ba246443488b70336067448f81b3090e22141a18272836700d443488b711e6000c39f8393077d06763e081930f29066e01a8869116e131c01ec03d0efa06ca01ec4c70ead00d645b88cd098e1e04213803d006a07c430a891910960c2448187750fa62ac420a882b14c62d0201ec427098e04cc4818309123200f410c932b02c31ddc13e403d884e131c09989030612246431388b7123e11a40b082bd098e04cc481846b08c220ac48a873d154a22dc466857f0b0249044258f5d00ce3114007803d055e0af448a818d187a239c735812f075636bc0cd41619232189c48a873d08d200542638461105604cc48188cd110a4d3484a8299109630f4007819d155605842458581043a09341f486b288d723cc29b87b5150a2212234c4c723ea0eda213c8b7119a131c2138133122a240c81183091232113c234891f0e7a11ac71d87dd10963e544429095052e309c4c4446b897e131c5264469919a113c48c84bf098e1f045c88a4c889f23cc00187fa884f131c213877512060c2448c87c12792064c52c82d50a6d109e2638913116e00b448c83090cce240c3be93a5113d0b7645b8869131a21a445b86d70f02109c18489030eea1df448f87d3113e3e0c70d884b05ba0b1c4d58e211109109e45b8869098e04cc1dfced312050ede00192a4861300fc48f80b18aae1cac3bb8aa6807f02c4434803f02f7155c09fcba5116d02c63c087a10dae00fc3e9855701622e442138bfb122a1e5448940b18dae00fc45b8557119a131c415846117f6244c058884b027e24546e2873d084e1e940028343110904fe2ab8bfb0612) (ReplayFast.packedGroup 6 0x9ee30d843d14320d8c1b0827b075e00aa227c781123e10f415e8d6d05021f4c3b18a170a16011c3bd810d089e019c53d8a28889f240c065ceff11e5020e22780830c1e348c27d88d28107113c06588bd1166020c78640cb96e6196406588f8889f214427d8846887b1dc421ac91d086300144704357987e0d5a0fcc23303f110ae1438fb31eb9109e15d8e7b23b2454220dc17f19be286c2cc44198a42389a20ac52f1c4d0fd6807917300fe16344f443f187f600aa1f4c14113250f06a208f8887770c4413582670596055a1dcc2b7201e28341cf808703310ebe2038430874b0adc141438d87d217321abc8cf075d0d561da8bfc86a7233c70243198a261d4a12dc3070243096c121812085d3182c56442e586a619f216ec23705960e82016c2cb00590a063bd8c6e84e70fd451e4259856e44d41cf819901ee387211dca251c0908960a0923e842316ac03f8c99201e449468b850882eb44041408a5c82df00cc0a7c52f0a922caa084c52f029e05d403dc11500f503fe3058a6e81c3050451c40c182821d42047c2d10c6250fa046c2d7009202d200ec0e1011e185c539808d003a3a1433b83d7179641bc297852d0a16195406040e18c2e29cc00e867107ae502c32781088183423c02880c11ff9023e00e808d0c2e29cc326944c803b023484783d71796185c837852f0a5a16fc097941314e61954047909b1ffa00dc669801d01c201449ac80d924ae03fc5d5811305f21e144a2822510e9044e10882f681ff185c837852d07ae02345e5941314e6023c84d8ffd211e0384028801d18f21ddc48f917b0a5e334c20d92951515038630b83d7011a023c2df83f902de06948a7401d811a185c53983d72826023c84d8ffd211e007407f86170d2a41bc29783d7011a2f2c5399413011e426c7fe8cd30a5a142c32a8c7901b2154492b877f1e86038448e4109811a185c1eb85bf07f205bc0d285e481ff023430b8a7307ae504c047909b1ffa423c07f801d803a4c54028876f0186502a07fc61720de14bc1eb808d179629cca09808f21363ff401b852d0a1616fc097865501b2394492b8bab182a03844a2887520ae0962070c0e120ae246a070c74f257d030692b85530f060b72047c61714e60234348808f20de14b41eb8bcb0d02394c847852f22f6504c1088f3b01c203fc08483f900a203045628ffd1f4646ac60a856700ce3454081877f0d724184442912b02be255c13b4109811a185c1eb85bf14e651a48a786e3196d03fe3be80c3281601440058fa302060bda070c9bb063d030e24c8462811f039c79c8ffc811b185c837852f0a5a45ec1eb85bf14e603843408691022646ac047814b0252049c04682e515b242dc8f1877d01fe4e5c2c880c305ee038c084408f8226038430b917b20de14b429783d71b4629cc348805b09c63ce413382e704e6037c3f686710d02504c1088a751f461dfc04783550631044e30b8a7301c21a441eb83b90476044c35c92cf1b4651a468c802b00b60fe4562423b8c2e29cc07086710d221a041eb94130772044c6d1805b0fda138c3bf80df04220c6413d836313764182108c21103ad044e30b8a7301c21a44837852f0a5a0f5c2df814b02fe2c2c1749061216e00ac89a81130dc21b9478f897f0749038630b906f0a5e004c29683d7282616fc539816f071a1a2c33b8a23187e138c02d805104be03843b5823b07722d74174878f271e0d5c1d2423b8c2e45ec837852d14e60e3451183d7282630fc271805b10aa19dc2df812f10d21dc43b78c15128e08ec4d4438d8c2e41bc297801302de14b41eb94130b7e29cc1c6814b07761dcc5ac864d0f9e016c2718f3901ca037c1338fa30bc209fc56190eb074a0b9a0b7c3d70c2e29cc0b7940b09224a7a1ddc61707ae16fc0a5941314e6426c98a84e318f2502c968438d8c2e41bc29783d7282616fc5398bc51b460e3484d931507750e3630b8a730c9a178211dc76b0475062e0a0874e81ff313430b938901fe417c10b833b0d36178c1fc83ff18560f5c539865520de19343db850b0a5e1b4c3408e530d221b84372838d077e495c1e0841b03150f06075845b10910efe92d92d115f50ee630b84ef07ae504c30b85bf14e605e40bf8bc520de14bc0098afb00b64b44a4f802085030a0480943b78d6e1c0a1d7c4dd09be0f4c3ce43a3966a1ad486f4393846e11c4572437f846e0e845048f6501f226ea1aec3b9085d0d1e00c8bed0ee6148c62b92d513110c2631a8fce85bb25144488a8d106d09ce35c90611586060c237912a84c30f64219425d88024482126c28d213208767bb947a8433212c442886928a6244a0f8cf0f05ed06ce2858e62835f288c02b84e083470b5c661419d8e4a147444c419b873e1bd41d140358f0222dc0028bbf11c2066c01a80031e1210ba01ad273032e227c01a891e83371e045df9273123e22dc0cd8003154622120cdc7810c721d7c3e98bbf123e22dc0d8877b22f637da0cbc91f0f021cb412882eb146e2efc682417b868e40120b2ce7d124105864ed8e1c82bb3ecc0de411d8b3a0f1a058ce6520a237849c4821105ed001e0038f8880e711b432f883a80e31854373406b8a8e247a027c15d06be0d746f08ade808318846ed852707fe1f045c6403f880e36ec284403d8f863d8403940358ef62922017c77b26d500b64fc8bcb07aa)) (q (ReplayFast.packedGroup 6 0x112023c01f01ba2682022ce3f0aa6002c3bd891d0ae61dd448f859505b6011201dc52300620f44270802f0eee1df401d907d1a2e165a01dc03107a2148c67784e11f4a1df43b881ff00121dec012836f008e271c080803a808f00943be8cef0ee213843bd802f1cca00ee2b98ad501ba075c2e0826305ed00c6005802f007625ec01880a70122011c0448027020a102c87240478a462802018c03b12f6148c005802f0062292c5688a9b011100c601d8031029207443be897b0eee148c005802f1fb6062401480250816165c2804031806200ec3b8891d005e148c3bd888500420f6404180dd0b82137401b85bb025e05142a98627123221a4121872d077a1e0a022c00b005e04fc113403180761df43b8891d001600bc3bb9273123e25ec01885230ef633bc5688a9b01123f6c2a58057002e137c0728a93017e0b6c3ed82f702520bd432a85bd0c4e2ed448c403b8062148c005877b005e00ec9ac90510832138426f80450036159c0758777152600a40eb82f706760dcc0238db907162862023c00b005e49cc48f877b0c4e3692022c03b26b21df4291877118b500ee291800b138e141424f897b081500c6291800b007600c42a7841913c100ee06d877d01fa048c08089c6801700bc21e8047041a02c432a80450076007430a80d30b7a0f641e88815026a148c12f82f700164fbc36681f509bd002e0228047041a02c432a803b087a18542de8815005e007406983d1026a097c17b87710efa002c0bd425f89a60dbc9c4417b8a4600c462d4135889a347c065cde3030500ee058877b007501163bd80b1008a00ee9b5803a808b02c432a820d008e10f400e861501a616f41ec83d104be07cc0aa90c7063a11340228c10816308343b8891d1a76322c0658615041a011c017828f19f61c7421e80cb0c2a00bc442877b008e1dc448e877d0502043400e8903026a126c058817b0a460172058c0cb0c2a00bc023828f19f610f43bd87770ee224743be8281021a007409a849b041a347c8539331004a02c42cb89c682f70a3c21e80cb0c2a00bc442877b008e1dc448e877d0502043400e8903026a126c106817b00ba334c0058c5a851f10f40658615005e22143bd80470eee247c3b8891d0efa0a04086801d120604d424d831300ba2fdc291833b051d0c4e21e80cb0c2a00bc3bd80470eee1dc448e877d0502043400e81350936265c8539331004a165c04489c6851f10f40658615005e22143bd80470ee224743be8281021a0074481813509360834147812700ba0bdc2de8cd3262a316a140c20d0502006442442f59c7a0d82140c90300322474065843d0c2a007424d87cd1b7200bc442805d9056017446640cb82da0a0400c891d041a21a401788850c3610f44c588b70eee1f345f6891f1b72142c06588f285031dec1068047269108360178047087a0d043bd8885041a1ddc6678311059e247c6508741021a1df43d187a50aee34dc19d89c70a46399472482f6841b1dc448e8047087a1dec3bb823d021a1f4c6b1813482db1df44814135922e113c48c405d80062d4c4794047a1e21dec21e80470ee224747a685230006381c086802f1f922212021c77b00862472023c43d008e188c16c8a19005e3cd462b891f0ef64e0c48e800318e61e6a023c771008e1ddc32e843d0c4636e4291802f0fa601747298acb0efa3cec678802b07a250ec0288173028a45e4882405180a22ae2023c281087a128401788850ee22474311820d0ebe011c28581350eee247c3848869005e1ddc62b891f087a1284442824302da057c8a783e50efa327c481420d8efa0832140c771123a1dec71e827ba6d60d82106c903005e221410687c1123e1ed4479420d8ee21ddc3e941b39bb618843e68c1682f70a3c56182f682db2aac13b91f71165032e0658efe81bb120c75340cb80de13fa041c5231bd500be3be8777005d01160758338805f00bc01dc771123900be21e802f00760b0c1a890c514ce0a04041804518561dec065812b02da0374291808714960f6486382f70246036e06d80df1821037606e891e82db247c77680dd80063152065c03b058610f40418c2b005e01145338067218a1dec065924f02be0a041a8878101ba0614014802502da14c477685b5081e0f440ff83b308ea33c20b6c91f120605b42918a93149505b60338f0f0b3e418c17b8eff26b20c4c0d940cb9206247c64b850b0a46032a06ec20d05ea075c0c2801b205e3f6c77b4083807610f413780830ef60c82041c02f177500ee01d8781123e00bc21e877b0106148c5df80c39226245c48a884b0be2047a041c0472392247c26887a280771dec3c0802f00761f4c9a08919116e245c48a8a65109500ee48f802f087a189c38b808309a2245c48a803b0a46011c6f9403b922a168c48f873d1056233445b8781150a2efc4348d3b10960c1c1a28c3d02f600ec2d2838c8107189c770402f8f02240c48f843d005e007430a93ab0ef60ebc04180c30c2a1c5c00e88cd105623cc23485150d3624146b840c3887a18543bd8e5301864eac13d8b2d1ad23c0c06e817f0d0a05b4031811288d3011c5fa88f281071e0448f89030fa604346dc80831231113e67e884b1f1a22da1d7c43d123e0b0c5338e251c46019c28580ca805f113c0178f15058632843bd9348805f00bc22790bd06c31e144348307116d) (ReplayFast.packedGroup 6 0x14b495e409d8016227c048884b0086024c45b88e1000a24743de87610ec6027429b862d0c42244c07d8f0510d210ac0ae89da813b02444708005123a006448c87bd0ec6149c06188e1000a24743de87630a4e00647c187732841022e4ee808b0735026e04d8715116e002c44f809d026a247c09fcdc5179104d604d89150122212c04e89190bee22dc3ba8903098212fc47988e1142e04a63de811f923a043e3b9810b9232245c0868f8c813b006448e800511c202743ba89030f8203f626080e5942e23ca04ec019123a0014470809b122a0244425891f09aa233461e803111e613041f789030d9e202a04dc7150e1e0244005889f013607a49e48a36813722dc048884b1232010c157800b113e026c2f48615122602743b6891d05fa2e0419f8416813b246448b810d1bcd026e45b80911096246411187610136245c086809d123a001432c88e10dba337467e409d8e2a002c44f87bd191d026e3b087650eda24743e980050eea240c47084c10a4623ca048c0910136042c07e891f116e010c049809d021e2384002891d18d603941f988850e820a64005889f0c46005400c8c2702be445ca1b80ec81cb2384002891d0032002c44f80e51229043e05285231bd9042e02580a51be903f63b5809d0136024445b800b113e247400282fd11c2286431a867f0f09027604880430126002c169809d123a02943ab409d858e0244005800511c2148c04e863517fe06c448f409d8016227c16988690136244c85089188137024445b800b013a18bc48e800511c2148c50c8c6513f60a344429443027a21a4507891f17fe0daa048c09b012223cc00582c709e1026e04d8019123a000c005889f116e18d44798091122a1d0c3b087c125bd026e4798091122a010c07d809b0eea240c2608d5311e6001400188e121c63d1c466409b8122002c44f891f013622da07dc00b113e22dc021888505320924a2186f0812323cc005804301260fcc1cb40438122010a04dc33f24e1024604d8091003220ac45b800b113e443c75089150f7a247c072cdc51ee5026e048876b013621a442580910032246445b800b113e02f670d891e8137024400c8919116e212c111882b0016227c16a809b19b6005c072891f067e010c2958d0d110a092414b874104ea019c05e810b06f9010e005889f116e039448f833f012223cc3b7804281d7272c6e140e58ed6024204dc0911056245404d87bd172203aa04dc091122a006448c88b70016026c44f40af9ef2247a048c82b116e002c44f891d000a238429880fb1096039448a809110d234ec15180af110a0b247118e0c815f212c00288e10a62002c44f8cd91232186c5ff8d4d123d024666d80af012103ee415891d000a238445b800b113e3f6c184856081cb20ac48e800511c214c42e2800b113e03f413e82c90e2e02bc434810f119a005c07d88f300061d0c0cb87c101ca2462087c82b0c662cbc35e8918815f1c5c298800b0cd201643e380171d0e423405740fd800a23840058d6b04f903ae41585c5001600643de891901fa03ac13e40fda576498c185825281d7212c2fb87bd003223cc3a185c518261db4086926a81cb23cc1f787430b8a1dd448184c110d2002c45b889f123a001447084f700ce03947ed855a81cb22dc005889f109609f46bf82c91df5036e4798915119a20ac06d80031aa5036e28a83ef0e861dd464e890281a71dac21a40c38062493c3b9876b061624744a58659122d026e9a5891e8063245404d862700322474005889f0862148c180891f0e7a00c454280a79a7628da018c09b003224742188523060200c4442409b8032247400288e1122a006400b809b17062bac005889f123a029c50c8a170f82247c39e811f122e1de448189130afe212c45b882b1b0e19bc17e833f0b0215dc08790e508ce390425140a78136148c005889f09ce0a3415e8885049200bc79b891e813721a400591b281133c144894043945e240a018c0190e8a09bc005889f00620a344a48a190122189c96a40318a46002c44f891f0692107a017c773005e23cc466852300622fc416c884a80631dac01840358a46137c7a2809b085d00c6018826f0016227c48e88b7122e212c48c87890aa63d1421783b51fb628ac48940318a462ffc31a884a805f1dcc0c6826f001623cc017882b1f8a09f2017c00b113e205c0498523187a245c13788b7005e0434180835c805f05a43a28c288017029c0448771123a001401a802f110a00c4005877b11e6245448b88e11096168c71a85ad119900d601a800b005e00c48d78771116e31cc3bb8043123d02c616c89fe814f00d445b40898ee224743bd80310016000c3bb8d1a808f02b40cc4035806a43c201dc0051aa500d6005802f006222141a18035123a0064938403586ee002c01780310ef6000c524403180761dec0188777123e00d400580c280771dec018803b00322474002800b005e1ddc01a8ea880771dc401d40458482249201dc031007500d6018843d014a00d401dc7770016348201ac035001610f43bd8523005e221463986a70eee474448f9273035a1e9201ac43d014a2474291800b007631cc1848034807710f4052800b0062148c01d82d917e2348201dc0310ef610f4052891d0e5a094413d40358eee00d2018c43d0a4600c400483d103fe33bc01d8e3f1fb6368c31380470ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x17c3e1804500d618e43108633016201cc3b5903121d224742858005000602f2039c04500be01b4035863900621f0c051826f00e614cc54440b18062017c2938bf1008a017c036806b00621f0c2938a550c720a34051c76b0117002c045891c80d700c43e187f5142201aa045c00523f501ae3d08c1900d501b6018805f0f860114996862d1b0200c43d08c1920ce2214035cd532362001400180b080bf011402580310016227c48f806b00da22143a0808b00be3f7451b408b8016227c01882d92312334448e8003177101b6018862d123e0b0c1c38e1713ee3344099891d1206001446e90fd11c901ae022808b00d601b406191c90146012c0059242819300c416182851dee2eb2051c03100d64cd4051406b818600c431c8c7313ee01aa061c0310586434c21a408b808a01b404580c3123a011421840c398ae011402580310016227c9c19219146d022e03681331a6e022c48f40bd82662bc2058ccbd11b901b648f804b0062002c44f852700da06cc92880b11e222fac51b40b1806201b40d9891f24a2149c025800b113e01ac0588edd146d01b62938031058627cc32e8ec700d724740028b76808b01ac4668045017a00c471a80c30a5a01b476e824b1a4101b606980311c6a030c296806d0062078c06440d380620b642d440c9a562412c48e891f0016227c51b89190e7a4284490406d806238d4061891f0a5a002c44f876d014a01b44f9838f24a228da061c0311bb61f241f340bd808a247c0188e35001602f400e8d6319ba1f2416c82cf0a8d02f6022852d006238d405e803103c62e3a05ec0310eda27cc0588936808b14b40188e350016227c3e1903117e231a44f5828d008a219447d884711ea338c48e8ec121b5011629680310f861d7c2f48d6313d631a48188955110a38d43b9810d07d602f40228852817b14b40188e3520621f0c63489eb1ac61dcc1f580bd1b9e2134428865706aa14b401887c318d240c44f5884d12aa221471a8fc51ac61dcc1f58745021a1d7c2f48cef09c2182467240bd8a5a00c44aa88851c6a40c43e18c6913d6358c3b983eb181a04343af85e91d4501ae46684e70062002c71a80bd003a358c66e87c90f860b64167806a817b14b40188e35017a0b0c16c82cf12f6030c3ba89030982246448a884b122636744348bdf02721db4330891c818700c471a852d017a0b0c44282d9123224544258d21024a370a05ec03113922fc44ff8d20813700c41618d271942185404d87ab11ce28b40c083d922062bec23b83bf04c635bc2018258812300bc47b408b910a022600590d080df0cc410540438eea240a020c76f120500de08d8c088063002c021809300de00dc4798031057a0e5a018c0311232024442588b70016227c43480bd116e02440218093006e23cc01889191096004c02080890c2a034c22388cd0a2a1072044c8b70122212c0218031006e010400580930026036c22387568083002c44f808910d100de005889f116e00dc4348091109600c448c8041122a386c48f85f7023e024401b8031123222dc425800b113e21a470d924c8083024401b8869109622dc01889190016227c02080bc806f002c03782bd012209f401b891f008300c402180930122004c42588b7008233f43b9876b0216247201bc06f057a221401b891d0f42002c018889f0eda03b201bc00b113e024442588b7006224641118043055e34b2018c06f116e0244425800b113e006448e800511c2022c018891f006e245439e80a7057a0bc201bc00b113e22dc0488019123a0014470808b0062247c19f806f0086212c15780930c36030c09e88691a760b7c01b87a90aee2c0c8728d01138d00de30d8019123a002c44f82fd0d360f0c782825713ae244c01b812f20c251a44e2817f10cd030e00c823d123900c686c81930061022e4798019123a0014470800b113e22dc17e806f0086024442582af01260e5c15e813d10d234ec782825713ae244c01b812f0c4e311c6c2808b0b7e347c4e283d104fe05fc064821f0efd022e48e800511c2010c45b809110960abc005889f00de024c4798397057a21a44eb812f1e0a244c6238003122a036c3a192d880df022c037891f0016227c45b833f11e61cfc3d3809d80060ccc48e408b916e010c048884b0126022c66888cd013a389430a88e108c2001448e8019083a246204ec09100de247c45b800b013a227a045c00b113e22dc037891f0122022c04ec9150e7a04fc00c80310a4e3a52045c00b113e22dc037891f067e010c048884b055e022c43482fb06f2088c48c80190c36247450c8430811707a448c80430126291448980911096022c02588e1130e00147398dc31239022e0f48919122622dc037891f0122212c50b80eb0fa501be45b8091109602740378a19142e17a43e0812880df027402188b70122212c15780c32792337448c8cfd119a003c1a7809d0186337447980911096010c04988b70016227c0378747110a026c489808b276d026e30a8d791806347a037c04311e6030c037809d01360f9407d86150bc503ee04e80c32792024402188f300de026c1f283c50126002c44f9349011609c2037c06700de0a1c442409b91e6010c66e88cd0a2a026c27940c3813a010c04980c31856036a061c8f3122a027404d88b70122212c48985f10ed6247400180c30ec61f0408740c38a16) (q (ReplayFast.packedGroup 6 0x130450b8846809f00ec00c8853005e1c542e2891f009e29da01dc02f0126171400c8031001e001402f803b123e0174690403b8062003c00282cf0eea240c3e180fc805f024c2e28031001e0014167803d082600ec03787c3146a00bc50b8885108e3fec1ad81ab292e0322037c84b0062003c16780050b8a00ec049891f00ba01ac50b801903b23482035c019000a003c0188847171e017e3178d2e80bb0064018800f000a0b3c005889f0eda1f240228a17110a0d24629404f8062003c00282cf009e1dbc3e48a171a6d013e00c800f000a247400185231a42458c425403b807600d448f40458062003c0db86728077139c3b5891d00063d1c01e403589ce006448c8bd52476240c0018df8803300c400787cd184a00d400c884a806b001401e84130062003c5e1882a8033006401d8169006a1dd40078031000a002c6eb891f113e0d2416781e92392204a01dc019006a1dd4002803d0826247c018800f059e07a45e187cd184a375c005889f105e213c4d388f6803300d400c891d0062003c7ee80050ef20c8201ac031001e0b3c0f48915006200140078dd711e600d448f89030062003c5f5850b198a00f201ac9030062003c16781e9000a00f42098bc30f9a30944f38fdd1bae1ab4442803b098200d40b2882c807700c4002803d0826003c5e18dd713ce1f3461286ad110a0b3c0f48090806b006448e8031000a00f4209800f1786375c4f387cd184a1ab416781e917d6142c0018d0f003224743948031000a00f4209800f1786375c4f387cd184a1ab444282cf03d2002c44f8497005d00160028019086900160028031001e0b3c01e84350ede19cc76e83251d7a2d142f4850b11c200ec3118035078e166c48a4035806a244a01dc031001e10d41928edd0f920014167804510f100d600284350062003c16780b2800b00c400782cf11c2001448e80190f92046401a918902c500d6489800f00622384002891d0ce61dbc48184bf007a104c2f4832508c20b3c1e3859d1b85003e01a804b001e00f420980310016227c01d891f009e1f249c1805d1d7a28dc3a0888505863e0c2e9891280bb00c4027800f006a00ec9c1804b00e623ca027c035086900ee01a800f007a104c018800b113e3cd401d88850ed624740028863108a0a4404589d70c2a01bc038403b80621f0c3ba800f05863e0c3b98d53007600d402587811f1d00ee0078035007a104c0188ca117da0b6c29b804f006a006448e8005001e00c43e68863123e00ec7c188e30016227c1818245007a104c00a882502b64d8c42282a904a900ee018800b113e0b0c16c8883110900d602f800f006200d479a83f32706247c442805d123900d602f8035001e00c4005889f00d6006430d9399256200ec481877520fd00ee02f800f00d6006448e80030062186c9cc888517da142c3e68dbf0a7e028c01d8864814701ac00c891d006a003c018861b27320d1c9b5800b16b501ae48c806b00be00d4018886911e6367442582a900e602567e2882a811305641d34073801602bc44f406d88b61e7a035c84b006a00f42098aed00d61db434f406b80d6002c44f891d19c621a2035c0351225017e018852300be2474007803517da02943b6934880bf00d402f877326d6002c980405f806a42f43c0800f0016227c48f805f146e21a43a088850dbe20ac48992d71095017e018852317da083a01ac00f0062002c44f8615006a1f243e687c3123e017c71285af058622143a080a680bf00c401a87c3123e1f2448e800f0016227c02e88851a7623cc1f98f7880bb000c04440358062003c30a8db913ea221401a874711e500d601e8413001e00c430a849b1b723e0c14689f5110a002c6588d1f02be00d4481889f1ff2247c3b5805d123900ee0b59070806b00c4007861513ea32c401e84131b72347c0af88851f060a34005889f0eea247c62b8ff8801f00c4005889f001e1dd43b7891f123a00ec63980352392017c848823e80bf00c4007803b18e61dbc3ba80352392002c6aa4035826600c43e68d65007a104c291840d142e36e49698e2f1cd200d201dc00f0ef2003c3ba891f00be31540078133007a104c01885230076086c2ca93db05b6292a01dc00f0eea247c018876f0266002c01d405f801e1dd448f80310ede2474099800b0aee000c067803b943216bc1618278801f003c01e8413006200ec27388e1122a148c02f891f005e2554442405f8a462454018800b113e1e8439e806b00be27cc9698d3b1a421a3451b406b922a1cf43d080310016227c152849b1aca1f34053862f1a41017e005889f110a0d2448a873d0a4604f4434803d082620ac52582930cb62b4201dc90300be00ec007803d0062238448a88f3122e35943a183ef105601ac5cf8743007a00c41bb8a910bde212a035c915007a104c0188377187a17d4548884a80bf00c43e687c3122a23cc4de89188077003c481803d0062238448a88f30eda3594260891d1056000c7a3400f807a001448e8019123224542fa800f11e61d0c1f78b9f1b85003e01e8005123a006448c89150bea002c43480310f92131c0258903097e104c44f8d4708c220ac4d5803b123e1cf417f891319621db4425813b001e0aa41618095155e4d5201ec03d119901160568266807b00c402f87c3008a2214609803105863bd44aa86210a4e00f2022c06d0062) (ReplayFast.packedGroup 6 0xeb49638081084629b48ef41458caa03240a280db0d72086ca348613208205fc2dd92fb075a03b4204802b1e5a0bd601091bf158903b624f8493225603b20cac76b0ee61954434835b22e60d9c3d987b706d20bd4064814501b651f418f819485eb45cc1b487b70f660d9c1ad833b0eee1dac3b9865510d2324ca3e831f032a0bd417f88f90cb223fa17fc2ff0cb230bc45e907910a10bfea2488c310ae2364158831885eb1954a3e814105ea22fa0cad4690c26065217dcd7b247d0bd64298add11a900fe8b986c90e6e00fa178cd7b28a103b6a3e861325f638a206dc0ed0cb2036a173d49d10750b8e6988087256d0b8603f8979072a36d216fc61d09dd084e7f28213201d084600482108527187c149407786a201da11cc4bf04710a065f1828084fb186413e40d78cb2035a098c6c90261044615d811085b714fc2b942d98a7e1dfa16ac53f0b2d0b4e29f856e824714fc09140618a7e0182167c53f08c50b268dc8902858f116448142c38ac6240a15ec56712050abe2b289028553115448142a78b16240a152c58912050a8e2298902853b0024202872e853338f492342118576084214bc6ed24150a4e165837e8523012c48340f18e7e03c203bc2c100ed08e611c8b18851f00a461642838f024dba140cd3b19cd09f688383a283a7074c6d442798c3a321213ac90d019109c62928f6e84c7149403c409da7ca027212fc7370f7101c603880bc84af18aca1d4131805204c212ac6291779094e15d85aa845b18dc11640758c4a01d2127d02d0191092e30e8448848f189433542438c4a2ad2120c7c50d4508fe3a08ff8847b14846ef422f856e3872113c6bb1a31088e318928c843f0b2c82740d18bd2034210dc6b920c1026e28b809a841f0cb406d420d8ad23972072cc0101c9082e2098d8e83ff2d9c07241f5a03602ba0f4d4090159078ea18810c83b350f4086410ba90e042a0e8d17f0219073686e80ec838b257c05741bb92ca02b20dbc9bb1e1506ce43482a7116d06ae0088625035506c62a88902835b00345b041ab82f2380c0e28ef118bd065e8ca83d70a5e33bc348419390ea032415388c28313022ca4491ce82f706e450f416b8e061bfc11780ce80773e2401d416985060adc15f8a368007000c42a416580064c9a0b1c0031d910576001944482b7000c46b415980063ab20a4c003189d051600193d6827f000c170413b8006266a09cc00326c904d60018b968267000c91e4129800645d2092c0032191047e0018cfe8237000c6794119800614d2087c00305cd0436001891a8217000c46040fd80061f5207dc0030a7103b6001893881d7000c17140e58006223a06dc003127d034e00187ce819f000c3e840c980062512061c0030a7502f6001894e8167000c29e40b1800625c2057c00311d502b60018872814b000c41a40a38006190a04ec0031261026e0018926812b000c3224091800618f2045c00312a502260438ac081074b447028c3909c101ce0e4891280e3000c6278b710371006600c915c80df05048f940698bda47ca033c00321be223ca4288c080bf012ca32404f922617b448a404988f234a425a40458006313c51c403d80061f5a01dc0491f4500de1598838806b1ae46d540318d8200aa017c00324ae2d2c8ff4019992211fc6a88fd922b63d54846400f800623146ec89b91181002e00188c110be012a002c52f20dd000e0228417000a2214005800321a100160278005001e00bc01b803517ca00c4167804507e600f4209809b19be4b441d58773123e00ec4818019123220ac47989130d521aac28a805f1dfe1684034405f808a00bc002800f001600dc01a8be50ee6247c01888f30e7e00ec48184c1007a20ac28a804f0032246435586a908260fcc04d876d1bea0b3c66f92d10756227c38f8eff049e01a2027c035008a1dcc48f803b030e240a022c00f000a002c0178037006a00c401e8413113e20ac479804500be185404d884b146a22144d3891e808b00c40078005006a23cc0178037105600f42098015009e22145f28045039a2882027c03b120600f428a8003175d011601d800f000a002c0178037006a006401882cf17ca0114899877f25a21f0c536835b284e418c07b8088807700d400180190eea247c479873f0ef21e6a017c02f122900d601789150062003c00285232062247c00180190016227c01b82471a89000e018800f000a0b3c01a891f0f861dac50b8002806b00142bb87a1013a271c033800b113e003c018802f122a00dc00c85231e9a091c442884b10560a743ef400380062472017c019001e00f420985c5005e0634027863f00de247401a8e7f000500d600c891914f200d4018800f000a0b3c48f87c301c900d600c803d082600bc0c685c5009e18fc037891d0076139c28a8003006a49f4747890280df001400780310f9201ae192805d8eb61092027c5c5003200c40078005059e28d43398a19123e24748e480031b0500ee415802f031a171400c8005001e00f42098031093638fc31f402f8b8a00c40078005059e00f4209802f0076013c7098a551dba1d94035805d00b23444041801703762734193405d8032001400780311032017c0b3404f805e003c002804f120625ac415404f805e00ec48f801917aa246201dc031012a0012017c0050062003c167802f0076013c3ba89030f86))) (q (q (ReplayFast.packedGroup 6 0x434095808b077d04ae29083ff037618941bc40fd8196017402d83ab041a0084290810d034a0d4c0a3812b211203f409ac3b1025b12e4a0b40fd9cda03f41ff8b5e8257016c06583ab0a860834010852106a6051c02e810d034a11f409a80fd14a218dc11981f90256073c0e1843908521c0c727850081fb03f448f879f03d606240af812c8757032c1d1805d80ba1bcc07e43a3823604340d2832b89721d3a065c0cb0eb630fc08683a300b20cac45b89131f36212a1d1c0cb187e1d6c08681a5023e0e8c84483aa8747032c3ad8c3f07460596135814702c90e8e0d2810d01961d6c08f83a3075e30fc26b8397002a18ec20292d1028e04d430f8d12877f22dc48988850e4625f20b2c26b029a05921d7c1a5021a032c3ad8771023e5052065c76d0ed6032c6ee811f075e1dc408681a5077e0f1434087530bd216ec5ab8a2d0b7a0c6426c814b15720d040f143c59bba082e08f87530bd20d2c9f682b917ae082c46843bf9bba047c08681a5077d0f0644f935d17910ebe02087710196377408681a50186137c02d83af14a2247c6ee815b01860f0477e8b568783056c0878a0524910ebe00683af123d0efe3a983bd8bd205748838300875f0ebc45e88b309f622fa1d7c3af11f223ec7bf889a875f15ec5178a9f266e13ec45343a382ba1d4a065c3a3021a069409980cb073635441d5c34b0ea5043e51788f281970e8c08780cb0d6a01041d5889311b624f449a89011fde21621d5cd3514910e8e086915d021e0e6e48988cd0e46181490843978e9e1d4c39193ed1241043e08f810d034a017407e8681021e016c77e8a2c86e301641b8432f9cf60c6c34583d9065d06fe0a181be87230a14888808700563ee41c7c23b25a2136427e8a3a841717a4a4e820a8413208c15988ae834b04340d281c790560acc45b41a5841215a41c3828d0f8e01646ee838f0286138c1e685b51f461e6405a81a5038d0e3e086838d9f0a22da1c5c8c5056221621b8c3d3090908260868387051a39ec6ee826704ca016c010814d043906fe0b88fb9050e06fc081820906e10cae1958e1e870f04341c1c8b7053622120dec17f03790dfe1928fa686fb0f24a05412386220bdc091816c86f335d42804377a19a4b421bacc350d210dce6ae84711abe0eda1b7c7cb070636241ba879f19d21fc2003c6370446065c0108117000d0da608a836886db26ec2ef436180ea2dd214ac23714a21f2c14a43158d22045c18a819a800f14a4008836106d202fc015800701ce529a1b5c2e507410da603e83618a523332194c6cb27a50a5619481a2843333dc08640318f8a08dc7b28cbf0061085665f8da081b30ca406c40079f6e001a03ac98f0c6e08dc10a850d0d7601d20f4cd7b03fe0a5415081e902de20b47a78832837714842a18c9107fe2fa4009844308f6125425b418d821a06341eb863112ce00741aa8005023628fc0dd418d803a0d5400283690c620f5c4b38b550d1606342d3810d20ae09bc10c811b0e4e0d820ddc1bb0ea50da6318906f12d234ec00e80050a1604343a78367a47e06ec1b0c91506bb0ab44c98832800b18c400243558c6245ea1a7d0d516020a12031c2c900c60b621a3c61313763c2ca34904115c24b1c20190f4868b0aec97443418c262cb219cc0610a9d0cce79692fb230d0cc68ca862b046e1a742dd403b99220f442928c911ed211fc16d839101be052c01d410f84ce09ac0a8810e83070aec92d825281db51f43098d9704361ae42dd814b1586060ca3480ed271e1c0c2118da0865b184c34485ba864f1cbc99c8087045d029675f80a4811b0f2c06c811701190c860bc90a6863b26ec0b58de086330f442dd42618c3232aa065c01d0d6a016413088df08661d6c4d980ef084e052c2db80cb1af10c4e0b6889e861714841eb8543282233bc3ad8465003e0b6a184cdb50a06519c1e042f59be24b42176c4b306d90a4e285814905da047a145c90f02a605440a58f5b056e0c943c8875b08be00e40368f5908fe4d642dd842b050e184c875427f8a1636d405e4275854e0a94015424d8576403c1098fe500fe30ec20d41958f960c944878f5b00820a4c3cf80e905a6007c0ab8f9d1fca25620c0c771113d05169b581450ed624a20a2d36b028a17b48b441458e460892094c52109bd036e43487730ed6051401f825f0f5e324c01f91010e6e19545ce80db0436184c076912b03024bec6d091de81b72e7401f8737032a036c1d2812881b700fc807815922021cdc0c0802b010e29b428485db049a036c13a4195807e403c39b80270052101c66385e70bbe142413f914b010a45048908d9b0042349c09441458ed61dcc4348195028a0a2c17a8c9285ff0c048f942f5804e00a4364831f0282195407682f50e424404180923e85eb23fc4a088d9243a03fa076c6c901da51a2145c7730ed6324c32a886905161b2c01582ff0c2e526c1e583d50b7a052c17a42ff90d2065414586cb00564fdc0ac865522020bfc3b9876b028a0c044d7424d860209343a94301a892214c30888d4851721a40ca91010ee61dac0a2828b1a72177c01585e927ee05644d7428b860200ac820818121aa185c14582bb20c90c0632a910105fe05149fb815906024b1ca0693a28603185ca4d905f07f20f542de817f05eb054c17a42ff8d72086ca348613208205fc2dd92fb0056) (ReplayFast.packedGroup 6 0x17409b8073009608641cc82230c62004461185bb011a0f2c7c4818a87330864039830f80960ba60dc874e80e72464571813705d20c3c006805d146e01cc6d3884b10ba359c7768140861f0ba410c8ae300e704dc04482fb003a01cc1eb8d4e85f70c0496242e9826e0224006876d05d22f843d188f1030d0ba610c8089031a067643482e9119904de48c83c500ba04dc17d8089122220ac470819d10950bee09b814900960bec09b83c5011201740f381490096517217dc3a30e9d0a1e0a48273a84a51420b4c82b10d22dec4704137878a022402e8169064a24447ad890f056e01ac3ad8d27029601043c78a2d0f564b4411d82871eba028c185827320c604dc12c4287803a030c6b4845104bb44d41a74169811220ac4348727055a05a4559884a82d320ac43482ad031a050e08f80ca825705243a7408981122462048c15d247d0226489805d07320c941e280891bba243c2ff817b00660c8426583e48113244c3b683c507320174487812f0e460224048814116d2264c496409180ba0f141cc890f025e1db43b880891e4a0fac391800d0122049c0b44091878a050c0448091002601741cc82b7121e0c940ab8e6b1eba07b404382590052100412e850b023e1994966408982861c8c6bd8225078a0e6402e8143056e04ac0bf84f501120e941438095061e0cec7188dba82570f140a1801300ba0e644878f5b064a055c00f81ed04b2101c12e850b0292047c9ad83c9025509760a1872305f5050e48987230bfe08943b6805d078a0e641928f5b121e050c39185ff07ce15c412e8149152d097615b8ae506ee35f41e691351a2e09721f5cb6911490f9e8808a5d1c2a05e419d9359080638c42f343e5842608847f2434da26a0d321e3c00d19da05043a543998eda0f1c6ce83c5001a244c9ae8869238a212c1f28ced0732142ca2b43e58bfe08921b4c07f133e0da475983f0878f0f1c489418f823e48fa094c05d057e14840c78fb9025212f21e3c82b10d20ab44b943c58eda0f063b88f4a83ff012ca288eab0e9e420c0ff41e983d248fa1dfc62503a50ebe16082e11b310eae474851911a90e8e255884a845708ac02e439b897e328a1cbc4f5167501ae035805c86e3012c1a9c9b1123101763b5805c865f0ae40a880851fca4baa135c2b9142902c635b906080bb1db408680b100ba012c135832f029206e405e8071141622dc42580c512290cbe02e80b104d6012c45b94510e9e17a40d982b1220e212a135c0b100ba09ac0a481b9017a247c50588b7110a1344598426b80ba012c135431b8bf62112157c21d0e9d09ae45b880f110902c6086891f116e244c02e826b11c20c6c945835312260174470800d055e23cc7cd80b10fee212c146832f035509ae02e826b0637244c48a85ed116e2d3c7cd831a84d701042bd88f31226017447088b704d62cc4442835396463e6c1b8882a84d7244c2bd88f3116e1a6c1a9826b11090d4e1a9835728a10dc6676884a86af052426581b886a7244c30381ab109605e45a3426b91e62384025829b16463e6c3a7882b04d6212a197c17905bd0c860a09450855f1db4157810c858b012c45b8919122a07644be8993018a0b14442431b877e0b16038884a855f1dc445b800d0782247a135cc75037108ce80782bb05c1083647a85ed11ed082e28c8f6a83f30a6c43e8605110d07ae4bb81dd9566213a0e7c1651461070e49a81af92ee250a0d2d48111d1035630c944d192a085c190405d80ba0432039c3d70a5e06ba02ec76b116e1dc40d280d50e4e01cc340805d03664b1444f85e9132a04bc2de41ad83c64b120d2c05d10d1035648f876d0ee200341e040738ed6247c0868771034a01740d981c3008201cc0d681dd117200343d180d50d36073c2a288ba83bb01740d287710386010403981b3001a36743d387a301aa2a7c924869b039e1a5c45141cf93de2fa41ff84cb010e2d7c59482d52296004c8a24073836636742bb8be900e5070e02e81b31b3a062a0d2c10d00ba36740d981a48357244c30288cc834b244c7f588cc8313047c3a74139827222da0b2c2c50355051e1808d3d24be144c3938860826b022c962412980360d5a04dd3e32422026c2ff8f48819728fc3a986f910e101763b5805d1cf615a408680cb22ba0dc419781a5026604d40944139923e0cfc44f4135872e1d4c2f48a83069504a602e831b166639ec2b480cb06e204348ae8133065e0104087892b0272500c46d40fd9af6091c04540cb80ba39ec065820d0ad20cbc1d140cb8196017473d8569065e04340d2820a8017046c005874e8197017473d8569065e04340d280cb00ba39ec2b4832f07360432065c20d026901763b6876b0196043407e80591bba14bc6a88fbf00ba04a41578c3f028e13841e4816503123e244f781bba1720efa0c4c10f123d05963b88b32825303f459580ca81fb032c07e805d02520abc61f83ab0a4213841e4826b02ca051c8a589df0a063e8c1fd810105a904a607e80cb02520eaa0afc69b030d04d608d832a825b17b449540fd819604340d2805b07560834010805d01fa136c0969089002604d4095c52102560244708412d81fa136c15780cb00ba016c1d5820d004204340d2815f03fa0ec43b88791025a0ec40a68637046607e436a87011a3a148496881dd07ee00a4012907b05aa141a0afc0cb00ba)) (q (ReplayFast.packedGroup 6 0x96a0fec34b1fed07ee1a592c4836f244c00880651bea4b143a78605119a24641d88140832b19541b9936a82d300446fa818a81b300441bd4065821a244c03280d9011621a40ca81b30432369c0bd945102d20da405e419d8022348206cc91300ca21a40ce81b301b205ea0cec065032b25cc48c41818022247206cc2190486369a044cd7b2589019608688e1011206cc10c80d910d2369c032942d037226fa0aac82b1dda227a032c065002a05e40db83591e5d047635c87c509d5022600880d90372022206cc91301b206cc10c88691b4e047409ec149045a02f209bca99105d04760088df501b221a40d982191b4e090c5a6891481f332b40a440d9922600446fa81c90656052465680bc819b17b43f940978992172a044cdf50e9d01ae30288c680cb08dc30f8b1080bb033401c4011817e0042020c32d160a2f02008c76d012e03643b5804100ba004403587cb0781004608680d900ba025c192804100ca00443b5877101f23e9c146891f1226212c442889f011220ac391824906923a2447983b10a3e233206cc10d0ed60194425891f00ba010404b80c70096221414f8a94818f052401181b8812f025c08640899096221448b8089123d025e3b8806510d21dac06340898ca22452020c10d0112025c02e82b701f2243c19287cb01b20504020868102a61e7c01c889d01990106044805d012e010415b80f901b20e6c0a0876d064a019408381370696244c48b88e1023a233209bc05d056e019430e8279044e13d40b04107828242e4a2840d98112025c02e82b701f2243c19287cb00ca0364340879f05160f9461b834081f3017419287cb1f4e349c11a40d98112025c06c805d056e243c0328195052e0e5a06cc05d012e244c032884b0c0e012c48783e502921ac44154097821a022404b80d9028201743408065109621a4155872728e624541ce8bc1076a276430888cd04f21a6206fc525075d036606c8868818f247c063889e81b30174044809700ca212c6d3872701b20e7448a86f328e6142c1d7811e81b30174032884b1b4e1c9c06c891500da51ca06cc05d0f9601941a0894d06b2021c6288155115630dc00d8c8902c5025e3b8876b1b3a0194826876b123e04340328da7018e228455b883e80db142c0a4827f12f201fc16083951b31019604b80650ed6352a032c13700ba022406c86810c563cc461187cb0eda08dc65f873b0082041c0368a7101f2280c167876b0f3e067447e82d300ca26ec59b80df15d23e8a09bc05d01120364340862b1e621f2c11b8cbf057e44d41d08b0d140501b63b5806c81f301743e5829506c1036692680890f4203640368d9d0432043404b818a80db01743e583250596282416e83890ee203e4528836f00ba08dc3e5863714e20d84501806c81b3022409b80d9122904de8a4805c825350b491f40d9821a025c0a080d90096010455e85c50eda022402e82bf021a1e8411b87cb012e04a41928b49186a294480886d48253171409440d980ba02243b6914900820afc086809701b22454094cd9d028204a409e88f4825336743d08cb3027a471a06cc05d046e1f2c1928fa715ca1a1c03640bf801a043204bc05d01121f2c11b876b017e025c340862b0eda3cc4083820b01b20672083c05d0f961a0410a40d9811202fc04b862b0d02017479887cb046e32fc39d839d137609846d080d9030102fe3b5805d0f960c9416582dd14121dc41c480f914a2099c0cc8047006608cc1b7409781121dac05f8137012e041c48f409780ba08dc3e582950a4a0b5c105809705c2017429280971a6601043b8876b0f96362416a836f0a020ea454387971b61025e02e87cb07420e9c50187971b6203bc23c80970e0a395456d4107821a017404481370f9602fc11b81fb0252367408f810683f7043404481370eda02fc3b58211033a19540fe8543076a07ec48942118432367408f942d0ea104a60948637226a330482e413780ba02243e58137052a082c05f81e70219082e1b4836083cf50b402f41378ed6247c09b8040833b017411b86370f9629c45018b750daa1e7c9298217283904de3b68149017e3674086813711c6239409ec5ed152d04de05f8c0d097e1dc4434813d1d61041ea168a96817f017404482370f961dac30f813707623cec565802b017e098c0838f9e817f187c02e8ab50432367408f810d017e24ac7b588da817f047c10c8d9d1226067405f8860833b047c51f41378112187c02e82370f9604dc63a83ff14e2280c0c089bb0e0e4f44258802a83032ba45848162826f022430f805d046e023410c810d037204dc51f8862826f043402e8089046e187c04682191b3a244c10588cc817f181454b408d857e33b400a8b0e81130434008c76b00210156166811700aa02fa008c91f00ba022409b8011030202344888f5b121e109c0a5868b0b320f3c2dd82110bd20c82046c1370022060402e8023011a0c0402f418186fe0172046c13700ba0044011808904561ad4046407ba84a48fa039c30128a10046020891900e6012c0068011146e0602008c073026e022402e801111c22f3446681e703b226fc28580bd00f62b3c4cf830907f60b52008c219002201cc09b935d030e0dc463a819c802301cc09b808900ba19dc1cc81e7002202360dc82728023017411186310022308c2dd808d079616d21ccc0890cee) (ReplayFast.packedGroup 6 0xc48a83a30189015e003891f000601ec1568833162a20bc9fc850b0292297c08f4005800e2462001c00500ae000a052c0070149000e00182ab017e077400180c5800e0aac4ea40bf8006001c15587fe80af001402b88691b4e02f61558c590315029649788530bf620f202bc005001a001c15580a700ae369c436887110ba3bb41f44057814a0aac02b40a5800e0014155891912ee0a02002c005043201ee00382ab06a50016002916d0282001c1559434800b029400380bd028201ec00281d928a101ee0a08007055601ea05ec369000e5094155923f0a160eba052c0070339015e776818a806350949624007800e015c0868031000e08648a48d3e8063001c018805783660432018c057000e00c443480a51b4e0432052c00704320a343e2835b0eee08dc5c483a7052e038c12b405780621dcc00382ab00ae09ec0c94057821a00c4003821906b61f143bb8869051a0ab46d3823717120a5c0fb8057285a0194416811f23c9019611b87c518b2090425693110155015e003821910d2369c03282ad00ae20aa018c10d10d2001c156882b123e060405282ab0062031405f80bd02da13440c340bd8062245415588f3113e245c4708e09060640140c8830d017a35ca062c91f017e24543bd814128a2227c12282ef030e171c47990ef11c102fe0cb814103c648fa052c0071b4e0ab40188141036608641558065014a015c09b40a5828204a202bc637021100c6086803110d101360b881c08063001c018804c80a30fdc1fd9135040100c64348007043206cc0188da7045a06e40f19450809b0ab44154031800e06cc10c828d1731001e05f810d0556062c003805105563f440c480510062001c7e882ab00ae0ba418e80070d7251a43098ce107863f442928aff004a0ca458593c5009a04fa02bc2ab0e6e36dc1ab874e80a30aac0c58051055604ac028800700860c7415580570026062404cc6290a4210641eb881101d2112c25982da80af0144155818906de0c72028c0310556014405280510062001c434804300ae22dc183891500db3b7c04c405780a200c418e80570192245202bc62900d901460c08031000e21a4021805700a222da02bc31d0c56001c018836107b2095c02b80ef0aa61ddc14c40a58516096c062822280db0f5c1b04031821a0aac0c5810d014a01b4003831d00621f14309821b1fa2047414e828f1ee2270a018c0a5055604ac003877310d2029448b806d0f422bbc18e82ab00622454442884b022e142ca3941178b46212c84a85fb04ee27f42e8409986363fda018c7c50c5608dc16b84ad00621a4408b80990a1a0ba2052c10d063a001c0be87c5014a184c565828f1a62342c01540a5863a001c0be87c5055606240be8525014a245404b92c4814b08dc19886910a96068a036c10d01f2072c003877705563164052806d0e9d08fe1fb8ca683970434155831d000e062c0868c5902fa06220d6cba10e9d05ae6188896815b0d8c78940a5815a029444f40c98556025c92f40af8bf62062052c0af014a03220aad1b100e904e60bb9368817b1574331878a816f09cc0e58844812f17ec2fc8842800f02fc086809710d2060445b80b7000e014676988e0800f060448f8007063a007446680bd063a001c00e80b7012e22dc43480cf055604e40c5801d0c26394c12b8181060e2b2c3bd828f059e00ac6b480511116308a09cc097116e247c0c08869000e171418e85a7055604e407c874f0f4e082c285811f0aee2b1a05ece45109502de15580b7146e0c4a05bc2ab000e02dc00382ab017a062a07cc2ab031502f618e8e5304ae0af43098f3b04ea098c1498074812f001c04b82ab016f1d3c05e80f90371025e1558097146e0c74003874f003a005c72986130a16050408f889f1596431c1bc82e519c205b428182d50202045417b80b7102a015c4e24097863a001c15580970e9e02e605e81b91416052204bc31d000e184c1558e53003a095c3a7850b0282047c1bc82d7022e015c67080b8800f04341558007122a2a044254007821a247c0d682ab000e2454434874f116e06044708071012e221203ac2ab0e9d001e0d682ab1a0608fc0d6877b09a20c7415589b906761d3c47082eb046e18ac28e81b90292055416b850d00ea0c54014816b0966001a11fc1ad0556245444f92c50e9e078c11f813d110906b608682ab03160c74155817d03590d86292836086df18ac8bd436199de4d4a18ec217021908fe4c885c9047d0046008831c80c70044031403b802200ea16cc01105b10b6e00882da832700440c9416b802205aa017c011005d0cd60088aa8865b0044649432b802242320b3c01102cd067e008819e84e3004413843258022108211cc011047107de00881f6813b004404e430980221ff2170c01126290a060088280849f004412742dd80223e62169c0111be9029e00880a6858300448f042bf802249da155c0111a750a5e008919e81a7004406940cf8022033a14ac0111121032600880c885170044461403d802200f213fc011106d09ce00888ec84c300444a0425b802224ca124c01111b108d6008833484670044494422b80221a3a111c01110ad085e4898011036e37d40e441b7830206dc3b9936b0eee4c0210ac6b90f8a16ca0e9c011156e215a0dbc011036e01946fa80d90bd212940e9818a84234c74457420b8686)))) (q (q (ReplayFast.packedGroup 6 0x214c0479474822f000c2f485fb0be6441c42940d1974228e204bc91f00f6025c48a810916661fcc2fd80d11096000c003808f0089042603d8915000e1fcc2fc85fb109603fc6f280d081ff24ec0014097923e01ec0038915012e2ccc3f985e901a245ec07040d1800624542fc80d1239a26e204bc003000e2d2c07080070fe617a48bd809680f70604390807b126a06bc001807b000e312442c936d126903e60018a2d0b820544051407b80f60382072c003056e349c4b140bb80060adc92d80550d221eac2dd83cf0175032631480a701f6004c1768003014e004c31482b7139a1eac45683cb0896400c06485ba814f000c15b8629066501ee3f9807b0bd2001ca12917b01ca029a03dc0030fe617a40038c4901d245ec07c80030e4201ea07cc0030fe617a40038c4901d245ec3908183025503ae114885281d3025c4688611109d039606980d50676021c1a48884810f000c15b80cd0f56007c1d28d99141a021c7bd819902a20fb206acdc51371033600182b700360c8c61a92792225032e00182b7189218a40c1925b002639ac1e583f7047e3cb42dd8445058e2734064c6f704b102fe00182b71a4e1eac05f80c901462d6416c40c980062044241830a817f02fc16c40c58006312415b8d270f561a4400f83d9282239ac18c82d908ae077c1ef9135074902fe2168002814f001c3f98003114617ec2f9883f1892229a03ac003059a1494350400792260b4c03a8915019a001a03dc0c70e9d01d634b893480af04b449a400785a6001a01ec00300b2457415e82c3043d001e12d8697046500161288003821a21a40c080030366001c15580d5060e001402b803d00ea41dc3a78773193651e203ac0c90a3500f602b8005007a035400181b3055603e4062874f01ca0d0c4dc86d90b05015e00280d500ae01d403d80c50c16236c4638ed3008501ee03d80030366085c155861707fe1d3c285837880eb015c01e80d5000606cc10b85a700f6171415580a700ea0312053c07b007a035400181b3042e2e7434d8f911109015e00280030366085c03d8007055651ac3a78a0b0755001600280030366085c03d801d014d00160028777017e015c00181b3042e01ec00e88db0c163fda05fc00500ae001c3bb8942800b015c03d80030366085c00e803d01aa003400380bf000a03142f483010c160ca443e88970eb20cf407580151db2445a05fc94311b651fc4494057800606cc10b807b003a00f406a85a70b8a0aac062805700eb182c105887c80af1e8401e80d5060e000c0d982170b4e01ec2e280070556425c090888c807f0c047fb403d807e00f400181b300f6001c03a8155039e2e8201fc03f017e000c0d9821700f6007401e80070556015c3a780ff028e056c4e088da807f000c0d9821700f6007401e803e817f000c0d9821700f6007401e80cb000e0314180815f289900fe00382ab11f62b5c46a403d800606cc10b807b000e00fc08b80bf0c1a00f4084830118f6216201ec03f000606cc01e80bf0c16183410b807b00ea03a463d81b8822f00fc01e80030366085c03d80070f420314306860b01d204241808845099625bc40c4109a89a25d46208c94807f00f406580d5000e032201ec0030366085c03d800705560074084803d258a0c043058c95007e236a01ec109000601ec0038943007e00f412f4109800606cc10b807b003a001c0628301289a325434d8cba819705b406540f9800606cc00381a48197031408480cb0086000c0d9800d00f6001c155891f000a183407c811702ca06b208bc00303660552084c0cb00f6000c0d98217003a04cc51c40cb800606cc10b8007018a032c0e840e9800606cc00680e9021203e442c410980f633b44f1915900e903e61558ea481d301ec5e789e3118d035600380030366085c03d88bf018a182c457801d1162432c00181b3042e01ec00388bf018a182c457801d116218344208c751c962082065c04300f6001c17780d481933b4c474407b821a001c00182c5019201ec00181b3042e0d54001800703660aac01840c9800e212c13680c5800606cc05fc2ab258901ee00181b301f1000e001810c80af2ecc46440038302001c001807b00ae08640a18219036e0aac00e812a817b1e0c05cc55711c1029e0a080a680af015c1ad8869000602f407c805706b601ec43480070006123c6d381b718f6050a03dc00700f602e410c80bf0282032a05fc003017208640db807b00ae21a400380cb0a162bfc1948301107a212a05cc00300ae21a41ad80b9017b123c6d340b9817a015a053c007019501ee00182ab00f608640db8a0b031501ee02b8869000e000c7d58da7036e00742658a3080af001c053887100f6086414680570282000c155923f0bd2183417340a780f608640018da700ae0504155923f0bd22ad203dc0f900af003402b80a700f608646d3854d074501ee00181b7000e0aac03d8003036e015c00382ab258a0296505830080af001c00182ab00ae0a3410c8ced13c626dc08f809080af000c0db80070556015c03dc74f0286007405c40578006001c1558c75258a246430588cc80070604001805720ae01ea02bc00310d2015c48a80a507464a147fb405780ae21a40018007055601ec156882f017e046c1ae40bf86b6000c00382ab04020d9c28581491302047a03dc915149e001202bc86900ae) (q (ReplayFast.packedGroup 6 0x14408240ab800614940554105800603b66249456810b000c580822e80a3001c028895b0006031c2858007010a047c055cf69192211fc572408580061c84146863715ca12cc1e9823d0a8613842a98b2706ed01460408051000e02ac042882a81570ad4425408580060204006900f00fe32644f4891f0676291a040c003023e06e403f8c991b6e127c56d40518006142c31b8051027a2b9425983d3088100fe00182b902f22974676914d002a06fc8a5402d8006187415b8279076201ec0de8013139a320c113949f0101001e0c08085005a1c84003803f015605a401fc007010a0414076803f0e42241a076c0050006195406d80ec820b02140168721000e04140b580aa82fb05f43c1416b820a05ac01f829082d7000c042802d000e184c0c4803f0caa51f4067c0cf237a0f6a082c10502d302140168721000e0bec00186b5031504160038085020a02c416c4105820a05a401f80850e42001c85d85531472000c2858f6902b10416001808502d60414742416b8006001c0428169005a1c84a3e82fa82d3000c00380850c2606247298021020b016c15e940509bd02ae00192c50e9e17a4180850b08c22e8467581511681018e0018619291500fe01f81988083000c27184df0b6e274201fc003005a01040428007103a00fa02ac8590c22236a020c02d0152001c01680851ca6184c0c480210256005c02a8a388023000c02e86130b764c1c552812b15960c9c14e80411b42004403182a703610176001861303120adc02e80030c2616ec9838aa5017604640b48f67207206c49c880ab020a08ba0b4c0030c2616ec4e68b0d079e079435d80811375046600182b715961bec1a740bb80060adc09580170c2602ec1a68acb023104ae001861329150156001850b00aa0562058c613031210ec0ea80b081a3000c0298214810b04ac042936b005a1c847fb80d10db6056e4578605117104ae0958198815306e451c40798006187c165852500b201e4054939105a904ae001808526d61c843c282f91f4e00b409540d1912e18144504085805a1c840b4802d032e03440cb8085000600b4390874f0a1608440ad816b17623da20cbc197033300b41874197800e0214016872103f6000c3b986b70c3e2b2c72d8bdb0786033c71b92d1035206841344085805a1c84042816982ba4b12042c02d02d2065c5d08084832f00b400381fd0327000c30f839282d3001c016816903fa000c33a86b70c3e3cec5658bdb078600ac8df8ab882d3001c01681fd0c3e08dc56583b708e212d207ec003201e3f940bf8a5b0b324bd2042cbe7082d00b60038085005a007407e8007005a282c0c540fd9462000c003802d0b26062a016c085005a03f43908a39258a32a40fa89730a1e23d207ec02d000e1c841ff8a39258a142c0a485e919d500b600180850e4205a4016816f011100b601680fd010a1c8404d4169800e1c841ff852121460de207ec0850e42001c0448031800618945eb402d800603f4003808502d200740168193006228c207ec003010a05a407e8023008a0214390808902d2001c39c80e081fb000c07e8ff68327008c0c5c159147105a60018169010a001c0c58193032e000c115802d0c2e0b840f087ab161a28c41ff84cb280d064e001818b02d2064c33d8679139e01120c9c0030316064c0cbc0230089064e04280070e42090c044418b800605a40428721000e0074029808882d3062c02280850e42001c00e8089000e00741df81688317001c0c580030c2e526c58d85bc8317000c0428033031506461528e2c831735ec7fb4189a5f6000a0bec8b70aae0cda0b8d36b1f950586001817905720b7a042c007010a0384656804482bf000c35c82b714da242c86b81051fe22c7a0aac00304f204b407d861d056e13d40a38013049605820a3cbd700050206040822e825b000c30e82b709ea0ffc4f1800315960c9a042c0070762038203dc00304f2187415b84f5003a2f5c916822702ae07b412c403180060adc0428ffa800f06043908007006204b403d4143a58a1d3c2f4917b028104b60c08007025a1c844ea8914827f000c02c8414826f000c166805904d2054c69389cf145a0f6457d41359ff629b40018059162644ca096c721000e04b40184133959a2462096c0030e42001c2c98134800f001c0c040e587ea000a04bc0e50191001e00380970257047c51c4097800e01ee0708ff70bd201ec8bd804480db441c00140079fee025c03d80e10006001c021803b013a24542fc806d0b2606e44578a4310f901b62fd883f10820bf4036411b80060aec3e38ddd00b2052c1958f5d0213138c1e885b48183460c001409d80060aec021803b140d025e04b809d014317ec48a409d800601ec624884a8133000c0538022812f025c390809d0132030204ec721012e047c3a84099800601ec62480130e42001c021809902921d4204bc003059a01ec3908007012e008c04e8dd30d41027639081b90ea1025e3908c59018101ee03d8914811f000c285823705961f140a0827115ca047c06e8637264501ee6f48ff6801f000c536835b0f8a2e4c519806515ca028406e400783021c8404b81c30006025c390807b000e0424599800f02362224497809d157e142c0f5942514be023c090c8e50a3a20ba08dc003012e01ec0848b33001e1c8400389770fe6509466b85fb038a) (ReplayFast.packedGroup 6 0x44003828d010233b450a816502f2440452e815d08ba2e542f392c70092000c3e38ddd06563b52040c003002202140408593284a004c043c07128a10216001801300321ad40a082d3025101e62f9911a804f211415a88248027000c0038011004e02146928013027a02c403c828d01a6052406687ab018a021c07d910b0bd20c041ea8e18810f0974043840706761bec30b8a7d016631fa062c08500f205240038011004e0314025910b1326446a042c00300f2009c0088007010a008c06f9269179a210c14f887c81bf223414f8852810b001c1468085004e004448f80df03a2050403c945081ef000c3d5801b139d02160588079004e0044003828d123e02140a080dd92325144064c117223502160018d2b1fca01fc64c825303060cec0428124818b20cc15a8852816300440138d7b00f202c405fc149058102c600880271af6024403c801102f6000c48f8007051a008c695807f19320cec042ca7f13d101e6013800702d60604013801100f2021403a814105fd0216008802700f20c04042809182820b02042c003000e0a3413840798b0a000a024cba10581009e013806300220b4c03c81410122000c03c81410092004401181ff000e012403c814100220b4c0f4407985a6004403c815d031e004403c80ab02f501e60018049004e004401183bf018e07fa024c003004e004448f826b05a601240ae818f00060044013826b123e01240ae82d3078d01260019101067638540bc862507fa38c42f240278022001c0248027011a1c8402e8079284a063a03ccaf50005017618482a102cd009e00180490022034c03c9425023e017493c80cd139a009c061945101070f6406e80f8804f000c02e9279139a3b940248079023e0044a129011010a009c90a9451010a004405f82c3054609d40d8405d809201e408f805c80f3000c49d808080bb004403c4049800601240088033284a020435a805c810300440ce40498006004401994250092050404086b528a102060018049028200440198079a84a0b02024c003002200cca12808101565142016c1f902b50046003802d070e0044016803d92b6001a008c007005a0044065402f95ca000a008c02f007a0044024812b028206aca284049805e04ac0c0819326d60b4c0018c8b1f4d00f6001802d000e008c0654011800600b4003803d1a4a008c01780490c26062403a80b1139e1a0c16c80108093000c003802d007a3494011834b0092017606394508093000c003828d04e2349201ec007005a00f4046802f02560a3403c82d3046e187c02e8015032a463c09c8049016603b4062802b0e32020a062c4070a023dd413a40838166047c0b1850504ea10146f0823902022e1a024c0830006064c02982370256187c572807d009200ac2ee9051079a0b6406240838006064c02982370256187c57280490bba142416c82748093000c03e83c30e064b44041847b0092138a03ec6bb095e1c0a02ec02d007a00bc1d88003000e03b475783ff011a04ac02e822700fa040c07b8a8f05f20a0a02ec05d02c5023614a82a104fd017675783ff26d6017403e91c1054d01f64dd902880bb3abc9b591c1054900f6017803d123e187c02e807d19c20db202ec007051a01e402e818080f3000c0b98cf480bb000c09582370066187c0ca805d000e0a3403c89bb00560f0c71b866d02ee166421b8267029a0e140ed8eb480f3003403c84050786142434d8a5280f3000c16985991f4602f4164405d8c3e2b2a01ec079007900b60178007005a0a347f6838c80a3187c0ba40399a56084c22e8c3b00fe286c07e402d805e01448a48007051a00b404680c901620b6400180bb0c26062402e86910d060dd41918039115a3d9c0cd903906b21a549d381b0811b00b4025802f00a24524046815506963722046c02d009600bc028914902820232016c003005e001c1468d27005a394c3d5402d805e01448a481410232442c016834a82330b4c8a4808d84f20d2c91f4051923e00bc003828d04ba009c1a0802f011a001c028828d01be052408c834b22150466096802e81bf000c6958c371fca01fc19d8a7d0aee44a2046c61f13c608dc0464051876202048a4811901be4432017c051005e06a20d7c28b05360a520d6c28d018106a61c180068217430c287810b034b0ac442241a3905a0acc45c4037806e2312084c82f056622ea017c051000e00bc084819985160ac41114109800e0144017800900de212c15885fb11750416003821d0236041205ac1090169041608280098006001c10e82530426403c004845d18763c1a017c02f000e0a340d181410331068e0178051000e0a340d180c100e2001c91f942d16e2071a0d1c051000e00640e34199a47e030402741298006053c09440198032000a028c0510301065e390878a832320bc1508888827b216415a883881db21fc150882480a3014409e80ed0006001c0a08d25004603a490d413d80a2050439080ed020a025c09e4105828205a2076c00300a2050407640c585520eca028c0030e42001c02880c5020a3494011813c81972214150882a818b000c0288721000e0a3408280cb02d203140c88ff51cd60b64338813d0c5232020c8c721014e04f20b4c721217248fa065c10500a21c840b48335019604f20b5c84b056a20aa0b4c003020a01443908c99032204f6074923e820b))) (q (q (ReplayFast.packedGroup 6 0x468f9802d1471003e00182d10bd25274a16400982da0012003c0050eee000c0038005062200246a091ed01a6004401180c700e5001e0018009059a0014974831104ce1f9c2cc83cf1a8247b43418099178203a40039450801300143bb8003001e002400291ed01a60044011817a8023000c166831106a2287403b83a1022a081417b812302da099c0308598801f000c002800923da003c1a5805e801f000c002800923da008c7768279020d00260018005006647b40d5805e800f000c00291ed037100160018007051a00240078005043a019c00980110e420544772927905ba039c17c823503de01343b981cd002a00c464d9476806318ac036401585ea000a008c01100270014007800705160acc13f4011800e003c00281a30022052400982090c0a5142009c0030012003c00280110292001c0d18067043a091c08485ed28a10046003800f000a068c0088013041218148f94013800600440038005001e0024033821d048e01a40844011800a047c2858007001e0014033821d051a00240a080031c5645cc7dc911105c60a12002c005001e002402180070022004c4b081990e42005401a8049006200e40644035800a001c0078013002a00244b081990e42010c01a803101d200e606d817c806b000c003800f00260054042801103320024021828d0c523cb497d8411060900c60098007051a00440078961002a002404a8017940e000a00ac003000e003c009819912c20044146811b027e1a843e38ddd17a2005c2858153065608d48f9813b02220ef42dc83468027000c00886b50b260054009827304c22f3412440138006003c00a80110b261ad40038031041e004ca28860b10fa0a6c45740138026003c0038519100e0a6c43e40318006005400885930d6a0024135832f284a01ba014c00304d60086a1291f2802b00440d680068027003c90980068023001c00880090ee60cb4007819905a6241a008c007001e00440d782d300121dcc7e140118022004c0bd80110026057400782d300320892009c011001e00240098071285e1ae47854013800600243b98011001e1f1c6ee8019025e0afc195814102760f741d68035285a30340a291f3176e08ca008c00302de002412380e5002208cc12d85ed049d004600180090ee605bc363800f800e003c0b58007001e256c0098011001e002404e8141002a01cc0088009186e001c146802121ae2d8c18f4021802a00440078021022e032449740218012004404e81410026514200ac00f0012004404e81410026029c05d80e928a1004e0018011001e0024003828d00b243cc4ad800300ea04fc02c8a6d1ff603dc09b85b507b2010423a83b30bb60614014840e80230604007800712b6000c0048011001e29b403f814105e2000c0048a6d00fe0504008877304820cb42378013113a057a009c0030012010c7fd80b9001e001c146822104ca0be40cb4011801e002401e81350005003e0048007001e0044009808d01da0054001804308223f5200ac0070026003c0048043011a004407685570096081a009c009001e004400980150062000c0a880330bd250944b385bd1682270c192848102622734010933904620d7c5ee403180060044019805e802b000c0198013002205ea009c00300660044004811d1892079a008c003001e001c008827d0d6a31240c8818d19ae001c0468721031d00460078009000e0044068801321160e0400a8007001e004c1c0800900220344845808d0e72047c66540138006002400880d1006602ac0ae8090802300440094015800e02340a08cca8027001c00780ca8023004400780ab03020504045921a8023003c0048007011e00440c8808d00d20e02008c003001200cca16808f0581003e0018009000e0a34536800f002645ac0084013800600240078b93000e0a341ad8fab1a4e2b940088ee51276020c26b8391018500460088009001e000c7d58b9301160242008c00300123eac0078b930116001c146835b1f7229ac53682e30a160b02007c0030012001c146835b1f7229b47d5803300fe16d40079425028251440018a6d00fe05047d58033284a1ad4160400f800629ac61b802b0066003c624806504820f8c68b4009800e0a340088013002a08744b08031001200fc18080950072000a01fc03f0012001c009801512c20874018801100920e2c00684cb0216430ca28860d10820cfc3998a2f05dd00fe00a8013000e2254158883e8013001c009801512c200fc018801100920324004809582165142004c007002600540048960807f000c0038013002a25841c5821d002200fc12680070022004c00a8d7b0062042c1604085834a22c2024c8bf0562214a01fc199033e0ac41f040318006001c009801512c2087414680590f8e37740f9832b046a038c018813f21e6005c05a40318006001c0098015043a258402c819900220a3466f803f012a00c201fc003000e004c00a8961043a37743e381f3046a038c195805903320a342978ba709ca10fc018c4f50209005600180130022001c0248067002a00c413582870006001c009804900ce24ec01840158006001c009804900ce0a3401881511dca24ec93c82dd1be2016c00a92d1157608d2018c003000e004c024806700220b4c040910114ba00c422e8b9502ba00fc6e44081806e067c15981668093004c0d480030026) (ReplayFast.packedGroup 6 0x13c006c0050eee060400b80011fee0a34006801f01823494013821c803f00347fb8017001e000410e808700cd00461598832801f0a340008071000a010c02f804b1a4a01a47ac935901a100367fb828d002e00040028029001200340608d25043a004400f400d80523fdc146801700020014006821d00ce00f407f808500ca01549818082801b3fdc0048029098e005c0008005001a017c09e8d2506a20094008800f263e32ca014cff70e42005c00080050042349410e80690d2246540c74027800a010c000805700d202cc038809f14cd007e031804300ae0d4403480b3014e007c53390d5007e440c9ac81d7073e0bdc07a8060801f003c47d402580020014021805f00ae01a40598059018e0134013801f016a43ac01f80c301c6034c22d401f803e01040324021807a18ac06d85c30d22015403b4017830200143bb8001017e0b4c0008017004a00844138001000a010c02b80a706a2299c27481f0804b005c00482d3000200140108025104d008600b82d300020082012c04300d2015c053835114ce02b427482f701be0ce200bc091002200a400b82d3000200140159211008600e405d802f0152012c04e83cd080a0ecc34981a708a211d417286d3019e0e7c01280468057005c002803500ea01cc80e80ad067600ac2038dbb1c62247a014c03305a600040108033002e0b4c0008029000205849084033800202fc00b801100260004018910a8027001402180010c3e02ec017808f046e014c03e82e50026044a018c00102820ec408f4017802e00040b580d8804f000401388ef016e2392010c21d2589006e0008120802f024400d82d30002005c01080812589008600b8001000a008402e80d8804302a41a880210342031a00bc2d30002005c0089211006a00049628037039a19040844029823e0b0200bc0170002001411b80a9025e0044606802101b22edc1c0402180860d440624019811e032200bc01126d5004e63b805a80231dec002400180020602007c8f71202035c47c400780f203aa000c7210022002405e80110002008400b8019001d000600480110e4202f4000800f0042195404980a5000e005c00780210caa024c00940218012004439080bd000204ca00cc001000e195404980f28023005c3908007000200444b08019027e0bea00cc017000e00444b0872100020222008c017001e001c01880c1003205040084017800200840e88017001e0c84019800500de34ac03f80ad21c20cec1b2850914fe247a010c017001e00cc0038001018205940bd4017801e000400280a10092005c0a08021011600140078021000202840248017028235ec8f9402181420bcc0394017813202ac0378ced02fe055a007c0070002005c007802901e6014400b8001028203340104029801e005c0a08001000a1ddc07280dd002e050400080cd0051003e00b81410e42001c01d8b79002e050405c800e8077005c0a0803b00a20004045c13f05fd014600b81410002022c8f9403b8132005c0a0803d001d005e00290f100a200ec0738001000a003401980171a56247c19d877b264101460038001116e22141a180d48077039c00080b900a204fc01d80ef01460af42a98fcb0caa0252073c0050eee0396000819c800709ac00140e3871e000a06fc1230005036e5508002807700ec0014047808e000a068c42b0005033e11d8002819b164c00140c98776000a063c3a5000503161dc80028187096400140c1942a000a05dcae7000502e635a8002816b1eac00140b39ece000a058c255000502ae5e880028153206c00140a7a45a000a050cddd00050276968800281331f1c0014095945a000a029c0530005024ea3e8002811f2024001408d93b6000a042cee5000501de5cd800280eb29740014073a202000a038cff5000501be7f2800280d73d540014069943a000a032cf570005017e631800280b72a3c0014059941a000a02bc2b70005015602d800280a30164001404d84ca000a025c2670005012618b800280870c44001404182a6000a01fc14b000500f60a8800280730b2c00140358572000a019c2bb000500c616880028023000c003814f00210006000801b8eee0012007c003000e053ca1691f2800306040008031000e1c84007801b00aa0e2c962401b800600040028031001e00cc2f481890e42001c06786550d0605b49748345051a02a400d878280670024007800100de000c01d81b923e500c600182d10181008e42285fb11c9003e0018005000e00042c9800f12c2038401180010006164c50580a11095008e0018001000a001c2c9800f002725847fb400f80063cb41a24001800e000400782330332074a007c001001e0d2c02f80090002003c1a580130581006e00180070aa64574018401380060164002850b0282137c648847f05b62e6c1ee801b0c95003e00380010012003c4b08013195a0382009c0070375003e00780b9000a1dec0b8400f80060aec00280590f8e0a2466f8141024e0b7c0b44001830200040d58001001e017c00380190356050490d400f8002004c0f3800f000e006403740018012000448f80071226008c63a8031916e00b64798e0f1109008e1698383039100060018009000e053c209809304de01c40098b71286626fc10680570736003408781870af603c424682031bd2000200ac06b11c5004e00182d100a1)) (q (ReplayFast.packedGroup 4 0xc006834b1af6001c1d880030002002410e80e08013000c006834b1af600040038005008601ec69280311471000e00287770e42001c00080050012056402f800327c500260048001001605240078a39001a00040d185ff002222fa007c009001600040038149000a3c540ff400b801200340ae87210002002c007809b000e00342f48d90801f003400385e9028d002e006815d000e17a40028043017600e4054802f0032027406983f906fa462c22881b506d5002639080050012017c0038001000605649f14009800a1ddc0078009001a004c0ad80151646002a009c00f0002001c00481490e4205849f1400f8012000400380051e2a052439080cb0e9d002e0068001105a18144114009801200340d5800f000e0ec40b0800100ce002c016891e801f001c0c98012800f005c0068001000a001c13f825b0be617ec130822300be00841458b2304e5001e003943d0019001e00780070002007c10e8a39001a008c000801b0a3a02ba00fc00f000e1c84000801f08c24f8c00685e900da005a00fc017000a02c4000800702922794007c017000e003c0008044800f005c006801f284a0634003401f803e1c8400b800d00020014010821d028603a2012c0550d22025200fc721002e00342f48001000a017c00380e922f6025c6928142802f) (ReplayFast.packedGroup 2 0x10d0302000400180051a4a001c0c58008800b00240038005000205640018721004e0aba002c001000a001c004800d000600741808e5300d617a4012804b051a062a004c003000200240a4800b043a28e2005c003001200040a4800b1a4a28e2005c005000e00342f4800100ae299c27a808c8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438390 : (runProg 6 (evenMask 217) (s2438390,get4 s2438390 0) p2438390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  intro h48 h64 h112 h122 h123 h125 h173
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2438390 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3546,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1127 7),Z1783,Z2659⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,Z1365,(R u70 Z1950 70),Z2790⟩,⟨⟨(R u71 Z727 71),Z4131,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,(R (R Z2217 u105 105) u123 123),Z2907⟩,⟨Z942,Z1615,Z2398,Z3158⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4019,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1176,(R Z1825 u164 164),Z2681⟩,⟨⟨Z560,Z4083,Z560,Z560⟩,Z1385,(R u71 Z2003 71),Z2809⟩,⟨⟨(R u1 Z795 1),Z4147,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1518,Z2251,(R u57 Z2947 57)⟩,⟨Z978,Z1635,(R u57 Z2497 57),Z3211⟩⟩,⟨⟨⟨Z433,Z4035,Z433,Z433⟩,(R Z1215 u72 72),Z1846,Z2697⟩,⟨⟨Z607,Z4099,Z607,Z607⟩,Z1407,(R u57 Z2076 57),Z2841⟩,⟨⟨Z872,Z4163,Z872,Z872⟩,Z1540,Z2278,(R u57 Z3012 57)⟩,⟨Z999,Z1705,(R (R Z2592 u113 113) u122 122),Z3295⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4051,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1309,(R Z1901 u69 69),Z2760⟩,⟨⟨(R u70 Z670 70),(R (R Z4115 u48 48) u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1423,(R (R Z2167 u105 105) u122 122),Z2887⟩,⟨Z900,Z1571,(R Z2351 u48 48),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u6 Z1065 6),(R Z1744 u66 66),(R (R Z2642 u113 113) u123 123),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1144 71),(R Z1794 u67 67),Z2663⟩,⟨⟨(R Z521 u67 67),Z4071,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1373 u123 123),(R u7 Z1967 7),Z2794⟩,⟨⟨Z735,Z4135,Z735,Z735⟩,Z1496,(R (R Z2222 u105 105) u123 123),Z2911⟩,⟨(R Z949 u67 67),Z1619,Z2419,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4023,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1191,Z1829,Z2685⟩,⟨⟨Z564,Z4087,Z564,Z564⟩,Z1389,(R (R Z2033 u8 8) u48 48),Z2814⟩,⟨⟨(R u65 Z824 65),Z4151,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1523,Z2258,(R u57 Z2951 57)⟩,⟨Z982,Z1639,(R Z2562 u178 178),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z448,Z4039,Z448,Z448⟩,(R u57 Z1229 57),Z1850,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z613,Z4103,Z613,Z613⟩,Z1411,Z2121,Z2849⟩,⟨⟨Z878,Z4167,Z878,Z878⟩,Z1547,(R u125 Z2312 125),Z3052⟩,⟨Z1003,Z1721,Z2601,Z3303⟩⟩,⟨⟨⟨Z478,(R (R Z4055 u48 48) u112 112),Z478,Z478⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1914 6),Z2767⟩,⟨⟨(R u70 Z677 70),Z4119,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1427,Z2175,Z2893⟩,⟨Z907,Z1579,Z2372,(R Z3104 u122 122)⟩,⟨(R u70 Z1091 70),Z1749,Z2647,Z3376⟩⟩⟩,⟨⟨⟨⟨Z187,Z3823,Z187,Z187⟩,(R u71 Z1152 71),(R Z1798 u67 67),Z2667⟩,⟨⟨(R Z526 u67 67),Z4075,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1377,(R u71 Z1988 71),Z2801⟩,⟨⟨Z766,Z4139,Z766,Z766⟩,Z1508,Z2227,(R u57 Z2918 57)⟩,⟨Z953,Z1623,(R Z2429 u112 112),(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4027,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1200,Z1834,Z2689⟩,⟨⟨Z568,Z4091,Z568,Z568⟩,Z1393,Z2043,Z2821⟩,⟨⟨Z849,Z4155,Z849,Z849⟩,Z1529,Z2265,(R u57 Z2955 57)⟩,⟨Z987,(R u65 Z1679 65),(R Z2567 u178 178),(R u125 Z3240 125)⟩⟩,⟨⟨⟨Z454,Z4043,Z454,Z454⟩,Z1269,Z1879,(R u125 Z2735 125)⟩,⟨⟨(R Z628 u69 69),Z4107,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1415,(R Z2141 u170 170),Z2855⟩,⟨Z886,Z1561,(R Z2324 u105 105),(R Z3076 u188 188)⟩,⟨Z1035,Z1727,(R Z2618 u179 179),(R Z3313 u112 112)⟩⟩,⟨⟨⟨Z493,Z4059,Z493,Z493⟩,(R Z1343 u155 155),(R u70 Z1935 70),Z2780⟩,⟨⟨(R u7 Z703 7),Z4123,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1454 u61 61) u157 157),(R Z2193 u171 171),Z2898⟩,⟨Z926,Z1584,(R Z2378 u112 112),(R u125 (R u121 Z3138 121) 125)⟩,⟨(R u70 Z1099 70),Z1763,Z2651,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4015,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1158,Z1803,Z2677⟩,⟨⟨Z555,Z4079,Z555,Z555⟩,Z1381,(R u71 Z1997 71),Z2805⟩,⟨⟨(R (R Z787 u72 72) u112 112),(R (R Z4143 u48 48) u112 112),(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1513,Z2237,(R u57 Z2926 57)⟩,⟨(R Z974 u148 148),Z1628,(R Z2433 u112 112),Z3198⟩⟩,⟨⟨⟨Z422,Z4031,Z422,Z422⟩,(R Z1210 u72 72),Z1838,Z2693⟩,⟨⟨Z576,Z4095,Z576,Z576⟩,Z1403,(R (R Z2062 u72 72) u112 112),Z2837⟩,⟨⟨Z860,Z4159,Z860,Z860⟩,Z1533,(R Z2272 u112 112),(R u57 Z3002 57)⟩,⟨Z992,Z1696,Z2586,(R u125 Z3253 125)⟩⟩,⟨⟨⟨Z463,Z4047,Z463,Z463⟩,(R Z1293 u154 154),Z1889,Z2755⟩,⟨⟨(R u70 Z661 70),Z4111,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,Z2158,Z2866⟩,⟨(R Z895 u66 66),Z1566,Z2337,Z3096⟩,⟨(R Z1054 u69 69),Z1736,Z2627,Z3317⟩⟩,⟨⟨⟨Z504,Z4063,Z504,Z504⟩,(R Z1347 u155 155),(R u70 Z1944 70),Z2785⟩,⟨⟨(R u71 Z720 71),Z4127,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2201,Z2902⟩,⟨Z933,(R (R Z1609 u64 64) u160 160),Z2393,(R u125 (R u121 Z3148 121) 125)⟩,⟨Z1105,Z1775,Z2655,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3651,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1130 7),Z1784,Z2660⟩,⟨⟨Z513,Z4068,Z513,Z513⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1951 70),Z2791⟩,⟨⟨(R u71 Z729 71),(R (R Z4132 u48 48) u112 112),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,(R (R Z2219 u105 105) u123 123),Z2908⟩,⟨(R Z945 u67 67),Z1616,Z2399,(R (R (R Z3179 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4020,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1181,Z1826,Z2682⟩,⟨⟨Z561,Z4084,Z561,Z561⟩,Z1386,(R u71 Z2004 71),Z2810⟩,⟨⟨(R u1 Z804 1),Z4148,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,Z2252,(R u57 Z2948 57)⟩,⟨Z979,Z1636,(R u57 Z2499 57),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z434,Z4036,Z434,Z434⟩,(R u57 Z1220 57),Z1847,Z2698⟩,⟨⟨Z609,Z4100,Z609,Z609⟩,Z1408,(R u57 Z2078 57),Z2843⟩,⟨⟨Z873,Z4164,Z873,Z873⟩,Z1541,Z2280,(R u57 Z3013 57)⟩,⟨Z1000,Z1707,(R Z2593 u122 122),Z3297⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4052,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1312,(R Z1902 u69 69),Z2761⟩,⟨⟨(R u70 Z673 70),Z4116,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1424,(R (R Z2168 u105 105) u122 122),Z2888⟩,⟨Z902,Z1572,Z2360,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u6 Z1069 6),(R Z1745 u66 66),(R (R Z2644 u113 113) u123 123),Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3746,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1146 71),(R Z1795 u67 67),Z2664⟩,⟨⟨(R Z522 u67 67),Z4072,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1976 7),Z2796⟩,⟨⟨Z739,Z4136,Z739,Z739⟩,Z1497,Z2223,(R u57 Z2914 57)⟩,⟨(R Z950 u67 67),Z1620,Z2421,(R (R Z3183 u61 61) u190 190)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4024 u48 48) u112 112),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1194,Z1830,Z2686⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,Z1390,(R (R Z2035 u8 8) u48 48),Z2815⟩,⟨⟨(R u65 Z830 65),Z4152,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,Z2259,(R u57 Z2952 57)⟩,⟨Z984,Z1640,(R Z2563 u178 178),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z450,(R (R Z4040 u48 48) u112 112),Z450,Z450⟩,(R u57 Z1231 57),Z1851,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,Z1412,Z2130,Z2850⟩,⟨Z880,Z1549,(R u125 Z2316 125),(R (R Z3073 u64 64) u188 188)⟩,⟨Z1019,Z1722,Z2607,Z3305⟩⟩,⟨⟨⟨Z480,Z4056,Z480,Z480⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1918 6),Z2768⟩,⟨⟨(R u70 Z679 70),Z4120,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2181,Z2894⟩,⟨Z913,Z1581,Z2374,(R u125 (R u121 Z3132 121) 125)⟩,⟨(R u70 Z1093 70),Z1751,Z2648,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3854,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1153 71),Z1799,Z2674⟩,⟨⟨Z527,Z4076,Z527,Z527⟩,Z1378,(R u71 Z1991 71),Z2802⟩,⟨⟨Z768,(R (R Z4140 u48 48) u112 112),Z768,Z768⟩,Z1509,Z2231,(R u57 Z2920 57)⟩,⟨Z962,Z1624,(R Z2430 u112 112),(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4028,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1202,Z1835,Z2690⟩,⟨⟨Z569,Z4092,Z569,Z569⟩,Z1394,Z2049,Z2823⟩,⟨⟨Z854,Z4156,Z854,Z854⟩,Z1530,Z2269,(R u57 Z2956 57)⟩,⟨Z988,(R (R Z1687 u105 105) u113 113),Z2579,(R u125 Z3241 125)⟩⟩,⟨⟨⟨Z457,Z4044,Z457,Z457⟩,(R Z1290 u154 154),Z1880,(R Z2749 u113 113)⟩,⟨⟨Z633,Z4108,Z633,Z633⟩,Z1416,(R Z2142 u170 170),Z2856⟩,⟨Z889,Z1562,Z2329,(R (R Z3077 u64 64) u188 188)⟩,⟨Z1037,Z1730,(R Z2619 u179 179),(R Z3314 u112 112)⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4060,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1344 u155 155),(R u70 Z1938 70),Z2782⟩,⟨⟨(R u7 Z706 7),(R (R Z4124 u48 48) u112 112),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u125 Z1458 125),(R Z2194 u171 171),Z2899⟩,⟨Z928,Z1585,(R Z2379 u112 112),(R u125 (R u121 Z3142 121) 125)⟩,⟨(R u70 Z1100 70),(R Z1769 u3 3),Z2652,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4016,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,Z1808,Z2678⟩,⟨⟨Z556,Z4080,Z556,Z556⟩,Z1382,(R u71 Z1999 71),Z2806⟩,⟨⟨(R (R Z789 u72 72) u112 112),(R (R Z4144 u48 48) u112 112),(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1514,Z2238,(R u57 Z2927 57)⟩,⟨(R Z975 u148 148),Z1629,(R u57 Z2490 57),Z3199⟩⟩,⟨⟨⟨Z424,Z4032,Z424,Z424⟩,(R Z1212 u72 72),Z1839,Z2694⟩,⟨⟨Z577,Z4096,Z577,Z577⟩,Z1404,(R (R Z2063 u72 72) u112 112),Z2838⟩,⟨⟨Z863,Z4160,Z863,Z863⟩,Z1534,(R Z2274 u112 112),(R u57 Z3003 57)⟩,⟨Z993,Z1699,(R (R Z2588 u113 113) u122 122),(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z466,Z4048,Z466,Z466⟩,(R Z1294 u154 154),Z1890,Z2756⟩,⟨⟨(R u70 Z664 70),Z4112,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,Z2161,(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z896 u66 66),Z1567,Z2339,Z3097⟩,⟨(R Z1055 u69 69),(R Z1741 u66 66),Z2630,Z3319⟩⟩,⟨⟨⟨Z506,Z4064,Z506,Z506⟩,Z1353,(R u70 Z1946 70),Z2786⟩,⟨⟨(R u71 Z721 71),Z4128,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,Z2203,Z2903⟩,⟨Z935,(R (R Z1610 u64 64) u160 160),Z2394,(R u125 (R u121 Z3149 121) 125)⟩,⟨(R u7 Z1116 7),Z1777,Z2656,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1139 71),Z1786,Z2661⟩,⟨⟨Z516,(R (R Z4069 u48 48) u112 112),Z516,Z516⟩,(R (R Z1371 u89 89) u123 123),Z1952,Z2792⟩,⟨⟨(R u71 Z730 71),Z4133,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1492,(R (R Z2220 u105 105) u123 123),Z2909⟩,⟨(R Z947 u67 67),Z1617,Z2401,(R (R (R Z3180 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4021,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1184 u8 8),Z1827,Z2683⟩,⟨⟨Z562,Z4085,Z562,Z562⟩,Z1387,Z2005,Z2811⟩,⟨⟨(R u1 Z806 1),Z4149,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1520,Z2253,(R u57 Z2949 57)⟩,⟨Z980,Z1637,(R u57 Z2503 57),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z437,Z4037,Z437,Z437⟩,(R u57 Z1223 57),Z1848,Z2699⟩,⟨⟨Z610,Z4101,Z610,Z610⟩,Z1409,(R u57 Z2080 57),Z2844⟩,⟨⟨Z875,Z4165,Z875,Z875⟩,Z1543,(R u125 Z2305 125),(R u57 Z3014 57)⟩,⟨Z1001,Z1710,Z2594,Z3299⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4053,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1317 u89 89) u122 122),(R Z1903 u69 69),Z2762⟩,⟨⟨(R u70 Z674 70),Z4117,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1425,(R Z2169 u122 122),Z2889⟩,⟨Z903,Z1573,Z2361,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z1086 70),Z1746,(R Z2645 u123 123),Z3373⟩⟩⟩,⟨⟨⟨⟨Z141,Z3756,Z141,Z141⟩,(R u71 Z1148 71),(R Z1796 u67 67),Z2665⟩,⟨⟨(R Z524 u67 67),Z4073,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1375,(R u7 Z1977 7),Z2797⟩,⟨⟨Z745,Z4137,Z745,Z745⟩,Z1499,Z2225,(R u57 Z2916 57)⟩,⟨Z951,Z1621,Z2425,(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4025,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1196,Z1831,Z2687⟩,⟨⟨Z566,Z4089,Z566,Z566⟩,Z1391,Z2038,Z2817⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4153,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1526,Z2263,(R u57 Z2953 57)⟩,⟨Z985,(R u65 Z1670 65),(R Z2564 u178 178),(R (R Z3237 u61 61) u191 191)⟩⟩,⟨⟨⟨Z451,Z4041,Z451,Z451⟩,(R u57 Z1232 57),Z1852,(R u125 Z2728 125)⟩,⟨⟨Z619,(R (R Z4105 u48 48) u112 112),Z619,Z619⟩,Z1413,(R Z2138 u170 170),Z2853⟩,⟨Z882,Z1550,(R u125 Z2318 125),(R (R Z3074 u64 64) u188 188)⟩,⟨(R Z1025 u5 5),Z1724,(R Z2615 u179 179),Z3308⟩⟩,⟨⟨⟨Z481,Z4057,Z481,Z481⟩,(R Z1321 u122 122),(R u6 Z1921 6),Z2770⟩,⟨⟨Z682,Z4121,Z682,Z682⟩,(R (R Z1450 u61 61) u157 157),Z2188,Z2896⟩,⟨(R Z921 u3 3),Z1582,(R Z2376 u112 112),(R u125 (R u121 Z3136 121) 125)⟩,⟨(R u70 Z1095 70),Z1752,Z2649,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3866,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1155 71),Z1800,Z2675⟩,⟨⟨(R Z551 u140 140),Z4077,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1379,(R u71 Z1993 71),Z2803⟩,⟨⟨Z771,(R (R Z4141 u48 48) u112 112),Z771,Z771⟩,Z1510,Z2232,(R u57 Z2921 57)⟩,⟨Z964,Z1626,(R Z2431 u112 112),(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4029,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1204,Z1836,Z2691⟩,⟨⟨Z574,Z4093,Z574,Z574⟩,Z1395,(R (R Z2059 u72 72) u112 112),Z2824⟩,⟨⟨Z856,Z4157,Z856,Z856⟩,Z1531,(R Z2270 u112 112),(R u57 Z3000 57)⟩,⟨Z989,Z1693,Z2580,(R u125 Z3251 125)⟩⟩,⟨⟨⟨Z459,Z4045,Z459,Z459⟩,(R Z1291 u154 154),Z1883,Z2753⟩,⟨⟨(R u6 Z642 6),Z4109,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1417,Z2154,Z2858⟩,⟨(R Z892 u66 66),Z1563,Z2334,(R (R Z3078 u64 64) u188 188)⟩,⟨(R Z1051 u69 69),Z1731,(R Z2620 u179 179),(R Z3315 u112 112)⟩⟩,⟨⟨⟨Z501,Z4061,Z501,Z501⟩,(R Z1345 u155 155),(R u70 Z1940 70),Z2783⟩,⟨⟨(R u71 Z714 71),Z4125,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u125 Z1463 125),(R Z2195 u171 171),Z2900⟩,⟨Z929,Z1586,(R Z2381 u112 112),(R u125 (R u121 Z3143 121) 125)⟩,⟨(R u70 Z1102 70),Z1773,Z2653,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4017,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1168,(R Z1823 u164 164),Z2679⟩,⟨⟨Z557,Z4081,Z557,Z557⟩,Z1383,(R u71 Z2000 71),Z2807⟩,⟨⟨(R (R Z790 u72 72) u112 112),(R (R Z4145 u48 48) u112 112),(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1516,Z2239,(R u57 Z2928 57)⟩,⟨(R Z976 u148 148),Z1633,(R u57 Z2493 57),Z3200⟩⟩,⟨⟨⟨Z425,Z4033,Z425,Z425⟩,(R Z1213 u72 72),Z1840,Z2695⟩,⟨⟨Z578,Z4097,Z578,Z578⟩,Z1405,(R u57 Z2067 57),Z2839⟩,⟨⟨(R Z868 u2 2),Z4161,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1535,(R Z2275 u112 112),(R u57 Z3010 57)⟩,⟨Z995,Z1701,(R (R Z2589 u113 113) u122 122),Z3291⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4049,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1295 u154 154),Z1895,Z2758⟩,⟨⟨(R u70 Z667 70),Z4113,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R (R Z2164 u105 105) u122 122),(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z897 u66 66),Z1569,Z2346,Z3098⟩,⟨(R Z1056 u69 69),(R Z1742 u66 66),Z2639,Z3320⟩⟩,⟨⟨⟨Z507,Z4065,Z507,Z507⟩,Z1354,(R u70 Z1947 70),Z2787⟩,⟨⟨(R u71 Z723 71),Z4129,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1485,Z2205,Z2904⟩,⟨Z937,(R (R Z1612 u64 64) u160 160),Z2395,(R u125 (R u121 Z3150 121) 125)⟩,⟨(R u7 Z1122 7),Z1778,Z2657,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1142 71),Z1789,Z2662⟩,⟨⟨Z519,Z4070,Z519,Z519⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1965 7),Z2793⟩,⟨⟨(R u71 Z732 71),Z4134,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1494,(R Z2221 u123 123),Z2910⟩,⟨(R Z948 u67 67),Z1618,(R Z2404 u48 48),(R (R (R Z3181 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4022,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1187 u8 8),Z1828,Z2684⟩,⟨⟨Z563,Z4086,Z563,Z563⟩,Z1388,Z2023,Z2812⟩,⟨⟨(R u65 Z821 65),Z4150,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1522,Z2257,(R u57 Z2950 57)⟩,⟨Z981,Z1638,Z2541,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z440,Z4038,Z440,Z440⟩,(R u57 Z1226 57),Z1849,Z2700⟩,⟨⟨Z612,Z4102,Z612,Z612⟩,Z1410,Z2117,Z2845⟩,⟨⟨Z876,Z4166,Z876,Z876⟩,Z1544,(R u125 Z2310 125),(R u57 Z3015 57)⟩,⟨Z1002,Z1720,Z2595,Z3301⟩⟩,⟨⟨⟨Z474,Z4054,Z474,Z474⟩,(R (R Z1318 u89 89) u122 122),Z1905,Z2764⟩,⟨⟨(R u70 Z676 70),Z4118,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1426,Z2170,Z2892⟩,⟨Z905,Z1578,Z2362,(R Z3103 u123 123)⟩,⟨(R u70 Z1089 70),Z1748,(R (R Z2646 u113 113) u123 123),Z3375⟩⟩⟩,⟨⟨⟨⟨Z161,Z3757,Z161,Z161⟩,(R u71 Z1150 71),(R Z1797 u67 67),Z2666⟩,⟨⟨(R Z525 u67 67),Z4074,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1376,(R u7 Z1978 7),Z2800⟩,⟨⟨Z751,Z4138,Z751,Z751⟩,Z1500,Z2226,(R u57 Z2917 57)⟩,⟨Z952,Z1622,Z2427,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4026,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1198,Z1833,Z2688⟩,⟨⟨Z567,Z4090,Z567,Z567⟩,Z1392,Z2040,Z2819⟩,⟨⟨Z845,Z4154,Z845,Z845⟩,Z1528,Z2264,(R u57 Z2954 57)⟩,⟨Z986,(R u65 Z1673 65),(R Z2565 u178 178),(R u125 Z3239 125)⟩⟩,⟨⟨⟨Z453,Z4042,Z453,Z453⟩,(R u57 Z1234 57),(R Z1874 u5 5),Z2729⟩,⟨⟨(R Z627 u69 69),Z4106,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1414,(R Z2140 u170 170),Z2854⟩,⟨Z884,Z1553,(R u125 Z2322 125),(R (R Z3075 u64 64) u188 188)⟩,⟨Z1031,Z1725,(R Z2616 u179 179),(R Z3311 u112 112)⟩⟩,⟨⟨⟨Z484,Z4058,Z484,Z484⟩,Z1322,(R u6 Z1925 6),Z2771⟩,⟨⟨(R u7 Z701 7),Z4122,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1451 u61 61) u157 157),(R Z2191 u171 171),Z2897⟩,⟨Z925,Z1583,(R Z2377 u112 112),(R u125 (R u121 Z3137 121) 125)⟩,⟨(R u70 Z1097 70),Z1754,Z2650,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3868,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1156 71),Z1801,Z2676⟩,⟨⟨Z554,Z4078,Z554,Z554⟩,Z1380,(R u71 Z1994 71),Z2804⟩,⟨⟨Z777,(R (R Z4142 u48 48) u112 112),Z777,Z777⟩,Z1512,Z2233,(R u57 Z2922 57)⟩,⟨(R Z973 u148 148),Z1627,(R Z2432 u112 112),(R u125 Z3194 125)⟩⟩,⟨⟨⟨Z421,Z4030,Z421,Z421⟩,Z1207,Z1837,Z2692⟩,⟨⟨Z575,(R (R Z4094 u48 48) u112 112),Z575,Z575⟩,Z1402,(R (R Z2061 u72 72) u112 112),Z2833⟩,⟨⟨Z858,Z4158,Z858,Z858⟩,Z1532,(R Z2271 u112 112),(R u57 Z3001 57)⟩,⟨Z990,Z1695,Z2583,(R u125 Z3252 125)⟩⟩,⟨⟨⟨Z460,Z4046,Z460,Z460⟩,(R Z1292 u154 154),Z1884,Z2754⟩,⟨⟨(R u6 Z653 6),Z4110,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,Z2156,Z2859⟩,⟨(R Z894 u66 66),Z1565,Z2335,Z3095⟩,⟨(R Z1053 u69 69),Z1733,Z2626,(R Z3316 u112 112)⟩⟩,⟨⟨⟨Z503,Z4062,Z503,Z503⟩,(R Z1346 u155 155),(R u70 Z1941 70),Z2784⟩,⟨⟨(R u71 Z717 71),Z4126,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1475 u89 89),(R Z2196 u171 171),Z2901⟩,⟨Z931,Z1587,Z2382,(R u125 (R u121 Z3144 121) 125)⟩,⟨(R u70 Z1103 70),Z1774,Z2654,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4018,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1170,(R Z1824 u164 164),Z2680⟩,⟨⟨Z558,(R (R Z4082 u48 48) u112 112),Z558,Z558⟩,Z1384,(R u71 Z2002 71),Z2808⟩,⟨⟨(R (R Z791 u72 72) u112 112),(R (R Z4146 u48 48) u112 112),(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1517,Z2243,(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨(R Z977 u148 148),Z1634,(R u57 Z2496 57),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z431,Z4034,Z431,Z431⟩,(R Z1214 u72 72),Z1841,Z2696⟩,⟨⟨Z579,Z4098,Z579,Z579⟩,Z1406,(R u57 Z2070 57),Z2840⟩,⟨⟨(R Z870 u2 2),Z4162,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1538,Z2276,(R u57 Z3011 57)⟩,⟨Z998,Z1704,(R (R Z2591 u113 113) u122 122),Z3294⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4050,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1306,(R Z1900 u69 69),Z2759⟩,⟨⟨(R u70 Z668 70),Z4114,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1422,(R (R Z2166 u105 105) u122 122),Z2886⟩,⟨Z898,Z1570,Z2348,(R (R Z3099 u122 122) u123 123)⟩,⟨Z1057,(R Z1743 u66 66),(R (R Z2641 u113 113) u123 123),Z3321⟩⟩,⟨⟨⟨Z510,Z4066,Z510,Z510⟩,Z1356,(R u70 Z1949 70),Z2788⟩,⟨⟨(R u71 Z726 71),Z4130,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,Z2214,Z2906⟩,⟨Z939,Z1614,Z2396,(R u125 Z3155 125)⟩,⟨(R u7 Z1126 7),Z1780,Z2658,Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438390 ok2438390)
