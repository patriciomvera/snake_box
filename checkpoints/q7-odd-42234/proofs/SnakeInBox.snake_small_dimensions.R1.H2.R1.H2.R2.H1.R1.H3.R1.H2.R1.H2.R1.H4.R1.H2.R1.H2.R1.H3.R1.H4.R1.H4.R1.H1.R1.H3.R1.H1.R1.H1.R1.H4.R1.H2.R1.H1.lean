import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 811059) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 3359103) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021021) (lf 6510157849)) (node (node (lf 1695889) (lf 70927023841377) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 14362001415) (lf 1417261) (lf 1417261)) (lf 141300197744825) (lf 140202699579551)) (node (node (lf 88520954912905) (lf 3277089) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691421747) (lf 126454038577176) (lf 3691421747) (lf 3691421747)) (lf 1646665) (lf 66527500509225)) (node (node (lf 10671579287) (lf 3457357) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974297) (lf 125357211287616) (lf 101717107974297) (lf 101717107974297)) (lf 7449862223) (lf 139104127639725))) (node (node (node (lf 873787397950718084) (lf 141303956185273) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 11275378728) (lf 1384489) (lf 1384489)) (lf 35738356211743) (lf 122610245001371)) (node (node (lf 1712273) (lf 141304224751809) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 16912449543) (lf 12685025453) (lf 12685025453)) (lf 4765294659) (lf 7181459523)) (node (node (lf 102815008792731) (lf 3195179) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363446580124630417428) (lf 128654135607336) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1044949476249731208) (lf 136904835899561)) (node (node (lf 106113677893785) (lf 3490145) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184537) (lf 139651399532616) (lf 136902151184537) (lf 136902151184537)) (lf 132505178579145) (lf 69826438291535))) (node (node (node (lf 1368199) (lf 14020102025499227553852) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 1089632) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117051) (lf 8389402717)) (node (node (lf 3557007381) (lf 3416479) (lf 3557007381) (lf 3557007381)) (node (lf 7449600047) (lf 13422362641) (lf 7449600047) (lf 7449600047)) (lf 6778593349) (lf 15638241445)) (node (node (lf 6241361947) (lf 3473719) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579116744491030) (lf 136351522422836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 129207314768067) (lf 61030076801099)) (node (node (lf 93469629776035) (lf 3457387) (lf 93469629776035) (lf 93469629776035)) (node (lf 103916399583387) (lf 138553095848026) (lf 103916399583387) (lf 103916399583387)) (lf 761925) (lf 140203773485263))) (node (node (node (lf 1286277) (lf 14093889002893577404478) (lf 1286277) (lf 1286277)) (node (lf 10994520702001000833058) (lf 1187847) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751483038) (lf 53332690034719)) (node (node (lf 100615582834835) (lf 3260687) (lf 100615582834835) (lf 100615582834835)) (node (lf 11215908654132681342992) (lf 16643981329) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 56630151012419) (lf 130857454854342)) (node (node (lf 14832607389) (lf 3375425) (lf 14832607389) (lf 14832607389)) (node (lf 31339772715033) (lf 105565599039546) (lf 31339772715033) (lf 31339772715033)) (lf 14027432133) (lf 68726792478821)) (node (node (lf 99517413531813) (lf 3375481) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221977629) (lf 16108011622) (lf 35738221977629) (lf 35738221977629)) (lf 712777) (lf 132507057856689)))) (node (node (node (node (lf 548883) (lf 2040037) (lf 548883) (lf 548883)) (node (lf 100617059377319) (lf 3473791) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472877) (lf 52233044189259)) (node (node (lf 1433759) (lf 70927023611969) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 786439) (lf 7315234859) (lf 7315234859)) (lf 141300197728441) (lf 6510338141)) (node (node (lf 828746454143238280) (lf 3522851) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959873587) (lf 138548666662936) (lf 3959873587) (lf 3959873587)) (lf 128106595147973) (lf 128108608659657)) (node (node (lf 14966579351) (lf 3375445) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184567) (lf 136352327729216) (lf 136902151184567) (lf 136902151184567)) (lf 16040730831) (lf 139104396091597))) (node (node (node (lf 303109) (lf 8389615707) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582308) (lf 12214902838) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 34638576148527) (lf 120960977551514)) (node (node (lf 1812127763) (lf 1157564759124410560) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 10200743953) (lf 15906349229) (lf 15906349229)) (lf 6644392003) (lf 55531981545509)) (node (node (lf 120409073885339) (lf 3178801) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685090997) (lf 139649252048936) (lf 12685090997) (lf 12685090997)) (lf 58829979639883) (lf 132506789159081)) (node (node (lf 1335331) (lf 3424613) (lf 1335331) (lf 1335331)) (node (lf 1531963) (lf 126458199326806) (lf 1531963) (lf 1531963)) (lf 712787) (lf 132507192090855))) (node (node (node (lf 110512261243017) (lf 17249050861) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 15436128358) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117039) (lf 8389369933)) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 14630469649) (lf 16040468655) (lf 16040468655)) (lf 125907571876035) (lf 61029942616163)) (node (node (lf 6241361941) (lf 3277113) (lf 6241361941) (lf 6241361941)) (node (lf 104465954168982) (lf 105565330604086) (lf 104465954168982) (lf 104465954168982)) (lf 1679437) (lf 109412288176133265261609002)) (node (node (lf 55528894275619) (lf 3342701) (lf 55528894275619) (lf 55528894275619)) (node (lf 855787295844155546) (lf 15704342624) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 9372026984762366017742))) (node (node (node (lf 1679533) (lf 141304358887647) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 11274616839) (lf 102815948431523) (lf 102815948431523)) (lf 35738356260913) (lf 69825364451415)) (node (node (lf 118209782161559) (lf 3277077) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783081) (lf 17046683665) (lf 106114751783081) (lf 106114751783081)) (lf 118210990497987) (lf 1071984270166769830)) (node (node (lf 4228128799) (lf 3522881) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542169) (lf 12483035194) (lf 35737953542169) (lf 35737953542169)) (lf 15906480325) (lf 68726792478765)) (node (node (lf 8412490009117514285188) (lf 3473785) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570810925) (lf 16108044394) (lf 68723570810925) (lf 68723570810925)) (lf 8120967255) (lf 141303419314353)))) (node (node (node (node (lf 1335429) (lf 1876149) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 1089543) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697948) (lf 104576584825608357357961290)) (node (node (lf 1187857) (lf 70926620958785) (lf 1187857) (lf 1187857)) (node (lf 4094009381) (lf 15435874311) (lf 4094009381) (lf 4094009381)) (lf 141300197630113) (lf 106390194929471084095471648)) (node (node (lf 32437673631771) (lf 3227943) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840787) (lf 102265856147496) (lf 3959840787) (lf 3959840787)) (lf 128106595147913) (lf 132506789404841)) (node (node (lf 53330676293663) (lf 3359067) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288703145) (lf 119860189937736) (lf 106115288703145) (lf 106115288703145)) (lf 14966972615) (lf 9298226494919463764140))) (node (node (node (lf 1351813) (lf 8523833403) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678565896) (lf 12885991488) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216705567) (lf 53332555817037)) (node (node (lf 82814444134824463330082835) (lf 3162371) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719399) (lf 12080021521) (lf 3288719399) (lf 3288719399)) (lf 13624729795) (lf 13134568226422340206660)) (node (node (lf 120409073868947) (lf 3375413) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 109963242962996) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416455883) (lf 8855486620552901755048)) (node (node (lf 2886000675) (lf 3408231) (lf 2886000675) (lf 2886000675)) (node (lf 34638576115739) (lf 138552827412566) (lf 34638576115739) (lf 34638576115739)) (lf 6107619411) (lf 140203907735783))) (node (node (node (lf 237585) (lf 16980484317) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 1966213) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866551) (lf 138553297944780)) (node (node (lf 1237015) (lf 3195149) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 15301640209) (lf 12819226791) (lf 12819226791)) (lf 8412634141899923931268) (lf 13208364209916567371846)) (node (node (lf 10537361557) (lf 3473723) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 12214599734) (lf 1515577) (lf 1515577)) (lf 6241755205) (lf 130307900137643)) (node (node (lf 55528894341157) (lf 3482023) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026805) (lf 17046683744) (lf 35738222026805) (lf 35738222026805)) (lf 12617996332616565440534) (lf 9372026984762097385646))) (node (node (node (lf 647185) (lf 140754603065566) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 12214255623) (lf 129204361715875) (lf 129204361715875)) (lf 96718788228421268288241696) (lf 69825364418591)) (node (node (lf 6715326495144419672198) (lf 3277079) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 100065759117336) (lf 132503030833321) (lf 132503030833321)) (lf 127008023060679) (lf 57731273498697)) (node (node (lf 6375596059) (lf 3162439) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119897) (lf 16107651130) (lf 66524279119897) (lf 66524279119897)) (lf 5436465227) (lf 13429788191944845393964)) (node (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (node (lf 106115557187765) (lf 16644964472) (lf 106115557187765) (lf 106115557187765)) (lf 8120885273) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597575) (lf 1693423836756508728) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1187973) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356244535) (lf 104576584825607806998102042)) (node (node (lf 663569) (lf 141304358969585) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 1966087) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595480224) (lf 6778806307)) (node (node (lf 50031738707987) (lf 3424553) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 119858042454056) (lf 33538661834773) (lf 33538661834773)) (lf 936859236700815496) (lf 136905372803301)) (node (node (lf 87045020344130017658339344) (lf 3318163) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614280873) (lf 128656283091016) (lf 136901614280873) (lf 136901614280873)) (lf 1712209) (lf 61030076833871))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 14362386518) (lf 101716705222823) (lf 101716705222823)) (lf 96114251522628260181950494) (lf 8389369947)) (node (node (lf 84672462880915) (lf 3227907) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243499) (lf 12482723857) (lf 4228243499) (lf 4228243499)) (lf 55530236715075) (lf 13134568226422339960868)) (node (node (lf 1286173) (lf 3522869) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835947558) (lf 125356405981236) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 129207314784459) (lf 1925227)) (node (node (lf 87650737709102135901454371) (lf 3228009) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 94905178115550791936065562) (lf 126458467762266) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 679957) (lf 140203907735727))) (node (node (node (lf 9887797121271134814212) (lf 2089087) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 16912523388) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833759) (lf 1826911)) (node (node (lf 47832446984211) (lf 3326221) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 15704342545) (lf 1450033) (lf 1450033)) (lf 1630279) (lf 13208364209366475784230)) (node (node (lf 12684894365) (lf 3309885) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136309) (lf 16107618358) (lf 66524279136309) (lf 66524279136309)) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 99517145063587) (lf 3473779) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860085) (lf 136354743648356) (lf 68723570860085) (lf 68723570860085)) (lf 14430027926) (lf 132507192074417))) (node (node (node (lf 647199) (lf 1153061708313116862) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 12885426183) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421881) (lf 122610245099679)) (node (node (lf 88520954929301) (lf 3277083) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855234388183685070992) (lf 117657945423896) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127008023109831) (lf 57731273269289)) (node (node (lf 10805829787) (lf 3162443) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 109964048269376) (lf 66524279021593) (lf 66524279021593)) (lf 6375989323) (lf 132507057873069)) (node (node (lf 56628540153895) (lf 3441021) (lf 56628540153895) (lf 56628540153895)) (node (lf 103916399665325) (lf 139654620758136) (lf 103916399665325) (lf 103916399665325)) (lf 991305) (lf 1007715))))) (node (node (node (node (node (lf 286727) (lf 679987) (lf 286727) (lf 286727)) (node (lf 96218610196643) (lf 3383707) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138605) (lf 8120967193)) (node (node (lf 1302663) (lf 70927023841345) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 14362402902) (lf 3288703019) (lf 3288703019)) (lf 106115691323553) (lf 1004422578034032798)) (node (node (lf 6789122479188201341064) (lf 3359011) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 128653061865496) (lf 3959857203) (lf 3959857203)) (lf 7047028807) (lf 13282196222757233557544)) (node (node (lf 12819095707) (lf 3178833) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297269) (lf 126456722931776) (lf 136901614297269) (lf 136901614297269)) (lf 14027448523) (lf 139104396091621))) (node (node (node (lf 1089541) (lf 140754200363192) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 12080021509) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956087) (lf 122060556427466)) (node (node (lf 1204243) (lf 141304224686273) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 16912539772) (lf 15906250925) (lf 15906250925)) (lf 5033730115) (lf 7181459491)) (node (node (lf 120407194837147) (lf 3244331) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464594523139899412) (lf 16107503656) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1663051) (lf 128108474212521)) (node (node (lf 725166411895472272) (lf 3514795) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 136901614182553) (lf 119861129461846) (lf 136901614182553) (lf 136901614182553)) (lf 941365585509941392) (lf 69826438291503))) (node (node (node (lf 1630343) (lf 14020102025499227422780) (lf 1630343) (lf 1630343)) (node (lf 101716168319113) (lf 15301640197) (lf 101716168319113) (lf 101716168319113)) (lf 106115691372719) (lf 6510321693)) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 13422960712) (lf 11879702699) (lf 11879702699)) (lf 6778626117) (lf 128108474179749)) (node (node (lf 4093911069) (lf 3522871) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091735) (lf 138550545711156) (lf 105015777091735) (lf 105015777091735)) (lf 981897982156300482) (lf 61030076801067)) (node (node (lf 1351717) (lf 3539307) (lf 1351717) (lf 1351717)) (node (lf 105015911211163) (lf 139652607492186) (lf 105015911211163) (lf 105015911211163)) (lf 761877) (lf 140203773485231))) (node (node (node (lf 1417349) (lf 14093889002893577273406) (lf 1417349) (lf 1417349)) (node (lf 10994736874783114616866) (lf 1187975) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371810785588483047582) (lf 69825498701911)) (node (node (lf 118207768879251) (lf 3293455) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526761) (lf 16644186232) (lf 97318524526761) (lf 97318524526761)) (lf 98530627489893313900199942) (lf 130857454854310)) (node (node (lf 8117414157133615939732) (lf 3408193) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136297) (lf 109963645616186) (lf 66524279136297) (lf 66524279136297)) (lf 14832771277) (lf 59930565189709)) (node (node (lf 125905692598437) (lf 3408249) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311925) (lf 136354877866086) (lf 68723839311925) (lf 68723839311925)) (lf 991319) (lf 141303419347153)))) (node (node (node (node (lf 548899) (lf 2039989) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 3506559) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472861) (lf 51133398278171)) (node (node (lf 1695903) (lf 70926889590881) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 1106016) (lf 3288703013) (lf 3288703013)) (lf 106115557105825) (lf 53332690051105)) (node (node (lf 828750302635278472) (lf 3178789) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3691405347) (lf 139648178307096) (lf 3691405347) (lf 3691405347)) (lf 110514274869385) (lf 128108608659625)) (node (node (lf 14966841503) (lf 3424597) (lf 14966841503) (lf 14966841503)) (node (lf 101717107875993) (lf 138551351017536) (lf 101717107875993) (lf 101717107875993)) (lf 13893198023) (lf 139104396091565))) (node (node (node (lf 565253) (lf 8389615675) (lf 565253) (lf 565253)) (node (lf 89464347790445215167578120) (lf 12482723845) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 34638576148511) (lf 122060489179290)) (node (node (lf 5570224147) (lf 1157564759124345024) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486564) (lf 10201735192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97322144410151951708749891) (lf 59930430971973)) (node (node (lf 102815008776339) (lf 3244337) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058213) (lf 100067638165556) (lf 12685058213) (lf 12685058213)) (lf 58829979607107) (lf 136904835670185)) (node (node (lf 2617548835) (lf 3457381) (lf 2617548835) (lf 2617548835)) (node (lf 34638710399027) (lf 128657222615126) (lf 34638710399027) (lf 34638710399027)) (lf 745555) (lf 140203907735787))) (node (node (node (lf 6198790635083801870468) (lf 17249050845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 15704342533) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117023) (lf 8389369885)) (node (node (lf 99516339658901) (lf 3178761) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 14630920282) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 61029942616103)) (node (node (lf 6241624093) (lf 3359035) (lf 6241624093) (lf 6241624093)) (node (lf 101167352037526) (lf 109963377180726) (lf 101167352037526) (lf 101167352037526)) (lf 5436448843) (lf 109412288176132714901618730)) (node (node (lf 29140078370853) (lf 3285391) (lf 29140078370853) (lf 29140078370853)) (node (lf 103366643761306) (lf 1966176) (lf 103366643761306) (lf 103366643761306)) (lf 6376054855) (lf 9372026984762366017710))) (node (node (node (lf 918828892453732484) (lf 141304358887615) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 11275395112) (lf 129204227498147) (lf 129204227498147)) (lf 70922862583857) (lf 69825364451407)) (node (node (lf 118208171532435) (lf 3162391) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 17046839422) (lf 132503030849705) (lf 132503030849705)) (lf 127007083520195) (lf 130857387475110)) (node (node (lf 6375612447) (lf 3547567) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023605) (lf 125356808634426) (lf 66524816023605) (lf 66524816023605)) (lf 15906611405) (lf 68726792429645)) (node (node (lf 8412526037914533249156) (lf 3506553) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570810909) (lf 136355146301546) (lf 68723570810909) (lf 68723570810909)) (lf 6510272537) (lf 141303419117745)))) (node (node (node (node (lf 1597573) (lf 138555109966004) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 1106053) (lf 127005875298467) (lf 127005875298467)) (lf 9298010295745849426076) (lf 104576584825608357357961242)) (node (node (lf 139273) (lf 141304359002361) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 15436144742) (lf 7315234853) (lf 7315234853)) (lf 7121298999747529801888) (lf 6913040483)) (node (node (lf 32437539397651) (lf 3309863) (lf 32437539397651) (lf 32437539397651)) (node (lf 92484965266054652776169490) (lf 105564391079976) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128107132035269) (lf 136904835915977)) (node (node (lf 35736342732825) (lf 3391835) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703129) (lf 13422559304) (lf 106115288703129) (lf 106115288703129)) (lf 16040714439) (lf 9298240007367613317292))) (node (node (node (lf 1613957) (lf 8255266907) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 13422362629) (lf 97318121824421) (lf 97318121824421)) (lf 69823216672815) (lf 68725987057755)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 12080783412) (lf 4228259887) (lf 4228259887)) (lf 111063963566275) (lf 13134568226422340206628)) (node (node (lf 837756402579759250) (lf 3391797) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (lf 129206509478091) (lf 9150634525732254580904)) (node (node (lf 3422871587) (lf 3424615) (lf 3422871587) (lf 3422871587)) (node (lf 94905178124558541550665770) (lf 139652339056726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6107586627) (lf 132507192058063))) (node (node (node (lf 368657) (lf 16980484285) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 16643981317) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866543) (lf 121510666272924)) (node (node (lf 30238247673875) (lf 3244301) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 15302008932) (lf 16040452263) (lf 16040452263)) (lf 1026930679425286276) (lf 13208364209916567371814)) (node (node (lf 12684861595) (lf 3522875) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558581) (lf 125356540198966) (lf 35737953558581) (lf 35737953558581)) (lf 7315497029) (lf 131407411765419)) (node (node (lf 88253503491431971867082756) (lf 3359091) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311931) (lf 126459138850916) (lf 68723839311931) (lf 68723839311931)) (lf 122609976533143) (lf 9372022478413690945710))) (node (node (node (lf 253959) (lf 140754603065534) (lf 253959) (lf 253959)) (node (lf 129205167055019) (lf 12214919222) (lf 129205167055019) (lf 129205167055019)) (lf 96718788228421268288176160) (lf 105784551419033653416149022)) (node (node (lf 7895918115861830975622) (lf 3162395) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 102264782405656) (lf 132504104607917) (lf 132504104607917)) (lf 118211393151171) (lf 57731273498665)) (node (node (lf 4228112407) (lf 3211591) (lf 4228112407) (lf 4228112407)) (node (lf 35737953443865) (lf 136351925076026) (lf 35737953443865) (lf 35737953443865)) (lf 6376005711) (lf 132507057873125)) (node (node (lf 30239321546787) (lf 3375485) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557187757) (lf 16913399932) (lf 106115557187757) (lf 106115557187757)) (lf 794697) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335443) (lf 17249018089) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 10200743941) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356244511) (lf 122610379350219)) (node (node (lf 1187977) (lf 141304358969537) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 1966215) (lf 12684992683) (lf 12684992683)) (lf 9445602264933327044768) (lf 7181492323)) (node (node (lf 10404224882845128286226) (lf 3457321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 29140480991253) (lf 11275075624) (lf 29140480991253) (lf 29140480991253)) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 87046200935750735069642768) (lf 3342687) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614280857) (lf 16107765832) (lf 136901614280857) (lf 136901614280857)) (lf 12396576851988690042896) (lf 61030076833839))) (node (node (node (lf 581639) (lf 70926889492541) (lf 581639) (lf 581639)) (node (lf 97318121824393) (lf 14630469637) (lf 97318121824393) (lf 97318121824393)) (lf 106115691405495) (lf 68725718605901)) (node (node (lf 1220629) (lf 3260675) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 12483436602) (lf 7449468971) (lf 7449468971)) (lf 55530505150531) (lf 15906709733)) (node (node (lf 2214830107) (lf 3359031) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947542) (lf 126455917625396) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 120410416439491) (lf 61030211084331)) (node (node (lf 11208532131) (lf 3359083) (lf 11208532131) (lf 11208532131)) (node (lf 94905178124557991190806554) (lf 128657491050586) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6241804357) (lf 140203773485287))) (node (node (node (lf 1286289) (lf 70927023595583) (lf 1286289) (lf 1286289)) (node (lf 58827026554915) (lf 17046683653) (lf 58827026554915) (lf 58827026554915)) (lf 7084410014100092207262) (lf 53332690034775)) (node (node (lf 47832447049751) (lf 3162383) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416622121) (lf 15704662122) (lf 35737416622121) (lf 35737416622121)) (lf 56629748359235) (lf 131407277777095)) (node (node (lf 14832378013) (lf 3277119) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558569) (lf 136351656640566) (lf 35737953558569) (lf 35737953558569)) (lf 13758980293) (lf 129758144315562)) (node (node (lf 99517413499043) (lf 3506547) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570860077) (lf 138553766936676) (lf 68723570860077) (lf 68723570860077)) (lf 122060220711062) (lf 141303419363537))) (node (node (node (lf 9961593105864873607174) (lf 140203706269886) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 12886007872) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691421873) (lf 140202699612367)) (node (node (lf 84122774184073) (lf 3391773) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 119856968712216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7896134315035445444742) (lf 66527500738633)) (node (node (lf 10805829783) (lf 3195211) (lf 10805829783) (lf 10805829783)) (node (lf 94300641436780481776779288) (lf 117660629778496) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 7449731147) (lf 139104127639781)) (node (node (lf 56628540137507) (lf 3473789) (lf 56628540137507) (lf 56628540137507)) (node (lf 103916399665309) (lf 139654889193596) (lf 103916399665309) (lf 103916399665309)) (lf 598041) (lf 1007699))))) (node (node (node (node (node (lf 548871) (lf 1666398938913718322) (lf 548871) (lf 548871)) (node (lf 100616656707747) (lf 3408255) (lf 100616656707747) (lf 100616656707747)) (lf 106115557138589) (lf 8120770585)) (node (node (lf 1433735) (lf 70927023808609) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 14630469639) (lf 3020251173) (lf 3020251173)) (lf 141300197744801) (lf 1144036915530023070)) (node (node (lf 720660063086346376) (lf 3424547) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187619) (lf 16107372568) (lf 3557187619) (lf 3557187619)) (lf 4899528713) (lf 132506789404901)) (node (node (lf 14966579355) (lf 3211601) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719529) (lf 128655746220096) (lf 106115288719529) (lf 106115288719529)) (lf 14027448519) (lf 132507057823949))) (node (node (node (lf 73733) (lf 8523849851) (lf 73733) (lf 73733)) (node (lf 31338833174565) (lf 12080685108) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956079) (lf 999920078253801626)) (node (node (lf 1543675923) (lf 141303956250817) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 17046683655) (lf 12684992677) (lf 12684992677)) (lf 5033746499) (lf 1876069)) (node (node (lf 102814874558611) (lf 3260715) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608667668) (lf 136350717116456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979623499) (lf 136905372803273)) (node (node (lf 864779649745649808) (lf 3375461) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9150449853405433495704) (lf 14362083414) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1080978823360118928) (lf 13503516619794991923246))) (node (node (node (lf 1122313) (lf 14020088513050138345532) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 15301910628) (lf 128105521160357) (lf 128105521160357)) (lf 106115691372703) (lf 68725987057741)) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 14362001425) (lf 11879702695) (lf 11879702695)) (lf 97926681079912863791333380) (lf 1062977070777794724)) (node (node (lf 6241394717) (lf 3178809) (lf 6241394717) (lf 6241394717)) (node (lf 105015642742935) (lf 139650057355316) (lf 105015642742935) (lf 105015642742935)) (lf 1053955576194228418) (lf 58830516477995)) (node (node (lf 29139809902627) (lf 3178861) (lf 29139809902627) (lf 29139809902627)) (node (lf 104466222637226) (lf 15301640288) (lf 104466222637226) (lf 104466222637226)) (lf 565269) (lf 140203773452495))) (node (node (node (lf 1417373) (lf 14093889002892771967038) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 10200743943) (lf 102816082665643) (lf 102816082665643)) (lf 9371806279240076607646) (lf 69825498701903)) (node (node (lf 100615985504407) (lf 3326223) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783085) (lf 16912449553) (lf 106114751783085) (lf 106114751783085)) (lf 98531217821735768226848774) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3440961) (lf 1302559) (lf 1302559)) (node (lf 66524279136281) (lf 117660227125306) (lf 66524279136281) (lf 66524279136281)) (lf 15906513101) (lf 59930565189677)) (node (node (lf 125906229502117) (lf 3424633) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311917) (lf 138553901154406) (lf 68723839311917) (lf 68723839311917)) (lf 712729) (lf 141303419347121)))) (node (node (node (node (lf 9518817198302440767492) (lf 2072805) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875314855) (lf 3539327) (lf 127005875314855) (lf 127005875314855)) (lf 7084401006900703232156) (lf 51133398212635)) (node (node (lf 1695919) (lf 70926889590849) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 15301640199) (lf 4094042157) (lf 4094042157)) (lf 141300197728433) (lf 8657838175)) (node (node (lf 828750302635262088) (lf 3227941) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3691405331) (lf 98967321215016) (lf 3691405331) (lf 3691405331)) (lf 128107132035271) (lf 136905372803303)) (node (node (lf 8191210140627843104918) (lf 3408215) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297257) (lf 139650862661696) (lf 136901614297257) (lf 136901614297257)) (lf 14966972619) (lf 9298240007368016167116))) (node (node (node (lf 1122437) (lf 8523833451) (lf 1122437) (lf 1122437)) (node (lf 89464347826474012186542088) (lf 12483338298) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823216705591) (lf 1810525)) (node (node (lf 3422773267) (lf 1157564758855909568) (lf 3422773267) (lf 3422773267)) (node (lf 1433647) (lf 11274616849) (lf 1433647) (lf 1433647)) (lf 13356277955) (lf 59930430971941)) (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685058197) (lf 102266661453876) (lf 12685058197) (lf 12685058197)) (lf 12175256455500821782594) (lf 9150666052579048063176)) (node (node (lf 2885984291) (lf 3539301) (lf 2885984291) (lf 2885984291)) (node (lf 33539064487963) (lf 16107880534) (lf 33539064487963) (lf 33539064487963)) (lf 680003) (lf 132507192090831))) (node (node (node (lf 7379382255801213173892) (lf 17249050813) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 15704563818) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309487) (lf 139103053766861)) (node (node (lf 810733704834072708) (lf 3227913) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226795) (lf 786449) (lf 12819226795) (lf 12819226795)) (lf 125907840344261) (lf 61029808365607)) (node (node (lf 85837127663781805736280084) (lf 3391803) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855785096552431766) (lf 117659958689846) (lf 855785096552431766) (lf 855785096552431766)) (lf 5167996997) (lf 131407546245323)) (node (node (lf 55528357437477) (lf 3309935) (lf 55528357437477) (lf 55528357437477)) (node (lf 104466155389082) (lf 16643981408) (lf 104466155389082) (lf 104466155389082)) (lf 52232641470535) (lf 8855513644349823500462))) (node (node (node (lf 253969) (lf 141304358756543) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 12080021511) (lf 129205167038635) (lf 129205167038635)) (lf 96716463925156082222497824) (lf 69825364451359)) (node (node (lf 118209782145171) (lf 3211543) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 92369177608216) (lf 132504104607919) (lf 132504104607919)) (lf 118211393167559) (lf 1908841)) (node (node (lf 2080595991) (lf 3490115) (lf 2080595991) (lf 2080595991)) (node (lf 31339638497305) (lf 126456320278586) (lf 31339638497305) (lf 31339638497305)) (lf 8707854109071898132676) (lf 68726792429613)) (node (node (lf 8412526040113556504708) (lf 3539321) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 95507501207548606221221916) (lf 138554169589866) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8120885321) (lf 9445818464107210014928)))) (node (node (node (node (lf 1204359) (lf 2039929) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 1187845) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808193998979228) (lf 104576584825608357357895706)) (node (node (lf 270353) (lf 141304359002353) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 15704342535) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595545776) (lf 7181475939)) (node (node (lf 50031738724379) (lf 3375401) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 109962437656616) (lf 1482805) (lf 1482805)) (lf 128106595131529) (lf 136904835915945)) (node (node (lf 53330676293661) (lf 3440987) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184565) (lf 125357748158536) (lf 136902151184565) (lf 136902151184565)) (lf 16040845519) (lf 1957999))) (node (node (node (lf 73735) (lf 8255266875) (lf 73735) (lf 73735)) (node (lf 101716168335525) (lf 13422862408) (lf 101716168335525) (lf 101716168335525)) (lf 69823216672799) (lf 53332555816989)) (node (node (lf 10403094675) (lf 3195139) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 12214255633) (lf 7449485359) (lf 7449485359)) (lf 1613893) (lf 13134550210374361710628)) (node (node (lf 981871590655615122) (lf 3424565) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307680295) (lf 119858847760436) (lf 34638307680295) (lf 34638307680295)) (lf 120410282221763) (lf 9150666052579047833768)) (node (node (lf 3422904355) (lf 3457383) (lf 3422904355) (lf 3422904355)) (node (lf 94905178124558541550665754) (lf 14630518874) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107586579) (lf 132507192058031))) (node (node (node (lf 630801) (lf 16980353213) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 16644087928) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 138553297944732)) (node (node (lf 30238650343447) (lf 3260685) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 15435874321) (lf 16040583343) (lf 16040583343)) (lf 1026932878448541828) (lf 13208337187768711561254)) (node (node (lf 14832345243) (lf 3178813) (lf 14832345243) (lf 14832345243)) (node (lf 31339772813353) (lf 126456051843126) (lf 31339772813353) (lf 31339772813353)) (lf 7315628109) (lf 130857723322570)) (node (node (lf 88255274378863047984037892) (lf 3391859) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064504365) (lf 128658162139236) (lf 33539064504365) (lf 33539064504365)) (lf 14899929286) (lf 141303419363565))) (node (node (node (lf 647175) (lf 140754602934462) (lf 647175) (lf 647175)) (node (lf 129205167022243) (lf 12482723847) (lf 129205167022243) (lf 129205167022243)) (lf 96718788228421268019740704) (lf 122610245099727)) (node (node (lf 7896026205551422750854) (lf 3195163) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607913) (lf 105563317338136) (lf 132504104607913) (lf 132504104607913)) (lf 127007486173379) (lf 66527500755017)) (node (node (lf 6375596055) (lf 3227975) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023593) (lf 138550948364346) (lf 66524816023593) (lf 66524816023593)) (lf 7449747535) (lf 139104396091627)) (node (node (lf 56627600613411) (lf 3391869) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557187741) (lf 17047617662) (lf 106115557187741) (lf 106115557187741)) (lf 991329) (lf 9445818464106941382832)))) (node (node (node (node (lf 1597587) (lf 17249018041) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447494) (lf 10201636888) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823350956091) (lf 122610379350171)) (node (node (lf 1319057) (lf 141304358904001) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 16643981319) (lf 15906218155) (lf 15906218155)) (lf 9445602263833815416992) (lf 6913024067)) (node (node (lf 10404368998033204142098) (lf 3522857) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 125355600674856) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1044945627757707400) (lf 132506789388457)) (node (node (lf 88521357631641) (lf 3375457) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115288604825) (lf 136352864600136) (lf 106115288604825) (lf 106115288604825)) (lf 114912858317001) (lf 69826438324303))) (node (node (node (lf 1122439) (lf 68726792364093) (lf 1122439) (lf 1122439)) (node (lf 101716168335497) (lf 14630821978) (lf 101716168335497) (lf 101716168335497)) (lf 106115691405487) (lf 68725718605853)) (node (node (lf 3556941843) (lf 3326211) (lf 3556941843) (lf 3556941843)) (node (lf 4228243495) (lf 12885426193) (lf 4228243495) (lf 4228243495)) (lf 6778560579) (lf 130307766132933)) (node (node (lf 1946378261) (lf 3408183) (lf 1946378261) (lf 1946378261)) (node (lf 11437233557518980268054) (lf 128654940913716) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 129206509461699) (lf 59930565173323)) (node (node (lf 11476967587) (lf 3391851) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559979) (lf 16107913306) (lf 105016045559979) (lf 105016045559979)) (lf 6241804309) (lf 131407411994831))) (node (node (node (lf 1417361) (lf 69826438225983) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 17046741118) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588751548590) (lf 53332690034767)) (node (node (lf 84023517438318590189256710) (lf 3211535) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416605737) (lf 1966097) (lf 35737416605737) (lf 35737416605737)) (lf 56630151028807) (lf 128108608413863)) (node (node (lf 12684861589) (lf 3309887) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558553) (lf 138550679928886) (lf 35737953558553) (lf 35737953558553)) (lf 14832738507) (lf 130857655943338)) (node (node (lf 125905692565667) (lf 3539315) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860061) (lf 139653278580836) (lf 68723570860061) (lf 68723570860061)) (lf 122060220711062) (lf 141303419363505))) (node (node (node (lf 1302673) (lf 2105473) (lf 1302673) (lf 1302673)) (node (lf 1053944578930204834) (lf 13422362631) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115691421857) (lf 140202699612319)) (node (node (lf 88520954929289) (lf 3178785) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855301943827497287824) (lf 10201333784) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8486430125394151096454) (lf 66527500738601)) (node (node (lf 12819112095) (lf 3244363) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719541) (lf 119859653066816) (lf 106115288719541) (lf 106115288719541)) (lf 6375989319) (lf 130307900350669)) (node (node (lf 56628540203047) (lf 3506557) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021045) (lf 991257) (lf 1007667))))) (node (node (node (node (node (lf 286739) (lf 2072825) (lf 286739) (lf 286739)) (node (lf 127004935774371) (lf 3441023) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472885) (lf 1794139)) (node (node (lf 1695879) (lf 70927023808577) (lf 1695879) (lf 1695879)) (node (lf 4094009387) (lf 14630838362) (lf 4094009387) (lf 4094009387)) (lf 106115557171377) (lf 1144036915261587614)) (node (node (lf 828750302635278484) (lf 3457315) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3557187603) (lf 136349643374616) (lf 3557187603) (lf 3557187603)) (lf 114912455614661) (lf 136904835916005)) (node (node (lf 12819095703) (lf 3342673) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719513) (lf 16107700288) (lf 106115288719513) (lf 106115288719513)) (lf 14966989007) (lf 132507057823917))) (node (node (node (lf 172037) (lf 8389615723) (lf 172037) (lf 172037)) (node (lf 89462576903014139050622984) (lf 12214255621) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823350956063) (lf 122060556427418)) (node (node (lf 1812111379) (lf 1157564759124410608) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 17046757502) (lf 15906218149) (lf 15906218149)) (lf 5570617411) (lf 59930162520101)) (node (node (lf 120407060603027) (lf 3309867) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447589) (lf 138549740404776) (lf 103916265447589) (lf 103916265447589)) (lf 58829174300739) (lf 136905372803241)) (node (node (lf 864779649745617040) (lf 3391845) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9150449853405299277976) (lf 125358687682646) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1080978823360086160) (lf 13503584176538449985582))) (node (node (node (lf 79791760533807327459983364) (lf 14020102025498287898684) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521225897) (lf 15435874309) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117047) (lf 68725987057693)) (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 14362484822) (lf 12819243183) (lf 12819243183)) (lf 112713432342723) (lf 1892455)) (node (node (lf 4093878293) (lf 3211577) (lf 4093878293) (lf 4093878293)) (node (lf 104465954168998) (lf 102266795671606) (lf 104465954168998) (lf 104465954168998)) (lf 1053962173398212802) (lf 109412288176133265261609034)) (node (node (lf 55528088969251) (lf 3309933) (lf 55528088969251) (lf 55528088969251)) (node (lf 104466222637210) (lf 15435874400) (lf 104466222637210) (lf 104466222637210)) (lf 1531274456344330260) (lf 140203773452463))) (node (node (node (lf 1679517) (lf 14093884496544365527102) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 10201653272) (lf 129204361732267) (lf 129204361732267)) (lf 1581121) (lf 69825498701855)) (node (node (lf 118208171548823) (lf 3522835) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849709) (lf 16912621692) (lf 132503030849709) (lf 132503030849709)) (lf 113812943986883) (lf 127558852591782)) (node (node (lf 2214846491) (lf 3473729) (lf 2214846491) (lf 2214846491)) (node (lf 35737953542185) (lf 119859250413626) (lf 35737953542185) (lf 35737953542185)) (lf 14832738501) (lf 68726792478797)) (node (node (lf 6641602578041397330052) (lf 3449251) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723839311901) (lf 139653412798566) (lf 68723839311901) (lf 68723839311901)) (lf 6510272585) (lf 141303419314385)))) (node (node (node (node (lf 1204357) (lf 2072757) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 57349) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697964) (lf 52232909905995)) (node (node (lf 927837191354318982) (lf 70926889394241) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315267629) (lf 15301927012) (lf 7315267629) (lf 7315267629)) (lf 141300197728417) (lf 6510338081)) (node (node (lf 1269787) (lf 3211559) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 100066832859176) (lf 3959840803) (lf 3959840803)) (lf 114912455614601) (lf 132506789404873)) (node (node (lf 1318945) (lf 3473751) (lf 1318945) (lf 1318945)) (node (lf 136901614297241) (lf 117661166649416) (lf 136901614297241) (lf 136901614297241)) (lf 16040714443) (lf 9298240007368016167084))) (node (node (node (lf 1220741) (lf 8523833435) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582280) (lf 12885426181) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705583) (lf 6510321755)) (node (node (lf 5570256915) (lf 1157563659344281792) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 11275477032) (lf 3288719403) (lf 3288719403)) (lf 13624713411) (lf 59930162274341)) (node (node (lf 120409073901723) (lf 3195187) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148056213) (lf 105565196386356) (lf 12148056213) (lf 12148056213)) (lf 12175328513094859710530) (lf 9150666052579048063144)) (node (node (lf 6644080675) (lf 3359079) (lf 6644080675) (lf 6644080675)) (node (lf 34638576115755) (lf 136353804124246) (lf 34638576115755) (lf 34638576115755)) (lf 679955) (lf 132507192090799))) (node (node (node (lf 7379454313395251101828) (lf 141304224653533) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 1966085) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309471) (lf 139103053766813)) (node (node (lf 810733705035423876) (lf 3178765) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16040452267) (lf 1187936) (lf 16040452267) (lf 16040452267)) (lf 918844288368394372) (lf 61029808136231)) (node (node (lf 10805813403) (lf 3440955) (lf 10805813403) (lf 10805813403)) (node (lf 104465886920854) (lf 119858981978166) (lf 104465886920854) (lf 104465886920854)) (lf 7315497035) (lf 131407546245291)) (node (node (lf 55528894308389) (lf 3342703) (lf 55528894308389) (lf 55528894308389)) (node (lf 1548349) (lf 16912449632) (lf 1548349) (lf 1548349)) (lf 52232641372183) (lf 9372026984762365821102))) (node (node (node (lf 385041) (lf 140203773386943) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 12080701492) (lf 102816082649251) (lf 102816082649251)) (lf 96718788228421268288241712) (lf 69825364418639)) (node (node (lf 118209782210711) (lf 3227927) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 98966247473176) (lf 106114751766697) (lf 106114751766697)) (lf 127007486189767) (lf 66527500755045)) (node (node (lf 4228112411) (lf 3178821) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119913) (lf 128655343566906) (lf 66524279119913) (lf 66524279119913)) (lf 1695823) (lf 13429720636300764741676)) (node (node (lf 8412526040113757855876) (lf 3187075) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 95509714830349899919622172) (lf 139653681234026) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 5839069209) (lf 9445818464107210014896)))) (node (node (node (node (lf 1335431) (lf 8658034793) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 1089553) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1564735) (lf 104576584816600607743361050)) (node (node (lf 401425) (lf 141304359002305) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 15704580202) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545760) (lf 6778806339)) (node (node (lf 50031738740763) (lf 3408169) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579221) (lf 117659019165736) (lf 31339638579221) (lf 31339638579221)) (lf 1044949476249747652) (lf 128108608430249)) (node (node (lf 53330676293657) (lf 3490139) (lf 53330676293657) (lf 53330676293657)) (node (lf 101716973658265) (lf 126457259802696) (lf 101716973658265) (lf 101716973658265)) (lf 8781650092566125297862) (lf 69826438324327))) (node (node (node (lf 188423) (lf 8255135803) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 14362001413) (lf 128104447402149) (lf 128104447402149)) (lf 96111964126363120197550110) (lf 6241869901)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 12215001142) (lf 3154468903) (lf 3154468903)) (lf 42336097181763) (lf 13134568224772871192612)) (node (node (lf 981886983952629915) (lf 3473717) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93694038668630720082395158) (lf 12080382004) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 129206375243971) (lf 9150666052578913616040)) (node (node (lf 6644129827) (lf 3539303) (lf 6644129827) (lf 6644129827)) (node (lf 94905178124558541550600218) (lf 125358956118106) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 680005) (lf 140203907735759))) (node (node (node (lf 368669) (lf 1153060608667254972) (lf 368669) (lf 368669)) (node (lf 32438747504683) (lf 16912449541) (lf 32438747504683) (lf 32438747504683)) (lf 140200551833775) (lf 138553297830044)) (node (node (lf 47832447000599) (lf 3293453) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 15436226662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026932878649892996) (lf 13208364209916567142438)) (node (node (lf 10805813397) (lf 3277117) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813337) (lf 128655075131446) (lf 31339772813337) (lf 31339772813337)) (lf 100344827939109294114947140) (lf 130857723322538)) (node (node (lf 95119098552483) (lf 3424627) (lf 95119098552483) (lf 95119098552483)) (node (lf 33539064504349) (lf 16107995236) (lf 33539064504349) (lf 33539064504349)) (lf 14899929238) (lf 141303419363561))) (node (node (node (lf 385055) (lf 1153061708313116862) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 12483354682) (lf 837765199746654370) (lf 837765199746654370)) (lf 96718788228420168508112928) (lf 140202699612375)) (node (node (lf 1253401) (lf 3244315) (lf 1253401) (lf 1253401)) (node (lf 7084346957107568115856) (lf 109961363914776) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127008023044291) (lf 66527500754985)) (node (node (lf 6375858207) (lf 3342663) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023577) (lf 139650460008506) (lf 66524816023577) (lf 66524816023577)) (lf 5302214727) (lf 132507057873101)) (node (node (lf 56628003282983) (lf 3416479) (lf 56628003282983) (lf 56628003282983)) (node (lf 139101174472891) (lf 138555109113976) (lf 139101174472891) (lf 139101174472891)) (lf 794649) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597603) (lf 16712016057) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 11274616837) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356211759) (lf 121510733373595)) (node (node (lf 1450129) (lf 141304224751857) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 16644104312) (lf 11879686309) (lf 11879686309)) (lf 1597507) (lf 6913024035)) (node (node (lf 10404369013426501148690) (lf 3162411) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11363464596172608782356) (lf 126455112319016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1044949476249747592) (lf 136904835899593)) (node (node (lf 106113677910169) (lf 3408225) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184553) (lf 138551887888456) (lf 136902151184553) (lf 136902151184553)) (lf 132505178595529) (lf 69826438324271))) (node (node (node (lf 1237127) (lf 14020102025499227553884) (lf 1237127) (lf 1237127)) (node (lf 128105521160359) (lf 786437) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405471) (lf 6510321741)) (node (node (lf 3556974613) (lf 3350935) (lf 3556974613) (lf 3556974613)) (node (lf 7449468967) (lf 12886089792) (lf 7449468967) (lf 7449468967)) (lf 55530505183301) (lf 15638241477)) (node (node (lf 4093878299) (lf 3424567) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835849238) (lf 16107601972) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314800843) (lf 59930565173291)) (node (node (lf 11476983971) (lf 3441003) (lf 11476983971) (lf 11476983971)) (node (lf 105016045559963) (lf 136354072559706) (lf 105016045559963) (lf 105016045559963)) (lf 5570600981) (lf 131407411994799))) (node (node (node (lf 1679505) (lf 14093889002893577404510) (lf 1679505) (lf 1679505)) (node (lf 58827831861283) (lf 139271) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588751548574) (lf 69825498701915)) (node (node (lf 87421443301523) (lf 3244303) (lf 87421443301523) (lf 87421443301523)) (node (lf 11215841098488869093392) (lf 1966225) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 56630687899719) (lf 131407143297191)) (node (node (lf 14832345237) (lf 3350935) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023607) (lf 139650191573046) (lf 66524816023607) (lf 66524816023607)) (lf 15906480331) (lf 1941613)) (node (node (lf 125906229436579) (lf 3252619) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738221977645) (lf 128658296356966) (lf 35738221977645) (lf 35738221977645)) (lf 794711) (lf 141303419347177))) (node (node (node (lf 1433745) (lf 70927023841401) (lf 1433745) (lf 1433745)) (node (lf 1053944579064422562) (lf 13422878792) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691389105) (lf 140202699579599)) (node (node (lf 101715631349911) (lf 3211553) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827363070096) (lf 125354526933016) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8486466157489704943750) (lf 57731139051561)) (node (node (lf 14966595743) (lf 3342667) (lf 14966595743) (lf 14966595743)) (node (lf 101717107974313) (lf 12885688384) (lf 101717107974313) (lf 101717107974313)) (lf 7449731143) (lf 139104127639757)) (node (node (lf 88858040197222780681601030) (lf 3539325) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100906021037) (lf 8120967241) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x269435a4ca7805600a46534d078f121fda4f2c78913c934162238cc29a07306449a4d018d261b4267fc6930da933f621d834899f708343714cf988a20f1a67bc66310c533d64d3891699e719fc678c7c510e133be27886e099db217c500899c99d70b440474ce99266258a673c57510bd25564aa83ee926727dc4994ce5940221824d3c9f7134d27963c5806a922b30cc48a49618f2e1b6249dc93b14062582461c8c313c923ce4f788f299c7062c2314ce190c6160443048dd80f6047446e88f593e223d266fc2f5093533761fe83c692370f4c42148c5918a246a66dc8051262280c4e94cd98cea335e29f862a99ab0fdc1e34cd38f6221ca668c843199f278c4fac9f713e933365008930999708341a54cc9986624c2460c8c11361331e32f8862998b19642eb4cc386fa0d22660c6790bb932fe17a849c997b15043154cbb918e24e265cc7b110e132de204806a996b0dfc1a54cb389b21762658c9ab126d32be4f08a0194062802656c9af13c132ae33b85dc995318cc4214ca78d261ad2488c9df122132961d9894b9192252a651c70f0f621ba2650c029004e0c8264fc4f10bb1327627886e692eb277c4ba4c9b8d362012636cc6d1265326647c89259396249264bc30307b20c7264ac87f1031324e180835503f20c8436a8c91926226be50189ae991f130435a4c8d8d261aca645c2af04c131be2c98c6e991309d43ae4c87840e1c543734c858f521d72641c87f10c1320634a87610e8d31fe34a876118c21d1c63ec9f318f7280c4dd4c6f85aa023a635c89910e131861f188831081304e34a874a90df21bc5e48827105a2f3c5e88c1318de21bc5e48833176a20b45e88a8b159e31842298c13104e31ac5e74c738abe18a260fc229135e280c48a4c1390de2f244168bd118262a2c5678833176a31843dc8bca9827307c4378bc9105a2f444198bb5159e2a2c6098c730b1e188a609c86f179220b45e88827179e304c43a4c7984ca0f22639c45508a6023a60fc86f1792209c5e78833176a19345678a410c9e01ac1ff8a8b18e60f141e38265025e307c0474c7390de2f244198bb5159e20b45e88a8b08aa114c0478c6118e531de3db8c75912a21c2639c827179e20b45e88c1310e21edc5e54c71934e31b64fb89e298cf2bf405f8b3698cb25044dac9d1136931160fd81fd183b3074006486f90de31b45e84c3f88aa1a0443d486f98ca2f3c4378c3f04e609d41368acf151629044178c45176a150429f85390042023c03581310c9e319a636cc65179e30fc437875304e62b3c5458c6d08aa023c2c68c6f982621c2636cc3f10de31945e7875318d7304c4394c6590de30fc139827504da2b3c5458a41104a20a45e88bb50a8214fc29c8021011e01ac632813108aa31a60b083c698cf0f1c0c5862698cb21bc61f827304ea2b3c5458a41104a20a45e88bb50a8231840108c638262189a62fc43f078d26ae46289aa98bb073c58d4c4b81ae0cea621c1f9067121be61f827304da2b3c5458a4110de310c5e88825105e2f3c5da812f0252023c3c0806b0eaa19342ca8622988721bc61f827304da2b3c5458a4118962f3c4148bb5025e04a46308c4300d6188c628c56b0ea9312e4378c3f07863172437cc51159e2a2c437862b176a20bc4148bd118962f3a627c5d51805312e1e38455188621c4424875490df314461f827304da312c5da882f10522f445e7886f189e1d52437c86f078d312e5678a8b148218a46308bd1104a2f3c625864f00d5314661f8273159e2a2c1e08c5117a2317c5e78829176a18ac630c67d0cf6023a62fcc5117a230fc1de8c5d98b22f2a62dc8c112660c7a62cc89518af1eac4394c55916a003261cc00d03a230e2628cc3f078209b45678a41104a20bc5e78bb5080201ac625c64d0c513126326806a987f30fc1e58a8b159e31245e88c5118861d743ab8c3f1482312c5e78829176a14fc0478c5388a60f32628cc4917a230fc22a83cc989710043c04c49987e2b3c5208825179e31241e58c45904a2f3c2008c4498931d6c3c08401079530fe5678a8b148231240a98c3f025e311c6218bd1104a31145e787810eb5311e3ab875d0552157c0354c3f9892054c5678a41176a311c4148c3e98932b3c5458a4118a204bc09483c518921d5c3ae87810a7e2f3c0478825189531465da8829179e0f146248757189f1dd45e54c4d85a20702625c45317a131260c18acf1516290416a808f0f82163c5e8875b104a20bc5e78bb502521e02623cbb5105e2f443ab87ab179531165678a41104a20bc5e78bb507fe14e40354c438f861f040474c4191ba234602c88b711a130fe3c08bce916322c40064c3d8a821d6a61dc00d1873016445889ef119d30de19c8c3593c230ce501893a8f031e043bf806a986314fc617c67b0c4530b61f883c6985710b44304c2987c62102613c4f10ba930962608b929847139c610c53b0965307e416883317a22ed433d8c1f0b1e18ac31183c3109621d260fc87110f6212c1e18626983b01ec45a89f111b9306e46e807a9833230c4fc4c17895e1d5260ac4d90da9304e44a8bca982303a42ec4c0f86d62d22606cb4918170dd458745ed8bda2e942ff8b8e8bdb17a42f68b929813301c5a4836b1655301e1ac835f165d30165f88bd70dde2f82601cbfd180317d45ffc5e317492ff65d785df1799) (q (ReplayFast.packedGroup 6 0x3ae609783c69d6f0c7449ac9e7126926f64fb89bc9d6b053c24b4eb3830a0f1a758c7770ef201aa757c26d0789236e46d807a9d5b0a7413c46cf8d9e0ce2755c2c1057e0ce2754c4351d4f199c4314ea582920c7a46bc0591332235a751c7ef0aca1fd2750c39f10453a7e0bf849a9d3b209442048b5916a003274dc27307893a661e783c49d2f0f3c05d831e9d2b02d40a880cc9d2706f40f64e918092040a747c1bf07893a36024810a9d1720a4319883e9d130cf40e181f104953a1e06885d89d0b07c419e4e8383f61a7c3694e818f2e217a73fc275078939f627485d89cf719dc43d4e7982f2053c0d14e778e4e208a73ac72b104539ce27985d49a1f14f4259478f879a0f140a98c468f0f1e1c687478d8f1a01a43c7497193de25c2738c20d068d26ce4f389b30da539be1068d649cdb0c2421683b49cd730ac4308e69883a2d2222fc213069d117622f808908b9399e27d85850b261fc2636cc6d0639090e12282430a4110360338069081939960c584609cc71bbc40c8cad0da9398622280e50691397e5b783d3170939762b285a29cb7223c7044e5986b6395e1848419067139564fb85ab1ca727544024ceb808233aa728c7b908a621ca727c2eb1c9b1ee43fa4e4b86060c045a34e4988b21a0443a4e43839e390c6eb4e47953e023a722c6930d2a2f7a67accf50459236e4f788da9c8732c418e4e41895e151271fc6d11a421ac271ec87b10e211044574e3b8b92300a71cc303063938de228834e98cb319419c4e35912621c2719c8270ec220fa718c8251b3538be412883e9317279c4c54e2d8f7621c24d4c9e7135136d64038db49c4b38945044e2b8846389e1808e0906a6389a714c69b0f2e371a713c9f9127e0cea69cc7951a71250e4b589429c4b26d43684e238bea2b3a710c4d90ba9331e00e80b7198d387e55580e9156d387641688609c37007427b80f10bb938661ce84929c2f1ff44304cb9912a32e270accaf10bd384e70388629c23028404f87950f2e1fcc3ba8ada9bf337e42eb4db38dda1c9c6d94e0f9b86217a706c2070dc5333e66788189c17105c1a34e0987c6210a703ccaf103136ce6d986d29c0b10744304dcf9b9e2b7a701c6950d65237e46f807a90f3111c43c4e01912e35324d0c9a3134137fe00e8131198d37f644c8ade9bf731f43a44df981a20cea6fbc3cf108537d641583d91085246e415891a9be711444394df18d2636226f7c9af13e537b642181cf1bd727fc6f4ccbb0639379e3e887549bcb34ac4214de3907e3786695885e933f27d44cf4ddf813a026c6eec0e9071e042a6edc3010639369e26c8da69bb31e544394dbb813a026c1a8835f06ee36ec55b4dd7839e32326eacdb51b5b36b45674dd3839e1ad26e8c5f515c5373e050809f113e1c343fa4dad8bea36b26e6c0a10136372e27887130a3d372605f83209b8f07e436948c183f2201436988c113a9371619c8a07127f279c49f4dc3940e37064f389b29b7f073c18e8cb1191d232640289d3119224c44d283210b8a1ad26dec0e9070e042a6ddcaab1b7303a40854db799ba2aea6dac05f00b6195a6d9c1f9155d36c604e809b06a20ddc0858aaa9b5f136428c4dad900e2b8a6d5c5df158d36a62f18ae29b4f1e543684d279112349a6d2cc710d65368e10986ea9b4315143114cc78a8a18aa4b4c41d198d231e46389689b3f15143144d9d8f2e1b426cdc66310bd36664228c19983226a26cbc7970da5362e4138d8a9b2b088c23744bf897e1ac26c9c7611089364606b8d8f88320cea6c5c88d1b1536364138d8b8ec221026c4c1f90da9361e2d685af1875315634a876309861ac245ac9f1116922de45b84bd18a93106620807a9b0b0c0419d4d838e961d242a7852c9b030f442384d7f83e21b4a6bec36b06060f4418e4d7b878a2aea467c8cf00b135e6376870f0e222b0c5578d77839e323a6bac6fb09821ac26b9c307116122ce20b83c4916322cc4584d71817e0c7a3d2c07b0f4a238c4cc89cc9adf096412f86130c22045408c852b0a4a30ea4bcc9ef12f11046257855b09a9103e2088065081d35b6349869517c61ea45f54d6b870a35a61068250996f102c65b4d678f6a08443714d65870a0d1a6b1c87110ea112c6374d3b89f234ea6b0c01f09ee1b8437387b5042d357e2b384d49abb1ed43fa4d5b80ba017c05087910fed35665eb8b9b0dfe2c8a6abcd55172e1bfc58f4d558de21bcc58a4d538cbe2efa0bdc17b030e1262624c64f189126ee2c785830fe9183e42289f3119226ec4e987470c1e20126a8c4490f7221e26a7c7b70b3e1fd26a6c44710e9352e27786e09a931c3c3714d1d83e208b249cc9391a3a20626a3c2f5092935164178d229a87080c1274d4189da176269fc205069534f627685da9a771ecc3704d3983e21baa69bc1f1067134d62168cf69a67292c3b08a429a6307c41a54d2f86a2208a696c83f1a5728044f94d298f5631aa693c6631a4534961f18ca89a47108c4314d21935e269268fca4f0dda1c3438c8ce7948e329c521495b80f610dc47089cb12b532fe26f86d08ae715cc6734391872232fa68ec8c713d923964cd88bf80f622fc4724d1b87b20ed268cc3011445345e25684fc9a2b20741a44d138f42217a688c1310799343e3c2806a923b231c48e491993ce2462686ca011349342e68188429a13) (ReplayFast.packedGroup 6 0x46a78fc13b02353c76418883717853c6e47788de9e273c4c2ef8f149e332a4c78bc96b14093c564038bce9e27201c5d84f118d2625aa787cb350cb62cca785c6971e15333620e8a3d199a218a786c8f518353c2e34c8c1c9e133c241ba836b16193c26589836f165d3c1e783836306de2caa783cb0d06b22c3a51ec3d114793c164188a9e9e073c0c7828bb50cd22e92782c65f0cc62e8a781cbd11766196c5e14f0186120ce277fcbcd0c662efa77ec67f0d02006277dc5870b22147a77cc41907a611ba77bc2750f1d3bd677a8b0f06f22bc277ac36506c62bb2779c4af0c513bc65ab876116a53bbe5e8863317853bb60bf81a29dd70b3c16981c09dd308443754ee796b62dcc5498bf89dcb09d475887569dc73ac43aa4ee1811a16343ae8a2d04ed3b7e38786e09dbb20ac4138b6e9db7010c01f85d89db3065c3484e938b2213fa734c829104e2eea6cbc69b1b2d39765e486331775390e07885d8953f390c54f4e53883a10b45a44e4390c62a4c7344cd599aa38c65f7876117b937c60c2813299ab2fbc54d8bdc954f3914551c7610d612a7e5b08d23168d2a6e34a86b0952f2fa43b08bd6952710b44314a8f97ba2ca45f38df116bd2a2e0448686950f021c041868695071f5c3ef87548c0b20ac4128b768be317c454185ff0c0a2bf2541cb930c062bda2f8cbcd160e18045ce45eb8be217aa027c09b009d06e60dc894094ff2f143018afe94ef2f143198bb694cf2d4c5248b2a8be3299c5d285f115f928665398a1914ee20fa53dc0ed069129de42083d9166e18cc59a4a73905220ac5b34a6f85f20a8c535c2970ead299e2f4860315f117ae5e68baf0bd62c1a531c0670265296602180410dd529463aa8a2d0f2528860de8a20949b2bbc1c78b2a9493073c64b4a1994322d9c414883e947b0c0c1b381cf063928d62a084b2945b1d5414e875c94430a640f34a1996d218cc5b34a13839a3232501c6f31c8527de4408e308043294401049e79472279a4efca3113bd277651489dc93b729644ed49d9948227624ebca5513ad274e52e89d293a329344e849cb946a272a4dcca251371268e50e89a2933329244cc4997948a265a4c9ca21132526465168990930328f44c049f188763352047ca19011d257e50c895e807b00b401e403180623a4a4f7c2c31cb9013e016804e809700b4025404d805a0132012c093006a0092047ca13011d006600c808e802f005c0474015802a023a010ca9b0041279e541802093bf29ec01049dd94e600824edcaa300412766545802093af2a7c01049d3954e00824e8ca970041272e53f8020937329bc01049a394ce00824ccca930041265e5478020932729ac010499194ee00824c0ca870041257e5318020810b0214010408381060082021c043004101060208020807b00f40104087810e008201fc03f004101664af8058801b257c006407b933201ea46ac9cb11a922f64e588bc9177272c45d48b993be22e24bdc9df137124364ef890c91df277c47748cd93be2332189c9f1062525b64f8897a924327c4490491f93de247a475c9ef11d5240e4f3890291c7279c471496b93ee394a0a6c9f70299254e4fb8992929b27dc4a648fb940623ea46cca0311b124be501899091c325ac47040b192d602c2484c96b12a512ae4d184aa920f268c4cb455793a2155a0dcc9d1037120164ee8804920b276c402490393ae201247dc9d31009239e4ec88048aaf26042ab44ab92da12aa189c92f062506e648381b891c724140dc48e1921206e246cc9030371053647d814c8163239c058407b91c601ea46ac8e100f5016646c805891a7234c02c48bd91aa0162006c8bd001922ee45d800c917322e4006460f904e183a6b7c8351add36fe37f8dbe9c7f1a4c71f4d6180323582622c0391889399e0218e669c37006470d4d638086358a63fc82718fd398e3498e629ab7027c6ad4d35906234d24b0c69b12c13b5e1d18e749dab0e8c7464dd7870e39826a8c6f31bad30ae44e8d5081bb00dc06e42e1812e0b8216fc09705bd066604a8198833702540cd44e5906230aa0e9c02903a5075601481d4840300e410041ff807207fa271c03b09c5131601d84e4808f00ac2624025804a011a2cdc0990b35030e01380c298c320946304c83904a320a640c82719013a4e14c8e929cbb027c76a4d5f8142397268bc0431a2d00ce0198d5e8b4f02842d344ff808613fa27dc04309f513f602184fc89a700cc269404f807a013a2d1c0a10b45169605085a4819b00bc06642f9813e0be217bc09f05ed0bf604f82fc85ff027c17f41a7813a069a025c03d0095013601e804c99170a0c64541a3813a068a637c04318dd03c601f80f081e700fc079421d8082087210bc041042d03d601f80f4899f00cc26740cf805e033a17dc09f05f507be01881ee834b02740d2421b8082086a10fc041043d0866020821889ab00cc26a44d18066134226bc03309ad07b601881ec83d300c40f441eb806207aa0f3c03103cd39e604e8e789d2b00bc74a4e418ab63902208c03308213b5614b82fa9da7065c1b484709da3058432b8ecf80d21052766c53f0c45326e27c86ea93ab27dc4ea8c9a9d97068424e4ec98b2a161c3fa4ec78fde16243fb4ec58a7e1ef43aa4ec38a7e165a760c35718953afe2eb8c02938327444e04ebd8092043275dc39f1ce9))) (q (ReplayFast.packedGroup 6 0x2f3c40388ba93371e5c5e4413b86ce0f4420e8831060624c4499894b1402258c1da83b310c2218c23881710576160409d88db117e23f44cd819b0bca19ca45dcbd1163622ec5bf83d106ce2f3449c8f989177201c4068bc5039e20c45668a3f15120c0c3038bcd06de24e437e83cf07ae20644f189e913c224cc4a688c51866280419080bd017e2bf47ba886310c219642c088bb174a3f245a88f1b02ea0cea45dc581106216a433888fb0d321a5c45d4fc99bae0e1c5678a4101d217741a4834b09b2110c0f88fc91cc62f1a7bacbcd0dfa105c2168b51070e125416c822903e20d340748c0287ab3c4c1ea8bfb1eea3f5e2fb8b089fab16b42d788b49fa306fc13b4f75964e3dd41b78bf706aa2d741b38b8b15ce3f4c7a64f7590622c9c18185f517ee3dd45c5841d1f1a28f47c04f8d926224cc5008cf710c62ec432c85d7198a03a45ae4f75964e17d45fb8f75039e3e027bacf8d1eea38e27c6c5f517ee0e844188303126224cc5008f8d17623f4467b4f8d874220c45738f8d1fa633145ae4f758bea2fdc1d0883115ce0c0c4048bdb1eea3f442ef8bb11fa6208c5ae8cc512d617cc3498b9f0e262f92662c93d140a0cec43180d119893f4e1d086dd10453f467c68f4c9eeb181c59385f517ee20245ed83d707422b9c52b8ae515420c0c3ff85a90b5a16bc5d888230dda3e3436e8b5d1fa226944988f749fa320c4619894b14020ce443188611d5207cc33288ba8dbb375c07485d70bb20d241a586750dba110c00b82189f1b105c2168f5716b90f5678983d510623e321eac3d51f1933a61e88ce89f9f16a45d94fcd971a10645af4fc191f6269435943d5900e3dc41ea8351100e0d541b7836706da2d6c5718b89160e300c2f98f7f01d22e7422184450bae176433a84e9002e3f027e4cfb90426177433a8fa29f8300544eb4fb9842613e47d14f7f9eae300a1eac8071f723dc42fa83d49ed7024c04b823087ab0f5420b842d16b63dfc60143d59f863f0418186071806177c2f985f7173a2c1c7e6886310c2196433386650bae175407484d909e22d6c5f18fbd0de61a4c1eb83d519262b8454e8a530baa3f24278893d17c6269c3798f6a9f9b281c5028935127e0c842dc896b0d262f8c27885d901a203a419d8b5a9f97043c3134fc9975e2b8454e80bd017e2c1c78d8fbe9f8f0ad415f82289f77203456848bb917622e447c88df023a3eea7e1c80d17b13eee15d83ba9f73201c7dc841d07a2201c7b88fbb1f8638e449989631f8b1a3c2384fc3900e3dc47e0c1cf101a17d45ec4fbd86062a745708fbd126230cc4a5833b1e3602a41da4fbd86063ea418f80bd153a2b8478d8fbd12793c6e19d8eab1e3603727dfcf6116b53ef64a683b511ba0eca7ddc6071f6e218c20e8fb89f6f3edc7dcc5f517113ede50389351eaa3ea41818ca1141a231c502894d083a0f447d6846f076a0ecc71c831f05b606b405e85f5023a2a7447bc8f711f222e44928fb104c5377e55b8aab1bbe2b1a7dac11d1932098a7d9c3a107122bc20b6c16d06753ec62d686a1120533a605f8ed319d20c7a7d7c26b0ead3eb61e8819108e13eae2d489029f530c0c1eb8fa781820c7a786ca0d118e28144a68a07126a0c0c20e83d1076a0ecc18f846f014e04741578f0c9f4b05fc24c4fa3803200540204fa18e92153c3a54f9f8ee62fca7b5c1cf0d2635443d18f6a9273073c37e89391c713e760e786b891bb0aec46e4f9b8b1a3902789cf131ee72cdc5a188071e3b17d45a04f159306166a789cf131ee62f3c78a8bcd1e3a2c6c5da8f979f2e3e664068bc49f2f0dbc2d583030dfa20644f1896b0d261a545e38bc90bf22e4c5e58f9589e21c3c7c9c7a90dc13c567b98f149f2324245064f8f8e1a2f2a7b9cf7317f63e364038f7d8bea2fe27b9cf131ee617d47be463f8c8618fc4684f8b86de3d561818f549f130c847c3c7ff0b7e1ad27becf1d1efa2f045fb865f1f0e218c5498417083a17dc5ae8b8b16120e247ab4f878cbe18bc2d58a5715420c0c5038a051416240c4a989a10bee184430981150232045c7bd8f8190122f6a7becf1d1efa3e0432f8f829b0f07140e58d869f0b332451e4f83900e2efa7c0cf1d10c6107420b83a9100e3b9c5c48f7f8bee3d645834f7d8606281c5028a0b12a62684406880717b2294c54e8bbf0b5618bc32f89030bee184c30881150232045c7bdc4a9199a1a5434c88b5001a23fc4bf81990d22152c2b8852e9ef316b42d788b09eef1bfc6474f758d6a16fc1904f73964e201c7b8c5f516493dbe07481069edb16d445c4e13883a0dd47094f6b8d6a306c2a988d09ed31dc402c89c89ecf03a464f4f6595aa2a446204f638b22375c3424f6181d2175a7afc6a11ebb16cc4b54f5b83ee07d460e4e159c2a20627acc3871eaf03a41a44f5587aa3d4e0e5831c9ea316d42d98117183925e64bc88ce9e9f2f3c7a6c5df17613d2e4a789951ade0eca7a4c5df0bc22e4a7a3c4df17353d1616d8c409e8710b419d4f418d361e5c4b58f3f940a217a79ec59309f53cee38386e09e7316142d14f37979e2fdc2f48bb09e6b10c42178c409e670c2478b4f31823230ea797c6930d2a2db43dd8b6e9e5b2f145d3865b176d3cae5da8f298bbe2e8a565cacb0032005400b89809e4f0c0c4b54f139e26300a792cb691e47177c5b24f219e1a) (q (ReplayFast.packedGroup 6 0x29f27d9cfb31eae2d4a804cb4f15f6177c7ab8ba29fff19647b08f029fdf10bc2188303177e3bfc54e8ae10b56197c6fa89f913e627f4481892f14022684308861310be15ec3a084a9022a22fc46a897f120214bc0cc854b0d2123f60db830307aa0f641d4860511fa2c6c5568a1f14d22c64319865f200e37d4218842f13f227cc49a892f140238e418f885f0b5602f44818611035e3ffa47ec1b707aa23f4804900b1fde2ed2805cbb5075218145e686391bea27e44f988c31402300c64a88610bf21bb437b8795172633bc5e35009976a3f6c7f7c6391bea3fbc4fc4fdb976a2f342168b5106060f6431c8df513f224d4461831f1806325405f8fda91fb06dc1d483d50c0a0c0c1ec88fd200e28ec5428ac90c8237d44f9894b14020ecc430886319c20aec3338d60a00f18cc32f90039bea400669588629aa719046fa89f3140217d46a9886291fb400420e842f08620c0c1ec86411bea27e44f989fd126a24bc50089a1194238e47d48f55063e29240e280bd017e400c32f85ab10be1844481857b0e8212a447e8a5f8a5e25fc02c8a5f001923f602a854b0d22066447e88db200b2024546500390122eda800c42f08620c0c1ec86411bea17d44fc89f3177e294c54e8ae1126a24bc500865f0b5638e418f885f0c22240c0e280bd1fff15ec2548c1c9ffb1a4c37986b49ff7005c4c94ff9802e275a7fbc9f519893fce2f48fdc9fdb1e5c5f146dd8e1a208a35cc0e902110a261818f55063e22f405388f9023906de1ea81b717a22bac594825706aa0dbc1b3836d16be2fe45c68b0b1fa6177c5d942578c8237d44fc89350bea29245fc880917b906de18183d507b20ea430286dd0d7228fc5668acf163622dc12b807705120d541b3836d16a22dfc57e8fd3174a16a433881b710c50a2614488631fde281a144c30307b205c47f983b484af22dc58d8acf159a28fc303830307b20a241568fed06aa0d9c1b68b5116fe2bf47e98ba50b523fdc4308a07140a240c4fa894d1bea21041da83b30c92192c3af873f04aa095c45e8bc9187a23e43ab811d0eb6028c2c789d91bae005a7fbc2ad159e290418183d90f2a1e8c15d8bcb178e0ecc38686e10dc6242410989ff1082375c3af8fa30b0a1fb27f6cacd147e0c0c1ec8ff51fda21827fac30307b20aec1d98ff3929e3fbe49a8a491fbd0a2645b8b1b159e2b3451f8a890c0e0c0c1ec8fef06aa0d9c1b68b5116fe2bf47e98ba50b523fcc0dbca07140a240c4fa894d1bea21041d986490c961cfc0db828911ae249c1314ff3951228fc56683d910c2338446a807b11b623e44938ff11bea2104324864b119e1db47ef4ff1860627e44f989351206252c1da83b3036e1d0c13180570396047405e83229fdf0c0c1ec8d6119c23fb65038a05126a27d44a68fa91eaa37d41da86491efe23cc4674d6186060f6446a88db11f235846fa88410c92192c4678f550512329665289309ac30c0c4fc89f3126a252c7bf83b4916f2c6c18183d9179a0dbc38089e313c227d44a68a0110820ecc430875f0e7609543ca875717911c065e68b1b159e290464a8c030dda1bdc38085fd178e2e4c5e58afd193e34ec7b38cef01ce038c6b087b5002e00fa35cc60706060f643208df513f227cc49a894b14020ed41d9886110c633dc15d86590cce19947f385f30bee1ae45568a69162a235447c8f7f06a2208c3928b228d730aec4fc8935135227cc303830307b23fb41a8835506ce1ae45548a6514363ecc60d81cf10460c8c37680bd116d1ae635c8b491ec22dea7f6c2bb126a0c0c71c8f55063e3dfc0e285b911f2240c4928feb8e86098a7f4c0c106453f9e33286670cb23dc47f1c6411bea27e449a860707b2300c2fa85f7153a2b845838c1b11ea3dfc1aa8fbe9eff0c0c7d4831f017a047236ec3a907aa1814216841d1efe1b745678b1b16a22dfc1c48fe306da2bf47e98ba51e92208c3928bca9fcb26d44734fe396fe0e2458d830307b2208c4048bc517961c943868b93178e3f863498dbe9fbf20245e24f878e4a208a36ec41d085a1b745578b0f1626177c2fb8b171fa62bb236ec6411bea27cc4fc8935083a0c0c1ec8fe106a21b747ef81cf064616e42f988fb10462de4349871317051b767f0836d06a219046fa842f085a10c42ef85f30d722bdc411872516091ae66ef89f9126a26a44f9830307b21b740e7882306461bb468f80c1017a16e42e28f8711f61ae403880750d321a5c3b6876b18753e1e4fc89a91fc62a045628c1b1176208c48186ed1f0d3f8e4fc89a913e63f4c4118a71156a1bb445b8c1a9fc319046fa89f9126a1074216830307b2292418f80bf0bbe3ecc36e8fdf90122e027d9c80915fd1b767d98ddf104620245d386dd16a53dfe7bf8f7116353f767ab8b169eff10bc21684310c0e3dfc5448a3f159a2d445e6836f0d42325460185fd1fb717e437b8afd17263d9c5e346a186de0c0c1ec89e313c227d4499894d1bea21047c58e391f520c7c2aa81c5017a16f446788d3117223ec479891f0d42047413183b89eff10b420b8fd906a20dbc1b68b5b1efe2c1a7ecc6411bea27e449a841d085a105c18183d9063e02fc2fa8b5b1ee72c1c5c483871efd0f561ea8f729f931a5459e4f758bea2cda45bcf87116d3c4e3878cee916f22ec47d86b5061e22da45dc6990d2e22d21eacf1307aa) (ReplayFast.packedGroup 6 0x27d47864d039a0637d20ccc3d90606105c20e81991ca619046fa89f9126a23fc57a838f0bbe3d5c5bd48ff86da35c20ccc8a503323dcc47f4969955225a455a48ff885a19643318b59160a3d845d648f79a060c7a0cccf7315323c344fe89a111ee27cc500830307b227e449a8641033203041918575839e3dea0ccc83110be0c0c1ec89351ade10742188f7b039e0c8c05e85b9120622ec47f8d1f033215d434848f78c8223da7bdc80917ad3dce1ec830306da3c347a1c9f9126a35c2786c6411be938963d084dd1c4a344a6b7c02700520c8a4b4cf61158923de04c80950d2122de1b4901a8e030424085815703490b6e16d81b707aa2c9c44f8b2285b70f544188303036e0b6c5508ae50e022e2c20e83d106ce406c58488f70cbe199c332866317623e3445b8fa916ba3c342728cc5129a237247bc831199a3e02450c71319dd0b6e450889f05b620c41818bbd1532293c56e8b8712d2197c2d5862f083a0f445028ccd129a254c5eb83b31ade184412a8be90a461dec3ad42db8c0e3d0c7b98a07140a28344a688c7126a20c41818a99149e2e1c20e83d106ce3eb4237831f1c720ed41d98f5505b6029c0e288f71efd3dce303883106062a6456e8b87160a10741e8836710c633dc4308ce10cb22eb47b08b59198a24cc4a68fa911b93d0e1b68f42909f1d5442786229e872e1c20e901a92d320c45de8969170d3c2e20e8862916f196433188b69aa73d8458448b79ec22ec2380c8a517e51a86811862287ab20c40db83d5107222a423386a1164a2f34380836d06aa2d6c45b8bbf1fde401a45bcbcd0c8237d44f98a0112960f644188303116e218c43083b50766338432c866705763f8a45bcf0b17991c065e683d910620c0c7ec8d530c8237d44f9894b14020ed41d988611e86218a350c3d5106217d45448a3f159a2c6c1b78f730c0e1c0445b8431085e1a827b9cfdb20153d0e15d8fe687ab0f5450388c31e862f3c58d8bcd06de206437e8f989e8706dc2fa8b2517ee3dcc1ea85f5153a294c5fb8b25141626845028953140e24d441883031f523d0c7ff8bbf0b5618bc2fb896b0c22184c08c81171ef63f0a7a1c3d5036e17d45928bf71062181c7a18fb6a053136460850258c6a4092813cbeb0d2a2f62769c3d11da5409608a8612a0470614314490191aa240280fc5230ea93e5e10783469ddf1bdc0fc8819186a3c02752c3031d490f5641881b707aa2f3c5e68f971dde218a7cbcb1b106206dc80f8bb51f2e3c0a810c70919dd2376181831f076a0ecc05e817111b93bbe20e8eeea03f181c7778b1b159a2a2409d8a3d1f313bbe5bf88a317950f560db83d51dde3ffe32f85f5177d3a961eb8ea49ddf20c4431841d0bea3bba7b8c55511a13b9e2428f5687ab20c40db83a91ffe0f542fa8ee687ab3dc42fb83d49f7b17d457043d58cc619943338607106217d45fb8b5b085a0d542728fbd07a20f527ffc5f71ffd40760e28320a0370c0c6744fff9ffe20c4431841d1e17105c785501984aa1d5a7ffc6591eeb17d41d68c029ee70d9c1ea4f4391462fc2785c5f51ee53bbe5fb83d597e2228c5c443ad8bae03a458341b787520f5430281b7075a2d1268fc431085e306a50cc76d14251cf61848f428763107480843ad9562288c59b83a90c82347c59a865f0b5617d45a083b1140e281450589f512a6268450c88431236184c30882950a9e0f7408b83ad00b222f4481897f120212a439e852f0ae21a442fb819887632cd42d58b370cbe19045588a6d14462a4c431885f1656105c218842f083a2cbc4048b3907623bbc80943b193f227cc49786130c2204641d8857b1e16240a777c389156229b451183a91432210c14a8eef079e0f7459f8497092a2344176819f183615bc8064d1f9eea2d0468f83511ffe2cda80bc5f31661405632c8f60a01315642d14d1f966e3dd45a08d1f201227cc4fa8a0119ee218c5998659201e404e2fb8aeea0230f4c0cb8470a01f3d8459583091989402659b8f75168217dc804500d9566005400c801713714026320891b165e2bbc1d08fff8be62cc44118725167d347e2fb8d1e9ddf1dac4048b389a3f1074597842d16562acc5778fd311fb177c59941b787520f5430283d9060606dc47e8b291dde37d44f9894b20120ecc12a8eef1bea27cc4978bc315d22a9452d8bd10752181412b85ab1a3e0d441aa836f06ce0db45af8bf9171a2c2c2218fff0c2235bc2918bef0bbe17cc4118bb3174203a47b387250eba17642c987d0a0132ca420b8d1e9f6717a45d94d1f97a2095c1a8835506da2d7c58585df1eae2eca47ec1b707520f5430288fd1a3e2c6c5568a69163218cc8038df5086210b4217841d13e624bc500865f10be16ac2fb86110af617d446d894506f5347e47e81b707520f54302835506da347c8048bb516a22bf47ff88630c723eca804c3a90c0a401c5a78afb1ffe400e32090029f6734ac6fa4d1f91fa0db41b78355036e0c0c1d483d50c0a10c42178d1f151228fc5668bb516a22f3457e8fff0c7216ac6fa89f913e6240c4978a010c22184c42f857b0232306c45d8fde9a3f23f41b6836706de0d541a881b707aa105c1d486051fde19046fa89f913e627f449789a12012197c4d48431082e0c0c2d589030c22184c08a81190bbe17cc40488231a3e40347d98ba6a01b1a4c7bd8a910e26)))) (q (q (ReplayFast.packedGroup 6 0x2c61ef831d00c70a2c237406184161ba2017c0bd0161008e0118a38805b223c78640239346430c50e802301ce0184017802d020a41b42eb40239482004c008800f214a268c5188a2900c629742118061034a430c50e830106a600bc01680130022003c403810513b60344011833a93031c443714063a18628744d18063001e004c008867713022904514830114620d4c31790a914aa201c404907f13b629141d1888f07c620a46f68992811f09cc1e64063811e018a19bc57d0da1023e52080130022003c40390a480c7268c03081a5062a018c0098011001e276c20a808f134629048618a1d005e00b40098011001e41fc08280d1214a268c51883e31482223c8618a1d1452004c008800f0746264c320833720f6396a19bc30106a627e44ff8935127e231c18e8d95066d023e4d18a311452018c0098011001e105c20c8991078a023c43d4023910620941f18a171422008c49e893f13ea24cc4b28a0718c2421418e90c708e2218c4308ce1052615540a282b502d63102869c2cb0ead4346139875ca19f164c2ea50cd85aa118a629c27318a5432e1f1842306020d4c5038a0d044724d449f88c7063a0ce411190c6a193220c41286390cd2400484250c787c6220c23750c584f20f2a7d3c3e11f4d36061a984191b01023e167808f0f8209e2860c92905bd42fe4318ce10ce5268e8548a550026003c00890c1139642fc4d190c38bee2902860c5f3148142fe1d080130022003c01090bd914a3e1a85dc8f7108142e610b86e2a16f085c37550b58f3a236a859c435067605d443150b1878a0b2c13c50af886a035419d50ad8cbe20bc4318613082e255e08783c687df0fbc45e89569a8f228c6a350ab93ae42a62fa8a40a14f202c852c5f513ad428e4818f4aa143128c2964df79bee0f1a84fc9430679427645e895707d928e652085df1471426e1fb83c4a1330fc41e2509785920be27d6c41b1f59425641884311d4d424e0e48fd4a1230e74776508f8416423617482d6a1170824221834c9d5710cc7558860a11309cc3ab508788460ce2702c8311c09420637e9080a10b20947045083888e334a840c36f039e1a5435989a5135a23ec65d85b90641369637e81cf1b4a2062485cf791216074a83fc061005e00b4086810901ce069235cc02f005a1ae283ec71309f541ee41389d11a52008283cc441113621d283bc0c120eb130c25e8c3aa0e723ec4f950718e4a0082837c18308b541b60bf81a49c070744701506b80ce01943c850698e4a1482833c9431009419625684fea0c724f4414896a98b7316c49e5061878e0a6c1e642b7856e06c4130505f87c60d9c0e789a9126a1acc82ec8010639416e22883c4a0b321bc41b8b689fe33fc43585057905641564378b68a0a72b3c00b801513b14146313862b02c2157403546998d320c144814c39839230e2827c1f11c1541361f4876d1081412e34c830512d541261c18346a08f00ec4689040a08b19fc3e2887aa087060407850418afa05dc60d503f841a0e34127503d8e46012428e503b8dfa206281cc017003200fa81bc66b1a2524e61b78938a06b1ea437150338cd22e9a818c2f3093140be2d58612a05b0bcc3f9502b835a0a1413141af835e0752672cce513e5408e05e88b8a03720c44a78a0707661cec430500f8bc62eb2805c9f3125e1842801c90913fd3dbe1c38f6e9ae30da46b848e58a1212b4268467391ca19ca7ffc4b10b1613ea7fac80717e53fc64d588e69fdf00d401c8a8d1fd3073c1164f6b9ed6073c5684fe797e23f6e2fc8b9a9fb31a5447d4f8186060f5c7f4425786de0d9c5c441b7836e095c5a28b0d166e20c47c08f7f1fb22294597841d1fb619643318b330c82246c4ff89f5118e3f8c5778f61201e0d6c5954fdb914a2cbc20e8831166e3f6c4314fe386e60ec27edca0513ea190448d4fd984ae2cfa7e1c6471f6f0f744214f998bfe2cc27c6c22f045a0a2c1704f8184ae06dc5a18f7f113e2cfa7bfc2571e3b3c7459b4f7d8d3e07d43694901895e156c26842db8cbe2cd212bc1b702762ca416d83d517f2095c1b38900933f267c34842579652095c5e84f73949232ec4ff8f0c9ac316ac3084901971a22945fa43d58bea2f4216dc13b036e2fec16d889f17e90b6e09d82899efa2f420cdc0a501b906663498be682770c0c0db883107aa06645448a3f159a2c6c16d8bcf07b23dcc4528b7f083a0d9c144886319c221847fa8d61027627e44f989ff126a252c4638fa9076a11c40b88901033504ee5668a891bea18e409d8a3d1fbd0a261b383d90606281c5028a0d126a27d44a688c71f5237d41da84710c7219240b382889ee706645e54d6187b20c0c1b688ff126232ec4a589ff076a37d40b886391ac125a649a831e85b7227c5e5419987aa20c418181b705b60f640cc8aad14d219046fa89f913e624d44a58a0112d2401c1da83b310c633dc670886102e20aec32c8b17183623d47bf8b23114a2c4c45b835315da3d845874d6f93ea24f24b4c41d16262294591419985b60f540db81991062401c1ec83031ee63e0432c86670cca198c3208df513f227cc4fa893f140221847c68d6f158a25a41aa8cc49f1b00dc01c8a6515020d047b08a709adf0c0c4f9894b07660aec1da89f9126a35bc03d88d51836249c47c8ff10b5e3f5408e81c51fd13e0641890029ef7) (q (ReplayFast.packedGroup 6 0x281c6a28d271a462b2c56386590c4645bc2ea40d58846298404e809b0122285449f8dc1210e0cfc36a830b061a034426d810b11722aac06a88de8d171c346d98ad680bf01745738825156e108c03f885900fa119c2318acf1112017c56d869515be1a2c4308a0513ea26f44208749079e0f4c12a8d7a8d172164050809f0f2a1e5c3f887f315ae1c34454405f95be2b3c55b8ae7097e2abc4d98ab300ba2094211888908ce2164050809f12be1fcc40588a880bb2b9c4128ab7097e2abc1ad8423159e22243528a610122017450a805f0ebe1e4c3c8895f15762b8c8b389e313c227b44fa8a01118e38bc4208ea91a4633840a586450d160f947a2847495772adc25f8aaf0ebe45544d9c35b039e0c041f18deb18c1257e3ca87a910c22b5c50386930de607e44d944bf956e028404f8adf1afe1e5425f8ae30e4e1fd43f8889f0ebe2b9c8aa842322ca27e4630468984a609440dd81ec897f2b3c55b888915be35fc3ca835f22ce27845008c3313c624cc4d388150846119c42c8a61012228546ea916b15ae1a4c37787a10f461e5c56d916d0e522b0c4af8ae7104a12fc7548d2311b61a241f283e7119d257e03e807f01022b3c55b8d451596108c42c846708c622243ba87550eae150402d86270cb2348c3fe883106762aec068827519ba257c80680b91d2e0f1a02dc07d00b645c400d8275026545c603f805d12be04c413b4d459112197c6a2516f896213f28b6c0a1013e1fd43f88775115145ae23388590142027c38887f50fe221244545167959e206437786fb0bd22b5c5618f13158d35fe56f8ab7159e2224050809b22ce2b8c1af83fd140e230c40c86ed0dde1bec2f48ad71586147c2788ac687fb2adc1af842300fe216403e846708c62b3c444808110c2320c4328e1d1c0a1fe44178ae70cb22b6c55d8acb1baa1dd431186270a8204c44af827507fa1d5c1e2900d0f520f3c56b86ef103230e44f481c3136a35fc0e05167956e108c567888922ce21844129169900e2b9a8b3cadf0e4e2adc2118a0722aa459649f8935013e026c1a9830120a207c4126825103860e8c6e48aaaa2c70514238516186020c7a8afc3e722bb192c421515b86be0cfa8acc5230ebe1d528abc1bf079945564058ab2a2a70d7405f83e30602316c8a35151817e0c928a7c7a319054536503885ea29720ac1e98840a2930f9423751478846312a8a2c5410c45387e2918622995f32bc70e4db186be36c41bb8e1f158d450e147846ea2830d3c11f8348a27f04c41e5513d8ec21aca89dca5508e144e609886289b6736cc89bcdc310c144d61aa8a02a267027c04d81f103f22abc1cf872704a144c67478216a25f027404d838102154076182901ca25b043408580b301e9419628f90650a4144ae3aa8593096544a621d912902a230b2894c81100ca10ec1be8331068e0f141e381bf029e07a41198492a24f0bd43f743fd87fa0f12892cb4716ee38a45b75123869636541a4512184ea1d6a88fc3f907f601aa626c74d054e31343c7511d88a61f0c43d511b8ad605840354f6d8b663db2790c6190c2205bc0a08f20a0bb26a449a905d0d694466388911784161b8a25fc76b097d44563409113889621d2888c897221f1f1c886c44910e5442e55b8017002a00644ee4fc591460bd43fb46899f8a1a244214fc593fe231c7e2510990c233840b482b51835441e8828b8b110e2fea882c87f111a2e324e4c4eb00851dbe02c89c90edd440e353905c9a7310b42728d390671414618083530671003e0079050a073003c81c4fb9801e3ee27d1c00f1f453b960078ee49def003c77b4085801e0212543c00f150d3b8e0078ee28107003c041403f801e00fa043c00f010d010600780409db7003c76d4043801e010a52cc00f14b11e1e00787868f1f003c3c74eb1801e3ac24f2c00f13c932de0078cb69893003c624406b801e01aa623c00f188d1e060078780a20305840aa83c8a1ff156c2a150fd82a604ca855c69b12053f1e14c827698db056c0d14c3986b20c04636881894830f8c4234a13898612f461c41cd8d2607340e38a1d1481071e6468a13038d29067ad8c1b04520a3c4684a1d83ee3f1c36941cd839a071e0e38c3a8d73003c020803f06020c0c4ee8e371321008e0e483050641004e1c2834c802303bc1a4400f8026004400790ab1482008c0098011001e17dc2ef8a1d13ce0e3c35c4d039a06325a87dc7bf211143e63dd8872a1ef225443950f5830203ca879c71119f50f7e1ef81d1064943c633c85d6a1df13f42ee50ed87a20c0c50150eb8cda218a874c0ef069d439e3378d12a1a7434c10c50e58266189a869c2d321a5438e24b84930fd2229a870c7971c3912e625c86970d69437e3f58252a1bb3e9c46750db884e310286cc89510e91ae635c8022a1af14fc3d68754a1ab19044128e5aa07f1c5481f50c38c4642a62ca8754a14f1f0433d887a82d305a40b58862a14b0d142ee5083858e0bea83fc87b0fae21d283dc38701d233f27a9c45110f53c3644e90829b2b0b4410c4a5d908229564fa8962948b0c1c4b54a39904e210a514c89d145128c60bb895a9453111c43942b1857a0ac20d5c1b303560c72158c2b108dd289618685af12d5285e0528c3a8047290400780130022008c8538a249423209c4ea49a38c7220a442146e981ea0412145c3df1ea5) (ReplayFast.packedGroup 6 0x427e02d82730f1d393e0ae84149aff201c5e78be51fea35fc43987b922aa3d326bfc807179e202c5a18d7f22ce427c5c584491c9d427e8b383d116ea114c727d0ed0f6e44bc4384d7f9016201c5a1881510122f6c3498bcf213e35fc7278bed214621c416a87b721da061c2ef85d71761428e349818b214643b4897c67f1e99428e32c8301082e2b945508a571ca22dd441a85df176219dc5e0862f0b56428a727c8151012201c5ed8693179e427c6bf880b168634a43d5818b225e43b472884491c9e2e2a897c80b100e2d0c4048bdb22ca16345d887550ebe17848994e4f96ea34a40c587ab06021a4c233835308b6023416687570ebe280c59387271c9e357c8978ed717622c2433b80bf17820c7c2d5883719b5427e20b880715ca2a8452b880b16861164223845708a243b45c58b750f6e0f4484f830310e22ec432c867b0b1a16a45e0862f106e201448189091e960ecc5f682550eb945a622b9146a2cf112c22a8b8b07a22dd28b2c67f0f8221c28aac80710ea40dc34090eca28f1f0c4395133973e44be18085e516123b5c89a8b26a23319fc87ac4ed0ba9316e62d8c4aa1db016c00b8019002a276a86ac4ff219f147428f856109a9427e33f880b100e2d0c2ea8f610b262c24438887d116d422e3db8bf2a10b1d7c3aa8a96a087061c637504180b6116422b80170032005476d50378cfe433c43d50258092094a808c04904a1401e1698d789f8f3f1c2eb80ef01ce3f8e5a88fd18bee2bc27e3cb4d174a0d240728fc38bee2be26bcc05b1af13e8e02d86811dfa005c00a910b008200fc1a74f7f9aa22c627bac6ed104534e61848d389ecb0c547ba4f5f84423d92701c8811ebd04ee18a813a954f0d748a347cb8e722a9a3e4c7651c0519563e4808d0f95194632880670ca93dd611081b69ecb21640db4ccd90623332509c0291425361e0148d869ebf20ac803413b90b204ea7adc5f71ee93d064168f409e8b00e47ad4da586de3692785c8891fc50ec644783b09e0b223c8084ee1948e3d92760c3a91e0939ae4188e6a9d2f20c47854e6d86ce43b2145c3670515388e4158fc29c2f20dc8124e1190663d7a6fec5951dc1367634d8d9c813f20ac04f4a198de628626f5c7b52231377e41790369bb700ec8204dd591064212549c831152537464188e6c9b9f1eec3754dcd870a422a6ddc2cb1fa136de2c5916e9b6b06f47e34db3816e410a6d8c05b002e005400c89989b5b016c00b80150032277a6a5cd4b1b5136ae05b90f49b53016c00a8019002e29626bfcb5d100e2d6a6bdcb25041a2f8a675c05b19d535e600b8fa29ab70df422383469a93105c4304cdd885a3c02575c3e315cf0d4c6ed4ae388a20d1a569c0e907020d2a567c01d0265016e567805b15a620246e84adf910238ba56dc82b07b242ea56bc0bf06ae0c7a561c6651a25027e1ec8840813b108c828407d8602427c4db405b80b62bac04e8dfd013a2b7c6d6809f0e4a01f45614acb837a07a2563c8cb004a08ba270c8b909c21b4255fc2750ead2aee1028346956f006c0664ab38c420f1a159c47108ee0acc16f4aaf8f562274050c44110e5027e02d8aeb0d4a028404f87f50f56356a555c72b0a41298600f84d4942b0c0419e49b3888e359248ac7b11a911a2e3d18c83057a227a02dc05b013b388c571409b8ed63102040c33d122a08b203fc3011d81016e567805b15ae01f45618dcd1b5501f62f98ace80b745a404d805b157e2b3c03f807d0102190456f88a5013a0d441ca8389073e0e848068ab7155e2aac18081cf22661bcc6e48c91113d02764128acf1102027c04e849b093a105c1e784bf9bca218204dc05b157e2b3c050809f0f2a2b7c45287f50e4a17cc56140918c8238ba02dc05b0136024206ac0f32245026e56785df06661a2c5674091897e016c567888915c626cc56b87970bd2180c5638aab1b7603a437780d513c624cc4d38693013a026c048807f00fa28540408105021644bc05d838b201a0f7c55781cf1b4a3ff4192855307c20f8c7b449b395c6016c6d48ac7159e180c2ff8aab1ece2b0a4afc28d05bd12fe56784bf1ba1227e34986d2897f016c19984be8f2307bc0e044bf959e201c25f8ae713e628044fb868b8bee377a25fcacf00fe01f4040880710162b9c86a900c87fb190472d40d5959e20642f48db080bb0dd481d405b959e222455b84bf155e0d6c02d805d15c640ec4f08a0107fa2b7a02fc35b08461a4c37981f90da626dc4da89431412385c843405d900e017202dc05d156e12fc557835b159e22243ca805b140e230c81d8ae300be373c56b405f95be227c708405b8f2a01746ea84bf156e01fc42c807d08ce118c567888901023514565805f0ff21a546918adb0cb2188c313854100b61d5c407880710a63dfc6bd405f80be2b5c02e87951b9e2b8c56f8ab7097e2abc1ad8acf11121bf440c89e3134e0174050809f00fe01f4040880f201a36943af8d790fe1017e03e807f01022b3c55b8d45159601743ca84bf155e0d6c211885908ce118c444879703f22b7c56d8e110eea227c3aa875715c615048b3805b13c230cc8288f011b6e2aca02ecab7097e2abc1ad8423159e222423388590142027c03f807d01022b9c412805d00be1d8456f8adb12be1fc43f986ed115236d438688210e4a2b5c561869303f21a2c3d087a301aa))) (q (ReplayFast.packedGroup 6 0x2cdc80b833510162cdc59f88fd233e2cea47ecf1311f9467e4058b45066a201c5a1880916721d8459b864115be27cc50089fb138227e46e08881011246e43cb90e1190227dc8d984170a462ccc32f85d50bae2cd427486230c56055405b86571482010c034919e866b202c4038b4310122ce43b08b45166e190456f89f3140227ec4e089f91b82220415691b9167e1a544138ab1144629b43ca87b50e9227dc59d8b3321c246cc0bb86651836237c2ea891109b236744b086f3036207fc7ea833521094636260918ca37717ec57751b990162d1440591b90f2e2cec8dd8b3f166e23f47899016a37346d432c880b100e2d0c40491b9167146fe4408b36a37b085437151bba36a196440588071686202459c879523732cdc44091b2a36f25ac5028866a367209c8d951b59016201c5a18641166d46ce6f08e32a363062c37186e10b2233aa8d7c80b100e2d0c31686390c462cd28cfc26f1012202c59c880710f60f145a28415211a07048c781f104062cec8cf8d96a11b06ec84681eea35b016c0988129025e14fc29c8541201a01ac4dc8271189a1d5c16a8eeb23570a941e251a98f2e38fa626c05b0a8214e4094813100d6313404251a780b6202c84f8b2d15263a5c5958b2f07120d1c16582c5092a126c0ac8c46a34b207c24a51a38a461d728d0c6b1233f1bcc586519d878e2cb28cdcd2b1d2d46664fa914aa32f1e5c02f5195940224bc431885f0c220b042bd87a4a327202c59f519187120d1a8c7c21103812a8e34a8aa2a31b1bc471f460d85aa1e5420b880b100e2d0c4048b391a521ec43db8e45167a40344138761089611540c18459165e2cb4595830907a6239c47d8903138227cc4a78c81108a0ed4291860d0c562cd28c5cb2d061242128c1cb2d06122caa47ec80b11f945de2ae8544a2eb309c2a34d8f86a6363a8b7c5a9210b41cc41f508396d6073c5884a6794ce2c3a7e3c35306ce2c3a58ac18708b52906315862302aa04ca2a3c809100e202c2ea85d70e9e206c2a3916722d645bc2c58db709621484520887b030e33ac8209039059a0b1c7e380e300923b6c0e081ef00d20a9c58a85449f8f016c2ea84b10b16175c3a7881d10362024403880b22ee012c6d9801b0496189c0f6855d1d13019432b4a4180b6201c40485d50bae1d3c2a39167103645ac8b78db70a4212c42c5881d113621f406885c91afe202c4358a41011203bc07381810f9a012c31385390ea618b432b83cd00ca0bec59f8b711c963f1c6fa89f9170e24fc49a83e306a63a245734a41a0721f0c167854500ce01a42ae84150c4e0f144f7c0b702651d3e02d8875208621c22a3cd7f0baa2024403880b113620742a3874f210a164c4f74547a2f621f452089ff118e27e42eb80d10baa17242c584b10a8e150c03380690abe105458a886b0ea61f0c5e583c5207203bc07391751eff2cbc5958aef165a345e1ae84191e092c5643d8757030e0b3481c4a41967e2e1c5de88291c1127be2eb8d7f10122a5c841903901ce46123a7cd7f22de45ec2eb881d1036226c43e84d91012201c4058a4113f226a46e08d170f1a3dfc841874f2072164c88c875d006227bc59f8be11aa22c543788b9a962b1a4c35886d503e2092c2608b148e9f175c06885c9030e03bc073818110f61d3c5e583cd167e45d6539893522f6392c7e3917522fb17dc57a517587c6389c1a98419063e02fc579503980b6005481c50838f8621ec166875c9eff016c8bd85d701a2226c43e880910162ce45c08bb7230620a47b080e701c62d4c713841710f640dc3e190389a2f016c4058d7f10fa226c8b7917b148227cc2eb80d11012345c5e98b3917022edc8c188290b563d8407380e316a60c0471388fb082e106434d903716d62f5488e90389a2f345c4058d7f10fa226c8b7917b148227e440d84d9101245cc27684e90b4a13547bf8520948320fc4148b3514822df27bfc05b101635fc43e889b22f645cc2eb89a9126a37048c28f6101ce038c0249039231620fc4f98f7f16762e0c5aa8b1f07c6073c5734f7f8d2645e43ca887b08a63dfa68bcd7f22de45ec40386510bae207444d887d09b22024405806700d210548ba8d1709d2142c8418089030e039c0c082fb10f60f1c3ca87cd14e61d6c41f80311b7627e41248dc1230646248bcc69322f9420e02d80671016201c44d8069082a175c40e8809034a45e48bb801b016e03b400a81ed2105462e734911d14e546265e391878bee2c028c2cbcb22ff17dc58250839afe45ec40e889b10fa202c8bf886b08a6420c675875514e6092441f89f913e626a48c18e451eff2cfc72588fb0b563dfc5dc5183901246045e2517f9afe45ec40e887d101221ec1e387950f860b241698a73049220fc4fc8dc1179645fc8c0c5f715fd45fe7228be122fb1b443798b22a2f7190431c8bb4a2ef016c81c8edb22ee03c28bcc0e3019a0432285c50b0a1e15b28bbd0411f2d345e2d38d170ad945d688c858509e6134c2b6516f80b6175c40d889b1012201c405916722d618ac3118181016e0554768813322e6148427684e922de40e28b9cbcb22e317cc5cd4d7f900e35fc44c8bf2a2df00f4229916d84de0f128b5d16b0c56188c0aa85630cad45ae2c185590b49459e208862b0c4605548aac5670cad44ce07385d6a25f08241a350a3834a069c0ab80490211) (q (ReplayFast.packedGroup 6 0x3ccc80b82db167a1ebc3ab875d0ef21ddc2a191b5165a46b400783caa36b016c40582db167a2cfc392854b0baa13b42748f33202e1ebc3ae87570eee150c7588d29236a2bbc2fb8b36a3730a0c16f51b5901646e43138e95029e46d28dcc15b02be46d60db91af87463af280bc54b0bae202c16d8b3d167e34a44048031202e46d4806827304e20b2c1618b2d137203b405b8b2b061246bc3a887ef103a472a8dac54b0bae034440582db167a2cfc6948b4510122ce4349880716862ac45118a6d02ca03bc0c080eb16563b6c0d48275165a0afe2168309057e18b431c862716690afe4128e2f210a27e44f985af0b5a24fc50088b90682218467082bf11bd46be40582db167a152c59f8d29168a202459c8693100e2d0c41291af0c5646e484250178a96175c40582db167a2cfc6948b45100e2d0c3ca90170ea640348d780ef01d638bc5958edb13e609d450084e516593cce2a585d509d213b42eb880b05b62cf459f8d29168a202459c8693100e2d0c412875f236a1d543ad8795202e4034077818101d62cac3158edb166a09d42d58b2d1e6613928dac75f0a96175427484ed10162cfc39282db167a34a440491c70eae46d401891c5217a2cdc8e4900d04e60b2c1618b2d2397092c0db51c99016201c5a18641165e152c2eb82db167a03bc0758edb04ea2cb47bf8a551235471e2a585d509da175c068880b05b62cf459f8d29168a1e5480b8753201a039c0778181030e2bbc59583cd165a10b418484e5140e24fc19d835106ba42f459751c58a96175427484ed0bae202c16d8b3d01ce038c80682711db546d602d880b05b62cf43af875710122ce44038b430eda1dac2a585d509d213b42eb8b3f0e4a34a45a28693104a2ac45118a6d06a220743f687ef0b420b0c14b854300d6403409c812301de03ac0c388cf001e2cac76d83c703522cb47bc842d061225ac66251a7a34e1d7c8da50098b0640228ddca0509c946e62d58b34a36b202c59882db167a152c59f85d70baa36dc3aa90170f5a46ec80651a790162cec4048b3916621bc4260869305b62cf42a58b3f1a522d144038b430d6226ac4fd85d51c5e36dc8d751a181be020a8c9c12d08be020a2a5c80b0a962cfa6f1c8251bc535861c48f1e8a973584405854b0b2a201c5a182db167a405c806818502fe062c59b8795236a19643d588a5168a2094440885f140a27d442183cf09320f1c17a81b716593586405854b0b2a201c5a182db167a405c806818503162cdc8da8659165e3584595888f167e1eac5a28825232546764128e2f1a56348a80bc7af167d35864058d61167d3c7e0c4818b06913586199854b0b2a202c16d8b3d0f5e403459b818903160d242fb8a4c8a97202c16d8b3d0a961d7c3aa875723722cfc2c68f1f201a06248ce8d6116560d2440f8389071a1fbc6b2c29705ed35868ce8d651016201c5a1854b167e1d7c80b8b45236a19646b08b2d036e2a4c3938a05224e27d448d8b2e9ac3016c40582db167a152c3af87550b1a3c7c80681851aca148c8dc8757100e2d0c80b8b45104a46d432c83c704da0f3c42189f3140224bc6918b2f07ea01ac29c8d611669467640582db167a152c3af87550b1a3c7c8068185031235944038b43167e46e480b8b45104a46d432c881d114a0d245978b2b2327348c50289f51086246c1e7919c9e3f3594405880905b62cf42a5875f0eae00c459f901705960b0c1398b2d036e1c9c3f7881d0495359640588071686405c4c1d1bf1689152e40588071686405c5a291bf10162cdc40588071686405c5a288250cb246d441f89f31402218c20b833516660b6c59e854b0b562cd433a8679201a427c596841d152606dc5978b2b114308246b2454b9016405c5a28659100e2d0c41291b5107e27cc500885f10c60b044fe89a1125e27e44d4833516662ac44048b3914da17dc2f98aef1662228459d86931a26421459f872523263c7c3488599234240340b2867911b62cd44c186110a96166a8d0c6930b223bec28b8049096a468278fc05b0cb2202c80b8b45100e2d0c412885f11422cec59f91930e4a344c43182c1236a0b6c59e8ab114da05a460d88f51e3e40342c686751df63b8c59a8049027240bc0db80ad02353c7e0c78659031219e476a8b35036e40bc0568f1ea327202c4038b43104a218c20b82db167a427c8d38b2d103a22947ab8ec0a02f202c4048b3923262264439918b16761a4c8dc875f202e18328e1c47f1045405e40591c303162cdc4038b430cfe405c806888f08922cba8e1c5a90b562ccc33b8b34a373062c40582db167a1d543ab858d059a40328c5c70d2361405e0c591b51016201c5a186770cfe410459a900d165620a4229918a98fb09543a442db90160b6c306cb33066b202c19a42db90160b6c3068b37236a2cfc44c88071686202459c87610d2a209c33b867f0d022cd480685ab0f7239444398b2d208211245958b2f0612223c842460d90162cfc16d889918d621d43db87b9201a18340c385a90bae2cca16dc80b05b62ccc19ac5df166d0b6e4058b372372405c2eb880b066a1754276900d03022d146138b3b0f2e201c5a188091672190444091b318fa0b6a80bc80b202e2cda8e0ce051a56452a63ec62b0c4e148c3168c8118fa38ca8ddc0e72375405e4059016a33f081c12748fd81d604b405c43359016) (ReplayFast.packedGroup 6 0x27c421d812f092a12641c381a2a54f1eb43d79038a20b44145c4888317f14a96263851b25471564259519f83b2467a950c31111f54a7e3dd887a8e171b84375870b042d4a760f08330a537039c81c443992ba10e294cc70b0dc53cc608a8f30a49313c492452978d0219fc6bc5295913a21ca939c185079a255414d82789dfb4a5433f8efd10da21a47d19255842a0d3c93985d31dd13bf694a867f0d023bf4076801508ae47fa77ed2950cfe1a0477e887308ae36a277ed2950d021f1c3d88efd24aa008294ad299252e4a5294cc01b24ca4a6422b845924ad4a66932887b0dbe473a94bd29710f649ec22f927d0bb94a5e22b845910d6495492b8da9010e48fc1a286eaa52b33cc43a8871250e115c22c87b124aa4a4e00a8020a5230f6404f928fa0060ed2946c12f1b614a2e0748387069943de3dc90f6a51308241a7528788ae116400c528584120d32941c2e9049149de932868124ed48fe00c84f3247d4a061068c9ca4ff03941a649818f62260293ec4f7008549ee0779242a4f300640105277a4ca19fc00a5273a1d20d3c8e7924324e600fa874c45921d149d680386e6a4e713dc375527188760f1a936c20d070a1c44936526f996e215a936d0431cdd49ae16387f2a4d3005400c89d2a4cf16540c582d5002d499607685dca4c71114675837d0886498681c834aa4bf1ecc3da903885471fd43f682a305ed497648688d2a4b71a0407786df0bb949663d8889d10ed477e2a091de98fb31f41e2525789ee13e400a8042a4ab084c00b87c51935494e00c8015002e279a928c015249f005c0104fb9842a3ee42ee4fcb92360ed43168fca85f70944127829f05f549361bf912e9b172e545cf8b991b162de2925c6e3042a352a924c7170dc9491e2c284faa48b085422b8346a4871f143e39038a48322bc438523f9dfa1772676cced0d2148f616282f8a16b1e7c85a523b870e33f291cc7111f894426442813aa18f394443987b720713dc62fa8bc4880b1fa43ef82aa88071014201806a8d9b189c31181290a7201aa0a4c883104a108c366869d02910a3e1f18883104a25944fc8a07218e11c46308e09051e44240a28f709d5f0e3c1c6804a942f0ffc75741ab906a20cc5b3414987c60d4c1808861140e28145068935127e27d446383390676382461480b1063e06ac0a48555142d48de6588a489c1f1e5c7078d96a46b28f43498cda9e7b1b8c79e86e684e309c400b52338f8e21ca918c3f507e601aa917c40107fe01aa916c525188137ee34a8d8d0ec237ea915c43b068d1e964308ce10f49450e14a914280c70a440315229929a3742913c269078948964398875059e165400a52238f5a1ebc00a52218eaa1d6c16787ad1ff532a63038a731951487e90f8b1d0dee2f4a90fc6ef0dfa2c7a90ecbdb0dfa2c9a88dcbcd0c5e2efa02dc05b2235003e02d800e9fa7016c7e94fb980b63ee2772c05b1dc93bde02d8ef69dc7016c771401780b6005a00ac05b0029006602d80189dfb016c77e478780b61e1a3c7c05b0f1d3ac602d8eb093cb016c4f24d6380b6358a65bc05b196d312602d8c488097016c025404d80b60132637c05b18dd01ae02d806a988f016c623478180b61e0290dd21917b6201c5ec5219901a20245fb5217857e2d044088bd8a42b16b42d78c44a4271bdc0fc8c371031484602d83c5078e09b4094806aa41f0c7419086b5028e154c4694c8d8dde074464682950639483602d8d79002a006400b80430dc9482e3d889150dc213bc67552098d261bbc3584db9871636e2903c8d30222237a89ec6952279481615281eca4070e2c7ab4ff980b600647fc4e4780b619ec33e8e46a403016c90086810cfe0052900c05b0d0219fc00b8efd13ad47fe4399007069d47f65fa8423170d47ee4d78c3323ae200419e51f996a207e45e3511f80b6447a8fbc2a9054e0cc28fac6411c6547ce3898516a3e3016c3c08756a3df22040484ffb80b600647fd504380b60d2c37390430dc547b62c791eb8c5632ac3118eb382aa27ba67acbf111162f2a4d6c88d170d25560c58eb288d333d47fe428d86aa07e43798693039e1ad44d289ad135e30cc48e8cbb113e1b5419c833d143a08a418e83210afe05cc1468469028e236c4aa51e99b86227a8f3d1e517f620a45e151e5904a20bc5e051e397e620945fa51e1977e20bc5fc51df8eb61d541678276a3bb016c00b8015003226428edc2cd04ed441e8838bf6a3b339dc59f51d783f21be436a4e77873e229473b51d58b1612c42a151d3803e14f413c51d18e2a1b8a64ec7171939473e076834ea39b1f1c43d49ef830227ba8e5c4f90ba9472638286e2a38f04a41e551c584da1d5a8dfc1870bad35060748d40a36b1e5c59e51ad8e5240421b2c3651655469e0c590178306189a48fc91f119d3cce3db88709e3b0b9c3f9460d857e3c722a5c5e316650cd6075808285b7061c05c42bf90160cd4599880b167e0b6c59e82bf0f523c4c598870d1f2613dc69d86e30a9617ec2eb8aef01c6039c76d821120190afe405860d10160b6c59e854b167e34a45a28807168646fc40582db167a152c59f8d29168a2cec4048b390d26201c5a18ab1144629b48d387250bae175406884ed09d23ccc80b91ad201a0594077818101d6061c59583cd1db62cb40d482bea35b016c4058b3f0e4a152c2ea84ed09d2))))) (q (q (q (ReplayFast.packedGroup 6 0x10362f08ba484934de49ba84110f22023404482d505a20b1c314862326f6145465a840d159e110c9c68687100e1bac3978481101e215c902847904911206240848527154e3645187f2959f32d4403808908221e443148cb50c46103422e937b058e0b54046937926ea12d45679347115a176442b815313dd4d8e9b18831105a2dba9b1cb77106a2fba9a3d36317592b3e05a84170dda1fcc387872910fa391434385d9068627bc032815303d20cc430681b716ee2dbc5b58b73210620b49aa440d811211244368857101e10340a98acf09a932d604484110c524dec3118659082e12d4376938d271e32d4221934727231c4c395935f26d14d1e76e82d105aa4dd420b84b50dda4cd205ac0b5268d4cd632c8bf3152e4d7c3758e4526322fd44318a0713521ac47b84cb5882218a4311938f01124dec32c82c705a20b5420b84b50dda32d43958bf525f23b744318a07140a26a44fa8bf3266a0afa9c3d35f270d32d622e8edd082218a49bd851526ea105c25a86eb0e5e32d4409538f9dba02249bd841708ae19dc601871317e63914087932f057e2dc47258d1b1212201276ecedd16ea20d45f6538d81124dec28a82c705aa02349bc93750fe621b4392938d088611fc24286872717176405b938b1b654e3643688a8a7174d1c08653279c8a4e144318a07140a26a44fa8bf3152e4c9a9c4ca9710814e1e4059340a70b2e849a7c5f317a132d63769107263239141bf8cb50492070c627934f26aa03a453f53838bea2f3a9c0c5e317614dfe2fc8b98a6fb33545fd537b89a6135c00e8a62a6f3144c2b084d6a6ef15843f953758a1212b4269537397020f8c59c537197ba2d145af8b2917ce2e34718830106aa0f8c5014e0786be381a9b7ca0711864c7a964cbf117e621fc5fa51fb8c062c2a3c8d2c9003e47ec3c886c326ba4dbc00b812f03161894720853904ea133c3ab87090e361f429b7c2d126db09bc0e0535d88a6115400b4791a3f64b2400f8417096a1bb426a841109a601a42b091210a2a1424311818b24ce005c675826f087a114c2268ee926ba1cac392936b101e1e429b5c65926d24be697c8bf2a6d34bd47228bf526ae218c50389a90d624d9e54b8bf2a6bb062c00b82c708a610f41378ceb26ba203c0e081ef0e5218a445683bf10ad4d961df8628a6bb44847228659082e1bb497a910726324d743948bf510c6281c46188190bea0d4412481c326aa2f129aed26726a14c5e5fd8bdd262e4d729b1c5e317e14d865ee8bef17f21a549aa535fa5f62fca9abcb1d17a62f545a990e11b8638a297ad2f526ad4d76594805d171947ee35f91faa6b718144188b74a6b30b541668756a3f7007c26a841100ce47ea9abd31b17f54d3e7229319269e4d5632c86b5134a28049a9c86307a94c6698c8bf8a6a34c34397534f974e2f742f19318a69b26944d58a0113d2218c40c8bf8a3f747ec9a5c18b030618928fdc01b23f54d2622c8457002d4d1e0a88132a68b1c64390934397e64bec9a0c1b716e14cfe0db8b74a67b17b45ce8baf0bce2f32994d31117f24ca45fd533b836e2dca99cccd5264a22045e253378606346a99aca97013e2c447ce8b6aa5931afc96441578212042c0ab80cca6671a6c369533196e22e1c59f8bcb116e2c12997c5a917594cb68fc8b1aa483111c920532b8a121752994c88b17a14c9e35892e1107d4b26964808b0822006c00f84d500ce47ee099862886c3104431440d797422ca45f78bfb17ba2ecc5f38b5f1616137c3e581f901ae0d848fd89a4a64726a46e09323264b3914990532397aa2e9c5e98b9509be3672990c6b50f962cf40e78b20a63f3c1c40c531d97d62f645518bf6a63720944168bec88ff120423f87f2a6234c6c9888bf6a63721fc4428bcea20f4414883531997d62f645f18bf721c234343e5531798e233527f6cfed17d54b965ea879717a54b26964801f25ca4c56392871909a54c4e97f8bd4a62322045e6530f85ee4c3645487f2a61707e4707530997e646a654b8bf517c22fa45eb8bad1e8e46a2983cbdb15422b945f28b2716ba2d0c146c30105194c165fd8bb10cc62f3a973d2e7174d4c0e5e3866317514c065fa8bad0cc62f2a964d2e510124b2297ecbf517c2383c5f44f479e8e2f82964d2e52592007c26a841109a61584284871325fa4bc297fc82d1c1d39167228bd50d362f4a97ec67525bd4bee5fa888117954be65fa92f791062e1a979d2f317654bd6412882717dd4b9635f92e4a5e7177c5e852f1a24219542cb52ef975e198c5e652ed97d22c8c5eb8bf1167e1a546d24fb397a23ecc5fc52eb9a1a1ac2972c41125c94ba63208bcaa5cf198c5e252e58c464b8e33a8c02a5c319045e252df975a4b762ef8bcaa5b717d45e552d5a5aa4b662ef92d78bca2bf296acfc317494b2635f92c8a5a70c0490952d199ea2fca967ca97134e27d496687f9104e1ac45ea52cd98524b2e41f864116fd4b2633d92c78822188a962c82717d14b0e35f84d4a583100403552bf8ac2133a95ec35106b20d2c88552bb825205741e552b98ace12ca95bc06b256b14e477152b38eae1ddc75892b1a23e471a957c18703020f327f8c181016e03d2656c6951fe108b60e78367045910ae377889f195a2062214c4290856306a956c1f70f361b4a934c01724d14aae17a871104a14aa662484090c9e) (q (ReplayFast.packedGroup 6 0x1f66229867b003103569ee84af020a035c9f98c4901aa09b43ad40d5a7e6041406b8c4907fe193c2b384d70e521c3c28a937927ba12b4257801f096a4a1c06a843d26c20064407859503d618ac1e187d881ab0ffc9f886ed232e4fac231801f003a113c0d2880f019a4e641d380d4a32f105c16682c7089a49ac155887d03864d5c5ec8bf917d62c945f18b5b232e2e229abce4507aa4d5c35a89a5135628044f4939100ba4fd62fa8b1aa7e74fcc8b347d9880a0aac93587d90b2e00629f9c10527ba12bc256937927e2035c2b384d70a2a12d40c5935526b2305c3d68018a6ab062c97a92e326aa00629f8c45308aa006433d87b70b2d4fbe40c8bf0a7db1c7439484d0a50f062c94353eba7d2118c0c3818b0bb54fa622785d50cea4f9e00b9334a7cb19dc9ef8c6f10e14f8e9f08bcf17ee22445c553e1a7c22e244478bcca7c3222c4468b7ea7bf19dc2ea53dd81ae4f6e35f8032a7b34d6413687570eb614fc3e853d7878618aa082c6bf02094f5630d87550b2a1f424fbc9f716c94ef641593bb277a37d29e9cb731bea2d029e8c36324254ed600e854127694f3e5fa8bcb11122e1a9e6cbd1279717dc58553c9831619d4675801905aa1baa9e3c5a9176111960458464a78b0b5443853c3838202129e0cb3f1bea2dc24d6cbf1135a2fca9dbc5950031041608280d7276e186c9d9818b0066007c6fe8018a77f198c6f153bda0060eca9ddc3d907a62cba777cb7516ba2f945fb8eef164d4ee65b5891b170149ae16a926aa6974d2c5e7888917154d2e441888116fd11960468464a5f74ea472352878116060c720862a820b035c2b384b508224dd49bc803309ae007428a934b020a18ac40392870316312497d801908c2165433a934726c30bcc9c652fb8c9e312437682d505a20b1c37592fb0e5e4e4c32c82d505a21bac72282c7059a4d8c20b93b908ba32dc15581c326c2218c50389a90d6a3dc45ec53b9831602343438417088606946dc880f26614bee42587f2a50f19dc4038c02820b035c2b384d70a2a00cc9bc9375082218b420b84b50dda3b7408293b703164bec00c92e30e4a1c4c9af8bf326ce4a1a97dcedd0c5a1bb49aa87250e262fcc9b38edd082e4bec9435355858e0b5432c84170dda4ee45ed8bed17f62fdc5f986950e1e1ca43f98be5164e21f47078361044a4d529dcc2c705a20b5432c862d082e1bb437586572652057c0ad928726320d8454b83510e521fcc08688a908863bd29dbc0d7082200cc00e93b5a69618aa943ce45107e27e44f989a914024df435892e510c1041600e934b0c56062c33b867b250e195c07a815f02b6041496a534b82aa060c09940d78d7e035a865d0cb1a451e461af881881af1e4406b84110eb60f0c3144ecd8e4a1c4c3e847918d7e1e42567cecd00291e4606b879108224d2c9d98acf1bfa188a567c411159d4ece16a875481af1afc06b53b19b8643829b2cc6326ca188a9d7c0150b1a44e29d6cbed16ba2f947148b26a7571904421529186064a42892cb6d224a2c429d4c5e324a54e9e3e78da8a74b27bc31253a39e1220629d0cb7316820c0c1da539f916e2c229cecdc31b394e6e18183d107694e66082834302194e5e59f813b16e14e560db8b76a7232e148708b82a717023422d536b8f2e219a9b2ce41095e021a984c71526114d468418b2ca36b46d459d534d96be0d645a253358cea4c8e00c80151db54c7605b80f2a0e32fb4743c79717c911ee5c3888f1795092628985610b45035e208824901ae3a1c40d82490822035c3118e8710da11ec9a5879120e24b3e9718018a58f07ac1555071882218a40988ff19db62a1a743d36510ad035e23d824908224d2c9ba8791082e12d43768e8725ea41c406b92c70cb23fc496780190b2a4d7c85b93270e564da285bc715216d4b3e32c84b50dda4e442694ff19d0e41c4963865925ea105c25a86ed08760afc9af8bf3259e2fd45028862890717cc5d2447f8c5204c440f803f2245035e3c8824908f641c474392f5075210449a59379082e12d437687250e4e1c3426984d7009e006403486290c4619d42ca865910361fcc17b84830876202c23f8ff11d2a4c1c08180d72646281c2408862a0e33a1c208934b082e41c498e84b50dda4b1c32c92e324d2006400a90ed1ff2442c269887f06c21ca41b18ffaa0e33a1c208934b082e10ec838931d8c464b8c949c019252541c688384b50dda4b1c32c92e3003200546d68ff909a61ca41b083751ff53a1e208934b26ea30bc00c80152072134c65592530bc641c47fc447b849210449a58417011a0b54168843d08a60b1c22686290c460efc23d880f10ae201c3068c0f196b21f432c93750dda1a1c7438cb4981f303c5ad83531711303e6038c0e996b0a2465a8a0710c621bc41685f517d532d649f88c3103236145ad447ba6f24dd425a86ed08f632d498e87130e564daa98ed2f5266932d6392870f0e524d4223dc6ed08f64bd432c935f0dd64c9a23dc7f3103622a21b0d2f5269a4df44318a071186206498e424988224d2c9bc8249271632d4230836114c6188c33a859508f6201c9a3539397ea2fc44428bca88f7228c9c6847b10ad32d6208934b19694e2e208934b27160d849bd8a630c464b8c392938f8e564e1a9c5c411196b30bc567c62914c7006400a8a6309a9120644084799726) (ReplayFast.packedGroup 6 0x21cc33d8eeb0f9945360e782570f2e20b482e914c846f08dc16b5399a7322c9aa57c085010e020c9d354a797ea21741478b86a94b2e0c2118b54a9372fc4784881913d226d45f4933317c1521e13a83cca6eb2e043b08b8486574f6c195531793d226d46ce432b90160caa423ce4526ce3d245eb86b1135627ec5f99389108e1904437432b8d7e4dd42698d9b01aa502c89c93170e1e521c01091212936300c2ea86750655526e0458089025e1f3c1e681bf0dd5521e98b80d5290e300a195c017042209bc9b6832b07894c5e35f8d9b101e134c06a940b227212d437693170e52529489094a726524bd460186230d42196433a801704de0f141e783f1220e52b4a57949b29631f2c60c8d8ca9372fdc5938be517161e5ca4d54af8a2a2faaa56cbd9163a2e04972949aa957005c9b68eeb058a1fcaa54c017041e4db2a53c6bf26ea4d52a52c9d7294317d44ec53178d7e366ca0591390e5e00840ec8c030c461a8433a94a0a20f441c98b8bf8a94747f45ac54a1a6da080c928549f8bc62ea2a4ec5e3174d4db69b68016a9370dd470a54998f564adaa4bd121010e522e3aa94450fa1502e35f84109b37502c403948a81e7366c0794a8b811a2a2aa4ac215068d522e35f948b2816134c392872b2686202ca055493940e3d1e5f08dc117d236747a38baca9234be49a04de7a88a430c6f353a5a74a175aa47c7070e26134aa46ce591ade246aa45d40b0d7e134c9ba872527be4b7aa44c5df17593d2623d8bf289073d242418b8ea8ab51545d852e9a5d22fcaa23d44717c9502e35f940aa90f4f7c36d8e7aa337466c48d54858c0a210aa41c91b1a563812a40c60510864eec5bb8b2d1baa2d8272cc1f91cb151fe42193bb16d22cb472d8b60a8fb4eeca2d8b2ca8f7039481c547996e2246c5c354778bc62c5aa39c5a91fc94f264319473279151d66bc9039069951ce3cb946aa8e30d6459f5397a5924e5aa37c0b7007d3f367e68b76a8db2dd43208b68a8d72db420e8b829b3706246cd52efa5de2fe26cdc1810c4927de6cd8e0516ea27dc5b44247a1c6091c24c50c38a7e430aa34c2e50555519e13893c2802700fc0208012a15314fc85454659b5a477474b9268a7871d5c80393c30fa1390631386290cf63902a31c16f023951865e38cbf1725517e1dc83b50572098aa0ec82b283951765b294551be950f600a81272879516e1f18b60994332845114eb582a63ad2a2cc20f069d515e0328127010a09daa2ac6411749514e24a8499073a39e2a28d3ab1795074e92e81d2a89f2e1c20c8b58a89b0c245ad544b9b523ba452c40b3816600faa24c6771805511e3208bc6a88b1d54167875aa8870b2c375544186b20dc4578543f96d613945a9543da86a01aaa1dcb5915262dc2a1cc1d7038150de4158b70a86b1f0c1338756a63b04b404147d9a63a1f62a19cc19013d4c761048347069e0e2c98e54319dd63ba2a17c87b284a188aa16cc0f167d50ae1a3942983e24bf29dbd2c905124b6c9db54278d624b82a12c58f1c81508e39484d2a8432d842118b46a8335064a0fd329036d50665b98b6b16224d445ba8b2d16da2ddc1b794189f233e441d9541d87b20ee2a0dc2710ead50666388c94a8231a8429c8089282e189c0c480b928224c3aa0bc123025a5044035541583f210aa6cdcb8d16f62dfc9ad8d9a98e331c47fe53f18c464fc43145413802a3fec8ee8ff9201a265c9dd8938a8233ebc04151839c96460aa07cbab17924f2467b540d86920d1c01f820f2071502e01984d309aa104431480670a12300c4f785d8a7e3061405a4e87901e06da1b0c36106a20cc47844361a6c60d8440c93c927e2278c4f089a714021f2c743885ea813370c433540796e62f645f58bf716b61d845498d0d15352a8e1b0881927ee278c4d38aa2a7f713f42ec51fba6524fec5fc91fb17a14fee9b193b727f63bd440c5405979a500e2fb8b06980f301c6078b2aa7f7278c4f089a714024fec5518862a80310b45ad53ffa65206dc5b993fd96c617fc5b453f796ea10b45ae4aa3a7ee10b4551537d97ba2fbc5fd937d183238ca9fdcb7517ca2fb45ae879709c94fe65d08bf90bfe2f42551caa316d54fde9fb8b5295472a8c5b753f796ae3bc454d53f396d62dbc9a886950d694fc65b5841d1701134648084d10ace188a9f5ccf721c22f229f4cb75083a2e2a9eed10716e62e2420e9318a7932dbc20e8b84a76f2dcc5ad842d26314e660e78b42a6d314249aa52fb85da1fca943c67b0cfa4bea777c0150265397e5ba8bf7164e2d745c5836308323bba3eccd7920720d3a28ac5f517910efe9dc88431c66397a082cf7f166d035635f80d481af2f843cb8be881ab04149ee8515250e12bc00f80d501ae159c25a86ed09ae1c943958713077e1f6403288070cad1f6620b8c4900d604a40b0862b218a4d7c32c9368877f007c22984410fb20bf4315815507860efc03582ab101607aa9abc7190e4a134206ac6bf01a9465e16682c70555431622690c481ab04149ee80d50a2b12bc3ad9359182e0f0c315818b276d035606b937901aa4f7425684af020a4a1c28a919726aa19549ab9347273210f400c86750b2d4e6662483ff08c60b342ea861d07954d5e22693e9268d4d569ef8c02a32f300c9e485d48a2b04149ee928701ae159c26b851526f212b425a916726aa))) (q (ReplayFast.packedGroup 6 0x1fcc16286ea981b30346cdc35f06c62c4a6c5c01905ee2402638c3c518e211fe161847e98e3007c13c8c710031348612284af0c521a8419586bf025203545598d21098e01ac88f83c504ca0a5c48080189a434bd432c80d5096a1bb439994bd00320bac23f83c5079e447c1f894d1261a15843f9879510be28144fa85f91b1531c6480829707892ace35f8812950709941e249018b0e16543f94513970a348c5ab447f84ca0b3c9bb806a86571a8486194450031091606a824508fe21f4403832b0c46156c9ab887526bd0cae6cd8245100e0cac06a84b515063e6c89c86a10a2619ec33b8c71002e09bc71f92270789144e122847f100e144c9af44dfa60e137c690933889bf22045e4932d1b2e2f1a23fc47f2816188a23fc245100e366c55989011f361a84122832b01aa11fc26f867b002e38fc913c6bf291e206ca5982a509a61cac0f74e3f9132394226fcd9b048a2acc4808f9b0c5203541e7847f291e0f0432c84b50dda144c26f92f5261a035c42f8a0513ea4e245f944dfa5ea196437686c30e0e50a40e0447f9f3644e425a89d113b611fc33b84de88ff3e6c89c89d113b6209c32c847f29912ace48082451b3603544038ab326ca489ca674ab3896a3e6c89c86a1156619ec33b8c7122da005a638c9d113b6137e4f380210dda1c64392870d1132265c4e5899910e61d8426f87951c7d2ace7cd86a10cb212d437692f5262a532474783c504de005c2c885950cea1bac559936717e64a1c62bd2e9107d2ace97a86ed0e3e2fd406b949310bd11fe386872722721bb44e889d31332264c23f930b13b924061228d9b01aa24045418c630c46189c366812f054a2acc40d88749567156c9ab853f1b362acca5b94669567156c9ab80209507144c06a8d9b1c82502ca6349019b36035448094a70c45240628980d51b3639fc55994c68a274c5412244d19132315a122cd9b048a144c2688a8325a220344804a8390fa215c96844d181aa366c122851309a21afc480c4112299134643e8e7f10ae240463189d713b621fc26889d2920339fc559913913ae276c44589d88a2709146cd80d518e2144ca17851301aa366c1228c711c82531c06a8d9b156631c2289cd9b048a2a0c28993ed0ab64532289ca8301aa366c1228c711c821afca5c832b0dda1ccc28989009c8344843109486920312d48a6855b245e4b0c3d58e410eae240413683f500d54b0e8a68621079a09b4139875300d60fd40ae890128224eba541c6bf048a366c06a8e7f284631c41228d9b06560354376936910ae4b0c2ad8a82a6d34da43d58ab30ea94da632c9369294f156c908542fa29a156c88ed14d0c42521c1e6826d04e601ac0ae8021223a4eba9e1cab329154da689c86a10eaa48844eb89b913a6276c3ca94bea29b18a41e0875aa23b062405c4e418cfa04c462993ae98e30914a5c8d9b01aa188c31386cd0ab614fc1368c7127da0f14136812f18c60a949e1812f223a493a638c6bf065609146cd86cd04da189c09786230a7e52e406a84b50dda0f1463183f3054a240477b8eeb002d24064eb89b9132e26644c993a3039e31c2268c7ab10f509166cd832b0d7e531412284d110fa53047cd86a11202215c1ff83f709a64de439481ef295602342ca82f70fe5240626889012651134612286bf284639046cd84d11f361a84a5c8901298a1afc19580d50dda45341e28e8f14424da28a6c659096a0f3c1fb82891ba62d045f58b2517b245345f14dd39c8a4e8c4f189a7284a20b45ea8b3d1ba62c82a12d3a313c6269c72294cb295a46d435a81cf163e1e5c590530d97ba2fbca588bfa9c831afc195881289a309144808d9b298a1afc06a84d10c46533c289942504d20f141ff82a107e64c32122c9011b36091443e92c910ae0fdc9e74245a9721afc4808d9b298a0cac06a8e411f361a8412283c51d1e00c49b4d2e326d94cae2d48f40848b366c06a832b29721afca6289011c823e6c314812900361cb437686a1265603341fb83c10a121cbc0d29369180619d42ec80171b66080c75e824526d94da61028347048a0702995c659096a4bd45f9928727120f3c1e2826f25c6005a943c9f913e626a45008cd51f67035c42f4e41a99e09a41e283ff07e64bd45f8872f0e5a1bb49958fb301ae50e40f88205294e50b470a4901a98a1afc6cd80d51c8204bc9b492870e52240461780170f7209bc10182eb05ad4a1e9b48d9b1c8204bca6286bf29720cac06a87330a12144c9ef942f0cf64a1c87b8016a50f3904094928704de0f1497d841500d2135297dc7b9113a4beaa17c0d5285d4da635f94b926d21cb2a68cbeb17ee52c45ec54c5a972366c19580d50dda4d9432c8f9b2272275c4dc899913a25314a6889d30f2e20b470a887d2652221c42b83f713bd53466cd93651f3644e40428677250d533e31186270ab604a403554a7a5924bd4603881913d2278446189b51402529c06b8861294a4ccca66cb5708462e12a53cae914b62a945f38b4517de2feca539332a9973c2470a54c99f36531e89c8020a98b00fc020835106b20d344ee54c3825e0f32a60c6230ab64b0aa5fc82506de3852a5cc6bf29721c3c26954bd8cea4cf2a5dc5910b2a1baaa5cc6bf1b360cac26a84d3082201a438b91390d42188c0f7802125c652de9b68211002d52d613481c09bc3035c6f054b390ea) (q (ReplayFast.packedGroup 6 0x7425a86ed2162211e263871300d6211c1328e98a163135c0278069103e202c2ec80cd082a04341e280f105960d1a7a3c4af0d4212d437680190cea1afc7a3872b26113d1e32c84af0d4200642ca86750c5204a4836801f003a384c40f880b06920d1c06680f304320434389804e9a430914257862902521a84123823701aa3d1c33d867711361b0e00c8d2124661b0c39584828d871b0c00f81eb0e62131c23f4f47848a12bc3508247065608dc06a8f471036207c5519231098e45ca7cec64117913d1e32c84b50dda00642ca86751e8e1cac39093089e8f4bd400f84b50dda384c1c483470d7e202c10c936717e61c4c26b806904f20f141e7938915672acc4fc4e13895a007c85b8bf525ea12d43768fb3140e28144d48dc113ea4eb470993671c8a509c7174e138dda13247a34df1975a362e2f28b049a430fc41ca8aa2995b2fa49978cad17ad34369678bf498e34d9c5038ab393522f5c5598a9b16792ace54d8f9d16412a8e1e282c309291b0e36184cb08ff48c4690806a848f09142578247046e1c9438c801d08fd298e17181b7140e26a49f9447f89ae019c6f88628848f08dc4038245046e12bc3508a63048e11fc26fd34b17f62f444478b8c88ff091c43e82370e320914257832b0d42298c97a872501aa12d4376847f17de2fec5d08bd117ba33543b086410bc226ac5d989fb0cea211400c83cf05da469223fc2370e4e1c64122801f0e4a202c123887d26f212bc3508a6306560ea438680d5096a1bb423f867500320bb440f87f3200e0d1c26f447f87521a1c046821909022a8a123c2370e321c9426b8069048a12bc3508a630c5204a406a8ab318e219d400c881b101611fc1234c718e4e1a1c046881b1b152ace11b870d0e4a1c6412284af06561a8453193850e4e4de497a8e450c5204a41d4865901aa12d437688a51016120c33a801905da11fc40f87f3078a1e5480383cf068e4c1c42f8a07140a26a44fa932125c2210a551d191260d298e33d8e3f003122b69bd86288a2717845d8427d86aa0c045014247882a0f1211fc85f0f2e144a11bc245095e188c12284af003e007406a8237048e18a4350832b1be243f4032814f10ae09f435f880f289212d4350862926f62a8c43e88ad047e1c5c9a0423f8caa1cbc11f92e314c52a8e43e86590dda2254451870f0e524d8c14494252675091e1238245095e1a8497d4247a89209142578629046e00746f8806706563b74350865901aa12d437686bf15464d9c5f9824709ae4b8c00c8ab30e2e2fd494393b7259a47bc9268b3695673b748838bf10bea2da458d8e1316fd091e00e8df1029e019487e84ad048e1cbc4538499212e48f43754247914e091a551c0d5048a08dc257832b0d7e18a400e8df1029e019435090fd27e2196400f84b50dda2134559870f0e522a8c0f4836186c24f72559c245046e12bc314801d1be21afc03384d695472ddc5fd930d07a62e32426c6590dda438c426870f0e5250641be839323f5213687183510dda213438893f915462dcc5fb8beb17b22c94a03876106fa2a6c91b8b4095474fe41a88aa306fa4ffa426c6ed0e660bd42498351070a4fe45519406847f0ba4249823f05ad0b8e9e4885e846f091425780d50c521a840948ab30d7e0b8c43e885707ee1cdc33d887300321f1c11b47378e6e2fe45c4888917991cde39b8887110a2dfa39bcbd111222e32171d4490e6d08de87b872d0e5e131c03583ff05c6215c43482368e6f09142578ab30d7e203c19586a1095a007c06a8c7100d2131c426872d1a1a0fdc5f886590e6e1cb43768c030cea006410586eb0f2a4d5c5fa942d1c2a20b45f44d0d878a32d613c8c0785960b3c375484d848a31c403484af15661afc9bc832b0d4212b400f80d5180e1c4465a8d0d0f6a1bac162884d0fe534361fb884d1b1532d642b87d721621baa638c245095e18a40948ab30d42035403583ff18e1301e12284af15661afc407832b0d4203543768d0d098e1ccc65a83f725c61a1c9b293570cb20f54603933926fd32d61228d0d098e01a4257832b15661afc40786a1003e035442b83c504f2023465a9365973a17cc5e64cb58d0e1ccc65a9357a40617c265ac8a30cb21bb46038cb507aa4ce640c89e1140220b470a88630f2e529265ac8a3167a2fbc5c28b57084632d2686c245095e18a40948ab30d7e203c1958659096a1bb403583ff10ae228c26b87290512374c5f58be317b22c945a0882d0f2e073c42f8d0d1ff92ace12284af0d422acc97dd32925a219ec00c93e304924bea559d44915653f9e16282aa95670914257862902521a845599339098e3f9a99cc6bf25c6006406a806b04ca204c88f83c4a59f528c4314d2184ca51a2638cd2107892ace12284af06561a843148ab318e24ce4967870510254ce6638870f0e0a1f5c256801f01aa0f1426b8069288609e298acb5b08462e22985cb811a462d4a638c12918e21afc40992cf87e222a27cdc20905ad31c606a8289078a09546388e4525ea12d43768f9b17ee2fac5f18bd90f961d843cb89a518f61d227cdc3c51f36131c961c5f5244f17e45c950c3972a17cc5e24f9b9a4201aa11bc265046e0aaa690c265259d31c636184c9099652f4035801904ca1012559c245095e0cac31481290d4212b406a8d210e222acc638911f07f20fc42b08d8b0f6a) (ReplayFast.packedGroup 6 0x13a4021539186ea0ddc5764c65938228220eec80d18ca2fd40ee8c6517e14e3e070803ea70f178c33941dd902207729bfc303167d07760ee8c65272e4dee39192c2a6f317e498acb3106b22d2a632c81103ba1c7463281dd0e361c7498a537796ba4fdc621535787b20c0c1d95315a83e4ff297dc1f1068d1af635e80d498cb507c5b946bba3062f8c5f58b2516822d6c5b983551c5207e42168c6483bb1aec0ee52c9a3c64b3a14ec3f3053a0f12686ca011a19484e98a8bf89b6311542288453002a36c289cc545227147ee31084b3010942a69d78c629ff31ee417682d69b63105c229844108aa442c6d88ff91ff640348768dad06c60c04854512b8cf63cca88ec7b710ed42a6446921283bb20340ee4fdb889e113400b49b9879a0b5c097801683bb03548fd8fdb03ba26e489590a9223a4af69ac818b25f90776890827526d214e429f875703ba01ac3e8812926b2521a895d36f25f6275a4dcc8111fb647ec4dc90a92916186c2a0911d26b2062c9d7924ea23b42a4a4585410c3614e488e93c2937347ec4dc91e3225526e68fd92c90dda20647ed80d526de4bec36094970a7e4da44dc8083010a00fc02092bca25703548fd92c91fb64d5c9b792fb292e44ac29c853f04ea07743ab86cd00d61f449ac9100a5f704c49788c630c564f649ac85390a7e01ac97d8014a25703548955357a6ae2fca9b7c54109661d542c9948aa6af4da49ab912aa6d3448413a81c10a7e1d5c16987d0a6af278c4fa813125e2318c31593590c1a18b429f80151c1210fc5c3512ba6ae14fc8958086a6af522c2a080209fb73f6c8fd8bf49a5b34b44304fdb90223f6a9a2c4e9096541b63138623025214d40354fdb9fb647ec5f84fdba0da1c8c8fd8fda9c3f18b470f52f18262318c1e3862b02c2157432b506d8dda47ec978865925924bd48368bf11f66281c46180d71c2a4c7c1a8942aa5e31bb48fd906d25e24d06097930da0c24ce2836c0d725ea4b248368bf0a5e31b048fd92f117e14c2e1f98e8f29694bc639a80d725ea4b2406a86ed20da4c3499c812900d64c2c978936d29523a3c5f9931f079e278c99dc9f528a14bc62ce853125e24c9e2768c02a617035c8369339264e4c2a99cc00f078d4c9e0988129010a01ac29a84b309d24d1a985d30b04f23442986c6ed25924bd406b906d0e6a195406a806900ca4c34132847f078a0a8416b81f10dda526a986d2c925ea035c836906102624c2c13481c1078a07c41f9949aa61749e4984cc23010d41b620b906d10c210ec9b752fb830e4bea97ec0151ff14bee0af80b8a5c713f42ea52d3a6b23a6a824d0490c554b169ac928683cf46ac0f352878f5e427a877c019207243ba926d2c326c948de46d892905c147ee38d9365236b1c6c96151a98a760062744c0691d11469658d8bc91c522d428c8d0490c45441e2f98ba0a1fb3d6c5e6506d9e124e8c4f088c3140241b2871c3c707960b3413c50b1a05a01aa848c769188141b69c88861236a41b48708ad51522291c1478be4a0db2b6454a8a4b051e2fb2824cdb70ba940c615284149fcf26e44ee899913ae264c1b192d291cb2f8c6ce8bea8d7f0064097862a846f4b9c98540d59fce201c35f82370ace03544728c4e995b2a745708be3164a32b45ec4fe78d7e03548b34f1d97120f8c5a04247848e0862776ce531f993a66818806a9a434ea47fc4cbf97de2cf46ea8b8498f31a4c65f4c698f56305a448c76117011426021803f0bb50916918826d1cfe07ac17992310555035612282370c3a159c06a88911a4219dc33a86791d32142439585d9207231a4403938698d331a463c8c4898d331a432b4e99846e159c35f84d69c272c8c5f08b5903f24bf26e9d2310791348644892de94c7126441084929123091411b85670e321c9426b44ad979e2da48cd8b7e848b091442643618cf619f4919801885cf32dc24c9091092909265f88bcb11222e1a123c2cb1fcd091611b83610c9e312412284ad0ace03541248c03108e0b9c1238d210e6d091e123824901aa08dc30e836118920914601884718f24d8c173864f095a19642b384b50dda1afc26b870f0e5234846e98bf9101e298a6e9c659096a0f544078dd29a43228c65b8499092a3bb407f85d898f30ffc63c4249846e0d8462482450cf619f444a824900321ee478e4cad851a2d6a1b0c361109b4b6c5f84361846e159c32b816102b6057c0328247048a007c30e86590c5a035425a86ed180619dc99486bf09ae4df4387872903d20f1c4268360915b1e5c8d946c3a0be27e2123c245046e186ca228847180509169ed8237848a12bc11b8807048e188a079c38f01e5091e12386c30e4319dc96f46c38d86091c12284af065608dc06a87210d7e4e3c04488ac8e43196425a86ed0e62211c3908bf3270e1cac38a91a8908f19d433c80188e43007c390870704324d7c709904926891cc62ca87ce8d87091c12284af046e035431486a102521cc443e935f1e9219ec33b86c28e630914257862902521a84123832b046e035425a86ed1a423a6433d867700321afc39882bf0fb22fcc5ac8301258a4d9c65647318d7e12d437688470e62206c9194f479fae2f3a74ccd21048a12bc31481290d42091c32c832b046e035425a86ed1e8e1afc74c872b0e2a41b41c6912ea0db4bd4a5193269d330234343906d095a)))) (q (q (ReplayFast.packedGroup 6 0x172e3ba857904da0ffc86b92d3251a0f2a0e6c659039a172c7438b108b971dd42bc826d07fe44fc86b92d3079604bc7fd41cd8dda172c0e688188b970dbc407860c839b27a446286ed039a203c2e541cd8dda1a4c4f489b50b9e278c4d38ca70cb21dd42fa880f036e2cdc5b481cd0af21e548e24d73901e2cda6a9c83120a9323650b8c4882d705ac4894c7d850223420b5c16b27e908963b683e51d3905ae32c86ed02d62064601836306f217d40bb416b862607740a5873302d60d8c1bc86590bea2ffc0bbcb511ec22bf20b5c16b2706291441286ed13d226d40fb86930b9e27846198a010cb2140430385f516fe05dc67082250bc64e1c5a88ba50b9a059459b85d506fa13b4274926314f650320b5c46711524e0c0b58a458bea2b320b5c9e3134e28642a886ed13d226d40fb86930b9e329c4fa8659143e05ac28685e30baa2e9250fc8250cca199c60d88d10c8e0f9c421416b93c6269c50c8551104a27a44da81f70d26173c65389ed118e278450089f50cb2181c8af85f511a205dc6418ce10f2a306c0b5847508e20b641e987f316d21d7c3bc8e2f0c5a1b320fbc1f70f46227a50ec41727d2271e88f921092f309b4035495d93da231c4f189f507ce458c421455193ea269c3b592090aa238ba2e7c03b00721b522e6c69313c6269c1408a19194e27a44da89f5039e128435a88d1119e234c25e897306223de452288b8894f388436a41778d26278450089e9136a1a2c42e8177113e1b4401c84a68b972ac41b78f6a8b83435c96283cb0306005a2bccc490d990b7616e9148894f15f49c344a187d6457221bd15f21b5052e0a585148623002c0fa84e30da90a06261876b0d6108960fc86d5067e173c0ba93c2829720b414081dd0dda089458f8bd3029610dc18884a0886f1bb44f18a051032218c1a8836306f2105c5aa8b011eae527a188c9a713ea10da0a5cbd30dda181c18889e3029612864078be48623196440c836306f22d545808f61293d052e5238a9115aa269c4fa89bd227a1f2c7198d8d052215440a58059119e25fc1888c81094242d2188c57921410896416828103ba1ccc37686070f2e0c4c1128a1f155a0c4442f8a071b8236741d7880f164d0ebe416885f140a26f44fa8a07135246cc89e87cb1b1a32042a88291029615dc4bc90a08623203c32c8797164e387c4d88d9d09b2172c2ea8b16844b3914188880f06c61e5c1128659075e2ad42538ae4844b1e5c416885f1c1e281c11289a9227a4e0a1d7c36306ea1e5c4168e450a02181c2e089b1140a367487085cd134a26ac63d83ae8b83269c4fa9383086f1f2c2e08e32875f15f42e583af0572304c7d084a509c614b44b68972875f15f401d817700f6237c4ae8975086e0eac27188e7094a0ebc3a545cd8cb20de46cb8d9d044a172c89e8bb11aa64eb2253ce1f1c150c46407881913c228044f489b51b3a278c4f688c70f2e10ac41683111c290eae2be85cd094e138a188d0e102ee105c2be89a7194e07d40fc81f703e21e5c4168c550756119c1888ab50ee30df41a3431182ee15f44de81f503f207dc01c8ddb00f63f544ae896b086e0c441d78f45094a304a1d5c417137a00e441683150c0e0eac60d8095012e2af457284771c0a1d841e78c7d15710eae4de89f5007220b47ea896b00120ea41d58d8d27d100264b6892100110c4e0ee8f708503077472286ed275e20e41898ad9152a292c5ea8bdf167a2c846d281cf06de1d7c40c89e3134e24cc35a8553097a015c5c288a30ee20a047c58c4916de27161fb88568ee30dbc3b889c5138e235c060901d1ae60c820e6c1cf06de20644f189a70d6a12f44f489b5118a28744998da51efa3d943fe8c8d2029015e0e7836f1032278c4d386b5097a36942a989e9136a231450e89ed118e2784500893320461e8402b842722864f243b887fd138e3e9c46b405786de236c4e2877100ae323418381cca793450c3b889c5138e236c46b8169241f0f842385023839e0dbc40c89e3134e1ad425e89e9136a231450e89331b4a3df47b287fd05164056907902306413d961b7881913d226d47be86d10da6278450089e31c2a21842be81771bb63d147ea8a4486270c4c489c5f5178d12863338bc68627077472286ed0626119c3068f710f2e20b430384a1122626d44f48a09263e51dc2fe885f202a2bb2489caad14d2287c3cb882d1b2e07c47b289131c293d961a88f0706e20d2c57680e928ed244e6ce857d1b2e20b440c89e313c2269c4998a010f9231548708177057a411c03d8c1b1f5203044ae8023086e3f54180896a89431e5c416836f1032385421589e313d227844d389bd118a26d45008d9d09424382189c1dd0dda4e8c4f489b51b2e278450090e1057a1e5c41694cb1b3a15f401c88c513c626f449989a71e12391430393c9194e244c5588b0d165e376c7148f7d083a3154490896d1faa25ac004c313001214b43a3874b0eca0ada489c2bd02ee15f401c87c909422ab458988db00f6108c62a88cf1226030401181fe89431f2415e857d105a3dac7b28da5039e12829e4d3a313d226d46ce84d90f2e20b4a6586590baa52729e1c5f50ce5382e4d889e3140a365c40c90e103e20d4470553b7963a371c5a944a19bb61ad43b1892112da128415b852d1825387e4de89f51c66387c64053af83ba204a9d4c0ed272f) (q (ReplayFast.packedGroup 6 0x2d0462482f325de4aa42eb8b5b01a238a41aa81f900f90ebe32c81dd00ae2f8c0da8beb0f2e2f645928b8900be43f45ad41b583ba1ccc06180d51c2a015c0da88a3196e203c42b90d71682312409d83ae836b015c0ee8733018606d45928bd9171213845b98ccd0b97203c5a044e183ba1ccc02b80c301aa385441c83a9101e2d0427085cb142e062c22690d725f9138602b80c303ba1ccc06a8e15101e2d041d488390b96138450b45cb964a095c5ec81cf17122f8c5ad9213195a07e41809051127a24cc2cdc5c5064106d632c92ef0b96035470a81b5114632dc4078857036e31241d7c26316e506d632c92ef01aa05ac0da81c79d0e2dca0dac57907fe09b489f89d71cfe3ebc27083cb025e4332061c05703ba2f64376860717ee030c004c00917c62fac3cb882515c2294c1d7885f1b862392004c1dd17b22fdc5f58761164a2f8c37680091712071c5b981b5168250cc6a841b58cb2294c54e8ae117c62fac0da8b5b0f2e0df470f89b1140a365c82790e0838f19645298a9d15c22f8c5928beb036a1e5c34983a91c3e2fac5f18ae1153a26c450288e5255a43842be8a30836b1d8441286931c5226c44d389f5144a1f2c1408e33097a192c0e3400983ba2f645fb8beb0ec22f8c3cb91c116e600246a88c1918c100260ee8bd917ee19643768607075200242cd8bae80132f8c5ec8beb0f2e017c5fb81cd104a1a4c5708a9d14a619bc33885a90012109460d89210fce09847be81b5142226c23f3c7610e9237ec4df83e7135231f2004cbe317d61e5c5fb882517b21a4c5708a9d263243842618a07140a370448189bd1b2e4ab47be80091835166e5f18beb0f2e387c2ea89b109b22392270c44f089a4bf429f87ad27ae1d621d6c13125e233641e6867904e60052189cc1b0b3605a434840c381864eba188d1211cfe14e49184263930e0912061c05717ee077406a8bd917c62c9439986ed075a2f345058b7304c60c4c60183b70d2625e43208315104a2b8454e8a530a0217240b586790cea4bf43d7941b13ae028c3f38a07140a262c6e089f51c46016445e88d3119e25dc47480c30f423df427040c38d260c4445c8f79097a17dc06185c68fcf218c549841716b60df453d4313979a0c4c3b8c5df175d0c4e5e683b70d2625e441285010b92172c3f383130f42344c5038dc11b8e227c5ad81f10ee10c4e5e683b70d2625e44128ae114a6287c5038a0513ea388c02c88cf12ee0c4a50fcbcd152621767ad8b5a8fcf17245e6882515c2294c20b8863140e28146e089f51c460164467897706261e846e3926316b50c4e6e08bcd153a294c1888f7912063d6ca26426380ae2f8c0ee8bd9164a2fdc3998693075a2f341db8a0b16e61bb44bc8ae1153a294c280865925de198c33286670626098c03385390c5627bc2eb43138cca2b8454e8a53082e2174189842d13f22d6c6e0837d25f6227a131c8250d26098c3d1913703ed098e60d88df12ea098a1dbca190eda1f9a131c9210e72234409c8e2307ba195c4fc89f30c4e37044a5810f0622098c1db4a0b87e2282c4e38c2d078a14e450f812f04e6435c00c4a0ba1ae261e21e843f25f9172e3d6859f09da3b0a1d6cbf7164a2e241d685cb16e6466c3208bcc8b972c945fb8b89039a209434985010dda2f343208979130e271c03485390b42172c3ca87ad0f5e217c97e8a05025e27d46fb45cb9152172a4c3c641104a2b8454e8a53082e218c5038a05141637044fa89a103ee457c02c88d1130e329c2b787a100be2d6c227844d25f9329e60d859b03221a421d6cbf7104a035432c83ad0a7216842b6862d25de05ac315810f143e2dcc20e83d31236520c4f9879512961d6412a83b6943f448409889d6875b19645fb81cd01aa1a4c5708a9d14a61bb45e692ef0c821994333816b12f2287c6538b73123627e44ff893f118e396478583ad16b5329e5fb8825138e329c6a44a1f839a281c5028dc113ea07dc50f4ca795c22a7452987950f46306c468813900d6195c7d78c6313ad25e63b582810fcf306404841cd94323064112416b8a824d120a5d2312421015e489816b03ba052c39981cd1ee24fd43ba80d50dda25e470a80570fce27845008e0a8fcf1f9c40c40578d2601744f189e9134e26d465385cf148a015a70ac7750a721684326856c9c17218c20b85f516fe32dc40792111ae706dc5b440578d2620e439c80570bea35ca6edc5390b4215b250bd211142e4b020e6c1dd1ee24fd452281cc8627388c79a41cd839a20949c141cd839a0c4c3f3c35106c60dbc1bc85f518062dfc59b8b5115fa05dc7ab867524c517363f3851886271bb40b58e150f2a052c189806725690c4e37681dd0e6614040b581cd143a206470a87a10bc6052c9c189e11402218c20b869313d226d42e789e3134e329c4fa8551143217342fa8b3706262da479a864b1f6d28762fa8b7e839b05ac0ee814b0e661bb452281cd12f317d46a941cd88ce22a402e83751c2a07343ca80690eee14e42d085cba61e1fcc1618758886f3ac48584313880610dc61641cd88ce1a4c4f489b50b9e278c4d38ca713c2280439c8863039a28641894437878a04a44bc41cd88ce27a44da81f70d26173c4f189a7194e278450087391a26218c0e68313943a015c5a141cd93ea154421b416b83ba052c32c831302d607342e58e8716d9) (ReplayFast.packedGroup 6 0x25e633b89789e7f16a479f4ffb8bfa17d457e4fb7859606fc10f4f3f90623c9c79f4f8b8262021a793c8311e4d0026004884c9eb72f3c3018b089a932f1c3018b0099631754274838511cb29ec55d802090ab080c941485383e2214613a81c08d770fdc21e866fa8a60f1a004c0090511101e7bc92a111610b9e26c8cfe848b1ddc33740c383d206f406141dd84d2076c20241d783e210aa048c26d07950026004824501220b9c39b8cb710aa214c06a81d70b1a161c2b641d783ae2f34714800903ae077412282e701221cdc65b885507ee101c43e8f6510a6035420486ed0e5216840f786bb0ada14d44288a8b0d0e1f4c78f84872719214633c92fd05da49ac3f990071dd6473c04242e78122091417383f70812102c7c5800e85cf1cdc00442638d6a32c45734091848a07740eb8bd917c61a4c004887d0dda1cdc407860d0122196417388571eca1d7c3c489e517d620b43cb826316e62144592872914162e7443384c125d521461818be317d61e5c416869315c2294c6a889a5140226bc63d88fb10ce23946cb87470b5e16b421885771e89098e09486290b1a098a173c80f0dda1934624864f0c36187442882f31202098c6a48fa525fa3d6c35d872905ce168c9354fa583163e927add2fd0886126424a838718d93526a2292bd1f4a4bf2131c987078d0246122800903ae2f8c0ee8bd90d2621f439b880f0c1a2b8454e86ed01222dcc418830304c6215c7b286230ebe27945f5852302721e5c3a389bf1352240c54d86b30b5e284a131c09103ae09145e6880f04c638a45e686ed0e523d6c35d4263848a3124004887d0e6e214432790d71d7e0bcc0bd92a71a9240e2048c245001221f4131885701222792131c1d717c60774004887d048a2f6439b826317d62f34407860d0dda312417992a916b615e459287291c5317cc5ce4579860220b434981cf06aa38a41ffc5c11361098e40787751eca435c2bc83ff0c9a098a7d0d1c702523e2616683c69aeb0c0c47d47e1927a0ce20ebc009110a21f40ee86ed03ae3e8432c82450e6e2f145e38d53101e1a4c3068f6517921e5c3f083cf07ee369c6ba826b163535d60e7836f063a24dc49889ab11f616dc35a47e19eca2f244078d5310ae1d7c3f08f8916361ca45c98d751f6e26942918a010c52219c20b94529f131d7c8408f891b4e0c049388b509ecb1dd486b8f6510ae18a4350914d288a102c7774fa183ae0774004888510fa1bb41228737178a2f1c6a9880f0d26183431386230a463d945e487971f422e4c6db8fb70ebe215c1fb840b1b4e27bc2ee8ba528e651827dbcd750e8e31ec4d24fa18c463d945e48627101e1ca458d8f8910ae0fdc2058f8b93de3afa7c4c75f13ca42040948da69ecb1dd429c926e9e171e2c2048856943f488c3ab41d783ba0024442887d0dda075c30d861d048a1934624864f0f16203c39b8bc5178e2cdc06a82f3196e24047858da7143e1ca417385a3031649ac1464a1f8d26354c58d81cf06de17044d88c030bfa19e457e8a1f179246948148d9c943f511450f90529e170f1c4aa843d051b006482941d7a586075c0ee8009110a21f43768729048a1934624878b101e1cdc58d8bc5178e354c59b8da701aa0bcc65b8693039e0dbc2e089b1180617f414685d715fa03a48d245c1934e24cc7c4896a851b300c2fe85d702d62bf4071817b146200fa0ebd2c303ba002443f888503ae39141d4887d0dda1ca41228c49101e1cdc58d8bc5178e354c5668a89166e0bcc95491a516a226c414683010b6e25aa122d3290011075e0ee82450e664ca43268c490eea48bc178826d0626075c89f89d8848b1ca4994864d18921dd4917880f04da1cdc1898245227e17044ec4e81972e383c5cc4e1f856e360a707c82d1d010ffe1ff85789c1748bc42b4a0b882e10742168b8914162d6a666c9a712d6424c35a43ff85e21dd418983ff199937de087939a9b870e1455d8a7b0025369e5b48303166d352613391f0941732dc1c28d46828b051415946458c8a1dac7174009941600243949364857b227c15e886080af1de402b4ccd84da44fc0eb89d687b71db41ed8e9c995b021c2a24a31a1ae28c400b4ca796c617cc5b44c7d803e477a518c7af2835287e2a084b31b4e3b8a50bcb691bea2cda505c00904d71ca496141d783ae09ac15549858a8228b24bcc50901c6175a474cb6d12362e0a3f3c12d21ae3bba337c5392241172e29c815f00d5138632089d8876f105c1e642dba5e20b6c00a43138a82435c96286be838f01ac88f815f066106d6094862a818701f429c875a80fb4ac4035405787f20bc413681e1055500260ee805717c62f64592807d0ebe00243ba8beb105a1e5c061885f140e26a46a885ca8187002403e878b1892279402b8659038e024609486268013015c5fb81dd17b21bb4303800900ae01f475881dd0e662f8c5ec8b2517ee030c09c88250ebe1a4c5708a9d14a614043768bcd012219044bc83b713f227cc4fe88d11b8228044d0898503ee344c18940c382721d7c3498ae1153a294c3768bcd0cca199c0488979076e27e44688dc103ee306a03ec0570186071c02b8be3036a2fac3cb882d164a1bb403e8e0f10be07e45038b5b1b82239426c8bcd180617dc6088b06875f2614653407d80ae06d45f580c3164a2f8c3768659075e228c1fb880f10ae))) (q (q (ReplayFast.packedGroup 6 0x2c8434d8b1716422c342d48d748e5b163c2a242af96e22f845c38b591cb22c8a0bbc07d055e213c39681770c4e188c2c790a082ef213c07580091806212c0bb484f80fa1cb415780eb001221c443d88971096189c311884f1f6a428660185d713de019c2ea84e90a89213e00480eb10e2212c03e872d1932300c88c884e9f6b022c9c54c9988ae21ea195c15300d50abe004832b0f861f041578c03109f175c8509038855f03ac004884b0fcd059e2378471055e059c7da484999320472195c0eb001221c443d884b1092213c31391451862469c3ab8539287a506c1954ec396721a4c59d4cc7970e0f4459f4c578bea2da239ac5930b1e12cc04346c1811602243e640eb98ae01f40048ec301d61b04663873521621f347758c030bae1af401f84e927bd42c63a98c02998f4dec62b47538b2647b235ec0b7198e18ac2ae862681d73b0c62b86bd00121f043e192c30e461b04601816b0bae40e40c080eb01de00fc315821d0ea60702761c07d17e6002403e902918ae1bb496187231d863b745b88811263e18344f183d92675407627693de9d874b0c03e8c03203a13b48b58ec2a03b002443888af1cf640742eb50558a7e28b2814d24110f5315e004807d18ae40a40bb900ea053002462b887082ef05dc43a45cd90ea0b542e650178a7e29420bbc2d502ee175c63791ed207136be0be81870215315e03e8bf300fa41543c680d51c8a405c396872f0dda40a45f087951dba4d9c8b58daf13f2315a6d7cdc10da236bc7fd5055a02e002482a87c32125428631381810bad424e7fd8c0321034a6c2eb507f8d262f5a628c53918a1415603e901720530024814887aa0a7060c43d504f85de124a814c8af0892112c811c01924a1407622481772071405e03e872d21ea403a6d7c0491b5d40564159290a01b15ac3114db18bca2ec2567cdb117c501f6567807d179a1c6c7144ff988aa4bc40414fe7a88e23a2777c179029e3bba70ac55d0c55382e58681f916752b3e8da807c87f320ac9ab407d80125124004907f001201f4705845308aa4bf43db8bcd0be62b3c5ce41dd87f20772705ce0b001222542868c0284d722541354e0b80fa002470a889d1c16002470a889d00fa366e22584491b353ebe18483d922693afe75890d69c2b01f45f180090fce1f5c70a8e7b180538565fb8b7310562e241e98bcd0c82210c4fc893f10da17cc5ce8729164a396442e4e0ba0fe391c6edc7b910e536c672c8b5a9b3744ac97e4d75906a35d203ec00900fa22743f34cd7889243da63ec7b9221931661b78a4880fb00243f38009289200243eb807d25862b3e6018c3f1cf6175c22990f520712b2e7ce8bec80fb01f44c8c7e7001125e63dc887788ae21ca3f3cc0327be19dc3a785d68b9b1164876450d8cee41fc9f281778cee46fa03ec07d001222540bb89e313ea0efc9c141778dda05dc96143bf9dba0efca3692e11f3a1d848a591f516fd05de2fe872902ed10161ce849a8723114c77b808480fb00243d5850d00f90caea2b813284d71eac43841eb8a820caa082cc97020901f6135807d00121ccc0f584050f5622741c88a310fce31f4514912b10e6105c22485cc8fcf1eac44e8391146240b42cf8a2910e6105c22480190b991016557800883d701f400487ab0dda4e8c4f189f5126607ac20287e7189231643ab91a71462476a3f3c07d1025101603e86ed2746278c4fa893303d61ccc06a8009080a225470a8c491c15101603e86ed2746278c4fa893303d60024a4c812900125124004907f19ae36c20f5c0090f5601947d787e703d62254895887110e619f4202861b10ae0a6c6234405a766403400c8dad002a47749108a3d132d07ae00487e70f563ebc0f5840f080a44ac43888730cfa465c00c8015074910160048e890fce103c3d58faf03d6101413388770cf619f48768019282521de8a2907f074a405c56747e780121eac8e245cd802a3f9a03ec0090f5601f4286c7df0186300a21bc4491ff1030e33b887080fb00243d5807d113a0e44518826b01850e46225867d10ed030e004807d01aa030c3998ddb080610dc1c8804b155e019463e87ab0b9a1d5a1c8c0650726032c0d08390886f01f406a80c30e66376c004889d0f5610dc28693548b9b476c2e6407d8fce019400487ab0eae01f463e8067018625e4518867d282e189a4bcd4572892189a3f3c7e71ff51736004907f10e639ec74985cc8fcf09ac00487ab01aa030c3998ddb00d63ebc07b807d101e1bb40bb89e313ea435c3aa94350a821f9c1d2c9db09c20e923f3c7e7002a19f431343a59322246c4ef407d818600243d583a500ce019409489c700fa314c22a875504ea42a42a094a0874b00243d5949904da4aca061c009101e1eac0618e89113a0e943ab87550c3621dc4bc91da872322741c88331092e07a44bcc44b14610e9622088770c3a30b2061c0c32585071e071803e81873a2400487ab0e5225e40618d9b02be058486b87570eaa2b2c30d8331074a41fc9a491da81871ca474480090186366c033815502c2071c67c83a49b373a24a4c800892f31ca474480090f5625e43ab875529322b2c30d815f02c20cc483f838126b22c5475f4d2196fe246c5b44177903217d46018d9b0cee05da4bcce8900121eac96290d70eae1d54a4c82750c36150430f815f267225e416d84551a41) (ReplayFast.packedGroup 6 0x53e0688e26816f1814664880b11ba137c25680eb0c8251fc4fc89a91046175c2ea82bf0c4e459c31191491d2a02dc4f781810962162c28480670272053c2a28a310b7e1d7c3f18b6b1aa214842fb8b1100922bca664c8dd1992346ea2392ea9993202c46e84df19922dd45ed8bfb17624c145c58b430d2633562d48e971e4e2812664c80b11ba137c25680eb0c0a3324411864128fe120c4f98a0112960afc4fb8c930c4e459c3118f230f2a4514087853f0606507427f82550a2e1f8c3ab4cc98c0a2ddc5c68bdd1f9e2d1418186411cb61a4c8394c9389be335246ec4ad101623741a8839f07120e846498bcf178a2da45e88b3716362d449968a49085a33247804c93a54e24962eb8db30c4d237645287eb81d6208a256c8dd114a21f43168607124a1fac5e78a89159a2f145b48bd120ae2dfc2568d210d260f4c20e94830b0227e44f987a31296324c4058da699270ed448181710b5219ca492c87d0c5a2f945f38b8328d64bac30282bf2312175c7b080d11c4e2d523f5c8dd114a21f431680eb0fd6202c40e82bf229217542eb90f509d23acc2ae85450cae04e40af815b0b7e2ddc5ba8b6126b651fc1f189f9126a17dc5798f611d7a2d1c9a88ae68b7f06dc75e928f27961a4c9ad90691ca6324c729869306061ce4303947f277a27e44f98255120628044a585af212a39ac68d811d0f2a1e8c47c8757124a1d7c81585bea0d3175c07680ef0a1250342308ceb1462105c175824b0ebe070c2df8c93a73e2e2a2dfc30328fe4eec84289f9135224d435b85bf0645285e379913c8fd72374452887d1d1218b4075880b103a459c7918a1710fa06dc241804920d214742cf87eb09fe094c00f81ec942f4a3c34993cb26b6285c1818f7f1e99285e5998b4326062cba46ecc93057e202c31680eb10460d4446e8dbf0746212246ec0eb10460d4426f862d0c0e48842eb80d11d66157432b8139020a2f3c5448acd16d22f4482b8b7f142e12b49dd841d290627e44f98581126a252c46e410586a2137c303810516ee2dd45b0935b28fe0f8c4fc89350bee2bcc7b083a32306420c18e410586a2137c0db83a3071a4a3c349810517f62e345af8fcd0c0a389a910c4df2442137c987d30f036e3c8a987c3a325a948865e78bc520ae2e946d38a170d2616a48394f7fa8fe27e448185a91f85324e15f880b102a03ac4118351073e0e241d08dbf1efe175426c9221261e06dc5b5908316222bcc5a386930de6324a910cbc516362bf49108b50a61f460c987935b1102486c593939926ee1a4c37993198b8224f2987cbdd16522c2c5af92218d261bcc9104f7fa54e4ab2424c4df16da2f945f38bc7170651ac58088e914aa3c12082c4df26b6394c0828b09171622dc5a141059ca6460ca4093bb13f227cc4ff8935120628044a588c70b5e438484a886107660ed47bf81050f4640ac7d48848a607198c8cd52eb89be2db45f28be72606466c5c152c1978a2f4459b8b1b17922d4495ec6f30af14ad695892b50cad4ac62b592b0a56b05840ad849ca563158c3fb4983836e2204950898317ba2ca47f08ba0a55b4b5c5d252a79e9a4a9c954c5f715e54a9e0db888123d936fe5b68dbf17c94a861ec89828a1b1be458e40eb81d6201c286529b81da448a948d3cf29464cc2947cb8116d62ce45ee8bc515fe107445b528d96d62ce45ee8b81178a222409d52299756177c5e4450d81d6202428651dfa07200540ab51a58392059a681c10f245114368d2850d01d6477c94691490e56175c2ea874f11362fcc6818bd6a51b143496f4d039e922dc459192e9167e2e1c0e783671a05477e28680eb23be1cac8a48c8ea50713045cd526f85a2087a935cb7517f62f3c5848b8b16864fa445b52419b622c22911c56b0f2548860e78c93817e324a8f6cbb30bca2c2a8efd1a50a1a4d0a8edd43f17b946d644d8d4c991f2eb42f08b9a8a1b323c5f280eb0a1a34a48d28b6d01d61c9c6dfcbe7178e22040db4c8f81d61c642868d29191e2f743928ba10d262fec5bb872716522f448d28b4506060f642fb8dbf0bbe2c2c1aa8bb31ec22d7a647c0eb0e3246d45ed869301d61c645ed8725173e2dd42868d2926b61c9c37691a5191e16a48a48bb0991f2d0c9cc8303191d475e2f08ba6991f23ec4d28c8ea38b06ec02051b581d61c948da8881172617848a48ba4a38316a458b5149a292175a8dac0eb0a1a34a439387251016469e0db8ca6a34b202c0754cd5a81e1e5c4fb450d8a1a03ac38c87250dda33545e98bc717ce2f7c5cb8be511021d84260916fa3ea306454d4cd581d61c9466a9163973e17cc5e74cd581d61c64286872719aa2f745b5916f1789335607587270a1a1c9466a8ba1172645bc5b14cd581d61c9c28687250906130466a916316de2f248b7c881101606da8b1c7610f2e38848c64cd581d61c642868edd0dda2ddc7188cd517a226ac32089fb108a0f6415f515d8bc22eaa8a6c4c1264945262ea8db71d65450e5d98797175544d65cc8797174144369728bdc9323223c5bc450d81d622642868725090503ae075887d132143f663b92fca1b72d744458b50a19b2f1c4458be4a1630d545a04fe59fca475a759c6231d6618aa075c0eb00fa2fc2850c44908964bf27d5c64122dd213e184882b07a6452c20c928e82ef3eac5d740eb81d620340bb484b963e)) (q (ReplayFast.packedGroup 6 0x129c23d932f1e862f2a253cf2510721964181882b094e137c42585a912063d0c5038b7f1d2e2f42425c83928aa2ecc8cd8b7a894f129c18a83030f5619ec33e889910e6105c64792550bc2179442589910e4a3b5c4118351071e202441585a9100a250c47d893114ce0ce42ef932c932326445c94c8f91321eac4398809191e324c2d4945d174a2dec5d389f90be624d45c78a3d1dae4702649c82b060623ec7a189f312622dfc1468bc5259a28f4163875f16361c9c3f74c8f90560c0c41c8315191e16a4a2a8f7f1749323e18a93bb10560c0c47d8f431262324a253c82b060620e42538c8f09be20241df44a79012129a425cafd111e2bd2253c89910560c0c41c8315109649542d488fb13e624c491b84a70bc22dfc5e28b93147a3b5c58d5255974a223c5bd5237862a4eec181883913e624c42538c9290972264415830310720c541df89f913e624d448185a928aa2e945bd8ba71efe28f42f9884b1dae2e3a0f1c2ef03c63cfa910c9c111cd106e20d939aa417026c6014d078b42341a8cec88f1e8525a61f189688b7f20c42df49f7a69627da846d08d03d9316e1808c5aa32b006c94d455190fe154289ec679266944a622b919c99e7062c89e4c798de231e2017c307005d0fee1fd912881871eec06190f919e621c43408ceb0dd636a4166875d26b2157c8ea4d59905e4652559cd5915653d2e4198f4a816b02d408451eb90b24b3a16dc13105b527de42c89f6829300e40a446bb85d21aea846c031211911a63798468a3a7025c91b41cd91060732485c02912152a8e21e8aa2a36b220ca41519b9106466a8cec7c724a944f60449272989b1d446264fa38cfe3e8a87fc88323391a2e377868a9ebf0c547af41f78de607da6fdc8271bf5439e33b91eaa1cb1c3c9054adb86062b6a017c5af005d3d964518f6487231f0c1c8478b8f164d82855c3032839420e9da9144a0ff20ac99b4eed87523bb21aec46706b93c2e4518f0a981f0c546075069811a474a812c85926b512be25790fe80b70aa402d4f438606190441590731be93cfe1ce90249e47025404b84769cb31e6c0fe93329ca71dcc86b4e278bae4ea42ea4df797ea2dc45c3841d2661364e9608bc692771fdc76385a28137201c04d407f9da624ec03f4d91863e363e6ba893099d32cac5a88ce915e13486479811c8137202404d4d1b97361be45914d0396a2396458d4cb184be360a649cb7f1ae22bf262dc0bf06ae316a648c3a310450d761ca835d15dd323e4fc89f31402324c7e790ab17dd2a9e7da887a82b7056c0c643b192760ec2492c4c129611fae1d0882287630c241ae8d90872b0d4c1ab8af481370ec45f9809b124a226c4388795236a0ec43f58351072a0e7c5b88bd717c22cfc5ac8b230d2629243798c911b8d1fae04d892511361faa492c3b1124a2fca526c9ff118e345a492c80b124a026c1d89175229124961d88bcb07622f841d89437076241fc1d8892526fe2dc2492cf490c8251fc4fc932f12051cb618490671cb1129e76e83bf111e190449243b1813631ac3dc87951a52391476e8899225621d440582bf1afe0ec40c181870896116431586272306148c316855d0e5a12c465584a7077e249444783e3178a364c5e4492596c22e045c293bb1b25129e4fc89fb120627042d48ba719022eaa1d8c0150032290439680670aba439204dc09b094e212449283b11a3524965f9884917964d7c5b8892529220e341d19290924b0d441c1839907362a9a253c0eb01362f2c25388dd9156208a424c395073e4d0a253c09b094e2fca256cbfb17624c1479f44a78136202c9a180eb094e212404d8b7126be19042569183167e2d6458293c107b20d5c7a1484981d602dc8a444ad81364d0c8b985d70baa32c407784ed09d2110c92844a7991e041696a80b78092459c8b58520813712b446e84df013602dc1d88105179e28fc5448acd16d22f445bf841d07a6129c59b8da7036e25a41d18afc894f2f445bf838307322d4458d8e59127a340c31343b186a2137c5f28be7288e51ac47488490c0a27d47b0839b230633145aa4105816e026c46e84df020a2dd45ed8bfb17164fa41d88b43267e22dc1d18b0887631a4c5ba838307322d7459386f31cb207e44a089b5094d041605b809b11ba137c2568925020a4e542fb83a31615041630284df0c8251fc4ff88c713f224fc1a885d701a204145978b2d07621cf4526492587060e6c4924aa78c822a9c5c68b5f291a2ca2553c64122fa246c4fc89ff127e231c1d88af11cb22bb205bc09b06a2237468d80b7179e28fc5448acd178a2da45e8905716fe2e94349841d0b522a9c59b8da71993240c1474aa787060e6c5a885bf15f902de26f930f07364b5204dc8dd016e2f3c51f8a89159a2da45e88b7f07a6107404d880b166e369c4b48afd1ec22d442eb835301a20a3c49f8d8e92d30da405f867192d20a3a112c6f12961026e05b8bc717a22f1434988dd16fe2f3c82b8b69159a2a2451f84df174a16a44058b371b4e3c9c4818a0513f227dc8738e97259a457c11287a30ce2026a2dfc30912d624f455340b791ba137c4058cc9016e2db45f28be7288e2e0ca3588e916760c0c30285f713ea2c047b08b5506a6331205bccc91016237426f84ad016e2dd45fd8b8b27d22d0c181935b116e2c247b08b5d06a63314313894d1bed) (ReplayFast.packedGroup 6 0x3fd4929803c84873fd441c88ab101200f426b8ed71cea0e3492988e51db609d499d86750cf2005c101943903824d5c3c985650ad2090a9abd3591c814cee2eb90f50d7203c2472c3ad02623364472867926760052472c13119b2175c63186b91da23324969903889af3fd44048839007a135c92988e526894d5632c92c917e9390e164825091cb006c01e9339199223948c886750cf213f472148e584ea0e3447282051fb650e433a86cca4a720e42a09253199245143148847025209cc3ae82d526a30f149a4c2a908294d1601083ad0262336427e85d50bb219e481c933b84e64d6489f8fc3855231ca26bcff5107220245e593cf007a0e8c26b8fc31a7e4ce43af8cc9220f464432c9107259320e48f789f314024b2299cc27522421d5c29f8db70fa20b5472085d49a7f03a469f44d78a82494c66491450c521a844238e95132e041c2e98a350ad2135a7e1cfc3004144f67b08f57089a44f299bc03d24a64cdc13a936922421d5c0f7853f0fa20a9496953378042389c89e844d07594b767b080e9071e3d5c33a8fdb224549ce675834a9f87038c09885d919b213f25c7c49b092a05640d1403da4e62e9401e92dd0be62e3c92a8fc2a5bb49cc5d64dc59b8a218247bc8f7108549ce01e927325b94cd692a92d4807b202c01e532597f641c499252eb861a22e2959c85f140a27d48f78bf2848b09d497592b30f5a005c09783cb048a447a992cbe517162f6c5fd8b2700be2d7298fc3cf1bc94bae3d7827325654b9e628806a98e71e4c9118c72a4a715046f3936f288a4f548b351438596092a871d11f00d604a4871471f8e3e208a71bcd79207238dc88550d7a0c209e2800c129079905261808353029208da7fcc67d1f9f115443a4fa18602240a01ec80900793e7622a8f9c87230e440988c529f3b04bca4380890cfa3fe4764c5410d7d0e463e18273072215043ae4ce58cf6429c29f87c1185e18ac744922307861d6201ec03d175a00f496e4cc99d12488a63fc4530f86427a611c95520c2393c05c45e1904a0c042118353046e3aa419d886119c202ac78d44e190c6217c20b87951ded08de412830108460d4c664403da5d6201c15f803d09be178404682370cb2165497984e128aa2ea45d28b7b1762375441289f3140217dc69188631c1e2be45a6841717560e3c1a38ef70432324c501c5f3171d138640382bf007a08dc2f092f30b1a196426f92eb09c23afc86b81290ebe18a476883c7082e3d3c4f3c82520024b32270cce509be3b242708fa107c6177c5e48e0f1a56363211bc5e1100e00f426f82bf25d6459c11b81b525e63e74a2a8ba9174a2dec5d38bb1175637548a1876113f227cc63f85f3135228042918b8f1aa217dc870862b18462c5c57c84170262280c4f34f9d900e00f42f092eb036a4bcc11b8ce51d923e747d0c5df16fd3e7615f880709be13847ce8fa109053e763168f9d0c461e5c2918c7e9f430afc40384df25d64bd48b38dd513e628042f293eb082e4bc42ef8fa126122bf4501c3a3157506d629f81b51d7d08de2f0808d0116201c01e84df057e4bac231930d02523afc72282370fb34bd45e88fcf17f62d7c7188641060242122f0c03d100e4bac3ec8687151625540c2818903163b441e690610c521054033815d017217823ecc807007a0afc97586b914064bcc91b844d1d264c343ec8f4f1f433e84a2a8ba916f62e9c5d58b171baa1d8437986c29f433b2497a84df1f4213865c092e725c22f542708e0e9f43177c5bf8bc916360f8c3b086f30d862102501d2eb100e1ae401e82bf140648dc7498237846e3d3a672c5df179d08de97a84df046e51545d48ba516f62d3472d91430846339211bc5a9046e0c042ef8b509d274b143bc8eb10d9a3b447d04237904a137c72288fb12d627cc50292cd046e1d845658cbe940700f49794997834a05647d04991971a2d7c1a9830107c62f745f38b2926e2280c3af92c48d73022409786270c5615747688e890cae0f2c0af82db0bc317842a2801f04f117862a08275010513866958dd4807b0afc9758e3f113235fc89584e10cfa005400c801724a600f474985e113221c9486744e1913238fc43a8d2926ba11547228015003236b414692530d72265c4e884e1111e16a43b0882721094c3e415883117f53c6641883091e31391e5f88d9b913a366c8958e472142376a6cdc89d1b3621d2975d2eb18054c0e129824f058a087a975c4a7057d4b3e3af87eea597115c66a52c19056452c96552a78f5e1fba253c4a718054a161c5928482930524843529b8e4e3242905c5c50645362e5c08d7115fd129e253920b1b153b262ef8bc69d3f22941cf82f51d921a1c0c58e9e9bef4f3c6fb520b8d2620245e285df174d357e3fa8d5f0fdd129e2538d8b978e177c5d444a7a416129c9398bad24e62dc494d92731b16201c18a935f036e324c241529ba4e62dc4939867b0cfa2eb45e58d7f0b520c0c44d83d91056190447d89f3108a20248118a97228f11248a35273a5aa120c92ac3a1217948de14691c18bbe494a7bfc44919ab22646ed4c9380921cac77d8687031205fc76a4c8f8b7a0c7a4c8c0150032005c4e5484b86d22bc2253d20b094e212c4038b74909726444258bb3900e137a533c77326b1264690584a70cb2212c4038b8b176233545fd484ba41635fc253c4a716e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1904a40428b836e4aa2131c20f007a098c40382bf1016202426f883d0bc2196433a867907fa0a2c97a93251b2608fc6958cbe851719e433a865921a20a2a1fec99117f50a2e39c83a926260a2c41283fd0c82442c8658b4916262e044ef8301039e0d5434986f309c21704502428b97163f1c14545e1907a201c26f880910160afc01e8e2504c6083c74985d525ea3b049928d9309b203dc9b88cbf13f237042f08b8316922c4c5c281f912c117864fc89a91c8a172466285e116aa2c3c87f8b56907b201c26f880910160afc1078e250e4a00f413192dd009622b497a91ab0cb2441c2268d1b252213a428e84b5107a2f9c5c68b2917f62fbc5ee83e3238d20f67a391891eea4b341f1883d170a38cc5c0518993e628048c48e0f179217dc5815291a19e3b6c2e99458a357202440588071c4e43d435c8fdb295200c48d581ee915b22b48838e92a38f1bcca5851779a563dd265fc641197d3e267c483caa1a3150442387af21a1432e41283ad002a105c1398863263e44fa7b4d1670bae05ac0e3428b97ca295c5a18b8b164e2b945ae930717b60c040fc84c3210e24f44d389331aa23e9c1458f689c4b098c107803d102a201c15f880b1012137c71290cb25ea4d549c250cb87520bfc26f91770cb219d433c90cb1323264493450cb87520bfc96483fc9c4b201c26f8263041e00f496e90cb25ea4e148e38809100e3d1c15f83e31eea27e44d491891c4a477e58d8bc9178a43fe3b08d50a197202c403803d22ee441c456c44d250d0ff64128b7f16a22c6c8658b3685ff2f6c5cf84c1260d098e107803d04c60ff45e888ad25220bfc9e586750cf243fa456c3fd17a200f4107826326b64f2a1fec809007a083c131880b07fa201c94884df25ea0bfc32c86750cf243fc66388ad1fad43fe40583a30092477c1758997235a3b5408682cb01c64aec06642ff900e202c17f90f50baa175c1d186b909d2038c81c8edb05d6080c8d648ad9c8a190487f8b83170222b45c250ff8c8246047e88cc521fe36b63b08b3c87fb00f410782631016201c15f84df25224d6c6638e930cb219d433c8fd707fa36b494392c5082e279a749ce9321ea175c35c9038a6b7201c40583a300924d6c74990f50d72477a9adc0490cea19e48ef928705d633ac8d65291871a494c9488e0b21ea03bc81c4e7d9db603c473e43fd904a3f441fe8d2284c74e144058262a6af27cc500823e9eeb210c74e8acb0ec24b82131cf751012083c40384df007a205413192f5057e4d56722935517062d546628be4a6ab391486e933b198a471e8e38b7e998b0c041f1842306a633144fa893312d6323c421533b96a244f62f98b4a8bc327cc50089f9127e290c5468ad10bc22d4a86eca5724362e2c5ae8b9f15ca2a848388bed0de2108c18083531b8a33142e0896b03f6269c49981d11ef2315486e4cbf997e47d489e8b8084c71c9c403803d102a0afc8bb86590cea19e4989826307463894663531397062f94a23910a84c7098c9648b7f16a20a3421192c513cf1d7c4f352c98c82442c8e3c5f316f1442e4128dd513e6280469188632216105c9434263a4362e2c5ae8b9f21da1a4c37884c1250e09cc17592c519d63ac412591c703860f3c13151779d2645da7bac03d1eea4ace7128afd0bf62e4a948c5d724a70e347059106a2ef06d435c90eea27b38bc6ea8cbf0ec22ce27bac38d1a7e44f211fc23f294a218a1feca0513ea17dc57783fd16113b062ea85d709ae13b47ba4e258be617dc57b4cc7947e2a245668b7f179e2d4457e8b37084631361808968855f147c28e85610b49083e5fa8cc7189a083c04d8659279e50ec503893f055d331e626820f198e202c66692909c2716e418f4ccd9dae201c4554cc7900e083c04d8659189a331c4059290998f22ac9e783a31012202c4118bcb0dda2fd45c38be123062dc45eb944f198e2b7454c8a4f16b22e6c59f88311d821a4c1a984c11c4a281c5028a0d199a24fc46390511f5a0ac460d4c4d841e201c626880b2921313640388ab22f245ca19fcd7905f5090e62692f51c25083e40388ab04864f3c01e820f10124d9c5e5917324a64c949aa85d50bae13b4274833f1eeb36cc4a0c62b22ee189a19fcbd7101625049b88f75067d494e403917311563b5c8c242ff8bae43d435e933a841f090c40392f5115619549e7803d10122f2c8b99179041e19645fa936701ae4aca107c5d50bae389c27680ef1fb6005c137820f078a0bfc16b5179871a39d2897d31317a50bfe15082fea20f19d433c93e69c1711348974579a762367219fc33f16b2382c5c18b2f162615e45c24e0b86a60d6c586494186a20e6c5fa833f96b22e1c21185d50bae136406889411b0a382c19f494181ae250449f89b5140e45e470e8bde9b0b0d4c6c24d1b82624b74076844d01720f1c0ae80ce989b346c5f048e583f24bfa26bc5d50bae12c46d9862a8487202c12188091fea20e45e593cf007a441c47284d70042494c5fa8c4d0cb219d433c92c9002e1d7c9ab4c4d91ca175c87a933b01ce40e49a28cc90c4631343135345a6d24b4c99bc2a503dd494e01e93371992494c2eb90f50c46189c0778c4d20714ce666486270c4604bc29f8c4d21dd441e40482431fea20e45e593cf007a135c9a293390ebe3324883919124a719d433c94a90acb0a9c0f744d79012) (q (ReplayFast.packedGroup 6 0x4d9c0b5864117ea378456f4021807a003c40380f125ea02dc00981eb102a3b042ea85d724aa039c40484d909da13a435e903926be39149b38021087a09bc1e283cf07e20fcc0f782bf26da07c40b58bf51082035c4fc8dc10db22f820b5cbe517f6486c5938bed257a2d72007c0f1100e02dc00983a903d600f4027800f0cb219d433c816b114a0afc405880905fe364c1d2821b041e0074423843d05da09f416b8d5f103e2a8c24d923107ea0f040d18535019a042431485d3257109f63ca82cf078a0f3c13e829c841f13f4188820e874b364c1d482ff02d6005c21e82ed04de0f141e783f303de4db477581f11abe1bb41d2827d91022f9c5948b5f17ba38c413e43a59c8a4bd49c28f75225e27e44f989a914024c842608e808623229409880151f1210f417683f5079a0b3c6af881f0bb2126c07181a2853b4bd49c28243a2ee217a107c9d31396264c4e889db133227744ec88810df223920b5d35f0485003e40380b7002607ac01e91911d12202c40481ef001e05ac21e821d03820f0c824416b801e007c0788809075202dc009880710160bfc15f81eb22e6229401e9191261a04a42ea865709b213f42c985850a9215ac2b787ed0dda39146c992f5041e22040b58bd317be2e5c8fa8c192299083e5948b5f17ba2a3c1aa81cf06020ffa0b5cd93270a4cec0b5820f07d60fa421a8433036a098c8fa8def1b39098e5258a9515b231020daca43151a2b44620400f900e00f48c88e8901e207ac0da843f087a43bc13c800f1ce61422007c131001e44fa0dac0f1101202dc009880b1b260ea440382ff057e07ac8b988a5007a4644744862d25e2118498685090252175432b84d909e615ac2b1801905da4ac43f986ed103e1e5455183cf036a391497a86d102d60ff44d8420fa70a15e42f98b98836b2f4c5f38bdf172e2204492416b9c8a4bd49c28f75267627e46e086d51b3a07e459040f1900e004c0f5803d036a05ac92a80f10cea19e4868820f04c63b6a078c5d721ea135c6d98311261a006c21f80f082d700f40da8807016e07ac14e86750cf2083c4058809204610f4139909f0296401c034853903de1d6c9b6856902d63fc214ec5d50bae13b4274831104ea4abc4058809204610f49a2909f053a0c4e0f78eea8623142405983ad087a0b6a0dac80703d600f418881b50cea19e4868820f1fe2098e00b843d250d083e33c8675075a10f400a41b5807a098c107801f036a4b8a107c03d041e1ddc2ea831300850c4640381eb007a0e944038310841f00f41079190816f202c01e81eb073e004c40480b70cea19e4303883d0e5642f432a9023087a0ba43e8899104de080c4dc49919cfa04c483083cd03da450a3e8c0491e7e094401881bb0fa120f673b91728fa348141e24607807a02dc0f588071cee0e9633c86750cb22f2c8118991087a427c41e8e40816f00f40f58807073e02dc3039190816f202401e81eb100e0e7c009872b21ea42f42eb80b71b664c3421f843d20450c4640481eb007a0e9499c827522420c443ab853f087a1f4250fc0b907ea033a4f3c3571b9126465e59023087a09cc1d680210a8230f43ae883d8ebe1e549af8bf30c82378c5fa4607a2e6229417a8727256911860458089025e020c35f82790aba374a1d2c03d22ce07ac8c88cc926de0084131c3ad026210fc21e8cd921dd083e32b81290c56175c2a0803e8027202c0f5843b007a0e2467e80ef14f60d1c7ab80130cea174ca3a940d058a0b2c1e283cd2462188473c84b30936131c4529172802707ac21d8013100e202415f8389068e07c401e8cfd01de3d5c9868e79041e4bd47228f4704c621f49af849b092e0bb41e792311af214c4311862d074a2f1c4408be6874b21f41fe89b107490ff64d389f5108a38c444091de84c7004c0f5843b100e20241c4803d1eae33f407782631e8e0d1c1078e4525ea4c3473c81f122e64e144528497079e3dd44fc89a91b820e945e98b971aae45321d2c8230baa1bb460a42639c4e43d47cb8016841f052c03485390d9a15ac89090d2802700f40f5838919fa03bc21d8a7b068e494c7058abb1af2004c29d84f30c56188c09488070cae158c2b3856b0b2e28d432a88a505ea1c9c3fb41eb807a098c40382bf1016202426f846103d64cfc0db928d1b7e4e543028b61168e1a4c66241eb807a098c04d86591016201c23083fd2306137c40482bf0cf219d41078815074607ac7228607077e0e9441e4607a6c6137c4fc89f3127e28044f343a5a6c62fec9f48b8b20e22d7487690dd06a6371417583a483d7460c26f86070e7207ac4c88be483d70ff426f860503d624f450289e7953e51947e68b8d16be4e141759051074b07c48d641eb8c0a137c4fa894d259a52043af862d28da28c40f58eed07f20e9412a8a1e93232fec90d93e916ea2e2c5ae9025153e1a4c1e883531e32281c5028a0d0b5e24d44a688c71f5238e4058939b234a0eca230c80709be202c01e8263013619e433a8461115a0a2e1458d72915b03a41c788ac88c3201c26f880910160afc01e8263013619e433a8659071a1184104834713220d2c07493cd24d646241df4991882e118426f8991279a49ac4f3935888c31184a3a4cbf85d6277e1048250932303a4456d2731ead20f67f38be48bc32da46818b7e87fb137c9e6926b204a331c54f8a0513ea) (ReplayFast.packedGroup 6 0x3cc1f988a5100e4bc4007870d020a010414e8e8908c2212c00c84eb05da1ed46af40f3801e1c3407983f39ace4d0400b40f3900e4bc4007870d020a010414e80f309621afc31587b502521b8c32b82c50ad6158c3f840418082010c373429d8c46189c097884b0962010a082d2f113221ea47588a59025232f2079c8071d12003c38686e70dc21ed48038279025e202c76883c8805f003c08291cb001e03cc403810510164d7c404829d25ea4d9c3e881a9057e4c34087812f274e52dc156826f0422070c1e283cf07e607bc8468e6f193a1e545fa8bf31eea175c4fc89fb13e627fc06889a9138228040178be913a6148c311862d17ae1a5435b802b098212f45c98a7d15822d2c45c8ea91bc6199446f49d39902430a4c9c5f317291f460078807020a4bc44c9429da5e2003c4ee8cc90c4645143a68ef70a11041600780f3100e4bc40828e89053a022c046880913b227244e988470e2a1c4c17c87d114c631b41d08a4b903612524e9c01f0066201c74782072462158c3e889cb89de47ca3e8d2f526be1f445fa49c9801e52bc8b386bd89ea308214ec105001e03cc40392f126be0a7497a88091392007c35e87150e262fd427d87d111220f1416787ce8d7b007c00788071d1220244dc88e509f61b7c3e782c91dd60b3c1e283f103de1af46f849c9853a003c40392f1020a20249b3862d26be52bc40589c90e2a1c4c5fa8bf317ae1ba471749c9937213ac241477d873e082c174824a853b041400780f3100e4bc404d829d1992264487d871313950a76403870713221df40a5410581e6003c63181051392274ca57829d0c45287e5e48bab17da2b2c9df47d197e62f5c9b383cf07e23dd4374d28315650a76046858f109214c42c58da30e2a48c489886ea820b03cc4038c63001e188c313812f0dd24e9c14e94af0a8a202ca5b8069101207bc38a81050fa10a7614e906d07e60f12374c627025e03cc631800f228a1b341f98e7f0082010c52c80850dce3b344c140f3801e03cc8e5800f01e6201c978880922ce1ba466489dd143e202c35c8ed122da4e9a50fce89295e49f4259855d0cae32d488049dda5e2026c87d89db8032005c28446e9a396318c313880b100e04a409786e9274e0a741e29031296e264e93e85d48dd3189c094812f0c46318c8a285390a12484481894b681e7264c046808b1012003c079871309de352c2c486e9100e4bc44ed801f006647ca4edd16726111ba64c9800f01e61c4c424862281e7264c046808b1012003c403880b261a04a474a81a501e627647448ed1078a09e40df88470e2a207c027810d230903ce4c9808b261a04a40d2880b1d2a201c978800f13a6188c043858b190e03cc8c2804f0dd127667628c8d1991274e046808b2352188a4e8cb3906022d4a079c2131b46117c1a3858f01e5272663187bd228a3bdc04349939012003c403880b25e21ae44e88713132633247688991078a4e9c4dc826f1391264e00789d10e264c34094880710161ae49788993274e26e414e84eb00860f14818918e93a3201c40586b9261a04a40d28809001e27646648ed113a20f149d382cb059e47444e986e293b3201c40586b9261a04a40d292f1001e264c31193a7053a0f1481894b7295e12c44dc899913a7207c0279495225a46124c8d2f1013643ec00c8017008626424e8d2f1001e026c87d89cb8032260a4dcc6e70dc20b4c3e749998e2a082c3734993a5e2003c04d914513061c4c4c880431dee1efc00b4991a4ea512a4c1c4fb28961efc92749258f9e42da472c6e3042206fca61920c91231baca2581bf2985212e37390070dc11f4638a84fb190e1f42424c58f0b161b82423c6e30b261b9a3e8c4fb00821b9a368c35d10951af639583a32021195689a8b968c0f1a6c3a4454986023c5a2a3cb7b0bca2bd2286d0012061135e6ab84d7172913f612a82d689af14345e944bf904a218c6958e9c87fb3bc4a66842311210e9641284be85430bdc14b82a107890c4e15381ec8623220c71542ff8ee64b1214ecc6304de09948368084851724c4573427d904a34b2107c30115ad07ae0b4847081e30c041a988f6813700f409792f1290e020a01ec08901163b22007c03d001e19dc04d9079100e202c07880b711324f9443a416b888221d2078c6770a8d02de04586b8801f00f440a81eb001e026c33a8679100e0afc405880902d6083c45292550e4a02dc73b8dbf051603c45bb8b2917f62d7c5ee92691f5e0bb43af92a71c6103c66df827d24362c9c37980f084fb22045b48d9316a22c6c5e2828d0f5e3ebc17692ce841f202c40386591092408c1078bf517964d7ca1d8a0513ea2fcc32093c0841f22b42218349068e174c10482c500960abc40d8b8e82d7202440582bf100e00f4007809b0cf219d40f5881522e602dc73b8dbf234e05ac6aa8bc5243622045ee416b9c9605ac5bb8bd116522fec5af8355130505ae72580f111022da45a88b1b17262f1495083551fc103c68128e4b24362d7459393990d260d5498c9376816f22941c488ad004235e4930402185da110c5c7401380ce01943c9400f83d600f440a8013016e201c078800f0042196433a8679057e202c404816b114a4954392804b041e39f400b826f087a0bb41e2923107e60c4c751420f8cf219d400e8131002a433c7c485d3143d05ae6c992f526be))) (q (ReplayFast.packedGroup 6 0x5c007802f0f8a1b8427c80f5108e081c6a58cf1009e20740ab89c8808300bc0078041034a0fcc8e68018834b1f1427a86e082971ba4768913881ab24fc6c2402f805e0694007814b0e1a035433c8e9f031604bc0448d6104861ea4a4390b88487003c06a814b034a02240178679025e062c3868e9f1ac20b6c07988070cb24bd426588e512aa0f343ca8809079e06fc37384fb24aa47b4920824311024ab2265c08914b10b6e386801f042e1b8c3d48a58834b003c017814b0e1a03cc0d2829d9ace005a0d2c00f02961c3401780f310961a1c27b83f315160a747f8414b901200bc0d2867901aa062c09782db100e4d7c32c8955029641841e7853918e61a843aa862d0f2a3d3c97983ad904a379442f42db805e06940c5812f0cf2022406a800f14b2022404587cf003e1afc83e88e484230a5c13c41a5834a201c017800f04221c1c4ec82db0996005a16dc00f005e03540d2880704221c1c4ec9293100e1c1c4ec8715297616342ca8ec520aa085c3ae8a6f18e610ec1c483c11495084607983f310961a1c27b83ad1db620244ec8016834b201c00781a50e0e1c4c38a880b0d710696007802f01e60fcc9d389d313ba212c06a880b034a007ca5b8211079a0f14404861d0c4248c43c69337073e094428584d30b4e15b20d2c00f005e03cc1f993a713a634445c740d5805e003c06a870d100e03cc0d2801f1ace005c097818b12aa521c4058ed10dd2367a0d2c00f005e035438680f3100e202c0d287a91f261f6495b812915ae0b6a286cb8b08462d7216dc3f314a248320d2c00f005e03540d2808914c5069638680f307e606940208015053b274c68841a58e1a03cc00e8b8e81e716442ca86e081ab201c0d2802f0cb2003c40580d5101203cc37687150e26207c14e812f03163c7ca4389ca853b003c01781a51016035440480f30e261c5437682bf0cb2005ca5b826f13b24cdc1e28fdb053903ce0798089025e062ca4387cf11c903ce1f98017296e09bc4ec850d05b50356007880b034a00bc543870701e62764949812f1566020c2a086a119921d5406a86db146903ce0078a870e0e00bc3c680d519e6003c3898715009e202c0d2802f0d0e4e9c079927d0ba604c405c881f132e3e240ae810b019d03ce079800e93b343ec3df82730eba18847e18f8893972cfc14ecbf325ea4be44ec938926e64d9c6148b8d139647aa079c1a5005e301c0798d1123f60f32079c29d01e52e3e343927d10952a1e0d2802f001e2a1c5c7868710960fcc1d6927c971f2a1c007880b005e04bc56bc18b156601042a086a115973b441e34ab38312062c6114a8b8d0e495c4254a87834a00bc00789b9150e022454589d307e6344493e4a87801e069401793a714c704bc0c58a59a1ae0f32528c7bf04e61d7468885410085277616482c50dc5276668689f293a70b2c16786e2834b201c007802f0b2a164479d94bb011a022c40589d30996084c23181a493a7003c405802f0b22165479d86e10b1a023404589d31d8a2944664856921521af47f849d38cea0234045878d01aa1af454390a91d123b4413c913e93974d9c5028c7113ea13046308b78834b07c474783cf25f24d9c97a8bf3034a21024e4cb05132317ec5cd41a593f224fca5181a4930726a435b831b120524964e88d8a912304bc4a047d984da1de43ab46bf803e006c044843f0f9e22420d2c1a5167d0b6e0dd81bd0dc60a741e241a596b241445c340b782620694631402f801e02dc386802f0d7e007c6b382db01161ecc69d88471a961b84109924708c622948e187f48fa31b7c3f846e980ce3b3a35fc00f016e1c3416d87b310921b8431584f51f150b6e05b8807005e003c38682da8b1f2d145f78bdd0d2a1f622b5ce890cae09e40b0913e899714fc2c740b7900e132c05b800f101615ac40486bf0e2a1c4c35cd2e90d711afe8b3916b001e211c42482070c4618b44e586b9a6ce4bd49af8bf317ae1ba441f458f8f7a32222b2c58f0b16368a265c0b7011a00bc00785650876132c2c788490b1642da265c0b7001e201c2b586230c563a24094813100d6021c4e484cb09ea12ca2b5c00f101211822b2c00f005e02dc403880b011a022c231880908c227240988c631d123b4486244619d8a14fc6648622834b38546ff40b7805e02dc0d2843f087a005a0d2c807001e11843838715016e159400f800f10160694a5b81ef00d23a246d04565801e11843838715016e201c007880b034a005ca5b856521f511860178807001e0b6e1f9843f034b202c35c40b7805e003c05b843f087a0fcc16d93a6816f201c00780b70e260b6c5fa802f053a1c54027880b08c204bc09481311d2a4e9c67581a5089a1bac40f927d021a52246634461801e202c01780b705b60a74403862b0c4e15747448ed10a8a431425880f312490b6e00787130e0e201c01782db025e04c41e18461228a332461e42db801e1c4c3838807005e18ac313855d0a82332432b935902be0b6c04184618a12260a05bc807005e003c1f9880b016d0fce4258ceb18de1b8a14ec2d50f9d0416416874718ca3872079c2d10dd500be007802f0e1a041469d80f2820b00bc40392f1001e1c34082808b011a1ecc42388491a961b8427a8585010e081c0df8e8f079a04a414e88a5246240343f6429d8e1a0a84733880b26910416007870d01e7) (q (ReplayFast.packedGroup 6 0x2dc3db8bf0816f104c019807d1a5a239461280b6829f496c874407d9a5a00cc2098c31078601f46b38a6280fb0f0c3528d2d179a30c45fb864116b6300c019841317d6209c6b98d9b171202dc3db8e7b082e204490b8f1d181e38244ff88c708de0b6403e814f195501f6448858b0b0a01f431587f102521e1a1e1cc311a5a300c0198cbf14c61f0429f8cd9214e3394644812902620f0c61e89d6997f34b46188c030066104c05b85d517b222442768be3173a1bc465f4d739a5a2fc2618cd2d0066104c472489189f213dc44892fc9817022c27c85650a62439a5f7ccd918622fbc0938c0a9acf1f047298e3c9abf1c143704c3d9d6230f26abc7531f6a39ea696cd2d180640749614d2d882600cc8494981840e26022f0c5e1178d34361998efc993b061c0c18c731955276e93d925b1956117c8e7927c834b2d44688833a816f300c0198413016e06944ed426b84d62fc2640c11d035a0ee2617d29f0f7611646d44c2586661144853809b1c6d302e62886569497292c5f84c099e7e06ec10f4a67a8e22d62525c7b11901265e43d88750f6222ba155c87b08b20aac61741a5834a04bc00f8940924b0a6413c48e597e222547fc90fc908f039452547c58f8a408a3c9c207108d1c1e5f88c0917ad19de5ce84c117b10ec66128bc48067104c019800f008247343e382cd18d638d41d88677193a4d643ae87071992157c3c985d70c4e01944f746778066104c1d8800f01121f1c02091cd05a219dc04689968763104c0448033001e1f1c02091cd05a219dc04683b1193a41f46e743b1811a00cc00787c7082647341688089008219dc35f894107621c4c1f9482197e6213c5ac46e597162d241848fab16f519ee6968b68876302243e391cd10e238d4635845708922394372804f104202d41d840339816391c33d84131a1a115c6058b890cf62f345fb8641082638ec686845316e6246c4ff88c713e6252c4fc893f07a620ac16a8925175e21c420b808916b60c241da8d17021e2c1c3138ab32106357c533803301d62b3c59285f3173a01247b485210fc628c2559c62b15661752686c87510f61ee4457467b9816104c33d8bf09817104c68687c31932355c6158c031cf621c46af8a67181635862fa8bc716a22dfc5e28d1b8dde1e42605cc0b18ae34346ab87c31a36104c64c8c2b180639ec20b89e313ea25346b0882b0bea2d445bf83091aa935864f08c330f8639ec20b8c2b19322d745c5830906be37e26afcc9d0fbe4d626abc4131a1a1f0c68d89249a1b302c04684131a1a300a6aac3d31f9534b65e78b5117922dfc5e28761109d346e209867b25b534465b48b5108322dfa686d2c327be175c27486be9817104c2298c0b25b5335627485d498171ee443d472186be302a33dc7b918e919de00e86eb09622902209c7210cf619f4146867b0cfa19dc8e043838e2a0e0a0acc495093648c420182a902b2104a390c7210f725124007918b19a9340e320947e8deb2f1c37a8b92998f28d45cb86fb17a532fe5e68b9d17ee1efc260916f17d524e61e88938996b082c8e848e58e2a239227ec2d909f925c64b884e2995b1a546ba40618e2e018264ec089011a0fcc94f4c8da43e2062640c89d10e129565e68b4116e62fdc5c48b0727a629547694c73956618aa638c70f00f931be22b945898cb0e2c0248cbe98472ac47b58aac98430da456d4c1585d63e6a604c6fd16452fbe045853f14812496492887a971f303c6048b4095af115c9444365a8820d945774ab38b1612c44a04535873a3a32099c0670a6a020c0994a8388a62a0a553c5e916352a2e5f6869517b52a1e51e8b2494df0d545ad4a639f3a4bf2091d1450c46189c29c81231d62505a528d4630771292e1c083488d831b0482941e185e2078412949cf939e1e9a51ac6ef0dea2e524ecc4572509159633b808d09f21884932856493972f6c5a18da5164d04b60968940932f1afc2eb46e590f618841f942ab90f60aac22b820d241a162c37242ab91ca116a11ac2ef092608d4155492590e2112445748e58f8e445a35ec6bd0031224e0cf8e188f7f2fac5ec876117ed1b6e27585168d7f3acc2a2894100ce27ba35cc87b0306250431584b10dc11a86044887b03062504315801f096242da310c7c5154d169e3d88c6a84ff09fc9634565948246a42b28cac8adb36ac1a7456b87c603c219fc33f200e390a03fcb5d083201fa1d8cbf3170e2c145ac8bcb175a2dc41d88d1680ff2dd45c58bcf16ba2c245a1807f1761142e5e3888f1705132e33d8cf082971c340a54391913619f488943838f7e445a1b0c20d071a410c73842db8f7e1d72020c02f008219f422a9340834b04bc22a84ca808300bc00780410e1a226471f912b02971ec49064041805e003c1b081a5066611442858041003a04c416d8d11078e19ec9128e37112649141c883830295142e228845f0426490c57186e3104221ca020c02f034a1144199800f0082142c33d8e37248a20849194041834a0ccc017800f008219ec71b87c723790d86017800f1136110483c923306c219ec9284243924a2ce20d2c02f0e4200bc007824305b606942858017103633c2285c00f0e0e0b6c007802f048649e4017800f0f8a021c35e8e3522cd0b6e007802f0486006c0988c63002a18ac3e2853f0a6238d42b5424388a647320d2c80b0082) (ReplayFast.packedGroup 6 0x7840cf8d6b0cfa01ac0f68345238a13ac264851b09ce01fc24e818702ba040a273c7db0e150d161ce80c50a61078603380690b4207b426687870fa2146a059c39d00923024128401981660e7402481090c4214d4063819f0aca1a1c3508509068a07841a28687016614d40cf8049073a1c5c408867d0032433a0f0c4e720ca1474157856103c201aa1a2c0b300920e7408480c70aca14d40cf86870d42142427380b30a6a01241ce8109018e1a1c0cf86a1008613ac00c8dcd068914262ed84e90a111a1e2b280b31a7a0c5415f8c028acb012434385651df51a1e0598535033e01241ce8109018e1a0c3509397016614d40cf86868d43076442a80168d0f1764341c683002a1a1a310c39d0196068475e40b38166159639587291099002600a800889cf1cac394934681bf16ac2d48ba28167037c02480b30116039c40884e7003e4352273c39d0166067c75e80df01ca01241a2c32f260502ce059862110160d149939038868b188406f839d00920ba479f825103b208242b280e309d2174c28440b381be0e7402480c7019603e430f80b3068a147427384e9207203d417489de8c3f007c0ec88111a86005c30f84ed219d0d1605984c7080601ac177834481bf0e7402487170cfa037c81c84ef0c42147c063858919f633bc07a40df8e2e0e74024919f01be061c0cf80831d7a13ac065851f0a3a1584201904f00d519f610582e904a10d1633d825109260d1410f467b811a0224174825119d6124a310c39d00923af428f851d03421584201929d00d5159610f808d0112159230fc03f01ea0764102824e8acb13fc00e80f48a63037c0cf8e9089970c5415f44b186b607e460f8dc688c316ac5e143618826003c15f802f16ee201c1b08b5f1046118473b8bf488c32fec1ec887d17a219046fa89f9126a083c58589ff118e4c3c5c688ab01e236046f592f30176063c69d810701ce49a222dc80717f5104e1d193cc881f2a7c695948084470f8c2118dd5051e088c4ff4405911e0f8c23383151952520400a8b66878724fc1474391884632bc3c840b796922e0457a8309016d0dce3bc8a6b0fdd0bf608e945e85571f0c64c427f94221f82135c7670ed2234a099c45110e9049e589837915e902d6491897d1c3d01f6224849480670c245b84015802a21f403e8033001e132c09380b50cfa0e442d38f48824f21f488792330f8e3d248c58c6a80ff067c202407d900e00ce00a887d0fcd005603e880900fa104c00780150f7621c444d929f0b4e09ac0208033024e2c542eb807d008200cc209800f002a4a7c3dd8871113609ac2d3812720de01fc38986e30c4e3a246648dbb0ead049e2308c2e80ff01f4209800f002a1eec4388041253e420c03f84fb10361b8200ac07d10120052070c93515cd01fe020800f0996226c310401580fa003c209801500fe327407089db00fa003c209801500fe03843d8826b072201045b88133021e2aca03fc07d00820054209807f10ea060c135862b0a46003c43887b126ce11643ca8b5916e20c241b9407f824e21ac241826b00fa226400a8041001e104c8b3916b00fe022c17e86bf2326250203fc07d1132104c135916b22ce049c2419367002a0e440458041001e0bf435f8941021e05e413f880b103a460c74a81070cf63b74155807f109e3f8a17ec7130db50aae5b28b6b16ea3cbc7d5427f9dba2dfc5c28b6117021a54372415f896213ea0a5c71506c104ce5c393671041049e03e80150826038643d84590116003c35086b8802b01f4020800f00660f0c070889b10d600546058da881c301f40078033082633c405ac14b204500561e1807d001e00cc43580150e26352a00ac07d001e00cc135841322ce1af444c916b00820f0c44d845b10d6105c05a8da3024e00542cb80870a62187c32b815f101602e40709330802b00544a081331481049e3c680410c4e188c09980870a62049c03582ab1016103c13f42ab8082003c38a82aa84ff0bf413f4133802a04cc2a240b580fa0104135889916e2003c019841322ce1af49b383c31136116c20b84fb18e6162c7598565021e09ac03e8041001e332c02780b5057e40547a34565871e27221e1c07d001e00cc209887510f622643e2437396e22f5c9978be9106a1a54910874684d7201c03e40b796f62e14625869520cd01f66018413016e09ac03e83730f822fba1b9cd2d06e600cc97e8c0304d6116473d87ab17e10dce0198d2d25fa2f3405b8bf70c8201f45b98c0308262d6c6b98d9b1712246c4ff9133118e345c583426b9a5a2f3405b8bf70c8201f45b98c030066104c13587531cf6105c1e18cab21ce14ec2b280eb17e2366c5c48d5712360f4c93b80e906860d144ff89d7160e295446381971e0a11cc1b982d9164a0764125456584d6300c03e83c321ce14c4209808b1a5a292c2b243c39806104c03e826b09da13e48a4426b9a5a2f34209885d1806104c0198d2d25fa327473d8bcd016e2fdc320807d16e60f0c65580e7160e09ac3e68d9b1712293448d43c39a5a01f45b983091806104c01992fd193a39ec5e680b717ee190441583c30f9a366c5c4891b07a610644f9894b076a043c63943c39806104c0198d2d25fa327405b826b9496265a05bcd2d082609ac6968413016e31dc5f840b79a5a104c601803325fa327486c8bf080fb34b4209807d1ea6)))) (q (q (ReplayFast.packedGroup 6 0x1b9c0a58cbf0d7a0b241a88883016d1b9e403880b0b7e00540178e3b0dcd0b261648b088dcf4a3c93583bf13f227cc500940f0d2a1d84373877d0bee2e923bec5a9120617dc6d346e795e62bf45778af906063eaa2dfc00f0e2a0ba600a836085932a2c5ba93c717622e2c2df8b5c819f033c373880726ce202c00a802f17e62cfc58280bf170e30845b840cf8592003c38a839f05d24b543e780cf04a61df402680170cf2309a067c39f0036202c0078715240a07b403280cf11fa0fcc0d184928f9f19d43c942e985d20b2400787150e624b523c9d1cb001d1cc600d8731002e495c07985d48e6319e4096c01d011604b2373c00f0e2a0054403887d1d424be2164c00f002a0b2496a801f0e2a49f471e89990dce083439844ad95162dd42568b428593003c0418c87059213c496a42c9802a003c38a8793040e1b8c3e782c9101600bc0268251073e37da0bec49d092a05f46364e4180662d6205bc0b716c138f627b86e09c7738ec00a880725e938ee4038e2d9cd238b45f6421d85a2087271cc30104470d9c1114e3585e60a6c7d24e338cfe3cca718ca7328fd38b64198bc09c3745f45bf4dfd8f821f0c00b4da38b1a1d521aec35d072a2cba398c7310f9e022c70d4731a52e1cc2681cb8b0c0a2dfc26f8d028a5314a491649dda1f21eec716818b0d0627746fe85911b4538ae18189049c4f398400b4e2582660e3c22883490312431a70fc5ab176d38662d58b188ca701a403286531e153856245819f0aa64e326ffce45035625aa6fccb910bf62bea05cc0b9010533a68c18b4916a22d1c4448ce89be33f2459c4bbb90e6062c4384b6f802e1a0c3dc8c6a835706ac5b78837177537be216936a9bcf40cc5db4de585a60b143f74de18e2636e62788c270b2a1f9a66bc875161b112c00b402181120082553c2ed0892126a1a6c351161a3c1c784837115da2c6c5538db9111622140748b2716522c8c1a68e0119ae4a5a553cb0d06e22bb47848f0706a2378458881b7088e2a9c7ee4de196362c341b88aed1e123c1c1a8843b1fe50f2641489f512a6210c30983cf021e0f226eec7f1091a1fb2590cb210ec22c726e9cd9310e537263db8f529b7f1e541d24db99636222c4428b2716522c8c700844714521edc15283489b6727c45ad4daba2ca45a46d4ce49002d36965998f0f0cc600545a24da183161a0a6cfc2f70fe1032606480829b37141c95f4d938b2a1a0a17cc497093a0b1c17c4d8b8312005a6bcc38b24fd35ce00f8f3c8aa71eb43d7801680470f7c1908023064a0c1c1f09074868b0d9c0e786f30d26269c4998d510d6a0f7c1908553097a1ff440183449ad718e45de49db8116276a25dc8b5097623426b3c30920ce3c026aecbb511022f0a64dc7bd1935150e3ab875d0abe150a6abc5491a45350e43888731ca2062c00b4d2d87c64542695c38519f9023e226808e9a2f18bc5e14cfb87960f140c1846299cb177c5bd4cdf88aa114c00b4cd19102197c6f149e78602279a631d14518c6020a664d2f51f6514c674a8530997f21f47c392f8995f09d41e54cab8c66402c745469d8d3a3d7219fc44b0892005a17dc2fb01120cfa64ecbf717f22e248da8b728fcf17643f385d499333feca02484b81e6212a3a6c55f23aa1d324dcc83f17f51cd621f8016849749f437087351371021e34a8be8810b1c4417a824a8107020c0438085002d1d363a686e098e71ea43bb87f10ab21d52625c20d0e2240d261ec0e90bb23d8c2eb4c318f6a1ecc00b4c2f83f2398a516ccd90a7e19d431181550f7a3b145168ebf0f02488a612c4ef1dbd307e388821698172f845ac9415164530261c08f5697df1ec47894ba386160c3445c852b1e412e6e2d59084808713a40214b15971a00545be4adb925e27ca559c0491ec203a46dc817f21452aae0c5913294d7039c64f4a638d0219fc00b4a55806e00e450a8a70949b217c160886294970e7466f4a4197362c1476b8b2293bf116400b49dd9f6a21cc2ca887493b7023423149d7a15a2fd24eac5b10c25265e0248aaa92833bec15748e59136451c8b28891a22a005a1f7c321063a051c14a83ee90d71dcc3ab46d79a261e842be86d690bb20cc4ea485583923db44b5484d8c2e153c41f41939252064c159477f8a721dfc3268f651bcd20d6181923490431964549434d888e0d3230fc42306a60c0417744b1839e12c200bd237002e4c8a071c06504da47c2021c049072e039c071861f00850a763208bfa807f039c071829d007d1f9e2e9818910951f8627887130baa03cc42581890bb11f6e64f8f1301ce497a3e8c5930a3d1e6629487990e8d1f3666888188f8b198c32d8b5f002a2d3a3c6c25d07651d4e5fd865f17811c2e5008d448dcb16a45d246db8b5216fa05bcb7b0b5202da35ecfcd1dda508235ccb6111062dd2350cef116b91a1e7188bfa8cfb2edc5e08761177519c65d8888316f518867768f008bb727746ae456595b6516c85d4531a0c2393c1e340d59a46108c06a8a068a3739aca1088608a132cdc5bf8b5108463612273cee71bb9136e26d84dd183913268bd8bc10c5e2f3a1a2c93312d6412c192830711620f8446742ef87c619c2152c1890d0508d6128824f05de07b20f0c049073a19f417a92ab1e7e35e40cf81e1054e0a641528daf04690786024801905ea0e749558f3f040e) (q (ReplayFast.packedGroup 6 0x362c1a4478d87162aca190c307017a0c823bfc09f20060fe2214c309117222d446f84290f191df649a8d708ef71ff45d1473190563552207c605081d093e13d824e87870d4c1e1451b9072146a38fd31b1ee91b9e42c8cc88db700543bf42258d8e0892368c82d1bdd188619986208d83061436046bf900e282a35cc3691a5904c634d8798824b1eec3aa4083824a020a095c12b010503b60768082818b031404140c7818e020a066c1310105028e0518082803b00740664135803a04d200dc01b026903d600d80f488b3116467542ab811a022434182aa8ce303c4582450d8a1a2fea05bc0b7165516ee5278a9915ba2fcc5fa80f1167e2c145ac91fd189a2e1a2c7c27305ad15d65318fcf002d159644d914710e221d43e08b0c8a374b04a3644b1882e125a14ec29d17a111ae987860516e90efe3bd8f9e872b005c3de8d4a85671ffc3fd883f0b761ac2119c5c90cb608cc980424f81d20e3c0abc04f232a202c0ab40f181e245ca125cbf31052478c119c0151779063e3198cd081e30e542b280f1072a2f8407b818f16b20afc119824a84531bcc0fc8917127a26c45028229216607dc36b91d284970c0418a850115ba293c404880717ae2fcc34988290b5618e44b58903210a245c502899513f21dac3b689a309424f041e788d3119a00941258a411136275c5e5424b83f20d543798fe88467063c5ac82bf060203c41d08501072a2f8407b887d14821c7c411835517ae1bb434981cf100e2fcc41485ab0982201441d8de8831f03c40e8818f057d07461d0889b088e0d1c43a88731bae1654803418f831e0c5407892df0742201c0748cfd2685063e0788ed711362f2c127948881e308cc1d180f116b2092c5e540f190120afc1df839517c22f5c3498ff508d62ef441482331dae21f41108b871532293c1f1830106a63824078836113f227fc05d81d10392240c46391af1eda063c49582b288d70e5400743bf872a159431c8ff484673fd45c38b2304662d6428d8015177a15d44048bd708d618e41df446b872a2f843798693082e21f4235880b10e62cfc3ca84b0877f2c8c4048bd71fea2e1c1198b590a3600545de8829057e0d6e1ad83be8aeb3fd4591839517c208cc5ac81f9170e202c59f83e320a224f4499857515cd146e404851a87870f0c828451b8466528c7fa8bf516462d645c38add1532293c5eb82bf09a70d6c18084d2864b41dc192423390162cfc7fa880917ae0e3c28d8b23170e0e545f08bcb08f608cc2b2c00f177908ce0e7836707c61bcc56e8a99149e20a43198e0906c227e44f98803060a0c1c4d4893520be41744978a19064a1dac2b2865f0cb62fd41198bac8acb184c308813d094630ea28dc2bf16462dc428d8bf510122f5c00a8bbd1fea20ac5c3839517c216ac41a451b9fea2dc497b813b057d139e4178d5689a7073c164428b8602073c47d828a89830c040e78fc0895b18e442243bf87c60c046f64395979652243f0917286c3342c18e435d849e2f2a177cf7912d50b2614783e31d6d09ee1c78f6118220b2453d827a8593304427c8f61031622b213dd27d0ba6117a128c18b07e5093e8bf831517ea0e8c4048bd7049e2ef4417865f0c5e16ac8b8872b199a39d4024887d09ce033c5ac8be106021a4c7a0896b1e3224145f48a0516e2241c27090ad240a4c0a127c809001e09040178a2d0706005a125cab3291108ce2288f5684171b1c00741ed978e04b64cd8bd081cb0d745788b2b06d22d2205bcb2f08462d12043cb510f8a2d32017c00f016e03940178795196a04b2017c00f0e2a039406780150296202c043802f100e38ec119412d8e2a033c00a8d4b0dc61b8410384eb0106324c09640e5801e039465a800f0e2a02dc1d180870416005c0f68d3b0905082e05b82410905039604380b7001e005401788071c761e54105880b18620394119824181ce43c2119c4df0b1e146c50289f5077e12b2072c3a301ca332a105c087016e0e8c007871503db005440388dc810f02dc0078715002a00bc403808710161fac1b091d91cee052c43e936717e607b43ca820b0cb217542eb879309ee1afa105d43b1bc62814a3689f5013d07b60078715010e033c73b80151c7a1b8c269820704161cc412540cf9bc233ba043c807016e033c0078e3b002a201c017814b26be2fcc5eb9367010e39045d68fab1795033e00787150746005401788a505ea4ad474f86230c4e37ac4dd8eef002e060c52540b7819e39dc067800f016e093c0f68c27249219e461841ed801e02dc067871504a20bac1198251009a07b412080cf05d6005401782f104f6093c0e04251809a093c405800f016e052c38a825106a2005401786bd2306201c71d84df279a49ac1df8ff719d1093e00780b7019e1c54103820b046507b600780b7019e1c5417581ed049e081c119c00f0e6234ec93e87e683db033c0078715046647443ee8822816f202c0078715002a00bc4038e3b0dce013405b838d041a40fc6b48d73053e07b205bc0b7165e2d145968aef1be22ccc36d8b2a816f1af48f682c90ce2460c05b86d105de02fc1ca8ef10ac90bbe5328aa914362c0c57b8aff15f20a3c17786950ec213042d48982872b0f8c05f8d7122a6159449a8bab20362d9205bcb49072a02da338c6b90ce2220c1ec8af518b62d22373c00f002a00bc4038e3b0b7e) (ReplayFast.packedGroup 6 0x255404d40098e220022594c5190a4213c40044a7b838e02e2187c30f11f5296ea4a947b0691287e3b38a7a84cf1ebc3ab8267256d035e06b936717ae46cc50f4a4783ee1e8c212913685031dac523828088b7479c020846a86b720249c28bd106b62ecc403935f24aa4f2a1adc35b17ba2ca44058b45270a116c5e8800f1a2e2f9c3798ae914b62a9441c8605064a2e345fa925527990c960e7836707c63824361836113f21db41838305126a0c9482e435b96522f744058b4517a22e645c6880717f6137c14e860506b62d7c9e5827b25e52e669c287e1270a47b492a8bf48c0b2e643024be9880a11ac1ec88f697ab060c00d4ba3878a113c2268016973301048f34b558f7a3e845af455790e646c443843f38dc213e42eb887b030e0fca25bc4b70aad2b5632c86909323266c5e540d78ce2035c2f28bad0fc22642523cc191c5d134e5c18a9115aa291c5aa94a509a52e560748f57224609d47ed8d3d24ce16343ae41238e2a0e0c3d48d3b220e048c00b4b858f521d5a5b3c4bd0d692c863d78756962b30447b08591088a3d5a56cc65b0cc62c5254bc9d31aca1fc2384cc9f09e2408438480e70baa165493a4a958d4a485a535c87110e6114c5314a41836e17a24cdc5f70ce12666180882508463fdc61446a18c7a234a1cdc355057d09fe1e88c5a83a318cc2d88cab0e8242120abc39b26ea20e4520868704fe1f4c3df899b1332055c3b08ad9152a3914699800f0cfa16ac0e888390fa61efc13f8a41133626640ab87610d421ef49144a4190721f4c3df8a6b1482266c4cc827f02ae2a5c3928e3b07364dd47228015113219f494d8823057e16ac590838f07c60a2c350499b8bee266a5b2ca6321ea42025b1c4271d4d2cfe1848dfe83d7109c0f54b0da276210a2bac8991c7e132e7198574873720e43e987bf152e266c1cd88390fa6132c3df4b0380923d846de8c651df605fc00b4a7b8ed2383c87090471b3929ae2f9899a91233dfc7198890949f0c0466d820e8bd30104202427f907217a413f87be8e171c2c4f945e9949e266c30185e90bfe266453d8a6b14812bfe21f8eb8949f2a5c618899b152e17a42ff8a7b1e262902505c59f002d1f4e2fa899a8c030f8c1d644d78fde3b1c3e9439b8e4a0e6a265c4d71332132c3008a4089af2a5c45287ea89972a5c92a85f7133109fe4cd827f073717cc520427f93361f842ef8a7a82af20545688a43151a2a5c41c8e4502ae1a8413f8e7725362e0444c800f1c3e1a1c0e8c2371016282a0abc8151072003c33e863903a2055c5c0839b07fb0f8c90b4157871e2a5c92a8a4102ae293a1cdc8390d0e443444183ad0cb23d846f3427f964220e43df8bd31c8a2f5441386a104fe07e41d0839b1702282c4e883fd0d0e005433e8e1f11f627cc31c8e5b17890ff65c088390d422b445218a8d07fa0f0a0abca9701d2055c94d88990f79074654b8899001e387c72281d110162e045058e25080a46745e2427f90721efc0078e1f17a6391459084cb17aa2a5c35081f909ae1a1c44c880b104627443768a1104fe26c420b8dd9276d135e5e988390d421efc0078e1f1c8a2c845ea8827152e4b9457f925509ae371c4d8880b13a225aa57fcb2110721a843df800f0cfa18e45688a43151a2e0471c921695ef00544058041005e2ace0db840493770e2c4dd484b8bb21754073884a94eb158c2d1403f89ee13e401f4a1998621fc24ddc0e91995266e5598bc48a271da43b081b4899729d42898b2109961efc1b186a1133626ec50c8a1b1a824b0a559c761179128662898a7b0996286253dcbab0ec22e9a265c4cb14eb144c4dd899b26ce2c84505836f0f7e22941aa86a124aa29045168a4fa3ae1d848ae4a4197321d845ca4a2d9fa6074461e4513933626ec9b38b27145a2d0c1aa836f0d421efc92a88a5173e144c7e9827b1afe30f2516c4cb27061efa222c443088a005a50dd263181128662f187be93af1edc94a499b93ae2c9c4cd8b8a93af2c844eb8b8106ea0d9c90b49d796421d845c2899b86ea0d9c4cd49bb93ae26644dd8b20941736b459c49d7964e2c244ddc36d06f2266e15f87be93332c0c3b08afe93070bcc03540a1913a1ec4050492b940e28146e088c313ea4eb440c87bf1c5d0fee1fd837d087633f46168905920a060400d4905a8de060409a43379a261e8419b48fda0860d1a46ec359060242ca456c89d0f5621cc43887550b1a0cfa44dc7a9107740d41b98dba906b1c4417a90090fe11fee336842710c51f162028c5716e51f066dc8cee880b10145b847998b1a3682202c4050e1a2da42ef8799019e2d92202c809080a1fec5794405880a2ddc5b6800f0f8a2d845b385ab16d61a4c5158ab914ea201c15f87c1046e2dd2202c00f16ce16ac5b68b6b0d26329c6bf86390ff62bcc40387e7057e2da43e08301120627e42028b7124aa2d823fdc5f716d11f163e28ca68f3317cc5b146c38d8630a20d5c79903551f9e5ba846b002a29ca15ac581056a236a3e7c7a30f9d1a2e2a8868b18811f3e21288608f8b49545b847c198ae2dcc5b48b470f823c943e290410cfe3d8495447c5a06e1f141a4881d0bae1a048ff47c581de47749658b708f83315c5b98b69168e177c5b292a90f7b0e3c13d80e91eae003c2ec8f610b22062c3424799802a4d8a3c9c97914520e142238d4d0f6e))) (q (q (ReplayFast.packedGroup 6 0x50641d89f510560f64016807f001244144218933062a3c243b08792815f27d4016807f0012441404f882b07b2210c2aa85c3052600a4620894d060622f40d788f912d601cc218841d14f21a8403b8007190101ce4fa882b07b2210c2e1894d07f241fc0d6860b00ed002603f802d10724ca40168009153a170c0148c41129a27d441583d9013e210c149855500e602bc1fc81ad0282073c3b7873f0b8600a44fa809f10560f64421855505263104467830305dd05064fa809f10560f6442185550b860a4c0148c4111a600b454e8303035e12b403b896a815f170c01489f5013e20ac1ec88430aaa0a4c6208855001201cc45e894901ee119c4998303085a3d7c0d7837b063e16f44b54073805a191c5e6400990aa170c0e1802d129a24cc4fa882b07b20c0c18a887f108621ac03986470c7a05047528761076a0d441a6841705ea1c7c5da80091eae3cfc2f6407393ea21fc04f882b07b2210c2aa85c3052600a4620894d060622f446988d711f22434493813b044206bc4b580730d4201dc00381ad07660ee4218811c80ef170c4fa809f052620ac1ec88430aaa310401488d7124e234c48688bd11f2253418181d51b1a517c057811d00ee05bc2df407390560ea4000807300062a240ea8c651b1a0bf2435cbcb10fe3dea42ac83b13ea20ac1ec802d10724c4442186410bfa2bf241dc9f5005a1a5c5e647939d4a20ac1818c410b8600a44fa83d91086027c2aa81af12d624cc647476190fe3d7a350c5c313ea027c149882b07b2210c2aa8029188212b435047458f5221aa2e1c07f005a170c41c93288b8724cc18183d9064627d441585c310851c7e1ac8b50895b27d441583d9108618f404f855518822534181871f095916fe81583f8895b06bc4b544298d262e9a209ca9d14a63072146c7ab0ead01fe016894d10560f6441c8303107633d49f18413051a01fc5e487ab0eae09541d98417252901fe49983d9060600b42098bcd00fe2c6c1b78c97038a3d5441d8a3f1512005442a8c4113ea20ac8bd88450ece1d8472a428d882601fc58d8933005a2f341b78c97038a3d542568bc5147e2a2400a883b10aa20e49f18cf51882254c4a689f510560f64181875f0ee61e1c4228e5d027218ec70888d31e621c7c1da90ab142225ac20b90cd0e8a496432c861880ff00b42098bcd095a2f1451f8a89002a20ec42a883927c633d443e8c41129a24cc4fa882b07b20c0c38e82f500fe105c225844708920fe483f90db051a045c08c83590ade3b1c64b875f0ee606b44228e5d1c2210a203fc839005a20ec9f18cf5095a104c5e28933179a005443e89f510560f6418183150b7e0c7c03f875f0992211203fc2f50e3a449c76387b9051a01fc63345bf90fa0d643c990da882727d41ec882b005a005441d88550c6621144458a53153a20e49f18cf510fa31044a6830308262fac3b385bf0ade275c20b83f920fe097408a8117212116fe850887519a62f8c43987b9240216fc5d7441393ea0f64415802d002a20ec42a8633108a1d7c445883927c633d443e841290ab2efc4458bb4907700544fa882b07b220e426488428ec32534708873f10751c7e3058f6d035a42aa256c015005a27d441583d9095a2efc5da888b275512b600a871f0d4a00b44fa882b07b220e43b0887d27c612b44458633108a1d7c0ab84138f5621cc4a687ab005a42847198412895b27d41ec882b095a20e4016876127c6005438f8933179a316458d82f5147e2a2443e86a51882253441583d906061d7c0ab876d0ed61eac51491270fe6436c394871120120d645e38759192e1a7412a81c910773cc41dc4761802a1c7c352802d188224cc4fa882b07b20c0c1d4809f1086413465481570aaa3bfc31e8a89147e1eac62c88d316361d845bf889d10751d86499882b07b20c0c1b587611af920ee51f8a890ebe24cc514912716a21bb41ac8c390ec3440c42a471f805a27d441583d910720ea496888431dfe2f2c6328bbc8b7f16c450841af852649740d744138e3e21c2016c5bf005a27d41ec876106b62f0c4d1887d17ea1c9c20988228ec316fc404894d13ea20ac1ec8839099221146fa875f02ae21f44c887ab10e6105c80c83f88e3f21cc20b818b07f21a0c12a858d0eb116fe01680150b7e0d6a128c0f304a100b64fa802d1fbe1a5e32088811be900b6016885913ea1c7c45289f510b21a5c38fc83925d24d7c6fa469786060f644998697001e27d43b086a5005a1c7c440883b1cee2c6a41dc9331a5e292238fc3d910720ea404f871f0ebe1ea441d87568ec31c3438a867111fe2c8a016c02d10b227d441c83150752340a34bc85913ea20ac1ec883909921d844228df511022a2451f85ab0d2e3f7a48fc70d01e11d8641c84c918c11a5e3b0876b0eda31044a6893310560f641818f2720961a5c3538f3128be3e0448f4c619aba37d2016c94d13ea220c630841d0ebe0fe412a8c93194e1a940ab89f507b200b44d18bb5170a003a653c9f5005a3f7a649c30312660f646b88670990f1c448934c65911632a2620c9f5188237d46328ae111162b32636c5f9158131964fa8c411bea316e56685f7111e266c5548abd24aa31362f98ac09883190456641af8d4e06ba61dc63d0f9930865698d951ead30661988bd7902207a25d9cccf107d2e661e987cc85ff394c17f8017087e) (ReplayFast.packedGroup 6 0x201c65b816b17f20fdc5b9817f1f0620dc2d583030282073c37980bb11f634220b5c775115902ee0e78141100e32dc0bf8f830b560fdc5b98303079e20c40b58baf11f624c418e80bb14dd05fe3268f64817732dc2d0880707ee2dcc18183cf0eea23fc1918b07017638547b7416b900e2dcc41881cf060616a447d89312415056e3949126812b228c04a41419146201c6b686930d2a2f8c5f580958e1e1dd4893814080db025403692de812b056c04a839f2179056e41e8094818b1394043885e80db01b404a8e77015f0d7415f4095900e01b40a5880b0e2a02547c985ba812b201c036845b0296202c15f880900521c5404a80e5015e16ec81a81f1018a010492080df02b6151c18080e511060f8c04e893d13ea24cc4b58e9d2206090a0adcb4d0bca2bc2062c4050d7a392c0628b8b16ba2c2413f8bb0818b0144016893d19ba29545a48a2712d22bc2057c09509ee13e4057814b00da05aa057c383002e052c403806d0e2a1ea481a8207066a02bc020867902464c7422e8c5102b6195a057c807066a137c3d4880b01ca13247a385d710160afc40391b1030a02e405d85311c962fa204ac14b00da0e0c38a83a3012a02bc371820702d6120c71e92570482039c2eb818502fe02e408580c504763b8c63991d483330afc4fa802d1baa1014020917a82d7201c40585ba815f201c40587a90b7502561d18715009213ac27780950f521b7c17d409580920e8c38a8383072a36bc76b880b100e202403686e3040e468476a8109033a14c44558ee31d6210443ab89971b6a437a036c7150f7601b407b80950ce1026601883130ead025644c855680db1c541c192d50f76298c1f9405390fa05ac43a887108f611543db8b6e80a32b3402885df158901465228ae1015e01445568a4515c201b41cc8ab1071a2ad418083a315520d440da8abd035e0f8c029877d12c901b65668c4d148a2b840cc800f15922b3431781d5036a2af40d780950132201c15f8ae507c620a472d806d13fa2ba44d0889915aa45d20eaca4515c2014455688230e4e2b720dac051155a29140da8ae0835f291457080af148a316c5704199948a2b840288aad035e066457281ef03a906be5668a4515c2014455681af03ab2af40dace7715b906be0d7819915ca20940288aad148a2b8404a814b10162ad4558842306a60f8c3208b0c833329140cc41af95d229145708051155a1c5456e8097913208aa049c86310ca1ff4367408385ea0e748d64071810601aa037ca631b2501b641280950132197c319899f1085015637b881880a32b347de80af00a22b72029c3e31e450146036806f00a601c4028805501263b841108097157a202415f880b036a073c37981af15824954554836d1846245c49990bd13ce0e2455a41af8be62b3204bc2bf03de01b4037805300e2014402a80931dc2088418a836707c63c8c4b28919101206d43798c228127025c04980af900e2b92049c0931c7602bc558805300e20154037805100da098c0d781d5157a0a2456e870d114a1fac3f092b285132b142ef8acc84571ec42ab41d587c60d9c0ea81ef911e2b320eaca5d1e4506be038806f00da015402888090a2506664038ae08127024c057c80b012f2914570409395ba07540d780af04421ea40cc822b01262b443b986c523923e4c4e98755182e06fc2ad8d9b23aa1fc454b82ff05e609da049c22b03322ac43d481af15ca02bc110903513a607c40df8217012607bc55e83e3012d07be0d78ae5015e40d40f88093122e310455c88c513d2028421d927115d207bc57080410712229467e822f9d6a241204bc8c512ce025c04a83671e4611b443e8883082e21cc574422b8332075455880af044201c4037806d00aa0144029822f045606d2117c7a90ee61b147c98c171b36377454b422b85360f3c0578097012a40d40f88dbb01260ef4462896704562ba45578cd3157a21f41b38476845702bc0d78ae5079e40d40f88093118a27a448b89f503de2b840208ac91346220456641ef86de21fc81d41998f522ac40d78ae5015e01c4037806d00aa01440298745036a07bc1158199012508ae1e78097012a245c4628c4112ce2ae43c78c47082e0fd455e836708d907be029805500da01bc0388051015e1d140da87a9156206bc57281ef03e2024c48b8c4115720f2c64287571d6204a43a64093839e025c049822704560d9c1b7836d0dfe2af45708aa924aa2b020f7c0af206907561108a21045e07bc15381d4845f0884510874515b907565c28adc835f3eec56e80af0442201c57086fd028221f44518abd06ea02bc04b8093103227a4462822f033307c481a41418f521dd43ab87550fde1fb41b982c30b06156417b8017196e01ac42b815518be226a057c0af028231b457041418e1a2b72057c70f15b901de014828880e701cc31e863b11ad01ce421883f07ce1dac46b402997ea2f449e5802910162d12014c35b0e4e0ba42308807053a116c73b8b8d17f62f4472d89f925e620245ee934f17422d540678198801301fc004802d062a20e4a0f4009815e088403f802d00122fe42e18029188225344fa882b07b220e418183a917a24ca4632809f10860a4c2aa88bd035e23e44b5807300ee001c0d68a50815f01fc0168839265201fc00489f51c462f42004c07f005a27d44158009220a050411084a1015d)) (q (ReplayFast.packedGroup 6 0x99c131426f81ce3302133c59f0b12405a131c5a5002e28c417687e30939090e23588152652487c40c89e1186628044f489b513c627d489280ab04831a1c14e89b8845b2bfc0959107002e167c8b54199802a30042e4812301ca006407b84d909e220440f28aff0331079623581e4840f06bc4078815002a4ca410392da8417031c0e38106840f01a46008393102a31c42d0820707e22bfc0958199220e145c2b394ce840f30043ed801508d6168440a8c71002a30042e4812301ca00641c980f7040e041c105851709b220440f2420b80ce27bc2ad85670c51081e2d0881518e200542e480f71022079426c851f01f617620f2c0510002487c40c89e313d227844da8a0118662a3c0ea830909ca2a4c21680ab216616040038f1a83ab2db45b58c2f162102ae0288001129a0c242728a93085a1cf475590b30b023c6c03d80ab0152249c4b58dd107760a1c7f541af901e205400a93291802048c072801925b631c40d781d509b213c40f280f91022487c40c89e913c226d45008a8f0bae20843e241e5833e3004276801705da13a427884d9102a31c40d781a1002a048c07280190726081c201806b066247dc0ed81e50f8a071c90f81091032143c4f489e10fe226d4500879509ca2a3a103cc0109e2136440a8c71035e068409180e50032168410386590bae03f4594855b0ace4e92103c01510221f1490f881913d227844da8a0115262a3a0eac015265231c40d781d50b42147c0f7c0fd0bb107560d083930806195c03581b50662076c2ec80fd13de071c779851c836b03e42ec41af833e06640d791070ba906be1f88019072610f47c483c504ca09cc13790e31832033408092a483330fc427484ed002e10f47c483c504de03320b5ca73108505065038a05118627d440c9485243904ae21e83c50586124a072c0e506c6048e2fa8b5081cb00649fa40d59856005a040c7d31d1500e6618924a80073d9c96140018002000a01bc717006b13c4425400180022a042ef8a888003000454887e114fa00d42fd8a64806b000454880d50fc229f44048a8d007200d401b827b101629c4536830101ca29a41aa808081cb1c5464840818dfe073c04040d5900e20245508001152200dc54c8899114a202c5528a7914da209406a8a8501ca29a40a5802f14e2048c316831081cb2024546800115221c3407286ff0f8229f2072c899154a229453c8809151a202c5368039006a08b40cc891681ab2094544887d10122a340008a91007200d401b86330cbe375406a89f913fa29c448c89a104f6052c532804b14d23b6411685990dfe372c53e400180060004363812b001e2a142d5816b02822a3437886f314fa29a48bc8ed71d7639d41cc8807057e29c40728a5515420c04831416b835e000a095c003035e04aa0aac87310e24d64531412b8006000401c80350b9e26c44db89a7123a0504546815502d629a40958fef045a0db453c87eb14c905ae0aa85cf136e250c001800102d6208c3938a9882d70d441c68a5482ab0afc00141419012000a03ac387088e3d5a01dc67f223900161c58d3e80030004001ca9d0bea2a22000ca99057e00145528809151a1a4c0008a8110fa201c4528aa114f22a2441285f7198a29943de8a708003000455281410006001644c8a9880070504544816b00062a3437886f314fa29a476b85f714c9000e40481408003050401d803902aa2a142d880370cd217444c789b512c226344a989f5105e01d400280030002283c54488071542220431986110c2606d474588430eda1dac09f8a5e836b055454285b1006e00ec33485d1131e26d45448807154200e44b0898d12a627d4507817e835f1a4c802416b82aa2a142d88039006e00ec2f18a9d02d617444c789b519fe40120bfc051105222043198e8b1086184430982950a9e04fc3b7416b8cb62a220aac20b0283178c54e412b95322a3434986ed0e4a1c9c53e8d7714d1048618592ea820729cc41b8bc08177369459b409584ea09b409581210a6e01aa027c775100e228c4078b4102d6013c5f181410d2602ec42b88ad17f2025436d855d0ace3e0c8f087550eb62f342d587950f5a154c32f810304ea261c1e3812b096613a4601410396e60c0c8db8103280102564518775100e203c5a0804f028202ec42b80950eaa1d6c2a9815518922bfc71a84a71d66175a0aac8a30eea201c4078b4102d6013c0a080bb012a1d542a9879517c622b45fc88570d263e0c8f086530b5601ac5e681550cbe040c5ad8301236e105c21683c716e5040e6eb9402812b013c4038be30eea228c4078b4102d6050405d88ad17f2215c31686930a4602547c191e10b56194c0358bcd02aa197c3088995120e240c71583011b662dca04ac8a30eea201c4078b41009e050405d88571892193c75f82670c360bcc00b817b15fe175c253404f91461dd404a87a90eaa013c42b855d02063b1462485a32059040e3ba87a90eaa228c02788570aba201c04a88350eae2e748ea86eb0bf606fc1658b07042e375c97e853d0b064e3c816923b1b75013e04a87a90eea1d5441a804f100e1d5c5ce88a3101e0fdc65b8409081636ec29b85330ab21fcc37582ed090e122c2fd84fb04ee005c5838ab701ce040a0b5c839243505064039364817732dc3ba88070b4220345ec809517c602ec59287291f8902563d480948177) (ReplayFast.packedGroup 6 0x14446841a980a2233a0ccc0511e8905ae0288c4482832dfc56c8b7a826f01440008a3716662c5c5bd8bb11c722d32095c05100022ce45a989d114862e0458e822317b5041e59d8b1f09a62f92081c51b107d03e607c8bd882031c845cc40f997c61a4c07c40fd964a2f645fb8beb0f7e2f8c6cc8a1681f303e45f140fb901e4f8a07ccb7317122c943968b5a81cb51345b940cb97f22dcc5f18bd916b61a4c78c407d8eba16342a1404582061f9a019c03307e2100c1e78c01101e04ac264812301ca00641c9881510220cb43e281990612032c3ed8045243e0434084807d091e11f4068801701f2376c99440f99032278c4f089f5186605ac19e8b2703f22f92065c7c506120f3c264881525a2032c27885d90baa1f0406886ed00fa206400b868513c2443c60387c7089230cc2468e8505ad032e40a92d10992487c40c89e313ea2f840b58bc117b616ac41b8f10808b0f3c07b85a10fb6487c03e8017008a0bb407e848f0bb2175c2888e4d0d0901f63e28815223243d499491e7028219643e68a9317f501162e48815002e06a408385d5265208b2019c12b101e30042e4812301ca00641c980f7102a00cc02283310196136427884e909da031c408807d020203ec2eb80f90352255434081368353005c3428107913a2a9a07cd21f00d2205496882f91032229c4f189e90d0226d407c407da43e1364033881500fa4b4440c89e313d226d407c819f01ce042a07cc0670036005c7c48eeb0f8a2f8418481a91bfe09c43ae855f283501f607c85d70216067c3428017113a0bb403e40f989b2172407b881501ce174c482801718563e2409b40cb87260114198803300d23004407812b0992039400c8815036a17542ec865901ce03ec065820b1022433c37680f90a3212d42b4855b020e1c3c0d78417043a499c0e08755059a38b4531932926fa24ac431410785f21cbc45388691dd2298a07cc59d0b42005ca18872e8197131c9518518808b00cc034801917ae070c0ef81bd037603e4197803300ce04ac4078c010b92048c0728019072603dc0cc801b01960f2c5318449086e1f1418481070ba6011492186ea808b2054968921f0e5e2064103894113d2124c02288c505b208c45914107902a10dc9688449020e327c2ec921f09b220644f189e9136a2f840d48dff0f86451c24882d683531ffc6c48e188333067c073810681f306f40ef803300ce04ac4078c010b92048c072801901ee20542ea913321ea309c26c801b002e0f2c09b84d91ac6035422480f910fa21ec70f8795181504de99481e481f3487c40a80d508924b4443d881903aa1f0c59f89e281ab227471980d4819706a400d83cb0d0a16342ca94bb0eba090a019c12b180200cc09b80cb01f206640cf868503de3bea0ccc0cb1802176407c80cb180204ac019813700320e4c07386851df6161c07d8517066207741c983310256019414f8299120a124c1e5846481f3032c2ea8c00819730040958033026e203c09180e500320e4c40a84d909e213a427680cb0332068403585d701f2071c0ed83308333205499485c9072603dc40881e50bae039c00b843d092e124c17688a681970e4c34285d3033e062c08384970926032c4c188a6826f0e4c0cc867f14c61a0422481e9034201ac1728495113a169410384e90ba62a0c09b821b0202148440884d484370cc40ed80b8840f176407e894083d3298c224867f00320e4c24b8493113a0b942d2806b0196041c19885d30a2e07764088a6103d1066600c83930baa44cc66a85d709da005c4088c2b089213542d2852101fa124c172909710f500ce0958c010246039400c8815033206840cf806b03ba00cc2ea821b09da0352019c1a100d61bb400c8393102a298c1728449092a21f444e886910322784619820705ca0e4c0d081b50bb20a64068890505ae30b40f88033067907760cf86ed0256203c60080e500320e4c40a932923ce20644f08a0103ba2fd4453821b0cb21a1443184ed082e06d414f849484371754103c4f1040d077640788152652067c0958c010b92048c0728019072603dc387871b05e6077424a821b0d0a005c2ea843d045b13640f2421b89da17540da82a712010776179871b0e1e039460086ed101e2054994881913c228044f489b513c604ac8f3819f024600641c980f70fbe12143eb81dd0baa1964342858d036a0a643ac8e4504360f14892421b86122a4c230896a836b06d419841dd8fae1c6c38785c909b213b40f2801703ba099410d82d68333203c6008393102a066427484ed0a22082c085810d01ce032c00b806b05ca076c249849d232e11243ef88a68333203c6008393102a066443e932925a217545538a6283331bb4095880f1802039400c881913c228042ea8393102a19640cc8a630892125c24981af10d20b9491e86eb040f20443974199a3ce06640d7841726a506be24b87e90925066640a8bf5114e12c4431412b901e205400a9329025631c496d412b872606bc10384031802203c40a801526520664137822d0416098c00b812b01ca00642ea865925b61f6c1768493082e0b54120806b01963062120c01508d6205499489851022487c40c89e313c227d450088630481098e33a85d4845b30044078815002a4ca40d782070806066413785c90246039400c839301ee007c0d48811006a135428b822d0486))))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc392887d09be1fac7eb4413857e0c5400780c5179e1d4c24e85ab10122f6c5f2869317e6458c22d8bfb267e104c48185f71e82281c5848bed10c64954286838f1729104e15f80c51e8e0c041b9c7bd16b90cfe7fe85c505fd08ce3fd8a4d03d108ae14981a8844b15cc21b41418b220d2c075c18b19d5037e2288ef6818b2fcc6bf808791321c34115405388d60314029808710b2104c781408780520054043865900a6031411988a501bd031632c80870aca3c0c029800f0082101440580bd80da06da05dc1531209021e0438f03054603ac44c844b1759027605e80c10725021e075814100a620e400a88ab005220940208405067e021c1128727001e202c05d802d127a281404e80c503e21e5481a9299005d0cfe0ce8225802a00a4020840500a6202c09d80ba833b052c00740eb8cb2067419f82331a523c0c2f4833f0466067432c8d291e0600a40a0805310720ea420e8225010e03ac184879513ee28144fa894d0e61089632c8d291e06014c40581b71896003a075c141033a196419f82331a5200a478180eb010e202c05d8353001e0ea4029903506e607c46dd8cdd170a24f43af919881bf089420282bf0606037a19fc33f0e72014c209c80915ed0cfe0ce86591e060cfc1128404867f19640ce8f03067e202c02983a92306037e41387391012169c06f917b02ae3914842433f9e66104443a419d979606745d6423397922eac0cec6630cb600a400a82a281d703ac119844901d60054151865b033a1c94501419d846603ae32c80eb17960674112c87510e211543db8412833b010478140eb8cb2067478180eb0e1a4c020cec4051f1e2f1c0a08bcb002a0f4c02986591a521c9438c8bc917263cb41d8822480a720e432c887d033a0cfc0a0847b09be223c6948053179210141e9845d0a161a6c5e48015176a1964405880910e245ec6d381570f2a183a22ec83909be169c23d433f9072067419f935f005222045d2845d24aa4b5a22ec19d067e120401444499e061c34007433f90fa19642248bad10ea21c43db833e8897196c5e5444990fa196443a819d0cb211242258017002a0a8c32d84ad08ba4cd45e544ad8bde19c43db8c6a833b30041dc410989e6343a07ac0491d7a04240ce80f4894f1ca42d08520890b087c7db8b2088c30704496417989de167c28f410b82f2060408542a3977a129c5da8485163220245db88071782202c59a84ad16fa223c1518e3b0cfa1b0a151c4851632202c59a84ad16fa0d9c4048bb7039e201c5e0849d11322ed43d58d2910e612c42028e511a8611442c38b4f05460c04575870d12622ee4619846089630d9c4478f72895b127444c88911e55129e4048485177a127458c8bb711321bb4379822b1771127618f8bb4891f054c047422f871233f421d822f24e1122e4408644863f20547c18f29091600a45e08881178218142648029169e121458c8809176e28ec15f8301039e0d5418f836116fa0fa45de848f17721a4c37985c10451123e45287e10e1a1fac6fc448b9e521ef42fb8afa890b122c57d84851dae123c5c844919402349a242cbb509162bec2428bb9091e2e4401b8f28891f17cc5da4485976a12142f98b90890b2ef444c802910122edc349848523ce229443e8bc1176a122c57d82bf1e522df43c68cc5169d12368f48860891717dc5da443f887e154a0f3ca2103cd121e43987990ea9121640a8f8288fb07744e74477811a022434141ff83ca24440ff446d856a06a2235c23317951196076912288c307e46219087082e1344014445d9722196c5c94457811a1edc6cf443783be3c52214c4510ada33e2119c2331759104e3418017278a21d2208c45713bd072e0e583e9187110265f58b3d06b22d5a203d21f1765100e0ab883e87f303a44ec920087e7227443c43ef81ca23ea1e1c7690ece06a21dccbcd175e4bbc32d8015177d0cd670b8334875f186430a82710c6a06d21cfcf07164a42c45ad43999a4206a21cac5890fa10a3e2148ba882930d4c147893f02910e4e0f781a8871b077c0d4412b94ee04aa083c10717a504869698cfa80e7502444f400180020482028c05100e50e0e028841286bb01443b7435b80a2287a1a2c00100a242fa192c05100020c9219ac051000214a215ac05100020ad2114c00104510cc6000805112b50cbe02880010d150cb6000805107850b26028800105910c7e00080511c710c7602880010ef50c46028800109750bfe000805106890bf6000805109b5008e028800100450bee000805120e90be600080510c3d0bbe02883ee83a701440e9426b80a209aa11bc051000208da0a4c00100a20522174c001080d0b96028909c85b300048e942d78002242a14fc00100a20eba14dc051000219ca14cc05100021e92147c05100020a3a149c00100a242d2144c0510002481a143c051242909fe00080511ab109c60008f6c84df00040288a1284cf00047ea426580023de2131c0510c7d090e00088ba848300040288d1e846300040288d86845b01440008f34844700040288f1a801b0004006421d800222d210dc05100023d2a105c00100a23d42103c001117107be00088b083d300040288c1a83cb000402888de83bf014400088da83bb000402888be83b7000402888d480f70004028807a83ab014445e41c180a2235a02cc05100b106d602888d2835f) (q (ReplayFast.packedGroup 6 0x116c320806d140e28144fa895315be100c42186110c26153c39c813f052a02bc2f98a33172e0704349895912063c6418083ec80db00a409688810cbe20e422d885f0f2a16ac320806d016e26544fc861122b22b7a05bc12d1072116c4c985ab0be62e5c349890306020afa036c5f30ca900be0968029001e0a8c32f85ab0132014c440883908b61904363880b22e200bc4fc89f3140224bc308852300da055c89e8ea91526063c4318a4d04fe15ec3a081e51206346418e406d914a1c3403687a91f2640d43aa87771e72176c10b8c89156500be452870d11022b7c201875f00da1ea481a87ed1bca402410b81bf0eb1003e405812d00522204520802f025a00a44408041080a02f40074099825a00a4440805301320c7c0208405001e202c05e8af68133026401485f3169635145bc40af94860d7204cc83908b619040148881140a27d442185f316f20f8c15f4053815e014c04c40af80a604b499a899a80a720240968053015e02dc067918081af280449790ac819f04b402980af016e461c0968053015e02dc405812d00a602bc4cd8029001e0a8c2d5883908b6033c23390bd057e0d447f1869311021904180896b210a17dc3b68aed039e08a2067c237202502de4cd8029001e0a8c32f85ab110220e422d864124aa202c083812b081e033c3d187a1016e009c5178a270ad6288a05bc6931102190432f840f0b56035c43180b701ea268c4fc890306022c3c5a486f3064903d634983e307d22d24589830106aa073c4b5822881af197c2d588810c8228144fa895315be268c2458613052a0f3c087813f078e3e240d7846302ca07a2067c65f11020eb442f83cf140a254c309810f078e3e245558462815f1c4c06780af01e24b52057d3350fc20266029812d005220e4320880b0bbe04da029c12d0052220441c845b0c821cac40482bf062a014c02082a30b56026405780d703260e8c0248ed700da22ac6f5840302f227cc00b8a01125e042c6d790ad20c2296429880f50829035e0578099025a00a402980410546197c4048e7700da04b444086411072035a057c099025a02bc73b9488815f0264096802900a60104151865f057e0c54404872b110220e422d864103260e8c02480af26ae100a057c5ab015e007c2708275219e281427f89db079102be9819205062600c40904099825a00a402980410546197c2d582bf062a2024440883908b619041278099140e28144fa89530bee396c56f8403134618443af83cf0a4644840578e7717062d245c086931f4102be3958b05170e0e8c024823525a6087a04cc24f025a00a402980410546197c15f8809110220e422d823f09c202bc41c802908b6220432f823f10be1e5418a872b1cee08dc1d1804901324c0a11bc23722f908fe3738e77047d093e39587c080a70afc0968029110220e422d8405005a2814029824f0cbe0c7c3f0800e849f00a41278e77153d093ea1d802880a704b415f8029005a281444080531526177c5a642378c8237543858fd0832720e422d8029025a19046728e5b0bee3f444f9849115f104b65e5824f025a1c9482b8809057e1f045e2800f178e1a4c15185ab046e2bf40c98b510602293c47d83e312622dfc4f388a51d7631720c9c80b049e04b439287c1001e0a8c2d5823718ce2bf48bd8809178a0afc82b8a3f04f600a4164887d114a2dfc1f183691baa23dc4fc89ff060a0c1c4c58935118e171c35c83df097a073c13781ef03250b26127812d04f61c943e0800f22f62f1c4048bc5057e415c51f883922f2208c58d83890de62dfc26f832484f7226488c92cb1b5108de39287c1178e20245e282bf24aa2dfc11b8b51071e1ef444c8822846f0f8c3499057147e08dc1458bd11636226494d412d849e1c9482b86e504f62f1c0968bd11132202415f8bc50d264ab492a8ed710462dfc58d838f07c60a2c5a8412d84f6003c8bd8053049e20e415f92d524aa04b45bf934b0f2a1802096c27b178e20245e28693057e21645d2800f22f60a8c3728053049e415c51f883924aa2dfc9a5919b07c643246ea84e7075a101420b8427084a27e45a8812d0f421a64481838f1dee07941838349271e127c103427b80a62e941278725107209ec151917b25b2202c92a8b3716fe0f8c04b802909be43241d6841708461e545a8838f184a296a13dc053049e20e400a80410052202c2028b37005a281499a8b7f09be3a5a127c24f25660e845e588a504f61b74007427b84f6093c5e588a510120ec45e292b31726415c15185ab090630f43f58e77057e2d443868b1b07360c045e3932d039e11a434985051fc909ee13d824f17262394206427b89062f24959824f10122f145e588a5101639dc3f58b37163628b43868b5111222f1c95e8028849f4acc4058b37179609ec23c8899010e4a6c1278575080a1784016893c84f720e401484df090609ec3de8b5084f7202c59b8b7f20ae28fc211830106a6331416489990d4e3f7a062c807082609ec1b99163018a1964613930488270dcc8b187e1278d09ee5e78f4d086e2c2420980c517f64d2c5c58bf306e6202c5a1916308b620247ca827b1516355c5ae44378bee2f3a209cbf306e6458c92a8b090fc236c21b9cf4f001e03145e78753093a16ac4048bdb17ca1a4c5f98bfb057e10dc2098e77171617dc2738373161110de8b18bcf018a) (ReplayFast.packedGroup 6 0x5cc03d40a3801e01dc104882917ee3ac402291e723ca1ce4593835d17160d7c20f84210146398c215857f08f9028e03b804523ce105c104882903e20e247a74063801e01dc104882917ee2f943778b5d1d6204e43af801314ae01148f387fd0ff24f44593835306ba2e2c1af879101be278c4f089ed03fa07ec4d38c33118e1acc358833b00c603441c7845308aa005c2b780a31762036c06c8310814704e452b923f01460bea1c7c077008a479c1b98389815e21ec3f2858f14c50dce007820910523cda1aec89d08820fd417a866e81bf1ff406f4353801e01dc104882916ba2fdc02291e70ffa07c45578b8b01bf0d7c61b87908027003c03b820910522fdc02291e70ffa1fe413a80df19122afc77b8b5d0ebe157c20b844117160d7c1a98caf079e311c88f8b4306860d745ed8013139626045f286ef0f2230e44f081c3186634dc428435d80ee01141048829077e2afa1a9c077041220a402291e701be2d7477b8c89003e09d42a18abf077e003c03b91e7008a11045ea8343041220a45fb8b8b06be105c3af87fd0ff22f6c00983530fbe1d345f286ef0f22278c4f089a718661acc19c81c310a50d4e0078077041220a45fb91e71c6630021a1c00f27c5061e4c292e68173062c0c3862b0b9602e203bc0150662209403b4331801e4e0c5fb432d84e6113460a428f801e294c5b98beb02320454164427f851e09fa023c447008e21d4196834705a6298a03cc07902390cb6438887714c50c9600a8208863f0ebc3188614863b030c4ee41bd837a249216dc27321f61d3416d4311862207a20b0c161082902ee0df80bb1d1d08ce7458841166e0f8c5bf40c59bbe08ca007c00f01890c4e0c8842708e10b362028b72805300a45fc42c98a5614941c942bf987e31fc00b422384421bdc1d392fb1b2d02ae67083090156001c11142af98121044074867f1a790a8e276801685330c1c103428fa222298a13fc897222233c466b427b99aa071a137c0d518010826151820884a310cc8a740d5913a035463e8a6281ab227488980d480430084531424fa0b63d4c1398a628037054c00d423f9d560a6211bc157229508d64f688c713c230cc4f1894d08320c241e98e571df20ecc0f884fc82d72e8c05dc0bb0799034e1c38a5a812b1cf485780d302d501c63aa827304da025400b853320d201c2117c43d0e6908a66a08a1a84371a4c19b832e84132efc2fa8bb4833b02ec1e2419394c630020bcd0d918ee104207dc4510f6e364c152818501f505be25e86a9000223ea0afc6a30439052e03d8438820f18ec083413d9ba63532096c833025904de04390a110fa2fc47198c02825b240c10d412b9f0a2b3a043c737049221f404380af180503ee6799157069d021e39b824927c621f409b8bfd010e2fac09e80fb0d362f8a043c775010d03ee39b812d01f62e245b98b4107a22d6c20c80e5002a2efc41b85ab22362f345298beb120604aa09ecbcd19721a048728e28826f1cdc12493e3179a436487b8a630ee104b639b824910fa25e46018e331b5104ae2d5868d0435049e2788ca2824316ac42e410ba722049a083c829132a27e442640f583fa107c19c40f186ea1bdc0fc8819186a456a067cbc70c06527c2ff8b010f1a2e5a05ec24518c502de29286370c21029e1ce8eca8133201c7f688590bea07b204bc4930fca125a036c4230659014e3fd8ddf03bd012e424815e803b00740e3400f9016003a016c88f1235003e4048053057e01b4025802d001e005415185ab025a190404c80a7012d02be72884ca814f15d472540999132005415188291c8a239469487ab0cb2298c535815510e60b34a3e875f0eba2114291900a812f003c00a82a3105216ac0968641120627e42ba840507b2211444c875f02ae021e3d5815480db4b5409680f100da021c5bd9255140501b6404802d0096003c00a82a3105216ac096864100da021e2ef812c80db2d34599828f060241cc72d404b810e012c036800e810f012c38692de80db025c96f404b801e012c3f080871391012e025800f01e22264669404b801e247c12885a701e101068948a62805b00b402092de808f21d478f8dd28083003c44c802d09061c94411838f25a900b6016800f0082011c2ea874f113245d4959404780da003c02080ef0cfe298c2e9841125960d1c1049007009621dc40d804680db003c020881d103e3abc1a188750cfe298c2e992cb008f0abc95940418bae19fc34084111a2a47fa016c00f071e03a47b08f57069619fc22c400f80a6003c0968029110220e422d864110160afc016840500820a8c32f806d013200be32f85ab1102190441c8dd507c627e44f983ad131628044978863149a1fec3088613215a105c2bd810f0dd2077c0f4906112de23d44b6806b005e04e42e3811b0be6128c2a68307008e3f6429740999c361ef4672406d880a010415185ab0666119c452822f079e268c1d689f3140224bc4318a4d0c22184c0b7857b066100b615f800f025a00a44408641107200b434b8a0513e601b449782bf06062024405845b005206dc84a88fb0296067472282a30e72197c308861304fe2934254811915861a4c34f81e51486081a036c80b0b5606dc0ce831e80a7266c096400f9012003a017c0a7027a046a007c053025a026400782a3005e44f409680290cbe16ac23388811072))) (q (ReplayFast.packedGroup 6 0x36ec96184ed08220d3a081c00f08ce4f8c009813313c627d40819382826717d45e28b511a362f1a07dd14b1d162da2067c7ab002a033c61f80af0fbe03f407d800f0cfe43d42ea85d70be236dc2798c89038d03ee3d582be819f300406c800f00c62f643d5801501f6033c3498be3187e02bc3ef80fd85b634ec00b40fb802a16ac10440cf801e028c5fb801504121d7c044846727c62f3474589f3125e3bfc3bb8eb100261eac84280d9015e1f8c0678b5b06022d0488f80f310f6337c07d87510b2e13b471440fb8796043c8d1861681e7298c4368e9a819f3d4c127848f14c502260078089171202ee06a80d881471dd444a87ab18ea0554243408984de2872040c5ff16f101f64468b9880c701f4600807d0f561dcc3aa806301be02049614065987e2afc139801714c6019203ec00f280a003c3d587730eaa018c03e8c0301031c6c00a80d5010215642c191d5095e40f43628811144102063f882c3052e0bdc024851f0a4213b4257407d801e4d92037c00f002a08245d785b10772004c5fb8eff0c21019629e858b038e1772031c7730519010600787ab14522e24031933d1b5603a42ec8f6114c6010443683f917c636dc6048b25288a2d043af87731cda2f62031c7ab002a036407485d909da13a4208887b069e298c165807c808b003ca02401b8036011443e8df3026602240374045801e0194409800f002a114400d806301e602ec571835100ca01149b3837f0e0e2fcc5f880130145018e007801500361144046816b05960224032804526ce22bc4d98080808b003c00d806508a2005402280630992033c04687b902d63d4c165847715c603a407d9404819f114400a80f301762b8c1c0832919f210a40c08a631b92005a031c00f00ca204a022c451002a1ec47a98189008211dc34180f3017652ea00dc451069e006c10a8063008a033c3d881931ea5033e007801b08a20d3c0318045041a0d241a88065002a004c9b3870717e6028e6b58bb281030fec9764063801e114443e8cd325a101160078451069e006c03287bf17ee085422f8a59021e004c5f8800f002a08243d88bcd1dfe3d4c745865914c627cc5d7892f13a9006e007845106920d441a781f100ca0054104801300c606fc7478205079a006c1e78329011606147a981330f2a011443e808117b23bfc5928b41039e03f2031c00f026a0194722845106920d441a781f10026296410c8d2b019e0dfc4d693670d82028c602879500c6052c4df89f927120f3c78e937320b610ac12a874917bd052e00788c327dd04d6007806508a20d241a782cb078a0ca440940fb86a2004c1bf8c8d13c627d42018f5a811302240468451002a37cc8ff82cf02d501be0c4806e81e729640a8819c819f1144032834906fe34ac1a78205026a08e48a080cf19e6298c07d80f30d0504d68358ead26a1033e0078d2b27c611441a4838b06fe0d3c106835100ca0ea419980150412004c7a987950f6e005c0b2804502ae08cc4fc88c3019e3c7409a40cf903229fc37780ce808b2f6c0228be4826b003c9f18015041221640098bf717d62f643df8be317122f3477f8b07108237ec0cb89fb161a270415c81310295028605082a10fe102067228c8d243e278c4f489f5136a1b4c5f28081178d03ce2c387f080cb003c0a9905b08a203cc1a782cb1d1e0d2403282c107163262032c15320b61144079834f1d1e0b2c13c806500d206f47568cf9069200540a786c1048e04d400b91411a5608f436280a3072a133a0a7c00f02a61144079834f20b60b2c0a78017208a300a0a7c15319f2053c96f415388a203cc1a78153037e0b2c1e08a5882a7054c22883cd01e60d241a781d715ae08341c58d2b0d82028c00b85950b26177496a41d7801e03cc0a9934708a20f341a78015029e006c0eb808d208a08620a7c6c1029e30fa0ebc00f08a20d248ff8489115d054e22883cd01e6092c18881d701e6092c0a9878708a20d241a78015011a022463782d3058a085409a81e7064e1c6c9fd43278fe21b142b085a30a0e17620f3c32703cd0c46228834f06220b0416984771ea50c460078451079a005400f845f0036022c0c284ff189d0b0610c87b11abe1c147a9859119e64832125c00f08a20d2456b838b0bd6075e53185d682a3296413c8065120903ce06c80e901bf003c64c40db801e2fc206cc00f180501de00a820900261324817406388a20d3c845900680370f1400d83cc8027004c716801525e9004e03b91e700261eac1254045801e1e545fb85cd06920d3c43e835103ad004e007807723ce011406c8013041220a46298a631e6d004e03b806300260114038c0710ead036603b91e710f601dc0318755008a1d5c13991e708aa005c2c585d506e5018e03b820910520efc031824a8147003c457887280c701dc02291e700c6003c55793e280c7003c3bc87771d6201dc10488290ebe004c5fb804523ce1fe4031833308a23d4c43987df014603641968fa3180103660078bf71396447c67c905b049e05441398c1904320e0421440a3801e01dc8f380451ea60ccc104882917ee1fe48de90f301e6272c71b911f12a9018e0078077041220a45fb804500c621bc2ff93811e262e7a031c00f00ee08244148b5d17b62fdc8f287390ffa2f9403180a304420d8c0fc8c8d1cc610ac4f0857f05821e9c61989cd067a) (q (ReplayFast.packedGroup 6 0x2b60078b5a8147003c454409b801e204a044c00f17ed01de00788ae80df003c5ce4069801e2eba032c00f1681018e0078b0680b7003c5f14057801e2f62028c00f0e65012e0078c0480832db47318b6a807b09341ce804c805f37342218cc3036d00b60078467002a4ca40098bcd17ee00a432080d9193217cc5ce8f9517c600bc5b98c9d233610741e9802d0b021e8c32c868f0cce27e44f989ff03be3d8449f894b118e24a40728acf08e646e41d9402f801e03645e685f3173a3e545f1801519322fdc320802908ce4ca4009803d041216ac32f8041005e28144fa89531086184c1e7810f078e25547c4868508c61644608402f801e2f34104865f0752119c6a2886316b6105c604802f168101060078029008235147df4041801e00a432f85ab0752190452984670e72281c50289f512a6210c8af817f0c260f3c1f2848b0d26043c1e381a912063e2447980ad1ec2046c0b28462807b003c5e68bf70c8200540149329002600f478e884313e628040258f610082484c6df404b8cb2441c86884e110c609cc06683b6807b091401e90d1019a031c53d403d848a010405e85531d1200f2020c05100ae318c02580411595015e55f8ee504ea1f6409483cb00b61b32020cc6300963a240b0804080a302f41228e89009618ac29c89c7223e0102025c129030e0332020ccd91f1232f405c8016807b026c097803d017100560078c030f56010407d80cf00de012c04480a300c6014400a8c69021101460078c3f08ce4f8c66f801710f6314c32c810f00ee040c4ca40158f560224233804101f601440348057002a028c328867f10f630fc55f87570eaa01c41de853300ca01ac0d380c902c5014600787ab008203ec06780af00de01a4110804b0146022423393e300c6004c00a8209171e03f402889e3103203d43778a3501e629fa07ac04b00de03ec0208bc71a9217fc5cb80f3a58a2d92028c00f08ce2e3c00a820913ea03cc0288bc71a4a2cea079cb2b1a4a2d42028c467002a08244fa82331266216439c80f3108618cc31e863b14ee28fc59b876d22060c0402881b5139a03d2079c9f5134e119c00a820910b21ce41e783e326e60f9c1f28a231d861dac3778051036a273407a830b000203cc0e9887b0972337c88c8b3081eb1bbc40c89e1186627a44da896b01ea09c40fd8e831cc615fc3d340fd801e119c5c793e300262f6c5f28b5d16861bbc3498301103239544f140fb801e018c0518089009601a403780fd0442119c9f18013002a0824092813313c627844f689a713ea30cc46381350dde339c0a780fb02961db45b48d1116a201441e9830906be24b423780f505bd053e00780630146022423393e3009601a403780fd002a0824092813313c627d409a869300262dd45ae83091ca9052e00780630146022423393e3009601a403780fd002a082409989e313ea18cc0168c56826b003c9f18bc717ca18cc4744125801e119c9f18bdb16d629dc48d89f90207230c09940fd88ce03e60078c990f1a4b0a067c0690f563d4c1968a6280df003c00a80a300c62f645e6806900960224104806f1c52003c5fb8eff0026003c5e68b73005a27cc5f1869308ce16ac1f7878d193101be00787ab00de196443d80cf19bd01be00787ab0146004c044846727c601045fb80151dfe02bc037887b19be003c067cbcd0be643d45ce406f802a082453180f304e6314c1e78759021e210c2918adb0c2901a63d5806900de427c00787ab00de21ec32c806900960224051801300c6005410480cf01f203f4604810315fa2f345e78b6906ee487c03e410380de005410487ab00c6028c044804b00d221ec32c80cf01f203f460480450026487c3019391161201f457940fd801e119c00980fd16822d0c596921f1e1201f207ec00f08ce4f8c07e8e3113f224d4461810117b22a1c5b94101a43e4e8a07ec00f17ee2dd45ed8939164d03e605180150991033e00782ad08ce4f8c0098e5f019e3bfc3198c0d191a2da411a8b50819f033c0078bcd16e62c945678d6f0059033e233921f02023034646840727fa28ac5b48b6b16da2c445a387cd13d61db43b5850103f20f9c4d081af1cc610ac2bf829e80df01a4020935880d31eac531887b00d201bc8df80168143003c07c406f801e012c020808908ce018c3d584ed0b16161439987590fe20a5c22b406994c61752025c0410f5600540348abf21f6012c61f8a6324ae03f47a98c1f1b9d012e00780410f5601a455f807121f6049429180a30112119c9f18013002a02840258fff0e22373c10b8cf9079e30045fb8eff00de2b6c42140a1808201a487d87ab024a005461289150e1e3b7c66f84af23aa31cc2ac80a10476129a025c04b0dc101a60078041024a1eac3ab8015019e36ec16581bf00d247547c98edf0e22085c081933c80ff27d400a820928fa31945b4807f166d040e53190a510f5033e0078915249901060448467002a1de40678041063a1f7c3a690351b763212020c00f020617ac00780150412018c05180890ebe033c08181351802010209ac00f08ce4f8c600800f00262fdc5ec8be31dfe2ebc07286930b624212081c00f019e1de43bb875f0146022423393e300c6004c3d580150412037c0818bf717b22f8c07d869313e604d42d583ee826b003c067804180822dca081c015020603a42ec91d50eba) (ReplayFast.packedGroup 6 0x1a940c080db00ea0ddc0be800706e501e618982fb002d001e0038029037201e406c879f0f3a1e5441687650ec61a543af81f502220a240d581f3019e073c65689a504450a2634a8d8e8223031c2d785ad022224dc49889ab1402252c11c83bb10fa021c1448c87040e033c0e482239e260b1a088c6a50192031c0d581f3019e073c7898f8100de06240d486ff0bee099435a8063134a0e1c0748d3111b101e60dc8007005220b43b287630d2a031c06c81f504460bf42d785ad0222219c0e48a07140a24d44a689bd1f020eec02c81d512fe23e403c8d8285fb00a44168695236d0b1e7bb806e84471a5406480c70669083e0b682018bee018a0dcc007005206e406c81f5883a02f420b8f5901bd06e612f873b000e00a441687650ec61a5408841ab8192021c05e88b7147a018c4dd80ce82db3d9c1bf41658182262c49a85c70d5e3e02088c0c7236e219c2d48265140e01a40d489351f02073c06789bb01bd001e3638029105a1d943b18695018e1d7c056842d101e0194003816504ba1cec8db88670b5e16a41338265140e2814476890f035224d449f894d07ae3ea46e8820f06aa044410080dd068105960038065015a10b44168695018e03840b288670f2a1e743cf81f3019e074c0e7816d07ae32947c0416d835e06a40f48265120620144a7894302da0eea0b2ca07140a3ec44a68a2503de0ecc1eb81a881c302b421683a9010e02f41118a9e800f0194056842d075220b434a80c7000e097c0e481ab0b5605940dc81f3010e02f454f83d101c2281a0f9c8a3190d06e605680cf03a607cc0dc8f0082cb1e54618886702ca281c5028935129a3e041cc83ba835710b44028f19236e238443e80870f2a07cc64380ce82fb02e4352818101b601d41bb802900b608140be880f015a20b434a86d1140a28944a68a071f62370449a842d236e28343b28763018e019495e80cf0356099401381a907ae3e046e8820f07661ab4088806304ba01cc68081f105fa01bc04182c683571a5412f81c903f623820bec6a50302031c05c80c90d2a1d9403a802901b60ddc102833500b620b44078065035607d44028d7511ce46dc65d89a5136a105c06c817d00ce033c37981cf1ffa227c7c081f104ea4a2c190836d00c507d62338333018e032434a8765066a20b43b185a900d205f41338265128e06a40fa80cf00ce219c50389351f5217dc1bd41f5839e3e0449b89ab0b6e3ff20bec69504be07240be80cf0de607d47be88e1136d05f612f88a3105a0bd40338867140e2814471894d137a07c43a5852302f9019e1c282f51146105c35f849b00ce480c1a480ef034505f61c283bb0766043c1e78209047605f20d5c0650172032401483a9105a021c05e81ab036e107450388b702ee018c1c1c78d06ff17cc0374335905a16ac3178903236e26542178431066a18421bbc30306e7203c032437181d20dae2ef806886c724241dd42c780ca02b40eb9160832331e43788069113e07c411d4127832a06441c640a180ca054407d90f3019d01d605c832510661a940c080db112a03243af85ab01b2037c2f9817901aa02bc719806f00ea21c44398bbb14c633ac16381270fde1ca40504075912a38cc3dc8a632101008603a83f306fa2274010435d93c627d4127c639058505e644a824f02f10d4e2d5907313450d361818d908427084c47e42d195a60b446044071957e01c204ec8330139082631482088677189c10440cd819a0822196c53b04110ca63278208864f1874104412982520822097c12f04110c763268208862719e410443118a7e082217dc67504110bde2a0820885c714e410442df911e0f8c165c8390026210a10cccfd24e212242208d2b069e0f340df82cb043227c487c801a8293108c0a4402b905232aa011c02b004506ae0d582e28083010416640c5905e0312029c82f00a504f6223813c85b70e1c71342c5910e0e42161c47b28f1046e08d92cc81f303e406c407d905601f205bc889062502762d580b6804f009c04e42c18702308215fc82f0ff50a864448b62852f221c3e7428d8e522c0a0f0c71703c109d601582fa84e7110c45040d3888a034a098c8330261078e39181e284e31ec48e4426f8dea032212bd31500dd091e9a68028848b0d340674081848a0dac5bf8247010103ae90180eb0475093e4bc8a62849b188c104424b8c4a0822123c24506d60dc457a81d7048e3c22124c62b0411091e3c68c00848b2cdc597837715de3c240eb854b0f1a3e6211ecb4301120dac5c5423b81d20e2c1a542399062218a0b3c1b102cd08d6074928484671fc43f682ed0145088e1e88f90841b0d1c1be8385036d003e0078222840b003c7f64137801e04da043c00f010d04ae007812a83cf003c20441d7801e2e3a0e9c00f073d071e0078706837b003c1dc41b5801e0fba0d3c00f07f1039600780e4833b003c1c140cb801e032a0cbc00f204d064e0078c4e8313003c33b4187801e09220c0c00f0f7d05de007817682d7003c8144163801e42820b0c00f242505560078f1c82a7003c39b4151801e303a0a7c00f2651052e00793a0826b003ca0f4133801e4e4a092c00f27a5046e00793e08213003c9884103801e4b4207ec00f1af503ee007825681eb003c6b640f3801e0e9a067c00f164903260078bcc818f003c52940bd801e2e2205cc00f17d5)))) (q (q (ReplayFast.packedGroup 6 0x33c02d81f908ce02e441680c9018e1be405b921b242e19042fb811101820fac47b41118ece1da441683c304d607040ef88cd125a1994561802505c23d0450382311232089a07fc0cf00b602b40fc8205017220b46e280b79022074a05ac00700ae203442c800700ae204409a4073800e204402b400b8016037a011c3290169002e011800700ae03fc00580c901b22a5405e80b700e6022207fc00700ae036406485f300de1c24011808700520814408921b242e19040aa8301075a02fc05640d184f6175a05fc65900a102de41c88031002467403ac301059a006c056407382f2036a011c00700460b3418192168047001c00580df20f60362005c0ad0602485a003c0c90d4a060406d8007059a002c01188a3101e0fdc0328301015a019c1c3820080cf10ec1e2922b1546125474782108047002c00380b900ea00a441686a501b606043b287630d2a03240638087017a008c0688301060a0c1c0568073140e28145068dc1137a231c07f831906360c5c06080bf004e02dc2378471038206a413a80630526249c82e8c8b0dda177c3a580690a56149c2528067024e016c158896081ff02f406480c701b2037c2f9806f001a1e3402d82ff019d01ce18a80bd105a031c8708e1d05423384431811100e6016c3cf81270cbe06a447a8263022603041f0811f029a258a068c6a506e60602039c82d1c3a1e7c03940b5863a01aa039c2a119c207a2028cf6101b1008e01480b902c2037c1b980bd084e109420b8087100620b406480c7060a0c1c06c85f301d2480c7ab834f019e0d440f881cf00e61e74332885f140e28144c58935137a014432180c10046171a039c1cf01ee077c0ce88cb097a00940b6846900b501460e081a9124e07bc13085271825002e3528181000e0b3405c8075005220b406d86950ebe052c02d820502ca002c2d4806900a2105c018816101be03a49018c091eae0d3c067806506a207c437981cf07fe227a018c8a3101e0fdc087909b078e0ca418e8031025e0c9c035847f26160bcc00b80cd092a126427981a301fe1772028c00b0b5201a43af80b90d2a1a940c080750052001c166814b00b608140b280db00a202b403988a307ee043c83d89f108760ca418e8e791d3101ce02880ad001616b42d780b90d2a1a940c080750052001c166814b00b608140b2882d0eca031c04390e1140e28146e089bd00e6033c3798f7d113e3404103892312fa0adc60985771b0501ce00585a900d201d4014814b040a016c06f878d032201ba028c00b00ea00a40a5820500b6001c16680b9105a1a9406d81810eca1d8c064875f066601443328867140e281449f8dc1137a034403983390dda1bcc06780b5101e075a068c029019219942d685af040a016c16680b9105a031c0fc81fb019e099410381a91246190c15b8c130aee15c46ce86ed016a021c05e819519d902d645182f50d76135a028c5a900d216b42d78695059a059441687650192031c028866710ce28144de80d103f6081c05a40d1905a03243338867140e370449f834112c203446594051866616a4034875f0d2a059441680c7050e01444db89b5128628241a0833921c2219c0688351010e203c32c83f7021e074c194831d1a8e01ac2ee822f0b0a164c3c540518b5216b441687630d2a25846cb86f10d5a138c4b9897712da099c0ee852d04b6304c47089c2801701d4014814b040a016c3528181000e0b3405c882d01b61d9434a80c90ebe240c503817d044600a406480b9059a016c102817d0cca199c33181bd0cb21a5441686a512d626c448189bf02ca105c02880bd084610940f481e5124225d40d582610362002c4b08d970de2138a0d5c1e912da20b434a8c131b06002c2528d9d12c21bcc0ff4051817200a402d820502ca228c40783f7021e426c1e38329063a00c4035847f05e609a426b9453019a3354028417d8d2a059441680c9236e3d0420b887d010e203c1fb810f00ca0f1c194831d0bee01ac03182f3092a514c1c380cf257a02b20b2c82d0192197c2d5862f236e3d044818417010e26541fb8957205d052e06c800d01b504766f5844d042a03cc1a34113817a019441680c710c2338408887950f3e049c0d480a1241d044641682a105262182087c8a31389019e7b080790f6a46f202cc8a307ee07cc91c88570f6629d2006c0c901be17cc3ed806e800f1a9405c8075005220b406d81810eca1d8c34a80c9018e1d7c1bb80070cb206f432f86670cca203c03280670222043c49a8113029607a412e89030d2a16bc2d6800d00b207544bf88f91b0604741b189c2801b16b42d7869507ae3e041d981c912a200344e0897f1b05052e49a8263035e05947c081c904cd044e49a882d0d2a1e7c4818fb10b5e05f2087c065017220b4063894f137e043c1d981b907ae08aa087c065075202e4063825d04be07a40d783d70296043c089833b0492067418e849f23961512088c42d03ea02b2033c065037a032401486650cce196405c869500b6081408888a30356281c111842d10b602b403381b684471a3487041b987761d2c0878523049106ae05c869500520814088805b105a24d46e089031f6216bc0be82ad03ee033c17a84d70dda3884680417d818e07a40ce81af03923e02088c82d010e02f4702841d07a2281c50289031f6225342d783b304ba097c0ce40078172) (q (ReplayFast.packedGroup 6 0x5362e486590f3a1e7c14d8175029900fe2fe881915fa1bb401f414d93c230cc2848f6101bd04d618e814c81c7038c09a8329080204a419d8f8900f106c69408b92835f4b6c06d41ab82c238720d3c16501f22c6a0d0c0372585067e4998e1312d5003e074800e80ab0dd402a419d8f9206a20cac887140230cc15f823e8323073c19f418d88ea257c238418b818e269c499904b0642090c5b3819c8307005c097833a826b1e0409a4181860a0a6208bc837022e106a0becbc50df62e4a0b8cb7f1a462d420b6c2e3023208220b2cbc917a22dfc0f682c516a1058e33081e8824b1ce4002819d02ba097c09289b082bb031c0f2819d033225d47be86d90df2138a092c9bd0c0d047e188824c821303d43ab41058c722e6a005c00b01b1028e0cf82f50fee24ec52585630316060c125400b820a0324082800b06fd027e17b8754811710cc3d181fd0919002e0e981d702120bd40828065013e002c092835101161ca4093808302b6039c0598f3f0fe23edc101926f10fa2274451811f0b42091c044801d240a1d5c10280a302b300248dd401d8e52078c03581a10039039e0cf80e6826b04d43aa408b83c2022c08f41378eaa1f6409ac2e300d50466097855300e10436093815a813f002c0e981d706a2027c08482f5021a4de406481d703a6002c0848351013e0bd4086837e807f212c01f85d6814f0bd44f288a3014d043602487290d120a9c129400b824a0d9400580648213299c06d4105820a049204bc78703420fd404b409f824a027c082c3590c190076024853501ce043400b801d02ba19ea04fc105024a074c0eb835100ca0c041ab8063026a091c06d82f50f061e1c3c28773002602240d0816503ce042403180c70ebe046411782cd00120f6404f90150efe281425f89f902e2097c12e8e1d19c207a43a18267120504660d082f50ebe124c24d83cf07ea1f5474e84bf059a27cc32c81bd0efe280408c82551c3a005c847820481cf039c29a4135826a1e0c06d413583ae04140b181d306a2036c17a8785113a056208cc19f1126039c154832b031904160828a67020a036a053c40b014d04163af812503a6075c17a871d0f061e1c3c287730272079c08c8105019204941ac8b36820b091c0f3801303a61c740eb82f5011a0494084810506ca0d645a181371a7602cc09a413783ae0684123812506a22ccc09b8a0513ea47ba09bccf71a6a105c596923109250416084801306a20194044830106ae018c0d0813702ca0dac17d8d3b00b60814870869b04fa2814082862d0012148c12581290599059620b842d092648c416641378cbe063c10281d11a7601a208cc56f0ebe0d44192860d113a1edc1ac81591a9e1fd40638089082e11040378599059a032409b86331d161dfc80a89fb04be096412e828f0232045c0f4819d096e06ba0a6c2e3049904d62ff8256803b2adc00e412781061ca417a82d301661ecc0f0412596a217d4056411f8e520bd4046859f143202ca089c8a305ea3f143c489e5196e029a088c129041103b618a836f048903365ae801b16e902ee11783c6816f48bc1e34011a92a004205ac0cd0675028e1e282cc810b0c3c17440118022005a005c35700c5001600280da800f069c7b04005800a00a400380b9001602140514073800e015c90c800b000a00a404280b500e6019205ac325010e02f405c805b0d3620cc1f183528147016c34d83251066015c408921b0176021c0aa8352810b001c02b803d8192037c2f980d90e1201ba002c0db000a003406c402785ea00f4042400590b2002c0038057019202e43af805b040a009c08980b5010e044440680890146036c320871d000a0bac3f780b705aa0f3c1d28161046a037a002c0c910b2081404380b900b6044402b880d0112001438e86410146135c178827901da0f3c1d2841702c2480c06f400580ae190442c881102aa17dc1d28063000a0582076c0ed11660e92076c3fd017902de38e84d70fde0b5416783c4816b001c02b880d0ebe001c02b800b004e02d405c805b10b202dc08881131022019411082050192022408f80ad08760e141a48e0b157603bc076807914b2005c196812909e609348aa84b2823f1a6c41680c7023e28148708ac31d5210cc0ee81df03d225fc1e184a107d603044fc89fb126a3ec448189c10646099c0d68d82823f1d9c3b4882d018e27d450884a1078609ac0d7826512f6047c8708ac31d5210cc0f4411f83f6281c6e08e8312c2140c3814113859a1d7c00380570016009c05a80b900b61a6c1028859105a032405b880d011219044088065024a3d0c1ec89fb0b5e16b41d683a51382199c332842f03ba06744bf8cb0816b02e402d869b040a216441680c90b56197c7a091b710fa04cc0a7808705ea1c740b284d7059a17dc2168063015a0dc46e64027817220b400580070192033c05a808700ae204490d921702aa1da43b38641147203ec1b089f911ee07147d88026816b21640038057016a02de406814e816b02d416680b900b6002c05b811120f6037a088c069037a4caa05bc0b5059a033c05c805b0d360814416800b000e015c06480ad03f203fc20b8435086602dc46092ff1b2e16ac2d785ad0b5219944d889b703d207940ce8933137a250c4b688ef1b0609540d6909900ca074c50a89e701b902de056800700ae002c07f8433086a) (ReplayFast.packedGroup 6 0x219a022c1af0002013c961800105ea1ca44518d07196e1dd40ad80450aa5016606a8000809b00041fb8066804f06bc388800105ea228c01384f11a0e32dc0228c310fea0184505404582f63e942eb4027a58600040d782f50e220134005809104fe228c02b80650052062400280b9032e02b4180882d008a029c089805903e640241668c31085a009c2d580a2809b0e144dd804d1ad1009e38888e71ace26ac0f886b70386009a048c00111461ea43ba8c86810f03a460880e71b9a0a8a02ec07900b901ae2d5862f01ad017608f818280a7326c1174001901a0004407860d064a017406380bd010e03242d5862f01be03642f9806f01b600540bc80530172065c05682cd230610641e887db00d604b44b1868f1b0101ae02d80ad0602048202ec001101e020402e80d9143a03e40bc8d0d243e061c048881880bb000402e801525b5017600083250b560004407860d02460c0406c85c9064a145441985fd143a01ac722808112d623ec481893d13c62694498894f194217d47d3805d178a205c0c380f300a623ac3e281a507a2045c0cd834c80d7203c000860d064a145406f80d9143a4b0c0918833006e16ac2fa8bc516361a545e5828b00a60f443e24053912a02ba001c65d02c5000641c8153035e0004001806b101e02c405e80c90052019432f85f700c603642f980e900de3e543c6805b019e03ec90d80c7039e014c5038a0513520cfa029c6f3039e20bc52385ab057e218c6ef80c500a6105c0c588cb069e245c0128d1c8163203c03581af0002054c96180d91f2a203407c8a1d243e0404048c9e3134e339c2fa89a7166e2f1458d8191178d01ae4068003035e00043ba880f00d501ce091835f143901ae0a9806b017a03240148057015a01946a2865f0c5e20bc2d58a051aae254c07a901f0c2101ae0a983d5105e01ac96180d9024628747ca8d23140e230c02e406b80161ce432f866916fe2f145a88b37174a16ac180806b00ba3e54961406b884620bc4f189e112d61a4c0ca405d8f2200fe2fa8bc50dde2f1a008c82f02a617d40b84003901a00040d78153000602f4064802900ae004403582cd106210744078065060622dc031805d007e03ec0678c4b00b608e43498a07070605da01fc06b059a0f441818029083a20c401f805b04721a4c0cf8a0480bb000c0648029017a06bc000801100d60b3420e8153101e019445b80bf00c500fe03580b5059900460018057005202f40d780010eea1ce40a98161015a203c032800b0602004401f82cd10620f4411c80e1140e28145068255126a2534463810915ce3e9c0588dd1144a469201fc1af00021dd40398001035e1dd408c805d016e4d646714011800602b440780650602002c0b080570052032405e80c7000206bc0a98659037a19943338111007e016c349805d059a20c409583d10022253c4b28a07076611bc70282bb05060ad4860405d8eea0464917809100b900fe0d780010eea054c3d4803f1f2a1d5c3aa82cd201206dc3888deb1c1a1fc417882768223196409a4011927e240c1438620800717d40d78001002201ac0a98b6901be036407c81b70006014205acc4b1d0d01ae3ba811900d601ce18e816c80d7023c91783c70796113c136801700d60c44194811080bb04d419d832900d5004600081af02a64b0c06c83d50b923e540918a1d06be108c02e87c510620c242fa8bc5178e1bbc3c8808b0022278202ec12307aa108c00092c3035e03647ca83d502a617d46a98bc516a22f1c02e86ef1c0d01763ba886110c61e5432c809f157e02d41948136807f00040d787750f521d54171809f023243ec55f8137245e0f1c6718329016900465008c3321660d12000c80d000200a405c882d00ae065c03980c9017a031c0a9801100b608142fb85df00ba058405681ab007e017c5038a05141a16b42d785b7135224fc4de88c70d6e181c0d6828504ce081c16b88ed124605446c2905101ba3eb415b405d819217cc03780d901be0144608878d0cb213640678e0f0de64e7201fc153101e0194014882d015a15240d540118296000600083d4801f0534001c2d100f1000600180010bea00fa000c0010006054c4f08a010bea2f247078bc6800728742fa8153035e000400780031801003e6a98b5102e2281c46185fd01b21e4457e87db02f900060a98011105e197c33586690cda2dfc5e48bc5174a16ac0008bc703da1bbc0b282c5007e278c4f489e110ba26d4500933321c20a5c0f881b3082e07fc1a7880f001d00fe5e28bc70dde2dfc0a9805d034d0006008865f0cd22e945e28bc916fe19640d78153000200fc5a8819313c22804702880f0239064e2fe805d03262bf201fc42306be387450388c3007d000632f8bc50cd22e945bf866d0cd620bc0a9879f03ba07944bb800300022d420c9c9bb1635000e00180de80031b1c5d28a3f000217f402e8afd03422c6a000c5ab0d2a278c4f5896b000212f429584ab0bf213120a6cad301d207c417385dc823b047406f8f6727f904767b085d7023a03bc8e5801681e731540ce40118bea19640a98b7f17922f145ff85c900222f1c37780f3084e1094407829b010215f498b881881e71bbc2bc84d9032500465ff8bc90cb206bc0a9880f010200fc4f08a010b922dfc32c814d1c3a105c213842508460a6c5a8856f1ec200442fc81b101e5))) (q (q (ReplayFast.packedGroup 6 0x23c401280dd03363e342d780a902ca0f3c1f4801d0352197c08381130d920482018c7390c821a944fa895305960f3c00e85ab0cbe05fa00ec03101760bb403c401787aa00740a58013036e17d45e38b3701ce28fc5b48b7f16360f8c02a806d0dee05a44f189e913c22d44325863913ea26d4500811b02f60d6c5e48bff009a023c03d8016803b0f540a58013036e17d45e38b3716361bdc40c89e913c223144da8a0118662f1c58d86f701ce119c06c85fd0bf2021c5a8932d04a2060c0e5816b03be0b6456340138296004c04480290192190400e80bd02aa00b42fb8005040a018c13e83ad082e058490181bc803b007401340318ee600c41e7923102ee05b40e185670d8900c602680bb195e0bec03c8485045e1ebc2c7401d85ea032438e80d90be6037c037839d01063cfc02480750376087c046801d099a129a009c3d5002617d45e38b3716fe28fc07380f916a200c40a44017811e017400b811f089e0f1a009c0d900260ea417a80270e3a052c2fa8127140e230c40c85fd04de037c04b8087087a02ca093c0130bea065c0f680e7004e320c20b809787520bd438e85fd2586037c043839d0166049c04b808d0326168400e41978bea009c38e877307520bd42fe92c301be021c0598127211102ee0268249062202ea009c14b0bea2f1c59b80e716d200244f1881904de004c03a8b5080db07e403641598cda08e2009c009127a05643658cdc8007004c001408b8026022a082c013020902160098084832b004c1a94001800208f20c9c001046500b6000802c8037000400d40ab802602aa0c8c013044905be009816e831b004c203418b802606d20c4c0130805061e0098bb2830b004c7554183802623720bec013158505ee009829682f3000414e417780260d820b8c0130d3905ae00986d682d3004c3e64165802623da0b1c0130c0d056e000816a82a3004c4ae414f80024ba20a6c0010661052e000814e828b00049fb414180020d0a08dc0130235040e0008102827b004c84241378026289209ac013217504be00990b2825b004c817412b802630a2094c0131f6104960098ce08243004c481411f80023b4208ec0131d5104660098cf6822f004c69141138026217a088c01310c1043e00983b4821b00045f6410980022d72044c001011104060008b8a80ef000403b40f580022c22079c00117c9039e0008bce81c700045fd40e180022e7a06bc013076503360008bda818b004c41f40c180261d1a05fc001164d02de0008b74816b01341e38f89045e01ee03c83110491013e00986ef1032278450089e9136a013c4f185510d26269c4fa80b113da231c03d8169084e2574230818c80f7004c3778693066e013c04c807b07ce24b40a287cc8163004c3b6884105221aca053c0130dde32544f08a0113d226d44f1887f014e0f7461d40a7802627d443f83db0dde1a4c19b8551065e08b487540a3802600045f689e313c225ac6ba83010199026e00981ea8133004c10d409180022fca043cafd20f62da203ac0df051a0362038c30306020b3483d80ac80cf0004181807480c31924140405980260fac32580c111ed013e00987a3057901360948eb1023100c62dc82f8804f000404d40138026000640780008047037c006c0332585000640680d90062000402c80da800300c4000804d006200a402b80d900ca009c0678023015a02e406d92bd001a016a026c04f01b500c64068c0125b6013419280230016009c1ea80df2586048c3ed921f00c200c48c187c5036e20c4216860d110a2f1458d932d178e073c19c86932631018601385150bea2f1458d8b37257a2f1a018c00101c610fc00083f700620f1c09489e4809b0134600405381be01463ed92c2809b17d496d80590002008c0058027178a2c6c5a89059166e0c040288bc700c22f243ba804d0f5243ec1fb8abf00e2085c02983c680c316ac0e786fd0d2a2322028c5ab166e008c5a88301178a009c58d81cf0dfa4b6c02c8bd120b228fc005800108ce20e495e8693179223ec260804d134a24c41d486b509860bba011c80f101a008a001c5b30b6a087410582c900060c7a026c3d501da20bc0268bc51636369c0e785ab25863e545e3869311f62694498859b1ff9013688487c480470004011804581be014460880e9070e05047ac4023980200040d788a3004e033c027806500ae001405c8197004600a40bc84471c0201a4669804500b626946a84023835e0004064802301b20134166907b040101362e4865f0002013c0028027019e083c18180b9105a016c1028d51134a28044d78c7b11f6219c0fb81310b6a16cc2188124804706bc000804f000a032401380cf00460b3406c804d0bee018c0748dd7070e3d641a5844505f63ee2026c303017220b4063805b040a1bcc6a889a5140226bc63d88fb1a023df436987470b5e16b413385770332090433388668047000445183f7087627c40268129025e0e1c4f281a3021e12641798022808b111c4398595064a17242d8813d054a35d40c282190599009e06c880f101a06bc02c80011146037c0538067270a00040d788a301be029c03392c3004e011406f8001013206bc45180a700ce3914032800501720324030805a80cf021c0864061905a015c063806f03121bc48c68a9b09ba269450089af1b2e07c411d80ad060223ec1438667086a) (ReplayFast.packedGroup 6 0xcc1108153001f28742fa801d00e628fc5e2804f178d003600083f10169002606f8009001a01cc9618041001d0036004803b001a003c77a802300423002006c001006e003201dc0df0002006496140378002003c68280e9180100ce60092c3000208a40194023960a0de4591400f801e008c0398008804f2c7c1ba8b828047003c0118c010002002408582d1181239947b0402381f2003e600804500460002004c03d258600044088027001e00240e38037201d00260238157007e0c94013800908f600ea01bc03701bd011e01f8009004e003c8078077018500fe025800f008e009c004847b09e200fc40c80df0dda212a023c0470097009c8074047804e0024007928117ea071c64a89e313ea053c1614041805e300201fc13317ea27846198a01001e2dc469c8b588013037c0008009006500ee31c818680630bec7b04009801e0024013c01d001f037c01380910002204401880270206003c1928c8d13c627d412792c30002040c19280331bae00bc005875f02ae0aac6fe82db1b46056a018d2c30002009c081800f064a0064408804b06ba2062017c2af0001009e01e8025001e0054013800f064a00fc0a081571032061c4f1863313ea2dfc11b8b68804f00040078c012586037c0198021800222742238d5b1a0a0084077803b200d003e007802590220002007c00f01b1004e32583dd0595003e007801302a6009400085f90bfa038401980f4804b004c0a9800f10fe00042fc85fd174200cc58540139ee2003c01780530d7a004c5f38b77171a2d7c34986ef07a60c240ca881913c627844f68151134e27d44a681371866231c0588d8d01ae043c0b38f008027244c007802f00a6009435e85c90dde32544f189e913c2269c4fa89b5140230cc67383db002600c402380271691009635e8b6d14562d845a386ef004a32540e681f901e2278c4f489e102a201044da8a01186602640ba8092805f003c2e4802e808f10b41848a0118662a4c0c28125008d014e000800f0045011e097829a804f0f4c40c807d13c627844f681510c9227d450088c707b63a5c702809b08da11ba007c03d0296011c90f8c8d13c6269c4fa8ce7004e014c02a8059000227a44da87c5014e003c06f40279ee20f54023921f029632344f189a719ce27844f489b50f8a244c0a589f507b628044d385510d26009c01880a70f2a07b45e5805d0ebe3ac490482b3027212f404281a880bb00041be814b013e11943aa8757062206fc222820c808f011c07c405996ee05e403e8b8c80ab4b849dc4053978e19044744047808e012c03a8cc6808f0f547b887c5029620644f189a719ce244c0a5881913c627d41ed89e1140227a44da8273014e00c403c85d500a6489a009c013014e377c5a991db061210b466e80ab02e20252017c14b01e602dc07180cd01ce04240a286ef1032278c4f08a011866044484a86030155009e0a586ef10322784500842b022207c420b820c804b2db45158b77009e2daa00bc3150001001e6008f611822164407540018002001c06d401388620562005c639018900267b3900e800f4b6c000c0070d8e004c00580090102000405e815502820284032836706d21ea43d88c31019e03f40318005005235e44dd8417037a12fa004c0130016001c78680090026001c005926d048a01941b6806306a2009c3828017059a034c91d82130f664e3c27a8d5e802f00240098007001649b40328029029604ea004c0070026002c93680ed0c19001e009800b0012183400b808101f602f406480cf06d2018c012806f0bce001c03440258f1a036200bc0130016002444e8351008d002606c802501920804012805b00520194044814b0026002c0178009017a05540168016801303dc06480890666119c83d82cd0276380c0048221085e10c4502837b02fa077c4a2402f9ec230442c88079005e03ec07580ce805f03a40a5907b005e0b32012c02501bd014e27484ed088a370a018c9f51c46425404c40258026020400583511629004e06c805300262fbc95980f7004e014c00985c904e207c40188089004a055405e8015000a02e43068067018e0c940a0812b026a27e449f8d0d015a414419e8173014a066c082812902be23b2029c013064a18340128031002a019c05c805b0d3602240aa8141032900c6600803100262fbc9614031806200f62fa80e68063244c01880250026005428a869b02462874009860d060200940a0832507c60652018c013004a05043068015064a03e40188101021a03cc05f869b00aa16ac051403181f2004c00a801b028201fc4f1881912261bdc9fa402581b20354009401780b6031c04480b9000a081434d812b13f627cc4e08a0102c604c406082bf1c1e438415c852b0c1207940c0860e8027005c013803d0025007602980d8802f009c00980d925861c2406f40138296009c00981b7002e022403280290192016c1668641003a02f40aa802d05be02e4002820513f61a6c13e818f075a270420b865902c6030412a8523078a047c126401d859a0324063808901b217dc2f980df0bbe01c4037907b0e36007450289f5006200148f7401d815a01bc38d80890c82033c02d80c702fa047400e80b9000a081407f869b23de10cc09e89f90b5a16bc6e0815c803b04740be81f900b2119c3208031122e24f46218a150866077c0ed88cb1252)) (q (ReplayFast.packedGroup 5 0x18cc06289fb138204c44fc8dc1135227cc05e85c90022198400180cf0de6285c72c801d0f95000e0038001002a001402d80c9001a05042f9806f0e520c9405c80bd001e02b42e480110cb2000c05780090092034400f800b219e094c00d87dd187e1c02008c14d00461a6c082830d061616ac31980c513f6270409889fd134227cc49789f91b8200ac04e852b043a25cc14f84e30f3607f436c400f800e000406485f300de037c017836a8007001c0a68023015a016c31980c513f6270409889f3125e252c34d82cd01ca062c1e98419109e035c08a825904be0974001400d81b20354000c02501b2037c0a68007019200040a980bd00ae00a402d800d019e00b432082050022017c32c8f6101590036003814d019200040a980bd005200340b0802d0c820014102827c801b001c1c180c8800305340118007001a119c02b802900b603240a586330cbe00041d4800f0b5617cc035898913e626748f7848b13461db400b8143028e04fc06f80d90d22171c096907b0d56254c056808b140a04740c84001800e052c00680c90052197c2d580cb0be601bc06f80d91a820002008c007029a00a405c820523650036003814d005203240a580130c82004450285df13ea01a400681888023001c0078019009a0034008802100d10066003814d00b602e40028205031243844fd841713820f1412a81628027001c0a580c900b6015c3498029059a009c05680e50066140400c80cf0de607e40188a07140a177c6e0812113ea371c36a85ad00261e844b84033800e0dfa00cc01901bd004e003814d00ae122c0094031829a001c01180570d260184045842d212a05f411c81df03ba25dc00989f91b82048414383ab19fd004e003814d0046015c00983db0351009e02280d88047001c0634021882e0462003c00701bd00760b781e4800f001c96d40019436000200cc0190001006e0218000802f005c1724011985a0002007c3f10001002e0ec800080130e5c00040078002204401e8c0100a2001c00a80330012006c19281570282002c4fc88c31ac1001e012803d25860f54019800702a6003c00e80110fb63002008c639006630340a9921f191a06340b489e313d2278414a89a7136a280467380111ee217d43368a1d178e0f9c04c401d8002002400e870f0045007631c8001070200cc0048c011eae2e5420b81570a2a09f40c68797004d003e0198007004200740a9921f181a32344f189a719ce27b446389e1186628044f489b5143a048c211811702a2049400785f505ba2f148fc8bc722b605d419740238072113c423402180020e040048c01003a3d5c16080311fb5001e01e83d5000e) (ReplayFast.packedGroup 1 0x1af000e03241bf80df00021c3c01a80d88003009406c8007029a008c06f800f015a000400a800500b6015c064800d028217cc19285ab0172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  intro h42 h44 h56 h58 h59 h106 h112 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2927 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,Z3880,Z921,Z921⟩,Z1517,(R u44 Z2241 44)⟩,⟨⟨(R u71 Z303 71),Z3267,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z3959,Z1057,Z1057⟩,Z1620,Z2427⟩,⟨⟨Z564,Z3472,Z564,Z564⟩,⟨(R u57 Z1220 57),Z4026,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1799,Z2667⟩,⟨⟨(R u71 Z723 71),Z3675,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1404,Z4095,Z1404,Z1404⟩,(R u7 Z1978 7),Z2788⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3096,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z3906,Z951,Z951⟩,Z1540,Z2317⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3303,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z3975,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1644 1),(R u57 Z2505 57)⟩,⟨⟨Z609,Z3519,Z609,Z609⟩,⟨(R Z1293 u58 58),Z4043,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1851 u108 108),Z2688⟩,⟨⟨Z777,Z3762,Z777,Z777⟩,⟨Z1420,Z4112,Z1420,Z1420⟩,Z2049,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3180 u58 58),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,(R Z3924 u112 112),Z988,Z988⟩,Z1564,(R u42 Z2341 42)⟩,⟨⟨(R u42 Z440 42),Z3331,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1130 7),Z3991,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u42 Z1707 42),(R u122 Z2582 122)⟩,⟨⟨(R u6 Z642 6),Z3577,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1348 u59 59),Z4060,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1895,Z2712⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3806,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1462,Z4138,Z1462,Z1462⟩,(R u44 (R u42 Z2128 42) 44),Z2846⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3233 u59 59),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1025 u5 5),Z3940,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1584,Z2386⟩,⟨⟨Z503,Z3386,Z503,Z503⟩,⟨(R Z1187 u56 56),Z4009,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1758,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3614,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1383,Z4077,Z1383,Z1383⟩,(R u70 Z1944 70),Z2758⟩,⟨⟨Z882,Z3858,Z882,Z882⟩,⟨Z1493,(R Z4154 u56 56),Z1493,Z1493⟩,(R u44 (R u42 Z2225 42) 44),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u122 (R u121 Z2974 121) 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,Z3884,Z929,Z929⟩,Z1522,Z2278⟩,⟨⟨(R u71 Z311 71),Z3274,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),(R Z3963 u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1626,(R u44 Z2436 44)⟩,⟨⟨(R Z577 u108 108),Z3486,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1229 57),Z4030,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1828,Z2676⟩,⟨⟨(R u71 Z730 71),Z3707,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1408,Z4099,Z1408,Z1408⟩,(R u71 Z1994 71),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3111 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z973,Z3910,Z973,Z973⟩,Z1545,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),(R Z3313 u112 112),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z3979,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1659 1),Z2551⟩,⟨⟨Z616,Z3545,Z616,Z616⟩,⟨(R u122 Z1308 122),Z4047,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1866,Z2692⟩,⟨⟨Z792,Z3778,Z792,Z792⟩,⟨Z1428,Z4126,Z1428,Z1428⟩,(R u57 (R u42 Z2067 42) 57),Z2833⟩⟩,⟨⟨⟨Z187,(R u122 Z3195 122),Z187,Z187⟩,⟨Z998,Z3928,Z998,Z998⟩,Z1569,(R u42 Z2346 42)⟩,⟨⟨Z453,Z3341,Z453,Z453⟩,⟨(R u71 Z1146 71),Z3997,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1722,Z2595⟩,⟨⟨(R u6 Z651 6),Z3585,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4064,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1905,Z2722⟩,⟨⟨Z854,Z3817,Z854,Z854⟩,⟨(R Z1478 u125 125),(R Z4142 u112 112),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2170,Z2853⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3245,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z3945,Z1035,Z1035⟩,Z1589,Z2394⟩,⟨⟨Z510,Z3417,Z510,Z510⟩,⟨Z1194,Z4013,Z1194,Z1194⟩,Z1774,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3619,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1387,(R Z4082 u112 112),Z1387,Z1387⟩,(R u70 Z1950 70),Z2762⟩,⟨⟨Z894,Z3862,Z894,Z894⟩,⟨Z1499,(R Z4158 u56 56),Z1499,Z1499⟩,(R u44 Z2229 44),Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 (R u121 Z2981 121) 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z3897,Z937,Z937⟩,Z1530,Z2297⟩,⟨⟨Z315,Z3283,Z315,Z315⟩,⟨(R u6 Z1074 6),Z3967,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1633,Z2459⟩,⟨⟨Z583,Z3501,Z583,Z583⟩,⟨(R u57 Z1235 57),Z4034,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1835,Z2680⟩,⟨⟨Z749,Z3733,Z749,Z749⟩,⟨Z1412,Z4104,Z1412,Z1412⟩,(R u71 Z2002 71),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3118 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z977,Z3914,Z977,Z977⟩,Z1550,Z2331⟩,⟨⟨Z391,Z3317,Z391,Z391⟩,⟨(R u7 Z1116 7),Z3983,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1679 65),(R Z2562 u58 58)⟩,⟨⟨Z625,Z3563,Z625,Z625⟩,⟨(R Z1316 u89 89),Z4051,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1880,Z2696⟩,⟨⟨(R u1 Z804 1),Z3786,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1440,Z4130,Z1440,Z1440⟩,(R u57 Z2076 57),Z2837⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 Z3201 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,(R Z3932 u56 56),Z1002,Z1002⟩,Z1573,(R (R Z2376 u106 106) u112 112)⟩,⟨⟨Z474,Z3373,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4001,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1742,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3594,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,(R Z4069 u112 112),Z1375,Z1375⟩,(R u6 Z1923 6),Z2736⟩,⟨⟨Z863,Z3830,Z863,Z863⟩,⟨Z1482,(R Z4146 u112 112),Z1482,Z1482⟩,(R Z2196 u59 59),Z2857⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3258 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z3949,Z1043,Z1043⟩,Z1610,Z2401⟩,⟨⟨Z521,Z3427,Z521,Z521⟩,⟨Z1202,Z4017,Z1202,Z1202⟩,Z1780,Z2650⟩,⟨⟨(R u7 Z701 7),Z3642,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1391,(R Z4086 u56 56),Z1391,Z1391⟩,(R u7 Z1962 7),(R Z2777 u56 56)⟩,⟨⟨Z898,Z3868,Z898,Z898⟩,⟨Z1508,(R Z4162 u56 56),Z1508,Z1508⟩,(R u44 Z2233 44),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3074 u58 58) u59 59),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z3902,Z947,Z947⟩,Z1535,Z2302⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3295,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),(R Z3971 u56 56),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1637,(R u57 Z2497 57)⟩,⟨⟨Z599,Z3510,Z599,Z599⟩,⟨Z1275,Z4039,Z1275,Z1275⟩,(R Z1847 u108 108),Z2684⟩,⟨⟨Z760,Z3756,Z760,Z760⟩,⟨Z1416,Z4108,Z1416,Z1416⟩,Z2011,Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z3920,Z982,Z982⟩,Z1560,(R u42 Z2335 42)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3321,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1124 7),Z3987,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1696,(R Z2567 u58 58)⟩,⟨⟨Z633,Z3570,Z633,Z633⟩,⟨(R Z1344 u59 59),Z4056,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1886,Z2700⟩,⟨⟨Z814,Z3795,Z814,Z814⟩,⟨Z1453,Z4134,Z1453,Z1453⟩,(R u44 (R u42 Z2121 42) 44),Z2841⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3211,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,Z3936,Z1013,Z1013⟩,Z1579,Z2382⟩,⟨⟨Z490,Z3380,Z490,Z490⟩,⟨Z1163,Z4005,Z1163,Z1163⟩,Z1746,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3603,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1379,(R Z4073 u56 56),Z1379,Z1379⟩,(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨Z873,Z3839,Z873,Z873⟩,⟨Z1488,Z4150,Z1488,Z1488⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2892⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3262 u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),Z3953,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1614,Z2421⟩,⟨⟨Z554,Z3446,Z554,Z554⟩,⟨Z1212,Z4022,Z1212,Z1212⟩,Z1789,Z2657⟩,⟨⟨(R u71 Z714 71),Z3661,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,Z4090,Z1395,Z1395⟩,(R u7 Z1973 7),Z2783⟩,⟨⟨Z907,Z3876,Z907,Z907⟩,⟨Z1512,Z4166,Z1512,Z1512⟩,(R u44 (R u42 Z2237 42) 44),(R u57 Z2923 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2928 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,Z3881,Z925,Z925⟩,Z1518,(R u44 Z2242 44)⟩,⟨⟨(R u71 Z308 71),Z3268,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1060 6),Z3960,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1621,(R Z2430 u112 112)⟩,⟨⟨Z574,Z3477,Z574,Z574⟩,⟨(R u57 Z1223 57),Z4027,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u44 Z1807 44),(R Z2673 u56 56)⟩,⟨⟨(R u71 Z726 71),Z3689,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1405,Z4096,Z1405,Z1405⟩,(R u71 Z1988 71),Z2790⟩⟩,⟨⟨⟨Z35,(R (R Z3103 u108 108) u123 123),Z35,Z35⟩,⟨Z952,Z3907,Z952,Z952⟩,Z1541,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z368,Z3305,Z368,Z368⟩,⟨(R u70 Z1099 70),Z3976,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1647 1),(R u57 Z2506 57)⟩,⟨⟨Z610,Z3521,Z610,Z610⟩,⟨(R Z1294 u58 58),(R Z4044 u56 56),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1852,Z2689⟩,⟨⟨(R Z787 u112 112),Z3763,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1421,Z4123,Z1421,Z1421⟩,(R Z2059 u112 112),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3181 u58 58),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z991,Z3925,Z991,Z991⟩,Z1565,(R u42 Z2342 42)⟩,⟨⟨Z442,Z3333,Z442,Z442⟩,⟨(R u71 Z1139 71),Z3992,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u42 Z1710 42),Z2583⟩,⟨⟨(R u6 Z647 6),Z3579,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1354,Z4061,Z1354,Z1354⟩,(R Z1900 u69 69),Z2713⟩,⟨⟨Z845,Z3809,Z845,Z845⟩,⟨Z1468,Z4139,Z1468,Z1468⟩,(R u44 (R u42 Z2130 42) 44),Z2847⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3234 u59 59),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1027 u5 5),Z3942,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1585,Z2388⟩,⟨⟨Z504,Z3388,Z504,Z504⟩,⟨Z1190,Z4010,Z1190,Z1190⟩,Z1768,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z682,Z3615,Z682,Z682⟩,⟨Z1384,Z4078,Z1384,Z1384⟩,(R u70 Z1946 70),Z2759⟩,⟨⟨Z884,Z3859,Z884,Z884⟩,⟨Z1494,Z4155,Z1494,Z1494⟩,(R u44 (R u42 Z2226 42) 44),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u122 (R u121 Z2976 121) 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z3885,Z931,Z931⟩,Z1523,Z2283⟩,⟨⟨(R u71 Z312 71),Z3276,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),(R Z3964 u112 112),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1627,Z2439⟩,⟨⟨(R Z578 u108 108),Z3488,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1231 57),Z4031,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1829,Z2677⟩,⟨⟨(R u71 Z732 71),Z3710,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1409,Z4100,Z1409,Z1409⟩,(R u71 Z1997 71),Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3112 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z974,Z3911,Z974,Z974⟩,Z1546,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z383 1),(R Z3314 u112 112),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1105,Z3980,Z1105,Z1105⟩,Z1661,Z2553⟩,⟨⟨Z618,Z3547,Z618,Z618⟩,⟨(R u122 Z1313 122),Z4048,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1869,Z2693⟩,⟨⟨(R u1 Z795 1),Z3780,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1429,Z4127,Z1429,Z1429⟩,(R u57 (R u42 Z2070 42) 57),Z2834⟩⟩,⟨⟨⟨Z188,(R u122 Z3196 122),Z188,Z188⟩,⟨Z999,Z3929,Z999,Z999⟩,Z1570,(R u42 Z2348 42)⟩,⟨⟨Z459,Z3351,Z459,Z459⟩,⟨(R u71 Z1148 71),Z3998,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,Z2601⟩,⟨⟨(R u6 Z653 6),Z3589,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4065,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1909 6),Z2726⟩,⟨⟨Z856,Z3823,Z856,Z856⟩,⟨(R (R Z1479 u89 89) u125 125),(R (R Z4143 u56 56) u112 112),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u44 Z2175 44),Z2854⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3246,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z3946,Z1037,Z1037⟩,Z1596,Z2396⟩,⟨⟨Z513,Z3422,Z513,Z513⟩,⟨Z1196,Z4014,Z1196,Z1196⟩,Z1775,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3620,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1388,Z4083,Z1388,Z1388⟩,(R u70 Z1951 70),Z2770⟩,⟨⟨Z895,Z3863,Z895,Z895⟩,⟨Z1500,Z4159,Z1500,Z1500⟩,(R u44 Z2230 44),Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 (R Z2998 u106 106) 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,Z3898,Z939,Z939⟩,Z1532,Z2299⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3291,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),Z3968,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1634,(R u57 Z2490 57)⟩,⟨⟨Z586,Z3505,Z586,Z586⟩,⟨Z1237,Z4035,Z1237,Z1237⟩,Z1837,Z2681⟩,⟨⟨Z751,Z3735,Z751,Z751⟩,⟨Z1413,(R Z4105 u112 112),Z1413,Z1413⟩,(R u71 Z2003 71),Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3122 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z3915,Z978,Z978⟩,Z1552,Z2332⟩,⟨⟨(R u65 Z396 65),Z3318,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z3984,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1687 u105 105) u113 113),(R Z2563 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3564,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1322,Z4053,Z1322,Z1322⟩,Z1881,Z2697⟩,⟨⟨(R u1 Z806 1),Z3787,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1450,Z4131,Z1450,Z1450⟩,(R u57 Z2081 57),Z2838⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 Z3202 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z3933,Z1003,Z1003⟩,Z1575,(R (R Z2377 u106 106) u112 112)⟩,⟨⟨Z477,Z3375,Z477,Z477⟩,⟨(R u71 Z1155 71),Z4002,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1743 u106 106),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3596,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1376,Z4070,Z1376,Z1376⟩,(R u6 Z1924 6),Z2742⟩,⟨⟨Z866,Z3833,Z866,Z866⟩,⟨Z1485,Z4147,Z1485,Z1485⟩,Z2214,Z2858⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3259 u123 123) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1045,Z3950,Z1045,Z1045⟩,Z1611,Z2404⟩,⟨⟨Z522,Z3441,Z522,Z522⟩,⟨Z1204,Z4018,Z1204,Z1204⟩,Z1783,Z2651⟩,⟨⟨(R u7 Z703 7),Z3644,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1392,Z4087,Z1392,Z1392⟩,(R u7 Z1967 7),Z2780⟩,⟨⟨Z900,Z3873,Z900,Z900⟩,⟨Z1509,(R Z4163 u56 56),Z1509,Z1509⟩,(R u44 (R u42 Z2234 42) 44),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 Z3089 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,Z3903,Z948,Z948⟩,Z1537,Z2304⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3297,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),(R Z3972 u56 56),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1638,(R u57 Z2499 57)⟩,⟨⟨(R Z601 u5 5),Z3512,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1277,(R Z4040 u112 112),Z1277,Z1277⟩,Z1848,Z2685⟩,⟨⟨Z761,Z3757,Z761,Z761⟩,⟨Z1417,(R Z4109 u56 56),Z1417,Z1417⟩,(R Z2034 u56 56),Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3173,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,Z3921,Z983,Z983⟩,Z1561,Z2337⟩,⟨⟨Z421,Z3323,Z421,Z421⟩,⟨(R u7 Z1126 7),Z3988,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1699,(R u122 Z2578 122)⟩,⟨⟨(R u6 Z635 6),Z3572,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1345 u59 59),Z4057,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1889,Z2704⟩,⟨⟨(R u65 Z821 65),Z3801,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1454,Z4135,Z1454,Z1454⟩,(R u42 Z2122 42),Z2843⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3221,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1017,Z3937,Z1017,Z1017⟩,Z1581,Z2383⟩,⟨⟨Z493,Z3382,Z493,Z493⟩,⟨Z1168,Z4006,Z1168,Z1168⟩,Z1749,Z2626⟩,⟨⟨(R u70 Z674 70),Z3610,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1380,Z4074,Z1380,Z1380⟩,(R u70 Z1938 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z876,Z3840,Z876,Z876⟩,⟨Z1490,Z4151,Z1490,Z1490⟩,(R (R Z2221 u108 108) u123 123),Z2893⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1054 u69 69),Z3954,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1615,Z2422⟩,⟨⟨Z555,Z3452,Z555,Z555⟩,⟨Z1213,Z4023,Z1213,Z1213⟩,Z1794,Z2661⟩,⟨⟨(R u71 Z717 71),Z3663,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1400,Z4092,Z1400,Z1400⟩,(R u7 Z1974 7),Z2784⟩,⟨⟨Z913,Z3877,Z913,Z913⟩,⟨Z1513,Z4167,Z1513,Z1513⟩,(R u44 (R u42 Z2238 42) 44),(R u57 Z2924 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z926,Z3882,Z926,Z926⟩,Z1519,(R u44 Z2243 44)⟩,⟨⟨(R u71 Z309 71),Z3270,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),Z3961,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1623,(R Z2432 u112 112)⟩,⟨⟨(R Z575 u108 108),Z3481,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1225 57),(R Z4028 u56 56),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u44 Z1808 44),Z2674⟩,⟨⟨(R u71 Z727 71),Z3690,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1406,Z4097,Z1406,Z1406⟩,(R u71 Z1991 71),Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3106 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z953,Z3908,Z953,Z953⟩,Z1543,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z370 1),Z3308,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z3977,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1653 1),Z2541⟩,⟨⟨Z612,Z3522,Z612,Z612⟩,⟨(R Z1295 u58 58),Z4045,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1860,Z2690⟩,⟨⟨(R Z789 u112 112),Z3775,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1426,(R Z4124 u112 112),Z1426,Z1426⟩,(R Z2061 u112 112),(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z141,(R Z3183 u58 58),Z141,Z141⟩,⟨Z992,Z3926,Z992,Z992⟩,Z1566,Z2343⟩,⟨⟨Z448,Z3335,Z448,Z448⟩,⟨(R u71 Z1142 71),Z3995,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1716,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z648 6),Z3581,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1365,Z4062,Z1365,Z1365⟩,(R Z1901 u69 69),Z2719⟩,⟨⟨Z847,Z3810,Z847,Z847⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4140 u112 112),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u44 (R u42 Z2132 42) 44),Z2849⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3236 u59 59),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z3943,Z1032,Z1032⟩,Z1586,Z2390⟩,⟨⟨Z506,Z3390,Z506,Z506⟩,⟨Z1191,Z4011,Z1191,Z1191⟩,Z1771,(R Z2643 u113 113)⟩,⟨⟨Z686,Z3616,Z686,Z686⟩,⟨Z1385,Z4080,Z1385,Z1385⟩,(R u70 Z1947 70),Z2760⟩,⟨⟨Z889,Z3860,Z889,Z889⟩,⟨Z1496,Z4156,Z1496,Z1496⟩,(R u44 (R u42 Z2227 42) 44),Z2900⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 (R u121 Z2977 121) 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z3886,Z933,Z933⟩,Z1528,Z2285⟩,⟨⟨(R u71 Z313 71),Z3277,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),Z3965,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1628,(R u44 Z2441 44)⟩,⟨⟨(R Z579 u108 108),Z3491,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1232 57),Z4032,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1831,Z2678⟩,⟨⟨Z735,Z3718,Z735,Z735⟩,⟨Z1410,Z4101,Z1410,Z1410⟩,(R u71 Z1999 71),Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3116 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z975,Z3912,Z975,Z975⟩,Z1547,Z2329⟩,⟨⟨(R u1 Z385 1),(R Z3315 u112 112),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1110,Z3981,Z1110,Z1110⟩,(R u65 Z1670 65),Z2554⟩,⟨⟨Z619,Z3550,Z619,Z619⟩,⟨(R u122 Z1314 122),Z4049,(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R Z1874 u5 5),Z2694⟩,⟨⟨(R u1 Z798 1),Z3783,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1434,(R Z4128 u56 56),Z1434,Z1434⟩,(R u57 (R u42 Z2072 42) 57),Z2835⟩⟩,⟨⟨⟨Z189,(R u122 Z3197 122),Z189,Z189⟩,⟨Z1000,Z3930,Z1000,Z1000⟩,Z1571,Z2363⟩,⟨⟨(R Z472 u106 106),Z3353,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1150 71),(R Z3999 u112 112),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1731,Z2607⟩,⟨⟨Z656,Z3591,Z656,Z656⟩,⟨(R Z1373 u123 123),Z4067,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1912 6),Z2729⟩,⟨⟨Z858,Z3824,Z858,Z858⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4144 u112 112),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2181,Z2855⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3247,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z3947,Z1039,Z1039⟩,Z1608,Z2398⟩,⟨⟨Z516,Z3424,Z516,Z516⟩,⟨Z1198,Z4015,Z1198,Z1198⟩,Z1777,Z2647⟩,⟨⟨(R u7 Z697 7),Z3629,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1389,Z4084,Z1389,Z1389⟩,Z1952,Z2771⟩,⟨⟨Z896,Z3864,Z896,Z896⟩,⟨Z1502,Z4160,Z1502,Z1502⟩,(R u44 Z2231 44),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z3900,Z942,Z942⟩,Z1533,Z2300⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3292,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z3969,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1635,(R u57 Z2493 57)⟩,⟨⟨Z590,Z3508,Z590,Z590⟩,⟨Z1269,Z4036,Z1269,Z1269⟩,Z1841,Z2682⟩,⟨⟨Z755,Z3737,Z755,Z755⟩,⟨Z1414,Z4106,Z1414,Z1414⟩,(R u71 Z2004 71),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3123 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z979,Z3916,Z979,Z979⟩,Z1553,Z2333⟩,⟨⟨(R u65 Z399 65),Z3319,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z3985,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1693,(R Z2565 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3566,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1333,Z4054,Z1333,Z1333⟩,Z1883,Z2698⟩,⟨⟨(R u1 Z809 1),Z3789,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1451,(R Z4132 u112 112),Z1451,Z1451⟩,(R u57 Z2083 57),Z2839⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 Z3203 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z3934,Z1004,Z1004⟩,Z1576,(R (R Z2378 u106 106) u112 112)⟩,⟨⟨Z480,Z3376,Z480,Z480⟩,⟨(R u71 Z1156 71),Z4003,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1744 u106 106),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3598,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1377,Z4071,Z1377,Z1377⟩,(R u6 Z1925 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z868,Z3835,Z868,Z868⟩,⟨Z1486,Z4148,Z1486,Z1486⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2887⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3260 u123 123) u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1048,Z3951,Z1048,Z1048⟩,Z1612,Z2419⟩,⟨⟨Z526,Z3443,Z526,Z526⟩,⟨Z1207,Z4019,Z1207,Z1207⟩,Z1784,Z2655⟩,⟨⟨(R u7 Z704 7),Z3645,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1393,Z4088,Z1393,Z1393⟩,(R u7 Z1968 7),Z2781⟩,⟨⟨Z902,Z3874,Z902,Z902⟩,⟨Z1510,(R Z4164 u56 56),Z1510,Z1510⟩,(R u44 (R u42 Z2235 42) 44),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 Z3091 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,Z3904,Z949,Z949⟩,Z1538,Z2306⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3299,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z3973,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1639,(R u57 Z2502 57)⟩,⟨⟨(R Z602 u5 5),Z3515,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4041,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1849 u108 108),Z2686⟩,⟨⟨Z766,Z3758,Z766,Z766⟩,⟨Z1418,Z4110,Z1418,Z1418⟩,Z2038,Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3178,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z985,Z3922,Z985,Z985⟩,Z1562,Z2339⟩,⟨⟨(R u42 Z431 42),Z3327,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u7 Z1127 7),Z3989,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u42 Z1701 42),Z2579⟩,⟨⟨(R u6 Z638 6),Z3574,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1346 u59 59),Z4058,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1890,Z2706⟩,⟨⟨(R u65 Z824 65),Z3803,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1456,(R Z4136 u56 56),Z1456,Z1456⟩,(R u42 Z2124 42),Z2844⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3231,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,Z3938,Z1019,Z1019⟩,Z1582,Z2384⟩,⟨⟨Z496,Z3384,Z496,Z496⟩,⟨Z1174,(R Z4007 u56 56),Z1174,Z1174⟩,Z1752,Z2630⟩,⟨⟨(R u70 Z676 70),Z3611,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1381,Z4075,Z1381,Z1381⟩,(R u70 Z1940 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z878,Z3841,Z878,Z878⟩,⟨Z1491,Z4152,Z1491,Z1491⟩,(R (R Z2222 u105 105) u123 123),Z2894⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3264,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1055 u69 69),Z3955,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1616,Z2424⟩,⟨⟨Z558,Z3469,Z558,Z558⟩,⟨Z1214,(R Z4024 u112 112),Z1214,Z1214⟩,Z1795,Z2662⟩,⟨⟨(R u71 Z720 71),Z3665,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1402,Z4093,Z1402,Z1402⟩,(R u7 Z1976 7),Z2785⟩,⟨⟨Z916,Z3878,Z916,Z916⟩,Z1514,(R u44 (R u42 Z2239 42) 44),(R u57 Z2925 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2973 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z928,Z3883,Z928,Z928⟩,Z1520,Z2276⟩,⟨⟨(R u71 Z310 71),Z3271,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1065 6),Z3962,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1624,(R Z2433 u112 112)⟩,⟨⟨(R Z576 u108 108),Z3483,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1226 57),Z4029,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1826,Z2675⟩,⟨⟨(R u71 Z729 71),Z3696,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1407,(R Z4098 u56 56),Z1407,Z1407⟩,(R u71 Z1993 71),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3110 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z972,Z3909,Z972,Z972⟩,Z1544,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),(R Z3311 u112 112),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z3978,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1655 1),Z2548⟩,⟨⟨Z613,Z3524,Z613,Z613⟩,⟨Z1306,Z4046,Z1306,Z1306⟩,Z1864,Z2691⟩,⟨⟨(R Z790 u112 112),Z3776,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1427,Z4125,Z1427,Z1427⟩,(R Z2062 u112 112),(R Z2830 u56 56)⟩⟩,⟨⟨⟨Z163,(R Z3184 u58 58),Z163,Z163⟩,⟨Z995,Z3927,Z995,Z995⟩,Z1567,Z2345⟩,⟨⟨Z450,Z3339,Z450,Z450⟩,⟨(R u71 Z1144 71),Z3996,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1720,Z2594⟩,⟨⟨(R u6 Z650 6),Z3582,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4063,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z1904 u69 69),Z2721⟩,⟨⟨Z849,Z3816,Z849,Z849⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4141 u112 112),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R u42 Z2142 42) u58 58),Z2850⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3237 u59 59),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z3944,Z1034,Z1034⟩,Z1587,Z2392⟩,⟨⟨Z507,Z3410,Z507,Z507⟩,⟨Z1193,Z4012,Z1193,Z1193⟩,Z1773,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3617,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1386,Z4081,Z1386,Z1386⟩,(R u70 Z1949 70),Z2761⟩,⟨⟨Z892,Z3861,Z892,Z892⟩,⟨Z1497,Z4157,Z1497,Z1497⟩,(R u44 Z2228 44),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 (R u121 Z2979 121) 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z3895,Z935,Z935⟩,Z1529,Z2287⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3280,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1073 6),Z3966,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1629,(R u44 Z2442 44)⟩,⟨⟨Z580,Z3500,Z580,Z580⟩,⟨(R u57 Z1234 57),Z4033,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1832,Z2679⟩,⟨⟨Z739,Z3721,Z739,Z739⟩,⟨Z1411,Z4103,Z1411,Z1411⟩,(R u71 Z2000 71),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3117 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z976,Z3913,Z976,Z976⟩,Z1549,(R u42 Z2330 42)⟩,⟨⟨(R u1 Z386 1),(R Z3316 u112 112),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1113 7),Z3982,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1673 65),Z2560⟩,⟨⟨Z622,Z3555,Z622,Z622⟩,⟨(R u122 Z1315 122),Z4050,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R Z1875 u5 5),Z2695⟩,⟨⟨(R u1 Z802 1),Z3784,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1439,Z4129,Z1439,Z1439⟩,(R u57 (R u42 Z2074 42) 57),Z2836⟩⟩,⟨⟨⟨Z190,Z3198,Z190,Z190⟩,⟨Z1001,(R Z3931 u56 56),Z1001,Z1001⟩,Z1572,Z2365⟩,⟨⟨(R Z473 u106 106),Z3372,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1152 71),(R Z4000 u112 112),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1741 u106 106),Z2613⟩,⟨⟨(R u70 Z661 70),Z3593,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4068,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1915 6),Z2730⟩,⟨⟨Z860,Z3825,Z860,Z860⟩,⟨Z1481,(R Z4145 u112 112),Z1481,Z1481⟩,Z2188,Z2856⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3257,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z3948,Z1041,Z1041⟩,Z1609,Z2399⟩,⟨⟨Z519,Z3425,Z519,Z519⟩,⟨Z1200,Z4016,Z1200,Z1200⟩,Z1778,Z2649⟩,⟨⟨(R u7 Z700 7),Z3632,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1390,Z4085,Z1390,Z1390⟩,Z1958,(R Z2776 u56 56)⟩,⟨⟨Z897,Z3866,Z897,Z897⟩,⟨Z1505,Z4161,Z1505,Z1505⟩,(R u44 Z2232 44),Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u44 Z3069 44),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z3901,Z945,Z945⟩,Z1534,Z2301⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3294,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z3970,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1636,(R u57 Z2496 57)⟩,⟨⟨Z596,Z3509,Z596,Z596⟩,⟨Z1272,Z4038,Z1272,Z1272⟩,(R Z1846 u108 108),Z2683⟩,⟨⟨Z758,Z3739,Z758,Z758⟩,⟨Z1415,Z4107,Z1415,Z1415⟩,Z2005,Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3124 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z3919,Z981,Z981⟩,Z1555,(R u42 Z2334 42)⟩,⟨⟨(R u65 Z405 65),Z3320,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z3986,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1694,(R Z2566 u58 58)⟩,⟨⟨(R Z630 u69 69),Z3568,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1343,(R Z4055 u112 112),Z1343,Z1343⟩,Z1884,Z2699⟩,⟨⟨(R u1 Z811 1),Z3792,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1452,Z4133,Z1452,Z1452⟩,(R u44 (R u42 Z2119 42) 44),Z2840⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3208 u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1006,Z3935,Z1006,Z1006⟩,Z1578,(R (R Z2381 u106 106) u112 112)⟩,⟨⟨Z484,Z3378,Z484,Z484⟩,⟨Z1158,Z4004,Z1158,Z1158⟩,(R Z1745 u106 106),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3602,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1378,Z4072,Z1378,Z1378⟩,Z1926,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z872,Z3837,Z872,Z872⟩,⟨Z1487,(R Z4149 u56 56),Z1487,Z1487⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2890⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3261 u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z3952,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1613,Z2420⟩,⟨⟨Z527,Z3445,Z527,Z527⟩,⟨Z1210,Z4020,Z1210,Z1210⟩,Z1786,Z2656⟩,⟨⟨(R u7 Z706 7),Z3651,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1394,Z4089,Z1394,Z1394⟩,(R u7 Z1971 7),Z2782⟩,⟨⟨Z905,Z3875,Z905,Z905⟩,⟨Z1511,Z4165,Z1511,Z1511⟩,(R u44 (R u42 Z2236 42) 44),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 Z3093 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z3905,Z950,Z950⟩,Z1539,Z2311⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3301,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z3974,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨(R Z606 u5 5),Z3517,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R Z1292 u58 58),Z4042,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1850 u108 108),Z2687⟩,⟨⟨Z771,Z3759,Z771,Z771⟩,⟨Z1419,Z4111,Z1419,Z1419⟩,Z2043,Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3179 u58 58),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,(R Z3923 u112 112),Z986,Z986⟩,Z1563,(R u42 Z2340 42)⟩,⟨⟨(R u42 Z437 42),Z3328,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u7 Z1129 7),Z3990,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1705,(R u122 Z2581 122)⟩,⟨⟨(R u6 Z641 6),Z3575,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1347 u59 59),(R Z4059 u56 56),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1892,Z2707⟩,⟨⟨(R u65 Z830 65),Z3805,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1457,Z4137,Z1457,Z1457⟩,(R u42 Z2126 42),Z2845⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3232 u59 59),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1022,Z3939,Z1022,Z1022⟩,Z1583,Z2385⟩,⟨⟨Z501,Z3385,Z501,Z501⟩,⟨(R Z1186 u56 56),(R Z4008 u56 56),(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1754,Z2639⟩,⟨⟨(R u70 Z677 70),Z3613,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1382,Z4076,Z1382,Z1382⟩,(R u70 Z1941 70),Z2753⟩,⟨⟨Z880,Z3854,Z880,Z880⟩,⟨Z1492,Z4153,Z1492,Z1492⟩,(R u44 (R u42 Z2224 42) 44),Z2896⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3265,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1056 u69 69),Z3956,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1618,Z2425⟩,⟨⟨Z559,Z3470,Z559,Z559⟩,⟨Z1215,Z4025,Z1215,Z1215⟩,Z1798,Z2663⟩,⟨⟨(R u71 Z721 71),Z3670,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1403,(R Z4094 u112 112),Z1403,Z1403⟩,(R u7 Z1977 7),Z2787⟩,⟨⟨Z919,Z3879,Z919,Z919⟩,Z1516,(R u44 Z2240 44),(R u57 Z2926 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
