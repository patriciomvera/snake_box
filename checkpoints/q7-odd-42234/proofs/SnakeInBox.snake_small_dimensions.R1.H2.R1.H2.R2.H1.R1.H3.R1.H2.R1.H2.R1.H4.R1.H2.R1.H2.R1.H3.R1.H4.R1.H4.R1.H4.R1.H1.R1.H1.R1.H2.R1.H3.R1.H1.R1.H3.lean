import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2477971 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 128655075131446) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 14832771277) (lf 4722911482203211497528)) (node (node (lf 10182728842672787832836) (lf 139653681234026) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 66524279136309) (lf 69825364451359) (lf 17249067257)) (node (lf 10805829783) (lf 68723839311917) (lf 62129454243913) (lf 15301640197)) (node (lf 100616656707747) (lf 106115691421881) (lf 69826572574823) (lf 1187930))) (node (node (node (lf 1237127) (lf 109964048269376) (lf 1237127) (lf 1237127)) (lf 62126769446953) (lf 16040714443) (lf 8255135803)) (node (lf 48930482233367) (lf 66524279021593) (lf 140752388325536) (lf 3244301)) (node (lf 106113677910169) (lf 139101174472877) (lf 128108608659657) (lf 10201653272)) (node (lf 57727649128487) (lf 9445602263833815416992) (lf 140203773452495) (lf 98966247473176))) (node (node (node (lf 1286277) (lf 136352864600136) (lf 1286277) (lf 1286277)) (lf 2213861519564692815892) (lf 1613973) (lf 1153060608667254972)) (node (lf 828750302635278472) (lf 136901614280873) (lf 4280131071041755430948) (lf 3195179)) (node (lf 1351717) (lf 69823350956063) (lf 130857723322570) (lf 1106010)) (node (lf 8560118009301034123400) (lf 1646665) (lf 974965) (lf 102265856147496))) (node (node (node (lf 1433759) (lf 16912449626) (lf 1433759) (lf 1433759)) (lf 31339772698647) (lf 1810525) (lf 1153061708313116862)) (node (lf 12684861595) (lf 105015911211163) (lf 4353927054535982596134) (lf 1089553)) (node (lf 125905692598437) (lf 105015911309471) (lf 130307900350669) (lf 10201735192)) (node (lf 7315267629) (lf 8560226109437932765320) (lf 8523817079) (lf 12080300084)))) (node (node (node (node (lf 1089541) (lf 139650191573046) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 15906611405) (lf 17181909176)) (node (node (lf 12147990677) (lf 138555109113976) (lf 12147990677) (lf 12147990677)) (lf 31339772715033) (lf 17114587295) (lf 141304224751809)) (node (lf 12819095707) (lf 106115557187765) (lf 57731273269289) (lf 15704342533)) (node (lf 127005875314855) (lf 106115691389089) (lf 69826572574767) (lf 15436226662))) (node (node (node (lf 40134926082057) (lf 126456722931776) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783081) (lf 1712209) (lf 4722929499901061333052)) (node (lf 88520954929301) (lf 101717107974297) (lf 6913040483) (lf 3211535)) (node (lf 10805813401) (lf 7084401006900703232156) (lf 128108608430249) (lf 12080701492)) (node (lf 3837174995301750325256) (lf 13758963909) (lf 1144045712428351662) (lf 109961363914776))) (node (node (node (lf 1679517) (lf 15301640278) (lf 1679517) (lf 1679517)) (lf 4279914870218672078868) (lf 48934106488855) (lf 4722938507100450308190)) (node (lf 50031738707987) (lf 136902151184537) (lf 130307766132933) (lf 3350935)) (node (lf 29140078370853) (lf 69823216672815) (lf 1941613) (lf 15436144742)) (node (lf 10994736874783114616866) (lf 3837319124235667931144) (lf 1007735) (lf 11275026472))) (node (node (node (lf 139273) (lf 15301738596) (lf 139273) (lf 139273)) (lf 4353710855362368028694) (lf 1810637) (lf 70927023841393)) (node (lf 14832378013) (lf 103366643761306) (lf 131407277777063) (lf 11275378728)) (node (lf 8412490009117514285188) (lf 140200551833775) (lf 139104127590605) (lf 12080783412)) (node (lf 11879686315) (lf 129206509478091) (lf 8523800679) (lf 128654940913716)))) (node (node (node (node (lf 1220741) (lf 12482986042) (lf 1220741) (lf 1220741)) (lf 12819226795) (lf 6375989319) (lf 8389615723)) (node (lf 47832447000599) (lf 35737953542169) (lf 14967087265) (lf 3162371)) (node (lf 14966841503) (lf 103916399665325) (lf 66527500738633) (lf 16643981317)) (node (lf 127005875364007) (lf 141300197728441) (lf 69826438324271) (lf 1187952))) (node (node (node (lf 7379454313395251101828) (lf 138551351017536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3691421747) (lf 12396716465226540220432) (lf 4722929496601989447740)) (node (lf 101715094462601) (lf 136902151184567) (lf 7181492323) (lf 3195157)) (node (lf 1335331) (lf 1564735) (lf 136904835670185) (lf 12483354682)) (node (lf 128105521160359) (lf 1026932878649892996) (lf 70926084202545) (lf 126454038577176))) (node (node (node (lf 385041) (lf 16643981398) (lf 385041) (lf 385041)) (lf 101716973625493) (lf 4353854988144777674774) (lf 4686022498755334094910)) (node (lf 6241361947) (lf 9150418326558640242840) (lf 129757943210180) (lf 3277149)) (node (lf 88255274378863047984037892) (lf 106115691405471) (lf 59930565189677) (lf 1106032)) (node (lf 102816082649251) (lf 110514274869385) (lf 811059) (lf 11275206696))) (node (node (node (lf 1187977) (lf 128658296356966) (lf 1187977) (lf 1187977)) (lf 104465954168982) (lf 16980353181) (lf 70927023743041)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 1071984270166769830) (lf 12214902838)) (node (lf 1368103) (lf 9371810785588751548574) (lf 1067481769849749676) (lf 12483436602)) (node (lf 11879686309) (lf 6241787981) (lf 7986798647) (lf 139650057355316)))) (node (node (node (node (lf 188423) (lf 12483166266) (lf 188423) (lf 188423)) (lf 16040583343) (lf 14966989007) (lf 8523833435)) (node (lf 86871620378758) (lf 66524279119897) (lf 14832771233) (lf 3293443)) (node (lf 35736342732825) (lf 139100906021021) (lf 66528037642281) (lf 17046741118)) (node (lf 8486322024707362447494) (lf 9445602264933595545776) (lf 131407411994831) (lf 16912621692))) (node (node (node (lf 9887797121271134814212) (lf 125357748158536) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3691405347) (lf 14027432137) (lf 140754468831452)) (node (lf 101715631349897) (lf 106115288703145) (lf 7181459491) (lf 3162407)) (node (lf 11208532131) (lf 69823350956091) (lf 1117020815994978472) (lf 13422878792)) (node (lf 6789194545579406164104) (lf 56630687948871) (lf 4169459615997977296944) (lf 138548666662936))) (node (node (node (lf 1695889) (lf 15435874394) (lf 1695889) (lf 1695889)) (lf 101167217803412) (lf 66526426882073) (lf 140203773386943)) (node (lf 6241361941) (lf 4501284810151336230954) (lf 1062977070777794724) (lf 3187075)) (node (lf 99517413499043) (lf 140200686117047) (lf 68727060930637) (lf 16912539772)) (node (lf 837765199746654370) (lf 128106595131529) (lf 8121131061) (lf 100067638165556))) (node (node (node (lf 1543675923) (lf 139653412798566) (lf 1543675923) (lf 1543675923)) (lf 1515577) (lf 52232909938767) (lf 70926621089857)) (node (lf 6375596055) (lf 68723570860077) (lf 66527500755045) (lf 12885991488)) (node (lf 56628540153895) (lf 4722659250934311747632) (lf 62129856929895) (lf 13422960712)) (node (lf 15906218149) (lf 13758980293) (lf 4722911483303528562744) (lf 12214517814))))) (node (node (node (node (node (lf 1335429) (lf 12214730806) (lf 1335429) (lf 1335429)) (lf 4228243499) (lf 15906513101) (lf 141303956185273)) (node (node (lf 99516339658901) (lf 16643981424) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558569) (lf 69825364418639) (lf 141304358969537)) (node (lf 12819112095) (lf 68723839311901) (lf 62129454243881) (lf 15301910628)) (node (lf 127004935774371) (lf 106115691421873) (lf 62129856897103) (lf 15301640209))) (node (node (node (lf 1368199) (lf 12885606464) (lf 1368199) (lf 1368199)) (lf 91880723694654925561987088) (lf 14966972615) (lf 2072701)) (node (lf 3246879172297385738248) (lf 94300641436780481776779288) (lf 1153043565163184288) (lf 3260685)) (node (lf 10805829785) (lf 139101174472861) (lf 128108608659625) (lf 11274616839)) (node (lf 3837174995301750325284) (lf 1613893) (lf 140203773452463) (lf 100065759117336))) (node (node (node (lf 1417349) (lf 138551887888456) (lf 1417349) (lf 1417349)) (lf 4279914871868140961828) (lf 14832672917) (lf 2089087)) (node (lf 828750302635262088) (lf 136901614280857) (lf 3984965149814424109092) (lf 3309867)) (node (lf 24741763391523) (lf 69823216705591) (lf 130857723322538) (lf 15301640199)) (node (lf 8560118009301034107016) (lf 44535120453701) (lf 1007733) (lf 105564391079976))) (node (node (node (lf 1695903) (lf 17046683738) (lf 1695903) (lf 1695903)) (lf 4353710855362368127014) (lf 68725718605901) (lf 140203706269886)) (node (lf 14832345243) (lf 104466222637226) (lf 4353900032388126785574) (lf 1187973)) (node (lf 125906229469349) (lf 140200551866551) (lf 130307900350637) (lf 11274616849)) (node (lf 4094009381) (lf 1044945627757707400) (lf 8121147495) (lf 12080332852)))) (node (node (node (node (lf 172037) (lf 105565599039546) (lf 172037) (lf 172037)) (lf 12819243183) (lf 8707854109071898132676) (lf 16712007864)) (node (node (lf 810733705035423876) (lf 139654620758136) (lf 810733705035423876) (lf 810733705035423876)) (lf 66524279136297) (lf 139652943691934) (lf 17249050817)) (node (lf 14966579355) (lf 106115557187757) (lf 66528037642341) (lf 15704563818)) (node (lf 100617059360931) (lf 141300197744825) (lf 69826438324327) (lf 15704342545))) (node (node (node (lf 110512261243017) (lf 128655746220096) (lf 110512261243017) (lf 110512261243017)) (lf 106114751766697) (lf 62127843434569) (lf 4722929499901061201980)) (node (lf 84122774184073) (lf 136901614297269) (lf 7181475939) (lf 3244303)) (node (lf 12953329821) (lf 9298023808194401632412) (lf 136904835899593) (lf 12214255623)) (node (lf 3837174995301750308872) (lf 125907840344261) (lf 62129856946281) (lf 10201251864))) (node (node (node (lf 1679533) (lf 15435874390) (lf 1679533) (lf 1679533)) (lf 4279914871868140847124) (lf 531476438982516806) (lf 4722938507100450308158)) (node (lf 102815008792731) (lf 136901614182553) (lf 130307766132901) (lf 3178833)) (node (lf 55528894308389) (lf 69823216672799) (lf 62129722712165) (lf 15704342535)) (node (lf 102815948431523) (lf 3837319128084159971336) (lf 974947) (lf 125355600674856))) (node (node (node (lf 270353) (lf 136354743648356) (lf 270353) (lf 270353)) (lf 4353710854812276670486) (lf 2072797) (lf 70927023841345)) (node (lf 12684861589) (lf 104466155389082) (lf 130857454854342) (lf 12080021509)) (node (lf 8412526037914533249156) (lf 140200551833759) (lf 139104127590573) (lf 12214255633)) (node (lf 11611234469) (lf 13826097355) (lf 8523800663) (lf 12080513076)))) (node (node (node (node (lf 1351813) (lf 125356808634426) (lf 1351813) (lf 1351813)) (lf 16040452267) (lf 7449862223) (lf 8389615707)) (node (lf 47832446984211) (lf 66524816023605) (lf 17248805073) (lf 3187075)) (node (lf 8191210140627843104918) (lf 103916399665309) (lf 66527500738601) (lf 16644087928)) (node (lf 6715398561535624495238) (lf 141300197728433) (lf 69826438291535) (lf 16643981329))) (node (node (node (lf 237585) (lf 139650862661696) (lf 237585) (lf 237585)) (lf 3959857203) (lf 114912858317001) (lf 141304224653501)) (node (lf 88520954912905) (lf 101717107875993) (lf 6913024067) (lf 3277089)) (node (lf 2617548835) (lf 35738356244535) (lf 1117020816129425576) (lf 12885426183)) (node (lf 128105521160357) (lf 1630279) (lf 70926084186161) (lf 128653061865496))) (node (node (node (lf 647185) (lf 16912449622) (lf 647185) (lf 647185)) (lf 103915996881045) (lf 531476438915268630) (lf 141304358887647)) (node (lf 2214830101) (lf 9150449853405433495704) (lf 129757943210148) (lf 3318163)) (node (lf 95119098552483) (lf 140200686117051) (lf 68726792478797) (lf 16643981319)) (node (lf 129204361715875) (lf 114912455614601) (lf 549504033510670386) (lf 136350717116456))) (node (node (node (lf 1319057) (lf 15435956326) (lf 1319057) (lf 1319057)) (lf 101167352037526) (lf 16980353229) (lf 70926889590897)) (node (lf 1302559) (lf 33539064504365) (lf 130857387475110) (lf 12482723845)) (node (lf 56627600613411) (lf 9371810785588751483038) (lf 1135037413930401964) (lf 12885426193)) (node (lf 12685025453) (lf 6241755205) (lf 7986667575) (lf 102266795671606)))) (node (node (node (node (lf 319495) (lf 136351925076026) (lf 319495) (lf 319495)) (lf 8781505959783715651750) (lf 16040730831) (lf 8523833403)) (node (lf 100066162565254) (lf 35737953443865) (lf 17248788641) (lf 3350935)) (node (lf 10625473221738958618640) (lf 106115557138605) (lf 62129453998121) (lf 1105937)) (node (lf 8486322024707295297670) (lf 9445602264933595545760) (lf 131407411994799) (lf 17046683665))) (node (node (node (lf 1286289) (lf 126457259802696) (lf 1286289) (lf 1286289)) (lf 3691405331) (lf 941365585509941392) (lf 140754468831420)) (node (lf 720660063086346376) (lf 106115288703129) (lf 1876069) (lf 3211559)) (node (lf 11476967587) (lf 35738356211759) (lf 1925227) (lf 704519)) (node (lf 8560118009301034123428) (lf 127007486189767) (lf 4722875450107926020144) (lf 139648178307096))) (node (node (node (lf 1302663) (lf 15704342618) (lf 1302663) (lf 1302663)) (lf 103366241058964) (lf 66526426767385) (lf 140754603065566)) (node (lf 6241624093) (lf 4501284810151336230938) (lf 1892455) (lf 3219847)) (node (lf 125905692565667) (lf 140200686117039) (lf 68727060930605) (lf 17046683655)) (node (lf 1053937981860438178) (lf 128107132035209) (lf 8389566565) (lf 102266661453876))) (node (node (node (lf 1220629) (lf 15704391786) (lf 1220629) (lf 1220629)) (lf 35737953558581) (lf 69825364451415) (lf 141304359002361)) (node (lf 6375858207) (lf 68723570860061) (lf 57731273498697) (lf 13422862408)) (node (lf 88858040197222780681601030) (lf 4722659250934311747616) (lf 69826572574827) (lf 704529)) (node (lf 15906349229) (lf 14832738507) (lf 4722911483303528431672) (lf 12214550582))))) (node (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 14832738501) (lf 17181909224)) (node (node (lf 10537345173) (lf 16912449648) (lf 10537345173) (lf 10537345173)) (lf 35737953558553) (lf 69825364418591) (lf 17249067201)) (node (lf 14966595743) (lf 68723570810925) (lf 66527500755017) (lf 15435874309)) (node (lf 100617059377319) (lf 106115691421857) (lf 62129856897071) (lf 15302008932))) (node (node (node (lf 1630343) (lf 12885639232) (lf 1630343) (lf 1630343)) (lf 91882494649641645491191824) (lf 16040714439) (lf 70926889492541)) (node (lf 3246879176145877778440) (lf 106115288719541) (lf 140752388227232) (lf 3326221)) (node (lf 12953329823) (lf 139100905971885) (lf 136904835915977) (lf 11275395112)) (node (lf 3837138962656239321096) (lf 55530236715075) (lf 1076488969238724782) (lf 102264782405656))) (node (node (node (lf 1679493) (lf 139651399532616) (lf 1679493) (lf 1679493)) (lf 4279914871868140961812) (lf 14765555860) (lf 70927023726655)) (node (lf 50031738724379) (lf 106115288604825) (lf 4280113054993776934948) (lf 3178801)) (node (lf 29139809902627) (lf 69823216705583) (lf 129758144315562) (lf 15301927012)) (node (lf 1400875) (lf 48933703852103) (lf 958563) (lf 109962437656616))) (node (node (node (lf 1695919) (lf 126459138850916) (lf 1695919) (lf 1695919)) (lf 4353710855362368126998) (lf 68725718605853) (lf 2105473)) (node (lf 10805813397) (lf 104466222637210) (lf 4353927054535982366758) (lf 10201636888)) (node (lf 125906229502117) (lf 140200551866543) (lf 139104127639757) (lf 11275477032)) (node (lf 7315365933) (lf 1044949476249747592) (lf 8121147479) (lf 125356405981236)))) (node (node (node (node (lf 303109) (lf 109963645616186) (lf 303109) (lf 303109)) (lf 16040468655) (lf 5436465223) (lf 140754200363192)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 14967087313) (lf 17249018049)) (node (lf 12819095703) (lf 106115557187741) (lf 62129454227529) (lf 917509)) (node (lf 127005338427555) (lf 141300197744801) (lf 61030076833839) (lf 15704662122))) (node (node (node (lf 6198790635083801870468) (lf 12885819456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 797232803100295312) (lf 62127843418185) (lf 4722929499900524331068)) (node (lf 101715094462613) (lf 106115288719529) (lf 6778806339) (lf 3260687)) (node (lf 12953329817) (lf 9298010295745849426076) (lf 136904835899561) (lf 12214919222)) (node (lf 101716168335525) (lf 15369576645) (lf 70926084202605) (lf 10201284632))) (node (node (node (lf 918828892453732484) (lf 15704342614) (lf 918828892453732484) (lf 918828892453732484)) (lf 103916265447589) (lf 531476438982516758) (lf 4722938507100450177086)) (node (lf 10604478619) (lf 7084382990303170461848) (lf 128108474179749) (lf 3342673)) (node (lf 55528894341157) (lf 106115691405495) (lf 68727060930667) (lf 15704580202)) (node (lf 129204227498147) (lf 3837319128084159954952) (lf 1007715) (lf 126455112319016))) (node (node (node (lf 401425) (lf 138553766936676) (lf 401425) (lf 401425)) (lf 101717107859607) (lf 1810589) (lf 70927023808625)) (node (lf 14832345237) (lf 1548349) (lf 130857454854310) (lf 12080685108)) (node (lf 8412526040113556504708) (lf 7084410014100092207262) (lf 1135037413930598604) (lf 12215001142)) (node (lf 12684992683) (lf 15705161931) (lf 8523800631) (lf 136351522422836)))) (node (node (node (node (lf 1613957) (lf 126456320278586) (lf 1613957) (lf 1613957)) (lf 12819226791) (lf 14027448523) (lf 8389615675)) (node (lf 47832447049751) (lf 31339638497305) (lf 14966988961) (lf 3195139)) (node (lf 1318945) (lf 139100906021045) (lf 57731139051561) (lf 16912523388)) (node (lf 8486285992611741450374) (lf 141300197728417) (lf 69826438291503) (lf 16644186232))) (node (node (node (lf 368657) (lf 13422477384) (lf 368657) (lf 368657)) (lf 3557187603) (lf 14027448525) (lf 141304224522429)) (node (lf 101715631349909) (lf 136901614297257) (lf 6913024035) (lf 3178789)) (node (lf 3422871587) (lf 35738356244527) (lf 1049465172316979368) (lf 12886007872)) (node (lf 128105521225897) (lf 56630687899719) (lf 4722875450107926216784) (lf 10201464856))) (node (node (node (lf 9961593105864873607174) (lf 17046683734) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103366442524836) (lf 66526426882121) (lf 141304358887615)) (node (lf 6241394717) (lf 9150449853405299277976) (lf 127558718357668) (lf 3285391)) (node (lf 99517145063587) (lf 106115691372719) (lf 68726792478765) (lf 16644104312)) (node (lf 129205167055019) (lf 128107132035269) (lf 8389599349) (lf 138549740404776))) (node (node (node (lf 1450129) (lf 136354877866086) (lf 1450129) (lf 1450129)) (lf 855785096552431766) (lf 16980353181) (lf 70926889590849)) (node (lf 2214846487) (lf 33539064504349) (lf 1908841) (lf 12483338298)) (node (lf 30239724216359) (lf 9371810785588483047582) (lf 1135037413527748780) (lf 12886089792)) (node (lf 15906250925) (lf 7315628109) (lf 2039929) (lf 105565330604086)))) (node (node (node (node (lf 581639) (lf 138550948364346) (lf 581639) (lf 581639)) (lf 1450033) (lf 13893198023) (lf 8255266907)) (node (lf 1253401) (lf 66524816023593) (lf 140752388325584) (lf 3178765)) (node (lf 10625612834976808796176) (lf 106115557138589) (lf 66527500509225) (lf 1187975)) (node (lf 1384489) (lf 9445602264933595480224) (lf 140203773485263) (lf 17046839422))) (node (node (node (lf 1417361) (lf 128656283091016) (lf 1417361) (lf 1417361)) (lf 1482805) (lf 1810629) (lf 140754468700348)) (node (lf 828750302635278484) (lf 136902151184565) (lf 57731139264549) (lf 3227943)) (node (lf 11476983971) (lf 35738356211743) (lf 131407546245323) (lf 1106006)) (node (lf 8560081976655523119240) (lf 113263121064070) (lf 4722875450107657584688) (lf 98967321215016))) (node (node (node (lf 1433735) (lf 917594) (lf 1433735) (lf 1433735)) (lf 846777897163456660) (lf 1549304248486395928) (lf 140754603065534)) (node (lf 10805813403) (lf 4501275802401721630746) (lf 61029808365607) (lf 1105925)) (node (lf 125906229436579) (lf 140200686117023) (lf 68726792429613) (lf 17046757502)) (node (lf 1053944579064430763) (lf 1044949476249747652) (lf 8389566517) (lf 105565196386356))) (node (node (node (lf 29138736029715) (lf 136355146301546) (lf 29138736029715) (lf 29138736029715)) (lf 31339772813353) (lf 52232909938719) (lf 17249067261)) (node (lf 3468267126628559306774) (lf 35738221977645) (lf 57731273498665) (lf 1089622)) (node (lf 88859811084653856798556166) (lf 4722659250934043246624) (lf 62129856929871) (lf 1187926)) (node (lf 8707709976289488486564) (lf 15906480331) (lf 4464643554372395663416) (lf 125356540198966))))) (node (node (node (node (node (lf 10872733828) (lf 138550679928886) (lf 10872733828) (lf 10872733828)) (lf 11879702699) (lf 15906480325) (lf 140754200363192)) (node (node (lf 12147957909) (lf 17046683760) (lf 12147957909) (lf 12147957909)) (lf 66524816023607) (lf 17114587343) (lf 17249050873)) (node (lf 10671579287) (lf 68723570810909) (lf 66527500754985) (lf 15436128358)) (node (lf 127005338443943) (lf 141300197744829) (lf 69826572574799) (lf 15435874321))) (node (node (node (lf 1122313) (lf 125357211287616) (lf 1122313) (lf 1122313)) (lf 91882494649641645356941328) (lf 16040845519) (lf 4722929499901061333084)) (node (lf 3246879176145877762056) (lf 101717107974313) (lf 140752254009504) (lf 3162383)) (node (lf 106113677893785) (lf 139100905971869) (lf 136904835915945) (lf 12080021511)) (node (lf 3837174991453258285064) (lf 55530505183301) (lf 1144045712696787118) (lf 105563317338136))) (node (node (node (lf 1417373) (lf 737366) (lf 1417373) (lf 1417373)) (lf 4279896855820162596884) (lf 52232775721031) (lf 69826438225983)) (node (lf 50031738740763) (lf 136902151184553) (lf 4280131071041755185188) (lf 3178809)) (node (lf 55528894275619) (lf 69823216705567) (lf 130857655943338) (lf 15435874311)) (node (lf 58827831877675) (lf 48933703852101) (lf 958515) (lf 11274993704))) (node (node (node (lf 927837191354318982) (lf 128658162139236) (lf 927837191354318982) (lf 927837191354318982)) (lf 4353683833214512447510) (lf 1567303803656044572) (lf 70927023841401)) (node (lf 12684894365) (lf 855787295844155546) (lf 131407277777095) (lf 11274616837)) (node (lf 6641602578041397330052) (lf 140200551866527) (lf 139104127639725) (lf 12080021521)) (node (lf 3984766962290204688420) (lf 1044949476249731208) (lf 8121147447) (lf 126455917625396)))) (node (node (node (node (lf 1122437) (lf 12482953274) (lf 1122437) (lf 1122437)) (lf 11745452199) (lf 6376005711) (lf 8523849851)) (node (lf 47830836387863) (lf 35737953542185) (lf 17248805085) (lf 1157564759124410560)) (node (lf 14966579351) (lf 139101174472891) (lf 62129454227497) (lf 1089648)) (node (lf 127005875298467) (lf 106115557171361) (lf 69826438324303) (lf 917521))) (node (node (node (lf 7379382255801213173892) (lf 136352327729216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 864788446912544912) (lf 12396576851988690042896) (lf 4612235521360850026556)) (node (lf 101715631349911) (lf 106115288719513) (lf 6778806307) (lf 3326223)) (node (lf 7084274890716363292816) (lf 9298023808193998979228) (lf 128108474212521) (lf 12482723847)) (node (lf 97318121824393) (lf 15369609413) (lf 62129856946225) (lf 125354526933016))) (node (node (node (lf 253969) (lf 917590) (lf 253969) (lf 253969)) (lf 103916265447573) (lf 531473140380385302) (lf 4722938504900890050622)) (node (lf 12483543195) (lf 9150449853405433594024) (lf 130307497435301) (lf 3227993)) (node (lf 88253503491431971867082756) (lf 106115691405487) (lf 68726792478821) (lf 917511)) (node (lf 129205167038635) (lf 128106595147973) (lf 1007667) (lf 128654135607336))) (node (node (node (lf 663569) (lf 139653278580836) (lf 663569) (lf 663569)) (lf 104465954168998) (lf 16980353229) (lf 70927023808577)) (node (lf 14832607389) (lf 35738222026805) (lf 127558852591782) (lf 12214255621)) (node (lf 8412526040113757855876) (lf 9371810785588751548590) (lf 1135037413930598572) (lf 12482723857)) (node (lf 15906218155) (lf 5436448837) (lf 7986798679) (lf 138550545711156)))) (node (node (node (node (lf 73735) (lf 128655343566906) (lf 73735) (lf 73735)) (lf 16040452263) (lf 14027448519) (lf 8523833451)) (node (lf 100615985504407) (lf 66524279119913) (lf 17248788689) (lf 3219847)) (node (lf 35736342749209) (lf 139100906021037) (lf 66528037642313) (lf 17046683653)) (node (lf 8486322021408760414342) (lf 7121298999747529801888) (lf 140203773485287) (lf 16912449553))) (node (node (node (lf 630801) (lf 13422510152) (lf 630801) (lf 630801)) (lf 3959873587) (lf 14027448521) (lf 139104127525053)) (node (lf 101715094446217) (lf 136901614297241) (lf 7181459523) (lf 3227941)) (node (lf 6644097059) (lf 35738356244511) (lf 1117020816129196200) (lf 13422362631)) (node (lf 128104984289417) (lf 56630687883331) (lf 4722875450107926216752) (lf 136349643374616))) (node (node (node (lf 1302673) (lf 15301640282) (lf 1302673) (lf 1302673)) (lf 103366442524820) (lf 48934106505241) (lf 141304358756543)) (node (lf 4093878293) (lf 1531963) (lf 129757741613220) (lf 3252619)) (node (lf 125905424130211) (lf 106115691372703) (lf 68727060930661) (lf 16912449543)) (node (lf 129205167022243) (lf 114912455598217) (lf 8121131109) (lf 139649252048936))) (node (node (node (lf 1712273) (lf 138553901154406) (lf 1712273) (lf 1712273)) (lf 104465886920854) (lf 1826911) (lf 70926889525313)) (node (lf 4228128799) (lf 68723570860085) (lf 62129454243941) (lf 12885426181)) (node (lf 56628003282983) (lf 1581121) (lf 1957999) (lf 13422362641)) (node (lf 12684992677) (lf 14027432139) (lf 4722911483303528562776) (lf 109963377180726)))) (node (node (node (node (lf 1122439) (lf 139650460008506) (lf 1122439) (lf 1122439)) (lf 62126769446957) (lf 14966972619) (lf 8255266875)) (node (lf 18143619768341) (lf 66524816023577) (lf 122060556337312) (lf 3195149)) (node (lf 10805829789) (lf 139101174472885) (lf 136904835916005) (lf 10200743943)) (node (lf 26940786663461) (lf 9445602264933327044768) (lf 140203773485231) (lf 92369177608216))) (node (node (node (lf 1679505) (lf 13422690376) (lf 1679505) (lf 1679505)) (lf 33538930286629) (lf 1810581) (lf 139104060407996)) (node (lf 828746454143238280) (lf 101716973658265) (lf 4280131071041755430980) (lf 3162411)) (node (lf 93469629776035) (lf 69823350956087) (lf 131407546245291) (lf 737287)) (node (lf 8560118005452542083208) (lf 126457663250566) (lf 4722875449008145956912) (lf 100066832859176))) (node (node (node (lf 1695879) (lf 16643981402) (lf 1695879) (lf 1695879)) (lf 1499191) (lf 52233044189211) (lf 140754602934462)) (node (lf 10537361557) (lf 103916399583387) (lf 4353927054535982596166) (lf 1106053)) (node (lf 99517413531813) (lf 105015911309487) (lf 139104127639781) (lf 10200743953)) (node (lf 3288703013) (lf 936859236700815496) (lf 7852564533) (lf 109963242962996))) (node (node (node (lf 29139004497941) (lf 138554169589866) (lf 29139004497941) (lf 29139004497941)) (lf 31339772813337) (lf 69825364451407) (lf 141304359002305)) (node (lf 10805829787) (lf 68723839311925) (lf 66528037642343) (lf 1089626)) (node (lf 88859811120685952352403462) (lf 4722659249834531618848) (lf 62129856929839) (lf 737297)) (node (lf 3288719399) (lf 14027432133) (lf 4722911483302723125304) (lf 126456051843126))))))
set_option maxRecDepth 524288 in
private def p2477971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ac3cc846113f20d4c3b88615118a18ac3b482ed057a28b24fcca21007e1e54341807500e60e7417689cb08d61e644ddc461136328ac315403f8f22272c23587990efa175401f87751376287c4fc87610bca01d403889f50bee0a3415084f509fe1db44d88764945b01d403983970cae0e824fcc9bb007e1dd4039807113f1287e039807108b21d844fcc0870576030a4ddc9bb0ed1231630a88c4937711ac3cc85d50efa1e444e58a2113ea09e424789ba936326c43c449f58bca01dc0388925114a17e422a878509ea287a3c6c29f13f21d8404389f4807f11ac3cc85d50f22272c510846100b200fc48f8771145a189c31585490a9a0bb43c68a2f14630fac2a04a2f8cb227ce4f982e4945b11ac3cc8a2b8c261e02497c287125d247e30a891e94531754513c4591249272e235879913961e5433987909447152431749cb8cca182423587990efa288c2f989ca944b052c0d34a238cca18143be84771446272e3b682b11395288e3328a231397272c3ba4a2384f20b1c49d82c90eca1da43b082310122288c3bc85250f1205e41334a238122115c2264a2180b2015c2454a1f91fa1de250ec7910aae189a50dc087018528664aa8788942f19ac50ac2ff0bba18aa509c5790962137a508c3ad114a1e12507c2310485283619885770cb90b3e167808705a5282e2ef814b11d528260a585df0485281e0a584c493db185c4f64a058462174a501c67112e128060a5824293ff08841bc49fd8296130a4fdc5ef137927e6039807104f20a7c0608760919b17cc46649f7844206a24fac07300e2015c38e809901360aa406149f380ae00ec06649f1844216da4f7c54f098127b62bd864893d712ac2a584c093d30ac43b649e78a1617fa4f2c18f09e5278e0c784ee9183175c46049e18ae218fa4efc58b09bd277611b826493b70aac12a49d98bae178c27c85f693af0cc41a1839d061e1dc24eac58b09c1274e2bb84e093a3063c09f49cf866609924e6c54f0c51272e33b87909393187c30046958db61a5234fc69f00a926ee03a807305260a044dd8774938f01fc12249c585de0dea4e1c5e30bf92706149823305de22e24dfc52909d51a7634e8038918b0bdc31546938d2623124dec3b5089526ee3b689b986b20e7a4dbc54d0c4d26d62a784be84db04e413682589367183c31549b1855a26be0c481c0921b0c8c48649ad88060ffc26849ab855a09ba4d3c9a7135311bc2b48638934f24744d149a5825611c425049a38c7218ec238890c91b323641f549a18cb6197c1ae88e08a2b14544d087c50a1e20e24d0c51b0a1a1f2a28ac51510d1267e26a87028a2b20fc28a87d0933b0d6432f499b858a04b40604999863e095a4cbc3bb09d52656042846d0889253e22a894e8933126422249938c3225c24c8c18104e5263e28285f6931b186c326498b8bb217e24c4c4f50bf1261e2f385f8930b17942fc49838a3a17fa4c0c17104c525fe0fb804c92fb144c2fc497b867e192a4bcc5190bf125de161860892eb09e43044973867e098a4b8c5ed067e19324b7c47b12db0ce4326496b864a18ea4b4c5e5096213fc1da84de92cf0a64495496586120952357c5170bfd1a6e02a869b0d5d258e119890491e317744784961866219324abc5e912ad257e155860a92bb0c5431f495b8a0e17e24acc31f0c79255e2c9864892ab1604324495385fe0dea4a8c3ad09a1253e2f285f692230d64488494d8b02252e25484de898f12a427144c3898617142634949869a09c24a3c18909d925161b182e4928708840d549418b42196a49fc21500cd24f6155860892770af430449398baa22a249bc5810c9524d61d684d4926708dc13149318a62240a497c5e70cea24b62ea85fa925717642fd49298b0e1922493c31f054a0e6a492c5e50bf5248e23d864c92430aac138491f85e218aa48ec56b0099246e2938919858e181a48bc68d0c09245615e860692270d4c45d4911854a09c2487c507034d2436190804c92170a9c13949098d121822483c6870c112416006800b048d240e160860a9203175c2fe46bd8bae1312125c6d70d79090612085c7049523fe33f863891fb0eb41f348fb8a3e181247cc55f0c7511e62f784790772112a47bc2ab04e523d618f863a91e717642fe48f184660bdc12148ef8cce17e2476c23104fa091a475c4a9098123a6340860891b30fec46c48e1884a2382473c5a3084a019a472c1d70a8d238e2f0864a91c3086403348df8bba0bfc335862891bb074417545cd89ee17342e488db82f2138246cc3fd0c7122b6456800091af0a1c2fc48d58282135a469c07b048d23460488264919f05e413148cd81221132465c2871151232618c88bc8d53150c2a381fb07fa013234fc6a90d2f00e434b869e918f15e427048c58d220002461c00100721a4436c869c9183142c26048bf850e229245ec5670aca013245dc30905c922e62ec8242916f13fc2fb48b58bda0d0c32548b38aae22c617f8628915f17bc26f48ad80aa1a5436d86a891571aa402a4601846e174a2ffc6010b8217fa454c4ff0bc617e2453c18909dd22962eb88a38a1617e2450c15504b1227e3f384ff0fd5227614987f491371fd444cc29d0f7d225e3fb84550ff1225644987f505261f62449c281050e1f72448c88f10d621d427b8882911f223c43284ff10d1223e27c850b10e5) (ReplayFast.packedGroup 6 0x1b74003405f80be001a010c021000d00e6364803880031b4c00040558daa015234cc6d50d311ae636b86ce8d6f1b5c35b46b18db61b02356c6db0d611a9636c86be8d471b6435c40558d5a015201cc6a500711a8635080388d331a8c01c40018d320002575c4ff09ea141c3e881630a0a24d441f4ae98ce622924d0c025134122ce2ed88b28d2300343484ac98bba2b22545c5ed15152a1e2f08a86950b17cc54249cd8bb627324b4c57912d123be2f088ee953b0b2c55c4a7d89ee2a72537c02514f90dc62908370923314b448c4a0b855e29ba462c5dd1189269627e8a0a91cf1a2c4d24227804a239a112c06d044904760368226823701ac08e408180d6046a005c00b0101088e0368222829f00340a74151801a05420bec01b02f905ee00d817a82ff006c0bf442f80de10ba218c06f0861237e30788de956b07ac55a4ae58d122aea03ac07515c92a8e15c8aa2877f00941df43bd804a0ef2018c01f006110ee03b843a81170044045422d80ea08b2097c073025d00b600f802c805f007c01748e1804a238204cc0210131066601181988327008c0c9409b8042026a117c075045d05be009816e832f008c0cb419b8046066a0cac02303290ec600a83b082db004c0b64169802605a20b5c01302d5059e009816695cf14b43054691895212cc25a800102a21a4436c86b495cb07a41174ae380960cba570c12d094d112e1da847b08952b7e09383a095bb17644544adb8c1e192a56cc477093d2b5e01580c295ab14fc2694ad388f61922568c0dd07352b3e08582e48d4f1a9c02a4acd83de076a565c3070c552b2603f83070489036606c8244958f1844562c54d0c512ac611885f301222ac2561c5570b692b0630786288d2b1a540004abf83aa0b8a55eca790c792aee187863a957314c43064ab7825a0e7a55ac13b02d92ace09e82e2956309fc1334aaf80560302556c439093d2aae0eb82e2931f11544c74aa988aa17da553c52d0c0d2a962ab86289547058c4b24aa18756134254fc2eb05c60384354456f8abe150a2b6c56d009615ba54ec4a90bd216042704a9b831209ba54cc50f13e122d645a864b152f0ce43fa4a95952a17b42f98854952b1fe42f58808952717942f387f8952321e42f5884a951f063c13b4a8d8092011c2b84371877613ba1b7c37100c20dba545c34b151312143264a878cda17e2542c0911507115c2274a8184420ce41bc4a7f85c60ba41b080cc94fb0d844704a7b8426076a53cc46f08e2013253bc391070e09ba53ac04900960ca2539c11106e529c62a685b494df0d5c536c09704e129ae2f88a698962174a4ebc31f13ad299e25884e094cb08dc199826294c708dc2f888ce927f008c49f4a618be2174a52fc23304621fca52ec4a9095621c24e4c5f31391296e0a584c08d4f1b643534a598466174a52bc07b014529562eb85f694a708cc1214a5186c609da225c5ef0895293e33d865a949b08c44684a1f8c22287a525c60f0c4d292611085be948f13dc25f4a4584a21352521c5e90c95290630d88b4947f1a0c3044a1f8a9e189a50ec60f1429286630b864a93e7165c32d49e98aee16d201dc46b0075275e18a836c929b01d40398331129a27a41cf494d80ea01cc4eb478d89ee17a44a6478585261e3201dc03d00ee01cc25286650f021e64309803b0f0a176c2308a1c9363060c27648fd866209ba3c4c51f09d91dc622d85fe807700f403b8073094a1df401d803f8bca17ac3ca86810f3900ee01e807700e611ac25286650f32118401d879d0d021a1401f87950eea1dc42ea891e807700f403b807308d612943cc87810c261df423d87890cca118431582ed00751e2633285d50bba1e543b489b10f221d843c487790a5623f23c4c457119a1db4155860b0a3e286201dc77d007a01dc039846b094a19943cc803b0eea1a343c887950baa1e2447785f708aa287c3bc876911fa0a5c4f9478989ea145c47e877880771df43c0847b007a01dc039846b094a19943c087990c26015c01d864d06620ce43c48770947b01dc03984a491fb01dc03888fc94771a1c302478d8f1a1da251cc67d094928de0b18a358a461352519c3390c9528be1198244945b12ac26046ab8d5601524fcc3b5089d27d628b85f693e714bc3b249bd868619324ddc67f133900fe01f83630eda0d4c3ba86650f321a043ca8791050e17544fa877c936f18444db403f807e27ca3c4c0cd05c900fe31a82ed0cca1a043cc87950baa26ea01ec48f0f121db401e803f127a1e5201ec7890eda27e4510846b00ae00f401d8769065e26f43b889cb819a25124dec46b0f3227e43ba85dd1396118448f4789891e1e224d8c07300e20b0c50d4789807e1e5430289b108c211dc3be846b0f32272c01f879513f21dd451687910f1226f43b44a2b828213024dec9b1007e1e543be847714551e2617f823104f626f43b28789048526f62968a328f1317cc0a58a350f0a1de428f89bd0f1126c623084770efa11ac3cc89cb007e1e544fc8775145a1814517876112ee1da417f89b0946b14ac519c7850aae18c2517c77d007e1e543c889cb08d61e6423084570ef214ac3c287810aae184c3134a2d8bb617743c28769145618144bb852b0ec2115c3bc4a2b92ee28aa4fcca21007e1e5423587990d0627e42ee893b0ed128ae466876093f3288401f87951396)) (q (ReplayFast.packedGroup 6 0x2ebc5a748f991f228f62af8013002a135a01ec03d14792da6008801508d6111201ec07300ee00f42534af1910620fc14b8b689347268c5e98bdf17662f6a4d1cbd515e211dc5ec8baf0e261e544448b3511ce2f8c4358afb0296268c4f5887c966b11ec42f49a393462cd25f2c46b0c792f8e47386fd0efa1cd258ac01d0032113a578cbd517c62f4c30d82d717ca2ebc3db812d0f2a1c4c326864913da2c54198857710fa0abc1cd839f06461aa41038af0807310bc01c86cc91f323e4191873497cb2f9430d86490af62d3a5f2c29512f12f8e30d8883110a1934387879106620d0c4018be30f6a04b4157839b0642243453c8439094d2f8e5958bd788b2213a5eacbd717aa2d965f18bdf12f220bc19c8b6497c72f7c4418b69107d2f6e5ef896d17b62f8619c8bdc92db186c4b6882c97af2f5c5ea868f17662f7e14b828f105d2ece5ec8bdf0c36192c2bb857b0b0225e4417887d10ea1d645d9886a97bf0ce45d7882e97bb0bbc4ff4bdb92f220ba5ecc84f08f621725ebc61b17ae19325b2c82f05de2d925ebc33917aa20bc597897910592f563458bd391122ebc4424bd18b12192a5e7c2f9179b156c3144bcb8a3e134a5e4c17912652ece2af85211766150a5e3c3f907612f1659785f8978714844a84bc18a5624d25dfc8c508bf08cc22f82da977b0e8c1e44bbb92522d425dcc4f50c152ede28f860a88a3007400c8450976b0ce44c649c7852a271c5c0869696b30ce4179c2ef16b1092611982f304912ece3a284d2976321f4255886a975f0a5c4bc4bad831609ba5d5c0df0115036611980d885eb157c31f40d985ea03625d4c2ef05b52e9e2af84d6938f08cc17a89c68ed30d1c1a288aa87eb1da400286da81a308cc17b88c50c520fd45c08ba501a20b6a5d2c4670d321b425d1c0050da52e86002871a973f023405248eb8aae23aa124c14904912e761588608973711844624b998e662cec38f4b4b96961e8a5cbc4ab0fd12e563f585810fcd2e4e3f4857b0fd52e4625784ad0d292e3e4198333101106ae034806d03552e3637c88bd17092e2e2c0882897132dd42c0882c970f21a42bd8866970b20ac2bd882c970714ac3024b8185e605245294b7f8ac6135a5bec14b14a52dee45e863a96f315ec5204b778b022902588c60916962ddc1648b1096ef26f43fa4b75904e147c4144b738df21dd4415863b0c7a2dc623a88bc96df25b43e14b6d8f0e1d1c34f4b6b8a3a20e20b9c17702e622b25b4c51d0bf12d9e26a84d103f2059a5b2c7d316b2220a5b1c1ab035204cc0bf4b5b8abe2d6c53c863896c305e44ea4b5f90121d244194b5d90420ac43fb4b5b8ad618ec0f685430a8a108446c4b5984420a3c1bc4b57859218325aac42507792d4e28f84ea96a30d1c1a2869e969f1c4c3ca8b3f10f92d364de88069697182415882b70f4d2d2615b8608968f03244614b458e321e744408b3f10652d0e2928604968312ac2e94b3f966a11d44d1c473117a268a3c0c781000a1b2259ec4a9095621642cb885a96770b243044b3990de17ac4244b378c3618844314b358c7218f419188bc966721342cb884a96630bb45294b2f965e0a7414987bc965f1f0c14b87dc965b2cb414582970fb12cb63de82810f7d2cae14b85fa8eb30bbc3ac4b058c3618644084a97952e2c12594c41908460f92593c33305e20de2592c7c30a1e20b2591c1d7153d2c86044831d04ad2c7e58f87bf05421e8a58fc28d05161e7a58ec5f70bc2179c4044b1b8216033258cc3af09ad2c5e1098217027d2c56402881b137a222a589c86b0e5a21f23a6c065083e151c3a681d8962326f43d14b0f88ae2332586c423077d2c2e309861110b5275625885e913a92c2619c83430fe92a5e32689bd152d2c1e4de880313da20024daca5d13692c1640589710fe52bd657a887b0a9e21a24dec5ed13792c0e009801104b12c0630a860f103d2bfe087809895fb0ea41ef4afb8a1e14644354af980e200c257bcaf70f7e0a143cf4af785360a0c3d14af58a9a155c43340cf810a033c0784af38c2618544084af1845a07d40f4854295df021c05e4aed8c2a231431385570fc92ad6012802309e528c626b874582761d124c2c519130927360a588f0934f13dc3e6498f8ffa0adc3d748ef84b2095c0fb81688ebb1494305475984660a3c500475586660a0c1bc47518a56182a3a6c54103de151a3a4c5f10e811d160f581668e8308dc1998283119d1cf61d78a308e73178c4c747358d16269a398c67711651cb630889cc8e53175447740078e1e001a392c6fd0e691c8637c87308e3b1bc439647158e2a1ca238dc7130e491b8e38c87208dc31c2c38e46dd8df61c6a36dc6ed0db91b6637286da8daf1c1c36c46d58e061b5a369c6e90da91b3e37a86d28d931bfc36740678dc6019a360c6e30d911afe37086c0803f003c00f400980121afa36fc013156901d610380748063003c018402d801e00b2017c00f005d019e36f8066800b001403340078ea2001a39ac73d000d1cc639a80068e5b1cb400347298eb2001a392c755000d1c863ae80068e3b1d34003471b8e72001a36ec729000d1b6e39080068db31d2400346d78e8a001a36ac725000d1b4e39880068d9f1d0400346c98e3a001a360c71b000d017602e800680b7016c0034025804a001a011c023000d007e00f80068d7f) (q (ReplayFast.packedGroup 6 0x27fa60dc2210cee2c9a256c4ad095e1a4a60cc043001e004c0df81c3041208ba60bc1790be2138260ac2cb0c11304e33280030d1a1a0437c8719000e183c4594c118442303e2c085b6980f301c0034c0d85fe0912461c4ad095e230a500c2ff1401302e110875498131a3449d4c0787861b5a5fbc3b509622fda602c14b0a1e2d2a501c6191405300e13c8bf8980312a4457c3b5115d2ffe2ab800697fb15242ab84d70e052fee1428bf98be623425fbc579115d2fce0a68a2c97e3158c2b0804c97b70b0c5ecc08704ad22c62ee88b097ab17bc2274b9b8bde2e6a5dfc3b5150922b620b83be87730edc1dc88ac97770c94193804c92ff18ec31c84d301de25fa5cdc3b5173314242714b89862e0c6453c804d080e18e25bec1f716f92e0617f824296fb03841974b6f85ca07b41754b6582c6134a5b1c5db05fe0a3c0a58b4a8607177c5f94119860604641bf40398c52189c181830107e200e25a5c4c10ba2090a4a6c46b0c7218f40fd894d009a100c24e84a7071e2cd6082812e929b039c075894c96230aac47b826f06c20262564c36305c529f60b185630ac2095412c80eb0099271e2ed83050aba18a21e1c4a909ee17a42c083c309bd268e155826e8787183c33485810bd2192420883c3003a192c4d180fb09ee12a42ab85db17de16d435386cb097e10441f7842e8787160427b84a90cd2155c2ed85b5078612fa4d1c20514f9258e15d8964920b1a0c59d48c784ca0814133476583120ad40df473d80fa08d412246ff8a5e00ac1f146d18962231a35dc00500411ae609680c288ff11fc4ab40ab875a111405b80ab04e11ac60088015088916ae00880151345117e22d845710a10f360378069079a1dda124c47f0c91036623d884881a304b41cd40318dfe002c018861b0c9a09243e4403196ca00c2064c50b0f9500c63e8861b118a2f3c32487230dce1d8c2c380c90f91002e37f800b01b2117c01880d1051e09f413c829505ee186c3258aa50b561bdc5c4860a81a3258c06889cd0f061ab43c388fb0d1a2f843b946ad8a0605162c08bee80630ce41a1845f01b2051414a80310ee61d7c356876a80630ce414a86d106860ce435c82f70c3623143148bcf0ab200c423286b0828b03640a2845e8d63209423387fa828b0d0c19c86bb0d621ae417b861b118a18a45e781448def1a3459d45ab8f4e1a345a5445f81b216ac22f828f052a09f441687b510061ab63468b4888bf1e3c38680d185ee186c462845f01a1036630d864d01b21ab2368c7330d1a2e6206cc61b05ee18a42ab80d916b2186c4aa829504f2186c588860b0d1a2dd206cc34316b2036435dc77308ce1daa06cc61b05ee18a42ac88c5179e2d641a186b90d6203645dd46b98dde119c37b46b18e66119c39546ad8c3619342d5c3430672200c41684678d1a2e7222ec1f30459002e0058b3517b1092617b861b177d051606c855900631a645a886d108fe119a005cbdb0dfe1d940058031052e2142018c97910a1002e37f87650c36002c14b82950f6e04b4326800b052e0a543db87930ea61e54388827910be0d141a3861b0c92161c35586b9028a01ec06180bd006202341e0845d0899051612488c50193118c2328b508017186c326834511e205145c0823305ee091430d864913da161c2d58b6f001603243b4801d0032114a064c9790f25002e35686b103920b7406480c5001516ae30d864913da2dbc1198ac90b0e16042bb8345068e0bdc122807b170224144e6861b118a18a423084630a9216ac2d7844516da005455a86bb0e861e0c5a846bb97020d141a38233120a2db404e834306621cf44e38b510d76005c5b1473d8f161dac39e8a8f00c602625b7c97910bd1d96441829705ee2df44348233048a01ec3b2883f075a268e5cd84448ecb0a5c28e87288dff268c37f87d516ca1d92529c47b0f8d25d609684a08ecb1f4430d876516dd2536343846b088a129c250841907fe18141ea843a8ecb1a1c3b246ff9346253437f8bf117b21a1c4ba8a5317c2208a529c47b16b22092520c1fb06511bfe37f896d90a611ec43046ff92da1a345ce8a5317aa1bfc520857b17eb1a3401e884d17c72da459f4bd5807a1bc43fe8b3f0a1e2fcc40046ff807a11ec3fd847b148215ec42d86ff167d294e5ea868d173a00f4529847b17c615ec52087f897c7200452089170b02147c4384a5397c615ec52087fa92db1a345ce880304fa25b4434814b0d1a294c1768be492db11dc473870f0f221cd24a6c9a3129a25b45f8c88516b220c25c6c41d07792dce238863c92db25b45ac861b05ae1a1c32489ed0b0220a45a1803d08d62dcc31c8a75171a039c5a6c4a1094e106421d494d93462534346861b173a2d324a6c94d17e12fce0a589ea97e31a3430d8b9d160d2536346861b0c9a26f44a68b3f173a1bc25eac68d11f323e42af803b0c712f4e32489ed0b0221c2578c68d1705268e30d823313461f543e987d115e21f0c597833905de192c2bb857b0f9e22943e5855f1767150c0e282d895e3268c3ea8af116cb1f1c23d87c895e31f4434587658dd21d9459f89ed0f9d268e4d18b6513462f545788bd317662cd65d78b3510a1289600b801b144a1d0a5f7c06f00da16f25f6c61b068a2f4248ec56912392fae0d5814b0f052fa609682af07352f9e23584a097c723e442d4bb393da) (ReplayFast.packedGroup 6 0x7fc621801105da096c36d85d90de21b8451e871505fe0bdc39086cf069a0b8c172853f133e198c37e499f80822c6a37eca870e311bc602180450a762da42b946e582e209da2e7c00301421b4c0ff8c430bc608121c1c6150c51081662c85f883ff09e414b8c3a8143000c05086d703fe178c36d85d9040a1c841c18007133e17da2d5c5790b6d0e0e37e845907030e0c3724205800607fc36d85d901421b5c14988a9000d07fe0338011002606861538258826b08140d04133826a04cc12141a183fe0de2050c015002628d2033c0670de2000c2f9872480cf301c37683810df21bc40018067046e1b3c0d087150b56000c60386ed0de2019c11b86cf03421c5461980a083430044009831504b5028603385c70b9e301c3768011002618ac176825a80cf02840018c5b18ba1c6c03386650341019e05086f107021be419f80670e31317637883810df20cfc38c868100cd028662d83810df2000c0508b690b561c52610c4871841316e60386ed04f22c0a0d0cc070dda005400880030026096c0d085d50bae1c5438186b10c6e135a0d0c0110026301c3768259000617ec2fc81a10dd20afc4c0c6d908b21c920d0c51318861c0a050c0a113021c4a050c6f104ca098c60386ed07021be4008801304b60bb41bd8379014206842ff4c59800617546134981980e1bb41c086f90022000c009825904b60b0417686d306f2088438742fd846209ec4c041df85fa090c0ef8378939f08c413d89ce98af18742e94c5584320dd2033c3810df21bc4020800306620ccc32f865d0d9e121c244806698a717cc118827b067a025413241a1843a05c4007801309ea06840de86e8938b09ec19989c498a315ec50c44bd897a17e2511ca2309ad313e23b865a989b02fc06181010135312e293860a9893184c50a40679636019c623c21305d5301e5b483810df2000c38a86b108c21b243098a1507021bee37c85ab8cee1c3a1f0c6090c0a14b416643818006309c1f087130de20e0438c80030b561a3436c86c90c0a1bf423d8c07161e1bea603c01317821c0c0018525180d2ac60bc8ab0986f177431443e187c200440098c370dda0c2412d458f8b1e1a9a622c7291887005400984f509a903e62f6834b04ca03e43264bcd860a2f32216c42d0d3d0e0e1628382986f1bc41c087190e1e0a042ec85ed0cda30da1f0c00307c2309a61fc3430d7308dc5fc45ab85920e0a1f0c6f507021bc42d586ed0d720f8438946b98de20e042d586ed0e32310c33385d50bda00540088003002617e427a825905721b4c26a85130e0516ae38c80030d721c6c33385aa9867118435846b98d1a177411e87190bda000c30482c70da6001c334800a8707004400786b887031bc4008800300260e0c6198c450e2a311c198835306b60d740338c3f0dda09641c0825a987f000c37e85f308461bd430a85dd187e31243a686e0989308dc2e98263096205c42798706988f000c622871507061bc4623871b0bce310c2ea8c490cca30dc0034c4987061972623c6830cb931161c18c330cfe19741ad835d090e019a619c38318661bc261fc28104fe1c4c48286e4986730cc32d4c3d87121282619c00318661b6c332867f0d061c5438d80070bba179c6218c37933e17e2619c0110026096412d8c3307021982619c011002609641c8825a933f13d400a80130a16267a1c1c3830e170d7434284890cbd0c0e287830287c300440098c3c87071bc41c182130b3e168c38583e0957711ac31c48f58ce617542fc470b80061b5c619870b11ea30dc2bb8043002a01140098c3f1575310633988a8987f17c425880150006004c62284d50db613d46208713123230fa620c5f10bb229a21f0c6f10706084c2d1859f0e1623d461b83e091eb000c308861f0e2a311c36743e18e06000c36b86f114d6176c61343838de2010c0018067084e109420d85a10b3a066c0ed88f50006001c36b83e10e1615dc0218045186630dc1c18573188a310436d43e1802a003c00184f50a020f82620c0030dae12c432f85f10aee000c1988c410dd2246438d8c430bb2099426f85fd08921c92620c5f102f231041314c4786a60c3c1714c458022004c18f825a988709e41408c3a988309e413e8c3b96061bb21c1c5f10962005400780030026136427a8c3b0e2a18ec32f8383070206e461fc8db0da530ee2f884b10022004c3088c3b0e2629a42ee86ed187b0af412c4c3b8be217542e94c398b6a17dc1e284de986f000c11b8c3706a61b3a619c5f10e1612c4001867f0d06195438a871b186e175430885d298630d4c32f4abb8ae6135a47ac0670b3a1c2c00185a10dae109c3788043008a1c0c2b88abb0e261a0c001865f06a61bd411b861f14d6176c2ef871511ea1bb255dc0670b3a1c2c00187030b421b5c02280430ae21bc40ed8c3318721bc40018c371862184430f871515761b3a61bc003186d30e6001867f0e2a18446188c37846e08c436786ed186b0c241714c3380ce16742d080030e061c2c36b86f106a61bd411b861f1863175c5354c2f841a08b24d0c67f134124a633e865a8907120c4944c2d8452086a615c68b0c792ff600a801317f930a60ea8542984f2da438a40a1822a0234008800f014202ec3724a338c3628ca1f0c3e10db930960a58a2c984717644be4c218912019a60fc66f0bc20a4c4954c1d8506)))) (q (q (ReplayFast.packedGroup 6 0x1df461d8a108efb17943be4aa98baa17da3cec2ff0462091201fc03d187631143cc879118921e7434087950baa145c3be803f155131ee307864c98f30adc3054c77850e09a263ac51f0c0d31ce142823118d131c61568a9a98df057412d4c6d8a36250e014829b1285104e30a82f10c51103e20784130b6931ae2bd8a32988b00f433e8c4498d30cfc46849f58bc219b44fa4c678a162a1a632c523114d09060a0824098c7145c3b84c618cfa18f262fc277036209c24fdc45513f526d62ed89b498bb08845f84c5b8a0a17f262cc09b018131263218c4580ee01cc02b8059091600ec24f4c43877e0f9261dc665007922ee1a68c3301be22ea619c2a504ad30a63368648984f075c2a24c0784b209540758c069843095460cc31106260132609c25904aa134c26a80eb080e301e0fd804c963b142c58e420184022f425fec52712052fde16082c3005926162eb867913092fc633b85b697d30bac58dc0e116352eee22b89fa97131024077804c96f722f4193863c96e3061c2764b698cfe2d8e2d1835b0cb91db63b680050e392d6e04480cc8ec31d8400286d8967f08c413d8262964709bc1398b03821a0262456c3e7115a0f8a569c5790fd12af632f8aff04ed2ad653185f304c609940bc80910f612a7e3a487da94c7212c531880e8007000c5c44a7d80062eea35dc0030d752476001891c94f3000c5f84a3d80062dea51ac00314f925fe001897e929b000c4a649e780062d6a4cfc00316450176001805c80b7000c02d40218006008202fc00300bd008e0018022804b000c012498180062ad24b7c00314f124960018a9e8e6b000c39a490d80062432026c00300991aa600186a8917b000c45e48c9800623223acc0ef01c60b9a38dc40707611c662808bf68e27186456946fb87f20faa37cc1f3045d1bb628c850b0da6058c36a46b18d161ac20ecc1eb03b11b0600186ec8d630c7c5f2438181c60332050c281130d010e00186c10ace010c53c86fa8087000c2af86d507021c6c2eb86c1117a0c9c0038023004a1ac402180a10e421be445486d70e07165c27946fb80061b0445e832707021c6c2af800701421c8437c80430daa1b8c2f088a48df309e414f825701061b62376c5770b022ad436b46b180061b045b843818006159c36088bd0d0e000c1938abc81431b0400ac0030029019e33e86388087199433986790e2a25643904041889e104422640158d162cfa009c2ad069a2a6a007c359055a09d2001cb69001e000c38a86fb00061c54007866500ce004c38c8667173a1c4a009c0670006001c009871305622c0c0338359001e1994021804104e20e04196839b17d2040404c4013801e000c33980a10e29003e0338003001e004c376801505560aa44c0871a802b30ec009c0150e06177c00186b108c22da438a86c90c26189c0018b690eb21c52008c59b1851003e0338011001e0054381800300261bb415582a70df1248e2cb865c8dfb18844b7401380061bf40098c268e1f041c04c4707820e033237ac47b13d9004e3ac870f0dea1c1c00780150e06000c4f3871300261b4c3b2c50f16c51d6600a87030aae1c3a37ec003002a1c0c0338011001e1c8415882ad0df31c6c36985130bfd1bd637e86f90022019c00186f505561b6c3648b690d621c542308c488e9b177c3ac46f5802a1c0c00186f48dfb0054381801100ce000c15886f593b21c6a378c3c3000d1ba623d844c8b9f13d42ff438180ce0d8c32e826f0cbe085c6104011802218240018b030db600543818b6918261c52102c61912450046001871b00062c0c39280150e06000c36d85df124a003e0018279001e1c6c58186db00220a4c37c401184f2000c007871b16061b6c14b86e905320e02007c27900ce000c58186db001e1b6414a82910dd21c8400986d7000e2e7400a870300061a24341871507861c62007c0670022003c5a480c309361ac2009c067001e004c293876483ff082c117404585ee18a200ac003002a011438d8b690e2a19cc38740a18cca019c00186790cda1c8438c89bb06b23084244865d042e09bc13b82af013101165b48003000e019c00a86650e2a19dc5ce8720802b2da400180a10e261bd436d80670086005402280130e2a17740ff8719000e173c5fe84f50a5a147c36986d70bd2160400589f10d9e1c84158834d04de06540328217041e135c378857283ff1c3c0ff80a10e260054009820509ad1bd6033801100260aac12c42058b9e147c1028067008601142b986f504de09dc15b860315fe197a37ac003008a06540328217041e1bc61f585468b9f005400984d4840b019c15a8aa70a5a1a0c60c41ff80061c545fe806700860104008801306b20d8c37c832b0dea096c30a88b10db50286033800301421b4c0ff80070de208141988b690e2a1bf438c835913fe1be2102c0150026173c38384d70006010c022820516d21c542b986fd0b2e1c62102c0150026173c38384d709aa14840218003008a08144cf8b6903b21c542b986fd0a8e1c64331874d07d5267e0338065032228d2102c205002a004c2e7870709aa1484021800305d6267c0ed8065041e28d61de84f2933f08141758003147a075438a86fd0e32308433146fd8006028436981ff1889081600180a10da607fc621899f0cc61c642f082048de3004c00a8003000e135c03380a10da6) (ReplayFast.packedGroup 6 0x214c2358c8c9a6b12240024d2d8112096a695c30d06160132692c4d7075e10f431f831786320c5c0264d1d89ea145c6924b19809a247458c4be9862e25ba167c255059e096a4f1cd1d13c62a4c5f48849114a213a5f4cbe909ea34ac4258d2d09de13b421283bd13c62a4c68e8725075a13540ab87c712f2213a696cd2b109613d4392813903061f1c289851d1092349649a883493c72fa4695884b09ea1c940c789e309da29bc5f484f50e4a34ac42589e3031e13b42128a8f1a4a34b409d8d3385c634c61758d2f81c21c1a696c13f162e075c2d34d2b89ea1c94282850709f220d43e3884902ae24d2692c4f50e4a2a3c0c789e309da33ac1de8227109e041c28582eb109204ec49a4be99a3a1c942fc85ff0b9217842f18a9310aa212c1b18a8f031e2fa467586bb021e041c0808097128a0bac3d58d2503da116c3f08cf7106a2ab460c4ceb8b42198c21184f297d30d8c0e88ceb17d22b22692c36318fa34944118abd15fe19f43318853109e2ccc694c2ff1589349615786851579347668e87f9050234943f04d1d84f21c9468e87e1052e0a4c3e388230302349e1a6826e9a3b09e43928d2704e609bc591834d010e208c68e829d0f8d349e13c8139030225943e3829d1045349613c8287051a208c3d5830917b1348e336884e9a43176c2ee87e497132e243e5850710c92e2627c85130f9900ee01d8b8897ef00ec5fb4c078076301a610c03b1841304e01d8c12934300ec4d0401580760052001c03b000529f601d8a7c923b00ec48e4a79807629e251ec03b14792f8e01d8be2946b00ec51a497f807625fa4a6c03b1299279e01d89e6933f00ec4cf400580760012537c03b14dd25be01d896e924b00ec492473580761cd2486c03b1219089e01d8226805b00ec016402f807600ba470c03b11c1013601d804c8d5300ec35448bd807622f2464c03b11910e0617482e302120e024adc5e312b513c61dd84f09a3f2184102888c9a3b09640aa80209a37039c5ec4d19853e11642ff4d1788aa27e268ac6790bb20a4c45449ef895627ba689c1f702d934460fc825a974300ec5d04d0f8cba329413b4d0d8076058c5b284d5080e301a685c887067e20b2684c5dd0061261e14389868803128425284010875261e33b85d5130d341e2f88a12983300ec60c4d0583ee340e077832a9a0307ec0fc825c99ff020c15d825699fb14941ee4cfb807622f42a14ba380762e8a654c03b04e613bc65484ec916f178c45b4cf98ce619d44164acf82222b3a503c4fd0952177c5034cf7807611a4236804c8c9f17a43274cf599e62234309886299e7183c30c886099e300ec00286ce989700ec5bd8c4b064a25ba625c03b16f611c451e4b7b80762dec31c48d7858e312c3f38a3f0fe21fac3048ae70d12235a677c68d0c192e660bc8b9899db10741f54ceb8b46198a674c54d0fd1339e29084ec936711844d94ce58b161fa246bc7e507861fba35ac28d0fb11a8e35186b48bcf179c46b4ce38fbe11543f04ce18602087c1bc4cdf825a129266ec35d06b60fd266dc111094533661a1823704d5335e21d849c99ab0f0c3f54cd3830606fa668c3430ca130b609c8c2d02dd333e0fb82e292c3183c4b04ccd88261f6a665c2b104dd332623b89ec998f1f6c11b87d8998b204c0a587c0998709ec14787be998320642ab88128d7700ec35d4cbf8296283a523c4a9148d2b4e3f58ad30fcd32f61e883d3081532ee0c2826e997305c403b4cb786d232ca65ac59d0cb532ce2cf865c996308642d24caf84fe2fe2656c03b000a1c52655c20b038132a608688e0994f00ac0e14ca5842e324601d8c909947143c62e4c698aae2692602c5df1809002e0ce800a8063190c0184bf3850a31a24dac53b1369293613f8a4c91d713dc47545518aa22fca4efc5e913bd30161478c048017190c0054ca18aae2fc264fc5e512590ee600e83b8981f19a46074031847a00c20b9c01b02e52c1e30d8b0698d317ac6344b4b8bbe2d2a611c29718452db63828b6c916b186c45a4c458cee3112614c5e1185125ce2f68972949b17cc5264bcd8bba2f32050c5d9014123ae2ed88ea979f18545e74bf38bbe2fca4efc4b113bd287e2ed8a1e840b17ac10246e98bd61ba223fc61908fd28763358a1c937b186c4de41d98276076236bc03b000a1b5a64ec557193719dc2094c99807600143904997932e325e01d8005130132563e9818910e9324e15b82b30f8e17943e9493f807624fa648c0050045323e15b8750991b0c3c31e4c8b854a0d641374c898bba0bfc507c27b141d321e19f8c8582f22cfa641c17909622e6a640c5790b6931fe3a282e2965717645954c7d86c609ba624c13909a9011630a8044988b0bc46054c3b846629a2510c087057e0962022c5dd0089284619f8b3e93d704ec0b449dd83ae150a4c4c08704b525f60c0826e92b30ccc4ee48d186a619723ccc67f12b11e5611882668f2300a44fb478586b226aa3bec50b0bae27aa3bcc3b108891dd603d80a680ef12a42704073827205a2038c29d00ad01662f684a909fa236a02bc5d712f900fe2bd8a98807b17b4468403b80e600ec03b849f007a00fc3ca8681144100fe039803b00ee127c02b805909161df462287990baa01dc01f8779007a30ec03886850eea1e143c8898907cd1e4601e86850eea1e143c8803f0ef2)) (q (ReplayFast.packedGroup 6 0xbfc09a83790bba090c0ef819f02fa1a8c0a84b538cd6183c19f85ed09ba192a59ac2b7056a00b2599c46b18c12c5e29882b50c152b1656287a7050e1e8a562c29f051a1fd255ec7b3053e20aa549c4a7166a1272534c61f0c3a204251cc91d099203ac2224a2d8c7618e4515c47314f9278e33985190b69274615e88e8920f055c26a45e1819e21442f083390686208c23387f88bc71a245f145e1819e214439285e11046178c42982f1120e213c2a488470c42192c2bb857b0b02213442589a11092176c31449a18ac2147c5a984ed19da04f42a34907908e188432585e310a6178441182f1120e1884325884f0aee18842bd8bb31099241e2bb80cf10a21c9411b82330ff21f84155884f0af61604426884b0a82063c3ae8b8d09e5178e2f180cf120e214247ac15504a9178e06788510bc61f8434382c31299178e06788510d0e09e42f08823019e214442785e30ff20ad45f087c68bc7033c42885e11046178c165894c8bc71f1c01887490bbe212c47d88488bc3033c428868d0dee077449d82c70fc234244a68852897b13b45aa84ee85b309e40eec68d0c1107160ae84d6819f213c0ee8855019e214c2ea89a1150e077442a8d230bc2033c42985d5108e278c40786210e4a09e447a87f9097a09bc19889d10fc20bdc1198d0905b2071409f81570bc5274659181dd10aa348c06788530baa211c4f1880f0c421c945ec808705da09640ae85e3954a212225ec8f50ff209e40ee88551a461784067885313c6203c392813903021f1c68482a113a21f820eec0cf10a60774339884e83bb12f40ee884f11ea1fe41ac85e291eb09e43928281051a0a2c3f087ab0f8e021c45041dd909e12f406788530baa1c9447a835b06ba001434281dd0b4222a442548f59342033c42985e3152623d22f1c4bd019e214c2ea884713c6203c31087250bc618a402282ed0fc21a1448882a50cbe2f6457f45e38a9a213434281dd0cbe32dc2138d34897b033c42985d5104619d425e884f1152033c4298823109e26844c385e30ff12686392850b0a3221243e381571a39178e392884b031e213c0678853104619d44f1880f05e2175442386210c522b142a48557109a2ccc424854109e62f0c5c644bd8e4a0a4c14e87e10f8e0554534438d83a60012067c0cf0cca0e345f188230cf2213a20bc46b00cd0e36426884f019e348c42a86651a721c9433c882308d6019c31e85490646243448e8403109212ac28581dd071a197c2138489000a28ac58b438d870a196425141dd8cb61974088848706b60012067ca2d082e208c067831f04b610fc61540cf882e208c51689a1109234e442389e3101e188439287e10466077414c829705021eac3e387f9141606044d5813f06b221542f08b41109a2f8c0e68a77071a25bc31f80cf117907764f187e1082e208c516884f1342212469c8725097a215433f8be3109a22a44258b6903ba04fc0c183030f8d07760ee832103de18ea25ecc67109d105e4d08849109e142c69c841710aa12f469d87e0897b105c42a8a2d13422124427850b1a7229a45434417945a2684424884f1a72211c4f1880f0c421c9420b87e114d212f42f18a931096063c51c8087087e2c8c1278c6094732ebc12d88a392de29f4222840700cd12f669c89a11092228c42744178a161c941498bdd027e105c25e49c18a520ef220bc2930a160bbc5ee85e31526212c4e0814b157a0cc4108836b06f6001408a85a109e6108c20b8a38957b09bc649867d157928b64f1880f028234f43f08a2d1382208a516c46b1a7a2684424884f0a1634e44f1880f145a351431e867f1a8535163f08141166128b669e87e10e4a04e40a089a11092213c2858d39052e0a043e387f9135630ac1c3863917c61524516884c9a7b1c940ac815512de1f1c69e88230f320c7c42a8d4504f20a845ec87aa9a8b2684424884f0a1634e45434d3d8e4a05543e3815912de04e44d08849109e34e42fa829d1a7a215445288a91526212c6308a7d049a094c137844519520ea429c4d3d853a319a5eec5f90bc62a4c0c7884a975f0564192825a94d309e414f89d184b2021c3d544bd84660a4c4e084bd0ba526864f1880f0e4a27440ae87e102ae1f1c14b81411a72056c4b789a1166218fa4d0c15d0fc2055c3e38297027217d4265884f1152212c27684ef14d217845498855044e0dac547826f021e025c4d082d494d31f1c5d7884e93a334e442389e3101e188469b87e10466274469e855f109a2f7442585e314d12f764e88d3d109e15ac69b8d3913c61c945ee813f0306063c3e38b2d152625e25eec13d17ba077269ec63f087a135a5eec065162e2c6627984ed0a420ef24e8c9e3101e34dc3f08d390e4a2c64023832310460a4c4278d1d1a7a157c31989d11a2a212c5ee813f03ba08446a08d43950e21526a0c5a30cb92f76149818317ba1f1a4e8c80f06620ce419988550ff2197432f8b17084e07744e885a49a7b34e469b87e1163203bc4278d1d0646208c1498a871a812c6669b87e11a72247458c84d709a60c8421e882309ea34f46a0c06710a934fe0c781810a6d34f64278d3b85262a1a69cc7250bae176442487e102ba34de69b8325064e2c6269bc25b1a5a10fc48e863e93c71c9469b89e30baa175c2ec885310921f8418a815d1a5a24746924d378cca213c33c86731046) (q (ReplayFast.packedGroup 6 0x390604b86ba99f333e47204e818b0228ca73fc61b176a2e2c3244e7d875a14da73cc26f015a09da726ce4d08be116441a4b07960e39e440b4e7b903200c43f54ce999d21faa5c7cb8f103d39e64f688189cef1fc4149883297172e2c4164da9854e095216ec8cd0f65080e6d48a8483c316f40f085b483930b7416d8203039139d617f880a95a30384568492b8bca24aa531c80f0ff2208c1998a629aa3206c3e98875105e1d24402414f9aa2053a739c82d0666200a738c237100939be2ef82449cdb150410985449cd70a0414c87a29cd3054c0dc46f1995a1b5c00286f11b19399e0a9813e9ccb01842d448c5903223143f54e638aae0112730c18504de09dc15980989cbf057c12a4e5d8ffa0f0c4014e5b878620b272cce430c91395e43785d71115395643585df0fd9394e405833f0fe539460e68544998f297c6634e4f84e209bc010818b0d7539363d584550f51392e4de88048bf3387c2fc4e49902e0ce44154e4782961fba722c64b1c87390c2c0857b10e1390e439858b10f539064428679106138fe3fe82810fc938f608686ba9c7715e462e4e059c0a21524adc28b12b538e6337866d105937866d38de09c0f383c7034e3781da03bc12d4e35901e02443d24b7383be2dca719c3890716129266fc68519bd38be7178e3199f2220c33b882e9c5f20c44448679110938b611b8a6a9c57214440287ed149a1eda714c7d31106352c4174e2785520962712c2f705e21f72711c81d1c43201c41888770e921f5270fcdb510d6176c4444e1d8d122cea70dcdcf0c4d386660c825a9c2f2ed44174e158bb2175c3f24de590d6222c4448de510e9384e3fe828d0f5d22762f8889c826b04cc09a4d6b903621f46b588889c2321fc403887716c21f526e5c81b1116372c3e94aa98bca2aa2705ce0b1039383e6ab888d111219b44424e0d903a2234705c0310fdd2e4e5c987f0987b0e2c61e4d6b910635ac3f64e09902a160440c4e07903a223444487d50fde17940054a638ff2298c3e34da79b4e374433b88329c0b203c68487e09c0717942fc4e0190462084414871910592ea61198ba89bff22342f488769bfb01941b64b9b82f22e6a6fbcd211bed331666287da99cb33943f34dfb90120a043f84df9854a23ba6fbc86d0bbe1fba496c5e5125937d640c80450fd537ce3f586770fb937c6409881b114a20626f7c2bf04ad22760bc86d09127224c402827b105d224e449889c9bd317946f4888a9bdb21b443f8deb910a1f5418187ee9aaf355c4458669110537a62f588509bcf2bd43144de58786220a5e2c5e51789378e024804b0655378644688850ce220c26efc82705fe1f926eecdc9101217c443c4dbd8fea20046de87be956321cc3e888030f6a2ac44274d578cce355a6e1cdc3110537666ec8ddb8baa17743f64dd9911217643f74dcf95ea373c4364dd78bca17b44024dd583a204fa6e9c36506ce00126e8c6691b4d373e43f854b110936ce56285f8917f17944378833110e22fc4044da59b4a36ca6e6c2190422150a6e5c00b0fd936ce6d9888c9b9317a42f687fe9b8f0dac1b480049b8337043f54dc58bca17da6e1c875108221f438c88509b831f9c3f087e90e321f7a6dfc5791a9536f611085791b7715342db49b58bca26d44284db983be368e1528254936b17942f78874898b13144da87e902961f3a548cda3152221526dbc5f71b6b17542eb886c9b67183c30b887e9b630aec5ec49ef8bb627ba6d7cb2f0bfd29562f28a5491eb0b0447a4dad908636b44424a0790da21dc3ea8a070fdd36b6429887f0e3221da6d5c88710e6275443d4da990e60ed441f4a918bd22a4252eca5d10ce12c44324da7910e19ac4164da58c1e18444404da38bde2a42611c5e5184536866d085f30be2212a6d0c7f90bde1ffa6cfc3b5142536761ea849c9b37179440285f310a136661d683e29b2f09e414082730ed91bc637886d49b2b043408382ea9b27041c04d4cd98bda33626c8c0c315ce2be26c7c5e509f201da5b9c1630572097239ac68b16e61cd262dc5e50532316a2c6c1770b1a13826c6c0050dc510161ff8405094d362e1148355073d270e2eb89c296ab01340ef8b549b131e8c22c87f89b0f165c3314d858306359a6c1c4eb09e6148c0c94d81965a17fa5a3c52309d903160628b469aff15244584d7d86d612243314acf82160bac56781ed03b535ee3a686d49af321dc33988729aef061413b45e58bca033a6bac2b31add35ce29484f09ae3121c49444f18b4213c26b7c36b1adb025c13a4d6b8a9a01126b4cd5b0dc5359e29184ee9acb0ab43514d63869a0b926b0c0291779357e6548c709a9f0a846a74d5d8a962a626adc427022208640024d5986ae24fc15283550d7609ca6abc673110d35562cd85990d75354e4198679110d354635b86a09a9f14743b84d4d854e2a6a6a5c54d18b93526073812e8e4b00143924d47854e1a8a6a2c5190bfd350e28c87cc9a7b1524269422f838206fc0f8822e9a770a9c65d4d3983e208b269ac15d04b1348e1b4826e9a3b16842d186ba9927063c0114c6786c6198a630c20904591d6620486890eb20e74074804d17c307bc1714759881207d40268759040e08b25eec2c707320e6c11580e90099163e2c8858e97670abc4a44b558106095a351c18904e5077e18e831b0099067e042804c826b) (ReplayFast.packedGroup 6 0x19ac78141778bd205da62dc503113926a62ec8c5a91770c4c45d47358d161cd44d4890c992f165c340865b090e1974088893f09e6325c10885471b9a0ff46764c018a1a300201cc06f00713a7e6e48e9e9d2717bc7494ed58c863b52740c5eb12a9365e2f48e80917f354c45f4d599922365a616c6df1859120e2f584829a530a946ac422580da08922fbc5e50bed18463088d289cc30d3c76c4db38bca36ca703c0611cc1262e2f2898a923f19ac48f4acf9bb2381a3acc061159d18de31b8758963b175c58e4c738be631ca005c23d00152bb66908aec9e673ccc67c4f0d8bb63c32781c5db1e0505de27e81769b6f17946db4a398c6e28e22c6c4b10b19316e22d8c5a99c319dc6704b998be22e62021c0050085345e2f28d1692f317944bc4ae98bca2ba27b0c4db1ec1362e1568d8a938713e44e140578bca015a038c5e500e12cae2f28b2a92cf17944b348f38bca23ca2fec5e50bf917ee2f285fa914b17944524b0985ae2c227c3c3771f0d224e11e889293330a944cc4e4d8bea39326e8c6431ba123e634588f89ad319646b4403b83f600ea653c2c5194d3e6e035806d06fd3e662af84d29f2f25f40c08369045d3e562c188aa9f270dac6784f9190aa207c3dd883317f620227c7c9ff0f8d14267c785090a021f427c7c83f0a061f126d4c1631b51304e0ae8c129f1b05e43ca4f8b8b1628627c4c84b109e1f1c2818ee49cdb210c73688069f0f3df414287a09cdb2efc3dc41d99cda07642a24f8585861d420d4c17903513e0e161860a96af1a345ab4f818d0218127bfcbbf10112fee1998bfa9efb09ec13f87a697f708dc5fd4f7b8596182a7a5cf4b10313de618188169eef21243f087c71eeb0c0c4264f738fca152c3f44f7181ce12827acc7d11eb221ea01fc54b007d3dbe33b89fe9ebf1f147af87c69dcb36847724f6d949a1e7a7b5c27d052a1e8a683cd07102d3da633486269ecf34243f24f65910a16044464e6580c639927b1c4090ae93a3e74788129ec3390c2bc88809ebf1c643e74f5d800a001a7adc41507ee10ea6c8c2c3010604a46c84f5996c2200a7abc08d17a93d5640f8ea79d4e206274bce971029393e04382c3189900f61a1803c9ab335647274f538cd628ca672cce50fe13a4e40e87d51d2620c27a8c1f103ee0e72799c35b06ba3ccc0028673000d3d3e13e87ec8d37024434d4f4d86b60d745d0415b8ad6056c26b4f4b9d2221ca3a0c74110e13d2648e863f09ae07dc1944f4782c606827a2c84b0af2213a6fec0631bf93d0e14f87a09e8313d47014f3f8fca12a43f34f3d80c601842d24f3b8d0a267279cc129093d28d615c8a349e53197c10c8f289e6f040c08680c09e6b189c3158cc10aae0bc44164bff800a2ffc36a4f3386b60d746564f3184560e5a797cdcd0a86076426b46018c022012796c0050da93cae1b4865c9e530dac6564f27858a0e7a1c1ce2507053c9630d86489e4722f431f4f2190520a4c3f34f1f8c7e37bc04188bc9e3b075c09f4f1b85261e82740c88510623a0440e4f1981ca039c12b4f17909e0f0c4294f1588c218ba789c54913493c46695834f07393c3e03780690ef60ed41e54f0d8aba0be45604f0b858a04b41d04f0994fa18f2783c06b00da0df2206c40d09bd3c1653e863e9e0715741808ac082ef05dc2ca80769e03073c02649eb83d627aa77fc0ff01ba04ba77ec29d053e1e7a3a0c7cf10021d044154a3582c628d426b4efb899615846034ef98966137a46ac54911a91b363ef82810fed1a6e144826687df1a6c36683ee9def23544784431852e0a843d043ef87920f2c1f784309deb08846074ef38c9a192475c85811d6d3b4e769888a9de3210c1da88529ddf0d841af80049ddb12741ca849e9dd31d14774816696ab0aec5aa4eeb800a1c9422a86dc957f373455f4ccf999e059a2fbc5f70bfe17543ea82a10f71089635386c504493ba60fb82e69dcf20bc17f87ec96132c245c74ee58f8e212c42687f902f2299a771c8810fd2287441544e38962138a770c7d110e6200c0bc8daa9dbf22142ed88689dbb20343e2883b0fee1d044104edb857a0952700ce0110553b66171820707313b5e33284a096272c4c44445f98bca17e271ccd531116220c338882e9aa738e46a94ed58c9a3b344f68eb89da7201419f882e9da3209c4b887fc9d9f052c4f7489b91360a1c14587c29d9b20ac4b888009d97200419f882a9d9321f44418ac711113b1e1d7804c9d8b108c21384f29d87072c09f4ec18462200c18187be9d7f2efc3dd4ebd90e619a443c4e479c8e1f5275dc8850af6223275ccd0b10053ade414833f0ffd3ad60eb82ea9d6715dc4a54eb1861236c2538c57914e137566ea80049d5f20ec22a884a9b4b390c6d28648807b08dc01e4ead80ba017c02d86f09d5721dc43688850faa201c754c58100b13a9e1e188129d4b06441374ea3858e1822750c6870c712dde40e8877110a2ddc4034e9f9a121fac3f38b770fb13a762c084e49d3716044bd48db8f7a236c3ec403d851200f25afc81f10f22d7c3eb4e998aae27f274bc8650f9a20a43a687e69d2b204c662881511d62062749c741100d104e2ed84129d231f44416874110053a3e3e588270e921ff2746c7490ed92ac655887ea9d1720a419987fe9d1308846504e87960218aa742c57709c93a0e7128e750fb5))))) (q (q (q (ReplayFast.packedGroup 6 0x181e2938606a1832f6c043863514fa42fe1d48444a06f149c81b48e1928e31941ab88e0a17b049c56b50bb910621d4368887ca17310e402650b7858a021c0968ad6a16b061c11481c0927f01940308229038224fc1cb50b39e2e2152858c605215f199434690ad916220ca855c52109a142a631c8403094d429e20d842709490a1614290a717810a16044828504b6429e0ae86e2850b36443dd90a51066133440482850092306440f8b8f046e2fe442a44cd81120aac4af825904ae13340778444a14b0af45904d1b81120b0c68d80c2945b1a1c5164f6f85fe3dba089c6530caa044a851cb3300ce03ac48e50a1851a2292132c7f10a1623ca07ac0f701ea099284fc81d103219dc405509d850a1eda84dc16509a5242e35d8c9112151b6e2cf86daa13322a440a50978a462d9284ac5530aaa1a82849c3630cbd1b8600286e0a1231f0c15087a6a11f0da432f508d8b46196a793c5070bf904860908f26a0fb41f4427508b95321f02844c13d0325421e2f2887f110a13fc53350858ff20a043f0433590060a043f541eb83d6076a179c33505e535d66328189210635d4113508383122d1a840c5170a321f1282bc287114939ae0c18fb495f703244418e6b10d1032657d80c90fa541565a0888310d2144441f4b41968241544204b418a16415a44cc2871131187e30f8b40a027147c809490b87ea242c5d1507f8e9a1f4283ec5f3100518066cd8600948318f45208638a0c3418441d851710e541ee1c6854689e306242784b899712380a0c5c369031609da83cc76717d61d8a735c5130fa134463ea85570fa1252e01d8d10912b21b44a588769127224c44a87ec920f14bc4834d7786d235da35ace6b0d6a1e8283bc437083a127c05983dea0eb14847f550739e7a04243314aaf858a2aba050c7ef0142201a838c1fb0ae141be43f84ab10d941b63f5850b0fc941ae2eb850b1b8941a63f487eb158e1fba5bfc16516fd419e33f8be2a0cb145c6e250638a0a17fa830c4ff0a0a20fa82fc82105261f7a82ec4ff20b90976043825c9ba700140e88dd305c5417628b883a94832a34520505b800618f282ccac50bf5415e28b8838a0ab14344355053910a142c436505191061f4c4f8882ea09f144428987c4a09b061c5a34c23910621a43f58c230fa1412e2928f80a0930da46a047218e1e09da36dc3690cc51b6636986d50db21b6c367872105362732823c28f0f3d411617f862a8c2317743084b9989622e6279ac5db1e693e9e414882d1f4e20aa821c2b511d141064018bfb109d3a365d18e8d19e140fe414882310421f0c5cd87f4a07b0b1c474503b90e20c0c3f34b718b362dc281cc3bd202540de0c482b519522a6a81ac80b10321f0440b8d4b103940ce2cd8546a0630b0c3ae502f86ca3502816c72d111940ae418833f100d40a6211842709d5409e443886f0a1a21125b7cb6f05d533f621b8cfca04b221c3eb8a9910dd408e41f857b107940865c3886e95c70124571501f85921d7280ec421083a279280dd013127e238427650198432169a011c023004a13ba67ec3bb19f937ae6f5886ca02f3b2c59f50158fca08c43fe501389de32942755011884210742754fb589da10942774ca386ce0d946e98fb51e5a32b45d180070aae328a318cdcf0c61403e16188e8a01b221c419886f0e622232805cfed0f7140266f0888d10da221441887d5007e21fa803c879106620243f88c850fad40161768ac09fc73f8c44650038a06317272dce5b10514006414887318ba1f327ffc437093d3ff67e08fcc9ff71c3c1754ff9812227e27fbc2c9025a31627fac1cf14f215127f9cc151fe314d43024fef8cd22b6a78bcf1710953fb63d887b507861eba7d6cfad10513fae26a81f909a13fa64048e5d0ffd39b64298e6d10ed3f161658ae695db373c7e28868918b2bb44624cd58fce1fc43f78cd50fc93f9e02480470ae91a7e384874b0f161a7a380c7010e861e0c34f4fe5881215ca31bc6890c6e32327f1c8770fde20c43ea8c87100d3f860bc897280b31f0440980590fe53ea629682c11f5132ae47b893f124108be1178185195609d2117cc91045d3f7e4d287c09fbb142443987cd0a3620ea7edc2b5154d3f6618187f09faf20a44ea882a9fab0c0c3e64cbb86be32ea7e9c27b05061ef27e8c7fd1002152c401416f83f205ba7e7c5310c093f360fd832e9f970084011827297bb2f7431b4fc985921d427e3cc5b10cd3f1643288270f9621b44338e3b8a0638ea7decfbd10f13f0e19882689f83012402385729f7f057478e4fbd910e22044048fbb98b61f5a7dcc52b0c19294664886bb14a21db25b7cb6f03b53be64038c8f10850ede2f783b71df13ebe19d83b896a708c413d8b531f5d3ede00e801917a93ed61b2836719313ece2988f7a9f63193432483310aee267a7d7c60f14093c5e78b88489cbb39744034fad9cb6209a7d5c1790d353ea60b18c13038606fc104819a9997332c66342dd85ba20027d3c7c318b61fd27d2c2c715713e8e437855f11012d4e5a989729f4314044574f9f90aa19a44274cb3909a1c9436ec35b19650f2600286dc804f009c1e44ca7845605846534f9d824612826acc5ed139d30b635d8d5882db30b40b64985853a26124a6c6871299184633b86108eb304443ac46378c6e2b9267fc31d19fd3c0e3388b589db3) (ReplayFast.packedGroup 6 0x275c1c0863c8047008c6c6822f19321bb42938ba3125e27441fa422f800a001c00486770e2a28ec11d8279004636340048725045e17cc33280bf0a4e14945d183c9125e0fd48078d9d0ec108ee01188e91b1908be0118d8d000a007c35d8c910e3a1d9464c8c870da6149c15a822e8047001401290130012001c33886690046326438a85271746001436a86b107ea001c00a90ee80131c940048d8d000a1aec648823b0e3a09dc19882050d9108ee5ff8c990e4a00246c6833f040a1e02004c681000a0024369817382e630543b041738e4a02fc3048605056a14c4293876d1b420f247fc86d680131c943c0868117fe326400280070d7e002435d8c911d1a1b5c2f7823b0e3a294447b86cf07ea1884119828f0e9a3cb45c1860916920f243b0802904d205cc2e985dd129a1c5207ec0c7022e0cdc23e808f01f905ce14782ef0a0608842e284b309ba0cec39e817308fa2eea19dc42b0b7909a628189f6847700140038e8d0dae140c39285ef17fe326434086bf001205e411d8091012602543b0897707ea2cfc198833b0cba15dc13483b9096a305a134c5ef09c908ee74686d702f22ffc64c8283000a1c942f78781017e1afc004844f089a11f42f7826704d208ec11c8fae9d1b2ffc64c87250d0202fc64385f3050624bc1fa900f16861d841e48d9d812200a408ac0a5089a045423b8400990f001401290130daa324435d871d14a223dc367874d07e92ffe64389d107ea245c6ce852717fd367648b87250dae36742958467120a0f243b68bbf0ec1367636b89d107ea001400386d51b3a436c5d1814b11d60c0c38a80150dc1367600286d7122e1c9400f86bb19220f2429a83b51336003c3b08a850ed9321e3928d8d000a02fc0ee82b105921db43b080910dd21b2254bc619152d2ffe5d1892f800a009480986d5000e324438190ee8ecb0ac436cc35904e91266542876087c715dc60b40bf9eba126439283e307921b643b284570ec21a1c3468cad193224bc3b68005003e1aec05f808700f61e741fa492f800a3f2a3cec5dd04f61e723b2c6d90c12126236cc6d907c60f2424c8005003e1aec39284570ec230b416182cb07ea2e8c3b2871508d618e448e88bd21de1b523b2c6d909320f8c1e480050e4a115c3b08b3b19320b2c5d182c307ea009449786d720261d9436a492f87ea12641f183c9000a1c9422b8761167632645d18b490eda17cc35d801f185a24bc26d83b502f23a347f98b3f0662033450986e11dd229e426b83af0df61bc67fa804c8db30f8c1e4872508ae1d8424c86811b1a180c00280230dae17a43468c9918f20b0c165876d07ea321c5d143e389320014012801f1dd61b6430183e314760eb434080230de11b6624c800517063f3c5a186d517461b5c6ce8cad1d5a1b6424c89d121e11b6687a87611b3a32b47758499170600145a18ead0daa2ffc35d87250dae17bc7e78ba304f2326433b86d919561db40bc8091153215dc7e1865c8db3001416686d904be294287aceeb09322e0c6ce8cad16861b5c7e78ba3000a1b5416190f198d20fd26ceceeb09320014012801f0d76367457e8b3321e6253418b8a7d121a30b41944d9d89323bac302848b08d612846ce8445016a2532877c3030dc13bae0028eeb1f961c72775c00509321d4436a875d0dae182c2988ba31dd63aa46c64eeb91d21262501c47b1405394e5b086e08d83052c0d14499800a001c5d085e50e4a1e0424c8d8d0cda11ec3608e52985b021409480ba89332e8400280070e4a11643b090ef003e0094775892f0d7643c41ef8c2d093202ea616c08707ea30b44c550f3966611ac0fd8066a1e3001400390ef003e1aec1d684410daa02fc13c88a495fb10e457e50ef800a199433986790e2a3264599846b025a42a44864d99810e02fa694c6651c0524be49786d709ea0014012801f000e13dc2808f2d1b320f22497c4f50ddb001401146a38baa24b4351892f19311a8e6e286a30dae22dc7ae46a389ea09e4002801f0d76324469486d3037e001c37683f505021a8c38e4d29800a2cac14583f51a521c72497c005125a24bc14e890b8526242c38e50ed88aa033a875c3ad004a016c02f805d003e11ac3c083e3088a1c94290852b21461b5c0038ba11b1a186423d8581185143a63f786730fd5439e36f807503712ab62348aaca1cb19942dd50e3901619e440c50e1893a129486fc0e9025d437615a8ae6a1b71a347d24ecd8c261fea729c6190c912a5e23d8e808ecb155c3b249818c9a192454b8ecd066215dc4cf8980971f0ba4171810918a92c265c78b091ca524ce4998e3504d1436642b88610a9e216a86ac65108f6435432550d78ff60cfc41250d590a619ac41150d38bda22d2868c5ed0c95433e04382c3088a182c1ec8e4e9ceb06143c24c37808a39d461b505b88d6416a4b9c17112e522d645a8e530c95431630b861910b5397e72f804c918719e445240d78f7609fc118825f0bbe08f43eb82cd05a2052c1bb8243048e0bb403e80d7110e0c0c44088c30d120e2c44689cd103e2aac37148c38606143c0a585df0f361d6c38b90c5168a21e44468b43060a155c42289fd09820e9c46150cd8c7a159c4b750cb82ca0132864c139097909061d6844500f6090426a50c78a4a14ac43c8c6910dd43160a5830311d62d1444650c38d0e2fa631d8be90c71)) (q (ReplayFast.packedGroup 6 0xec51650ff8d0e25da7c4cf451f1143f63388a32a1f743ec1928327123a43e287dc67d21ed43e64b78066a1ef18ec31e856b12dd426e2b5909aa163121c85850f585862eda878c08d0dd143be1608750a1d715dc457422d87360e84105822ca1bf149c7bd50b1891200126b6c5c5115d0b6e2e385c305b5108e211810f00091b8e1598d6c8adf207c3718b370ade055c7cc90b109a515be40f8b37047a15bc86f90b18a9242c444650df89a2134c0ec8745219b1bec21085428adf157c7cc84d103b21d1437d84210add3e8e29d886f0dc6437c1c58fa311190e2e37190df10c6184c1c590cca1bf075c2688ff90df6309a866c8330a92369c45845838d0e2d22080c103020209da206c4f70b0610342da44af895212bc0be5063840a213a1c0c0630701404e46f88249ff3150c21085449feb150c2a383fd07d50e2e302860b07160e445554d99858636627e5c06300ca0dca7e1c53114753ebe343860c9803300442b4fa1907e210c41c83c310753d7617482e302120dd2796c33f04093bae546863a9dd30d9c1b2800497bb34ac3448bdc9d8f11546db4ead9b4a33d47d88fca97af389c12b88ef02b20caa2cac1d705d10d162ca834511c5241e02e82ef875a241a0a9c15305de399a2cdcbd70f69086e002818d071a166c10d4e8f9c9a21443db84571081394e72987b700ba117c0ae88410a4224d2729ce530a423932746c101093d397e26984d102ca3b1a729c05d1c9a057449a4d9d8f7615ec3d94d8d9c1e380a6bdc96f093a2dec31c8ced880615c21f4cd550a8200441f4800499b7148c6864bff97fe215a29ec3fd19da14f265acaf30c5132b60878c5899570d440024c99809a08ac7854c919006321e14687b4989f2c143244bff8a16217258ecb1d1c2617ea566c2b9159a0c7c54e4ba38d16049466d839a974315ec4414b6390ae216c595c77d10b92b3602f8407081228dc2018acd00ba060c0aa813f0ada14fc27684f30a520ef47628eec959b0ae454ec25514a3055402ec05b00b9291604886e880bf0ae459081df1cbd017602f805d000926f6445885f100a206c428847b1379275e7268dc48a7b14f42754981825a2aba4aec68b121a0e6a4abc621108d24be40a88290ffe242e5fd87b08f03215c28787c88edb1a145b1476583d208b23b0c5d51c051c9686f849c8e3b11642fe47158272064a376c96f12b913c61b4836b09e20012370c01900361e5439546d98a4e00c236bc2bb063e0e6a36ac52f12a11b4e38586810dba1b3e002848719690c665f4891d08e20c6431e46c990121fe454a87128d7f0af467746a388f61bd44c044978a561d441d68b8317ee0f9c24b8a45088916c63e782b51001164e41f87b5153a1f4226ec5ad0b5e0dfa24cc36b000910ae31e8471147910462e984a91d1d0fd66fe865d084e197a1e4c2bd121107be34381ee870301941ba433b840a217211dc4cf088907be18a863b0c7a0e040f7896e804b00140128dd2817f20e42a5883c804b07441b2801f863203341754005800a00245d0800f1b1a009400380230e2a007c64c86790791007e00f8f2d000a008c39a8714804700140038009174202fc11d401f801e36340028007067600940048ba1017e175c2fe400f80122e8400f8009174202fc011800f174600245d080bf082232643588b2b07e910460078ba300122e8414e83c9801e2e8c0048ba1017e001402b89831e5a43ac1e443b992ae164c20884e4804b003c5d1800917421aec0028c91053a009464c40438cfa019c515863a804b09e414586d90e39003e0048ba1001e32641dc8c91000a00942158f2d1ace1b5c24c8009174202fc021871521d6418c1e44499801e32640ce800917420014143890a885700245d085d7000a003c64c80bf000e19e419d8dc4877319e47ae426984d22fa2177c1e90379003e007872482e70a342fe400f80122e8405f80050d7632440b98d8d001e1db400382ef07ea0a04479833b80122e840028025192213d427f84ef0dad0bbe002800700122e8405f86b1195a08ee33986a282e7001436480091742007c23d800500861c5400a86e100122e842f289ed1eb9010e0048ba1017e1a8a011c6a31959007e3368f5c8013001400387250012008c36b801f1b1a19c4334858119321c5400a86e10962010c86d8fa10791010e00280070012007c6c6867119322e8c02184670e39010e002800700461b5c2818009003e363433487150ce2326400a8e52803f002433286050e4a008c36b85ef0012001400386bb192213d402183f502e61d943b6801f079214c42958ba30daa05e413e814b045f068c2d88076803f324435d81730eca1db439280230dae001400f83b51fee12620b9c005004600243328007193219dc38a822f16921d8411d83c905de279c0b9853485df1c9401186d7001219942d28c4f177508ee002822f04be294436780091932010c1fa86650a622e0c6bd8ba2845f00140048007193219dc38a804307ea08bc11d42699192433211dcc990eda001400480230e4a1b5c33280bf0d9e0db432f8477119a1d8460a8749174508be27a872500461b5c0048665000a001c8618549045e0c64464891d0dc21b5452e8579134a22bc3698531079108be31e838112de073c5664043804600243328005000e1aec65589d1193219dc38a8a2d00862b342d2865d06da) (q (ReplayFast.packedGroup 6 0x79412141778d1a0f8a07cc4fd02f2068c07c81770772089203bc3e910e60f8c16486651f7221a43bc860d09ea1454401809d0782164c13e81790462412c51f888704c6191403b477987c618c660487ea8a2b119c1f1cfb307c513864438eb904090f8e2708623105a1f4428a880314022f5c5ee88691dbe0f8c3188461219e247c3f543e387d221cc27e84a9066219941f1865c8c632f7427086231dbe20b428a885d0c261de482286310fd52f76500852b1f012f5e3e883e910e614544018179105a412c5eb8b3f0fd52f5e8078a008c630b0c7c2862317b2021c86782ed183223bc20483fb184e18c2500c7d107d221cc28a880302f220b48258eb914022cfc7c287ea9403145475c84e10c46369c44383e910ba081478b491f850608c450045158ef21f442708c8f123e1fac15b8515175b31f41b186810cbe1974244848719491456434814b105a0a3c17f83e910e613f45a5854915ea0adc1f48514923f0fa427086230ef2213c15b885d12ee1994825900f110e11ec75647798ef2221c8ae904b07d23d2a3bcd04b07d23d2c2708623191e3b7c82588191ba234243f5895f058620b448f8461010e2f5c22283d91a35138644284e121fe1faa270c8850d0e22147d9823d20960fa44398b490c0a200c27a8f4b09c209a4442451580ba075c7fc85430b523bbc5d643e9984a32fc19dcc250c46457c86f833b15f22f743f582c321ea021c7278d991a36286c43485151c4e025c5eb849b028211143bc83a30e360fa46e784c297bb3094303915f110e183c4168665109e4514434851f10ba31e423d8bdc86773094303915f0cca221c427852518f23ae419d515f8d1a30928aac14b0bbe283a8a2c82d21be1f44147814b184a19943039157110e177c11e8e7b109e183c17f885d08f62f7425d82b718f213d45a5854915ea01740c781d704de3fe47774cbf8d0e2212612cb4910062cec41688fb10d2182413c82cb05861f443f582310bbe052c5c08885168614548aa85df218609a42a48c2510f5181e482868122be22143038b4315f223ec8b18869105a1f448a285490c760bb48b08803197e403c3f55161a2be160c4425145a2be22148b0825f22894586340860716862be447d91630a2a21a43e88c9710f612ac52d9160a2cb107c472516390d2177c5a491619c9e1faa8afc68110ba188c309915d11f6325c4348edf12ee21ec3f584ab140945763408b48a0fb22c44164a05a0fa2814401515b8d0223ea8acc1112035412e8259157910e17ac427504ba09621cc2f7884ea2ab1d3440c504b8bca412c44150c78a62221c66a90c70fad454e43785db111940b6440902d10dd3df67be87a30fb20a443fa51518fba0cfc3f8514f808a206289bc68d123544d60248a8d1e09228616088a084a703ac0fb825306512f764b88802804b29a446785cd0cf600943608bdd1a8242c2303c2cb0c0d2f7653488cf0b9a19ec0128ae5941a1b0632f8941211a0d9c00245cd961644d443f4025919e29a433d83190b9a233c4388a690cf6007c4008ae5105607bc3f4913710ce1b043e790c31fa62a34012836706ca04bc00290a71ae11b0611081790a0609ec36045cd919e29a433d801f226e187442c87fb0af244b48a68c1510ae17343e4402594d2233c33d865f0cba109c79e802500b92b9633d8c8d15ca0d4c2048bdc9fa73ecc7f94a0d86ca42c200fc363212619742138f3d0b4a084c00f8ac8919f4314440861d10c513862f8882d0fd61f4443d8fd3046205e45b084b1110e233c270867b141945363438318a29729ac3f451438fba08c48a147418ba612c43a08816a29308540cc514783ae04fc2658ff8a28b160c401514394d620aa8a0c5f11d3525ee2f884db0fba1fc45ca897aa27f0cfc33883789d7b3af443b513d9f5a20c289dcd9710ed1c96853841b0e492b0656084018206100289cc7eb0f7a3a243f2500ba0161eea823d1390f4e411c3d05139a2720a5414887c2a2731f7414d87bc95831004560812ea26f217430e887aa26b187443051338b3a167c002513194ba174a7c3d0c50c913df67c38f7d0fb944be41985eb104544b64a68608a2571e845dd87e0a2531f9c2f787e0a24f1d344154b9b97361f82892c46f12193f86118827d1fc1448e437881f224320cc3a687d6a23f1f0411987bca23b209419c8810a22f177c2e94b97972e1f9288ac65d0222196a7efcfdf0fb5440e1ae839c9d2f038c1724e6f903e08cc3f84a6994d2205c310885a99af212c23d885881b3036442b4411998e104474b4a09998e3a5c50488cf0f7a39bc3e54a098fb21ff450487be91a31a0c4684bb38ce227c2560c401009203a466b41e98bca1ef42ec9103165e09e45968299222e1a2c3ea86850fae00c43e091150f3e04b40f482ed1a560c345058bb304de03342ec82eb027a083c0ca8b6f07d21524560511b8dea1f3a0f4c397223207a4171511998c209ba88bc79f025a1ef42ec85e5222a0e7c1cd81f318c217942ec826f222b0d641a687d700621f02881c7bd05321e7c5978b2d04f2440c3eb866d0fa1440e096866506b20e7c88987d50ce61f424cec99d0e16440a889c35913761c2c32e8487041a0012888c8871032217437e884ea21f0c7c886c68b0c81442e110910985360de2883c5770d51441634391009dd70c9c7755103890e0012880cb7b0856) (ReplayFast.packedGroup 6 0x19f465bc6cf196e4116858865ea05719c440c50138ffa142c4014e5f94f2397a803c68515c1400e5668b6496ab05941d58b549fe32a5c43a4fe38cf61972351c5eb0d452e062ee8b809f9344ac3f34b538be22d4a52dc5df14b53ee612f90d2845f13dc11744c58bb613124a1cfdd12853e162ef90449edf09ec89f440d895210326d2c6431b492bb63118aec9c0b3e7c7024f4b851e3dba77dc10b20e5186e33b8bce807f19c401f43458c360d1237ac5eb0de93bce2f587129daf11ac8514c778b2e15024a1c7cd0f6220ec439894310512dce67c8e02925319f439289288bef22a470185070fa111b62f28c76804f157c11d888910a6009c3dc85f719f23b7440380910abe11642f28a7908da11dc226446d88da33e40958ed68bef157c11d8027110a21dc53c856110a622243dc845909fe346445b85f7106237640448b72804f157c11d8889004e29e273fc6851cfd3b763328e0f1cff32dc4ce4e1d810a11b41d68444804f214c442887709fe02142368445075a210c22a83b5004e023468b4027810a11b422283a3004e30b2642c85d10c219a44314ae78fd61fc43f38a970fc108ee4ca852d1f02265429686050cca2b9c16390dd0476157c2a484bb19ea2e6464287f11a733e8c48f4c85990a1f8446f8822990b321423d90130fc532166d08ef2932b265470e8edd0abe158453c8d39132a32142b78efb2276158453c8d39132a3bec76e855f190a15bc67a823b1522381473f847b0fc634244084e7f952238263248e7f1c113bee236805d1dea3bec24f843b082a106c4724efb83ae3bec07080cb05c6122c6ad91649df73ad4480841f1ddd3bd607380dd0b293b762338994990b19946f08b831909393e00387b48adf265469c823b0fe2157c4468cf50a9215bc5ce8de1215915be2a4855f111a1fc467a90ae8717157c446852b071615ba6d3c93710b126564ca8e4f0a560eb47e48da69c9f265453c8561190b1a342368b4d82562d324cac55f1a7233d411d85491bc226547ee8c851ca23ab4856855f1a72152411d89951fba32147568eb91bc2377475b90d70b02393c3898822990b37846ee8cf51fc63b8476e8ddd1dea21cc3f587d1190a200a77acee11df61efc77a87fe9df7237c4bd87e69dc337748034edd9716192a4cac23b132a29e2756d02b111939468a887d89c9f160419f90030f7d26561d68751132a0b32004c6830dba196c32f859d06ba002271bc6831739388e0658eb49c3b323c29583ad1b4f00b44564d91810a02ea6c1c8530f722efc4214d39847629e42b086810da6309436788e908da2e0c1668d0b82521422367ccb706d61b3a65fcaf70f4e1f0c14487f4964f08845934c4d8d0230941b383650d9d08ee11d8a790ac2313429584cb1df6180c71b850901ce039412d4cb582ba04fa626cf8104753096340865f0cba167c85844cd90461e9c3fa8bbf104108ee2668561047629e25eec47b0ff20cfc411423b811211b411d8e18899b29e48528a790abe13346f0828501121524236849717ae36442228e230992133c3058d2d04f20bb465a85c517ba335c606c7ff10961ec4587883a97bb37747ee8f4b14c63b742c088ae97af0b045734b99910a22344298877152e2182502c2ed19690e8642e87c90f5a2094636883684170e84105839a9403160445a4999911a38342f5885291ab2dc446a49978f4234243d2418d831a1e2248fc56f0fe1240675a8d5b11c923b6096849e91ab00142cc899691430d341878c8d081218ea104c26f04122672204c40907360e6407481f500991de62f28513120119166c28d8289c30c7c566863a887b1e64204863a8107020c4cc420b841634e21f4cacd212d0f8e2b483af08e6102a0bbc47b08a5001e42e817710061bdc1f488730be2001c7c088870c32213c23d8ef30cca1812003c4e1110e001c03bc2cb11d1001e270888707c601dc1f4853509921a041f183af087a30543e883e302ee200c03b883f07d221cc2848129009a213c1da8007173221ec0e68ff90df63942284c4a1094e121c21d44e18dee05dc401807707d2190c27086651bc2305427a88730fa214d45b089e710f513864168803067e418a1f1c509110a3874284888509c20f8c3f5817700ee0fa441688030fa221cc0bc85f11e962cfc685867b06323fc2306c47312de159c2c9ce51039a3fe41f5450980ee138457c83e30fd605dc40186230bba14542c9850900f611146268461059220b417f862f11aa283a284c4e107c61fac2ee817710061f4413e807715f208c42848c4d05921832284c3e30fd617740bb880309c21f4413e8231010a1424482860d981a20b2284c17707d221cc1f187eb09c2164c2ee80770a12200c3e887eb1dc229e426b814111d9164e1f187eb02ee200c1f488730fa205e403b85f10a6a181437b882d167e1a046854515910a184c42e44e1859605dc3048ae7109e217427085151109138633286890cf6138228ac3e30fd621a42ef83e910e612a40bb861314090f8e03b8177044a07921dccd1b0099089604388a100b9079657c8e4e82ef213c37b915d110e0fa443985ef1692217423d8583105a221c33282b707d23ab488840f9810e389a03bc85d07c60b241bb904b07820fa4439809d0e9e14544018779046201dc51f88870c3205dc2c98fb90c1a09f443484f50bbe12a40a58a5b01f2)))) (q (q (ReplayFast.packedGroup 6 0x427c3ed880b103207b439888130a3e3e0440f88111de615dc49bcc930f110ffe1f984671016016440c81ed18f2160c28f881d0e62204a1f9c80f07e61a3402c88190d02207c33281ed0d4620421f9c7f300b211845a1860511f61824406852704f21f041f981e518121e94014880f1c6a115c1ff8a5708890ffe1d8804907fe2a4a1f9c7db00b2181429387c111f6204c40c83f30de7207c64b8f7887e7016447d88130fb618142938cc50f82182413c87f31032190c1f9881d0606205c00a842b10162c24176822120560de21f9c80f00b2181429387c10c1209e447d881309ea2d0c406881903da1bcc3b78cc10e622d2c405830501b61bdc3d28e35126e0fcc4fe493788ae1ba45d249338606204a2c6c51b1491059e09c8166811f1a345a140778b1a023a02cc05908ce01da3c8c52b12a10fbe63687a480ef203c03b881510321a0440f8665152e204203bc81500ee1f0402c88190a062d241f7881f08f21b3c40b857920691b3e3678c2487df204440a8819101619c454b880e80b3206403b87c11266202c3f9828307de2054281817900b2125c40681e50f221e92499cc0907df205403b87c10fe61f6c499881f1fc2202c37b87a500b21a345c183ef101924ce34080770f821fcc40a88190a0605e42f88059170620344998905101e0ed4683880b0fb62cfc1988c24926701645c1880d12661fca1f7cbbf101d01de03b83ef058e202c40a87f30be20164296881903da3e0440f8b090cf719c449b43ef87de199440a80770fe617c440c81ed0d021a34500881e87df2a9c02c4077a1ba016602c83ef2086016434083ef1f9e203433d87f300ee24ce3d288150be2203c71a83b5150519ee1f7903d00b10fbe40a87c107de19ec405846718121fcc3ed85f113d119ee02c83ef08f21a0440989270cf624f43ed467b902a1f043f981790be20ddc02c83ef11d209e44ce881912fe3094198893288f31a0489643ef80b21a0440987c1120a403c5a4880b0fb61fcc1f7881d0cf622d21f7ce8322a9023e22b83b50bde113c23c808f07dd267602c86650c0a204c29a867b103a267484f49e984fa05e471a879480b320547aa881d103e205440c858113d20164515c6872259016640a858300ee01624f4c6870dee44b24cec68312763e9474a497f9016205c2bc88130a96422a33dc67b02e6005482586050856202c3f9853105da1f048aa87db14562dea45ac6811fe501de405881503da206403b881f0bd240ac2c0897f103a160c45a497f9016207c8158819103e3d542f4858121ba2c2456d496b8d0e25065a4912c924f2064248c81d180a1cc20b9c67d102e25ac39a8813095620642a5894116d20d6c40a880f09ee05cc40d89050cbe1e9423b8bbb101a436c3e089d114b61f6a0b9c96b10321cd4409894116d2205433e835b00c2019440b854b13d205cc3f98f2b194a249c248863d071e09ba493cd8b124e3f7a36bc12d055e0e7a0b9c96b12822da440a867d101e206439a881309ee0d6c40b854b095605cc3d2812d0dae26743ed822912fd27a64b58735102625045b488150cfa203c40c84f706b6205c2a584ab1e7619843f9820d13d2267609686d7073e1f6c162897f94b61f024a0c96b0cfa267485887f3128225fc40d880f10321cd40b987a5025a19f45f349e98f4a05ce22c88130bae205427b817292ff19f4482865f0f4a0cc44078a4d12761f6a4a0d0b112821c2c678496b8cfa202c851881b219e206482b90b112d610a421b843919e227a487d908d102a148432f897f020615ac4b784a093d342c440d88190cf219f440b88130a16152c4f4865a92d7415c85890a3219e203c40c881b101619f484788131f2620548468df1130a09e43e0849d1af611bc4b5815f180d3e4e40988191036142c2eb880b0cf219f47c985e70fe5423e858880b0cfa43ec84688150a423e4c32f836d0206128c238846f123a25fa846cd150fb5415e851881b1016206433c867d20ae423c84687f3102a0a1c6f890fb15ba1f6a82bd0a31036202c40c867921c61f0484c881321f20da482b87f2a1f3206c6f8828705261fcc69d87da9be320646f8881aa1331f0433c867d21f61f6c14990991a82345440a50998fb6176432c904d2131438e851881b1016206433c829d21c643ec3ed85d912f1438e405881910360a746f8c6790bca37c2869c5171c05433e851881b1016434c3ed85d90526203440784551016433c40c50d3a146206c406880f08aa438c87d881920d6204a867c6790bf53e4e82490b112823e4c32f50a38cfa428c4098b8308d6019c31e90af923a15a4852c0e70a11428e235867d09762904807912c83db30140f68a68980b2bcc40e41ed88d62c1440f867d0c7200540f6904b1ee107b62af881303da206c3f990a31032230c40541ed83da157c2a48687180a30947b8cb05103d30164058c0506dd07b6405856712de206445e86650ce219e440f881b184a10ac0f686591ee107b6579881d1032312c3ed880b03da15242af8813180a19e440d8c97102a269485787c0980b2bcc40e904b0fe6204c21582ed1032312c3ed8c050f82429440d8c97215f3f4c89650a584f622920f6c42b21f207b42a150a3850e0054405507386b20ab41cc506382c225ba69bcd371ed3057402e4a8986822a22580cb01103e20646608f6891c3148c4708c70a097) (ReplayFast.packedGroup 6 0xc0c4014147992e1a047c086090a4e16c43e887bf173a2d243e18aa700b21ef42ef854b08f2326c3ea40e980f21a040748f810c12149c3de8279192e3e0429387cf09561f442a587c90e461d8c373868116861f1427a8609154e016401285df0f8e12fc1d283a7098215440a380c50c0e0cc46a0880c8c0f2fe45d4879f05921f0a074c0e9154e325c340860715da1d2432d4aed9ae211ac66e8a408c0f067412f8aa700b2325c03c86810cb61824858876d059a181c181912681d31a043308fe31f02182427a827901d21d2255ccf75109d03a603c8c97154e03a402c4a4f8e6220aa4e7c30310b51d2658187ee81d3373c52d89cd20dd01e63408cef0fca01e407487490cc211dc4248609120a38dc13c82c70f5e1ff43e580910be6273c5a18b0f1071273e7c688648e9315dc0748c2500f21a047c086091c6e13d416387fd0f962f8c4328a5d182d03a603c8cef0fca1a04198835306b60d641ae8cc70ffa001407490a7025a1ebc657884881d301e41ad90b100120d4c02c88570be233bc3f28681149e37dc4368dcf05ee182478a8c3c80f333bc3f28681104e01e436788670e920da485880e9149e21b4308886881d301e43a4836906d600148588cef0d021b3c41388570be2429c20d8869093a1184074812f0b0637dc4368dcf0cee189a3a4c0790d022d243d7868100f2197c5f18477109221945dd88390e920ad455c47498d0201e43678aed08f221b21eac68106c62eb4849865d056e122485884870426330203cccef0d0201e44368f8108f22f9423590f30d2229041948c97025202147f984a707aa1112348c46b0d022f9423c860920b6186e18b8445016a42a22f8c0250c4231340f6424588d6290203cc86919de209c42b86131bbe348433b8079192e379a03cc8690cee33c402c8cef1a421f943fe827b0c36215c30990150e8621942f8874914c2091412189cf00f21a42678ccef1a42215c3098c4d1bcd33be340893d0c121ff416087cb10d233bc5538c4d1f8e2192677ccc510da302441388690d02182416087cb127a1ff46228058998b403c23c4a2d83de1a04604893d07ea28b480790b10cb62b046bd88f70ace169203bcfdd10e621743da874f107e21ec3e885ef00ed33067fd8d0e980f367c3e24be79ed61e8414487d897c71a045934bc1977e20025bdc8af0f892ce60bc8a64964f35048224b038d023e0429387bd0c1209e4553805921623504580c7eb06b60da43ee8df3164e1f62553c6810d831b0481790b091b714c47c044f78fc212ec3ed8623154e33543f38f3f22523e04626853115a61ef427b8b010fba38dc46d4b0189ee3a22553c7db0a4a2d0c7c086650fc62a9c3f88b931de52b2e10287e2954f1fc42f5860f00ba1f8c4ccc47b1f610e0e6fb8a8300b2190c4cc8aa70aae119c1c14aa78c862ce47b34a838c86455c73d4a498c861f7489780308023004402e8c2703ae407477780051b2a2a3a03bc02900ed285e57a88b0942b0aa45ec4a018e9201624fed0b1186127a62328aca93b733dc4ba49b988b2270a4bfc4550bf924ce2308a1c924f116c2fe48178cce28a22a7c5550a9e1c02409c31b03be0ea4474435786aa0d5c002480da1621982248c68513710496092910287df17646e24341995209ba19ec481068219320b4c2b119dd016602c833d0a3e05a43ed849110160fbc7c08a3b103e287440e433d8922202c0b487db07de016419e8527101a20746028f81142e207a406c059067a149c51d433d82d233143e08813067a12444058169124e1f6a19ec33d0f4a12444058059103231b447b880c892305a43ed805909221a245f188191236205c3e089330de60162248c05909221bce28f89168923206402c9137102605a43ed881d00b21f0424886690de512460b487db103a155c2ee8c0507de189a19ec1690fb60fbc02c833d056e2d245db88130bbe1244482890916022072248c7db10262064405868709210cf602c81690fb60fbc19e8b43203e1994405897f103a301450a499d82822f024bfc059067a23de3438b42867b016419e86651676202c84f902b11ee207a19ec05902d20fbc19e8b3b05921a245db881d180a37dc6608626867b202c3f9805921be1f040b487db1032088419e881d0d0e23ec409897f103e00fc7b7881705da10aa4bfc05911ef325c867433d83da0fbc02c8f85143a204c8ad881e82d301640b4833d21be0ffe81881e4867b0ffc15e88f7213e0cf247bc05910320ffc15e880b05821f0423584790d0e2dec40f88fb102e00fc409433d82d20ffc15e8059103a0cf428f8f81103e20640f688110d46203a128c25102ca133c474ccf7088918d601489f702e21e242bb8fee867b07b41f78f351025045e19e811706f90ffe02c83ef11d22edc30488130d0e20742ed8b0082d30ffc2208059072a0aac12c825703ee2ff45db88f702d10e56155875d21be2d2407c8bdb15f207dc68d8a1b009a0e543438de287ff0aac02c86351692021c1ff844491ef0aac0c788f68c6b0fcc02c43ff80ba10fc649825704b229dc31a81591a050fce155897e87df016423083f307fe0aac1f78445010e25fe64988f784de2c0c47b43ef80b220641f983ff127a1a1c4af851f0a4a203481b87c108ce202c1d88de313b62f6c0a083ee87ff0ffc4bf880e87ff1f6c1ff8a2a92ff0fcc233881d00b2)) (q (ReplayFast.packedGroup 6 0x3d7c3e8400180123e0427a868111f60004426884f1e8a08840d98aa6800300040048f810a5613d403c8077107e36fc23c8842836719dc6dd4077800201e4340800911f63e0427a852b0a5a0ed403b40bb8a9a38ea03bc5ef14261e3c03b40798bde00940048f810a561a04304883d0f662efc40082ab07aa1fa402c823300f221fc2ee85d280f33e0427a868121d6051a000c00100f212c423c887e80f30004340800911f611e443b40018d0200243048f810a5a14ac27a88fb000201641ea86e70aee01e443888731052352c3e640798962200441e884d177e1eca000c5d10b8a009413c80790556389405d84b1096612d43a5878b0e12216c43d87cf109a20ac3d987e90e7a03f434a80010d8603a462e85590ab603140e440e98b0a3e5205dce250b8a212c3a387050f0e216443888730fce1ec441487cd0e7a12dc25c854d0cee03f462e869505e615f4455407985ae00942e885cb0b8a1d044978a6280130024074868100f2168c2d08be3017342c40028063080101e634080790cbe1a043048f81001203a445a8535058e2b04031872480f303a4858821704261a043048f81001214d40d98aec801303a403c8681001242c42cf85a3004a02e47c088db09ea02ec02c84c5048a1542262c0bb00b21a0430482791f0213d446d80b901d2002485885a300f2403c49e84cd08f2388205dc2d7017603a400490b10426085c32c80790d2213143f584f70fdd1316340860905c6093457640bb80f2177c11e86810c1209e47c084f511b603a400490b10b3e168c52e8025098a052c3e687c70bde02ec2e983d5223d13162ef84c10a92373c5f4863b07b72cc402c40bb8ba63b0411888008173241423c80e9001242c42d18e371812167c10982170cb2122405c8ccb149d02e617182eb061a0332004c0e90d0202e40048609168602ec32f436d95721f1a05dce33086e32c205cc0e91392086419887490d023e043048b4311b609e405c8a2d098a242c367842b06da368416682ed020612941ed80bb00f62822485c68119623cf46fe8b491251131634880b99f0213d446d8681168618244e480e90aee01e44858c4d19460d9c52e8437214e109487080b912ee0f7c1d184c5140d242e340860904f23e0427a88db168603a44e4807900b22834367890a941b01640128cb10aa224f46fe49c98d02197a485c4cd1c411d2607486810e92197c46cc2191c791d26074868100c610dc85390e1015e1822074c0e90d0224f460486e700b201e43a487f511b2201c208880291b33314074474991b203a43408609058209e449e900f18121b9c02c80790e92242c64b8a0d104620ac25589c90bb611e44184a0d81d2403c5068a61154f11e44294a6181d2403c50686810dce24f446c8c09154e11dc23c8843161e1ee2506c6810dce03a48078609058209e402c8a0d0f8e306c4274a0d941a1e7c6228e4e941b0ccc35c490b80b2212c48588288e93016411b84db095240fc1998a0d0666136c3a448d981d21a0430482c104f23e0427a893d201e3024373805900f214942668a611fc620c43ea880706662362530c6810dce03a4604893d1f0213d430482c10a4a403c03c8279099a298423c880694c303a434086e71f0218241608525201e09e41988a6095db04fc02e4a6180b208dc46c8a0d8f3e2fe43e348d980b21d2611b8ab4899b2bcc2ed8059099a0cc47458e73184a17c419986771b7917c63fa8e2d105513366d084cd0f8620a45e487f4899b368420888030fa22ce443944118bb63272074c0e9099a212c07484cd141a236441d87490ffe1a0437384111fa62a9c3d88477161d104607484cd10b21d243ff85f30d021b9c3f38a0d00f2177c2f88410941b03a446c8f810d02283430444cd91b21a043048f8101d21334506c2c70a69181e3ec87df17361ef2266c4cd11b21f7c3a487d901d21a043738ff30f422a9c23b8b0f0fc1133603c88d90d021d2430380e90dce28347e98aa708ee13324abc85d0e622092266cda10bbe12a402c84cd0ff617c42e944cd899a1a0430482790666255c41a8bf90f51255e2ef84a915da255c5304aeda22e188458787ac954f19846fe8ac0941b23647c080e90a69236634086e7141a3f8c6b89115000a0d6c1228681141a3f8c88a8d71000a084446c8546941b236c7c086810c1209e427a874901d21b9c02c80791bee2a9c612865b0da642c4166800715da2c043e687d51a2212a45798a0c96031b4c34086e716022c0c5798731134a20a2581c9a510ed2c063408da10da61b9c02c855710ee20c459c880695db1fbc58087bc954f1d2430380e9149f00946d08a5d1bee174a2a8cdcf14ba37dc2a8474981d21a04373805900f21b3c0a3802514ba37dc7c08609173a13d415a8dcf0aa31d242a887ee8e931d245068fd510e1283626089a51c8e1cc43e14749a0fe20b2303c6810dce331c0a386068dcf1974506865a8c0f03a434086cf07aa016411987ef1f0218245ce84f5056a15422d8c65b1e5642c22a8c7dd15a644e2074c681192e2a9c02c80e90b8e08cc6638b9d028e1f746e785b081d3325c01280790d0215445ce814701d21fa443f8a4f10f5051e6b891151e560012074c0e90d0215445ce8079028e325c6fb8dcf0c0e1f74181882c8c0f2a9c02c874d0b632a9c02c87eb19361fba2a8c0e900f2051c64b87d91002) (q (ReplayFast.packedGroup 6 0xb7651d8249849210043218475170a1a2459d82dd1b3a393a16ec4011c86092423a8b850be21494811862f0af6213423d845708ce21343448b3b05b918be2008e430a4a408c2f88475170a119c401884f0c3711ec58744758492100430d857b08e9186e200861b0bd6213230dc40110f619c412485f1109a11ec3038bb500b1181e343860908d6416c5f2861b225917c642e857b10b510060008400817f20fc41e87c5107202fc2c787de8ba30c0c3ec458f8956296a200c24912d609243438881110e163c28f90210956152c29285270fae13d43048a5b172607944a642498ab6147c6e7852709ea0924200887f0f9e174437b87b28ba321ec2c288670bb6216c2bb802518121fa40a58295139a016446888810b12161c5a58307060a189c43d858508c61a7c2338801109a0d2e1a582048b0b19a42c244018802000475d4401800209242ad851f0a4e13d481084010af61f4476786308803156c28f82490a4e1f5c20090208b971a3449d8a5b0fe11006443830318122e4a124c55b0a3e00042e58ebb04922e1441942498ab6147c00090210b9637846e780250802217444385910002455c443878f0e1a1d3c2ed8a4b1db2119423182490d3910062ad851f0002408429385cb1bc200942be857b0afe10043eb900d10c620241108b93143e1cb42318301050600043cd87170eb6287c396846505da1a5c5ed88ab022e1eea2e5c0011bc240846e7802510f621fc42d882b1102176c2c3858914963b6423284630d3e21342f58a888b8b215c18187e28b1f3d8443c455b8b1e390c2ad80011ec1163e721858d8002221a2c2c0011101156e00088788aa321dc442857910fd1006446855b0aa210022adc8871ec221e428f80250ab62d24346900d17262854176902c8ab7221c7b08879004a119c80683f3172515462338e0e89ef3d9443b44cd911e36d42fa8d8c898b1a1c13444b98a3e134225bc8f100b112ce29489ae83e70d64157812d0dae0e6c0f9911884170c7c105825488f30aec577433d880238ba124c33d0d4e163c124444388ea110c4424475800e28aa221c87b10d2119c200872c885b115c22544058baa175c2ec8831104e34dc3ee44018c460f860008de087ab190c102847b16123ec476a438f8a0211543368dc50b863a02192c96f064a25bc0b2825b12de059423a891d0886135a1c4c7d90fba1ef41c487ed05e61f9c1ea838f0fe219bc4ad438f87aa0e3c3f787bd07121fb417987e70fb20f843f387dd0cfa2a7c1348ad287c31f640bc87dd07c210046c787e488030c6454f43e18a0e19946d943d5871e1ef41c487ed05e61f9c28387d90b8a385460b87ef0aee2b4c01385430e8a2e9c73e8f9882c30e243f68b9502c10e3e3de83890fda0bcc3f385070fba376c33a8db285e70e243f687dd071e1fbc6ec867505e50e3e3f183890fda1e843ee87d90fc22fec3ed838f0fe239443378204871f19f436043898fc200043ee87f11ca22b2c33887ea82c3190c72887dd0cde058447142f38f4241640d9c459019d058630c87e280131f7432187eb0ce200220a4c1610379045644380fd911a20cc208886e817333d44b840798c1e22c2004c7e712f61f62000c0090d0200045a4800712ee18241648f810a5614b447d807901fa045405c81b30fce18440a48876836713d40a48e93096215e405d8b7a8173045402c807901720094004868100022d244bb860905923e0429684bb16ea1f742f885dd1d26052620b8a391665045607e807900121a040008b490c120b247c0852d0a5612ec08a8b7510421f0c64187f4822b1a0437385770012453407e8001000e3e0429684f511f604543e68d4b10ed045600480fd00f21a040008b4911f636840038f810a5a14ac27a8c0701fa002434088fb0172453400080071f0214ac05d8dac81fb01e4004868100022d2447d8da1017218241648f810a5a14ac27a883d0f9e21c440083b502f203f474286e681fb2004500882a80f302e403c884c817300243408001169218241648f810a5623ec6268c2504760fd46e680b880f30024340800116921fe47c0852d0f8e23ec4258c5b000d01de7c4884c800300043408609029242c408a836511a2084c03b838f05c501de000814921620454468820d06ca002471b868111f630247c0852d0a562ac439a86d31b5a121c3858025073a0bb403b80fd00f21a04000814921620454468820d1e2210141b2839d061a11840008c09036501de0008681001223ec71b8f810a5a14ac243860904f201da0d9c08b0889052636986810012182447d865b0cbe32c41c490a6822b00240008e3718121c2c36987350d0218247c0852d0a5613d447d84772162121c6d6835b0cba15dc6068cc7004a0ddc07e84b10c0e177477284b1115e29ac5ae40fd907a1ecc5e08cb280f312c42a686070bba18ba03bcda1109620ec3d887cd0ffe00a422b8091022900060048f810a561a0447d8001189a3094367823b1bfa37348588ac080031a040048f810a5a14ac27a88fb0002212c438887310521f34110807707c243ec7368677125e1b9c2bb8dba80ef00247c0852d0d0223ec3e6882910e608843d8852b107621643c387050e8e182413c84f505560f543f3805901fa250c0a4847910ee153433b90010b1a0bcc08c857d085900060048f810a561a0447d8e0100123e04296852b0002) (ReplayFast.packedGroup 6 0x1a067528e4104e118d63e487e300162042318c1f701d601321c5c38b0c9116a685980d919ae11ec2c8c3c310c115be3da904110590e2e3258bdd21ad0a1621c83ab07cd074e7cc855f0e8a1344866854481fb221c06bc11901ae21bc08a888d01fa1a3441982850fe20bfc3eb828f00ba088433283730ade074c3a2813907162d7c48f83790c0623f21c5cc270a8610842d48219157e2df475a43738fe221bc28f8d3883a7017408c80d710de135c1d781d303ae16120e9c0d710de046426b83af01fa134c301851f00ba1a345af858503a604f41378273021a0dca142c05d01fa035c437828502ba134c26b8603088234d2142c11901ae21bc1428a7881fb046406b886f022a223407e88450fae146c47d88790ade21541da838b08ce2d2449e90470f761fc401484570ab601645de8ef68ab701740eb85851ff2156a1c5c0fd108a035c43788fb10f221541da8a9102321f5c28d880902f20e2c3dd81e50b222d7c770833109ca15dc317c99f00b91646404884516763afa1c5cf7f10a9045634389e681af04643eb80d7111a1a1c262801522020164419874d0fe1035e06b80590c4612ec08a80d700b21f5c60484670dee1fc47b589cc81af035c08c8623097618bc02e8049008e075c2ba858481af15dc07e88450fae146c1c580d70fe23024744883281af188c25d900d0d1a119c37b860901ae202225bc1d700b90e2e3118cf481fb12dc3438cf501fa21e41c584b70d0e16443f887d710de19944469153110e155c27e84a911d612fc0a083a30c520bb412a860317ee22b225bc4b70fe224ec1c584b70fe2046488080fd111a1f5c43c893d10de221c41988eb0282155c6f08a990aee2d7c08c805d03ae267c8a4813e8c5f01744cf85cb0be3042406645cb80ba075c3548594896f03f443c838b096e164408c84c5224516463eb888710de31a444644b7871608f4302811901fa0054863888c871703f42c8811881fb0e2c2928a3b01fa12dc0b48cf5201912de3eb886f01fa052c2928a3b111a20242e5827d096d03f644387d710de143c2928a3b111a04643f886bf12be20cc07e822100b201740eb82150626441c650438b8716125c3f8438b82320e2c3c845cb8232149451d880916861a342e584bb1f45172e419888d0fae21bc0a58c888b2315bc3c8458d9a122dda2c2c5430a8a10841f541ed80022cdc67a84c503d9156e571835e842b0b8c5c78f5d042a13b21afc2e306c20d7c002447580ca0184245418d823201fc647852b07822d5c0c68de11d5a3be443f85ed143106362958b570232001c03f8c8f004a19a424b8475031a17042ee8e51143111d64008ecb21a106363a882cb092e001c2958b57191e06343fa86110fb106361d68497023219a429580250bda11d468480590c2225445b384d51ffa04ec8a18f5d171e06344144475875a125c08c807f0a5600943ee80091ea62f0c16e84d519fa01647fe901918fd110e3fd90d721a1100686b8da684931a3448c411988020464440886f095601fc604824912622ff4422902710f222bc42a42498492223441988870232220419e886f0a9601fc812440182320924446888110de12ac443854b0fe21844419868d0c0a13d430482c70b961f5a124c11910de1a1c12487f10c0e28ac02c86f7182a4482124c68712ee28aa08cc1190d0e250408c86870c0a14b447d8fbc82332204443888d02321fc4308883308ce1a34404860511f614b47dd887882332204443888d0a9a01fc24b8845181220cc19e8bd70fae146c4f841179fb221ba03fc07f0ab600942bb8249022e0004440857f0afa100422184751066188c19e86110fe204642c285c710aa182c16187bb0f361c5c3ad84eb076602442f9854d136e18a4232846306021a5c455847d08a5046603f80010aee092408b855b110210042218475106618443f8825f0231161600088628233000430582c30f76240c3eb811902e213b223ac249122d110e000807f049220240b4800100fe20242008881022e0924221895f0fe1110e00086111065100603f8001049228ec44642dd82fa339a0d6c4f11a9905f61d68c4900b904ce26a813916cd046642a8809152a1a6a08bc58d00ff045c03c82dd110901e61248079122e2e1203cc117109e045c321837700f22e4c124895f1d7219ac10285f080f3045c727829105fe1774335837710f6164432191570f1e1c3472184db0492182c08c819d056a200c75c879d167e01fc099817d00f2092c84a411986ee045c1248e430c160bfc11e80070aee0b3449b8442822f0924012857b05ba21fc08b860b05920adc0d68b8510021cc42f68119170d06b632182491f062e4a08cc11704922d5c5c2857b1c86190c2bb90f50f1231e45c98171202e200208bc57b0c860b7443f8249122e046408b8ee30af6046408b82dd10fe16140128e1b0af60924721860b055620042f682c10f9e245c7658279170a190c6ce82dd10fe125c811851b0c6904661248e430af6182c13c8917170a190c16e887f0aee171c2ed85dd170e2e4c155878912e6200208bc2490af6182c13c8917170a190c6ce82dd10fe161c2c481ad05560b044008ecb0f9e08842c28ce10232045c34f846310b506b6124860b122e2e143218d9d172615ec16e887f05fe161472182490aee009446f8de70a922f0c3c484d3204606b40a08c6d0f9d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c3b3417d8f1e00043cd87730a7a013c028803500a600cc01b808316da1ab43c740a7809e014401a8053006600dc0418b6d00da01a413e81a8810700d4029803700a200cc02780830d3e029c0a0817d0e0212ac0d587930f1e152c46041ab806a00dc027805100a600cc0be8701014e05042df833d035516fe01a8053006e0144019804f01061a7c0be870100da01bc2df84f50f1e01fc2dcc54b0b710cf6287878e82fb029c0a0808302fa1ddc19e87930f1e01fc28d81ab04f231d43328bee867b0cf4367c54f0f1d0cf60be87770a3a0cf470185d50bb21e5c69b8766867b0cf43cd80a7052e0a2c14e87670ed61dcc0ae802112210cf60be87770a3a00d4029803700a200cc02780830d3e1e3c2bd8bee82fb0cf40be45bb8bca19220bec52102fa13ba19ec78f010601b40378bc30a920cf43c9807f21ca2d0a19ec78f0776029c0a085190679153e33986790a9e1e5a19ec06d00d206ac0d2827905160a740b8876b0ee60d5c13740a7867a1e4c0538767052e17642dd879711d61e3a2ddc0a70ece0cf43c9878f0bb20a5c28c8beb12f219e42a7c7350ee50cf601a8053006e0144019804f01061a7c3c7833d0a92152c5e58782867b020c19e879700fe1e3c036806f0d0e2d0c3bb851b0b710cf601a8053006e0144019804f01061a7c19e84e700da01bc3c7807f0b75139e369878e867b014c028804f006e00cc2a48bcb0a9d029e0538793067a1e3c369879709ce1dcc29ec6710d9d139e18f8eda867b029c3c980830f1e00d4029803700a200cc027869f00fe01b403785bb17de15242a584f509a61e0a053c4e7067a01ec447806900d60a84053433d8a7a1d7c150833c8a7b23d43b9829d0a7a096c1768f9a91eb0aec12c44e791ea09e4273825891eb139c19e48d188b6223a273c8d10ef50cf619e84e70f2e096c18f86bf8ee614f633c878e89cf19cc3c7433d91ea1d843cb825b05da0c7c7cd877282672bd4313408381061e5c0ce84e702660cf429e89050d7e1e4c2ea8dc50f26242c3bb8af908b61d7c15d8915825a286a485c7930ef6234422c875f0576204c5ec49058a7a04cc27388f50d7e1e4a47ac5190f1d14f6273808302660cf43cb87730a7a1e4c2ea829d11b725e43c7453d89ce14f42dfc2790c1514f6099877309ce020c19e87971f363c1c17682f106621dbc267caab00b90cf63cb833d0cca24543c9866711b504ce041879700da014c028804f006e00cc03780350f1e04cc38085570a1e16fc33488db067904ce267878f0266020c3cb84e700da01bc29e84d30aee165c2a4890b0f3514f609984e709a614f42a344cf89ce23d426784ec91eb04cc2738ad4899f04f402e44b9852e25e20b5cad10e0d04ce0ce805300a2013c01b8033006a04cc380816b02721e3c041879709ce01b403785570a1e23d427641338f1e1d9c0ce8745099e020c3cb84e700da01bc4828793097204cc2a484ed0aee165c07e890b8cd216ea267c4cf0a8615142cc86fa920b177414b88eb8ce625e2376c5d9150d020e041878309ce157c475909b0dda3e6484d855f09a207641fc896f1e0923ae0ce84e70106074c3c140838f1e020c00a87730cf219c445ac6cf0f25020e27380830f2622d413c8fae916b020c3c991050f1e143c25d819d20f1020e3c7850f0bae22d43b988eb1c060a8414582970ebe1dac3b38083063e28f2475c8b50d161dca45ac78f11030a7446144e7833a23ac48284e70f26005434391050ee6411c5a48cc30ecd139e48288eb04f222040ce829d05420a2c14b87730ebe1dac3b3831f19fe095450589eb192622d42738cfa920b1e5c4758035006e013c02880530066220438089050f260a74150828b052e1dcc3af876b0ece176c48585570f1d242e39e879b0cce183c31482ed1429241601a8037009e0144029803311021c0427a806d00de00043c780fd0aae19a42df48eb806a00dc027805100a600cc440870109ea01b403788eb0f261e3c48291050f2e155c60480011bc216fa482c19d110213d483c49038d0e10aa47ac5770b7123ae01a8037009e0144029803311021c0427a878f0bae230c543877311b71cf43cd48d188b2223e043875e9103147c3c985210eee223c8768880911f147c3c982a1111e1d7a440c78f11021e4a447c88f0a3e1e4c13c829d05161dcc3b58a0b192622d62798d5504e5223e1d985210eee147c3c984f521da01a403783ca9103260c332867313ce1e5a41ecfbf00b9088e10082228f232c7c7014789914a221a3a6c2b912c90466115804c81fb03f408c8fc319ea046407e890710de3f0c44688870aae436c419874d1bc222c23a6c0fd023224c43f8474989a607b60ab805c82331d2434688330d0e223408c81ed110e03f43a689030fe21cc469c886e8e9b1d24343888d0cca04640f6888701fa14b443791530aae1d343f888870aae03f431482ed11ea01723a4c84501fa1824302852710f221541da87488e9b1994343868d215a22323a4c0fd05960ad43dd8a8510111d061d1844480471a1436e80228e7b1a142cb865a80471a1432d870b0b3a008a392c70b00091c5e077841b09451c363a986750e65196e32e865b06b642c2384d02922b11c163348e628da719a4367c0010f351b0e54a80308d830eb4222846114451a6e07e87d7052e222a34ac4d11fd615ca348c0891239) (ReplayFast.packedGroup 6 0x17bc3a1815d02ae1c9c391802d00da1d4c3a88c8f04f21b82036c01b002e0a5c487406b8a421354483805d0e4605743a784b90e4d01a60c480539a9a0a9c654405195e61884430404f89ea1344448403780c2018c1af8f5c806b0e4c0e081c30306344a019c77f0f1e1dec036804f00a200d40298033006e01ac5b680690f26000454b879a80db01a43c980830ec601b43cb878f0a7a1dcc163890880db01a4273879280d701ac332806f00d21e4c041876312361e3c338877280d701a43c980830ec601ac5fe876680d7020c3b180690f2601ac81b876a80d7020c3b180690f26149c03589170ee501ae037806d0f2e01ac19f827b12a501b6034879300da020c3b185271f5d01b603780830ec601a43c9806d00d609e416382b50ee60df43b5406f916a01a601a8037009e0144029803300d21c04037850b0f1d029e8038471193101be037878f0cda1e6c33c87730cca00d401b804f00a2014c01980690e02051432d82170d3d01be01a8037009e0144029803300d21c042eb806e80d3020c3b180690daa020c3b18777014e1d9c0b1878f009e014401a8053006600dc0be8b6d09fe01a40a28b6509ae06c41d185b90799029e3c7804f00a200d40298033006e05f45b6854f014e2b720bec0690f1e153c05380830ec6425c3b385d902fa434c3bb417d978601a63c780690a2e10f43bb406980d21d9c2ec878f0a9e01be0538e0280d31e3c2a785f501061d8c0298051009e00dc019803500d21dcc15c817d00de16e43bb90b71ca61dd45b645b981061d8c0b188d104b105f6041876300d21dcc15c81630baa0964348879680df1e3c2a786ac80d305140b880690ed6029c2f2806f14ca1dba037c06f0f1615840be406f8a921e3c2a780830ec6014c028804f006e00cc037803502fa101c51b8b6d15d632020bec0830ec6058c510875f0f1e153c0a28e19184202240d8891d09aa1e5c1d685d50eee116c832414582fa1b3c0a28777014e014c028804f006e00cc01a87010bae14444bf877a82fb05f43bd437d867e0df20bec1450eee014c028804f006e00cc01a845502fa2db42828f0e82fb05143bb8455014e173c25e414582fa1e3c0a28783087b020c483876282fb020c3b1843d0f0e05f43cd8d730f1e19cc33c87970ee62da4392443d80da014c028804f006e00cc0378035087a19940be879b0f1e19e42a784ff0ee61c0432d85770d3e1b742dc469f8f36196c2bb870b00da014c028804f006e00cc0378035000a16742dcc5b90d3d10f605386bf08791dd605388a88da7058c12a46bf81061d8c2ec85d70ece1e0c29781631269048601582c5025a260462c810f021a276c1158120887b22a43c740d1858a0342034c0a700d21d9c2ec86bf0bf61afc21e8773014e020c3b1877b08b21d7c159805d0da625f235fc43d0d7d1b4e1988f068d5b029c2fd443d8d5a10f2076c12d055a14bc4c0802b15ae329c04b8285009a03ac076893f000a10dc59488ec8d5b1dec35680830ec6115448387768d5b00d401b804f00a2014c019870101061d8c156843d0f1e1dec22c875f025a1b4c0a244ab8cda22a221ec0690ece029c47988810f1d051605388a480d31ab43af814501061d8c053806900d610f43c187751e8d10f63af8145014e01a40358b9f028a020c3b180a700a601440278037006600d46a389c316d90f2e153852f1a190516356875f08b21dea053c4ab07961dac140828d050e1d9c3af877301061d8c85b878f028a1e6c34280a70ce6153c3cb831f002a10f47758c98814f1ddc28b8a550f061cd4053414581061d8c85b87770f1e145c33688130af605143c548138cda020c3b190b70eee145c5f743cb895609e4409875f05320a7c3b3877307961e3c041876300a601440278037006600d4447818911c2322c380879b0cda41aa447c78f1102020c3b1805300a2013c01b8033006a2db4447879b0d0a39fc1ac869f1182082483948c180de0c7c3cb867314e1223e3c7806d00de19b42de43cb8f1e020c3b18577111e1e6c44083ca911f1a141ac8e751019204e25586ad0ece0a4c2ec877310261e3c4408dc4879715dc041876300d201bc2c08787031213cc4a383b30a520f2c3bb488181061d8c28584ff0f0623843c3481384f21ab43b382930ee604b43c786d38cca19b4339879b0f2e444c24846ad810616fc3b144ab81061d8c2558773053e0a4c3af87670b7f294451044ab8ef609e4041876308b211543af8777216e00ac09689810ece030c14080850ed612ac01081810b7e0134556843915fa0f9c2948b0c8b7f08ac73444ab87520134010822b030239a219ec813142905f6336878e828b0054053caa90f2d020e0be804f00a200d40298033006e020c5b680a70f26141c3c7866d028906ae18f8da282fb1e3c0be87970f3606ac3b980a70f260674342833d05160a843b581f30ebd0cf605387930ce617540278051006a014c0198037010622a45b641ab814e1e4c0be87970ce617540278051006a014c019803701062db414e88a882fb1e6c0278051006a014c0198037014e1e4c0be90fb0e0206ac440877283571e6c0be81a988d61e620bec04f00a200d40298033006e020c5b680a70f26141c0ce8767052e05f42a7907882fb029c3c985d9052e236a053c04f00a200d40298033006e020c5b6878f0a0605f42338c090ed6)) (q (ReplayFast.packedGroup 6 0x16042f485d5187201aa07dc6170b0217a4207864880d7175430b84ff0b0203ec313806b0b6903ee27f86970c2e16042f486cb0c9217a41f880fb1f151a5e30b85810bd208046dd45f380fe17ca1b0c36100091a4e0aa874c8d231ec422c884a88a31ebc22c884881b7036c228436186c22dba340c87d0fd20a0440045f3974221f22f7c415093d15562f48cb904e5154e2aa85530679173e59687d31e9e20122dcc15d12c5080e6c18cf501fa080c0ce8955156116a660088368a9f219441387cb1fc21f9229ec7c71eda1ef2289c8530f3a1f82286c7cd07861f2a101c0fd1f3e19a47278203107d139e3e887c700661f2454b87cc897342cc23d85a910b903a643b84f71de22252019c7d10cd21f5200bc017006603a20a7c033029d031600b8033018912b600b84ac88f3005c5c8446d802e00cc3b444538066005c5a8445180662e9221ec0170d2510be00b803311550fee00b80330d550fc601980170d4d015600b803300a90f360198698872700cc350437d80661a5a19ec0330d3909ee3e687cb07861f42129c8310faa01c44364241a09e2dac3e54207984e0fec2c2401b840e056467b82411c722ccc20b831514fa094c00d42419c5e081e000866502b205744bb8de1220a25bc304824d0c822a342b881f388062a4a0e1ce4f0c3621720d3ce71103506966e3826e82fb151c20f8ff482ef14a446a405180a2301206bc50710e501be103876480db17d42fe80c90fa21de4434406b87e210ba02bcae910dd0076096801d1b622ab40ef401d825a11e4087809a802f005c0bb40198312357a00bc01704f2006402b8733034a1d4c03687470e76116438f812d003a1c9c14b82810e461cac2948ad7031232a473c401d834a1d4c39d84590e3e005c00c80570e66021c85b872305160cf43954017803206943a980170eae17540368747003a1d3c339850b00d61d0a00ec1a50ea6005c3ab85d51c0619cc3a7401b880e111200cc737034a1d4c00b87570baa1d3c339851703e5005e00b80570e6a1cca00bc0570e661a2c2358c8d0e5e035c3938233002e1c8c39f801b0e5601b43a3818900ae1ccc0d287530bca006400e80cf0f0a01ba00dc1a50ea6179400d80190502099a06bc0170e4611ac02b873300da1d1c566910e802f015c399868b08d632343978743034a1d4c00d80170032144c0e1871f0542035c393831f0f321d6c0d381411b4605f206bc1a50ea60a8406b41c3834a1d4c0e18727052e035a0e1c46b00ae1ccc345812d094e005488780870576340467640d78e8606943a98513144901ae1d6806a80af070c3ab874f034a0ddc38687530baa035c02b872b050e25e20e1c1a50ea6015c39582870385035e0d2875300ae1cac14380d70eae070e2f2801b00321b8423689590e4e0cfc397875b062a2cca06bc1a50ea6015c39582870e46035c38f83770e1a06943a98a29019d035e06b85bf0e4d035e0d2875301ae015e0d2875300ae0a74149829f0e461c9c2df871e80af01b43a3805d034a1d4c06780570eb60ddc00d801702ee115422c87370e3e1d3c0e187230a3227da0e1c52900560acc7cb4177834a1d4c06785e51629015e39d8057003209ea02bc1a50ea605dc391829d0cde01b43a384550e6e070c2bb80570a420b7202bc1a500ae1d4a0e1c1a50ea60a7433781c300af015c3a141c3834a1d4c22a87370cde01b43a38bc30a921d3c28c89f082ef06943a981c30e7605dc22a89070e6d05de03687470386148c0bb871f0566343439381a5183e1d4a0bbc1c3034a1d4c337829f0e7611640d2875312ce05dc39341c38e8606943a981c30e6e14442eb866f034a1d4c0f9c94f0e75070e0d287530bae01b43a381890a52070c1dd81f30e3e0acc654868083e71cec0d287530cde0a7c51341c380da1d1c29488a683631a140f941a580da1d1c0d287370a4a06c448b8732836306c4395806d0e8e069439b801b002e00043ad81c30e4e40c44988af70e9e1c8c4fb84970a1e1d0a0e1c73b0be6006c50841b180da1d1c0d287370a4a257c39381a50e6e01b43a3875d04f2149400088f70eb61d3c3ab860f0e620bfc50e874308c209020d2c73b00da1d1c00d80170e9e070c22b871f0dee06c486f87330e4608844fb81a5051e0a0c0a0872701f21caa13dc6e90e7d070e000875b0e76070c23d873e836300043ad874f09ea143428d891714761d0c39187330eae1d242a481b083871cec000875b0bd611420d8c06d0e8e2ff446f872682fb3364395406d80da1cea0bbc0170032058c1e58f4714421cdc03d871f08b6028a06bc2930bca1b82036c019003a17bc39f817700da035c3a9406d8e7e17bc00c801d00da1d4c0bbc45308f6051600080fc80df05dc3ad406d9f6e115439b806f0bde006c00e84c70e860eb403640d789fe1d3a037c5ef0036007427a81b100de1d4c3a7852d09ea17bc00d801d00023a7406b406f89ea17bc00d801d03623edc22a873702fa1c9c297806f028905f600c801d17aa13d42f7801b003a05f40d8c4c70e8505f622c871f08aa1cdc29783ad00de020a0a2c019028a14bc68b8736828b17643a784db0bea13d42f787230a6e0a5c1d685fd08b21c7c70e84d7003a29e4509874a8107021c22284d7129633da037c4f5028201bc7b4872680df1c8c00d8017052e069a036c4db0e8622b426a805d0282) (q (ReplayFast.packedGroup 6 0x1eb40b5803700b203f416087c9028a215c412911d053600fc42d8903048509f60b5803701fa0b043e4814510ae1bdc412803f10b6240c43085db078618d442c90310885090e43082f113fd05ae0b58c090fc6090c430885d006e016407e81450e0a215a121c16b05821f240a2885710ba0c7c00a867a82d70bb401b805901fa0b043e4882502d61fec42e8671181505ae176816b006e03f488e882505821f2442e8583044219c488487ac82d7209407e88610cd61cda01bc5c5028a215c37e8861006e1f8c4ab816b05da0b043e4814510ae00dc3f1814b0dfa2184346830b10ba1e042ab8b4b04f20a5413e87ad0ff6349c1a68c610dad08560a585db046209f4121416b806e1f8c37e88610b8a051442b885d0e6220943468215056225241a6816b1ac5085639182150662133a10ac6fd10c200dc3f182c1028a215c07e885d0ff6171439888250d1a0f0c42c8847149a1eb45ab812d059214941cd8af906a23fda01bc14505821c8c604882510ae1bf443087c910ba00dc3c08557044212dc3a94037806e1c8c16182ab0dfa218407e8c09104a19ac2e2885d074212dc10a8f5d05c6180c292806508ea2b0201bc14505821c8c604882510ae1bf443087c90c1613d442e8557044212dc3a9825705d200dc5ad47538626441c5f84737828a215c43085db0b8a2a9442e47238e461f8c39b8c0910491cde0a288570dfa436443080fd05821f24335885d00fe2a62391c85b10ba051442b82c106061f2237ec2c10f92051442b885d03de131433dc9cf0fc5171607e802519ea131458245919f620172221c39503c910062c3842e86930b043e481450b890b060a2885705821eb460a90df10b2217400086870b2203f2160c14510ae000407e82c10d0e1a3442e8861104a155c1e1885917fa1d8a160c00101fa182416382b5058220943fd87530fc509461a48bd0828b19ec0a2868d104905160a2885d0e461f24128840110b2140c221425186ee09442bb858110b2147c87a84ed18f21f8c0b887fb21ae192e2f68b3e88870ddc33d86fd0c86094467a8665080221641d085e9191e0adc41b8847076a13940b888fd0dfa19ec321840110b2199467a8a428803094437e864319ea0ddc33d86650a3e31e422142518f5a1c8c3e4867b06ee190c01682510e8620dc014885d10b2160437e8cf50bd21994325833105360e84281886118da27dc0a0817104de180c69e8c5c874321642f4840084a3147c391837704a2134c5e183a084a32edc28f87230cf61bf43218cf506ee19942a487650ff6435c16685ed04a213541d787371cbe022402e8e19134215dc7dc47378e6e21723b2cbb70dfa2184155876391be1f8a3afc745199d1d6e4ca855a8e4743743918fc5005e1d6c3f18bfd1f511d6e3d687fb0ea731cc42347238dfa21847d987ad21de1f8c14887230ff608c44ce8b808e470ad43a846fd8d0e19ee2fa8753104a000407e87230bda0cfc47d88590eb6217437e867a8eb7217400080fd0ea62094430866b19ea23ec42c91410e471c8c430875b10b2147c51d475b800203f442387fb1fb61f24391886110ba2e0c41b851b076a277c08a885a8eaf2d6402c47238ff624f439143a182820e82391c7fb1fb6000442380fd0bd621743a988250cd6188c3f187230c6a237c30885490ab6216a3a9cb8316761eb4379885908ce1fec41b8bbf108d1cde628885a8dfb217c012800104d22c1407e417b87f6092c0bd41d391f234dc3a9846b05ea1cdc4f386650abe17043ab84d7075e0c5c0e985d9080a1fc43f187e10dfa1f6a3abc73713ce19942af87450a8615dc3ab85d903a7217c44181d311151d5e3f8874f0fc51d4e29181ed1f311d3e77987e08e6701942d18b188c1b432426941d38abe1ccc428847b03a63fc22dcc5810a0235b20e9c60d0f6e17042e1805d10a2074c2dc8dd90abe1ccc7d845b991061c9c2dc8805140620ba0e9c6431036074c4448dd91aae1c9c72541d38abe34dc5e1874f0d4e074a3a7cd370fda157c399881b0a46220c3e98b590e6a20ba306c643013a1d3c444855f13ce1ccc5e18d3700ba183417a8753137a063c3568b2314ee148c16a475380ba17042e18fb08e9f027432185c10c46376c729805d1c1e1d3c0c78fbf1646206c1528e168e9f2014466885080bf28d41d7805e8e9724348864325863e0c923a3cffb12411d0e295873f875a22b21ecc2c30e550ee6161860b07520f641dc46d58b861b5400485df0a9d1cbe39788268e7743044bb41f5875a1d4429588ad088a241c0fa473788d61a1c51d90f714723a82399c66515751cbe2ef87dc834305540d0472186c61c844a2472b810e1c92393c08705521c9669a805c8e4721842ee87e28e3f16642a3470d80ca018481c4701910a17743f546e18f96177c3de46898d120b3236ec7e30bbe215a36ac7fd0bbe1f62367c5c717e620ba365c5f314651afe222896f02b60172287c6bf0a1e269a35fc7d109fa21ca356c05d031e12f2355c087057e058c12c46a786e601720fac0b7005905260fa814886e7060c25e42dd90c20b742bb885311f6199425d85971de60dca350c2a71a191a7e8658db889330da424c469d80ba057426a41c5838a0172192c3250c791a6633f88ff224a18ea34bc5170fbd103e20384031526021c22240fb853e0a743d785bf0f9501ae27f80fb0962) (ReplayFast.packedGroup 6 0x3f403c866b0c463e8478b83b509363fa415a860b02d6081454b8331000e1ed462f84571ead126e000842d81fa188c335860f097225c205dc079000203f457a88de80f301e405d81f58a5a08ec3a440bb800201e486e8ddd01fa19ac30780bb1d72391205dc00101fa183c335807921ba37743088ecb1c8901e600080fd0cd6177411e86230176126c2f4803100b205143ad807903ea1844779884c83eb126c00080fd098a051400387b503ea213c216883e898b000449980fc8937000407e88730f9a3c0c02c80bb047a188c3ad88730c2221c205dc00101fa02ec43987cd1d6e3d2a05dc0011bba03f433585dd0062016411e86230936200c3df85810a0602ec62e88010a9201740eb85850a862b8c5c7449b8bba2d4a229d01107790f6e41187f90f8e0bc460e43c98246025c06043ab80b203f41c186c285bb00045a18cd483331f8442487311045065e0cb81992292085c4cf41a38be20ba20b0c6d3146e0eac0ef411585f6114a03bc0b9034600de515868712ee001c60a860904f20b2403b82dd006e1cbc3e187dd02960c0c415842b098a0f6a01bc007000203f4338807705ba1a1c7f986090592160c54a8a3b09ea30544bb8037022a1314861807f0a923ddc4f8911a822b000401b80fd0ce22a5402c8b09022a08143f041158bbe1b6203bc6870c120b242c18001152a3054003897701fa0c6447d811500b201dc0b08fa70ce22d6401887c50b721f3216ec6870c120b242c18001152a3054003897701fa1f2c41387e50ce21d5c00080fd098a219c06c89ec8347000407e80b90d0e23dc51d86090a5614c40d1809d12ee0b242c1800705ba153c4c742dd800203f40b086d507920b743fa8ea910510b760008ddd01fa19c40188059098a430c78982dc879300046ee85c501fa1f0c3df87cd0ce23a6a0d1ca2b017100fe51d85310a56000447b80fd007e0f2400a82dd03460cc431b805906863f443ec87fd134a1efa0d1c8f7000228ec2958531007e0f2400a82dd09ea03f47ac88f70002171451d852b0a621a1c3048279007e0f2400a82dd00fe13d407e849b0f9e200443387e902f2052c4d290d10b66068a24dc8f7000217146ee803f002a01fc07e849b0ca228ec2988001006e294c07e449b91ee28ec29585310792005416e849b18b61ff224dc3c90ba223dc51d852b0a620f2400a8c5b05bb21943e6903b10e500fe00088f70d0e182451d85310a5603f416681ef2202016403f8fa705ba21943e68873007e21c216ecfa71bba3a446ee90fc856f43c42aa40e983023c7205cc0e90f7202e44368001111a0adc3328de108ce245c304880709ea0b1c3ea885301220b745a1884308ae1d4a16ec87709ee131a15bc76301d21ee4000888d10a60adc04784671086201c22b80910ea50ade15b876301d20b741f9876885bb000444688531d5a081443042b790a61d8c07487b90002149c5fe9037122e1fbc4038ead149903a600082b721be37fc7bd84f51f6602e407442b7856e0b745a48001006e21dc33288530002223454b8884856f1d9416e8b490cca0adc63c80b90002149457c87690886021c07c8d991a36286c47789eb0e0e126c17584451dde1c6c7fc90088ed302e4000888d070637b43b3c0111fce3f3402e81d714fd1d9623382dc8ea71ba401b42dd85ba02e40008eab11190b76000888d100e17b43ea80b907fe1fbc6fb888500ba37ac43f86f710620f841108e0b1ede075c1768b8f15560e047fa40b98ea6147c05c86ad10a60b741f080011d5a347a3b1c00117311d4e43b82dd10a600044468037110a0f8454b42dd8de621dc000888d12da214c2f580b904921f5423386f71812080c40340b981721d4c2958751166a0aac1d6828505ba1a523a9c0b90e6f1d4459a8742817314ac48b88070002223441883e112da02e2391c3b311291bf62cb84ed09d60eec7fa8635841e4222263c4a9182d117609c8194889f0d8c4cf444188ba0e6a130c3b5089e0984263425d85760972219cb371ee10d2670a8e54844f02141a44019855a0062082c63308d603ac0fd804d2152100c24e8105044e35243cc808a844f127408280eb009a401c04380b306522bf437382271619054e00585f5086611040a990551c051106235863e82a7002c2198b3317ca1a2c22080cf00ba18d454681530cf71e2443741538cf617d437e88691c0613d444880c9030600ac0a990b907cd1bf633d80870bea22944168c2310ba00ac23d89931006060415990e71cce39e453f804d03fe3f2c57e84b3077d1b760c783311cf119ee22882c10b3518d621988bd010a164e22888a50b3510ce23586650c79002e235800b0cca18f4332846b01d6247431c400b801603ac48e84411e821342005c46b0016033c31f8459123a021472689070f3d002e005846b05ea3b5c067844109ae135439a84590a92247427a80850f4e1eec3d9859b0af627c2005ced708d61794067805d1a6e18fc22c813b123a021406f87a10f760ba400587a487431afc2ec843f1a5218e21a8c4730b2625ba1a4c2c521790c2e231846506f90b062858e02848700ac1598243009a07c413ec18100b907c60df81f10381090e1d4843307cd05ae000803790ba03f412180370ce232144128c0902d6240c1a4885a848703f42f58846806f00dc6048242806f00dc07e82c1028a1b7431a424384fa)))) (q (q (ReplayFast.packedGroup 6 0x44c42f449992f2145c21fcbff0f92241c41b435d8a2e262a131c34f1955029e19881610fc60d641a9835d06b61fec52f800504c61cd400a832510b6211c42c885d18b615e43e480a7086e16a2053c685108e0d643fd833102c21f8c21f896f08de293419080a70f5910fe1ad90b10d0a128c1c2863c84c71fec0b5885f02c21f8c2ec85e510c2098c0b8843d82d6217c42e867312f222a470187c910b22d1c5ff4113887a05843f185d90956216408986ec887b05ac42f81610fc61764210c16b10be21745ff8a8687ff25e43e4416182c221721eac71d0f590f360b5885f074b175402f8e02823703d408d43258d0a1db4385865b04bb1684002416184ba0c9442b816b10be19cc02f85d5074a2164701816b10be146428b87c9106e0ae40b043a58ce624e2192c16b10be0974339805f11490976430831f04ba2ccc431425d90ba05ac42f866d10ba21841d281ab0ff60c9442b831f02d6217c12e90a10f590e9643083250282215c00a885b02d62cac42f43258d160c92168c05f12590a2e1e686b280bf05ac42f827901ca02d4412805f0f920a8414587ad0ff604b4043872b01f2286c61981f700e62be40ef8cf714ee10e4570405f81ca017c0b5885f0baa0b4405a882500ba1a4c13c8155140a095202fc85d01ca02d441285570a9a215c02f885a816b05ac42f829d053e02d43e440e58fc605ac42f82990f5a0a043fd82970f920a4c412827905a2039409683a505e611d43428d8a874b211c168812d02d6217c2ea83a510b21ce441b80ed044e2ab442b885d009a0f0c115849110c50e96423816b10be06241b8883706de21721b8c12d005614a41138aad03e201321b7c517129d0bce0b5885f0bca11dc85888630c921934198885d0b0231c442c42d182d6217c339885c859b1994406428582d6217c22c8846843734bc17141e58cfa412c373801f0cbe168c858416990ba05ac42f82930bb2229468a8e0310ae2164089c5170225059e42c8113815a20da072c623161639fc67a40b782d6217c2ea86791c060a4c14f87e3016b16fc3d640b382d6217c3398519053a1d82056c0ad075a41d447440ad920e0eb483a852109aa0e940b38ce706e2254405680b3010a39e453c8499203102ce2908951120e0eb483a84d5074a059c67380ad07aa10fc3a2808b175603ac17480b3145630ac16a40b38aee15247e08597016605a407e80b907c205ac02c80450e9d02ce13c8dd91c1e37a45678dcb1c0a327c22c89970f7502b648383ad0a4213541d2874502822544056849b03ca2eac2e7811305d61cd476b8cc705e6234c2ec88051116214436787b6815b14841d2890712a203940008af10ea202cc16680b7016a02b46c88a7881cb0eb483a89070a4213541d2816719ce30bc1b8805d12a215246cd81131bb20dbc7078cf50166158453c821b0c6202140728e2305a238341cb8c3705e502ce48383ad20ea148426a83a502ce339c1b889510b4e3f0434a847501160a140598aac86df14841d684d520ea059c4a886fd0e663f0434a808b135a0f9c05990b11559044e21f8907075a41d429084d5074a059c673837112a21c2480d8103093e040c08488d90aee366c3a28549085226b431884a105d21994089836f185637647068dcb1bea278c3eb82470f810f562908c9306810e961d6869c86ff15142a18e6508423292165ce2f1bb23b9c764424982ae148c66942478f8e1ef42f58d08846b043c746418da0061aac562407d80fa0894403818d100501f6401807d00021fe440487ff152e05aa112c62300ed07963ae8689168501f6401807d00ee06363348001101101f6112808f100607943df818d0f461bbc3fb851b04921f645f380770bba0b2c3fe855702962d2c182830706fe0e9c19e805d026201f41d2843c80fb08d403e824686ff07943df851b1d310b2e379822484933024112c0770002202476688030ff21a8c0b541e583ca149c03b8ecd122e2ff440187f50fb20dfc0f2852700ee245c1658bfd0fb21fd47668d7f0e91079603b80010c463fa41248bd701761f620c6c1e50fb2063437b87f483cb0f6411283ff03ca1cec0008fe8831b0ddc1ea818d0c06131c5db8078898f1ff427b8807098e200a0c6c18d0c1513de34383d4898f3b3439843d592ee1f6459d87f50c0a01dc03c8ecd0676147c1bfc7310ff90b2e3fa8077000219ac404418d9476201c76682c90fea0b0c3ec88030e621ff47c082cb12a2063470e8a7885970b2c16187d905921fd451d88071d9a1fec03c8f811012181433284bd0ff22a5438683d5032503de77e9090802f16bc00b837901ee0dfa262c70f05cd01e603c80768937247404286be83eb0c5c17a90631f3105161628ade8177188c00080fd00f202ec89e8737104201e400080fd105217a46e885dd0176188c89e90dd0062016411e875b0782380205dc0790fea07d4414800101fa17a430785dd047a188c6e8913d171600c486880590662051405d823b00ba10b60eb8aab15c616120fac079000203f4311913d03ea051405dcdd1105202ec23d8822817717a43078e5880f301e405d8865000203f4307873110e502ee00080790c4602ec2168fe8817702ec00080fd0bd2126c33585dd0062016403c823d0c4601742ad81d71fce3f3453f449b800203f403c862309362c5c7d98fe91fda31cc859449b8002) (ReplayFast.packedGroup 6 0x2a3423580b50ae22ab41d48847088a261402e87c90302040409782b3015209ca05ac16b10be00c4412867921e6218c059c169016212aa053c0b310c101c6029885d10b205ac42f8031104a19e448387c900ba0a7403880a70fc603e469b87ad10c20a1449640a782d6345442f407182d6217c42c815d1a2a1f8a02fc3cd10c1014e02f80ad10ae00c4412816b10be217433c807102d6217c018882510ba19e4294818902d2014c3f1405f82d6217c01888250ff60a1c056885711862172007c847014e05ac42f805f10c642c405a800f08b21eb40b081350fc505860b5885f0062209442e867902d104d669d80871c4e0aa450a81f704de1cac039400f816a017c431816b10be00c4412885d0cf2003c0b0867d026902de0ea8924816700c441280b701661f220b0c86302d6217c01888250cf2051c09ac2d110c104ae22a85fe816b05ac42f87fb00be218c858885d001e02d443085d5025502d60b5885f00622094143805f10c6217433c81f4816302d43f1405f82d6217c09a8859108e11dc42e838f106e13fc02f88610c8611d40188825014e003c0b0805d161a06e43fd80b102e204f44ea817d10b506e633c85e6816309dc137810f01321aec05882b308320f941ef83ad0a6504d602f886110ba003c09a805d030613b42798ec5138104d60b08031104a029c09a816b10be19e41ff416182d6217c2eb85d902c104d60b5885f050e0a7414987fb0f9235343f1405f82d6217c018882510ba19e442385d500be0dbc3948979087d0446698835e814f04440538065091605ac42f8031104a2174053800f06d21fec143820d0f9206e40b5885f0062209433c904d026a216443084ff016d08360b5885f0062209442e8679050e02cc43081f5826a06e64618856814f044401890b114e60dd4053885c80e301c43e440a782da05ac42f800f0372029c28c8bff09fe1f248418858837300c4412816b10be09e402f829d05260a7c43087c90fc61eb418a82550282058c0af896f1e3e2d8a0b6c16b10be17542eb85d910c2058642b8d370fc5029e0b5816d10bd003e21380a7043204440078d68814f00c4412816b10be029c43190b10b46217442c867909fe05841d2886082c321740b5885f0062209433c8847026a215c0b5885f130a1f242eb84ff0cf205a43f18d3b0bce1fea09ac031104a43ec089c1690fc5029e018882502d6217c337857708ee17940538c4e81cb0bfc32582310269029e018882502d6217c337857708ee17940b080a704d200c4412816b10be19bc2bb84770bca3e1a053c031104a05ac42f8653091e218c053843319ea4314072829d05260a7c3e487e30f5a0c5478f40e58ca6029c67a8863218a10cc2e1866510ba05ac42f8e0312f213d428b8bff0f9207d441b855f1541029e32988630cca15dc23b816b0b76217a018c16b10be1794018857710ba039423b80a710c619b4089868b02c333cc324411390ba05ac42f80a710c619b401880e5084e11dc2bb85e508ea169c324843304d233d2053c0e510ba00c40b5885f02c21f8c2ec90b1108e168c42c84ff014e0f5401880e52162168c42c859f10b612c442e816b10be13fc10686590d0a15dc09686d7073e1fec1628c170f91029e01880e52162083432c868502c21f8c0b5885f04f20a64053839e81cb05843f1816b10be044c43181b901ca0a0443089bb0ff506e60dc811310c61a1442e803102d6217c1aa867310c20bcc89983210062044c431816b10be21741aa867310c21cd442b8b3d02c21f8c4dd87fb046205ac42f85d90bca174a1aac85d02d6217c0dc885902c22b743f14321986229a2179c0151e7906e6089832510c5059e78085848227059c089886082cf059c0c3c68b1575059e0b5885f02c21f8c08988610d16059c14b82990f921eb4190897482cf044c430885d02d6217c0b087e30bb22a1c5ff88e71239044e42e816b10be05843f181130a2e13fc0b38bfe8227017c0b586ed10bd00c6018885c814f04b43d6403182d6217c05388610d16044c39a865b10ae218c467866d114a029c430868b006205843f1816b10be0a0414b82990ff61f243d68147025a0c844318d8b05e5044e053801510c1029e0b5885f02c21f8c2ec811302d6217c05381610fc617640c38862806305ac42f81610fc6176401888610372218c089c05f022506e60b5885f0062218405381610fc617640c3c685101a04ae0b5885f0ce6017c454843d12f221640c387c88063029c34580310e6a198400a848d092a019c61590a920e100c6431803102c21f8c0b5885f0ff60a042ec8735084100c6345816b10be05843f185d900621eb414c812b0f9214640a3816d950e218a095c0310f5a1a2c0538161055a046421c802f025620341aa886282570ab408c804b0452061439a816d03710466345890d12ba0e64095811886ab05ac42f866d02c21f8c14c843918c620da018c68b014e05ac42f81610fc617642f282af025a1b5c1cd895d22260c3c21a843908060fdc4318811106e19b40188229000a1504371885b031221644b48846814f05ac42f81610fc6029c0728281052e0a6443087fb0f921eb43458359069a0d541ab812d10c610cc42e832105e6106425043218d1611c44b7846f06423262179c16b10be19b409682f30945044e42e816b10be199c24c8728814f2174053886302d6)) (q (ReplayFast.packedGroup 6 0x182c29a8077000203f4008805900fe091c05fc44307e632fa03fc01100b201dc00080fd067209e430585350c460a0c14d807d07060e543d585eb18f6014e23d800e801301dc311800101fa0044004805300fe09e43ae913d017e1434141829b00fa402c07c8a15010e34140fb83b9088902fe727829b0fa101fe004801100b201dc30a8623000203f403f875d227a0ce405f91570972193205fc2f1067227fc286407f80fe014c15582c3017700442b7805880ff0004008805305562c2403e82c300b201dc07e83db00fe311461f879e80ff30fc3d34053801201dc311800101fa004402c8df71d062a0c012875d04f20eac3de8a810fb9009603b8623000205a2004c01100b201dc30a800101fa125c05680bb0e6e0022008c161017e01dc05d868d1d46000407e80bf0326335c03b862300a60094008807f1d7a05ba0c9c0bf00ee05842ee801100fa08c46d08053004a44c400780bf00ee058405d81ef0d1a1774311800101fa004403e8231047a368402980251706139c10185d308f612c4426416182c202fc000807701fa188c0c987dd03d6068c1ec913c83d701dc0b081930fba188c00080fd017e2f5c89e41a382c2064c3d387dd017e20a4411800101fa0044029807d0f8605e45df8fd7104213f424b88268327000407e80bf00a6004403e8c090fd21f9c48b88d709ea2d843de416f9b4219220b5c13b03d505860b0800100ee19ac07e41618bea058400080b482c3004403e833f017e00446d08053004a391205fc01102c202fc2a4816b015a147c30684bd0e1a064a0b5c0bf00a62bd403b40d98fd621ec434858f0fa102fe008807d000203f42f6805300fe181c01280bf0de6068a05fc05300fe000407e860700ee05ac0b08025002201f40b784f50a4a02fc0fa80d903df1bdc0f741f58cd200cc43d87eb0b1e21a206cc00f01b21e8430d87e081b3003c2f686491de60db406c41ef802201f400080fd0bda014c03f8607004a068e1f0838a82df004403e800101fa17b4029807f004a181448b81a282d7004403e800101fa17b40f78c0907c2014c03f80250715058689b85270c0a004402980250cca000407e8a9500fe0e2a029c16b00ba3ad455580e1019a03fc0b780530c0e127c250868d02c2306420183f7184d058675a8aab01c205820d1c66507150666213841b093d05b6289882282d701740b682e10be201242c2816b0bc6098c0cc859904763f9a0ccc16b02da17c413180e31dea0b84472817d0bdd05ae0b682e1021200440b58ff500020e020b6c05d03ae16540b7816d0b0a309c4ee8dcd1ff20fdc6ad80050206127a0b6c05d0b2a05bc0eb816d061a0e1c69583850d52100c6ad84a282db01742ca88c902da3f3477a8ae302de075c008800107020fac7fa890102d6127c7328fe7015a10ea0b7c1d70076081a0b6c16d0612165402e416d801e07bc05c86130662004402e85950626172c2bb816b06ce03f454a90d482d744cc62a416981763352077c0ef065d05867e6842c8023000400841139e7a043c63340e9827a34c45594011802201da03ccfb11cb1004631180fd0bea119c03c80e9206e0f840b0882702d21f2c434816b05562ee44f885770be6004425b8fe70d52044a0b5c82702d2188c1f0800f0c3222c43f24161815a147c35640e988ce188c07e80bb01d2437439b83e11fba05843ee8b950fd61ef43ad822119d216da0b0d0dd08ce1cdc7ee83e101fa0aac1ec816100fe01740ae825500be152458884e702e236ac4f88fd682c308ec25b805d06fe32d2074c46700f2188c07e800f104e19ac434886501fa2a5c78b40798976003c07e861902c219ac074807906760fcc3f588b102d315240088af480f3188c0b084bb08ce01e466a8a910c46058407480fd0cd612ec00388730972369415584bb01fa017425b8b230e8e0dfc09c83310c9e3f9c883825481d303f40b0866b0976119c311800f0c320f0c0b4903700f2335c5488cd517a601740aa80e882d3155c07e83c302c219ac25d800f0c3217d40b4850d0a1e335c54889f10b2217ca0b4c5570976119c0b4895f07e613d450a80f9010e0c440a084c319ee1d020b4c623001e18642fa819902d21d9c2f941698cd63bca0b0c46701fa003c0b086651cb640dc592903708ce03f4411912f08f601740c781690fba25844d14169831e1f0c25d823d1d9e20ac008816f1e39058625d84670c46182449e860504f20ad43ee84f50f8602ec0a5882d0aae2d2c176805d1d9e20ac0088aab0b2a04d67f385f08227068c171410180b2206a05ac0fd111502ce0438dee81630c3c33f8353191a18ec5f0896e815322f43198d2c80e3157c1a8815d1e0a0ebc5d3405395562c6c75a403181c20332007c00f02c21f8a007c031104a05ac42f800f0cf22172007c053001e217441b816b10be145c4528e0310ae175469b886080bf30641d781c480a700c4412816b10be0a4c058400f80a62164007885d02da05ac42f8031104a19e446587fa801f014c42c8031104a05ac42f885d0cf213fc03888570bae003c02f841710c605ac42f8031104a19e405940a78dca363a007c16b10be217427f800f0152159c05340a9801e215c0b5885f10ba13fc0538cf70a9200c441288bd02d6217c2eb8679015211141d18a4681530224089400f82d6217c42b85d710ba003c01888250ada) (q (ReplayFast.packedGroup 6 0x13a40c8803c811f0d8c04782ea80ff0d8c028827704fa0d8c175807f011f3bec018407f86c601441388a8f09a601de126875e80a30144010405f800238a443e405996de076c023870680a30d8c69981d100020d8c0748c7d04f201448588c6721263cec2bb866500b20aa41538077020e044c1728e53015a017c25e854909ea24b4828407786c603a463e80590552026202cd0b11e76319c0e5836301d231f403b8097015e01640024077a1623cec03a8c670276072c03b8f3d013101de000836301d231f416a8d1d0b42359c2918721077a06f407783d3046901461b1805100ee319c03f803103a242c203fc00106c6008413b81711112179443f807f1aee06443ea88770a0e1b44442407f80ee01f68588c6680ef01441b1807700fa01fc6238b6e80ff1c1c02380e114f62b2203ec0010aee22241b1827702e232942d0908710ed01de0288363006204f403b827680630b8c01882ea80ef0d8c0748c7d00a2072c109800501320abc15480af00b306640778e97139501461b1806300c2014408781070222025c6338f2906c20b940b5866501d231f453b8f3d0df201646c285231a9a06f41de8ffd07a2136202cc001110a09e444488530f7211646a287d480a30d8c13b805118ce1d64085813d05d50146000836304ee05c444485e510fe15dc02d8181151e1f5443b850714cd00962e6805119ea00948998367011e33d401291330216041c02e800119ea00942ce8051001e184c2cb913306ce01644368027184e1bec43b88890a2a13fc32f866509ae04e40ae82770141016625d800f0c2633d4012859710ee0144899836700ee14fc7f382e31b2a0bac01d81fb01fe013403f8403100e027c02c84a680ef014467a802522660d9c26780a700fa33d401291330e16000403b800f0c26222428a88c3106101de0008cf5004a165c25d853300a244cc1b3800f0c26027c4038c5f020e01da04fc001013e2222053c0010976003c3098cf5004a165c43b88890a2a13fc2bb85c90e45027e143828110620c243f7407d80a2003c3098cf5004a165c43b859d2266027c02e80cb184e059c37d83f700fa0f74778409f80a233d4012913306ce023e75a805c80ef0004007861319ea00942cb88771112145427f80510aee172413c8077100e32e463e4077800201dc444407f800215dc053888880fb00040078613097633d4012859710ee222428a84ff0aee172444a4077850e0a0441889130fdd01660008665001e184c44488a50a2900fe1b180b700790096012805c807b42c43314037a162361a012c05103ae277401285950d523f9c02881d71fea239467a899f06a600942ca800f0c2627741fe8c190fde20c420e8331089e201c2e4802705fa1c0a012c001001e184c0288cf5089e201c444899f06a620c414388e503ae3fd420e8365082a05f44ee85c30be2038c77a8025026a009c28a864512f21f52012c665094500460008405105d00260048f430fb9002614989670f4d001e000885108be2332000c0071812001c0088009000201dc23380fd1f3e01f433481c2802300940039137000e0b64008403388820e7a008c03300120f04008803d0f7a1b840008037075500f600483c1006e00fc0088059017227343f080070022016400084670dee03f403e803d0f4100fe01987e5002201dc3118d2100020eaa019c0250de6001a012c00f0012001c012800101fa00cc3f086f708f63f22019c00101fa004402c8233000e2cec233860900fa09e41638343156a14f2004c007001200fc03f8c09000e023c1128af1013e1994019409f800e2bc466a80fd004a001c0088059173a3e946e4858c811f023c003407f800e004402c868313a228fc7d28b8304f21f8442787c71092273405c830317e900fe41a8009800e004402c80090002119c34686f7181203f403e86090f52331c1a18c028013001c047800700120b1c164802d0e8600940008033800e00241588011057a01f416482c700b203f403b803f1d3e0b74019866905ee085443440258d1a001a004c1dd000f01dc31183e1002200040038009017e009486e8fc500fa2c247be809e804b001c00480bf0022016400080fd004a40dc03f409f80ee00447418623000203f402c88230fc21eac0b68d59013e0dea05fc0770c4600045fe8bd721650026008805900ee188c00080fd000e00245eb8bfd017644f2004c007000203f400880bf004a40dc00440bf800e000407e801121ba00265848160800f001c0088059000203f400480bb86720582003c007002201dc311800101fa02fc05d87c6817f455c3808e7a8177004402c8009000203f478187e0800f004402c807700120bc400080fd0672001c1ec87c7109e442c3d5407f80fa17b42f04009800e12ec0048077000203f4410882d001e02ec2ee87dd07b21e9c411847b0b72115c03f40bb80122084003800101fa208c25d801100b211ec52483d90f4e115c54b807f919a2dd44af807c800f002400080fd00ee004402c8007104620844138fad0bb6292422187a708ae003c23d88cd00fa01fc19890f1124101fe000820501f9001e003807f0022016403b800101fa0ce4178800f040a3e3a003c00900ee188c00080fd0022001c76f80bb1506257c1f9853480ff002413c860b0a6a004402c8077000203f403f88270bb602fc5244161840a003a03fc00904f2) (ReplayFast.packedGroup 6 0x135c29787448163088c08380b106b21fac0a38351050631c40d887bd0a3210c4701414781621cd40a3428381621f8414182df0446371408340b18fd602c43f5810705be0d2416cc517015a1f7a058c2d90162041c16590b1058e1ad4342819f0456276a16cc7e101620b6408382cb21621ad41118cdd05ba10dc66f40b18446041c701800f0fb2088c1a88015064a1fa43f3861d0162331c8a542d986a200543f4832515a61f9c39a8b971ee61f941a487e10446041c2f286b5058e0b6466e84bf115e284c1d187df076600ac21b83de85b30b1c08386b5025a09e41a88685070a0462165c2c70d0a0d6c114819e828f0d24111810706b21f841418dc50bfa0d4413c814700b2085c13742838d0a041c22c87a1025a06c412ecd8b00b1088e0ee87350585067e13c8ab70d69061644c8167050605ba0b9c18f0681007e00f882304ba20a40b98821105a13fc008894e82e71f7414c87a7165e0b2412e8279003e06140b9802b0792001416583ad0446067c41942238bca20a441684ff104e42c47598222859710dc1ef83e7084a2c342978223904e20b40cf883318ce051c4058e631061067e41488270f1a20b20c2c2c90fba0a643d38279165e00ac1e4825d07662bf411183df0dfe10dc002818505b2439c419913d08d601742228e67033d088e12e8829075a209c1d187dd05321e9c597802b07662bf4411801f105a00442f28223088e291c41685490aae0b2c23584170c7e20cc18b8b8b1e4a202a111c25d13b220a2050c5e501410476111811c84130a941044105820a105a1c5c50307150e3e20f9076831b148c0c6406b8a9a01aa0f2c36303c90bfe33b8623004a22ca03bc5dd05fe188c03b40a189f6028200bc5ad002d04160828b32871719c46084035872200d217cc2191da90636350818c822b0be408a42d785ae23121c3c04916990e1623790a88707421c08943818436365a1bdc219160d0dd645f80b480d719cc035414f815a1cfa006c00d029d06b629481ac803314a400c41258d0a04921b6c03b08110dae29484f086d33ccc109436588a203a21b0c69101dd051e33e814686ab404c0b342ab8556086a1a8d0e9020d0d26836810686774214085432fa0a6044a190cd7901dd0c463668110861f38fc07442fd9bf602d2179ceaf01dd0bae73b80b485cb2af40b442e1912e059a16fc89f020d07a60f4816e85b30b24597818504f2348a0b9c2c9165e208c0c282791a4639dc137833102c1007e12e8f210fba00442f282c90cca33e46a9904b1056007c5348c3b02e509763ee82990f4e2cbc164827903e2208416c866505be354c2d8904904b90b7e13c82c9165e1f7414c87a703e2208416c81891ade354a16cc82300220dbc41641f1805614a40c484b303e207fc54d42d385a60b2459787dd0fc20b2c0ee90b118ce1fac16c87eb0fba19d416ec36f0fbd0b663ed8411120e1f92169c2d305ab0b3c3ee829f0f420b2413c913306d629b2169c5770fba1f8416586751cee0b46779800e859f2b4c3f087dd059619d4164800f1de61fc40188e830cea077483442cb8fde044c14988308003000434042c98002224a163c0010b9d0b0e0008348857b000457d41a78002069a15ac0011c71013e000804e856300045d842ab80023b72154c00120a90a160008e8e84fb00047294261800242ea129c0010c0109360008b4081930004064424780023d3211dc0011da508960008ee68437000471742198002375a10ac0011c3d084e0008e0e842300046f2420f800237a2106c0011ad5081e0008e56840700046e141f5800238aa0f7c001059d07ae0008e3083bb00046ec41db8002372a0e8c0011b35072e00089b48387000469f41a3800232520ccc00117bd064e0008b4e83230004169418b80020b520bec0010d1d05be00087d282db0004388416b800220ba0b4c00110f9059e0008804826b0004441411380022222088c0011081042e0008850820f00043f640ff80021eda07ec0010a6d03be000887481d3000443540e3800214e206fc0010a65032e0008890817f00046a840b988a613aa05bc9f3216208447fa40af8cea1d82050c97f08aa098203ec001158a201484e882e80ef00943154059a1623cea028c0011c0642ea018c03100a2062c02e4051806201941b1811103a20172018c0312162424a018c36300fa0b9417680510cca027c1b1803100b203a463e807d05ca0e4433282ed04f201dc02880af0552033c0508252815f00041b1803100b203a463e807d05ca0e4433282791a6601dc09d80511c3e0b5404b8dd519d62e2203ec363006201640748c7d04f234cc03b813b020e1c1c6ea804901be33ac70c807d0002014470f8427212619945c488890d0a0b2a03bc0af128a01dc38340af86c625f41598aff2126199413c805105da027c06780a1014f414c04740a1925a114422c872d0f65027e0008b12811f00042fc407786c625f41598aff18ce03a44d58d330276041c77f80e30332375202ccb6f00b2086a018c36304ee09f4000836304e209e413b805100ee065409e8ab300620bac176810b21261994589807f8002387c5c4407786c62a3c02e405186c6014413b80771566017203bc36300a209dc03b813d041e0b7c5b7407786c60144138827700fe07ec2b98407011e2a3c0c4809f00ee135203fc05100fe023c04fc36304ee))))) (q (q (q (ReplayFast.packedGroup 6 0x419c0c982b118ad08a608980230ad9030604282c7059209e4114802b025a1a140db821d002a3d8c0604229858e02f404282c904f2087400a822904210876096821d0ad9051630c800e817b02140cd82c9058e09e414080af017a051466a8229805604b44c08c591e6e043c114803b1e623d8a114c5290942127c01a84391e6215d20a2c085058e0b240a2812d043b1a2c0db857108060f820a2c015059102f605e82c7059204b434581b7024f25bc34583e1070e100c02640bd83360a040428335069202bc3f883110cda3b1c19d409b80562abc1248020810b0b1c0428907062102161e082c703360874140808500021ad40a282c9066a04b404d856b0ad210ec1f0409b815e1fc43f7806b035e1f9a042c21d0d6a051416382c904f2158453c8563024e089c042843b19ee026c11a80bc843b08a4089821d0426077417e8549200a0b24163819b028a041c13f80ff043a0bf454a81350452084c0898247025a09e4798826314f201340008fe508062b644f642638336087417e8a95045200941098fc102160b4408581610686191c2c88100848f15241318045808a0402114c19b020e09fc07f8145058e0b2413c891d0ad20c8c123868b08e23c2c1148005174604344c0843a848f0b242b482c704f2046210ec2c9028a091c0cd810704fe03fc1638279025a1a141cf836d045200148588f9c828b066c16382c9028a02bc140827f01fe121c34289db036f08ac0fd8f0a833f2554077414585fa066c16382c9028a0a0419a866d0e6a0774483831106de1f8204dc085013602f20a2ca9505fa066c16382c904f204d4083827f01fe04b40a2891d14f2084c08980010be633240cf804d1fca10d4476419f952a012c115819f15b506be29186a6828b0b240cd810704fe03fc096813505fa018c2a482c704f2051439a811318b2087401581b7035e04447da80ef0a02303a0a2c19b020e09fc07f82c705920b84345832302890b8610982790592066c024810704fe03fc09682fd033e07060b0810a833f0cc41a183971a5604020cdc803033e0b2439a8167100e19cc0cd83110a2e1f642ec82ca833f059c19a819f05fa19b40cd8311061e14443ec85d905c237120cfc1c1100e067c59941c182ce0cd40cf830f0d6a1f6416482790c4604b4342839b06a6070417b87f28597253c19d419f85da059c18787d90bb20b2c19a819f06761ffc0cd831102ce0b2400a896900010b2e0cd82e10592059c19a83df03360c44165830e87bf059c336832510110b2e28883ef0fb103060608cad094107060b387d90bb2067e01288070ce62a920cdc1670d6a0b1c0158167059209e409681c101860f7c21c811903362024342819f073608ac0758d2b0659066e321819b02ce0b1c164827907be070421c81190056266c1658fe90a5e06fc0ab8020859700ac4cd812d18b2043c1b8419b858e0b240b381c1086e09e409682cb000a066c177c18300b5066e16382c902ce070413c812d07be10e408c819b059700ac1f241c18d6a0f7c163802b059204b413c82cb05fa070417783e580c23162177c02b133604b4656812d094a1a2c1f2819b83360bbc7f443e5825a00ac0c1805b18b10706015899b03821ffc29490b507ca108c1b842cb8d6a0b2416590b119bd0706015812d038208ac1f08e5d0a5e07b40df43e18d1625bc25341c183820e7c297868b1cb90f7e13c82c700560b24096899b021a31621eec50309fe05ba1edc23d052e07a21eacdc505be259c1ea87b087b3042c14c87aa87ab0a6445b87b487a714bc056802b0e7d0f0e14c88a8868315241a082d30226105c05a8735056a17cc1e143cd9e0604021e1c3c3001d0f2616185d287873bcc08543bf84fe03fa1decbf902150ee612b825b02c606421d9c71902150eae102810a874b08c4080803102cd0e565da81008723316c0774295852a03fa1b5c31514290d6e84087d10a3a20fa1a0c169026a152c07442d58cfa2c9a169c1690a9a04d2058c0b10fba041c33c87ea815f02bc3f5428395ea104a01bcb71006d02be01f82830fca02bc167c523015a1a9a057c0b10fba1ef40838b2f05061f9433c80af078225e40ee8417166611ac33e90ae815f041c3de80b1165e00fc3ee86790fbe02bc4bc4283820e02c43ee86790506229401f80b1020e09e41648b2f15360dac6714283820e02c43ee867920d502de2cb867d1ae202dc49140af815a0b0a01fc7eb007e1f9408380b10fba230c14180af0162412c1644283820e02c43ee87eb0cf200fc3f282c30fde155c141827905922cbc1698cbb19990a0e01f87e50fd6041c05888c30fb902be05887dd007e02bc08387e511861faa057c107007e02c416780af0cfa0912057c0b1020e0b240f282ce815714144bf403f8fce02c43ee81070fd619e41a081dd007e0b3c454403f8682077408380b10fba1fac33c87e706b602ac3ed834103ba041c05887dd0fd619e43f3803f05aa22a2055c3410fde0b7c05887dd020e1fac71283910fd202ac14180ae815702c43f583410fde38941c887e9020e0b7c3ee89870fb232dc3f38477090e123c32b84930fc227ec1df87df075a241c1ef80ab00590e463f781dd020e1f7433c8ac68683041c05887dd0fd619e416f8341082e24743f08dc11a3238743d0435b859222a21a0c67d13cd0a0e058810705921b6c169414789a2) (ReplayFast.packedGroup 6 0x18cc20583ed083e018c0978aac815334dc0cf4011966611ac09380a9010e096c0a080b3002234dc50a863f1e46111402e8549074604e415e84c30252209c43788690f9603c41c58bb31b2621942bb8c2d07a213ca054c46b1666004479180890c7e15942a482f51896111402e80a901c60e8c0d0813b02820af405e84c3104e21bc43487cb0716219205ec0fb07d602f408f80f10e1e042454740fba03a1c7a008cb33024e004404380fa8023049c00880fa81c701740718d2c81f711ac69b805d088a2ebc1d489e0809304640248822802301c400d8d3702a6004407d82bd0bfd004600d80711a6e054c0078011019d054e1b285d702a500462ff905906aa081c7968010824f11ac09341c189ea0aa4350835a837f06fc41588230dea20b20dfc1bf109a213c635880e837f11ec1028bb51c921bd440c419f850a01c400d8163855217fa093c071003618fc69b82a9024e0526043871b0889049e14285fe8233186423d82f8809321343fc8049109d01c60b580710232049c18a814882bf021c85f4149a096040405a83390381049e08c8c4b00e205ac235904b0c7e3c8c17a8135016a01742a4856501120684054816f057a27ac5d9838b0aee03bc2a3901d07d5046623580710232021c1b58a15020229f422284070086052208cc16b00e2046418a8101064e29f40a4867d024d05260b580b5041e1b2a08ccd3701d22ccc05a85f302d204d407d8d5d02dd03ee1538a9c81c7095c0aa819080e301c4625867d047619f40e080b4817331dc2cb80b880e301c407180b508d6105c599867d226a103c53e4071a1f602d4071807100b9038e0b4813502ce05ac10c8049867e314200dc149003604642358049062a057c07c80870e4e16fc0a082bd088a0e8c1fc84070752076407186ad14ba1af407d882682bf09e408c801b030e03da024c46b0292012400d811904f2285412a8f2302820b9407b816302be0a7c3da877d0f5d057e416877d104d052600d811904f229f450a825704aa0224026815f01ed049e0f98416803709e408c816b024e006c07f829b030e05ba00dc0f900360172093c1191a6e09e4093808d029203e450a81f7033e01cc13941b784f2061a0a4c11902d603fc14d816f024e023413c899100b9049e0b58119024e067c0b7829b01fe03e40438a1503ee29f44b790be824f049c0a4816f033f09e408c818780ba16fc0c2c181164505260b58119053603fc07c8087142a07dc4514127821602d40b581190bd6003c23d86e9050a0dac1ca411980fa16fc087c185113605aa060c0c1121904360c78b2281b7059c3218a9519a20402060c04b010b11cc345812d07c2100c31c40538112425c2918a37075e013402e8183029100d61a1898c8003046401a80b50002030416382c90d0a0482022c2270a5200ac0968127130100d601a811900a6042a01ac11901b6190c06082c7000200ac1648279025a260462c810d021e01142308f9d093e10e404282110a5200d47988227009902160008907058d011600080c1058e09e4164811901b6044c09a866904320094022855701d2026c0cf40458232036c08981350cd207745254001810a030416382c900021a2c0c391250c710006022811902260b240118119026a0114164811100020c941d980ee808b046409a8107010a0b1c17e8213036e15dc2f9858101de06bc1878113026a155c0cd8044836f046417e8213152a0094007864908f6042a0cdc9dd00b905162c4840082330cec0cd8281015e036c0ee87ef02320c4419a87f10cce0dba08cc19b050206dc3ed82c7028a046417680c1059209e40158529025a260404d822918b2364c17386df05de06fa114c02b1e6e316204dc12d013506de060819b05020b240968335046e0b1c05787f10686036c3f7866703ba05142f282790fc20dbc188802b13023164046810f04d605c41b841878d163c2c320822b12dd05160cd8281015e051406d8cd4828b066c14080af0fe20cd43f38187028a00020c3c2c911f207740cd82810fce0cd416380af0fe219b445b890721da0c420a2c06b01b61fba093cc59021e0434556804d024200d47984119824e0c3c161811903360a0405787f105920cd45c9866d002a009455287ee824f0464163819b050202bc3f881270a462e52093c2c7010a1d2208cc19b05020214163811909ea1d241a44119866a036c0ee82c703360a0405787f10fde199c06082c904f204b408c8127062200ac4c08907061e155c2da8c59085208d2093c19b0502036c0ee87ef015e1fc433382ca823302bc4d987f081b702140c382c8810b0214060c19b0d6a0efc08340bd800a0e3481940938e0a0402042c22905fa021406080bd0336041c18782c3058e0b2408580db012619940db812d024d024e05e822905fa066c54a810b028a04d408c84831516024a08cc14504a1024e16480bd04520bf4163819b010a0b0c187810701822a5408580db028a08c413c85d3033a0fec125842f021605b41588479095e15940498119066209aa06dc2a9022205b42a480250426044c12489c7149618a411f84c3074e036a124c113004a04d40b6824708c611944e38629067a08fc26182490982024c256424986fa09242c48587069610ba124cac3078e1ba2123c113004a189a114c0bd010a0b24114800f017a0744042819b020e08c416182c90cfe)) (q (ReplayFast.packedGroup 6 0x3ec54b83d882a7166c33685928293000c00c8284818311ac001868b0181046615d820a81b304bc0a480030d1611ac0078c8d02320af408b80030d16166c427812d08aa129c41f8439003a1d2c2a480d8829304bc08b814900061a2c235800f191a04620a4c46b00061a2c31c821d0b3504f6001868b09c104ee33689f5116e17ec41d80ed07a9026e162809a823319b41bd847b109a0464407412f802a000a093c0e30cda2c7208cc66d0af6049a08bc0030e6a000c00a868b08d6323453485e502520b0c08b8a5d023204bc73785d2825f032c0a441198006005408b812f001e221c434887b109e04644394117825204bc001868b06ee04f409d801902a61f5c08b8b4482a70af40a9413b825211ac00180150d1604ec0ad87f10d360a643dd80c181820874320415b855204f40948153858605263368dc482770aa4094813a827b04a4161812f001e000c2f28887109e1fac23d844d011a35941ed806c82770b0c2fe40e39006321c071412f825e04e639a8002825f000c345846b191a0054094812f058600042fd866d04ca21ba097c2c3198e1794434887b0c3e2062094c6b10005049e5bc86c881c7221c40188190686038a040c333138a0de4040821f0515048e1a085ab02d1047e1538cda823313e42c589c304f20ada07dc7e119ca3bca078c10f1c0503ae45489790f9902f643c80b19152221a024c6f5021500460ce80fc800700440018665009209a42158a75017a11ac879832901ce128402e848709120e341f591330a8d012602480bd00061994008846b020a11141d6905b04890126001866500920c6400880bd08d62ccc8798a75214a0ca2024c0bd009203a4088810b01e203bc0e584fb076a05a45098134809303ec05e8003002202c402180cb009203aa07dc0bd01e3000c332846b00220b545728a4081d70a1447940bd856a000a05cc5f710e502de2cb854318ee02e45c685230e06324c31a408b8a460dca033c4a90c42296200fc0af04f2000414781a318f90026159897c80070044235800300122ccc0f290f300ce19f48258a75009a15c407580e7003e0eb435f401f94ea142200dc01f053e3c6a004c00308d60044004805d00360eb4222815b0116387424d8f49009a349421c813907c639e41c78eee81170024235801b075a111448380ad00ba000c008904703162eac0458b2301d604f417a82e9016e05ac05a8135020e0f340b740b7801e04643f8888715ba21e200dc0b70216003c05a847b02d6083c1ca80b7021602d402e800f041e006a05bc01100ba003c0048003019e02dc07880bd041e2c1423d8e09058603ec0848bc48233083c0df40b78012083c00880f1017a033c02e800f000611ac30c847b1f6202da084c2b303e102de23d8619016e396207dc4f5057a0acc0b940b7831e02dc77984450aee27941e784ec81e30174001801101e2013e161804f114a0d942fd40f184f2061459740bd85d619ea027c7eb0f6a166c4b34009841e00240b580b50216003c23d83950216003c02e801b88f618647798fb10be50026107800301e2003c02e80cf0012006c06780110fe2221c05e884480372c14027847b037e15dc704855f0a822e344f240098012033c07880030022006c02e82b30302055c1378d251d8607fc24d84c90375006e1ad8daf178a11542ec87de801300441428009003503c600882c3055202a406740b788f6186472c86dd040902a6701894f20bd013e5828ef311c6208c19c880e80870a4c00f400b850a17ea001c00b0cfa11ac03390f31666010c02e8105088a0eb41d4800307ea01342b883eb01ce1284244913320f5010e0e8800b0cfa11ac0338b33002200040218167009e22f42b290a4809f2ccc33e846b00ce004402790af0091013e0858111050a03fc04880af046227e45fc80ef06620b52021c46b0016019c00880af0002176402180b70abe032c7014043801619f423580670086012448e85691a15012602e867d08d6019c87980110ae229045468403070a127409184872162033477488dc8017002c0b3810b026a02d40b58a03001d002e054800b0022000402487f106ea02b41d68e1d123a013c1d040498092042454a800f00ba033c30c899880932a5402440a98152042c054823b02c202d2054c011000202a43f8884506ba221a054c46b01e202a407d81099612003c10280ce81f7157c17a801100020c5c02e8d25075e055c268835b01fa0e840e987dd0fd606e43ec40f1952a004402487f1108a221c42a80bd8bb20dba024c049001d02a600880010586018e1548e0280170044005816b02ce02d4085810704622fcc07f400b80c60044000846b01520eb44838445005a0e240a785d909ea002c6c040a9858601c682c8db306ca142c2cd4063808608ec00881f4808700440008285003724ac2ff86970fd5004600d801108d6199462582b516663c240af8062803734dc008846b0cca312c038801b00863c2477581f280e30ad4008401b8292010a008c01114fa11cc03880a902be34dc00d80cf02c6115441c88a5107d02a600880bd015102ce15e81ad019502a6059801114fa11cc05483a900c601742228565049e2c8c0c7813d06fd038e40c87b510061ae442740b38166004405eca7d08e60c9c33e81f3008502ce0088315161201c400780cf040a3e42031ca7d08e60c9c1d484391526) (q (ReplayFast.packedGroup 6 0x95c4278455107e260443988690bca06e4443800f00ce3a9c03cc47b00f20082134c485068e2632132c04504c7098c427845507a620fa131c7b508b60976483883e84af03b441f8455109d09561ed85f684a706e405c4251819606fa127d0611c0509362188295020d09260e5818e848f0bec2328e86835b251c63282b314de2a6a0c9c0ad0d5904162a981050679052e0dc85fa80db011408380e9022601b4123816a80db07a41bb8045016a041c07481130216052c1a0816900da04d42f989ed034216dc24281ad07e21b14181811c8297011408580b5020e03a4089816d03e204d40f2855700da0924007824d02de052c5a58307049e059c00184630325093e08980e9026a155c126816f02962d2c176834d099d093608980e9026a155c036816d03e2004c0b3800308c611940c9c37d028b3bcc0c981448493011408980e9020e02d40498134820b118c082424785fe04d200ac01512a9000e0018246848b00544f44031800600c204fc003013d01e600a80788487000c7f34133802a04ca11fc0031de1047600a811c846b0054360422f80063412114c0030aa1089e001900a8447000c155421f80063b1a10ec00306a1086e00190b28433000c1c14215802a094a109c00315c50846001832e841b000c7f4420b80063352103c0031f81080600a8fb083ff000c19041f980060e020fac00306d107ce001821a83e3000c10a41e98006084a0f2c0030421078e0018e1083bb000c6e741d9800608320e4c0150391074e00a8de6837f000c6db41bb8006378a0dcc00303b906ce00a8c28835b005410041ab802a2f320d4c01514d5068e00a89c6834300542414039802a00e20cfc0151161064e00a8a8a831f00542e9417d800605f20c5c00310fd05de00188068227000c0894173800620c20b1c0030fdd058600187b882b7000c43b4153800622320a6c003108505260018852827b000c196413980060caa097c00310d904a6001856c824300543164105802a189a081c0150c5102be00187d480b7000c40e404580060854002804510da21946208868808b000c002821500b613e40228b7280c70d8c7034045800602bc03180450d0a001402d84f9042a270c7018673109e166c22a812d020620fa057c00300c6001402280af00b612a427c8215138617dc33987d10b36052c0d888030462296c31288b880c7000c022800500b6085403180030d0a13e4429897f1086270c22c87b9025a040e12e812080c7000c0578685110a1f54723806280ff000c1198231103a201c65b803080c7000c2f2830310fe32dc452880702f208ba02dc003042a032c1908e02808b000c00284cc806f00542ae862903c61302015c00300fd0096001873d043500160018025000a0c9410d40258006084c002c003006e001410a80250b2e21a40158e0309ea09344d8805b02ed00ae001812910d1009601b8005015e21a4031802b004900de4528003020a045c00280af042a380c27a82a9006e0054192907c806f152457a8c7716e205dc80880372162040c55683ea800b000c022800500ae2232002c005001d018e0018128800b000c10a800500c5013e40780130ff100160018045042a04bc1608005002a212423d804f02123b42002c003042a011409c82c1025e14a400287af102e212209cc003008a2294436412f80060114094c2150192380a022c045001d046622a8838808b221c0018045042a17ec7018117020a0aa42f2884f0b3611ec0848eb918f50116082802b8006085470184f50552013c002c2c5044e26040158045216a025c1218004822f000c44241058006085406040fb80061fbc3f28ae90fd5023e001808e81bf032c3b040db8e2e1692053c003014d0366000801907b5030615e8e02810b000c11983a480db0c140a68b4a804b000c00a8827142e21b200ac025000704e4001868b018201b418f801502de021405a846b1b62323407f810101b2059c0d3834305120ef206cc003063e11ac8878db1018206ac15281f900e62c8a036c0030d160304036816f020e03a40c983030269030600180c1041e0c940e540c18272005400180c101b2016405a40d98182000c06c82c314a206aa06cc015025e000c06082ad01d2036407784a90d16228408080db030e041a06dc1690c2e2962060c01501d2036407784a902ce04bc0b480c1016a003c30e8085020e08c41e440c1802a0364077812f02d2042c30b8015026a15e4001868b0181036600a813d020e000c34580d9055a22840808233064a02d458282c3025e0ac42e940d9802a000c19280b50d16042c09781690be6185c060c00f08d611ec64680da802b005403680858352000a036c0030e6a005405780030cfe030404280d9036200b406f89bb06b2197421383db04461a645f2890d080601b4621828481b3000c00a808500b339d402c40858002005400180af0cfe1a6406080cb17ca11ac879890d010a101c4798285020a1112060c015064a000a030d0611b8900ce1ad8e02802b04e401980150fae000c3458377168a21bc44380c1025a01847ec40c18066036408b4015800600cc00a8117018203660d987ba806704e401940618232000a019c003002a036408b80030d1611ac07d8129025a0abc4ba84a708320d5c2458061006504a60948153086207a207dc11701b203040a48129001e166c1b0866d02a6) (ReplayFast.packedGroup 6 0x1c005803f0012000c0b581670462042c164810106662fe4629800b007e001c089800902ce04d4001822502d605b4164800f03e606e40cf82450ab20202004c00b007e001c00a801304f2000c0cc816f02d60a4407f800906c6018c138803d012e44ca004c007001600fc001816b00260a4407f8113020206640b78135082203a41e98015196e07cc0cf80770a92118402e80090302055c32b86551e5e04fc2a083af039a3d6c79c804c8027001c07781350026140408883dd120e032a009c013002b002c003800303e600c40ec40138016001c09a8113000605ac01f8013002a005e17f80e88027001c080853b000e06e4089800302d604d4077800b001e042c01f8233044a05b40f981ab033e01dc122855900260cf41db805d0d4a04c406281c8800f002c003803e802b000c018836300ba113c5558eb50b3a084c07083eb0de1002e00580b5026a03bc2c0810b000607cc168401389ba005c06a837c8017000c0f981b9000e082c16f800b165e1f8448380a88017001c00182df0009001e00181f30372010c00380eb0006010c0f982528013002402e40078006010c02281f30372241c127400583e606e47014003800a000c00080070026002c0b781b10499004e0038003000200140098015049a23840b74013800a02d40038003000204d4083811301d20054126816f0026024a00ac20f03d2000c000800704f200140dc809d002a013c0ed4015800a04d4085820f03d202d400380030002097c1bb819d00260a8c08086c703422fb413483f0800f000c0008005020e06e407780591cfe05a404284b10491000e0018325000d002e1ac8c70800f072c00280ef0006041c0dc8007023a059c118800b035205a2003c00501de001c0858135020e044c0dc810105ee002c0b48a2f0e3201ec08888f1028208d2005c0050006008c0894007800a03bc0018107037203a42548007020204740b38231031d001e2548233031d000e107800f000a02d408581e91de600d40018059015a2be40028111001e02d4085847b003215dc2f9800b002a059c003805d13ba165453c8d93185900d600182cf00b1001e00380fe8033003c001805903d2001405a81b903b60404085847b1de600d42bb908302cd000e00780050372044c0f4813500da032405a8059020e0aa400c816701d2155c085800308ca118c0b68113028a068c1be4059800a009e08580b5026a03bc0f48a97001d00561868d2b0d5229e41d78a3080170d343174005800a0c9400a4005802a06e40f4800b02c6045c00280d9029a0dbc0a4400b83d200540dc800500161fc4443885501b20dbc422400b800a07a400587e10fd600540dc8027015a0b72013c7e50fd61bac00a800104f2009c3ed804f9926349a013c00f0aae068410281b905ae040c23181148017001400081e9002a179406c83db004e002c007847b18f60cc4638400b802a002c12f804f0e0a2122005c2a9109e087c41f4005801607a40dc80050065002e02c81e90372002c002c015015a0012030c2dd0fc1016600a8005013606ba013c523031212f200ac1b900b2058c0ad811709fe005433281e900fe052403083db008a019c0bb81a90156062c0a680270bfa0eb40a384d70a863fe42cf81f5216201e422c816080f304b47a889da80cf016403080af02c60f6c00a81e90292056c0dc81b102c21164793406180b205240ad81b900ce000402280ab00c1019e02c8149002a045c0ad84ff02c606e41568067025a058414c871c80c3241c0a6401580b2045c0ad8163037200541e18160802b016408b8163037200541ed80ea802b016408b815b03720054030814901da0dbc0a6401580b20524162812d008a000400a86850922362c11581dc802b056c097811709fe17940dc8153002a3714223878c80c30004454405980b219cc10e81ff00c201e43e885070f6a0a640dc80d18b3617f203cc21d0ce61ed414c804513520972030c0590ce607a40ff821d00c20f6c3e881b1100605e410e85070ce6213c0f485e503721e542fe844909c6008c43d406180b219cc09681b9058a019c000804504c6241c030406783d219941118359023a12446c5839b04560b34858807880c341842fe405980ce09e400080590fce0f6c14c87b1025a018443c86851cfe0d64248811d01a2362c11590b1101a01e606d813c80c3016403380010fce0f6c03081b90276016403387e707b60a643d8884b00c217940dc8137001e01e41b7883a80f3212c03c8980826f018402c88650fce1c1440a405980b200fc573800e823b39fc018405980ce000402c834d07b609e44be805c80b3019c14c83db00c213fc00081b9023a04dc02c87bb10aa03b44a78844826f01840338001023a0f6c02c881f1cc621ba08ec00f00ce0a5c1ed806109fe000412f85e506ee06e42c0814b1b8a06cc54b847f09020f6440780ed068a20d41f886c5023a0f1409b411d83c204742de414b8c860a5c000825f0b0213fc2f28f55043606fc0d9834504d20684223813789ca137c09b817a827704ec17980ed06c1019e03081b901d6011403081b91c06241c82e4061837221cc3f5825500ce1fac0dc814b00020a643da825101da0182128c06704a1052e033814a83bb42c44ed40678fd621cc0dc82550fd6099400082990f6a095c0338e7f03ba00c48a7406784ca00043f582990f6a)))) (q (q (ReplayFast.packedGroup 6 0x1b6000800500fe01b407b8279010e1c94000800500fe01b407b889b01f2285411780450002001403f806d113603dc50a80f903ee04e4073822f010e05f413c8a1b088a0f5c253409389fe350a046c7b505421f4203fc00100da07a4002827900fe00b40318b1f0baa2c84046869f011e0d6c4eb408f800211a4056843915fa0174586815d1dda368a046c06d000a01fc58f803d04f2013c042c0631fda0a8413d407f80da001413c807f15f2020648a800080ff00046d88cff063600d203dcf0d1496091c231837c80db0004002807900ee019c648806d031a384c2ab81f103d209e4000810305da2a72009c013000901b6000807903d2001403b804700ce01b457585d5120e275a03cc001036e001203bc5bf000101b6106828d044d01a60c3800080cf05dc146816080c702bc150816080c305cc143817680b705cc14e80ae808f1ec414687fe807b1f5c15087ba80271e9414687f2800b1794002801300b600f4030814903e60ddc023814d08aa018c02b8177046e019c057806902c202440148055814602940698041118e03d402a4069808e053422a800900c5019e1f48000808f011c0b08459015a018e0f882110bf901860f4803d8026052401e814d08aa1abc08b40338002425c566803280a300040a48459142a058201ec005015a029c009c06103d6004a019c001023e425c51b86ab040e101c017804d00a607ec1dc4013802600f42ea800500660004355805080c30004009803d0baa00141f4835b001209f42fe405580aa1acc08d4059838a0002009c03d00260aa402c4013807a0aa42ea80430025017e00082a7030d009601281e8807b0014056803c80b307ac3b0403d807a07ac2ea80c10002016401e81eb0baa16fc0384059807a07ac2ea8005018200042948068807b0014192803c80af00046498c8a80a309f4496403d800200f40f485d5000a02b456680c0807b00f400280ad00a2038c02b81e90baa164c093405180020a94027c10d00b900f6002803d000214848558b5509a500f600081e9216e0af43b04035800233dc0af804c800b00f40ad8035029a013c0b08005022e13fc028815b047e05340a4845900b22a140bb405980023d5c4884035807a013c0b0814908b2001408b815b09fe016c01a81f30bfd00d60b08459022e056c27f85e5006a05dc11b85fd03e2241c7d580ae806b00040ad8c8b1cfe00d2028c1f30ee1013e01e811702b613fc002804f03e60524028812b029901460008005009e07cc00f85bf0055013e02180478002007485b81b0807b175401e81eb049e011c01e81eb0baa241c0758047120e00f40f585d50171011e01e81eb01bd01160008087142a11140dd83b0807f00041538184807b00042ea803d007e07fc3398aeb008a010c41f89270f69011601f8673007a00142f28907003e0114005c001003e1a14488800b00761a7a01fc5d5049e0004002803d007e0074483802d0ec213d40a7404590e6206440187b50fa208dc7d5884e807f000434285d50bca322c4888727001632dc0b8869f00764184028403d800200142ea80cb007a037c339803f003a0342021c001010e0aec09680c30b7e2be201fc86910e6200c41f80a1019d00f600080cb0d0a175415283591222082436b839903be1d8433987b50076249c41f403b88d210e457f849c806b05c41148218803f00041d68087088a01740e2803b18dd006e64589110002021c1368df880331aac00040178e4e0002009c2850bf90016009800502b607e40a940058032175400982b5000a005c439872901d6241c83040178002001457587288027004c0a9800f03d2056c08b8a970291004e2ea8013002e21e200cc1e90baa02f200bc1e90161004e00085d5000a199c00985fb1c06418400e8aeb06c1004e0028001054a199c2ea872716421a7c1d78013120e00b47a088ac802b00041d785610389004e0e087288023035c3e8400b80020a94023831d1e3236a4116400980020aec395400794a20002002c1e90196023a001c23d0003000c00384db000a044c083816b026a0024000819902de002c00f80b50026005a005c0050006041c004819902de0004003816b052203fc09a81130202002c6ba801680170014001816b021607cc05d80b4801300140838113000605ac0f9819f000e001400580b5001202b40898549016e0b4a005c0110016001c00484f50325004600484bb000a190c001816b020e044c00384db03e606e40b3823b01c9002e0dc8003000a190c00480130022083c0f981db000e000c0c98c9300ba3c740eb914709960d7c005854480270014321820f000e148c4a38577002604040c48c6514de09dc04681ad021602b400782850dd1004e001800502d607cc5194011800a044c00185f300bd002600281350226000c0b58017020d0016003800303e606e400487eb000a0004597801b02120182002c0090fd6001c07d82d90009002e10983ea8013000c0218045000e02b400484f50d4e0d6a002c0030009002600180430009001e00381b9001600fc0048da10226000c0b5813501de059c118800f05fe03a4112816d03e606ac0cf82450a9215641c986b70026063c25a8a0f0282054400884d28027001c0058113000605ac01f81f3001204d417f80e9033e0b4c2a48013075a241c4a8814700ba065c8a385451dd20fac10982e28027) (ReplayFast.packedGroup 6 0x1744cf89dd06ce090c06685ca805b0004002802101d2002c009816a8057000401080ef00560444280802d00ba017c023810b02de005c07e83b501fe0a146b084d4805f0004010816b03e6442a015c021000200b4005816b03e603bc06183ad02de0f741108123019e00ac02c402d8002002c07481e503e600b4080803106c60004010800501d2155c0f8810305da133a016c001000a0084013c41102d5004e208810080170004077802d02d2004c005802f0002009c010402f804200040b381690af212c4483816f07ba305a005c021000200b40b480ef0016009e1d981108017009c0058013800203bc0168169019600bc01d801302dd00ee0108001113a059a009c0270d0a010c00980731cc227f2009c001005e072c0f880ef005a05a42588012805f000401381cb019600b4060817104c100b601380230009009e0008026805729e467b807f088900860008134803b0854080401580020054002401b9e5a059a00ac101050603a2009c1a7031d0046000816c800b044c000c0150002045c1088519003a02ba000c011000a005400080ad06b5001600082bd0029000600e80150552000405980050baa004c00381f300e100062ea8011002600140f4801b001a02340009058803b00140f680110156022420380a7002602b40178052803707a42ea803e8023006c00a9061120e004200dc0cb002b004c00a816100360074056805d029a022c057802103e6353a00fc05d008e024c2b0803b14f1007600a8149002a00740f9801302c234640b9401d802a056c002801d003602340578077031600c411484b1182e05da00ac005003a005401885d50042004c00f40158042007400d8013000a00ac04280d500fe00540588a79009a01b40e7804b03fa06d405e402b802a0272010c01b000a023400e8353018a01bc05b80730d0a04941ce80dd0199007600e80130042019c00d802b001a07a42ff4021803a006c0158013001a00040318021056a17fa010c01b00420012015c01d00560ad40b9801302c234640a4402b803a006c002808d02a600ac00d801d02a6004c002808d001e00b4039815b013603240a48051011e112c0a6402b8056078a00ec1e90ec209e400d8013000a00740688b1f004203da00ec76104f2004c00e80f700d201f200ec761001e006c00980050bca023401e8b1f003a016c7218712804301cc04380bb1292011c010405b80d6213a025c04b00da025a01dc07f014d00ae002808d006a0076002803b00e6004c05d8087069a358c22e870f04e9006e00e812f0026058408b801b02e60a7c461401b80560c9400e8117002607c40f4801b00f100ae002801d0026056c015811d00ce016c0a4402b800a07a4003802a80f302bc031897880b70074097801313720582015c01d0026018c015401f83e636ca00ec00500b6007c00e866503d60d4c59340618126165c02e8243133e172c1b380cc80b707a400ec1f10026007402d879100260014039808701760d344a489eb0989016e00e81f10026016a01fc013007e006c038403f802600fc02e405b81ee380a00fc05b03e6007c030800500e602dc1a980c513d601e403f806f024a033202dc061003e004c002805b00622c7c3b040bd814a02161b184ce80b7007c030801303e2016c002807780e60d4c2674061803e07a43b08013010a00f202dc0f7171100ee1a781d50189007e00d81f3003b006c0f8801300be01c200dc005000f001c05e40138036045c0098211003a146401d80ae8027006c0a4805b002601dc03081f30bfe007c22a814c80ef005c02dc1f10036004c0f9807700b6380a00dc01b00ee0af400f835a8037006c2ea801303e601dc07840938b2e066a00dc077002e006a035c84b10aa01ac426401d8126032a00dc01303e6001400d801c812741841e980118126004201dc03b01a1000608f8000816702cc000405380a6000206ac3b90001034e4c4800081a3336c00040cf96fe0002064c69f0001031661a800081870f2c00040c199160002041c083000102f63a680008177368c00040b984b2000205bc913000102c672f80008157425c000400d84fa0002001c003001902a67df8000814f386400040a583de0002051cd2d000102866a68000813b3064000409b9176000204bcc21000102365518000811328dc0004087854a000203fc089000101e612d800080e70c24000406d82ca0002023c15d000101160aa800080870ae4000403b857e000201ac001032e20f200ec0010482001404380f9142a05044f581f7183233dc22280cf07462f1c203854515ea2aa426181188037000407c8a1503ee0c4c01a401380023ac4002c0050026006c03e80f704f2061402e401b80020014009801d11361c9c00d401d80021aac00dc00100ee0014009889b00da09e404380f9142a23bc0ac8073045e04e469181a51e3201148588ffe80270004036800504f2004c00d8b1f191600743428057001603f46098195042e3caa00ec013000a006c031801d048201fc046401d800201b4009800500362c7c1ac891104f21a1410483990076077a00dc0090002004c036801b003a010a00dc01b0001004e0008079000a004c0c686ab008e019c648890715d601fe2ea867313ad004e036832503e201e400280cb00ee011c03380131922384c254867300fe00140338d89155101fe2f28237031d)) (q (ReplayFast.packedGroup 5 0x740188167002a0ac415480e903e208e40098037000627ba00ec00700020ac40f8801d00460084002800b000204040748057004d0056003800503e204cc005800700020054015812908c20174009816f0a52060c0228e6b027e13bc76183ed00ea027c0de82ed197a028c02640138002006c010802b02d6004c54c80e8802b0004003802b002a05aa009c00b0aee004c27a80350579004e003802300420014000802b02d603a401681d10062004a016c021003e001400380230002003c008802b02d600b4085857f0afa03a40f88411143e074c080846508c60bb41808031067a059c1f8847d012a0004002801f021603a44f7814101a60a14226402d804200040038011000a003c00f8023001600ac0b5857f0afa15dc07481f10822287c0e9810108ca0bb4180803100ba04141f880f31ba601941dd89bf09e61c54052402b80460c94005402588fa2332011c00f0002007c01080b503d2012200fc007000205a200dc007000a00041694007801600ac003801f0002002c01280b5004605ac085800f0036002c003802b015a00e402e81c30151008e000800b001e00b401e8166800f00040028021000e05bc080802302d600bc6228166805f00040058005007600ac2cb8d7d0202008c0b582f1000e05bc00b805d01fe02645478331005d008e00280230077008400280010202001c0b7803b02ce00fc622816a807f000405a803b02ce003c000800b007b00ac00480ff001a2914085403b800a0004080802d016a05ac19c82f1000e05bc0158017005e03fa016c007005a2be400580870102013a016c00b015a00ae005802d00c2002c002800100420404016802b01d100e6356800a805b0004005800f005a02d4012810b041e11ec100805c805b002c0108001001e02d4012810b0342000408580b5040a008400080050022040405a80e90aae07c403d846c800f002c0038597005a148c01ac9b100b900b6005800700c200040808021000a000400580e9000e00ae39e8026800f002c00080b5001e00ac01680250216001c11d8204805b002c000802501420cc41d5402b80160004080800f016a009402f816706860eaa00cc4db00170004016800b003205bc483820280330004010816900560e440b3400b800200ac0058019017e00d40164019800200b400c80ff120e0444085800101de00ac5df8166805b00040168203078200040108005002203a42ab800b02d600ac07781f3005a05a42bc80cb03e236842068039158500b60028021000200b4074855703ca002c0b581f3007a05bc54c8577007500f6000802d01de03a425480cb03ca00ac6d0805d008a3c740b889d30077) (q (ReplayFast.packedGroup 4 0x41928022800307cc00380230002002c001801302220024002803102ce00cc02e810b02de011c19280a5021e02741d7808301fe00340c880910052295c05c4009800e0084005800100260444001851b006605ba002c0070016000400f800500420404009800302160054019816f001205ac110801d1b76007c002801b00420bc42be857f07f610bc12580170242003c00280110615005e002800b000e007c00d8001003200840098003006605bc11082f10222071c3aa8167002e079c07f8143053600a40bf89f6803b001400782f1018e0cdc16d4009800e008c000800b0026000c019816f0b8e1704088837700ae00240b380ff001a0244014828900a9005600f8005004226dc00780070036008400280230016000400e80130202000c2328463006605bc62e816b0012015c07f800d034e002c00d8023000200140108011021631740b5805703a2059c048804105122f3c19e801502ea099a00ac015001d00760008021000a007c080802502d600744db40258036008464d8004803b008c0058001000a0084001810b0202002402b80ff001a059c5e78021003e0014008800f08c611942bf857d067a005601283f08027002c0568003800e00140f881330046001c000801d0062074415881f1031e008c003800f0002007c002846308ca) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477971 : (runProg 6 (evenMask 217) (s2477971,get4 s2477971 0) p2477971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h105 h106 h108 h112 h120 h122 h123 h181
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477971 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4072,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1118 7),(R u70 Z1946 70),(R Z3078 u188 188)⟩,⟨⟨(R Z443 u42 42),Z4161,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1379,Z2398,(R u112 Z3296 112)⟩,⟨(R u71 Z717 71),Z1496,Z2653,Z3925⟩,⟨Z926,Z1614,Z2811,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4090,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1181,(R u71 Z2000 71),(R u57 Z3124 57)⟩,⟨Z534,Z1395,(R u112 (R Z2484 u108 108) 112),Z3375⟩,⟨Z771,Z1522,Z2676,Z3944⟩,⟨Z958,Z1639,Z2849,Z4016⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4110,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1290 u154 154),(R u106 (R u105 Z2152 105) 106),(R Z3210 u122 122)⟩,⟨(R Z578 u108 108),Z1416,(R Z2563 u178 178),Z3519⟩,⟨Z845,Z1544,(R (R Z2747 u113 113) u125 125),(R Z3962 u109 109)⟩,⟨Z1002,Z1799,(R u57 Z2914 57),Z4034⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4138 u109 109),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1330,Z2329,(R Z3262 u123 123)⟩,⟨(R u70 Z667 70),Z1468,(R Z2616 u179 179),Z3901⟩,⟨Z884,Z1572,Z2785,Z3980⟩,⟨(R u6 Z1073 6),Z1848,(R u57 Z3000 57),(R Z4053 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4076,Z35,Z35⟩,(R u71 Z1142 71),(R u70 Z1951 70),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u106 Z466 106),Z4165,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1383,(R u112 Z2418 112),Z3303⟩,⟨(R u71 Z726 71),Z1508,Z2657,Z3929⟩,⟨Z933,Z1619,Z2815,Z4004⟩⟩,⟨⟨⟨Z161,Z4096,Z161,Z161⟩,Z1194,Z2011,(R Z3180 u190 190)⟩,⟨Z554,Z1404,(R u57 Z2490 57),Z3384⟩,⟨(R u112 Z778 112),Z1528,Z2683,Z3948⟩,⟨(R Z976 u148 148),(R u106 Z1730 106),(R Z2857 u120 120),Z4020⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4125 u107 107),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1294 u154 154),Z2179,(R Z3232 u191 191)⟩,⟨Z599,Z1420,Z2579,Z3613⟩,⟨Z856,Z1552,Z2753,Z3968⟩,⟨(R Z1027 u5 5),(R Z1823 u164 164),(R u57 Z2919 57),(R Z4039 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4149 u120 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1347 u155 155),(R u112 (R u106 Z2366 106) 112),Z3266⟩,⟨(R u70 Z674 70),(R (R Z1479 u89 89) u125 125),Z2627,Z3906⟩,⟨Z894,Z1578,Z2796,Z3984⟩,⟨(R u70 Z1086 70),Z1881,(R u57 Z3010 57),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4081 u109 109),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1150 71),(R u7 Z1976 7),(R u57 Z3110 57)⟩,⟨Z484,Z1387,(R u112 Z2465 112),Z3317⟩,⟨(R u71 Z732 71),Z1512,Z2661,Z3933⟩,⟨Z942,Z1626,Z2821,(R Z4008 u120 120)⟩⟩,⟨⟨⟨Z190,Z4100,Z190,Z190⟩,(R u57 Z1220 57),(R Z2035 u48 48),(R Z3184 u190 190)⟩,⟨Z561,Z1408,(R u57 Z2499 57),Z3413⟩,⟨Z792,Z1534,Z2693,Z3952⟩,⟨Z986,(R Z1742 u97 97),Z2868,Z4026⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4129 u107 107),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1309,(R Z2195 u171 171),(R Z3237 u191 191)⟩,⟨(R u6 Z642 6),Z1425,(R (R Z2588 u113 113) u122 122),Z3746⟩,⟨Z868,Z1563,Z2760,(R Z3972 u120 120)⟩,⟨Z1041,Z1829,(R u57 Z2927 57),(R Z4044 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4153,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1371 u89 89) u123 123),(R u112 Z2371 112),Z3273⟩,⟨Z682,Z1485,(R Z2645 u123 123),Z3910⟩,⟨Z898,Z1583,(R Z2802 u120 120),Z3988⟩,⟨(R u70 Z1095 70),(R u6 Z1920 6),(R u57 Z3014 57),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4086 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1156 71),(R u71 Z1993 71),(R u57 Z3117 57)⟩,⟨(R (R Z522 u73 73) u107 107),Z1391,(R u112 Z2476 112),Z3325⟩,⟨Z751,Z1517,Z2665,Z3938⟩,⟨Z949,Z1635,Z2844,Z4012⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4106,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1231 57),(R u112 Z2048 112),(R (R Z3205 u122 122) u125 125)⟩,⟨Z570,Z1412,(R u57 Z2506 57),Z3498⟩,⟨(R u65 Z821 65),Z1538,(R Z2699 u120 120),Z3956⟩,⟨Z998,Z1763,(R Z2882 u184 184),Z4030⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4134 u109 109),(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1319 u89 89) u122 122),Z2233,Z3257⟩,⟨(R u6 Z651 6),(R Z1450 u157 157),(R Z2593 u122 122),Z3866⟩,⟨Z876,Z1567,Z2767,Z3976⟩,⟨(R Z1051 u69 69),Z1841,(R u57 Z2950 57),Z4048⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4157,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1375,Z2393,Z3282⟩,⟨(R u7 Z704 7),Z1490,Z2649,Z3914⟩,⟨Z907,(R Z1609 u160 160),Z2807,Z3992⟩,⟨(R u70 Z1102 70),(R u70 Z1938 70),(R Z3074 u188 188),(R Z4067 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4073 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1124 7),(R u70 Z1947 70),Z3096⟩,⟨⟨Z459,(R Z4162 u120 120),Z459,Z459⟩,Z1380,Z2399,Z3297⟩,⟨(R u71 Z720 71),Z1497,Z2654,Z3926⟩,⟨Z928,Z1615,Z2812,Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4092 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1184,(R u71 Z2002 71),Z3158⟩,⟨(R Z551 u140 140),Z1400,(R u112 Z2485 112),Z3376⟩,⟨(R u112 Z772 112),Z1523,Z2677,Z3945⟩,⟨(R Z973 u148 148),Z1693,Z2850,Z4017⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4111,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1291 u154 154),(R u106 Z2161 106),Z3211⟩,⟨(R Z579 u108 108),Z1417,(R Z2564 u178 178),Z3524⟩,⟨Z846,Z1547,(R (R Z2748 u113 113) u125 125),Z3965⟩,⟨Z1003,Z1800,(R u57 Z2915 57),Z4035⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4139 u109 109),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1344 u155 155),Z2337,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u70 Z668 70),(R (R Z1476 u89 89) u125 125),(R Z2618 u179 179),Z3902⟩,⟨Z886,Z1573,Z2786,Z3981⟩,⟨(R u6 Z1074 6),(R Z1849 u108 108),(R u57 Z3001 57),(R Z4054 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4077,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1144 71),Z1952,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z468 u73 73),Z4166,(R Z468 u73 73),(R Z468 u73 73)⟩,Z1384,(R (R Z2434 u107 107) u109 109),(R u112 Z3306 112)⟩,⟨(R u71 Z727 71),Z1509,Z2658,Z3930⟩,⟨Z935,Z1620,Z2817,Z4005⟩⟩,⟨⟨⟨Z187,Z4097,Z187,Z187⟩,Z1200,Z2017,(R Z3181 u190 190)⟩,⟨Z555,Z1405,(R u57 Z2493 57),Z3385⟩,⟨(R u112 Z781 112),Z1531,Z2687,Z3949⟩,⟨(R Z977 u148 148),Z1731,Z2860,(R Z4022 u107 107)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4126 u107 107),(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1295 u154 154),(R (R Z2191 u41 41) u171 171),(R Z3233 u191 191)⟩,⟨Z609,Z1421,Z2580,Z3689⟩,⟨Z860,Z1553,Z2754,Z3969⟩,⟨Z1035,(R Z1824 u164 164),(R u57 Z2920 57),Z4041⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4150,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1348 u155 155),(R u112 (R u106 Z2367 106) 112),Z3268⟩,⟨(R u70 Z676 70),(R (R Z1480 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z3907⟩,⟨Z895,Z1579,Z2797,Z3985⟩,⟨(R u70 Z1089 70),(R (R (R Z1900 u69 69) u97 97) u109 109),(R u57 Z3011 57),(R Z4059 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4083,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1152 71),(R u7 Z1978 7),(R u57 Z3111 57)⟩,⟨Z490,Z1388,(R u112 Z2469 112),Z3318⟩,⟨Z735,Z1513,Z2662,Z3934⟩,⟨Z945,Z1628,Z2823,Z4009⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4101,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1223 57),Z2038,Z3199⟩,⟨Z564,Z1409,(R u57 Z2502 57),Z3472⟩,⟨(R u1 Z795 1),Z1535,(R Z2695 u120 120),Z3953⟩,⟨Z992,Z1746,Z2874,Z4027⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4130 u107 107),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1312,(R (R Z2196 u41 41) u171 171),Z3245⟩,⟨(R u6 Z644 6),Z1426,(R (R Z2589 u113 113) u122 122),Z3756⟩,⟨Z872,Z1564,Z2761,Z3973⟩,⟨Z1043,Z1832,(R (R u57 (R Z2929 u41 41) 57) u185 185),Z4045⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4154 u120 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1372 u89 89) u123 123),(R u106 Z2372 106),Z3275⟩,⟨Z686,Z1486,(R (R Z2646 u113 113) u123 123),Z3911⟩,⟨Z902,Z1584,(R Z2803 u120 120),Z3989⟩,⟨(R u70 Z1097 70),(R u6 Z1923 6),(R u57 Z3015 57),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4087,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1158,(R u71 Z1994 71),(R u57 Z3118 57)⟩,⟨(R (R Z526 u73 73) u107 107),Z1392,(R u112 Z2477 112),Z3328⟩,⟨(R Z761 u48 48),Z1518,Z2666,Z3941⟩,⟨Z950,Z1636,Z2845,Z4013⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4107,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1232 57),(R Z2060 u120 120),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z575 u108 108),Z1413,Z2541,Z3500⟩,⟨(R u65 Z824 65),Z1539,Z2700,(R Z3959 u107 107)⟩,⟨Z999,Z1778,(R Z2883 u184 184),Z4031⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4135 u109 109),(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1320 u89 89) u122 122),Z2243,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u6 Z653 6),(R Z1451 u157 157),Z2594,Z3868⟩,⟨Z878,Z1569,Z2768,Z3977⟩,⟨(R Z1053 u69 69),Z1844,(R u57 Z2951 57),Z4049⟩⟩,⟨⟨⟨Z421,(R Z4158 u120 120),Z421,Z421⟩,Z1376,Z2394,Z3291⟩,⟨(R u7 Z706 7),Z1491,Z2650,Z3916⟩,⟨Z919,(R Z1610 u160 160),Z2808,(R Z3995 u107 107)⟩,⟨(R u70 Z1103 70),(R u70 Z1940 70),(R Z3075 u188 188),(R Z4068 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1127 7),(R u70 Z1949 70),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u106 Z460 106),(R Z4163 u120 120),(R u106 Z460 106),(R u106 Z460 106)⟩,Z1381,Z2401,(R u112 Z3300 112)⟩,⟨(R u71 Z721 71),Z1499,Z2655,Z3927⟩,⟨Z929,Z1616,Z2813,Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4093 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1187,(R u71 Z2003 71),Z3173⟩,⟨(R Z552 u140 140),Z1402,(R u112 (R Z2486 u108 108) 112),Z3380⟩,⟨(R u112 Z775 112),Z1525,Z2681,Z3946⟩,⟨(R Z974 u148 148),Z1696,(R Z2855 u120 120),Z4018⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4112,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1292 u154 154),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3220⟩,⟨Z590,Z1418,(R Z2565 u178 178),Z3545⟩,⟨Z847,Z1549,(R (R Z2751 u113 113) u125 125),Z3966⟩,⟨Z1004,Z1804,(R u57 Z2916 57),Z4036⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4147,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1345 u155 155),Z2339,Z3264⟩,⟨(R u70 Z670 70),(R (R Z1477 u89 89) u125 125),(R Z2619 u179 179),Z3904⟩,⟨Z889,Z1575,Z2787,Z3982⟩,⟨(R u6 Z1077 6),(R Z1850 u108 108),(R u57 Z3002 57),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4078,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1146 71),(R u7 Z1965 7),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z474,Z4167,Z474,Z474⟩,Z1385,(R u112 Z2463 112),(R u112 Z3309 112)⟩,⟨(R u71 Z729 71),Z1510,Z2659,(R Z3931 u120 120)⟩,⟨Z937,Z1623,Z2819,Z4006⟩⟩,⟨⟨⟨Z188,(R Z4098 u120 120),Z188,Z188⟩,(R Z1212 u120 120),Z2023,(R Z3182 u190 190)⟩,⟨Z556,Z1406,(R u57 Z2496 57),Z3386⟩,⟨(R u112 Z784 112),Z1532,Z2688,Z3950⟩,⟨Z979,(R u106 Z1733 106),Z2861,(R Z4023 u109 109)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4127 u107 107),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1306,(R (R Z2193 u41 41) u171 171),(R Z3234 u191 191)⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1422,Z2583,Z3696⟩,⟨Z863,Z1561,Z2755,Z3970⟩,⟨Z1037,(R Z1825 u164 164),(R u57 Z2923 57),Z4042⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4151,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1356,(R u112 (R u106 Z2368 106) 112),Z3269⟩,⟨(R u70 Z677 70),Z1481,(R (R Z2642 u113 113) u123 123),Z3908⟩,⟨Z896,Z1581,(R Z2800 u120 120),Z3986⟩,⟨(R u70 Z1091 70),(R (R (R Z1904 u69 69) u97 97) u109 109),(R u57 Z3012 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4084,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1153 71),(R u71 Z1988 71),(R u57 Z3112 57)⟩,⟨Z493,Z1389,(R u112 Z2470 112),Z3319⟩,⟨Z739,Z1514,Z2663,Z3936⟩,⟨Z947,Z1629,Z2824,Z4010⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4103 u107 107),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1226 57),(R u112 Z2039 112),Z3200⟩,⟨Z565,Z1410,(R u57 Z2503 57),Z3488⟩,⟨(R u1 Z806 1),Z1536,(R Z2696 u120 120),Z3954⟩,⟨Z995,Z1754,(R Z2880 u184 184),(R Z4028 u120 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4131 u107 107),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1317 u89 89) u122 122),Z2231,Z3246⟩,⟨(R u6 Z648 6),Z1427,(R (R Z2591 u113 113) u122 122),Z3823⟩,⟨Z873,Z1565,Z2762,Z3974⟩,⟨Z1045,Z1837,(R u57 Z2947 57),Z4046⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4155,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1373 u123 123),(R u106 Z2374 106),Z3277⟩,⟨(R u7 Z691 7),Z1487,Z2647,Z3912⟩,⟨Z903,Z1585,(R Z2805 u120 120),Z3990⟩,⟨(R u70 Z1099 70),(R u6 Z1925 6),Z3052,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4088,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1163,(R u71 Z1997 71),(R u57 Z3122 57)⟩,⟨Z527,Z1393,(R u112 (R Z2482 u108 108) 112),Z3372⟩,⟨(R Z763 u48 48),Z1519,Z2667,Z3942⟩,⟨Z951,Z1637,Z2846,Z4014⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4108,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1269,(R u106 (R u105 Z2148 105) 106),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z576 u108 108),Z1414,Z2545,Z3501⟩,⟨(R u65 Z830 65),Z1540,Z2729,(R Z3960 u107 107)⟩,⟨Z1000,(R (R Z1794 u97 97) u107 107),(R Z2884 u184 184),Z4032⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z4136 u109 109) u120 120),(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1321 u122 122),(R (R Z2249 u42 42) u48 48),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u70 Z661 70),(R Z1453 u157 157),Z2607,Z3896⟩,⟨Z880,Z1570,Z2771,Z3978⟩,⟨(R Z1054 u69 69),(R Z1846 u108 108),(R u57 Z2953 57),Z4050⟩⟩,⟨⟨⟨Z424,Z4159,Z424,Z424⟩,Z1377,Z2395,(R u112 Z3293 112)⟩,⟨(R Z709 u143 143),Z1492,Z2651,(R Z3920 u107 107)⟩,⟨Z921,(R Z1612 u160 160),Z2809,(R Z3996 u107 107)⟩,⟨Z1105,(R u70 Z1941 70),(R Z3076 u188 188),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4075,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u71 Z1139 71),(R u70 Z1950 70),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u106 Z463 106),(R Z4164 u120 120),(R u106 Z463 106),(R u106 Z463 106)⟩,Z1382,(R u112 Z2416 112),(R u112 Z3302 112)⟩,⟨(R u71 Z723 71),Z1500,Z2656,Z3928⟩,⟨Z931,Z1617,Z2814,Z4003⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,Z1189,(R u71 Z2004 71),(R Z3179 u190 190)⟩,⟨(R Z553 u140 140),Z1403,(R u112 (R Z2487 u108 108) 112),Z3382⟩,⟨Z777,Z1526,Z2682,Z3947⟩,⟨(R Z975 u148 148),Z1705,(R Z2856 u120 120),Z4019⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4123 u107 107) u109 109),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1293 u154 154),Z2175,Z3231⟩,⟨Z596,Z1419,(R Z2567 u178 178),Z3581⟩,⟨Z854,Z1550,(R (R Z2752 u113 113) u125 125),Z3967⟩,⟨Z1013,Z1810,(R u57 Z2918 57),(R Z4038 u107 107)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4148,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1346 u155 155),(R (R Z2351 u42 42) u48 48),Z3265⟩,⟨(R u70 Z673 70),(R Z1478 u125 125),Z2626,Z3905⟩,⟨Z892,Z1576,Z2788,Z3983⟩,⟨(R Z1079 u150 150),(R Z1851 u108 108),(R u57 Z3003 57),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4080 u107 107),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1148 71),(R u7 Z1967 7),(R u57 Z3106 57)⟩,⟨Z481,Z1386,(R u112 Z2464 112),(R Z3312 u120 120)⟩,⟨(R u71 Z730 71),Z1511,Z2660,(R Z3932 u120 120)⟩,⟨Z939,Z1625,Z2820,(R Z4007 u120 120)⟩⟩,⟨⟨⟨Z189,Z4099,Z189,Z189⟩,(R Z1213 u120 120),(R Z2033 u48 48),(R Z3183 u190 190)⟩,⟨Z559,Z1407,(R u57 Z2497 57),Z3390⟩,⟨Z786,Z1533,Z2689,Z3951⟩,⟨Z983,(R u106 Z1736 106),Z2863,Z4025⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z4128 u107 107) u120 120),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1307,(R (R Z2194 u41 41) u171 171),(R Z3236 u191 191)⟩,⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z1423,Z2586,Z3727⟩,⟨Z866,Z1562,Z2758,(R Z3971 u120 120)⟩,⟨Z1039,Z1828,(R u57 Z2925 57),Z4043⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4152,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1370 u89 89) u123 123),(R u112 Z2369 112),Z3271⟩,⟨(R u70 Z679 70),Z1482,(R (R Z2644 u113 113) u123 123),Z3909⟩,⟨Z897,Z1582,(R Z2801 u120 120),Z3987⟩,⟨(R u70 Z1093 70),(R u6 Z1918 6),(R u57 Z3013 57),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4085,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1155 71),(R u71 Z1991 71),(R u57 Z3116 57)⟩,⟨Z506,Z1390,(R u112 Z2475 112),Z3320⟩,⟨Z745,Z1516,Z2664,Z3937⟩,⟨Z948,Z1634,Z2843,Z4011⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4104 u109 109),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1229 57),(R u112 Z2042 112),Z3204⟩,⟨Z567,Z1411,(R u57 Z2505 57),Z3491⟩,⟨(R u1 Z808 1),Z1537,(R Z2698 u120 120),Z3955⟩,⟨Z996,Z1760,(R Z2881 u184 184),Z4029⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4133 u109 109),(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1318 u89 89) u122 122),Z2232,Z3247⟩,⟨(R u6 Z650 6),Z1428,(R (R Z2592 u113 113) u122 122),Z3854⟩,⟨Z875,Z1566,Z2764,Z3975⟩,⟨Z1048,Z1838,(R u57 Z2948 57),Z4047⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4156,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1374 u89 89) u123 123),Z2382,Z3279⟩,⟨(R u7 Z694 7),Z1488,Z2648,Z3913⟩,⟨Z905,Z1587,Z2806,Z3991⟩,⟨(R u70 Z1100 70),(R u70 Z1935 70),(R Z3073 u188 188),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4089,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1178,(R u71 Z1999 71),(R u57 Z3123 57)⟩,⟨Z528,Z1394,(R u112 (R Z2483 u108 108) 112),Z3373⟩,⟨(R u112 Z769 112),Z1520,Z2675,Z3943⟩,⟨Z952,Z1638,Z2847,Z4015⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4109 u120 120),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1280,(R u106 (R u105 Z2150 105) 106),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z577 u108 108),Z1415,(R Z2562 u178 178),Z3517⟩,⟨(R (R Z840 u89 89) u113 113),Z1541,Z2730,(R Z3961 u109 109)⟩,⟨Z1001,(R (R Z1798 u97 97) u107 107),(R Z2885 u184 184),Z4033⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4137 u109 109),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1322,Z2280,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u70 Z664 70),Z1462,(R Z2615 u179 179),Z3898⟩,⟨Z882,Z1571,Z2784,Z3979⟩,⟨(R u6 Z1069 6),(R Z1847 u108 108),(R u57 Z2955 57),Z4051⟩⟩,⟨⟨⟨Z433,Z4160,Z433,Z433⟩,Z1378,Z2396,Z3294⟩,⟨(R u71 Z714 71),Z1494,Z2652,(R Z3922 u109 109)⟩,⟨Z924,(R Z1613 u160 160),Z2810,(R Z3997 u109 109)⟩,⟨(R u7 Z1116 7),(R u70 Z1944 70),(R Z3077 u188 188),Z4071⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477971 ok2477971)
