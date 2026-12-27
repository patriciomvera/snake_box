import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3227907) (lf 548883) (lf 548883)) (node (lf 7315234859) (lf 131953878499386) (lf 7315234859) (lf 7315234859)) (lf 12027664488512367419458) (lf 123710025162959)) (node (node (lf 47832447000599) (lf 3424565) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 138554169589866) (lf 101716973625493) (lf 101716973625493)) (lf 7315497035) (lf 61029808365639)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (lf 68723570860077) (lf 1794263) (lf 68727060930637)) (node (node (lf 1008911880453062808) (lf 102264782405656) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 9371810785588483047582) (lf 1558296054712582170) (lf 13577312605488510992464))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 15906349229) (lf 119860189937736) (lf 15906349229) (lf 15906349229)) (lf 44535120453701) (lf 1843297)) (node (node (lf 963870386419851410) (lf 3162431) (lf 963870386419851410) (lf 963870386419851410)) (lf 101717107859607) (lf 15906480325) (lf 130857387475110)) (node (node (lf 10805813397) (lf 3457381) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 14832803989) (lf 139104127590605)) (node (node (lf 55528357404707) (lf 1572928) (lf 55528357404707) (lf 55528357404707)) (lf 12953559201) (lf 68725718605901) (lf 8523800663))) (node (node (node (lf 1812127763) (lf 3162391) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 139652204838996) (lf 16040452267) (lf 16040452267)) (lf 128107132035269) (lf 15101206689)) (node (node (lf 101715631349909) (lf 3342663) (lf 101715631349909) (lf 101715631349909)) (lf 12953526455) (lf 14966989007) (lf 1080992019110461640)) (node (node (lf 6375596055) (lf 3375473) (lf 6375596055) (lf 6375596055)) (lf 69823350956091) (lf 14967038151) (lf 69826572574767)) (node (node (lf 1324087980348203042) (lf 116560312827956) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1663171) (lf 139103053766813) (lf 1711436585126035516))) (node (node (node (lf 10182836931263069331474) (lf 3227941) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3959873587) (lf 125359358771296) (lf 3959873587) (lf 3959873587)) (lf 12175328513094859710530) (lf 13134568226422340206660)) (node (node (lf 50031738707987) (lf 3375445) (lf 50031738707987) (lf 50031738707987)) (lf 105016045559963) (lf 62128917192777) (lf 130857723322538)) (node (node (lf 53328528793625) (lf 3391869) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 123709622509769) (lf 131407411994831)) (node (node (lf 58827831861283) (lf 123157516910646) (lf 58827831861283) (lf 58827831861283)) (lf 125908377182403) (lf 53332690001999) (lf 140203706269886)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 4094009381) (lf 116561118134336) (lf 4094009381) (lf 4094009381)) (lf 127007083520195) (lf 140202699612375)) (node (node (lf 10256777031044749778962) (lf 3359031) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 101167217803412) (lf 139654889193596) (lf 101167217803412) (lf 101167217803412)) (lf 6241755205) (lf 108203214782563847118798886)) (node (node (lf 6241361947) (lf 3342687) (lf 6241361947) (lf 6241361947)) (lf 68723839311925) (lf 1794195) (lf 110016382146554406048989228)) (node (node (lf 3422855203) (lf 117657945423896) (lf 3422855203) (lf 3422855203)) (lf 35738356162593) (lf 121510733373595) (lf 13577312604388730732592))) (node (node (node (lf 385055) (lf 3326221) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 128656283091016) (lf 4228259887) (lf 4228259887)) (lf 57729259986953) (lf 53332689952801)) (node (node (lf 48932092846101) (lf 3408193) (lf 48932092846101) (lf 48932092846101)) (lf 101167352037526) (lf 5436465227) (lf 62129454243913)) (node (node (lf 14832345237) (lf 3408231) (lf 14832345237) (lf 14832345237)) (lf 139100905971885) (lf 52232775720983) (lf 8855504637150434525356)) (node (node (lf 1315106069726666786) (lf 1785946) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 4765294659) (lf 53332555767837) (lf 7986667575))) (node (node (node (lf 10403094675) (lf 3375385) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 126458199326806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443769540) (lf 6778806339)) (node (node (lf 6789122479188201341064) (lf 3457353) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622745) (lf 16040714443) (lf 59930565173323)) (node (node (lf 10805829783) (lf 3482023) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 1777753) (lf 69826438324303)) (node (node (lf 127005875298467) (lf 125356405981236) (lf 127005875298467) (lf 127005875298467)) (lf 46734412128323) (lf 139103053717661) (lf 139104060407996))) (node (node (node (lf 117110136283283) (lf 3162411) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840787) (lf 138553498501216) (lf 3959840787) (lf 3959840787)) (lf 129206375243971) (lf 13134568226422339960868)) (node (node (lf 102815008792731) (lf 3490133) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637226) (lf 123709085573325) (lf 1941613)) (node (node (lf 53330676293657) (lf 3506557) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117047) (lf 14564384921) (lf 140203773452495)) (node (node (lf 129204227498147) (lf 131953610063926) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 69825498701855) (lf 2089153)))) (node (node (node (node (lf 17716936713) (lf 3514795) (lf 17716936713) (lf 17716936713)) (node (lf 11611234469) (lf 125357211287616) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 3522871) (lf 118208171548823) (lf 118208171548823)) (lf 30239992635415) (lf 14027432139) (lf 131407277777095)) (node (node (lf 4093878293) (lf 3473761) (lf 4093878293) (lf 4093878293)) (lf 68723570810909) (lf 1531274456747122756) (lf 139104127639781)) (node (node (lf 6644097059) (lf 126454038577176) (lf 6644097059) (lf 6644097059)) (lf 11806208975238779502624) (lf 999920078253801626) (lf 16175194321))) (node (node (node (lf 1433759) (lf 3260687) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 117661971955796) (lf 4228243495) (lf 4228243495)) (lf 99135754527527676485861384) (lf 12986944728738600517664)) (node (node (lf 88520954929301) (lf 3391811) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813337) (lf 5302214727) (lf 128108608659657)) (node (node (lf 2214846491) (lf 3359083) (lf 2214846491) (lf 2214846491)) (lf 9298023808194401697948) (lf 12618104422856315822102) (lf 62129856929895)) (node (node (lf 125906229502117) (lf 1917034) (lf 125906229502117) (lf 125906229502117)) (lf 6644359235) (lf 68725718556701) (lf 15638143161))) (node (node (node (lf 1269907) (lf 3195163) (lf 1269907) (lf 1269907)) (node (lf 1369129474381430828) (lf 139652339056726) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 8560262142083443769480) (lf 6913024035)) (node (node (lf 7969822190145161576584) (lf 3195211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638710399019) (lf 8781650092566125297862) (lf 13355938164705535475786)) (node (node (lf 12819095707) (lf 3473779) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 53332287348809) (lf 110621361578709332567638062)) (node (node (lf 126456052375714) (lf 138550545711156) (lf 126456052375714) (lf 126456052375714)) (lf 55531042054213) (lf 9298167940976811278492) (lf 1720444884563640382))) (node (node (node (lf 117110136348821) (lf 3309867) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 131956697071716) (lf 29140480991253) (lf 29140480991253)) (lf 129207314800843) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3424599) (lf 102815008776339) (lf 102815008776339)) (lf 104466155389082) (lf 1080978823360118984) (lf 68726792478821)) (node (node (lf 123705863954589) (lf 3408255) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866543) (lf 15101272265) (lf 8855513644349823500462)) (node (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (lf 1026937276964839618) (lf 69825364451359) (lf 1974497)))) (node (node (node (node (lf 1638537) (lf 3211529) (lf 1638537) (lf 1638537)) (node (lf 12685025453) (lf 138551351017536) (lf 12685025453) (lf 12685025453)) (lf 1035941177416278210) (lf 9371954918371161194654)) (node (node (lf 118209782210711) (lf 3440955) (lf 118209782210711) (lf 118209782210711)) (lf 93696104703966975552176150) (lf 14027432133) (lf 130857454854342)) (node (node (lf 10805813403) (lf 3228003) (lf 10805813403) (lf 10805813403)) (lf 106115557187741) (lf 12544200349672429617172) (lf 139104127639725)) (node (node (lf 11476967587) (lf 139648178307096) (lf 11476967587) (lf 11476967587)) (lf 12953575613) (lf 53332555816989) (lf 974899))) (node (node (node (lf 1204243) (lf 3195157) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 126458065109076) (lf 11879702695) (lf 11879702695)) (lf 110514274869385) (lf 15101321425)) (node (node (lf 101715631349911) (lf 3342661) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719541) (lf 7449731143) (lf 16175145189)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (lf 1564735) (lf 14967054551) (lf 69826572574823)) (node (node (lf 1368103) (lf 100067638165556) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 139103322218715) (lf 208915598770236))) (node (node (node (lf 46732801122323) (lf 3408159) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 128657491050586) (lf 3691421747) (lf 3691421747)) (lf 58829979623499) (lf 1876069)) (node (node (lf 50029725442067) (lf 3457357) (lf 50029725442067) (lf 50029725442067)) (lf 11584834534455804051482) (lf 62128917192783) (lf 131407546245323)) (node (node (lf 14966841503) (lf 3449251) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 53332287332377) (lf 132507192090799)) (node (node (lf 58827026571307) (lf 109963377180726) (lf 58827026571307) (lf 58827026571307)) (lf 11953940565911115702338) (lf 53332690034775) (lf 14093884494345342271550))) (node (node (node (lf 954862087519248530) (lf 3227955) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11363464594523139899412) (lf 131956831289446) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053962173263995074) (lf 129757741613220)) (node (node (lf 837756402579759250) (lf 3359067) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311931) (lf 1761493) (lf 68726792478765)) (node (node (lf 123708011454621) (lf 3539327) (lf 123708011454621) (lf 123708011454621)) (lf 7084410014100092207262) (lf 1794139) (lf 62129856946257)) (node (node (lf 1053944579064430763) (lf 123157785346106) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630151028807) (lf 105785658228184424664121374) (lf 3162371))))) (node (node (node (node (node (lf 548899) (lf 3260675) (lf 548899) (lf 548899)) (node (lf 3288703013) (lf 138550948364346) (lf 3288703013) (lf 3288703013)) (lf 12027736546106405347394) (lf 140202833862871)) (node (node (lf 47832446984211) (lf 3473717) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996881045) (lf 139653681234026) (lf 103915996881045) (lf 103915996881045)) (lf 5436448837) (lf 61029808365607)) (node (node (lf 2214830107) (lf 3342685) (lf 2214830107) (lf 2214830107)) (lf 68723570860061) (lf 1761475) (lf 68727060930605)) (node (node (lf 1335331) (lf 105563317338136) (lf 1335331) (lf 1335331)) (lf 9371806279240076607646) (lf 1558297154224209946) (lf 13577312605488510992432))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 1433647) (lf 123158724870216) (lf 1433647) (lf 1433647)) (lf 48933166964805) (lf 53332690051153)) (node (node (lf 1253401) (lf 3277119) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 15906611405) (lf 1908841)) (node (node (lf 12684894365) (lf 3506533) (lf 12684894365) (lf 12684894365)) (lf 139100906021021) (lf 14295802005) (lf 139104127590573)) (node (node (lf 55528894275619) (lf 1638472) (lf 55528894275619) (lf 55528894275619)) (lf 12953526433) (lf 68725718605853) (lf 8523800631))) (node (node (node (lf 3422740499) (lf 3211543) (lf 3422740499) (lf 3422740499)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (lf 128107668906181) (lf 8302034753247350751392)) (node (node (lf 101715094446217) (lf 3375433) (lf 101715094446217) (lf 101715094446217)) (lf 12416639129) (lf 16040730831) (lf 1925227)) (node (node (lf 6375858207) (lf 3408241) (lf 6375858207) (lf 6375858207)) (lf 35738356211759) (lf 14967038103) (lf 69826438324327)) (node (node (lf 1324114368627269666) (lf 117659824472116) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1613893) (lf 123709890928845) (lf 16980484317))) (node (node (node (lf 10182981046451145187346) (lf 3309861) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3691405347) (lf 126458870415456) (lf 3691405347) (lf 3691405347)) (lf 120410416455883) (lf 13134568226422340206628)) (node (node (lf 10404224882845128286226) (lf 3391829) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399583387) (lf 12396644407632502292552) (lf 1071986469458493610)) (node (node (lf 53330676293663) (lf 3416479) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117051) (lf 15101272279) (lf 131407411994799)) (node (node (lf 10994520702001000833058) (lf 125356540198966) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747322053) (lf 69825498701911) (lf 2089213)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 7315234853) (lf 117660629778496) (lf 7315234853) (lf 7315234853)) (lf 118211393167559) (lf 122610245099679)) (node (node (lf 87421443301523) (lf 3408183) (lf 87421443301523) (lf 87421443301523)) (lf 103366241058964) (lf 7315497029) (lf 108203214755541699262988326)) (node (node (lf 2214830101) (lf 3375457) (lf 2214830101) (lf 2214830101)) (lf 68723839311917) (lf 981902380739608722) (lf 132507057873125)) (node (node (lf 6644080675) (lf 119856968712216) (lf 6644080675) (lf 6644080675)) (lf 35737953509409) (lf 14967070923) (lf 16175194349))) (node (node (node (lf 647199) (lf 3162383) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 131954818023496) (lf 7449485359) (lf 7449485359)) (lf 57729796874309) (lf 53332555800609)) (node (node (lf 84628054252200188107210772) (lf 3440961) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 104465886920854) (lf 5436465223) (lf 62129454227529)) (node (node (lf 14832607389) (lf 3424615) (lf 14832607389) (lf 14832607389)) (lf 139100905971869) (lf 48934106488855) (lf 9298240007368015970476)) (node (node (lf 99517413499043) (lf 1835104) (lf 99517413499043) (lf 99517413499043)) (lf 5033730115) (lf 68725987057741) (lf 1908953))) (node (node (node (lf 1220755) (lf 3424537) (lf 1220755) (lf 1220755)) (node (lf 62125695688749) (lf 128657222615126) (lf 62125695688749) (lf 62125695688749)) (lf 7969930299079227113608) (lf 6778806307)) (node (node (lf 7969714099905612644488) (lf 3490121) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953526425) (lf 14966972615) (lf 59930565173291)) (node (node (lf 12819112095) (lf 3359091) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 53332287348821) (lf 69826438291535)) (node (node (lf 127005875364007) (lf 126455917625396) (lf 127005875364007) (lf 127005875364007)) (lf 55531042021443) (lf 9298167940976811344076) (lf 2089087))) (node (node (node (lf 99516339658901) (lf 3195179) (lf 99516339658901) (lf 99516339658901)) (node (lf 92484965266054652776169490) (lf 139653010145376) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129207314784459) (lf 130307766132933)) (node (node (lf 120407194837147) (lf 3539285) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637210) (lf 123709085573321) (lf 62129722712165)) (node (node (lf 10625612834976808796184) (lf 3539325) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 105015911309487) (lf 15101272277) (lf 140203773452463)) (node (node (lf 129205167038635) (lf 138550679928886) (lf 129205167038635) (lf 129205167038635)) (lf 954875284611965122) (lf 69825364451415) (lf 2072817)))) (node (node (node (node (lf 17717329929) (lf 3547567) (lf 17717329929) (lf 17717329929)) (node (lf 12684992683) (lf 126456722931776) (lf 12684992683) (lf 12684992683)) (lf 127008023044291) (lf 140202699579551)) (node (node (lf 118209782161559) (lf 3178809) (lf 118209782161559) (lf 118209782161559)) (lf 93694038668630720082395158) (lf 13758980293) (lf 131407277777063)) (node (node (lf 6241361941) (lf 3490145) (lf 6241361941) (lf 6241361941)) (lf 95507501207548606221221916) (lf 1531274456747122708) (lf 130307900350669)) (node (node (lf 3422904355) (lf 128653061865496) (lf 3422904355) (lf 3422904355)) (lf 11806208975238511067168) (lf 1810525) (lf 16175177961))) (node (node (node (lf 1695903) (lf 3293455) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 119860995244116) (lf 7449468967) (lf 7449468967)) (lf 114912455614661) (lf 12986944728738600452128)) (node (node (lf 101715094462613) (lf 3178821) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558553) (lf 6375989323) (lf 16175145191)) (node (node (lf 2214846487) (lf 3391851) (lf 2214846487) (lf 2214846487)) (lf 9298023808194401632412) (lf 12618104419557713690646) (lf 69826572574827)) (node (node (lf 98967590576290) (lf 1966192) (lf 98967590576290) (lf 98967590576290)) (lf 6644392003) (lf 105180088500219139439820828) (lf 15571026104))) (node (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 105564995961004) (lf 123159932829786) (lf 105564995961004) (lf 105564995961004)) (lf 8560262142083443753096) (lf 7181459523)) (node (node (lf 7969822190145161560200) (lf 3244363) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487979) (lf 1712209) (lf 13355938164705535475754)) (node (node (lf 14966579355) (lf 3506547) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 53332287348761) (lf 110621361574202983892762670)) (node (node (lf 126456052433063) (lf 139650057355316) (lf 126456052433063) (lf 126456052433063)) (lf 55531042086981) (lf 9298154428528259072156) (lf 1720444884563509310))) (node (node (node (lf 810733705035423890) (lf 3457327) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11363464596172608782372) (lf 138553766936676) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314768067) (lf 129757943210180)) (node (node (lf 120407194820755) (lf 3473751) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 1080987069898670284) (lf 59930565189709)) (node (node (lf 123705863954585) (lf 3441023) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866527) (lf 15101272217) (lf 9372026984762365821102)) (node (node (lf 129205167022243) (lf 116560715481146) (lf 129205167022243) (lf 129205167022243)) (lf 1026937276964864197) (lf 69825364418639) (lf 1974465)))) (node (node (node (node (lf 630813) (lf 3227913) (lf 630813) (lf 630813)) (node (lf 15906250925) (lf 139650862661696) (lf 15906250925) (lf 15906250925)) (lf 1035945575462789314) (lf 9371954918371161129118)) (node (node (lf 819742003801809042) (lf 3522875) (lf 819742003801809042) (lf 819742003801809042)) (lf 93696104730989123407757334) (lf 14832771277) (lf 130857454854310)) (node (node (lf 10537361557) (lf 3375461) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 14564368581) (lf 139104396091621)) (node (node (lf 11476983971) (lf 1474612) (lf 11476983971) (lf 11476983971)) (lf 12953575609) (lf 51133398294605) (lf 811059))) (node (node (node (lf 1543675923) (lf 3227925) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 128657088397396) (lf 16040468655) (lf 16040468655)) (lf 119311039013063) (lf 15101321377)) (node (node (lf 119307817394327) (lf 3162439) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974297) (lf 7449862223) (lf 132506789388489)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (lf 35738356244535) (lf 14564384967) (lf 62129856897103)) (node (node (lf 56628003266595) (lf 102266661453876) (lf 56628003266595) (lf 56628003266595)) (lf 1614019) (lf 123709890977949) (lf 208915598639164))) (node (node (node (lf 46731190542357) (lf 3178785) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 131956025983066) (lf 3959857203) (lf 3959857203)) (lf 58829979639883) (lf 59930162520133)) (node (node (lf 50031738724379) (lf 3178833) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455803985946) (lf 53331750395977) (lf 131407546245291)) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 96111964126363120197550110) (lf 48933972287513) (lf 132507192058063)) (node (node (lf 58827831877675) (lf 116560447045686) (lf 58827831877675) (lf 58827831877675)) (lf 112713432342723) (lf 53332690034767) (lf 17114718431))) (node (node (node (lf 1237015) (lf 3277107) (lf 1237015) (lf 1237015)) (node (lf 11363464596172608667668) (lf 138553901154406) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1679437) (lf 1892455)) (node (node (lf 981871590655615122) (lf 3391835) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504365) (lf 1794261) (lf 68727060930661)) (node (node (lf 864779649745649816) (lf 1245208) (lf 864779649745649816) (lf 864779649745649816)) (lf 9371810785588751548590) (lf 52233044189211) (lf 62129856946225)) (node (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (lf 56630687899719) (lf 123710025195727) (lf 3187075))))) (node (node (node (node (node (lf 141841429446674) (lf 3293443) (lf 141841429446674) (lf 141841429446674)) (node (lf 4094042157) (lf 139650460008506) (lf 4094042157) (lf 4094042157)) (lf 113812943986883) (lf 123710025162911)) (node (node (lf 47832447049751) (lf 3506485) (lf 47832447049751) (lf 47832447049751)) (node (lf 103366442524836) (lf 138554572243056) (lf 103366442524836) (lf 103366442524836)) (lf 6241787981) (lf 56631493189671)) (node (node (lf 1946378261) (lf 3211615) (lf 1946378261) (lf 1946378261)) (lf 35738221977645) (lf 1761427) (lf 68726792429645)) (node (node (lf 2617548835) (lf 109961363914776) (lf 2617548835) (lf 2617548835)) (lf 1581121) (lf 14832853195) (lf 13577312605488510795824))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 3288719403) (lf 125357748158536) (lf 3288719403) (lf 3288719403)) (lf 40136939708425) (lf 53332690018385)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (lf 104465954168998) (lf 8707854109071898132676) (lf 62129454243941)) (node (node (lf 14832378013) (lf 3539301) (lf 14832378013) (lf 14832378013)) (lf 106115557138605) (lf 990910679573102740) (lf 9298240007368016167116)) (node (node (lf 55528894341157) (lf 1736788) (lf 55528894341157) (lf 55528894341157)) (lf 7121298999747529801888) (lf 53332555767885) (lf 7986798679))) (node (node (node (lf 3422773267) (lf 3227927) (lf 3422773267) (lf 3422773267)) (node (lf 16040452263) (lf 123159664394326) (lf 16040452263) (lf 16040452263)) (lf 128106595131529) (lf 6913040483)) (node (node (lf 119309428007061) (lf 3408201) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703129) (lf 13893198023) (lf 61030211084387)) (node (node (lf 86441664369572614550798358) (lf 3441009) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211743) (lf 122609976533143) (lf 61030076833871)) (node (node (lf 100617059360931) (lf 119858847760436) (lf 100617059360931) (lf 100617059360931)) (lf 42336097181763) (lf 123709890928797) (lf 16980484285))) (node (node (node (lf 99516071190675) (lf 3162407) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405331) (lf 128657893703776) (lf 3691405331) (lf 3691405331)) (lf 129206509478091) (lf 13134550210374361710628)) (node (node (lf 10404368998033204142098) (lf 3424597) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 12396716465226540220488) (lf 129758144315562)) (node (node (lf 53328528777241) (lf 3441021) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372719) (lf 14564384969) (lf 140203773485263)) (node (node (lf 10994736874783114616866) (lf 126456051843126) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840344261) (lf 53332690001951) (lf 2089201)))) (node (node (node (node (lf 13020446866) (lf 3449251) (lf 13020446866) (lf 13020446866)) (node (lf 7315365933) (lf 119859653066816) (lf 7315365933) (lf 7315365933)) (lf 127007486189767) (lf 140202699612367)) (node (node (lf 100615582834835) (lf 3424567) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 7315628109) (lf 108203214782563847118569510)) (node (node (lf 4093911069) (lf 3408225) (lf 4093911069) (lf 4093911069)) (lf 68723839311901) (lf 1744981) (lf 132507057873101)) (node (node (lf 2886000675) (lf 123155503644696) (lf 2886000675) (lf 2886000675)) (lf 11806208975238779568176) (lf 14967070875) (lf 132507192107217))) (node (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 138551887888456) (lf 3154468903) (lf 3154468903)) (lf 99135754527527676485877828) (lf 53332287299617)) (node (node (lf 84628054252200188107210760) (lf 3522881) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1515577) (lf 6376005711) (lf 132506789404901)) (node (node (lf 8117414157133615939732) (lf 3457383) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084401006900703232156) (lf 12618104422856315822150) (lf 9298240007367613317292)) (node (node (lf 125905692565667) (lf 1867876) (lf 125905692565667) (lf 125905692565667)) (lf 6644342851) (lf 68725987057693) (lf 1908921))) (node (node (node (lf 10403111059) (lf 3490073) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 131955757547606) (lf 62126769446959) (lf 62126769446959)) (lf 8560226109437932765320) (lf 7181492323)) (node (node (lf 7969822190145161576596) (lf 3539273) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 864792845495992472) (lf 16040714439) (lf 61030076801099)) (node (node (lf 14966595743) (lf 3391859) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 48934106603593) (lf 69826438291503)) (node (node (lf 100067236438178) (lf 128654940913716) (lf 100067236438178) (lf 100067236438178)) (lf 46734412161093) (lf 8265136760400524181660) (lf 69826438225983))) (node (node (node (lf 117108525703317) (lf 3244331) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 126459138850916) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 130307766132901)) (node (node (lf 102814874558611) (lf 3359063) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844155546) (lf 123709085556937) (lf 68727060930667)) (node (node (lf 10625756950164884652056) (lf 3359103) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105015911309471) (lf 14564368585) (lf 9372026984762366017742)) (node (node (lf 102816082649251) (lf 139650191573046) (lf 102816082649251) (lf 102816082649251)) (lf 1026932878649893058) (lf 52232909938719) (lf 2072801)))) (node (node (node (node (lf 1245321) (lf 3383707) (lf 1245321) (lf 1245321)) (node (lf 15906218155) (lf 128655746220096) (lf 15906218155) (lf 15906218155)) (lf 127008023109831) (lf 9371954918371161194702)) (node (node (lf 100615985488019) (lf 3359035) (lf 100615985488019) (lf 100615985488019)) (lf 93696104730989123407855654) (lf 14832738507) (lf 128108608413863)) (node (node (lf 6241624093) (lf 3514795) (lf 6241624093) (lf 6241624093)) (lf 106115557187765) (lf 1531272257522401300) (lf 130307900350637)) (node (node (lf 6644129827) (lf 131951596797976) (lf 6644129827) (lf 6644129827)) (lf 11806208974138999439392) (lf 53332555817045) (lf 8892402629997261095088))) (node (node (node (lf 1695919) (lf 3326223) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 123159530176596) (lf 7449600047) (lf 7449600047)) (lf 119310502125765) (lf 12986944728738332016672)) (node (node (lf 119307280507029) (lf 3195205) (lf 119307280507029) (lf 119307280507029)) (lf 35737953542169) (lf 7449731147) (lf 132506789404873)) (node (node (lf 4228128799) (lf 3441003) (lf 4228128799) (lf 4228128799)) (lf 9298010295745849426076) (lf 103367511432038939215052822) (lf 62129856929871)) (node (node (lf 125355869642914) (lf 2064508) (lf 125355869642914) (lf 125355869642914)) (lf 11880144576919061954627) (lf 105181121531399715726917660) (lf 2072701))) (node (node (node (lf 46730922074131) (lf 3277083) (lf 46730922074131) (lf 46730922074131)) (node (lf 131953275027628) (lf 125358956118106) (lf 131953275027628) (lf 131953275027628)) (lf 1663051) (lf 7181459491)) (node (node (lf 1269787) (lf 3260747) (lf 1269787) (lf 1269787)) (lf 34638576115739) (lf 53331750412361) (lf 13355929156955920744490)) (node (node (lf 12819095703) (lf 3539315) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 48934106505241) (lf 132507192090855)) (node (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (lf 11953868503918762827842) (lf 9298167940976408625308) (lf 1720444884026638398))) (node (node (node (lf 954848893111279762) (lf 3178801) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11363464596172608782356) (lf 139653278580836) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 981897982156300482) (lf 129757943210148)) (node (node (lf 120409073901723) (lf 3490135) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026805) (lf 1080987069898670280) (lf 59930565189677)) (node (node (lf 106113677893785) (lf 3473791) (lf 106113677893785) (lf 106113677893785)) (lf 140200551833775) (lf 14564270233) (lf 9372026984762097385646)) (node (node (lf 837765199746654370) (lf 117660227125306) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 69825364418591) (lf 1843393)))) (node (node (node (node (lf 630829) (lf 3326217) (lf 630829) (lf 630829)) (node (lf 12684992677) (lf 116561655005256) (lf 12684992677) (lf 12684992677)) (lf 1035945575865442498) (lf 9371954918370892693662)) (node (node (lf 963857191877664914) (lf 3277117) (lf 963857191877664914) (lf 963857191877664914)) (lf 93696104730988573316399126) (lf 15906513101) (lf 127558852591782)) (node (node (lf 12684861595) (lf 3391845) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 14564368533) (lf 132507057823949)) (node (node (lf 93469629776035) (lf 1490998) (lf 93469629776035) (lf 93469629776035)) (lf 12953575585) (lf 68725718605909) (lf 203417570787378))) (node (node (node (lf 1812111379) (lf 3277077) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 131955623329876) (lf 11745452199) (lf 11745452199)) (lf 128106595147913) (lf 123709890961569)) (node (node (lf 101715094462601) (lf 3211591) (lf 101715094462601) (lf 101715094462601)) (lf 12416639157) (lf 14027448523) (lf 15638241481)) (node (node (lf 6375596059) (lf 3309935) (lf 6375596059) (lf 6375596059)) (lf 35738356244527) (lf 14564384919) (lf 62129856897071)) (node (node (lf 56628540137507) (lf 105565196386356) (lf 56628540137507) (lf 56628540137507)) (lf 13624729795) (lf 139103053766869) (lf 1711436585126035516))) (node (node (node (lf 46732801155093) (lf 3277089) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 138553095848026) (lf 3557187619) (lf 3557187619)) (lf 58829979607107) (lf 59930162520101)) (node (node (lf 50029859659795) (lf 3211601) (lf 50029859659795) (lf 50029859659795)) (lf 11584825526706189451290) (lf 62127843418185) (lf 130307900137643)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 106115691405495) (lf 53332287234073) (lf 132507192058031)) (node (node (lf 32438747488291) (lf 117659958689846) (lf 32438747488291) (lf 32438747488291)) (lf 125907571876035) (lf 69825498701915) (lf 17114718399))) (node (node (node (lf 47830433718291) (lf 3375413) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447589) (lf 139653412798566) (lf 103916265447589) (lf 103916265447589)) (lf 5167996997) (lf 57731273482311)) (node (node (lf 981886983818403986) (lf 3440987) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064504349) (lf 1745091) (lf 62129722662989)) (node (node (lf 1008911880453079196) (lf 98966247473176) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 9371810785588751548574) (lf 1558297154291458122) (lf 62129722695729)) (node (node (lf 3288703019) (lf 126456320278586) (lf 3288703019) (lf 3288703019)) (lf 56630687883331) (lf 140202833862875) (lf 3195139))))) (node (node (node (node (node (lf 1335443) (lf 3326211) (lf 1335443) (lf 1335443)) (node (lf 7315267629) (lf 109964048269376) (lf 7315267629) (lf 7315267629)) (lf 118210990497987) (lf 122610245099727)) (node (node (lf 10256632915856673923090) (lf 3522869) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 103366442524820) (lf 139654083887216) (lf 103366442524820) (lf 103366442524820)) (lf 7315529805) (lf 108203214782563847118798918)) (node (node (lf 4093878299) (lf 3318163) (lf 4093878299) (lf 4093878299)) (lf 35738221977629) (lf 1794243) (lf 68726792429613)) (node (node (lf 2885984291) (lf 116558433779736) (lf 2885984291) (lf 2885984291)) (lf 35738356260897) (lf 14832853147) (lf 13577312605488242360368))) (node (node (node (lf 13691617436) (lf 3293453) (lf 13691617436) (lf 13691617436)) (node (lf 3288719399) (lf 126457259802696) (lf 3288719399) (lf 3288719399)) (lf 57729796874311) (lf 53332690018337)) (node (node (lf 31337759301653) (lf 3375425) (lf 31337759301653) (lf 31337759301653)) (lf 104465954168982) (lf 1695823) (lf 57731273498697)) (node (node (lf 12684861589) (lf 3359079) (lf 12684861589) (lf 12684861589)) (lf 106115557138589) (lf 1761367) (lf 9298240007368016167084)) (node (node (lf 1315079681447600162) (lf 1753174) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 1597507) (lf 68725987057749) (lf 7986798647))) (node (node (node (lf 10134659219) (lf 3277079) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 125358687682646) (lf 16040583343) (lf 16040583343)) (lf 128107132035209) (lf 7181475939)) (node (node (lf 101715631349897) (lf 3424585) (lf 101715631349897) (lf 101715631349897)) (lf 12953526453) (lf 14966972619) (lf 61030211084363)) (node (node (lf 10805829787) (lf 3457393) (lf 10805829787) (lf 10805829787)) (lf 69823350956087) (lf 999917878962077846) (lf 61030076833839)) (node (node (lf 127005338427555) (lf 123157382692916) (lf 127005338427555) (lf 127005338427555)) (lf 46734143692867) (lf 139103053717709) (lf 16980353213))) (node (node (node (lf 99516339626131) (lf 3227943) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959840803) (lf 131956428636256) (lf 3959840803) (lf 3959840803)) (lf 120410282221763) (lf 13134568224772871192612)) (node (node (lf 87421711769747) (lf 3473749) (lf 87421711769747) (lf 87421711769747)) (lf 855787295844155546) (lf 114912858317001) (lf 130857655943338)) (node (node (lf 53330676293661) (lf 3473789) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372703) (lf 119311441666201) (lf 140203773485231)) (node (node (lf 102815948431523) (lf 128655075131446) (lf 102815948431523) (lf 102815948431523)) (lf 125908377215173) (lf 69825498701903) (lf 2089185)))) (node (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 11879686315) (lf 123158187999296) (lf 11879686315) (lf 11879686315)) (lf 127008023060679) (lf 140202699612319)) (node (node (lf 100615985504407) (lf 3506487) (lf 100615985504407) (lf 100615985504407)) (lf 31339772698647) (lf 100344827939109294114947140) (lf 108203214782563297027211302)) (node (node (lf 6241394717) (lf 3440993) (lf 6241394717) (lf 6241394717)) (lf 68723570810925) (lf 51132995510293) (lf 132507057873069)) (node (node (lf 3422871587) (lf 125354526933016) (lf 3422871587) (lf 3422871587)) (lf 11806208975238779568160) (lf 14698504347) (lf 16175194345))) (node (node (node (lf 148439304618014) (lf 3244303) (lf 148439304618014) (lf 148439304618014)) (node (lf 4228243499) (lf 139651399532616) (lf 4228243499) (lf 4228243499)) (lf 99135754527527676485877768) (lf 12986944728738600517712)) (node (node (lf 84628054252200188107194376) (lf 3547567) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558581) (lf 7449747535) (lf 15638257893)) (node (node (lf 1302559) (lf 3506535) (lf 1302559) (lf 1302559)) (lf 9298023808194401697964) (lf 12617996333166656798742) (lf 1957999)) (node (node (lf 125906229436579) (lf 1884262) (lf 125906229436579) (lf 125906229436579)) (lf 5033746499) (lf 68725718556749) (lf 1777849))) (node (node (node (lf 1237139) (lf 3162395) (lf 1237139) (lf 1237139)) (node (lf 62126769446957) (lf 138552827412566) (lf 62126769446957) (lf 62126769446957)) (lf 8560262138234951729288) (lf 6913024067)) (node (node (lf 7969822186296669536392) (lf 3162443) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 16040845519) (lf 61030076604459)) (node (node (lf 10671579287) (lf 3424627) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 48934106603545) (lf 110620845065368920025317422)) (node (node (lf 126455515504802) (lf 131953475846196) (lf 126455515504802) (lf 126455515504802)) (lf 55530505183301) (lf 9298167940976811344028) (lf 1720444884563640414))) (node (node (node (lf 117110136316053) (lf 3260715) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661834773) (lf 128658162139236) (lf 33538661834773) (lf 33538661834773)) (lf 129206509461699) (lf 128108474179749)) (node (node (lf 120409073885339) (lf 3408215) (lf 120409073885339) (lf 120409073885339)) (lf 103366643761306) (lf 132505178579145) (lf 62129722712109)) (node (node (lf 88521357631641) (lf 3383707) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866551) (lf 14564368537) (lf 9372026984762366017710)) (node (node (lf 129204361715875) (lf 105565599039546) (lf 129204361715875) (lf 129204361715875)) (lf 1026937276696404162) (lf 69825364451407) (lf 2072769)))) (node (node (node (node (lf 13423018121) (lf 3178761) (lf 13423018121) (lf 13423018121)) (node (lf 11879686309) (lf 131954281152576) (lf 11879686309) (lf 11879686309)) (lf 963883583378350274) (lf 8265145767599913156766)) (node (node (lf 118209782145171) (lf 3391803) (lf 118209782145171) (lf 118209782145171)) (lf 93696104730989123407855638) (lf 15906480331) (lf 131407143297191)) (node (node (lf 85837127663781805736280084) (lf 3539297) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187757) (lf 1531274456545656852) (lf 139104127639757)) (node (node (lf 11208532131) (lf 138548666662936) (lf 11208532131) (lf 11208532131)) (lf 106115691421857) (lf 68725987057755) (lf 974947))) (node (node (node (lf 13825851550) (lf 3178773) (lf 13825851550) (lf 13825851550)) (node (lf 91277957943850287122169894) (lf 125358553464916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128106595147973) (lf 12986944727638820388896)) (node (node (lf 88520954929289) (lf 3227973) (lf 88520954929289) (lf 88520954929289)) (lf 1405158271937331224) (lf 6375989319) (lf 15638257865)) (node (node (lf 6375612447) (lf 3457387) (lf 6375612447) (lf 6375612447)) (lf 9298023808193998979228) (lf 12618104422856248573974) (lf 62129856929839)) (node (node (lf 125356406571173) (lf 2080894) (lf 125356406571173) (lf 125356406571173)) (lf 13356277955) (lf 123709890977997) (lf 208915598770268))) (node (node (node (lf 46731190509587) (lf 3490077) (lf 46731190509587) (lf 46731190509587)) (node (lf 131954281685164) (lf 126458467762266) (lf 131954281685164) (lf 131954281685164)) (lf 50033081294923) (lf 106993846205060452603936802)) (node (node (lf 50029859676187) (lf 3342667) (lf 50029859676187) (lf 50029859676187)) (lf 11584834534455804051498) (lf 62127843434569) (lf 13355938164155175485482)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 53332287332425) (lf 132507192090831)) (node (node (lf 32438747504683) (lf 105565330604086) (lf 32438747504683) (lf 32438747504683)) (lf 11953940561512800755778) (lf 1826911) (lf 14093884494345342271550))) (node (node (node (lf 954862087250813074) (lf 3211569) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11363446580124630417428) (lf 128658296356966) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053955576194228418) (lf 127558718357668)) (node (node (lf 120409073868947) (lf 3539287) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026797) (lf 1080987069898653896) (lf 68726792478797)) (node (node (lf 123705863938201) (lf 3506559) (lf 123705863938201) (lf 123705863938201)) (lf 140200551833759) (lf 8265118743802991411352) (lf 1974385)) (node (node (lf 1053937981860438178) (lf 119859250413626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 105784551419033653416149022) (lf 1144052859925168320)))) (node (node (node (node (lf 147339658756124) (lf 3178765) (lf 147339658756124) (lf 147339658756124)) (node (lf 15906218149) (lf 117661166649416) (lf 15906218149) (lf 15906218149)) (lf 1646665) (lf 9371950412022486253726)) (node (node (lf 963870386017198226) (lf 3309885) (lf 963870386017198226) (lf 963870386017198226)) (lf 105015777091751) (lf 14832738501) (lf 1071984270166769830)) (node (node (lf 14832345243) (lf 3424613) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 14832804037) (lf 132507057823917)) (node (node (lf 1351717) (lf 1523770) (lf 1351717) (lf 1351717)) (lf 12953559225) (lf 51133398294557) (lf 8523800679))) (node (node (node (lf 3422724115) (lf 3326229) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 138552693194836) (lf 12819226795) (lf 12819226795)) (lf 119311039013061) (lf 15101305041)) (node (node (lf 88520954912905) (lf 3227975) (lf 88520954912905) (lf 88520954912905)) (lf 106115288719513) (lf 14027448519) (lf 16175145161)) (node (node (lf 4228112407) (lf 3342703) (lf 4228112407) (lf 4228112407)) (lf 35738356244511) (lf 122610110881991) (lf 69826572574799)) (node (node (lf 56628540203047) (lf 109963242962996) (lf 56628540203047) (lf 56628540203047)) (lf 1630403) (lf 139103053766861) (lf 1711436585126035516))) (node (node (node (lf 46732801187861) (lf 3178789) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 139652607492186) (lf 3557187603) (lf 3557187603)) (lf 12175256455500821782594) (lf 55531981545509)) (node (node (lf 50031738740763) (lf 3342673) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559979) (lf 62128917192781) (lf 130857723322570)) (node (node (lf 35736342749209) (lf 3375485) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405487) (lf 14564384981) (lf 140203773485287)) (node (node (lf 58827831894059) (lf 119858981978166) (lf 58827831894059) (lf 58827831894059)) (lf 125907840311491) (lf 53332690034719) (lf 17114587327))) (node (node (node (lf 47830836387863) (lf 3391797) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447573) (lf 131957099724906) (lf 103916265447573) (lf 103916265447573)) (lf 6241755211) (lf 61029942616135)) (node (node (lf 981886983952621714) (lf 3490139) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570860085) (lf 1745043) (lf 62129722662957)) (node (node (lf 1008911880453079192) (lf 100065759117336) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 9371810785588751483038) (lf 1558297154291458074) (lf 62129722499121)) (node (node (lf 3020251173) (lf 128655343566906) (lf 3020251173) (lf 3020251173)) (lf 56630687948871) (lf 123710025195679) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x319e478852c909725644254c5d98ba25d262fc34718bd319616687b298bf096462782af18bd318e35c87b298c31bec5a68c2d0f6d231e4ac88c698bf25944468296912322bc4484c5d925a1a1a62dc6450df62c62628c96318a13166296868718af24b44794c058aa2301262acbfd0f9d314e357869a98a325843db4c4f86121eea4a3c949128d31361fd8b1589c210b2474c8e9162a09d2625c3410fa1312639c83fb188f2dd43e74c4581020acc5f7834717f20a5a621c0070016142a620c29715ba0a52417c82f005d30fe59e8630922724544894c3d8dda1eda572cae50da530ee37d8660987305a45f78c37986218c261ac2f30f7530ce17f87ba986323b44854c2f8e721f3a616cafd12bd30ae3c0896d92da30a64b78940984f01bc0694c2597021eea611cb810f9d30863188c1f8f763076590890c98371ecc16087f698330b0c0684c178e6230563268686982709641394c1181aa15fa607c40f0d6e15942284c0d8aca1eca605c559181305a4318427780ba09da603c557180b13843174c03868e2dec600c29517ff25cc446c95911192ff64b9892b92b224aa5fdc977102214425fcc8f5122a223a5fbc8ef12c625325fac7a507f60f445f9c52d159e14425f8cb730a252fbe3d480810a612fae5f5827497db0f442884beb91da21f25f4c7330f9d2f9e28480f897cb0fd42264be383921a82456c1c90d39204e40988ac97c31d0c3434bdf8bc61f3a3dfc5a70a262d3c3df4bdd84c20a5a5edc7bf15272a4c48f4bd9857a0a125ebc4e10f012f56270878897a70fec3454bd18e861a225e7c33b052d2f3637887b89113191c37983d30cc12126444896f10912f2e0298288979309843ce4acb85e60a123fec95d0ff91ffe3ff83cb159520b6416802e978f0fd42994aa787f613843c0894112de1e945534bc584b20a5a5e1c6d70da6120422f4bc180ba14525dfc2f5071d207e40f801e977b23bc2994bbb80ba144a58cc3d10cc12ac658c86608ff71fec5584bb987f614b25dbc9691022144a49ec05d04e91d3e017874f1066241c49e4bb583b607842bf857d01b603845d9c45d08b22ab25d8c3410fa9233e4ad88ce86630ee424983f0865f0cc4010832e975f065c1508288902b1eec4af881512da2a825d6c49d093219ca5d5c1c70d392ea63ae8ba7838e1a6a5d2c49f07d52e8e34e875d03992e862b2857114892e7e24f83f0973b26cc4d186ab13592e6e52386a514912e66528855f14812b062e08ac0972f103434c4b95843e009a464c94911912e4e3748672972307241544b8f8bb218c25c6c1b905292e2e1a88b42971308740134b87868e1f425c2c1b905512e0e3db8b81961e257a5bfc73916692df62f18b7b8f462de61a387d296ef178c5a18b75961214b2478c95911e12dce567852c91db25bc4764b7195921f3a5b7cafd12352db60ae80d0914700bc1ad88311276228a5b5c4e909492da61fd8686966f12b459b4b67862a0a1241ac909101300bc404883496cb0bfc16c4b63924e25bc461480d901a1462471c8e312c624325b0c79f0e961f3a5afc2bd0f652d7638e802696b72c3c48d4b5982b2090c1bf4b5796a21eea5aacb1915f52d4e1f3867296a32a4c4404b4f952623925a6c739169719143434b498c8a1a2a5a3c35d054d2d161b782ea9687178c3d087d29683103c34c4b3f8f9e2cf6587890a9677090c01b480d91ca18dc406890e95932b244b64b3990fe22a259bc4af0f9d21fe4b1887e966b2c3c3e8491d92c62472426c91510992cce3a1868e914f22244b788a6909f256c4274b3182b20e02597c7d309761f42428c95d10a12cb629684b90f9d2cae18f82ea96530fa40134b27857a0a9a592c2f90f752c8e39180269643258c4b0480b901625843dd4b1f8abe1eca58ecaa910f92c6e15c82a6910f204c4434811902223a258cc515124324844a488e6962f09dc4748b15922a2212589c8c51623258c4714b0f92de25b2586c5970f75219e4ab8866912b205444a48cb9022232a585c3ff0a5a12ec3434b0991e225644b948bf92ae22fa583c3ff0a592c161bb8375006d2c0e15e82a89603103c35b869c90df215449d886e95ff096c17f827295fb25bc4934afb87a2199257cc6450cc50c96192802695ef08940f14af5875611f422f83d7119e256c4594af38cee19d4250871f004d2bc633b867509420faa577c4cd15c52bb63b584cd006d2bae0f986e695d3191c37586d295cf191c37886d095cb257c498c96f12612b8e123803695c30b0c04e4adf86e60dc401b4add810a020c56c4adb931a01744e3492d929224b256cc1bd037e2a5e54b800495af014c2894ad586e6184c3f04ad38302056a407c80f12412b460408296959f2b244764acd8c1e183401b4acb8ffa0012564c81511c12b1e0d98678955700140d28aaa958b1424561c50700192b062df8026957f0c8c5524abd86460c840134abb8dc21b9c1108ab9892e009a55bc0ef15492ad63b38765006d20b64168821803e1ffc4104ab38e621a22558c7f900092abe23986e4955b0014555c01f0ff2256c40f4aa992de2222553c9270d0d2a9638c8717004d2a8e18a82ea95431e8c1a887d0953f1bec54ec3090f712a6e1e88a2295331e943434a97805e1ff44ae882c952b20b40174a93901a2592548c3b90dbd2a3e2818a8d8a0a0032545c11b004d) (q (ReplayFast.packedGroup 6 0x29d43d08a469b1719143258d8091770f5c45988bb0ff619442014845908a20ba6c4cbf51b0f22c44b84d7f8c96192432285110a260f4402c8d7e9b0b05ac6c1c80710b936062588d7f880635f600288c09af716946bcc3d30a2135de230880111a535d632288b09ae728d451985d9146135c64288a949adf35bc6b88a530bd629126b8c5dd0bc6290a6b7ca6b14a2176452f4d6d84c20a5269bccc51a6d35ae26084cb08a135a619d82f90719359e0f98ccc9acb137c26c882c9ac710fc22187949ac301c419382869abf020429a4d5d93ce1bc44f14d5b87d219e26acc241048a06726abc1c70d4135560f98d170dc1354e68b86de9aa300d426386e7120e07d26a7c9951322327c4c24d4d898213d26a5c55517dd3526265841c97a319343cf8bd09a8f29942cb8a589a8b34dc6628bf50f3e27926a1c34106a2275a662c7d317ea331269dcd3b1a832a0c3788a749a7f2fd44f48be913cd34f639886d09a772a0c69a8a749a73321c37886609a6f27bc5bd89d49a6b191c330495d92ba29fc3788a7097eb1e8c1a887d2969b133c3ba86198062187230ac61900661852599c157013925be0ab80a092c72674159897a92bb1bb437d8a6e92b7154c318495994c2165c52a4957931602044ef421b84aa086c10786e0929f001c4a7495598661edc37d89c892a71b7c483872c91ff066447f495192fa0b0c4dc494f80d225361448287129708740da49498ada24ee35b87b2923315b448ac6bd0f65241e36f82150dcd23fe10881b291f7229c1c648f98a961efa47ac54d17e923663528b4c914b1e7c599401f914a007a002c8a500092076452881c907f229441f402f920e00ba402c9071009209649d8824900f24ec40348039276200a46ac93b11a9195e4ab86569053255c414480192ae2002430c95710c121164ab88449077255c41d481b92ae206a468c95d11a121ae4ae886a9073257441c48a192b62282434c95b10d121964ad88649083256c420485792b2215a458c96312990ed64b183b4915f258c47d489792c6225a419c96f1065226e4b788f890f722bc44d4117922a045a43cc91511fd21ce48a88f4891f25242474237929208da3cec9550f3921664a9879c90af253c3ce483392961e72418c9510f39195e48c8656891f236424743b591620ed2135c87b04d520a643c826a846f21cc11b414590b2051208bc857022d00be419802e904b20c4017401f9052007a411c823003d201e412801e800b201c0024805900a0012401c80300092006400800498831e9c6204c618d4a3182615c7a1185534ce3d28532988b1ea46224c038f46300a5b7c64516dd2c2e3d28b0a99631e646584c5b8d52316a684c7a31a1132ce3d48cb29a631e845ef4b4d8f3e2d32599c64d1665332e3528cca86fb1ac41be4c99857e3262697c6bd18192d9e1638b6695ef07f457b4c85892632125e3c29b03722f1c34f47f98c8a193c328800503521fe44ad885e9a5b05a415a838e9a5704ac2ea8d29804a0cda693c4710dbd349621087809a4711c43b086de9a432fbc4c34d1f967a18d249bc949126d22064ac88809a3b17ac519493392c624ca68dc7130dbe124c3394d1982a60baa68bc70d0e1e009a68ac1eb05d120ae415802e9a27119436f4d11842a07da60ac3fb1829343e24986789a1b16b418887ba9a1708d411982949a130d64683c5e90fa534160cc82e8904f007c48388269a0717ac2964d018dda1ee267fc597146530ae2708c2b17bd33f659088ee99a7334c3c04cfb97d233e65c08c3c99ef191451b47fd8ffa001245bc957116d22d64ae88b499eb1bac51d4cf38092046c03c4cf189a60fd42284cef83360ba2676c72f19d70fd434c4ce992da1e0a673c5970f6d3396040898699c72c245f7496192c625843dc4ce184220ba266fc7a7037a19443444cdd89da190a66dc7430f9d33660f982e899af0f0c269844a98531e04493cc29124d33563c18cd38f7233465908942999f0f943394ccd85e20ba408e8aba902f00bc415881696bb1c4437047278e3e2d72392c725004a1c9a45dc95b1175332e322879f0e721a22664c26106a20b62663caa10fa233161a089d69987330c3d187a914a1330e4ee87a113d933064ea87a913e932fe53e87a1149132f60e482aa9977008c010872886fb103434e437b86fa00c41bd4cb992ca243c2d687bb021a18c265bc5f50fa532d66158aa0996702042aa853299631e6c62e87d0995f105c25f84cd0f2932b61b68aee995709040fb4ca98b92171c0134ca78bc218d4255852c994b008c012832c99470b0c0498ca501a210f46514ca5824205f40a582a69947151c15382a90fbe2d62650c15906fd327e27087310d521bb43c04c9d8a96144264dc289050a049c03a4c9986ce023c1534c9793fe0be450a4c9584c20cec14a494d929a1e72649c6130c2200da648c55717d9323e08e8026991b096c12c89d4991701744bd4c898b220f0423b4c878c8a191c53b4bf78f522f265e48bf717dd20ae4ad882a990b0ee423b4b6f8d0e2dbc3304c838f3a2fdc2964c81805e021c418893b108d31fe12d827298fb1444490866498b31e9462c4c7b8d4a0f442168b130a2131e612c8ad098ef1bc43db4c758d4a1982639c2810ced31c637d83d118df1edc636cb4f0a2123964ac88e498d7154c6044c699526198a48fc959123d) (ReplayFast.packedGroup 6 0x243c65c84db103d3af61808ebb8e061ee275cc8f111ca14c405285129d6f25cc4bb8e5591ca23c448985131caa14c275ac6ff0f053ace73f86e09d631ac45a9485d90ba26da757ce4b18653ab61fd842c9037206c4114eab9026245a753ce99085939860b381130c61394601d808890eb191453e485d90ea26aa0b6c85d02d92abe42a8871155e1b942358ea3033e09e402c80e510ae00a4365c1950d9538ee440827496db15d448a487596da21d44d285a7186625944af896911e22c3c4898e611ca22d0c71d4e938a0226a2730c34113421fcc4d98e610f9e301c3978739134626bc74786b7134e3a4c34c487596da21d47288dde9d4b2c844454e49835209e243acb6d06aa0d441a98341133a268416087f313663a9c4bd856f1c921ecc75286a3186625944b3895f1102251c58787cf0e7e1ce441589af10ea224c4a486af056e268c4d68aff09c21bec0d282510f113a9e1a089a10fe62db45b08ea69d5313844d14ea793660d044d08351133a0b047528c3312be25a458789130f9e37a439c89a3129226ba752c5971bbd3a8e33a86790d7a0faa750cb5118653a7e5a8827498bb15243d94b6189f213ec6b743f98e960fe462e8b609d3b165c74dcc33183a18ba74cc8ed118535de35787b296db26d45b689a51aee39862ee85e31c773a5c4d44de3856a39826bbc7ef13420bd41a087eb1366096c3e9897312e225dc4bc888d112e22bc489881305b20b5c73e81d512f638ec4d4859501c2037c42b8c070afa2ed40ca89a308aa0ecc4d887fd10861b9438889ad1aee19142a589af0112378c49d4e3b93420d043e98979102639f412d82f512e2225c16b82d912e615e471d8e978a02269a74ac0cf01a204840be4e3b91e2220417a825b0a9614b471f853110ae0ec409c81950ffa20044218853010e0abc71d4b6d9c922db26efc4fb13512db628689b50fde26841a087eb1366096c3e9897312e225dc4bc888111e2244c4098e7d12f615bc27d89a91bbe26741618e950032268c2708b6d1c8d377e12d82f50682225c16c80e101b60b5c1578c0318fe09d4116818d03fe377a74ac56f058624ec48a89af1aea26b2749c3f50a9614b2748c4e10e721e02747c6b7168124ee2ba893a9833024c2b48c1896db1544298863500f62db2746c89b12153a2e397869a9bbf018c41b88690ff6377c0f24e8986821f4a743c4bf09e53a1638586729d0719e4740c8ff0dc939fe47f86749cf3166473c4d838c6218bc099816b09be360a73ec3411cf70bd46964e7981b615fa73bc8af0b0539d60b5885d904a2172739c635090a18c2738c1cb0d4139be22a86de9cdb07141524e6b823601240394e698d622d02733c7110f91399624688209cc71c4433c4e6184b6380a72fc1d50dc1397618087b904020b5a6dcc2611b71396e1a08e569cb31f4c1a983550f761edc3178e170602121c4164e5785f205a41c74e55814a18c2729cb21186533fe2d38cfe9ca3165c2ee8c331c9f2e043e94e4d8272010407249018286178454a45b38b66201c4804e4b92d2244c31844db8b56136a724c5e31c8f13e44d34e4595261ee2721c03b0a61390626a86348d971b2c0f24e3f808214c271ec1350c6138ee12d82fd04ea01640724e3980b2144a71bc92d10612cb62f98b2c897312e42964e358be62dd45b04e178bce385a1e4c82b07922a52719c9cf0e72272a718c9cd0e66273a717c6b516810f2640f83c90ff938b64688a949c57192c32487fc9c53178c2984e278e862992712ca670e662992711cdf11bcd38861e186769c3f36bc2098af09c3b066c0fa4e1b86ca00da701c2f51c05386650d833b13d9342e474851287930f242884845852e342c42280889c2f2cdc3174e15921a301a709c3d10cd1384639c8a1290df039443781e49c1f28446f586b90e72285a706ca710e6629ba705ca150e66285a704c6471495381e1e885189c0b194c42b4e0380ba34b459c82749c030bd40b1838e9bff269c6fec08112f50bf612d82fd1bf7017c13a46d78da6120436b4df98d5a19d26fbc6fd09be1e026bbc59512e625c44bb88e510ae22bc48985110c92192c323857f0afa18bc1e980e1095235da6fac7550d3137ce47283c30a2937c62d485a5104137be1e888e50a212c5e02e8b171bcd37b660389949bd728443578a129bd313842ae862e9bcf15645dd4c8b9916144a6f2cc071345378e15682c3052e26726f0c6bf150d108e21184210c5d377e32988b089b7136c3174ddd8cee19cc10f81b29bb7024c1534dd994fe13845144dd788c23756467881e9ba71abc35c8dbb09c229e26d0c54b12e625dc47288f11b42215a6e8c8e30a21373e489862e9b9b1ce459f8c069b97200c4234dc9839a002c0cb8af09b8f30c46024dc59b8a28d42a68a229b8b152c2a88a1c9b872c243e74dc1902625e26dfc3fb18b136f635c86749b771abc35e8a269b730d4414b4db78c9a1d0c4588db592e21f3a6d9c4cd082d36c65f789e89b5f1abc34c4dad86aa0d4c4164dab84c2361a6d4c0e11559369e3fe8843010d36964d58da38bb226a26d0c9130a5a22ec3174d9f9b32269a6cec3d7000a22e245dc3b10956144c28880590842120c45d4d9b84b622c26ccc54b1355365e44d8931176a1b4a6cac52d0a62362c09c88b101c6364e12e880110a5364652087a11461363e3d08a429b1b))) (q (q (ReplayFast.packedGroup 6 0x379a7c8c07b06720a9a7c7c34b10593e362f587d29f1717642984f898b4e14427c3c571089d38a63d08e289f0b133c36f4f838eca18343f04137826a04dc3e94f81857e024c5a34f7f806202727bec79f1d953dee12181ce9eef2c84454423184623dda7bcc18f030a09ca7bbc22707193dd65fc85329ee709944584aad80762ab27b8c3c715592f1e3d4888d11e22f1a7b7c31f05153db62a78bee9ed716743dd4f698b3a144a3c3c4e10f0d3d9e18282731ecb080c1c64f638b4e30ca7b0c1f105e13d7e40d80109ebb08f43704f5b83e21b9a7acc24707013d5e0f8837105e1393e2ce85eb1c9e313a7aac30907193d4e0fb82ee868b1ea412c82af068a021414b4dfb860e37ea7a8c5f307ee14b25dfc2af06762efa7a7c3cb10013d36184805d0b4e09d44408965189d39062f08e4091d301742a788e91775381e2ad8e069e973a7c3dc4f498e662ba27a3c1cd0d410d663d18359052e05043e94f45807a038a7a1c30f1d753d062ee87d30afe0ce479fc0d505d53cf63228c829e7716bc3db4f39963a09d279bc3ab08bd38f62f28e3c9e6b0214298489d900e22741894f3380ba39fa798c31505d1380619c85d70fc1341e19f8e0086ab0d546834485890612142884f2f9e5e0e3c087810b0a253cbe08a81110a253cb639787d6988f17cc6234f2b8bb23012794c233041620b2793c1f10dc13c961a382948cb72c843db8b111162196c2884f2382a60bb2790c07b02ba032278fc6490c961fea78ec7ab0c853c6e1fd8a998c9a2a625f5c54f00ba2fac5f74f198f522b4278bc0d3019e3c560a4817c9e272ee46188c069e23152c787c1691776238c3184f0d8d6e105a785cc0518a22432784c3d307962ab2783c83312bd3c162a58bef159e379a781c64d18b13c060a883789d573aac1c74eff829a05f277ec5e31a6d2ee63d28bb895331cc454c4efb8e0e0c2c3e04ef98e2a1c4c0134ef785923bd603782869de71e942998c570d153bc65b1842e9ddf0efc25f841c9dd70ff41ff8a969dc70ca419580269dc322443ce4ed78a9e2f02692c54f00ba23a428a4c61876e1072555c2eb04260bc20c6c22d031a078a4a0c2eb05de08fc6884877923a250a32bc2bd16060a94023836d0139188e1b782e889c711f41ea44dd9dae1982210c64b04a3097442b422983462aaa102c64b04ba22c20a1c6fb0c8a1a943cf873904a21f443e78143045208143438b6f18c224a44958489123a2c844a28af90f721e0408a8209103e2cdc41542058e721e7c12887d104521f3c35286450df608144a28943123e2c8457c86610f6e1ee42448115041210821e7c2bd0549081639c879f04a21f3c25b82050fa208a40a186a50c8a1bec3c0882b1012236c46083cf0cc2203c4b387b7090a188c27143cf896e0ea424184010bc6138a128c7390d4a191437d897312e225d448f892b1642251c57c866119961edc3dc8783041206142448227022a2084413887710c6094454e81a6840b1ce43cf86a50c8a1bec10287cf12e625d448f89471a4a1982102c2050e721e7c35286450df625144a18941123e2c845878af90cc21edc3dc87d104120f3c08a82290843208432b42058e721e7c35286450df61e043c184dd0842198448d880f161e259c3e887b70f7208a432b8115040a2082114c7390d4a1bec11882291996249c3c14e7f85fe16746854ab38c221da43f04aaf829e026a32bc4b702862a522d9c29704620a621d8c64d156506563aa869a814f17ac523402f84b63b2c77082ff13663bbc05385490b660ec42b985630ae21f4c76a87d1165e25ec4d389a30bea17ac399805d005e195c438896512be220444a8279032a0b5a2d9c56b1349029e17f825b014e0ec43e98ed50fa22cbc39787330e7226c44d785b312ca257c440889505ae0b6409e802f152a21c40ca8aff04f20ab402c88571c5635dc4d645b385fe1ee437486fb135a1b842bdc6af1cfd0ec628682ff04b625cc4b888811642225c61987b91d7a0b5c16c859d0b5e16c437486fb0dda07544d48807104e26b455789b0815317ac4d340a785fe096c31089a5014e3bac4b88ed50fa22cbc39980a912ca257c440889505ae0b6409e8825005e20f4438819515fe09e401e810500c60ad47764195830e07fc0f240a98af6377a053c9a505fe096c3e9897312e222044788b21112e30cc3dc8ebd05ae0b6408487010df616cc40388271046038441e886310ae06540d4880115fe09e41d88ee309f2029c0548535134d3bbe1a08eed8fea2682623c73f07ee311a0c5c18b03512cd659a895e9dd70bfc12d8b21112e30cc3dc8ebd0af60b6438081090b65195e17f825b18661ee475e85b10b5e1bec37688071046208442a8a951daa25cc4b888f110ae225c16b82d903ba039472680010a660fec32b457b8be217bc17f825b18663af42bd85a10b460b64410887b152a25e476a4ee98df61e02773c95f113615f2772c87b12d53b8e07080db00c53b867658edf8fda26d276ec81110b124f63238856906b0ad449e45f7906a17da76dc7cf17d21ce453b4ed985a21f4276bc80f10613b561a987410fa12c8e3908b229da7191c4194ed18e661f42767c64d1161237e00f88de9d9b11ac2784ecb90ba266a764c55117713b1e35987b29d8b3af4761881f0b561c043db4ec38b5a0c0c3dd43d987b23b0645b88229d7f) (ReplayFast.packedGroup 6 0x26ec86dc2b30676395a86cc6ab07a2155c58a50d78d4e1a9451550d587a22692869c9cf1382272c62d89bea1a3434451c50cf8c8a433a63ac64518e943464e58a631f2626427e3c9cf1f8e272a867c687219b1a944d94cff99fe28d42ce8a52a19712f424884f29c6f38dc60b4f0f8ab23c3a7cbc05d056a3e5a864c2f10336073a863c54b19061e741ff83fd11223102424c54b0d4a0fec1e884e11d4e2ee2055c2af0a960964040805d02d23c6442480aa9e733ce478c50c5889e114424c83f0a1871ba436f895ca183055457750bf833e1dba85ec7a7133942ee1228036a1733d344c450b799fe1eda819c7a5135d404604780369ee71e647b9435b86120d6a807c6a7201d3ee635390109dfb0e1477e402f8f9600ba6dbc79f1b6d387e27c903295a30acc5684beb84b22faa69cc6af1c3d31e63618d3897c30ac463c476f8d4a3ee23b6c79f17c1173e3b680350edd172e2e580230b9d365671f8d949ee71e6c7b9435b86220d6a807c645201d21de3558876a16b1bec66a507d8d5641f2764c7a51d9139fe12d8e7e9dfb1e8477e4eb98a9e3ae2017c26d005d2c663988b18965b1e845964ad18f422b42799c25b1e65393e3d08e4e97d70ac45f54e1f9cd2387a84bc7a1212d3fe63238ff8a07f1e8481f4f258f463c9263cc7a918f13d3615a8f4c9c8315447204f518f423d427cfc54f1f3d36061d78d809b170ecc6c54d51899e35426afc7a91abd2f863268be09e371aa478d48a18c8e22827fbc7431fed3e363d08f8c9f331e847cc46cb8ebe1a82271c3ab09c5080610086ca9c3b08f470e4fb783323eda557c04d155d42ce63889d8a1631da401b4b97972e00da7d2c04d1f4942be51f8a891c52293a856c2c316d942ae1798053050d42a62d38c9ca14f001c0d78c9aa14b177431850a38612304e1578c12a143073434e509f877613e41f54fe58f3e178c1fd842d1fca230a84ecb3d1f5d426e2ee85970c5d42661e08474a12f178c5f4509586de0a92849cb091685424604982bb055101ce0038072a11f326c81680071ef539564b28e5512d1423617f8f4aa11701741588274a1130bfc3dc5087868e3f42808c645202142160cc81b4902f0c7c3e44011902e0042841c1f30dc12f7619d8bdca1030efc20e507f800e065c64d507d87a241ee2d3900c9fd3192c0c286628ea73fa43a950798016105a1f6c52509fa0fb283bcbfd0fad41d661287d0a0e7169c3db50718f5e0a9a837c56f1d8d41b63d085e30b4e3144296506b840e08341ca50698c8a1a22833c1b7033938a62a58e28a0cb1bc43238bcd0cc60bcc0cf8284a0c7065c0da50618dfe207a82fc97320bb23c4298505b8b2e2e0c82cc5dd16f5415e478897316f941562f58bb89a670fec69950538fa604fc2984c5198a223ba828c30d209f16c43dd504d8b5e0f34288504b85861eca7e1c24d1f854126381824f0f05411e02980c8a08b01ec59350438702066c178504180ba09ea81fc07f0bea14c225cc4bb09712cb64768b0f165940f60d7828aa0770f0c339503992e625c44728b210a2240de3db8b9387862e4a81ac2f90f7140ce2828075051540c625684bb0f012b461a38ad0a05f07d43734b198d52193458c438b87162f52816c289008e326a815c77b072140a6374877b0f920bcc1c6502781ee0bba812c6f10cc5408e184827491bf237c272502191ba1392806c6fb2019407e3768c6ea03b24b44ba8d30a0370bcc13d50199eee0e3a80bc169187d40562d38c3c91431aac4505013993e169c4a18b21187921de27083d10f0221dc33050118b4e403e1e8900d8cc2203c4b387b6a017361c7c6500999de0732803c3091e9509ae401826aa00b06e434e500381a6034402380a0a003114463084529fff0d747ff811b15453ffe15c82869ffb0be44ea4ffb863e0ba27fcc6eb0da13dee1548f7b054d3fde3cf87d09feb002403a4ff383e61b927f5c289050a049c7f54ff1850a3fbe18d831d004d3fb614482850cea19dc09384a11fd708840134fe9901224fa7f3c7b70f761c04181881e9fcb23b42964fe3859200527f0c577002a11327efc54f177536fe43c8976963315546df48a18dd62c6226dc4a30256009a26ac8af0afa15fc3e984b5027600f40828235104a20bc54a8855100238ac071826711610d6e17f830f06b6228440f410d89b618bc31884d5021a20b27eec7d1165e04dc1158a949fb71a6c7ed86988d6b1ad43aa8df50d363f6e20481c900193dce7b9826310013f6600f89390e113f5e034807101f53f562a5805f1f9a238c28948d588c2235442a4fd3809e2cca79ec2590f523cf27e8c259055e0a527e7c4df0b4a3eba7e6c1670b5218c27e5c2a50552055404e4eef88a63bbc2274fc9809601da7e3c73113993f16144804b19353f0e127882c87530ea42964e2380ba05a418280af1c46206640c80129f8304ac08f82ec9f7f12841f64fbd8bd61f3a7ddc49308e93ee637d8af89f6f08440fa4fb5823e03ea7d9c1b505153ec62fa834b0fad3ebe2f1862e9f5b0c243e0422987a60f2c1144fab8a6612dc2984fa9810202aa750cea115fd3e9e3b18f269f4b053c04e4fa38bd62fa2182c305034a09ea7d0c5d90a593e7e03f85ed0a613e7604c82aa9ebb073c1228f5c9f37134c2264b8580f62e127ccc5eb0a613e5e0b480aa9f2b1cbc3704f938b4e)) (q (ReplayFast.packedGroup 6 0x293c5408a7314d21bac3308b5b212d47ae90385d706721ed48ff91e924064814661819f23d5481e6438a6f0c9a29b28f5c95d23d647dc3e98973123e19a44d65205806a00cc901838112de2d9c1658079019d480e1ae87f6a40329ac520854b14a147fe4ae833923f247f68f591f70fa625cc8fdc91f0cc226b28fbd1f714a147e68fa91e6a3ef29ac8548a40a3eb1e9465f51f39fe6173c26851dd8a0219bc8eb800b07d647742498ff30b22173c1728693033947c65ad8660a3df178c53051ed8b4e29828f5c8e111ce2c3c40787d31a75475e01a800b06de18348eb86bd0cde1abc0e984fb033a0fac17284930b21475e27d800b0c1a0cc43ee91d6a3d347a48f589870aa628d28f5c54b0a9e26328f4ca45146215644c451e7948a28c45268a4b23cb169c80f51e3a3c61ea43d38a48a3c727743d289e4a3c3164417087c8a3bf27644f489e713ca327c4f051dd8cde002c1f584930932164426882e508361a540ce51db953a1edc50491d98b4e283a8ebc4fb07e20fbc24c843709a147561918026a3a712641f551d189461b7a8e7c6e10e1a345c88ccfef223147360aa814f05e1472e1218380a393053c02680a0a2231e8c88851c794f6167452b43358046009419a434f8032034a1a6c34d069e2a5271bc64d1c6d37863748a7506620fc436f8499150611443758de0a38b009c1928682a3871d7c3f051c18b3a407a8dfc94711921e045c9842c9ebf059c0b48f5e9b53036c6d451bd848607328ddc331089946e61e88c6ca24f054c1788d19042607da2a2c1cb0556449c2a28d56a36f0bfc84491b59dca0b628d9c5951bcd46c61bb8036a35f378c4c850078f321bb480351ad80ba3d2a73fc05d13de39fc50c51a581323d52893cf9d224e3d548d2800c9f3b0ddc7ce51ab86120e3a8d4c36b06da00da8d3d0bb0d39469620986a0a3470d741754ae3899e05645714e1b86ce386a8d0c7630ec200da8cfc8611045467665e8a8ea207440c174519b85f2395c4548b21161946663b287e0a32f008c09084f10c85465664d8075232700840da5191897e105a87bc1af05113f760e5837505493d563b490f69ccb00640684b3f83623fac33c41ff8816151a0e1c36f0fc106160c2822d03fe070a556cb3f0c6521963d08c8284ab08e412a42bf857e2d1a341c06b050d0c9e2ce8580864b0c9c1924231861208c41398f670387070c43281a8840f0d1c3d186830c9e2ab2087c309115625944b98f55071e2a7462782071fba043c732518f911a215c3278c40a31b1b9c4838e1ca31714240064b39871a2ce413951898586005268ac3211a29461e2ca83d11ba243c2556c309055e09643e8897312e225e4440888d1642204c14a8297189e2a747b382751ef2044c2468aaca30b084c0fc518386ea448a62ac74318aa2f428c0c0e11c5545fe38986af1b5e1a6c894819b0dcd36ce34d8db30d390b4e4b989711266215c16986d283df07bc01b517d83560ca4145517b8d421a6c35884169ab745ec194832b1ab545ee14591770a422c8c3e4517985de054407d517780e20a2a8bac319062e009a8b9c6b1172d45c633c83e90a3e2af43e4516f86462c8a22cc4591059356e0138b231ab545b657586e1157e088424b872ca2d7191c5e686f115c945a63b487e109961a827b2c35d054908261048f64a2cf03ec01381510642079c1744b1587a22c528b2c20d11393ed617782e902a23ed28b1c2e905d607ac0778026a2c317645dc515f82463bd2812c6472049457610f828aa2b732a43955159950e0d1c50b51578a0a026a8aac21d22a704ac19951519cb6453e7bb9034a29b169c63b514b82c6179472551018d6e44028a4caa50dc1451e191832105c2009c560846b0b214306154869d21821a6a8a2ccd10f0134660ac8d18a2870d1c1a88a1916ce280a8a0c24503993a9e7538532a27f170c2e28026a27b1e7c89dc7d717fa41a283bc79f0e7241dc6655139868e1f5a89bc28b03e606d289ac6e50dbe09040fa4eb5849e3ad2899c23f03e944c615e8286a25f24b44ba87391a6144b62f18c48a2570fec2aa87a51e36315e62b8534a25313141de8474a24f025c155512580120272891c76b0fc1437e0a790dea2431bb44e6511f8d5a1a6a88ec59d0f6d446e358869aa23303bc17751178e862732432c86510bd4456185824f07193d162c0857d027a3d12889c1c7006d237e2d385e311ea152c3cf897312e225dc47288f11642244c28885130a5a1edc3dd8faf07a604441ff870711bd44461a882610539443e2a68c708117022c006510d8f6e1e8c611510b8f6e2e045bd51098286273a883c60f006d441675c86309fc315d47f0510383aa1b4a880c449089a15d400a50ff98962e0481a50fd83961a6a435c8b112e21f6208bcc2318ed015e2d38c7712ce24dc5748ae712be226c4a38965123e25a43788647201a222433187810f060f2c0c381ff09b208946b28a9510d623443fe8af708be038402b8e79060618a408b50fba06a43e65c08e888e9f2c3c44d87d30f9e15f411a84b50e9d43de3b58036a1eb0f441fd86a716dd43ce4dd8261137143c62a585d90c5d43be4118861034d2f3e1578bcea1db284c5078a171422282432290eb8b4e1bec874cf070f6d439e157899ca1cb05541bc50e380421752870ca010df627ea86fc04d01f143764de89b912fa) (ReplayFast.packedGroup 6 0x4a2694189b6a50f1eec2d38a3b1a0228f2942ca83151229045178a8714fa404c5355283933600bc4cf51b784b646da940c2c107320a1293fc4f709a149f69398a409c6338c44e9527b89260ee41f5522993fa1ce4500521fa43e0ae424982892452164293cca03151200bc4e852778a9a268a93ac9f5005e270a939ca2f0a9a2942938ca83145e2a1c5288a7d07f619343988c58a4df2a0c3768a86a25728ec51889db143a28e44c3912b147949b650b9013141d49ae5058a0714263c6c50b526984b60bd416c5267939e272c4df89c7139a404c4e052659d962812931ca890f3e29ea930c03506f1497e1dc800ca4bb1e844d3525b85fe267a88bd11713952dbe1fd8b6ea4b30ae44a65257808e0032034c069001949561db8416a4a72a043a18a7aa4a3155c522524f95062a1c2208a5114fa28bc48d8afd1e352d6e5398a810c8e2d6a926ca7514822a0c5178a89150e29ac323907c810b02145625229809248a2925c04d013a48a40695249a40e2d6c77f81432279491e4ae87b8a48b1e7c4d74d3b94ea29045178a8914fa35047dc8a6a888334ec54443f3888212641f95243804600941994437886e0edc1f751e194220c244e4408589f60212895c08122551aee29f84168ccb25748f08a7286cb1e8c4ce4085810a002c1b286650cde2b7c91b803701ea05642c88c8508d607cc1f586e10d621aec3ba5237848648960f6819c8ccb0d94042800b06720f0c35183f106620fbc0128ff3086e19940ac8037167607b41b8836b0d6e1afc912881720cd48962eb923f240e26dc4d687d312e6247c330895d23c32a043758a848ccb3fcc19c86a323c2164407a82e5006e2cec1238371033a355c0cf86bf136e481c4d68665246e246c540922514f548de332891b161e26bc0a18ff714fd0d9604292370d7a0d9291dc7d30fa23bfc39c913ca467091c11f86e086cb021491b843700160f0c1f88331246a008c919819f000e1a8c01b80f9048e164436f85d7247614046ab91f50c3a1afc3fa837b0fda481c19c8365136e1f4c4b98971123e2c8433289fb14de29cc5088a7105f23402920c6651236203c58789671db62a245208a83229a29aa91fc9b7247b1e7c3d189e4a477001c07c87df0b2148e6130899ca46f002c1f783eb0cde124c919d233246b05640a88590a46700dc59d823f033948c69178ecb140548be7658a05245b27ec4fe8143140148ae0d58026a453046c07c52279396270c4e389d3139e44bc8fe5225961e3fda5e9d1f514a229f45e98a2ea44747d490ececb133d021627d808496cb096c5b2521b9e36249e4938c9ea3fb272c4e189cd1e3626fa042c00b23fa19bc04284631d45374e06780d1024201e258cc64d0d11181e53189fd1426272c73d8990872f280450b89cf14ce378c4ca43839476193451c4335947a273c5e08994810b47f43378085006a00cc00580070786486c1c1837f243a3a8c1608023004a03e42c885d70c0e17ec26786df03f206740dc82a30fde47d401186bd00321ae400383390d4647bc9078335050a01e41cb80cf019215240ae92110fa625dc4898ecb1ba627c462489f4872f47d476589f113ea27f44ff8b1913010cd68f78339066a0e5c87b854900a647d490792110fa625cc4728515244328ec62a8a38a4234844528521f864a0ae4142521d8cde00d40058d230d6207241f5819d004a07e21cbc335072e0344853521ba3fa19bc04280330016001c90c80f900463a8a8fec085006a00cc005800706720f0c35183f106620fbc01180f924320dfc35f86b70b22175c30385fb099e47d436f92070fde2d6c4ae91fca3db47b451b52198c1a1642042c4fb0109485e5378a4714da28941fd876ca3eb47d48ff8a50a42b0b1477a520994de1d0c5364085810a002c35f86b907dd021627d8084a3df28b490a8a84a3bb2a2452785e314d1475e8f78a46a27b298c2f18a489dff2a1c52685e314cd02168eb800b000e0ce41e186a3227a1af433786af07d6477400c8023004a124c2eb86070bf63fcc04287ef102e1f2477f807905be1eac3d680d3033a47a40dc91f9135e47ac8ff87390fae25cc4958bd10d1a28a4902c3fb149547ae9048a50810b175c35e80190d5e00d400386a323d648142a487b123f2021451692159512293c5408a6914f6484e8978f1aa3f33c0c52640858d7a006435784a7000e0ce435191e723f2484c0ce82df050a01e478192110fa625cc4ba897711e224ac4a389130a6214b403d82a90192477c0ae80850106374c1fd83fd15b22f445144dd38d5e298c6e986349e072a1c53c8a7f24161d0c78152138d5e1af419c86a30372483c90887d312e625dc47889130a5a484c1fd8c551451484e3578a63147236ec2d38c04a42329ac5178a4114fa169c789520f950e29e462a8a7ea3d7001c03a91eb0516483c5168a85149e2a0453d8b19132d483e8f4833923ce47e490487d312e62394478920f0a59353e6a78992a41f4344906c3fb1345482e53c83fb145548265178a87150629f458c8998a3d70b7c0ce81d306ba0a7c8478336a27b475c005800706720f0c35183f106620fbc011802509323fcc2218445086e1adc8f985d70c0e17ec90391eb16b6205c3e481b705be06740dc89b7227a47fc9048a6f18aa29b2904d077135d47fe3cf8cbea27b29e453f8a710e8644f25adca851512)))) (q (q (ReplayFast.packedGroup 6 0x1adc35f844508860fc45cf8c7d010a1a8c90283c3004a0cc43fb8441058e41ec90f8285033e06d40cc85010dca2d6c91692070cca48fc4d6924909ba490413089e8a43f0bcc90f8665136a4b643dc896512be247c58792eb1542267a90fc2c726261b9428085091f6e4dfc64d507b94ea2a2453e8a87148229ac322907a88830b1c19883c3164e0f3c9a081b920c6487c9ac82850bae2d348fa82f30dbe2d6c907924712ca257c48f8b0f1db61102902d05f07de1adc35f844307e631f404287f5173e0cc41f880250046490c12b9251036a06640cb80070dca4c5c98385cf0bf6092401b505f89f6417c35e86af0d7219bc63e808507861a8c7518ba524f6008c01287ef240a1f243d687ed065a14041448dc523ea014c9c289b7133e4b646638973135e4e26463892b135610b49c3c76d13460fec4d35385a3ea2c9c1e790df037216442eb927125b248843e7897311ca14529c1cb2126b94e06017899aa6fb48fc944537b805e26da82fc4fb0d7a1abc35c866f18fa02147518ba5240a008c35e8ba50cde4df49bd86bd24f6006435786b90cde1a8c163925105121404284807520be1eac9bfc2c70742400c9a080d0a0bf47d41e18b27193201ec90f87f50bae4a148f78dc523f2479c82f8edaa6fb008c921925126f71ae435793738a024d9e8fa9288a53b4bc499a82c31fa54946284936498fb1f8c63e86af0d6e13ec1f74c7d89f631f28fdca130676279263ec3c30d4649441f883ef06621afc28087e90fce4dcc63e91fb146e28fc51c929d147947ee4d589b526c225944728c9d148e292494e8a4c98fb4dcc3f380250a124d9c0cf81b503321b9490389ab23f629cc5278a3f0a9631f29bbc5a7136949463f486a307861f9c35c86bd0cde3a8c280850926ce4dcc9284b139b8a27c450189f913fa27cc5008b1313e949469bb8dc59b8a287c9288a30a6ef4ddc9bcc51113494dde47388e5119225949b08c4ca6eb4c5451c53738fce4dba9b8d323149d4dbe4da89a526db169c4d5536b950a169c5335315a62a29ea9b4c2c3054d4d9e01193650fd2490a9b2c28b050a0b2403a50f9a1f22c92295c52b0a214d8e5928b8118954d863dd929f1376313c4f74c4d94f6293c5428a69189a28b29afd29f265e26ea9aec7bb0f6e325c3768a01164a285a9adce891c221f3a972ca6313f24b9450753599bb6423a9abc2a501660aaa9aac9f10682281a9a9ca8114ca3e2451d52e38fa64b8c3a19348a5f334fc97c89fea6a3142499a4c2b985627e29a7ca01005e273a026c04d0019448689089cea69b44f461d4e199c3228129a5ca0313f2169c4f9534993fa0d04509534182ae4d029a3c34713dd4d165028a89143649bc81a53439a6227e29a0c14f0b214cfe98887cea5f32fa450052bda5f2312c95e89f8a67b0bfc55089b89f0b11c47c2528d8bc627d2708ce11142d481693d83eb251a1b7c37293130046001c07c80330ee910b653b8a291bb24814216533b94c62da4511533994922fbc4c8533794962fbc4c95335806e4cac00652ff8fc24bfc2c8422f946a271c5e0898c83cb0b7416c822f03c92c4e27083fb1f122c4c216533393ea4c8c619533193823e244e3532f861227ba756c9d913c227742708eaca65b27645dc89e49d5b276475689e4a65707141555329947228c451a8ec914394c9e53283b114c54c966ac8ac4a64729142d38a30a643285c19d89e8a6334c644ed531f806e355c006531d837e4c6e0418eeaa6330cec50453178bfe4c1a98ac5a714c503e607c81ef099e1642980ca37260228fa989c6df04821b92988cc3b0e7227a45fa8a00987727f45fa89e490eb29d443a8c3aa61f28fc4e88bc1132d4c360188774a617280461989ce81e703cc00653098df64222983c5910c86051c07c530593c6050c4f453038286285a980ca3d028628e297fc4c919094bf64f7834713a94bee0f786e083d307a437252f99436282c5ef8a0ea5ef293c53d8bb9145943ce64690f2a5eb0aac15282bb1fa54bce5258a6525c62d0a978c2a5001a071401b52ef86a2276a976ca7515062a242208a9318ed4bae4f189e71aba34d2974c9fb06822842973ca0306822862972c74318954b8e4ff834114294b862de8b9ea5bf001c0da52dda5361eec63b8c96a5b7280c5348a1913a239ec4cb50dda1ba271a96cd2d90e721ccc53b52d994f21d0c53f52d7980e281a96ac2c7050d4b4e2fd84d0a5a330f44d952cf89f60fc2966c6ed142d3d4e1b58f52a59707ac3724c3b94ea2a1c61d8a889c13382452352c9949e27444f58be1132d4b1e91981eb258b1b8437284710ee94b0e0aa8036a583279c37689e8a57f49d452852bd9a6227d2950d29f25414aee59e8c06a57316ec01352b7943e29145258a4920262932042c50701094ad64f98a41005e2702959cc332563273c61e89cca55f0a2c14282bb00e94ab6094812b0515021627d8084a55727d40408980a3fb47f44e75297950228b45278a7b1e362a12042d2970cde021424f8ea2a553067400652a785760a22952c5e322194a8e27f800ca54330cc77282d6a53f0bfc17c89bca53b1914806529b93f62c94508529789f64a5a94cc1ab001947ee33287b723f6259294bc0850a0e2e7a94acfef05154a4e4d992918df626b2947c6bf0d6e1dd2946d27b07d6009489a528b97fa3fda7bccf790461) (q (ReplayFast.packedGroup 6 0x28fc539924114d14d6651e8a4d13d22fac4ca5331923e24ac3309216a64f47d45ad52ff8cca25cc4b8891f164249245398a7114de27249108a10a5f31bb44d852639406498c76552eba5c6287c2ad8988a5c715342a78984a5c3169c5925271a5c61f3a936c6eb2483191c3998876a44f1f4c8fc8be922b1483e5088b7b13c547e650a8b7b13cd47ce4e78a67149a28f492f89e91e0a26528a1d27d24e13f965238a7114ea485c8978a6099d329dc5418a291496299453f92d9225e2da2626c21d036d2d8e17186e496b74b643e7493193ce0d1c50a444381ea0bc2216cbe90e6633a21f9c4cb099e1a8219ad1131db503e60f3819c810b03e427d850916c60cc46f08b6309f60fc4012842d07de06dc35f84450886008c19892a90a1214041e186a3126202143f787ad0fda462c1f993411ba60cd21f9c07902fa034c19ac9b7136226b496c89af23d247d490383f3037226ac0ce924103aa1f3c4b9897111ca24cc19a443784b226721f9d1e918aa1a249208929162208ba042c6a30786140427d8b6307de1afc4988c4d16b61424954800d0cca10b48fa83f1004a06dc0118079088a110c21b833107e603e404287ad0fee3f9407a82eb0b220bcc2eb89b70f72437e96c8c229fcb14048fa92070a1213ec97082f307421ee40698965013a47a448f88e510ae0a9c975825926613136498850916c613ec95483ef0d7e00341f88025085a06dc011843706620fcc07c8085185a3134970493189f62d8c1f786bf088a110c1f8802500464aa407c842d010a0f0c90787e30fce481c27d850900f2140435186650f5a1fa419b89ad02fa0ba4175866101a607542c6891b124647a43f0893110221cbc9a9833595d20cd25b1c4fb0a1203e435e927b1bc213ec3378ea30932008c28092a90d7a106c93d86b90a1203e4216808507861a8c5b187ef0fc61eac3d687ed1b8a462c86f8a2914ee292c5418a651bb23f9286fd2271b8a47d403c90df01ea16442eb89b723f226bc5f4938912e5437e6e291f502fa0d3c04e82a7136e4b644d7864d271225cc7fb87cf22b2175c8f98edb03720ec4497892d11963ab412c883096c713ec3378ea309320094011850125521af420d927b0d7203e4216808507861a8c8c58b630b9e14048fa84fb24da371494291ef23ce4b648a1912d21be4be407a82eb0b220bc417985d703aa2b948fc512d945229fc8968a64a5f34b8417984fb0a0237148f79143250a4b6486f92f90bae16348fc82f103aa2b9297cd1f523e63b6c9c481b912ca31546808efea5c30bac677858d23e63b6a936cc2d25a63b6c6778c4d8fea0cda5b1c4fb0d7a1ae428083c30d461f9c6e287e9066e0ba417581d50b1a1f843978b631362499c35c90df24da26cc572c6ed15ca34025b1cc4d16c64a5a936c6bd0d7219641848deb140e49b450450df8706193453c90df14f54b3e6ac8770a5531abc35b83eea2b345644f4529d94260d1c4f251e7a3ce293a92fd36b147948965098a7924430c24680510783e60bc2670cfef19c24a52216c4fb085a2e7c35e8ba488831ec42b98c9a818b0a2c0628284885b03e404284410a12205c1e186a3085a0fc41f783f3086e008c01286bf0d6e441c0068ff3244a0bcc9038665135a19844078967244226d2912c2e903324d92910cbcd0f8248664d585a71475483e07a860f25fd441e28488170fce1404616800d23ea3fcc90385cf25a600dc0f682e905e60c544db825725b226bc12481b90d1226d44948b21248d417e2c682f0985b03d42ff8590885b03e404284410a12205c1e186a30cb219bc35c86af0d7a3a8c011849926ca0bcc616842d1bc214046e291ef23ce47bc94292d9135634c45c09286885b205c1e1850120be2b14883819d085a483a883c2e303da4bfc90c9106a41f074c0cd8d5905e216343f0442d9b8a483c59382bd079e01ec14481b900a610b2907d20f14f61e94527520fa3ce1e948a1ca79147229dc86fd315203d10b66e2842d14f62a145278a2d21be29a2216cdc523ce10b451c8a35147a287486fc4e107f63a9a216c51511c2239c57e88ed119214cc90593270b4e407c216505f8a123782616c509102e3784280841b0fce173c96982f316ce142482f85ff253a30b40dc8edb1589417e5b382f30fce140420d85cf25a614242c880f505c61eb49788c2d03724aa2616c6a3136e4b648fa89b1185a417c3e8915922860d1c6808deb12ca24ac1d8505f92e625c44958b21252e2f446808a78985b27944f489eb076230b46804edba44a00da6f0cff3001931f636f93130ee9110624983311fde19bc17482eb252a03dc54581e724bd03e682f844125c21f243f780f9194a4b3a07cc4fb0882417c97087c906563b8c24983290fda1fac3d687ab18fa021435183ef086e111435b8de10d6e26dc91f850101f2481c98392f912e6215c91c899e9bc32c9c1e7807b21be06e4831859126b20a242eb8b4d23ea014c8c69207241e378496c92211db625cc478892b0d124c9c9c5ce29149137861f783c314ea29049008de115614e16661921ca6ff0bcc3dc5373a6820272983d2411355492669a89b0a483178c4d3522da47e487230cc0350c31487e0a189fa888313ec220520583960a9283dc351133903e698986df226a1b94284928f006603e2220c44120be0fbc35b86bf18fa4dca220d05f07de) (ReplayFast.packedGroup 6 0x26745c589a6a94b2c44458826113b64e245f653439c364bc263cc9af136a1fc43f984fb18f14af69798743257934ee3cf89f516d224b44ba934297a34ef4494897117a23fdc0dc8339079d31e635c87e50d7e34ec3cf94a50d4651344af8b0f295631e451493551fed31e663c8c9728ba2992a55ca6f25d23fda63cc3d10de231e4407896720e626aaa54c5e311e9044e58881130a21529e4b287b8a94b28fc50489f3147628dc520949f0de243fa779cef303720a92977d2ef13e5044e0898514a947445c4e954a194521d0c5175209a41229d2a4fca3b0e8629022dac92b0b69527657389ac8b6b2da44d14113822616d2a4dc03b05f21eec4b288e512be096c7ef805f1066194440087fd10a6208c42180e50e0646d404341e99582161438c81e8a9330cec6f154978a2608a602f8228a3a316148e88952a92b169c87451b584c20be481a833b236942d6126873d2169524e39181ad0cf1507e53c8a7f283e273a7cbc9a51356266c4d08f9712f552464fc89f3137627bc7cb8980a91f132423b432d96461f2433c821d065952365258f191325522e5328169132549860199260991f0874647548986763c62437c38d071e0894098886ea90f27844ed89b91bce25faa42c9c90c8a272aa41c03300621dc2a40c965288551fe77c86d90b7651fa693c7651a4d51fe0758590a83f1934a0f547d8c9e19443fe8eeb120214b2a3dd25f27924dc49ba8f1b243151e60d7800c9a7b193469e54779df25182a3ac47112a551ce1ff947187fa2b72a37cabb04260ccaa36c14b02aa0342a35d29b28d31edc3dd90e10df60be450b546794f229b49ba86fb0f6d5166a2c89e8a3a311ac8e854658046128c5f35463947e293c7ef89d0a8c348cca2fc6e11f6e19e2a2ec5a70f76516e4b288e51921397e17c8b21112e40d416b86e91cbd516613088b0a8af28c4522914d149d5156a2a8a2485231a2c1488832a433486454054499422298452389e32892263aa25d44b149551565368bb9148d514ea0f89bea8a327f44fa8bb913e1513e51c8a3127462872a26d2dd269647b490c86f1206a28248a68a0ea8972854532899313ce51260b48fa8a88f0dc4a22cd670019510e94f87b8a88307ac370540b945a4f24a0554398c6250e2a1fca4f26e2282c59289f4a87b502c516543b948a293c4fa8e57141550e65078b2513f1089e49689470e7a41a41138782a86f360c298422980b208a26becd7d080150d63228af90452198240ec81d117150ce86584f309861b7aa18c1eb204d4b966cd8db4a51b4a3497249038286299a2dac01f120616d2a17c1f3033950b60908123050d50ae4c08983164a265aa14ca3d028628faa13ca4d0286293aa12c70d2811508e0da8199280d0ed61fe83b4a84308fc175541f84b620caa0ec085094923a612d88e897cf2f9c2c8541b9162222c14a418d90d20632a0cc9f904b6271aa0bca1f0bc6288aa0ac9bb1d1226f2a09d17522c550462d587050f6d503e9dd80370eb24beaa06c9fd164a284aa05c9f1164a281aa04c46b1fe5501e88c846b0dc9446688c8026a80b161496548dd9f9a18bc41084ab09cb237427254039fe6336423591749f1f0d247c754018e960ffc34344e5952a13940b18632a7ff3fbc8b151d589561a1a46dc6310c5e04dc41588db09ca0f4c24386609a2b458c68a91d4a7fb3b8c3e453fb91b613929fcc70706161ee29fbca0f0bc6140450553f5864a0d747ff82e903d6009a9f9c5b70949413e23584a486230c448275085842242127c7d0511f1d4fc61e987050cc13cde2598f369bab375479b53ef8bc626aa9dec91d164241920bdc147023205ea169c97105a64ef29f6ca7917a229fa9f5d3eb03622b0473353eb843a1c440d78ee308d644d29f4cac10f914f9e53f8a651bb21e029f2c0330bfe32229f1c93712e94f869388c4b25ca178c50553df8b6216bc40f46d7964224cc36b8d00a7bb023400653db8cda1c4c7f553d98c9e1a1a818d031096e2514495876ca58b3d749eb81c525893e5644c897305ae1f440ea8f94a7af066c7ae53d585fe096c16b4dad83b6207a36bc30106060b4436b8daca7a719ac04253d1a2ea468a9e7c5910dba0bba9e6c7d30f9e456439c929ca79724b41d853c9a78e28b267eccfd189d4f1e50e85a714454f1612c899aa743087496393a11ccd4f0e40b81b115810d661ac8844a7833fcc0f9819d08e21b841228774a77f2e0c3e853bd96423402162c2c523893f067e085d49e4f1d6479352b98b6e4ae29ddc4710eae1b7a236c46d006d438e01290e2a7730bac177823f03ed4ede10e8336a76b0b1c4a653ab8c8e26b29ccc965123e4e623c3ca2f14d61e1c5434085810a127c27d93ab0a0e0fc29d9c5e314614ec66a18e18818b3b8c06253af8b0e2aaa9d6ca3509c228729d5c66f09f6021424f85071d454ea67f79364a59b1eec3db92b1274e0c2496653a7939a313c50a4b1996321a341fd8a28a74b220485153a38c8a2da29d0d2cb0b122aaa9cfc5e31495315e3d28c56a73b1bac4d84c57982a0fec62b539b93e227e44f98f1313f94e6692489aca72f079c17840858a0e02129cac2c326e54e4e9438a6526ba340492f5391a462498c3cf89fd05fe272a920c66524822a12998d20726614e3e3d08ecaa71b133c3b9526ba4d628529c4c9e10b4e276a920ca81145a))) (q (q (ReplayFast.packedGroup 6 0x1fac40a87ef0d46267c82e89b7240e1a8c625897311e224ac34481b9160601ec4d289ab27ef38a44d353e19476292c7148a64a0bb47d450d8a0b1412283c50a93f727c2152c1d8897300f64172a7ac1790fde53cc3f586a314022a1c51e8a170f3e4b64625897311e224ac9f681b91606140403d8a4d1c521fb453354f382f21fac28087ef0f5a26cca5f94f1933e47d4a71c9a1136e26b44ce8739189619146d554bf8fde1fac2848507297e003438b8aa50f8a3fac143819700d63f2a0bcc179135d411653d8a3928ce25944af88f1161e32fe5318a7d197e292491d8e291db30ce48224927939e271c4df91fd124e27320bcc4fb29e21f9c0bc48fb91f63f420bcc9b50a0205e43c7c7a5134d05e64cf878f02f23b6435e94f10a021fa44cd89b31b8a15e412d89a51346269c4d589a107f6169c7b18f1312ca179447288f110ae144c82694e2a9e305e43c7899f136e1e7c9c054ef93763df44e954eda3ea37149328ecb29be4afc4fc934b0bc64e6a76cced902f21e3c3f4850129cd43d63d290f4a9d70dd473654e7936a26b44d994e7133d53a64b28faca9cf1beca218965134e1e94a72c64510ae096c4cd54e38a66193ca4d54e187a228aaa6acae913615306a6089aca8c35184a6a54dfa69e2a1a927d24f14e9044e5428a73145a293c08994dd950a1ce454454db94e21ce453a530d80664c32869d0d31391518ea318996a9b3128c39654d78e7226daa6ac9b7269e26d40a189aca8c31e7c4db417989f605e22dac5b5134d3fdea4187e09db31e3c4db89ad298626d240ad2d90e622a0a0bcc9b502f220547fb85010fce1af43c787e90f5a3b6290dca3b243628727fbc1790fce05e43c788151fee1cbc9e989b30d7a1a8c4d289ab28c2268a7fbc7ad1fed518627085a7228a4a1637494ca9fef4f4c3f093db28c13b6600c89b31db2292c3d28ff69db3268c76c921b946a486c5184ff79b8a28a451d8a4b142a325c90c8a6507f64a1c6ec896512d2239447889130a2614cc31b805300f60574064948a82f314040bc4ef1998e267a76cd013135534ee778868682f326d40bc88150d7a1e3c4db89a323ea267c96c89b325f2269c76c89b0985747d49428dc518564b64781864d0dda4f1c69d89ab1db2404c5184ed98c9a3c6c494892d164224cc4ba8d011db21b4a36bd1f5250a371496c8c2b1e061bb41d8807b0dae288c50e8a1f1a62315e5c090728daf193496c86d71a750ec65818b2703720ce494583b08daf1bb496c8dc50dae30f48a2896509c223c46998a448daf193496c8dc526e251ec62b8929125a17cc36b89751fed3c0e8fa912d149530ae6e28a4d1dfe3c0a0bcc501136a1e3c40a8c2b136e533491f93d329963be44d9871525721ba44cf87390d7a534c35190ff29aa32d42698f1d02f22682a6ac9d7158a0b1c85354d3859215cc0358177069d30ae40a878f136e1af4a6694cf0e7237149e986a329961ba49e394d3185627d2a69c6e90e72533491f90ff29a54f1ea0b93c7221a2762a69d4cd27b60b1c5058d43295e283aa68c1af1589533e6e28a01149a28ac4f48a6706a252baa66d3d3057a4f6ca65c5090a0e51e433c48158a022052a64d2571299531e5208b6f87a228ba40ac8151369044e3d283d10a9a4e8c5b789290dfe1bf4089524f948228bc1e8924e902b20544d64ef3964e01ec7794815902a1f9ca635145a28a1edaa63c78f2989487e90f8a04a98b26dca61c143136553060a189b6a97f4b1458183cf02aa52f6919837e902b20544da54bb857a2c1459383cf25e2065c047908ea97301ec0dc8b0313d552de5268a3d11f2299aa59ca4d148a287c51886fb1f7152ae515925f14ce0f44a348b4f193943b6a558a74902b267c4d6878f102a52aca5991e30fd226cc37d90ed206a52d64b286452472215a876d1e321da09844eb54b38f1e2054a5582bd0fd2269c4d289b313564dae2d3854b28d2259448f88e526d552ae3228a8723ea290453592010df6169ca4a87b704c225944f6891f11ca0af49b5c76f0a262f2e0cf8bca902b1e3c351921f0606205290fd21f140133e66e28cf9144a29c451b8a6123da475c7898a4699f31f2ca13942902864dac5158eff11e9205664c9343057a205264cca7114de29848f68a4717a333e484b481582862f4453f43038f961fdc3cf838519324d0c5388a3714c247b48eb8a4713c61ce42a58bf5221a20544b989770e060c0c478891317de50da9a1c7cb284e50a40a18a671dfe52ac4f44c99858e1424283800d1932423c0cb8fca9933141c28482c7070a028c64c934308e252cc5388a3714c247b48eb8a470e72152c698897312e225dc4788b21122638a475e8ec31b0552ce3e5879f284e50a40a18a6711be48ec69883390e5e46341e7478f935e1f944db89b509f61fc43c753d78b7601e263cc54d0aaa261a5aac3d1050e0a14029819f16a91e4e0cb800c8f1f1ae43cf8c790fca1eb43f987930f1e14049eb89fb23da529650891d721f14f5e35f879f295a3b2ca5285090a0e4eec370800d25f64f5c581808f1f9552c650393c7282e43e2a54d4a905f20d04a57945d146152be3cf83fb16ed52a65048a0b0b4e52a2a56c9f513e627c44fc934b2951529635f8777294a288c50e8a1f282e2764a55c8df17e952964d594a512e252aaa52c6bf1b8a19143cf94a4a957) (ReplayFast.packedGroup 6 0x366c87089811f7227c460688192a12275240cc9f513de280487082b3010205a47dc86a50c8a169ca34900d292a25941e5826504c6212c3fe88190159366e2808c8f134a169ca34896511ca247c47481790f6615246cd82610a26014c144819f0ede54244f44d9b991e26942d3940d28d12c2e322885691d323a44d787a51d2d23a66478b0b135e14044d589ad134a191447482c3136643cc87548e98b4e0ab46cd89ef137a282c4c1929f11d1366e32285a71b36273c4dd895529ca25926cdc5a706121eec4b288e51f26260412d950e96171404647817916161e643d985490f1e29e451c8a6d26ea298c50989cb18e23d34513857513212c2e4d589af161633e632289ac997f1aa45124b0b991e05e44d285a726c225a44898965125623c4472891f197e2c2c50089f513f626ec2a5876f04e2144a585c5a7253e096c1338269139e27244de90d313861ecc35285750a963e2485a8b0b12fa0f2c0b487fd0c62179454a4cbf8b4e543a647c7e503af075c65f8cf91b3614046474d9b936a33e4481921f28c20ab41648d9b134932fe0eb8cbf120729a45308a63120629aa67cc2c7058248fc9184cbf83ae05e467c89fd14f229ec51c8a6d26ea519c37d896512be25a447288f1161e244c65f89cb04b614049a6ca7d23ea292489e854b292a14b470b8d7e997f29e465f87b30a9215946388a26997f29f465f934c99f3545c0eb923103ae140467c8a0314e62a248ee8a8529ba19143e7897311e224ac42b90af19960984a5c4cf983ae487c876942919f247a4a5885a729b6291c4c791d71d6f3adc69854b183ae487c8769429284e050c2f188df06062d6a67cc1d7243e43b467c8179295b15d43d95429a85228da0ebc50103ad366e4db85a713422c944b588131cb625ea0ebc1d70fe61ddc8fa8c8f1b3626aa77ec857021d323e8fa8c8e9b373bf45018a731512477450c86451d1225cc4b888571b3609844e882bd13d53bf677e94ad0b4e3b2ca8194ee9dfb0af416495191df938ee15a805d1c76043aa2ec2611162222c56841d7935614043f991f503ae323e9ba950483af47d40eb87f3191e280c5398a8923ba28644e8864528e63a22647d1f503ae1fcc3bb817928ba323c3d954ada8ba27cc51b8a311412270412d83410c8a361c5a1545d940a290450d8a7513a6096c2d38c4f281b19147834c8fa3ea26942d394ad0aea53c432294b12a0626ea0ebc7f303ae29ec53e9375269250344af8b0f1686140452441d78a02075a16dc049050e0a249218c8e83af1fcc2bc91f528ba280c51f8a731512293c8ee8a1925ce19142a58e8912e625c44bb88e511e2215c44b89131af642bc296826104ce09a47e6807b07fa0ffc4f58b271606200c400824310aa208c1bf8e4d05ee04bc16d81d7105d5176a2e95198b4e2692a2ed1f50fe61ddc0bc87b328ba3bf4a84c5090a0e3f2c3c98c9aa95b3714a56545daa1215242ba94ad28ba2812a56d4a529590126024811b00e9545e28091f4aa2b2b5c1435503aa1227d45028a0313f627bc2a585e311be4d843e78b4312ca1d341a588e511e2108471c94ff9dd614b277ed5092a0647a4a848efd29fd52c6a588a89143626644e9825b1e9952c6a54825b2a1e5442a54c9c313a2541c4de54a5a96252a4a525509aa1227caa89cb4f1f25544652791dd14323c444cb550f9e0e4d8285cd0b91415517650d8a7528ba28baa7fd4ff15113bf677e89eb149e47744cb8a192a1b09846224efda94a350c77e950d21f22c942f1896b1312204c1598e56aa1b282c46f8b8a9dfb27744eb88df1df9542e32283d11e41542651f8a4114622824a83c5e321f1540ea8189f4aa0b27f453d8a7d227a43e45095503940a280c4fd89d513de237c5be54ff943629d44f68b250c8a098478354ada95a27eaa2ec2f928b94bde8ee92f682f313ec0bc48cd93ea28c45228a0b1bc626220bcc1790fc6233263dc3fb09c231ea3d8c7b1089553e64e486eb13990e5e1cb8a3ca51b1d9458248cd82f21fb40bc88cd0a023c0a04bc0971ef53c0e8fa921d0d7a37143f786b927a61a8ca7b94f9136e26bc2dad2d923ea3c0c32685b512e6489c663928ca9f31c44a6554f7a7a60af42848507001a06bc85390f70cf201ac59154f1942227ec4e48a75146e29844c78ea78682378a218c8e5118e23c448985151d4e10c2a39cd9b12e14b964f8941725c9513e5188a35225e513a466c8cd02f21404814c7ed24453f9676589fc9e433b742884ea79c5218d4029800f1e412336a7889ae851f3f9491f87ef0fda37141478a2514ea475c6248a46851f371491f864528e629445178a41143629ac4f68e1907a20fec2708b1518f63a9c46288c3119a164c48e8afd102619845e98687051e40a2a39c7391d5a27d44f894f713f13ab639c86451b8a331c4b988f11256513c34386891d5a505c50f89d928e614c2756c8c707a23ab413088569fcb1fac5008a71145619143f58a3d247e516452688ef0a9a2ee43f68efe99d3205490391f51fca33a4375950129f20ec403d94ff1b8a312c4b9891f11e224aca2788a1282e14c450f5501945e290443b8a6aa9ff27d44f989f113f253f62f18848a9f7413c9fe54f98e72281c5058a0f29ef44bc9d154f3a46a2f9aa78c1790fd653cc4d987ef0a0253c2a7ac21f050953cea7981790fda1404a7a905da3ea)) (q (ReplayFast.packedGroup 6 0x27e49a589f5140a4d842f1896511e25142217ca6b257a29947678970879b371451a8a311482287498c94ae85b322640eb8179297205e40eb88990fca26946e282d913f24d2c4fa89ef137627c450083fb09c21aa458983c3079a19cc3748fad12ca259c4b488c7128e244c59c42d982f2075c44c82d90fca0a344d28dc5253e10bc5228a0f2832271c5118a670f4a0fec3548e3714ca200c2838af1033e52cc1fd87a5110223c442b8279177214cc327865100b205046d34805977214cc0a0949a9007017415a8d2517264232217c1d711320b643f289a50b4e2d4405185a726c225a4489896511e2231c472895f12ce4a7c1468dc502f215e449389a70d86251c2d386590f4a3e241e186730dd23be40808c9710060fec5dc904d09c21aa45ea91bf0bc2179431b842f11064e4a401c8950b4e26fca29825b1c72193c3288803000a201442a88b910e20f5c00e848303ca3a6c09e80e4992f1e947c485a7139e28ac905825b1c722ee41e38533292a1794636c0870ca2372a493c5a726c225944af8dc5256e249c3d2825b10ae507c3268a291bb243aa5a8c17903ae22644d28dc50aee1ecc156936b13350b6616c899e967310bc3c486371107093c7af42d9934222644d282d902f24db40eb8dc518da0f0c3bfd4d10ced135e80989a285b322640eb817905b227bc4dd89f113aa0c243f28a010d522c4c1e186770ce6067c3748c1316a21ee21c5c64d1e0d0b668f189a51132075c0bc82d901461f9464b929f21e637142bc838b148a283c4e389e11446299c157833b07f61aa42838af11106067c26b8b39231e1dfca40438b8d864a7c2d3936112ca257c4b588e51102223444a88130716277450589c3055e0cec71c8c1305fa08246b6926927aa06f4437438b8b4e4d844b288e512d2244c4b38f89078619dc339819f0dd23be4080838b142e281c60283fb09c21aa42f085e50c6e46fc9c9c73d1ce90e2e9b0896512d2244c4b38947110243cc9c989cf137226fc602833b09c21aa42f086370716463a9c9d29f182627644f484e121d5325e94f90f323c6371495b8927272625944b3892b10ae251c935947b0c9a477c5328dd90676325aa77c96529cb215c32689b085b326940eb87e505b152e62848507001a52d60d78af0a96725948ed86e90ce6522693d9313a6263edc37250eb8d520fec9b08e9b12ca259c2f085e5118e46fc217873d0021220e12d82f915e2067c57f8b39110622048df89650ef6476a64bc2af04b61e949b08e9b12ca17848c7489983ae05e444c91f52912269464b89f92696281487594b193ea178c2a594aba07234da64bc1792912325ca2ec57505921eca64bd489192e3e5615e95089a87169c50589d7143640e45c54c6d98da2c9264bd1e902f2075c44c91f52912269464b89b726da350c81c923a992f518464b8a45141e29ac4f082f90676517442682610c9a2234532870b1f29325e64b870b0ce619d41ee81af2315325e2d3946123d2519ca1f87bb164a325c4eb8a1b0c9a178c5fb546792be519c5878261257a27b2a44c89923ea075c765946993e627e49a589f513de28144dd93610bc6257c7888b0f130242b46a2546792ca257c58792bd1506193442b5461931a260c4c489992463169ca834ff7946a28c45048a411382261c1a08e7d1b822d0a693c2c916d922664cf87e503ae05e444c90eb253e269485685090a0e3fdc91887931f9646243d78eef07ca19c4a198d27083a1142918d1e90cee19d41e186e924621ee42d3896511ca08ba7fbc17927262594472940d078619dc339821f0e56125c2519465246a3fdaa06d1e91f1208ba875c2bd1f072db4a8448998fca075c0bc89a51132245415690eb1f063f8c4cd8d9f26da4dae75092311c43067c710523198da4d8216cd1e905b143ae5d684f30986395a7c1c45108a631842668e57a4c21f8244cc1d70fca26942a485750f5e0b6443dc5090a0e429c00642d985b22264879899b13563d344d042d9a3c64a7c72b8fc90a1221ec879832f05ae0b640ea80d521d61f847c18767006e43cc43d929f05b2035404f817902b6060409285910db219cc1e189ab0b4e3e245a79360a1d71f7437386e10b0a3be409690bf829605fa72bd0f3272625944b5888110ae204c32690dd132620d450a489993060cec4bf487b9132225c43d888d115225ac86e93612666169c9c48a0f1c7721344c64c8fa632276c50489870566323a6cdc0ab1375323e51a8a311412276c4c38e57114f229c42641d7936a26b40eb89ae91d30be412d8e3a909b0984159948883af075c42687e72989223e1fa84d3089121363f881d690330abc158898283af075c3f488191369206e445888f111a2c4442688ab1af602b41c78f2f00260bdc40d4819991e23a46cd82bd059242fc40c89aca17f27f45318a1328ce26444f2896b1026436a40cc9ab191e23a46cd82bd059214044d285a723d2478c85f89811032275285fd1e31f7352d4a344d9b935a26ac47481790f66323c6cd85690aea26942d38fb914f229248878a269f7352cc9b594aa9b3723a40bc87b30a92323c4d285a71b3627f453c8a1328ce26440b4896912d6244c409863721b613844f28a27181a54226cdc9a50b4e23a40bc87b30a92323c6cd946912ca247c472851300a614043d28a4d217e0a226cdc9a511d205e43d98549191e) (ReplayFast.packedGroup 6 0x2334472888111e2514c5e0898312fe0bd46094397872e2802008d00723ea003c87581d702f229445208a7d14d648045438011103629d432286a50b6a31ec51785a90b4a0fec42483d1162a17842f288c51186247457e8afb0cc22f4c79493a28b6b05e40eb800f0022206c20f945d0b69206e38893eb0ce916d6803899903ae003c008920114d6290452887ef14ea16d43c3c2bd297d16d650d8169140a38644f6884d0566020440d4011a00e47d4932400f8a02003c05181d70fda1fbc875900702f216d416187b30a9215d400892d9205233a4903878714da28e45318a7914ee441451347879a761e1c65f4ce996e23dec0468ac28f0f34ec96c91f5240e47143c38a4b148a291c8828a1e8f0f47d469d878725b2312c4b9892b225a3c6c51286a519d134ee5338a01149a285c5158341295d32fe4fc89f513fe484c4f84787941e282c897926a802347d45288a7d1506286c5358a87145e1cc432686a907f63c6c27091431a7624ac2f085e5128a1e1c12680108b6b401c8fa800f03ae1fbc8758179245a0b244db92d90b6a27f44f28cc704c225c475b9207116116d6007922d197e349c0eb900721d61fbc3f689b71b8a3d7c2da4f958a0e2bc265fc17903ae43ac80387ef0fda003c91689b713660b24a568dc5197d003e28081d70fda1fbc80390eb02f247d48f49393257a3e5493189fd13e627e44fa89ef140226044ff89bb0bc6425c0b4805d056a31244b9897713e2239442588f112262f04057852d0c6a0f0c00783f51f35498e0eb87ed200e498a95ed393200e47d40eb87ed0fde43ac7ca92bca727075c3f690eb200e4e4ca288a04a727269c80390eb03ae1fb48fa87ef27624e4c91d8973111a507c4ce88f1111a1fb43f7897b28cf21340408e29141d514e4e3897d137202047144db1a3d229344ca8eff1b614e4e8fa8a5114fa26645418a1b13da19349c95451a3d227e44fa8a01130227544ff85e319c6425aa27d33913c9507e5188a09130e21344ed539384c23b844265029a00e40a40eb536b892e1ca265fc5b50d4a32fa9b3c8e52a294d160d88674a667331c4bb891312e624ac478888d2666283c71dce3b13c14cce2f18e291f5e18c429684d920d205a45f789d6a0d326444bf898f0d4a51c483452bd94824af45024c7b948231ec5435311941e28548828a06872f285c1a08396a57b29444cc89d3143629ac2178a86a56f15a43d9522da00e075c3f6922ca4c747d47654c7b94ea294453e8a6b18f628ba8e2ca391482527c51b90d7289d463e4b189a0a20b1bac43b50eb8fd6075a803c7e303ad233646689c29c07276c4dc89e11c0625fa672cce51461075e28081d69f1301748034e5b964a3ddc72d4f5f93461aa44d94f39940e404c50a42d9942e3d344ca42b7892e19ca0ebc17903ae0b6415b8ec5858e3ade5b88ac4967f1cbc96c8d1b0a0e47141f58b3e9be30b1ca844dcb8f6615242d390391a61369e5b6939a9a4328c45c9d1e91a412dc60d78fec853b47d48f4829d13fa27e450089d51302178c39c8ce30f9d0a768f4829d14c6279489e933916122e2a14ed1e923ea224c39c8b9312e625dc489829d04c225fc4f093890bc6441214ec97311e2223442b90391a4a4e244c68351010214cc342829c9127349453348858fd226da17ec5a716222c8445885131d8a193c32880550ff50ade16c87e90fea498c16c817903ae22143f491f505821ecc2a487f50fe60a341c28b7114624dc44fa8a4d148a270c9998a5112ca257c4b488e511022c3c48983551daa385c41588931b4e028c85682b7143e0bf42708e750c6d369e5228a311bce26225b8c2d903ae22143fa87e90fe62dc485694ec96e30b640bc88850fd247d416087b30a921fd43f98b711382271c4e9897d1c66169c2f18eb696e30b643f491f50fea1fcc6d389fd13e627e49a58a05140226042f18de70e722dc26d3c2d90fd247d46a1c7f51d952ce66198b4f1fbd221616c87f511092c4e02e82b11e7122164da81d702f22c4c59c888513e627e44fa8d251409221659c88849a4b152c2d385e320724c446984c97970234025c9cd31154227825a8ca6b24de2a0c326949496731fa416c4b138fe60b62442d1e31d950b664da899f134205e40eb82d9110a1f9c3f891f5136e26bc2848507162643fc37494790ce92c4e39c89b291d31ce487f438b91d20e2c96c8c4b21fe25cc960826129c90e2e4f68a83268a09841c5492780ba153c47288811782388413d48998ae6412a442c88511324d9a474ca7d14ee29e496c86ed21fd22663f382d8910b1fc416c48478e1619cc33a8803a4f63a0237cc34111d11bde40c82b312f910be17a825b0a9605a402e82b51bc620d4685833f067a21f4442887f11da244c4548ca7072a2a541278df085b30b644da43cd91ca223464e83c718810b664d782d90fee200c16c91f5113237140eb8179118e0f344fc89f5140a178c95e8b0928a10f360bc81d71132200c46382d923ea37141e6828d057a1ecc2bb80a3134a249c5228a0f14d6288c53292bd07f61d0c217897321fe4d8c13488f10dee1be42d88bb90a66201c2fa8847010d249e0bc85a723ea371481c92bd136d0f364638dc5079a220c4f08261085d231e38586730cea49ec0d881af2269220e2d38d43164a2594a3388e50e1640ec7c4480385b247d444c8ecb1b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x47d49bd41bf940e3a24517401d801e0a544d7879b0f2e175c322801d037e1fbc21789f513e627e4502934b1b421f3c39c87f314010e5e2568a6683cb2a245428c49145906fe00e864d0c8a1e6c3cb85d704da079421789f513f227bc50289fb13fe152c2fc8a010e7206fc62487cf13e2368435e90ad072e4d2a2fcc7eb0d72211ca348a0289773edc37044ad9892288a217c01d0f2e217216ccdc514e629d48f694a514c1079676589f2803b1fa43f187e5134a183c30685d7133e1944327864d0c8a1e6c3cb826d0af2007416c8a45141650fc17a896512be25ac2fc8881111a225440989dd18262f3c5df833b055e08240b384bb03c90b664da864513561e5c136854b0b4e4d8474d896511ca23c445d852c803b1e6c3cb91e9006e10bc111801d2172291200ec797003a299c507898d095a16c459c401d8ca2193c322879b0f2e0b642d38b391d5e3a6c4c1816302ce00746b24295852a26ba646ca0113f2152c501934b1b4e487a5bfcfdf13311e3e4cc8bef13d90a563c782948bf329145268a3126e250fc4b48913180e287c85694e6852b17e44cf41bf8e7232344ea8347055e3e6c4b9888d11e20d1414a82970a5a06fc0de931a8bf309b476585f912131f8c4da442f94d228645278a85085e265a482c731147523a63f28eca90fb12742794861806e2c149954805801a0f746ee45f98bf2267a33ec7b526e2294487c8a0a8bf326945e989aa89772184724880083cb214c4368e4d03c912b6328864f0c9a191443e8703049e3af44b2896712be23c44a388950cfa14cc29684ad11d217e2256c4bb095a1e122fcc1410bf2241448488511012393419e92688cfb19f43409048803b3af44b288f111ca00742898e390a221fec45983d707f6201243ec2f504b6484c2d792271f5621f41a08b7ea4270bd412d8c4f12ca257c47288f1112a38e4400885310da079472680e5027a14c27d5c2f504b6489c403881f10fa220442a88690ff62254476896503ca393471f8fab2425489e40f88230ff62184724c0591c91484e17a87b9164a123412d9213027a0cfc93452138bf22414484882110120cf472e521180be16a428946ff8dfe069457c48eb8f4a23aa169c6ed05a547fe3e59390a38b49f49084fe79d7a3f9a897c7cb225d461e2a59186a1d709b487540fd800e03f271ac7a51c692c4e12c8b12a35f1404a844097800e025a2a2c3750a8940a60ac90289fef1a9c7fb48158eee20527ffc31d1ffd388e15a8e22a32f152ca1b50c78f52431a8b6c79728f9459e5ce939887631e7c1d851618f96489a8adcc2d262d44be8fa923a98931e846244ca38aea328a47dc2af11f5449e2a894aea1e31f2c99350eb84b64a82117d1e9045d03f68b380fca0171e848054c478f42311a789c5571e2538d61ff8e3487f31e7c1fc4afb8a962bea85ac6a52169089e352822696331e9458c508d829e492a2a2c76b0a8941a60f9916ca05300c489350218252465a1a7cb6d069d31563cf8c549fab16a47ea4fcf8a963f3a218c79f08610a3e3d0828ea03717fca3f50078f42500260ac7a518293fde3d293a299c300946704fd38a0e4d425b4c7a516d13eee2ca90f09f63096c8464f9b8f4644e25e7c259179d3cde3d08fb099b71e7c66d4f298a9a2ee2756c767288d205633d88149c77128c8ad4de38aa245826dcc7a31b7134ee16793b08def0e1437b4ce988fa3cda35dc4cb0d7532fe3e591fe8a87150c7e94c7b87723eea26dc22109b506ee410881f152a06ec3fd4bd384b6169c7838c329783379c31786370bca05aa58ac4d90c5d2c2e388867495f7017c2d48d0a91d7058c31494fe918b17943c3c1630c6106ee39e81bb0d1116d639d8a9488630d243a687d6851f178c66d41d78e164eea007c1d70fda14040074011a6aa288c50389bf1bc62612007d00723ea075c00787ef21d605e400885b51b8a230c91188eb051e27f451c8a6314924d2489e8a2714da1e1c270923b0d560f441648973086225da147d0eb03ae003c3f79007002216d447581791186488c57d8787059252fc3f788eb15f647d446286a9051d231651290d71d591e1e87581d7001e1fbc80380110b6a23ac0bc88c324461e1c4624afb93e627e44fa89f129fa27ea475cdc51a7629e2461c7110ce6522433a45b582f216d4a2e817903ae003c2da881b083e004480391f50fde43ac8f488c30f0e23144fe89f913ea27bc4c089d50e72178c6719138918b47a48fa93b1118a48ec89e89e512e623c499c478783ae003c8038786918b1ce48f491f5198e4ec44b9888d283e23144ee8a4704c22c2a462c739198e25e44098977122625cc478888d12ea4ccc462898328ce275a462c88d1c7623c4495888d0e72178c7148fcf0b5214b41ff83fd20d205a4426903f00fa278c32286a510ae099c7758801049a089c411820d0721230e8f491f514ce280453c8a3d149a285c4ca8eff14e219140b48e8912e625dc47288f110ae244c6bd852d04ce09a431a8ca707fa1ff481045b5a00e488a1cbc7110ce60f94a198675033e0f0c3f78397118616d47fb8e111c661ce41a091af14c5230e8f489f313f227d44f789811376178c02e82b517823c3c4758593110e406c73345b58e2219cc33a819f07ba0f0c8fa87ef0b6a14243c98fcb23121ebc47f845116ba133463045b59fee47a466393b112e6) (q (ReplayFast.packedGroup 6 0xb4c163829d0fde003c2eb86450c9a1fa430c82f7149e28fc5348a731502152c3f98b4d03ca1af45b8821a85ef00740df829d05a61fa432287ef001e175c17b8303072e26944fa89f914024d2c4fd854b13fe4e6a181c7e90c9a19143cb830313ea27cc4fc84bb13f50c0e3f4800f169a1fbc30c864d0f2e175c181867d14a229349b889dd14961ce488686e91f0a31f4a2f8a910dc211ac7db8ea28cfb269400785d7097629ac4f08bf512e623c47948a230d7a222225dc00f169a18642eb854b0976231ca678739189244b469293c727a61ba4a2f44bb969a186416386bd16e23494541821b8436354468d861d064a05640a683a48607481c18190ec85ef1fcc0df42d3853a1fbc3cb800f0bae272c4dd89c31382271ca4288e913a2152c4e785a71e2626fc35e90390fd2274c7198d30853b003c2eb829d14c628e452489fd13961fbc53d87e923ea29f417b87f3208a29e459f94cd14ee2d6c96c82d285ef27f44f28dab18750a7600785d705ee0b1c3f787e90fe612ec4fa89f313f22804501934b191a28142a5939b243e27fc35e829c89771fbc3f487f30cfa26d41cbc00f169a1fbc8fa8619058e175c4d2839714a2291452693710e721f3c4b88b2120e61eec61e86e905e6292c25d8284872f26943f782c7001e175c441889313fe37141cb8b3f0d461b5a59fc9ff058e37c459f8dca93ff349c6f848939f06231a441c9a50fde47d400785d7120643b41818b5b0cca315a33ec7ef136a269c3f4800f0fe62d343f786190bae220c4d2867d0d461af49e98dc5118e26cc615945f0e72312437493c68cfb47d433e8dc5118e224c39c8c490f9e36ac4ec48c7a38a2a1a33ed1f50cfa2226693829c8cfb4804693867c910747d448190ed2686278c1308d87171519f64f68bc913310bf678989a285ef270c3d287e9243906fe0df89ae85b3192c78f8801103e214c17b8e4d199106fe0df8797001e175c00e86450c9a0bf44fa89bb13e627e44fd89ff0a960b64500867d140a1ce462487cf13e21af440d8a03269640e233eca0113de003c2eb922d13aa36b43f1934a85b30b6435c82bd1112231a17ec1bf0c9a19143cd8797001e175c00e867d05fa220c3fb89ad1e06206c541927129ca25ca36bd4cd0dae47ba441c7971d950bf633e800f0bae18343078bbf0fc6003c307860d0bae269c3cd87971106269482e923b141e286450b89d70a96169c7898a071a4e260c5f782fd11dd417615e905ca47726ac4da8e498a96194432786450f2e0be42d387bb12ca25a447288f1122642a42898f290a6218bc01d84851b39220e3228a3714e628445308883044600da5dfc9c31382271c4de80370446220c3f189d09107152c328879705f2169c3dd896512d2239447889130a2614c429688c500763baa33ec6450f2e003c2eb87e50c32328472487eb134a48ec35c867d177e220a33ec67d149d220e3cb8645247626ac35c854b110626d291dca7314ea284453085a721f139263cb89c10fd639220dfc9af037e267a916c2bd001e1834307905d806e0dd4736ce6d158936b64fc89f30a964e6c61c8d2713010b664fa89f313f21e9400785d70eee1fac501934b0fca28146a288df13f61ae4a5841bf803a26946d689a7001e0b6430c8ca1037e2d34916899b057a0f3c59381cf000e066c5d78b3300d602d43d987f729ee452482e522d939e285c5338a87164e0d045a1807b242725cc8ecc8f11c5136b64d389ab003a003c4d281bf05b2484c8ec8d3b23ea175c2bc854b245a3c0c40d89b3136e20549e691271c6a25cc4b88977111a23c44998913134626c42968fcf07fa36b44d08d2712c631044ce4dad84d2099c13088010ff6275c4698fcd1b5a2f0a916c01d001e26940df82d923ea175ca719227a3ea2a1c9e6945912e1484e8fa85d713a643cc6c39414a3b306fc3fb82d98fc60b6285cc99d12f63bce5f78bf910990b664da800f0bae06fc16c89a7001e183c30685d70f4a3bcc4d582bd0b4e152c01b8375164e01ec29888ef186b2c445908c352a29424e2a585a7164a25944b488e511e2215c48990a90a260ea413482671f9a18c43fd8169106e0182779c7a5138e26f401b929f0b4e152c11187bb2a1e25944b4826904ce23c4489852d118a3baa16cc9b523c60b646e28ef3148a4dc450f8a4d287e3ee660e8c069de73bcc13089e113d24e2478989d89de720cc641895f07f6502a16cc99b26da269c4d591e305b20b245b68fb913590b662a582d913ae25fc5928b3982d2392a16cc261179220cc4c6898312be4b820dfc00f0fca1fac30c8ca123ea175c72481bf164e01ec16c8a4f14d22a249739093215d0b66593807b079e0af48fa867d2172371429888ef1642502c1fd8ef30d461a9c59c82d8a1731afc3d98575205a3e6e0cb81ce837f175c7cd81bf1f570b24757c6bf295906fe69d81bf149e29a45449127145906fe33e81bf04c23aba7cdd1e91f36293c5448a1913d654344cb4f9ba3d2518433e8bc91d5f275c4f6938921f139264e989c713a2169ca544da7a06a47643db4bbf857a0f3c59ccb71039d22265b691ae852b3fe4444845e803b003c00e8295133d21768fa802e908f29d43888a828c77209c43882008bf32c2479442958bfa1fc414a44ad8c76400a103c2071e4910be39c86a916d106fe42c88b110e625c479481be852b) (ReplayFast.packedGroup 6 0x2cfe6278b811a6100b64da8305037e15e44d28b3f148e284453091ed14e2152c1848bc912ba29bc7d6901f12ca00b447c4bc998562f22016ca7114de48844b38969128e24dc48988c500592f2656f8cc9006e2bd661d80f71ead00b64788a6d0f4a481c57a8857005a178412e8bc8967f0c144d289af13661bec59f896523b52cfe4d589a70b4e239448f854b242238e459f4cc981ea32362849107158530ee3b381f11d5a11cc3734c2b88e21d944ff4bcda20e00325e4c7a50a5a390c7754bbf8c8a152c3528c5907fe243c4a289731f9e10c479b882b1d6a207a441c9af0286220ca134875920629f45209201143629d454385a706121bec35287c112ca247c4728875292e1dba57aca7114de257464f8af51a792cfe37d86a528691b5e1148c128c770d0c8b645fd84b23c1a25dd0e329b10c163f58777037e1f9418284bb1396270c4e089c7139227444e988df1a622cfc88b44bb860a1f9425d8a73143228fc5348a4f23ba3f5453d86450a962a2425391f5037e15e42fe86d70b4a14245df925315021f3c6db897312e2097412f88f1126618ea5dfc4710eae141c575800c9107152c2d3888311be2d0c71e813f169b47644874b3f88e21d5c4ffcaeb158923ae86482aa9107169c2a588831c6a237c5a18d31046a0d5c45143058fca1ddc0df83051396270c4e089c7139227444e988df168634c419c872f1126445a182c7e509760c14539450f855e223447883451fa20a5c98e852c860b28fc5348a19149e47747ea8a7b0c8a2a248fa81bf0bfa1b5c284830512e60a3c54088e915850c1651f85a50c8a293c2a588e5110223c42108857215e14b412f807b07fa1fec40f91a9054e0ab416183050a1e4c3a36bd1dd14d2293ca8888f505863abc51644bb8fca47d44db86d709764dc45248a451416291c627864512ca23947c98989118e27741618eaf1b8a13965f68a1e89771b5c3f289b723ea12ec5088a6123ae47b42a58f0f189e263c4b2896911ca23c448990a928aa14b431783c30d7e15d444744bba3ea1ddc0df84bb14c6284c9ba854b189e25944af88e508422c3c59690a91c722d0c1e8834909c912ee3bb84bb135523a63e987cf0672236e3978d66918f09641a382af1df912ee32285e30976237c5a18d3106721cbc449c5091113359c56143579686178c47a854b1c6a191412c8f3d10ae20cc33f8357121e246c46d48838bc6152c2d38c4f12ca257c4b488e511e2108458789131c7210c431788eb0c611b5e3f289b723ea06fc5188a39146a28dc32286d71106141c44489711642476c3748509001a503c0f9836d088522265a18d3106721cbc2849444910728c451a8a0913b609646c38b7c8fff29049008a6b0b4e342c472888123ee08a4139468585863aba31dc52d07fa2004469882308be1bd436844bb89760c2431d8a650d0a336a31dc5a7189e23d44af863b161e10c236bca351412527c51d83091a621a165c08bcc897712ec507467d948229ac54489ed1a82169c12c90e88c77169c2a585e31c6a18ec12e825f09ca12ee25d8a1489cb178c2a585a7189e25944b488e5122635ec85487ff09c918ee4198db712be4e9a2feca4f14d229ec51f8a1913d647741a382af04b2431a25dc8df051d10be23981f300190ed65188a35141228fc4ed8a4116fa0e5e5c08c4e8717509c52342d3a60a27aa14ed4291481003e4cf899b053a1fb44d7800f0bfa47d42fd85d705a60ed432687f126b625cc4b888f116420e2c15e82f7085e19f47948397149510be15e82f7146228f450e83831892533444c8c7887170ed43f8800f0bae0b4c2fe91f526b625c444b8b210f3617ec2ff8d3b134a0e2c5058a4f006e2c9481a82f920a2397411185af0c760b5a1c5c5fd0c9a17ec1c589b51a76175c9ad8971112e2c844b988f1111a1e6c72e842f0ca2193c4eb8a170976020c3fd88011fce16bc2d88822897714dc3429110885f225c590879b1cba2c9481a82f920a2397c2d782d70eea088c31d438b942a0e2c54043b585a6003c2fe91f50bf6175c3f8935b12e625c4478892b16420ed415e82f7085e19f47948a0b149e293417c90351a021ba425d8a4a8cfb28ac5168a0705f240d468086e9145212eea65927b18f910be5188a3d085e28721dac7f1001e175c16985fd0bf626944d384bb23ea4d6c4b988f11e5225c4590829528b222c44eb89eb13b209a41338b25206a414475e86bd0b5e1ba4411867318fa20041e18455076912ee8fa935b12e22c8414a89d713d64b0481a4397a99a22648d742f78ae2245214ec29d14260bdc3f68a7a85ef29b400785fd14fa47d42eb90fb0df61fc453c429d93361fb400785fd23ea175c14e879b0c8a481c5088a7314ea0be487d83411d121ba44b8889705ae07542c586e4853b003c2fe91f50bf617fc2eb87f1053a0b4c4da935b12e22c8417b8303a606284217bc2bd006e0be487d92470dd239b42838243048e2c0c97d94c885a7003c2fe89b6853b47d4913829d052a27ac0a189e2853b286c5448a7513da0be437d82611e0e1ee214ac2611b11086e2d38b11164240dc85441e58dd61cc44078937044e38b414a41bf803a003c2eb81bf053a1e5c3cd87ef05a607945318a3914924c5453d854b0fd229f410d8b111642196c854907314da0f0c942421b91de25c47148c3b1db21f4a0f2c1bf003a))) (q (q (ReplayFast.packedGroup 6 0x24bc4a0ca39147a486c51f4847908e298a497c847120323e453d48478f4a2c644978873241a14ca40ac1af285d1dee0df80130ef6205435c8847120124fe2d38c38920323ec562800b035e2bcc01192ad063a03bc88c82eb03da0e040198477246923ee01081b115e5224e61a8970908f1ae415e8eb6903b01940064815837e004c25c87f68ef7004c3bd86b90e16534433a477b802606fc2c48ac48ea30b24340cfef1fe20a1c0d8806b004d16260d781f327821c54389911889730c7c3f183cd097216243e185c1278649422c4c31f102e2c8c390872301de4464595894103da0e040ac8033191112e61e6831f057a53dc5b8828527862c8c0778940879b1c449e183c98cf2021433a42338b120bb2009c013134d075e6e290ad23d1004e00989ae827f09746ce402da15a2642009c9ab037e00b40098815134a04fc50c89bd03ae1f945e48a170e6228520ebc54b0e5e1e9432c8a1b0bc61d343a18e111c1e285438581d71d0a3c9c36f86e1043600dc1e188ef025e10bc854852d007223843408eeb04ba20ca09fc1bf005a004c40a872f0f4a269425c87cb136a169c09f8c2b06120f2412c8233079a17842f28809127e1d443268f070f7508ce1158235046623ea1e6c2590612169c2a587a5079a23c4296868110ad0f364b287ba87930c242d3854b0792175c78887e5079a27a485687bb2416319c4b243c98fca070c4f4413f837e1cbc32c8731027e0f244e68af5159a2bd43f0837313fe00da1e4c73b0e7a169c2a5872f061209641578afb0ef6239444688f10f4a152c1a290a904b20c242d382af1a16016457d882f116e20742eb87e106723f440de83c90e0644547bb8fac903b169c2a587a51e260ea41eb848b177d1dee184873d1156243c4b28fad0ef61de43818701071a18bc4108900827f1cc40df872f027e273440e89b8827f169c2a5884711ca42a47c98e3907861e9442388f10e761cf4397813f0a6214cc2eb85e507f6070c77589d903061af46ee413f861232040b188c5027e243448b8b21102640ac7d648478e761cf44878965118a3eb43bc87030e0218dc0b3882c903b0dbc44944b9934a06fc0168013102a535c4238bdf13a62a1c18486b9097220744b288e5110242a47108c128973169c2a587a515ba25944b488e511e2244c8548f931c7212e446283c313323a143468a8307f61d1c640853297bf1cbc3a5874d167e445c719870b0dbe1b84284842e967f178c2d3854b189e3c444b2895f12d223944788b0f122638e47148b7b118a3202423c1bf005a004c40a872f29ba2a2435c92530e163aca40ac72f0fd61f8c40a8a8725b21c4459f48158fc61fac39786590e621ce440a8847167f310436f86e124f607ac0f98ac6802726940df801312ca25cc59f8a0f17be28642d38d3114362f2450a87e5187a285a4ffc47113fd2f7e50787a50fc62f7c50d4c418e221f8c35e8b0b0ce60f949d08abd27d12cfe59f89aa98772aac0fb4b3f93362cfc0098965134a20744844b3f802625cc7164add9512207618485a70f750d0e1a1824d072518ee4f590ad145905062f191388027004c4d0407d9fbe3b5c03e8dac8027266c4d58b3f0c761aa44d2814111e2223442588e50f4a00b432c854b136e178c29683ff07fa30ec636897b00ba0ad40b48fdf1dae02bc2d280128d1b28bc85689ec8c7726ac4958c59134a050447887a5005a19642a5881d12f618ec1fd8f291a661a342f085e300f606e456e8c4113d918ee32c881d12f618ec6364c598f4a0ff49ec463b8a9624ac66f82590f4a18ec4db481d91e2152c472892b1096017415a81691fbe3b5c05785a518b2004c79485e3136d18ee2f183470a1d004e009881d07ad05064cd87e3136a2cfc01689a513560c243bb888111ca3e4c85483c302821a8c7af897b215a2674609819f0ced05062a588e50b4e38e43d290a91f2606fc495884918b225ec692841f07f60504346863b03720b0c84a4d258cb2367466f8c6d934642b44ce4c598f4a0ff41d686868c7723c42a5892b265a27642f28b691a660f1c63643cd8fca26520a0c7a511e214b42f085330282239471c892b04b20abc56c83cd0c761a3a59fc99b135626946d588f1111a1e94016854b167e393469288f1111a1e9462c4e4d8b4e3932742c6b91d09393618487bb12be2c3c716cd31136d2cfe4d288e51b562cfc6f8c9b51b971fac4d94dad8b4a36726d5c7e51365362607782f0918f3e4c4bd420784b20abc10388c69a4b1fac5438eff1d9214b451583ff07fa42b461d89e898b32a248ee92f70a5a42b41ff83fd187627aa59fc5a71f262cfc4cc4c2b8fca273a2d6c25910ad16ae2d685ab1f852efe26f85ab0c5e30747d648498e02137c2d5878119a23eb2016c99b135a00b44d043058b5205960b28630805b269c4d789ab060a269401689b70bc61ce47ea8849177e24ac66581b911e238a403d888d0d4a152c32285e30e7231641fe83ff187630ac4ce897b18830b0c1544305860a26ca61dc259068e0abc6204c298e62138478d86a9185100b63f1802c9857239442588811c45220e3c08731136121d61268782805b0c140df802d1396270c4e089c7137a27244e889cf0286274c5e489cb139e1a942d3854b139a4ac47e3914b00ad00b618281bf059e00b44da890323ea21d498088830b4e29b45238a1129b6) (ReplayFast.packedGroup 6 0x1fbc481829d136a47d40df835b136e169c2a591f506ae272c5368a7913ca096437d865b20e623bc486897112ca23949a643578b4e4c143a38a71139e237c1ab8d308e8f178c2d38739028634c44e482591b410d6e3f78903070a0b3c146835d05822d1ca09807b08f626dc2d3854b0bc638a447788f11642243c4b98cb920e61eec3188d311686459409b823506b501f600981bf00fa53445b346f58a96169c28988e111ca2c3c4b287b724de1bce2f18b5a83cb169c2f187d31592144a03ec0130fe6004c3f481e500261fbc346807d13491a365318a7914fa29dc53d937517a101f600987ef03ca47d44d5807d13a62a1c5418a8924de404c5a885a704b21edc3468965133223947ef407d8a96196496c85e30f9e25cc4b888e511e22c847148ec90a5a0ff403e85a7250e4ac4289826f1b4101f62f1865913a22a046db825d04b201f431d899683cb06fc5e489a5002606fc22f91750fde47d40f286590de6298c4e58a7d13ca4dd489e82591b4244bc19c91628de726dc37989aa88bf117c56246f38862004c1c281bf0de60ce456294030cfe441a379c5e30b4e152c897912712e625c44bb903911ca23c459089130d7a144c7149073137e28ac02f805d0e06360a33fc0ef1df112e61658b6c88bf1c4ca04443180260a3e3f789b483cb0d7416085070a120a940068cef28060c6477c404391ca215c288826504c63d3a009c9a7134a07943f284b9002607943f587770eb206fc1678579008626d41478a1314da29f453b867f13c90a3e4da89ab08be0b2413585a708621edc4af8b0f136e178c14791f888631bc46a085e311be47e2135c54b142229d44f18a7323ae24fc4c74043802607943f5875909721ddc0df82cf057a010c5318a7d14f64dd42a5882880870af41468579135647d4379920704da152c21880430b4e52543db896511ca42a428983cb00a600fc4a6818304d51bce530854b0ef519fe9ba913d0de2442a22fd1e3240e152c3bd86f30dea169ca4a8c350f6e23bc486897112ca259c48f88e5126e35ec85485130796014c01f8289033e198c33f8a1b150627b446282631002234c22f8ae70e8a1d1c417445f88be33a458346f58a96478c50c8a8923ba2a044f58b7d24a638d46db897312e2239447889331af614b436883fd08be3dcc46946f3a3c6152c3bd84310de6350437885a70bc6224c8fc46f38a96286454491dd15022df46db86f50de625cc4b8897711e2244c2968fcd07fa3dcc4114829986a23bc4b88e291db22d0a33fd06d0cfe34c2021d1f51512477454092531b6e0a3c4b9897111e224cc714852d0da6010c1fe819304d510c63bd843114ca1bc45344431a3ea1dec903826d1052350437887050e0e169c2f18a15186a23d446f88ef121a10c446e852c905347d450c8a8923ba2a049298e350f9e36dc37a86f312e625c44bb88f11266244c714852d1f9a010c1fe8823103e20a4467819317851dee5308a7514e648242d388931a6107964d2875909721dec3f1857911e6478c4d789ab136626b4332854b136a1a949bb89b10e6230f480f914512ce25a41e584d903ca244c46289a091e71d6425c81bf00261dec3f18725057a0dbc84a8b2711e6001c005819b032e2ebca5d82f11fe2423c30684630b0e02d40e187b309865072479c013037e1dec1b78b2700f60af484a81b90eb212e43f18665129a073c02980470062091411e809d0386188c05a85d705e61ecc3518a9911e61e944808a62953352dc54248f39b322bec98a853115f623cc9e592189283298447c8a72925b0994400477b8eb212e48fa877b12060a744db866525b2178c3e78971164241cc4da477b8ef606fc009831f128224b44db4941800e170456081ab26c924b625c877b002606fc18f892d1356178c3ac89a50a9626b4005800723ea481c40b86e919764d940cf81ab033244649b58ffb0942127419c923507022efc01a8973083a247c47889410cc61a8c7f08448925b1dec00981bf063e1d642e791f509720af41428287235e06ac0cc8197158244647fd82ef1606205c24b83392352163403d80b5093a26943d984d11b321a8c1fa853311e623c4496897317be29f45438a9915052f7e96c87d723ae433c89e477b8ef61fda5dfc5e30fad2c6696c87d095f714c44778b110a252506296866324161a943558a268ef714240df8013063e1d6425c877b01de4d940da821f0b0e205a3ebd2d90fad1dee9dc82ef004a008484293a88eb306fc009877b158a1d5e0f98759239e1d5c01b80f505de50947f7484786da025459347598eb207c48e7477b8ef62f240df477b897206fc0098ac50ef61fda14ec29d14711dee0f98007063e3fec17780ef154a4d94963942289731dec3f284b88f7f1c7466744b9908e06fc009877b179212e42848ac5035e27fc35e93d31b8a19e4374894116320ab4164892f26ca26ac3df8afb14f524be011892e8f7f169c8f182f31fde1efc3e0847b12ca259c4b4896b11e224ac4a38913102649ac6a791df118a05a4040805b194e0e542998fc324152c660d790f7050a014c17987bf935624043df8afb950a28b46148a8093ff19d433b84a1275224be010872a908f004c0df877b06de2c9c03d82bd212a06e40eb8bc9097214245628507235e1e4ca5d8b7121ee33bc856860d0d464f4c02982f3038619e439786e9108e)) (q (ReplayFast.packedGroup 6 0x106c28492d90b2203bc78d92d309a613a401381e705d20bcc10e924701f225944b381b91256251c5ef878127d93d362bc80130c421fb405c829d022647d42838509001a07cc7a68339235211c46f086e70dd21cbc7c185891ebd3e0e53e8a51145e43d453a4f5f8fa225cc4b8891f1642434c54e83038606284a7abc14314213d36284800d0026441c66c80ef0b1e37843798589857a46bc36088988173004c05c92b90b6e141c2c38ac503ce06b417784db1d4502e600987ed0b1218f48fa80b906722b147a68381246e06bc4db92d9136a3d3c3e889b3258225cc376888d14ee285410389cc9e9b004c3f6850906722b14283841b0b9e47d48d48f4d01de163c17092d309d2009c0d692af1d461ba44db8f4fa5b21f444b9897112562c849359297153a47f27a6c5090fda164493d84bd08c63d3401081e7035a0bbc75193a90de53d36013872b0ce619e478e819902460bba05cc507083614242c485cf0c7a004c3f680b9001a3d3c077858f1e9a0ba40f381ed004e00dc27492d29e9b141c1798f4d066e4edc37980251d453d360d78f9527a619e437489b7136a47d44ce8f4d0f713d3e2c88aab05e249ec0f68199006e19e4231872a8173141c20d8509002602e4077858f15863c6c96984e9004e0fac0f381ad05d2088433c4f1ba5e24cd41618fa481731424009859105e22b140f68199033600dc4758f95054a12f404e80b91e392d461fd86a916a1162600985890b764ae477c94048b131424283858901de163c77c8de08b13004c22f850707d6142431e87ed23ea18842c8847109e22f3478d833923963d641c09233158a39343748ef905e6048c3218573136e26844da85890f72258c4af896b161e204c09b838e9e37441c9ff8aab05e21b745634bcda3522f324aec677043e19ca31ec0130fda3c4407a91f50c4215e431e829d05a6044c78d895d240e3cf496c8f4d248e1edc17985930a1230b49f284670046003417582ef03320ce49b287d112e6247c42b825921a53d364b2895f12562c3c5c3926a9e7b29f492790d714e92e1e96c8b869e4f03d47938c2c9e3718f401980310eea004c3f68cc923a23b3628380f50a1248d48c5842f20d20bba687c14b006648d47668642822729ec53990d702250b4e4f682d313c92cbe12c82af06b5044e0898a7a8c7b004c3f68f1101ea47d479e8d0f165e18f419c814b136e268496c87d112e625c44958b21252e3d3c91a93e51e9a124478e463d81ea142404f815b0c7a30b49f2927b08ce125c00682f1033219e2597c0130fda3c4479e803300621dd407a812f0c42141c0e98cc90672462c2c4d1f51342258c4db857903e6162437082ef033a1ba4179819f0cda26d43dc896512be25ac4408b0f10264f343e88b2f071a38cc1158c130bee276c493897e9a1f004c3f68f3d01ea47d478d89b725b2343c19c814b13421f444b9897112562c8494b8f4f1e4e48d27a7c5930b764ae462787bb0a1201d48fe82f303620a2a687c7ed1e2203d4284809f02b605c428382f11556003495c8027033230b424b8d0e9e9b03d461693e524f60ada78dc03300621dd422f8f1b02e23be4a2080269e7b00cc009857302e63c6c00c8f3d28da055416480cb2042142403c4f3d802615cc79bc17301ea056c55592b926823c9e321849127c93c6e01980310eea117c27886430b764ae477c94409e2303d4018836d11d60bc4555850905d6023c95c850726e60034217819b27ca0f3c01183369e0f25549854f039396274c4e8910913913bf601180210e593b7612286e69db3437c3db4eb7a93e28e2251c4a30e550d7e1af803685630ac413b4eb58b4e50ac0b494389d672694707c5a71c1d3936a1082ee90170bcc4054e238b4e388a71ac5a71372388c4bf4e2d8f761ee490c86f123d9383e9d3914d1c1e2842711d513189d353e4f1898f1a9e2722707c7b7189e4e9c37889c89a6734cc94e87d29b5b36b450e8559130936b62ab855d130d360e2d38a189a9f09647a64d3399b647e2692c451089e12642794d0b82d225ea674c2c9256d329e14b8db9268d319e4fc8a35141e26344e382f51069316650489870566276a008c01113e131065308a67144622845324c01a48a48725efcf5f135d2f465078a6714d2299491089c696a30d1c5a84bc99256433c4d74bc58ab2388a5e1ca6d18aa29ba5dfc6e90f8a440a5a8d28b0ed92c1e86689ae95f71f242528abc9533285c9888a10920353e44e748f3855e2f1246ec9e313ce1bac4f447d78fae4a743eb8cdb126120a6157899a8ef719cc3e483df15791d660f992c51fe61b841528471048e1dd23a3c7b50fed1bd610f81b68de7088419b40138a02004a346c2332595004e00989a6886330043e8435b9d3e1eea138cedd1bcd06fe024807da10a0bba009c07d0fe6004a03ec0130fd209c400982c7037e0c54143805300fa1fbc1ad829d1206152c5368a7914f64dd437d8513169e41ca1adc07d002609c43f7829d1206152c16381bf062a0a1c0298b67033e09b41c282cf0862169c28988e111ce2394587880f12ca0d5c3b787b70e0a3bfc4b285a70f761edc2a58cb922c90d5e53a94db1a6109c600987e900fa0d5c90391f506b619943468903053a26d4a4a86f50b4e1edc4b2895f123e2c3c37989d314ea2a1c13886a50cc50d6e3f7801286af06fc5e4807d0026) (ReplayFast.packedGroup 6 0x16243dc895f0a0e2c3c00688db0fa110162849409158502c6042801d016203da1edc9b102f7193436940f78d7a142400987ed158a06bc4ff40b188be4ffa046c085002600742b891f50fda0af47888915011a0ce41b591a90bf613ac07b85cf0cca10144da89b7057a2c644b88b21248e1edc1798593050a0a1c28486430f26195c0588b0281ef004c2fd82bd0a0e11c428491af158a37840f98fc7050a0bbc14381970b0e2c0c0588642811b004c00e8571057a1ecc48a87ed054a0a9c7c28fef063616dc2769063205a0a2404680b11e3a17ec01b92f101ee0f6c233872527e502168fa8013010a0ce4274817b0fda1d620bdc013010a05ec274833923ea1fb4169829d136a26dc1c58b510a5216ec2568e331c222a7412c8965111a215c57088058c8a26ba2ddc6e9246514a64db833923ea0e0401987751d9a164c95c81eb0b7612b43db8e331c22259412c8c5f10520c244728881111a3d2c13985290a2208a457045bb8dd21b82274c17b010a0ce4009801d0ae247d435e87ed136a26dc2748bc91632164c4b98971136636244468b210702411401a823f0b761ee41799027100a002c91b841d1c9a06b4077802709da0f9422445bba58244843768207142913a619c84e924661ba477c80ef1c9a0bcc3dc896512be22045878ac50fa248dc7198e11033e39b2274c45f06720e040e980330bfe03d428387750b761ba438a92b909d24f3c8c586dd05e606743dc819f12ca257c4408b0f0fa238cc7088e6d982626726c4c5ff02963c9a6c3ca4114a2286c4f689d313320c245894bc9963225c459092cc8b774b1c95c8f4e82f7021419c801323ea1fb40bd875906da0dac01b83390a0e11c42dd8509158a0a7c6f081f30dea06720bdc013003a2f243f68571002a02141b5836d067247d435e82f7053e361c4da89b7002a2c644b88b211b121edc2c980370bf613ac2288643098a05ec2c84d8992e62394890803709d6114c1e18d890dda28f45268ed71329362651d8a4b1dae264a6c3c5070a123bbc01b800d08e207cc0ce86711fe52f2600e8013010a0dac1b6833923ea42b416187ed006e16ec3acc9b70cca4b6425689b48b7711c45628aeb0eb21cbc37489b5136e12b63e8897116421ee48f0844b08db0c244cd444ba606284a05bc2591b0d021605b80850b7647d425682d3136a26dc2c4846d08952d4616989b50b124f344b989b3111a2b8437d81431f06284c18489ca95c328445368207139111b60f882e90a12141c0068d891ab2359a202c4eb080a11b496940b7810a16ec8fa80130fda0b4c0e989b5136e162405b844ba40e2c644b993c510ad02de2848ac319b207cc6c4819c810b16ec009801d010a00c405b844b0a120272225c031006a3f4a07bc031006a07c428382f101ee3c6a05bc2c31cd902162b880850fda3c4401b85fb09d6142404e88eb055603bc0bd81cf19de0cdc9d78642810b15c48fa889905861fb415282a71e22073c01b8cef011a2b842fd84eb05e603bc2c386f30c864b1404280b70cca26b44db844b25b20fd44da87b9179225922ddc013003a1af43f68fe116a2004c3f6801d0d7a16ec84581d30a123f52845c5090fda3c442b8809d11d63f4c0bd85870b1a13ac32145bb8b76004a82eca0b13ae3db44c150459396489453b502b925e1bca2ddccc9006e17ec2dd4b5180261fb400e86bd16a23f867f080f71e793f8640281ed05d20bc46c480ef0de619d279bc1f119992d4685681d30d7a15c43f68f37006e17ec2848fd50b7711c427485bb16a24ae27eacfe1205640841ee83e50ce23f540065021a04219da815c675204323fc1744fe19fc219dc339892f276d3f861ee83e5001a362433a8fd581f21caa6c4c8ff1b124eda79bc5ff19923cda00ec0130fe200727e3cfef05c2136c24b85909f0b0bac17480ef01ee42149b24f838fa63d7e5c087b89eaf087c9d44f4f81ea142461693e5085e1b8210cc253041e08641744f4d8102260a79ec0b905e1044e52889ed0226274a5e6c00b1bb902e628481ed1585007600980b9001f00743fa800e8173004c3fa80b896a307ac77c86e4895b1fb400941139626266205cc013017217fc2eb91f5022612b45e6912b23d62d6c4b988f11366269c971944f1892268a43dc2bd10f512b600980b9022617fc2fd854323523f4a089c0130fda02e42ff85d723ea15cc5a8801917be3cf48a181130fae26cc4b9892b24d63d3416484ac9e9b25c45908973125647f491089b09e7b17fc2fd82c3006e0dac7364b51802602e42ff8b51179b141c284858d0b1600345758f59220d2d4600980b90bf61424283858d17992ae64ae8ab90ce502e600987f501710e2e1c58a488cff0964845463d932226540a1898e86bf0d841af44e98a0e14246f0867f0b21044e5278a7b15122a145168a1915022d444f540b98c7a004c3f691f50c4215e405c829d022613a41698f4d0cca3cf42c48b1912e6268c5ef89ad07a24cc27a6c2d30af2188414e81130a0e142400681f31e9a3d641c086e720d2163c7264f4d8a12141c8fa91071ace33642c7872f05e637843748f830f72257c58787d10b134a748ac83471ead13a62bc80130c421fb405c829d022618f48fa8f4d0b9e199479e85070a12003427483390b123d3a274c50915c2163c2c384e895c30bc40f6819b11d62b8415244e98a0e)))) (q (q (ReplayFast.packedGroup 6 0xd42648463098a2f8c8ba90090d410fc62838509001e1abc2c4879319de18f433b83e522e90c5e1198509001e141c1f8800d0b7619fc35b84430ee64c9412082e9062a0c5c0db467f84661fbc1f885bb0e4a141c28484f5082e02e22ddc00f0a0e14241f8800d04661fbc35787590ef60adc5c484430972317c07783f50e5e1dcc9928241035a0ba401382f307ca2f2433986e90b7629045288a6b13a62a244cc805d11f116ee8f483210b7628c451a8a3f192e34c22ddccc30b7634044b2895f11ca22044788b0f17d21a3433f8a4526e226246f389c28cff178ca29867f13191a369c494868b77477452789eb132e2fac4e84321864228ea1f8c509001e33247368ac286432994525906d150108ce2808321006a00cc119800f0b761adc2068b9709860fc4562800b173e4402055ca3b14ca292c50a893113ce2734055899287e30c840078035006616ec35b8b9709861d842c481b9081a08cc2848507001a3cf488083f109421a3440b87f695f72904535879b950e2a0c8f28a8884d728dc1358a608d1b330c4db865f133a26c432393c51162268444588291e49197e4f18f4f0cbd050648088dd04b2197c4d886470dd622c45268a67142e25c40a0465f9422475c4148c028b7737141908233001e197c2c985c10b761424332924d24821edc64c896712be24dc587868d082200342c382eb05e234ac0ea819b079e330c8b08eff282e31c47a48a3a8d1b08cc2dd800f0b82493492086650b261edc4b389470a12141c0068587173a0bac17882f303aa066c350872f22d64f9a2e0cd230b8212ea32fc3210466003c28488890a0e00341f7868d0e4a197c3cd9191098a12947f78f848f37493492087250cca003c79e8b9d1f0a330c1798fef1c5a118c252896712be134c4a38b0f22c23bfc3c08de10e664e7a32fc233001e0c84444924d2482326439286650a0e0fbc284800d0cbe464426284a50b2203bc01381e705d20bcc9db8e2d01f2257c0e48b0f22ce330c8b090d5282d197e9269241193219940078f3d173a330c4ce879b1c6209648ed896522ce247c42b86470cbe28ec49ace1314511e6e3328b9d133a490464c93c7134a2a641e8834725fe1f42346c00f064222242848233001a0fbc49a9191098a2bec2c88bbf006632ec0be86e919e63c9c34a80190f561eb406982a513621a343cd8f4f086e3d5e4e389cf138226fc71891049e9f272412c89e29e4f16243e28cee926b08cc49a8bbf863e3e1249ac321006614240078889001a3cf40508f27003208cc1f78f4f0e5e1324261859115f603bc67986e902fa1eac06589b10d1a1e6c5df893511e236c44cd825910ed3d3e19080330a12003c444800d1e7a02846618f27003208cc35081b919de0bcc191817d00f21eac06589b1179231144b189b71e3b1ccc78e4f3d83922f8c65e82a509924e52793c00f0a120c84006823307de162432b869919de130c3e28afa9e3b269454c899d068e4f1421848898a121d8444443b5876a270278dccc91f4e00da190c3210fed2e2634e8699048a1dca05cc00f001a0fbc68a87731e7a02e499280ef0b1e0ba42528b889cdb39b46b34f11882e3b3698f8e6d8ec600da190c5bb064138963998a3a9bc338945354b638e6626da37ac6472a010c86119800f0a122d8c37a86b70a0e0034221877301724c9417483211ff606da221c69b038e066c221803698bf1adc7ed81c918bd1bd60078b630a1208cc27a8507082e0fbc0068d150ee63cf405c93250b1e2bec7fd86f49a2b1a8498f819b088531a60e48be318bf32f4152877305863dfa346c68d170f26c44db893d8e6626ca346c9a1135626c46618dc5136e26cc4d3887716fa2e1c49e89728b8316fc55e8ac10b822a940f5868c985b330c6164ae19986291c53a8ae113c531165048a0b141e286c4de89d71306178c5f54c2d946228d45208ae113b52f2677f9359139d2b862f18ae0970f291c53a91d713c631144c74b639a2a1c5c23587c916c616425bac7190f912d465048a99942228543238a9890ef276c4f089d913ce278c323887695c32dd40a049ffa1b228a246dca4714ea475c29648038d3a42ec34c42338a0208cc3fb477b8d5e51e44ff4759882e14a45784233801e1abc1198033006a162431e840d22e6130c88083e5158a2af467746578992131434c463d8a12141c3c98f948b131a6c266869c89d340848b786728467003c35784e90b120f3411945898d5e16ec15b80ef164619cc2c487c884671c44585863d0f8e23fc11986e48c7b1c4473386730b130f9455e44e9801e1abc2dd8589079a13a22ddd3af1581162628482b701de2c8c33a86730ef64954294c7930d390ade2c88c8909260ada274c7111616200c33944ad8612117a007c00f0fce004a22fc665240e1f0463489ac88970c244d0442f86c200da202d4a1144d00767d282a6801f1404009800f00261fd400e40f78c7a265a00ec0130fe2004c00e87ed016326d4046c9b7010b26b4a6189ae803b0074042808d016203dc00987ed085e10142258fef0e5a0084a188f56889716dc2358c2d1eb20e0411f86e6885f117c2028715257244640f886dd185a0e02202d233258e501c1c092b90a1210bc61640b1811a02148fa80b11f0a0bcc18f8fef05a626d420289ad248e257c58789b7170e112a202c9b50a12101437489b705a6) (q (ReplayFast.packedGroup 6 0x1a6434e872f032e066c17782f3063a2bcc4db87ff99861f444b88b211c5a26d23abcac5043246a403c87eb001e1acc05583610a02330c07a83b500160ce433f82ef0332066c34e869b07ea105c39787570cbe26ac3e8897116421ffc75986d78dae28fa3ffc65f1112383c6168a088eaf002c35987bf0f163a8a33fcd2b1912189e0118d28876b2b1403c87eb001e1acc10c83390eae1d546fa81f31aaa16fc34d83f50dc203bc05591a903721ba438582ef06c20bcc28083b5148229ac50d89d313da2a2453a882904b2169c3ff94e8876b330c55b83b50cfe152476382ad0dae1edc7c1896512d6223440988650bc6189c1c78a0a8daf29a42a58a4e8cff330c33f87b71f0625948eb88e511022234289851110ca178c4ee89c30dae282a432ca0f10ca278233fc67f149d2ade6619371156e29a451f854b0cfd2ade3dc8f832712259444685e3141e21967e889c68cff330c8ee89eb13a228642968bf91fa119f65088ae114c1197e66189d3150629d4323867c846726c437589b280f301e410c8339001e2b1400582330cbe0d7428085bf10ca1abc35b92a90e4a16ec33f8b670356065c0cc82ef2232163c2c38c5e90cb003c2df8501198600d40198589032e2d9c55b867f081a2e5c39784c322020f0c4328ad3859624ea33fccc3249a19fc920925f24324e2464c86470e661f4405b8f56956f1404661800f1f2a19dc8b984b907861cbc432d1e915f647a48f387d112e62394478930f0d1a08bca0685e31a4116fe23885be8deb191c39984e48cff330c332924d248232643db895f22ce2c3c33f87d10fa60f449d98de08cbf08cc5628079006a00cc10c800f070207242e085890d5e1adc2808dc50b7e199492689a5248232649b687b712ca257c4728b0f0a220f4433f45bf8ec22baa119c7ef04322b1400782330a02001c03c803500660ce41c081c90b121a8c35786b7003237142e085bf01de0b94170858702fa06743e4819f0f561eb4374821f05523f2c39481b700f6034c24e80530cbe1cbc26883f5134a1bd45178a8314ea0f443238ab08deb38346e286f50c8e1ccc5aa8a2a8deb0c5c74c93e08cbf197c5438a830dea29d232fcdc50cbe1e5c6c887a11b1a2d5450f465f935a1f444b9891f11e2198c32393e08b7f16fc2c845c1899213145f145bf8b7e2b0455e811383ce0bba03cc079001e044c35786b704322b148d4800b000e0ce42e081410cca493492085011986371420b8c99134a4c7c35080f503360bbc1798e2d1f06259477f9417123e23941e888a126a5170600781130d6e1abc562800b000e08640f985011e2203d417790690d26067410e81b71f8e501a089c21900f2003c05583610fed02ae4018b3b15de1a6a03cc2190672003c2848ac5001646a42808cc30466050405586af0d6e006420b931f0d420d8407a8155029606e40cd82ef134a0bcc191831f00f21eac06589b1188a2f244b18f1d022502ae10c800f158a08cc0a0869b16760d8407a80aa8283091c3b940ab801e08645628501001608cc5c4841707ea46a419c81b903360bbc179831f157a16fc15b859108aa26dc66189a50cbe02ac49d82ad028226c4323899d09ca38c43998259149a3bfc6cc886482832374480814113620964362941a8157330c5e480ab0e661bac32384e58da24f8c3e84233a28e07a40f987c9156e0bba10cc50104661fac284800f0d66170401980350eb616245cb8699082200343c98d670392066c67782f101de1fcc17983f50d66086465786e90e4e1bcc4db8cc31b8a2224716896512be23944788b0f11b627fc4a0805305120b242728a4514462784659898c89cb169c83684e493ff28c451a8a0916fa276a4a0cdc50f36144c28a83d12791222666191dd14d2293c50c89eb20ae14b23cdc941148d17063f987eb0a12003c3598ac500162ea422180370eaa03d455582eb05e206640cd869d082e1704011812b1911170619b83cf07e20b2424dc09f15a50fc67578c9a86430ef400642338a0208ca18bca6514fe27fc5374233801e08cc3f78509062e0c841f885c1158a126c2c486b70b76161c175449b80162e7c3f78cef22ea126c2dd863d881a44022ddcbeb24990fc601a90e30d5e16241f884a30cea19cc0cb849f03ee3f021f8c7611ace36bc208800c86430c5c00782330fde438c28483f1094616ec190800b0c7a1adc926841717d6345417482410ee518f600787ef21c6128c2dd84430ee6356412082e9062a06da190c3f1001e08cc3f78509062e438c25185bb0cca164c00683210d6e3714926924119321edc4af896922ce2c3c489867f07a228c451a8a3d275a3eba190c66517120fd42048dc5249a0c849208c99177e31da2ddc6af0cea19cc5c483b7093e00348ba8d0487e30c5c00782330fde0fc425d8f1a87e33c6c3899412862f08cc00785090fde0c5c01980351112141c00683f10e4a16ec2c880ef192e1adc2068b970b1218f479e872f0f2633bc1e18cc316ce0bcc7bf8a4114d648043cd4f7f8cca3c9c4da8c991c5a191c4b288571e9f10dc4cd4f2794ca292c5409219254a279a64bc7ef0e4a49341f78beb19de0ba40f3802718bf129426184bf0d412fae9208c990cca0bcc7168bbf92be459c587867f07a228c451a8a3d212e28ea33fca1f144628ac84b8a288c7b16246779175094a130c25f86988b77) (ReplayFast.packedGroup 6 0x269428889ad29c21efe63889a28ef703bc17093648e1f197c01b800f03da1da434c8415014216245cb801903361f8c32b85bb0e1e1efc0778cf30ef605f43d780c88f7f164469582ee8ef703bc679817d01951c3e2bb8c648cbf07b4007800d0c1602ac89180368c171da420886988b771f9c0f6458da0fa278a1dac88d11e507b607c87f303d9086601883b483db01e40f680f502b2323410c43f1984a1f3a10cc07903da056430580f9001e0fc401880330ee6002c10c8f0d08850fc603c902903db01e400783f10a0e142428081ed001a16fc30e41ed8b1a1404283800f0bf607b456243f181f21fbc03c800f07e21abc35b85070a1214042c6800d03da0fcc2fd819b0b760bba1f8c079001e13bc01b80ab03ce417a07cc0790bae003c07c86b30fd613bc562800700162ea401b85ff0c1603d40ac81571a320bc48838443197a0bcc0ea819903361cbc34e83f5082e197c7f783f10f7e0b248f4870f0cfa2a0c8b58a888cbf330c3878a4114a229ac9008a890cbe1d5e10d88ef0a591c3e66187cf12e22c8436b8e2d0f721ba46fc46d78dae22222eaca19068e27aa2c3c52d13b913be26584cf0d3103e603c800f01f21424562800b0a0216340f6803102b2441c3b984431e1a3452253c52d149907b601b81ed05e202ac12386b7082e355a220c7bb0df647821dacc3b05e108ee1db8ddc847308ec11c869a83cf08f4120869a81f301e400783f3006a00cc562858d0392410a05cc7b7136901e603c87f100f21fd405c40c794a2274c4f68be1133102e6562800b001e01e405c8441006a00cc3f680c70d5e4aa439280f903ce0ed47f78f850702170415e8591050a0a1c0d58a8a876b118c5b541e7801e01e405c8033006a2b1407c80c70d6e1abc351850108821fb40f381c90b8216441da833905ca06740cf89b5136e26942c384ef1c6219942538e0b153a259448f8ae1156d161e4d389b5136e1e843e8897312e2247c590924723c2129c81289cc894f19944b892ff16420f4454e8a06876b0724171c7ad0549079e0078079017200cc01a8ac501f21fb422080c70d5e1c9400592a90d6e14042538381076a079c626819d05c6164426284c90d41079e17482eb03ce03bc2c78b6b004d0ed62bc81b9033633bc17880ef076903e695c858703ce4ebc1778381043a072407c40c78a022b140058007001e01e405c8441006a00cc3f685790b12195c0dc81c9032e066c1c082f119de03bc2c380c70ef640ac33a40c7894e1c9406383ef076a2dac7f743b5973a0bcc3328cc3136a1ee44af8b0f12ca223448f833703f61c3c1da875709de1754a6392488eaf1ee44b3893712ca247c4d288650b6216bc4d68dd524910ed63dc895f161e0ed43ff84ee8e1f2e7438743b599861d5c1da89a4818f15c420684eb0f66431432180c700292b9e7128a3c95c31e5c3318d8c8e1f2b9c4d245b794822dfc52844418b7e2b1205cc0790fe202e219ac1eb0e1e1b8205cc0790fea02e210cc00b000e00c41b087731a2902e62808ac5001608640078ae10d6e105c05c8441066a00c407a877305de066c3504441832e066457786a081731404562800b001e2b8435b8417043201e43f686af0cca1a8c00382f301720cd401887731a2a1a845f183390372330c4d289b50f72259448f888d15ce3fbc22085b71b112b9e3ab8e3109de2b9c5b7924881730bcc2808ac50016003c57086b7082e01e43f682190d5e1c9433286a3000e067c0cb821d0d424ae43978141017231a42698cc3136a1ee44b2896712be247c4a38b0f0f022a1c8ac8ab695c32b1410c800f15c22bec19a803101ea1dcc177819b0d352bee0cb81990d362bbe0a082e895c3003c03c8501158a002c10c8b89082e15c43d980070fda2b845778fef063a09f47f185b709da0cd48ad8c8508a52bbe33282f300162e2420b8007189a0cd4018877308861a6c7ed83390372330c4da87570f7238c44b2888d136e2b9e4d88733133a3f4450b4ae180f215c400580070fda003c3bd902b0cea19cc0d693b708664ae40918642956f26943e884ef126b409449a48658eae26b4573893115051ffe66191590baa29049398c71145d17563e6916089df383453a43b5a2b2269c4d6910f134508660078ac5000e002c1da86b70a02105c766800f00f22b141da85010d6e1abc3f68219235207cc00380f506c20bbc17990690e5e1a4c2ea819d1f8e0c6ca1143b5801e01e43f68ac5043207cc28080ab06da03d417782f3076a1cbc2778cc3067226d43abc9ad136e1f444b889b316421bec3dc45d58296055419c80190baa15cc68793d70195175666189b51b0e1f444b889b316421ee437d8a37148e27244f18b13131d13be00782190156052c280800b000e1d6480d85711fe619d43398585032e190c219869c876b07cc10c80ab01ea0bbc0a5850100162bac34c869b20d2161420b81970cee15c416fc4330c8508666648e6c80f3003c03c86b304322b145d482df006616240e487f307010b7e1da800f00f21acc5628ba900161fac10c8339015646a41b080f50a021d5c43283f5082e175455b82df1fde0c6c7e384ef04a61ffc34b87948fff0bcc661869b0e5e067413e87ff127629045288a6b240227b454489990b4e020461a8bbc956f001c177819926ca008c9568c888bab1efc15b81af0baa04a494a48658d66))) (q (q (ReplayFast.packedGroup 6 0x1741ad4c8f9a4240525e0c89724d11c7e38f87948d5b1ab434c4ba79d7a4f7c7f34b8d8336073258aca351412270473d898685f746c48e141db91ca48444728e391c0a19540ed87fb09be216c5e042dd945a1dec53941db8ff6200440f885303b60bec07282dc95eb3cbc5908b111af63bec1e58807104620f47b982971e32020c03045e187fe1782377c24f0dde1e0a242c7830f0212147e14acd811e32ba2f0c5e10a592a6e0b48984924734544c348dd91ba21da401ca35153629822dfc501035613ec0079123048613ec007876b006200d4562869b0d6e16fa34fca85236a27a232fca1913ae0984505860d8f5252522f2c5e51e69182686591ba87ef1abc40141ab959a18241fb8e250c1a367c0d5460f8a96269a306c4fb001e1d9c0e5865f0d3506ae30489a7121213ec2eb86090c1a183c11183f715ea1d9c00787e50fd21f8c712869f0cf606ac5078a1713ae169c3d4826112460fd429688ef0cb637ac10d8a10924736bc4018a110d6e232e8878a06835726cc27d800f044626ac2d38b2512ca25a447288f1122642a44628c050c5e18c41e189a309a6136488081690d6e0fd40d5852d0a5e00e43d48c808d3f27e450089ef13ea4d2c66088cb07ea14b447788f116222c844878b150d3d232e5008daf100627ec35b89f107a2374460248118f5639923cec9eb27122c9234fc9f91402280c9a58fcd2152231431784831aca1a7c75d43f78fd20fda0d5c76b174e06aa1fbc7e507ed1a7e2d38fcd118a20ac185881e8b5327cc6478a3e8b4b2d3c85443f78c1213ec00785a507ee2e7407785d70b5232342dd91e9133e268485c89a68b5326c44d2899f0d46175c6cf876b0b510fde2d283f71365169627d800f0ed61abc705869a87ef26c471284fb01de003c30485a507ee38346e243f789f6003c30480ef1c4a169464685d707ee16ec4cf89a7217228444eb89830c8e2fda1fbcc8d133e269c1fb8a071422275c1e886470dd609843d484dc87ef26b44ce864704c20fdc4d145a59b3e1dac2eb85a50d6e267c2d4d0fd21e626844ce89a727560cec41487a919061e741fa8891171a1a7a2d2c7e3134619944cf85a5114231044e48a7309c247b474d45a5901e259ca2189b487ef1bac45083d11246247426e88111196244c4a187a917da27842d285a907ee4362712c4fb134938362dd91e8991b0af47ee43f789c20fdc5ea8c8d0c692ade55b89f89c17071c56244a79456108c2534de1a75a28f26eaca63146a288c7948a449883310451a4d998a2628d26c4c031006a02ac8e14d8786ea4caa6abc6fb139d353e4da8d2d8df626ca695c6b112b934a6a4181510fc134863768967126e34f268ac16905663ea2642cc8513f905860b08d6489134ff4771915c89071224241862e9a1f2a043238a729a0b29147fb8a6099933af47bb9114995f0aec1534c978032032264acb23004e1f2410e8674991b058c7e14c8593960bfc53d4c698cae3214339892f15712d5659092dd13692ade4f08c95141d25565aa89ab12aa257c4b58ab7112a204c86e83091a5a059c4c04c658676267a630c1c30399317e94a831b04220bba622c99d236a267a61dc3bd0d3130b64da8b9d25ba259c4a38937293a4f9a614cea90f01309620b869897f31da472b4b7f950a2dfc50b4beb8f023aa44d54be198c234925edcfa505552f46a218b1313dd2f261ba87e0977f27a44e78bbd86122cba5cfc3091f5a09641578e9e90df247c3b745ab89c224344a18e410c6a18dc5ea85e50b55059e18491ab27aa2d940b38187007a21ba4aad30b162625548704b7f932a27a45338a4d1402229e45390da96d730c431a4ab7a1e625944b5888110262adc86e4b5596aa27bc7d889bc96ab2c4c879896512d62204409902321b92c4ea218fad13752bee5538a7f185226ca577c9b313622b8639889ae956f0c241394a938ec251d24a0c417100524d65788ddd036600941f54889949e21344cb48658cae0ef440147ffa32a25323cdc9f513e627547b689808cff417450444438dd219cc33240f58ec61b9a077c00f03da03bc019860f06e603d43f487e123861f9c3f187e50e5e1424221800b05d60bc428082f30cfe07540cc819b063a0f3c24d85bb0592105c144869d00a61a8c357870f147628fc8b58a368e1f19943cd894111ce2394407894712ca4f9c83289b4888703d41b9821881df07b43f281ed001e110c0778ac503923d5484a87ad0d35197e3d68fdc88871fa40f640ef83da003c07786090c1a110c35b8ac50b7f002c01b84170ed6355a221c1ed01de18340078443158916ee164893a888700dc56f876b088506ae3b5800d08121a62077c5bb03da003c38785090cbe1a8c35786b700322b14005803725521da42df87e30fc21eac3d686650e4a140405080ef05c21efc06889ad035626923dfd42d02f906ae00785bf03da1da464d819f032e06640d586a105de446425f84c505e612944da859317b624d2170cdc50032374c3df40ef9b8a006407782e102fa034402482870f7f26d44d989b10f7e28dc5088d4f14c11efe4d287bf2792169c4508a9317a11dee32391048e1f0dc4891465f801e197c0f680370ed216245cb81971f2a16ec32f8037001e07b43b48699082a2e5c6e287e10b12066c0cb87e30b7e195c387877b0b220bbc2c982f30cca26d43e0896511ca) (ReplayFast.packedGroup 6 0x34a549c2871fe201c45ca49558c42149c52f8d6f0b2e30e246eca1b0c42149c0778a4114be35bc2ca8c388eff1abc2c4917a8e1f34dc5c093608d972234087469f93aa42244dc465f8fb61f740ad460b83721a3a09ac13502660a5a2dfca4116de29d225dc6470dd647c45f441678fce059a251c9d71422260c1308d2088d740d44b289b1135a268c18bc91f11410bee7fc89b085c703bc4cf42dd8ece2f220b6c131020605b216dc7011e75076e94f89ba8357191c508416789f606ac2df800f02ce1d7c0ed8daf05ba0bec28082da85bb13ec007840d05c50b6e27d800f02ce1d7c0ed86af0d361fa43f180ef0b7e07340cd81970dc219dc37483c305b628245058a0f143227bc8548b4f1b4d0b6e0ed84fb001e1abc0b3875f1b5e03bc0d5850705b6105c34d85bf039a065c33b83c303361b8437487e90fc60b7469385a9136a4db4170c5a923d231ba16ec1db09f6003c35781670ebe36bc07781ab2386141c16d84170d3616fc0e681970cee10d43d982ad0786066c3708ef90dd246342c287e906f2052c78081b906721f8c197812d00a626d416e82e126e24d2c94f89ab1f6223e44e042e18a2e269216ec8e111ca2aa44b2944305c1076e28084fb01de16fc0d5800f02ce470c3af87e90fc61f9416e83790a0e0ce40ed86b70d3606e418b9235231611ac284819b032e1b84374872d004208849b280ef21e626844da84a326964e2472f8e24894726d425189651625128e446869e862f438c25d8e1d0dc10b768e182fb06ee11c469194651525076e3f184fb0356003c0b3875f0fd203bc8e1850706721b0c3f285bf0af20b6c8728379082e052c36586990f561eb47a3801901a2001c0cd8197231a16a43708c9b08d61ba44da872d03f626844d585a712c625520b3c50109f6003c3f181670d5e1f9463480ef0b7e0b740ed87e903ae14247ed8769062e0ddc5628cbd03924d041e7859321c6128c33983c3136a4d844b288e526f1076e27d800f02ce1abc07787e303561f9416d87e903b6164c90c82b701aa182c5048d83141d182e92f934b136a4e2437691b483b713ec00787e30fca059c3578ac50fd203bc0ed86e9088619d41e1819f035e182c5048a0b141e286450a8a170a96407a305c9b525824d848908231a74a25920edc1ab09f6003c3f285bf02ce0b7416d83170fd204bc35780ef0fc615e41188a091416283c50c8a1513de285c4eb865f0f52152c6d38261203e086c4b2895f0786243444a877f03b626f2118c4fb001e1f8c3f281670d5e0b7456281830fd21964077867b134a26d43db896512d62394440888d1026182c1188d270efe47a45bf89b10786407a118d0f3133a0cec41489a713361ea41188fd08c1727e44fa89d521520f0c33b877f033e428c4dd43178d5e2e5c57683f685bb059c16e82e389f6003c357860b0b122bc4284879285bb13ec00781670d5e141c284875885b713ec077800f0fd22fe20b3c501062e1fa43f184fb01de003c17187dd158a059c0e48cbd079e01ec04789b523d251340fcc96510963e5a0b3c7e309f64dbc27d80ef0fc60c5c3f487e50cca237428482e30fba003c0fc86b703560b740b385bb23d226ac54c82db0f5e3f8c4da935d12ca25a447289130a220f0c22984d31a1618da0b3c4fb01de1f8c3f2866505ba0c5c3f488dd0a120b8c3ee81f9001e06ac2bc90f30e1e035454c893b055a26cc5aa89a7136a267c454935d05f2266c4af8f4b1d4222544d5899d0676183466493ab02cd2a66019809f0936056c01181251911237646e8a088e1f199462289b485c713ec00781f90d6e1f9418b87e900661f8c07781ab0fc20ce41bb81510a0e142434d81b90f261c3c2c9934b1912008c9219365134226d44ce944d1d4a0b8a387c66505ba1c3c46eca0f142a27bc50886470cbd1c3e33282dd0d6e1c3c2dd91e9002a326c4da87af26ba259447285110a260f0c02984530516490c279470f96aa222c34fc2e1133a0b8e41488dd134d0b864ea8cc11fa226ea16eca31147e28ec4f989db146e1ea4130864721d107e63f187e5062e1fa401984fb001e16fc0d582e10fba141c284800d082e0b749b781f885bb072417188ac83f31cbc07786651c162a646e28e0d001e1a7c6f5833b05ba30b406a84550b22438c0fc91530e1e1a740dc879310ee2d54712c9a71052222c46ec7a91ad921de95693648e1f1cbc54c8b9d0f5a1a4c0ce81b7050e014c38782f913690ef61de84168d3f21dc4f4429386760abc14942dd8cca1a7c33288dd236a0b745404e0b947e28f451b8de11c4a2872616c66518590b863f283170fd200cc3f184fb001e06ac3f0837702aa141c284841700321a8434c87930f561eb4a368c9b05c10c5e2808e0b09f6003c2df87dd062e232635b8b96862f13ec07785bf1c161fa41bc87dd0fca1f8c00781ab0a0e142401b800d039217045f1858907ea1eac3d68019055238c487181f922a606740db828700a6164c6e289a50a26239c472880f1192259418b92dd281629cc4508a849c631644a7981192119389635591449c1b28044fd8a0318e227c2705c4fb001e16fc0d590b10fc137ae4f082611b8a29144f08a6514c2200c3d486471e4134865058a150f52348478c4d9f948a27845328a0f131a29843d48261109a34863238ee09a2b28c44f989db19ca507c3d48f74995f)) (q (ReplayFast.packedGroup 6 0x286c5048a0b141a16ec50383d1215223844728b0f1c612de63cd80ef00f21fac3f88cc10fe635bc13680a31cae09ac50c89d71436283433f879d91e225cc718426b814647a466181690c62242c587826b14a22de44ee426b82d2028c8f4863112162c3c4868b21121e23941358c3913b627b44f58b2d1af63bec7c78b428f371fac3f980790fe239942dd8cc30b52395c3cd89991302260c4c49231132d1e6e2d491e9151a330c72d826b0f362a2450d89ed140a169c86d82610cb622a23cdc5a90bc62d0c4b9897111e22c843cd867f1eda1e7272dca4f2646294450589f512c6396a732c7f100f21acc3f987eb1cca29ac5448a410b4e369a732ce191b8a330c4d58a8d0bc62d0c4b9897111e22c8429683f51bea2674a268d0f052a280a70ccdc5149e291c9918a31143e46e4a1f4da78b7e286c50291f7169e2c926aec6e90f7135062ce89a8835724c41a381aa9a77275c7fe89ea99cb0bbc17481511eb1311619c82e915192ac666189db146229046728a331f322c243e84a8d9c3234ec97e49239aba27aa46ecd6d25560a6a3aecd4115111c7652a8a5d0de2296238dc95714851b5e7b485150b0f28b41e88a7289330f4455842e78b3a4bb207cc9df068e283203cc079035e37e407c878b0d5903e61fa87f100f206bc6fc871d0e361ba43598b7105920af41568af31752002c3f987e50f16447c0dc819b01f213e469c40f9998603e403889b705164a545b082f31a6e25c459082e18f7226d207cc67707862bc48b982e1135647a4661849901f24a540748cc11ade014c17383390fa625cc4bb88e5109623c448985190b0e19fc4918ba2893347a466185a91d7634ec24c8d6d13ae27ac8a8897e8933330c445888d164225cc83991dd1a6d0b868f483c3151229ac4f68a4114a2266446e85a705c101e6359849900121fc4622807916be0af436b8daf223e3f6c20983b70822072c2bb80190ce600dc74c87268daf1fc424c878b1cc901e624c86d70826126436b83b70d6619cc3c5911f039a00c40dc87270dd219dc3f587e507ea3acc62287f10fe6369c76382ad059209f4140861902fe2a3403c8e57136a16a42d390731d361d744b24a8d9b8a330c2e589b7025a03545468a4f148a282c4ee905b14851b5e35986d69b4f1fc435984991d6631142bb87af1b8a1f9466187eb00121fcc33980190dd21c9c38e878b00d61d4488f81cd00620284064815d0a0e33046b789ab0c6224344858b21161e34dc5448a411b4e2812759c4090dad311627e8498974726245228c0914152a364d485eb0a5a23bc47888af12e615fc47d8b7b13b616744f548fb943216745044795988a293a3aeccc3111a23c43ad898113e232cc4fa475b9a7635b236bcba30d59126654686b3001a23ec3f987eb0fe213fc025804f0dae1c9c013867307ca126475987950eb61d7420b90a09d672d7c15e8577050e3b8c42383328daf1fc43f586b3001a13fc2848cc1151a1f946b7804f0fe6008c36b86ad0d3a26ac397875d0f1607343398b2703ae0fac19c8d27136e1f544bb89130c6226d481c8ea9941205a44c346d78fe21fac359800d09fe142466085cb151a1f946b78051009e012c3f983f51d663aa434b8ee302fe47a4096831d1dba0a2415682bd1d3616a436b8a8914363af45354ee3859216ec3df8c969dbb33042e58d6f02fe47a4096827d1aee15dc5cb81cb0b521b5c766ca89143629ac4f68ebd94a225544cc46d7998652ac36b4eb387ea1fc43f586b3001a13fc2848cc1151a1f946b78051009e012c0198031082e349c8f48eb3039a2d7c15e8b27086a0a1c19c8bc905e61ba44db925d0fa625cc4b888f1164214b43de8a4e9d7727d44f9906d14053ace3f88d2723d21fac66085cb0fca35bc35988fb0fe61a6c58187550f1637e433983c3086a395c763827d025a4ee40ae85a91ba337443184ea98d3616243ae80369d3f1e8c7788973111a0a6c88893469d3727844eb89ed13d625fc72d89d485cf0c741734e6d8f461f444b9897711ca244c28c8a091466261c0b490a49ccb1acc339875d0eb623ec1db83dd07be00dc34e8019004e07345af82bd285a39b42818e649cdb023c7364e99811e05bc736c06b0191399627e83dd0aed395e3f889aa8f2b1a6c3ca8239039939067d8932f1e9538c64b288fd17ea165c2bf857d1c4b1edc3dd8481020e45921dacb7b068e0ed44b94e0d93c217744ef4e0b9c9a0e026f5c9c7141e27841a388f29b0727e44f88de91401358604087a90aa63e2a691c56f01a6033c29281251e291bf637e90609a43024c6e9439d98320e746ed4599832e36ca0b2c59902c9333e57c87831fd2080c8774cc98a061e4c1424cc199fe29745348595147d326e6d68a230ab62632300c5951e1d10f621e801883ff18040ff4c899e3e194c3844205840a0974384865511611f1e029894c87c73bdc03787c71dc60f8c2924baf816a0f3c5d7894c98df16542884c4593ba27d48da8a0a88ef195c23b4c2d9c3a3b72404c809118214c42968c810002100a5fcc40907ba11325c7c0271646333a30eca3f149e29742ca8b8e8c2f185c0b3861c97d32fa428944e7881a139c2264be999fe165452e438b871629425e4c6b10ce52e560d78b6f89fa4a8a5aac071057a2d7c14482870cde04ac2924b13858e3582576c019153301c4164856f22be) (ReplayFast.packedGroup 6 0x1fac75d80b5060a23944b287bb041a0bcc2a488e111362c3c0778287084e33a43ce871d0d6a15f422d8c770d8e28447c787d48f3b1acc29d8df48d6b522c50a442791ca2594588890d148e2e8ca2b806b00ca0c8452543358d661fcc03c87f10ffe3b1c3f58ebb016a0c142a48335148e109c077851117d20f440298a1f050e16ec1798c1f1745109ea1f8969122638642dd8ba2866b1acc3f980790fe21ffc76387eb1d7602d4182854919d21594288833501de1ad41e88a11131e109c52a46b5940e2614510842782d23da43188053121a202c1434335866a0f4450389851672502a19aca11131e2ce494d43058a9229a450c8a4f19d215944cb858704d705a46e840b580f21fac75d86b31d8e15243f287ff0fe21fcc13585bb016a29a450c8a3f151229cc51685870f42327447088e716222c3c476889b101e2434744852d0c5e280c1fa842701de37d452e8d0f15021f3c2be86c70cc102d613585bb0a4e01e43f58ebb0fca1ffc3f887f3135602d452085bf1b4e327407788e111ca297c44d89650afa1edc22a86e91cde1d7205ac7f300f21fc43ff8ec70a923aec13589ab0146149c33d87a1016a25944af896911ca23c458789131c2e34c45a1823506720c144ff8baf164d0c1671e86310f4214b485485130846042c40483471ce902d63d086b30fe601e43f887ff1d8e152475d87eb04d616ec4d580b525ba37d41fa8335287a4a6c87c830514110cd64fd89f113e60c161e88b73193902d635987ff00f23aec3dd82f30fe21f94763854904d626ac143805300d6019405a8321060a3992190cdf50eaa35541908d52860b1e84293851317e2079447083f506722c3c5938f1484d7149c03c87eb1d761acc76385490fca1ffc3f887f30aee1e74449826b141e278453587a121f227e475f830512ca23943e38d98860b1fc403c8a610d661ffc3db8c770dd229947d387550d6a211c5cb426b8d661fcc03c87f10ffe1f943f58ec70a923aec3ce889304da09ac4c18a1113ae286c50487a1127e18c41828eb912ca25cc3db87bb1cb21c148b2426b8fe601e43f887ff0fca1fac76385491d761e74293833504d625fa19ac6b30fe601e43f887ff0fca1fac76385491d761e7444983350c6205a44cc898712963afe0e490c10549252e3d08047129a2c9c029833903c90cd63f885271d8e3aec2bb80790a921f943ff890f121a23945908b25127e29d45208a0518ee144c54180530eaa1ad419a92df051124fe4858b0f121a2c843dd8b4305e60ce414283cf164e065c0234893932e29a450c89eb147e2a240b487a10c62243c47288f10a2614b402983f505120a1c456894a8f3b149c3ce89971d7e28623cec7a9051a149c13689ab1126286c33f879d141a23c407789731a6d224e4498999127e2902449cedd16fa224c4c34efb9df6265a766ca51141627745d18b3d16f53aee3f889ab1d8e157c4d387f313421acc13687f30fe21ffc76387e50fd641bc2af84fb1d7635bc2a489b71d9a342c3184ecd8f42243c48588f1161e1f4c19c8b2700f63e644d44ebb8a923b344d58d6f0a9226a475d8a0b13ba2e8c786cb3d20b13aee6618d6f0f3a3c34478852d07ea3c544bb89130c6205a475d897e9e2b330c3e78f118e5e1a62786c90f12e618c45be816912fd1e7650c898313ae1e745f74efb94323afc4f54c259876195c61247ff8ffe13ec3f587f1135226ac2cb89b49cb72914527859714851ffe72d87eb0d662d7c3f88cc10ffe15a42dd8ee38a0e2b140e48db28fff1fc472d82bd0fd646bc6604047929a011c3ff4edd99c62df275fca8923ba338c5bd4e5b8fca1fac72d89b49d7b2c3c82c4e5b9cb63af472b85971d7e3b723c8c6990f22114276ece571d8e0b243f984fb14be277c521898b141a154c75d4ebf89f2396a75ec7f30fe2396c4d589b7134226742af856f0a92269c75dcb7d0bc625cc759c8f117de25ea74cc5971351396e3f284ae9b3f26945bcc59513512bd66cf89f8895f1fac064c6b3019233a400a87f100f21fcc72b8af519822de42578a1b148226642ac81690f362c943db8a050dd21d743aa86e1124707cc547479b948225944b488e51226144431b85bf09a6303a257c7f313421fc466080790d6633a4257897f131e262c2ee905920b625c437486f1115e1e6c4c944af8d6633a43f88cc100f205a472d89db1c1a277c2ac8631121a2c8445787b70afa1ba425789229cdf1d5436f4e5b82d21acc72d8a371466177482c905b12ee1bc44898a3b0c6237d42078dac9cb705a42ac8e5b20b226a272dc977122618c46f7c5dd13512de64cb8a1913d628fc5448a5d02d215642ee8c3f20b12bd628080c892c728d44018c9b0a211e6e2be84af8eaa39ba064ce5716f21e6c07780790fd61fc466087f31ade396c0648a471462262452889dd0b762dec6e28a1f1bde25ca064c7f300f21e6c07787f11ade1fac5bc8e5b198626dc4b189db13c627ac4bf89df0a9616ec06489d9168634c41e89187046a0d2c25790a91056239475f896527f1258e3f88cc100f209b45be834712e625c44bc88e5111a204c06491e9130e263c4cb89630a222bd428940c992ee244c4b88b2112e623c447287f1198201e435982c90b76371400c85310a5a18c403d83f502ba37d4064805313521b5c51f8e65946e31dc51d4e5b84da28644c18a1113ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eac33985930fda1a046b7805300f933d66bb9084999303ec726838105d51a06164828700ca140c00645d1863e33d2253c7e3136d0f7e3f189b7063e0b24143806b050a3bd407780650ba21fb43f18cc91ade129c1ef90848ba30c7c7fd82ef06da03ea1efc31f05920a1c032806b1dea03bc1428681035e06c4591800d102e0f7c24a86730d5e32fc7bd808f01f60bac7a983391e5a1b7a253c2c9063e3bd407787ed050a0a1c0328cc90fc635bc3f5806b00a625cc4bb88e511e2244c2e886811a4e06bc59181d7001a205c1ef85930ce61abc6ea8cbf26523dec28c807b094e14c46038a1e8ba31fb44d587eb0ba226ca03ec07d1466290c2a585128ba30c7c1648ef501de26a4164831f1dea1744687c595134917462ee831f05920a1c0328053050a33c43f187ef0fda01f45bd85d11f1a0ce48428ffa8ba3177468785d1199234c42dd8dc5143e144c4718c069a6332fc6178a488ba317742e8920f0b7627645fdcbfb180d33261648cc89a1f0b2451889db19933324848407d92e222bc18f82c9050a15fc06a807c929f0c7c1428287129e42140388cf5a2f23fea678c7ef134133766b58d24991342141424c1f8b2a37a45fdc8e319212fc66d983bf0d392f0637d8ce6975f05a42ae8636975333a42b487ff012610f42a34ba18bba3a225ccca250dd628a258bccf5146d17b616d8820867f1c44741415f89ea413a0a2c595162d01fe06f815f067e17b403f8bc102892da63d08f990bd6370a58dc5eb189118e631c82f693ff020482b8e2892b72fec82c494b8bd6300a31cc7ad0c72114249fc02103d6452249cc621149e265c2a98efa8ac315842e9c40f0a8d04ae09585d28b87170c66e48e7881e0eec86245878b0e144246eca07137e143431089851126059c3f18a21145a4f248d98b4f189d224e51789bf140e14343108985002207b451085950bba3c3a423c2c7079e2c6c407c1c9008d135626a87ce90170bcc7b544af802e0af425747ff859230646ed814b0f7d1f1e2078c0f1d1e130c5c4479da29e35a23a2cdaf0e13450434e46d18ce21b2600a84528cb727d446e888d12e62d0a193c9ed14a229044cc8a1b140a153c779426f8a262902102c45b0e8a1b42000cb2116223dac3db8511041a0444245881f100e007c41e88b912720c9c000806104de081464488b08003000401f865b07ad0c9e5888511091622bc1e883c70e120814030803f007a22c43648326840b2c44288848b1c7208143fd44b3800200f4193857f096611823cdc5e30bb227b40b389de8f2327b42e885dd0ccf373c4bb45d193ca27b491f87390bba1f3a243c5510bc63122135d01d16d103266d784131cd21abc69c8197126902d63f289b70f6a005c16482bd0fe201e43f987cb0192395c1358487016a291c508898f13c6154c76e426b8f962d8205ace57002e0af43da87cb01920b243ff87f3090e330c05a89d712fe27740b485530c6224344858b21161e31dc3cd40b58f96005c15e84871986395c3da80c9016a15b47f182c9055a1ffc3f886b30fe6199c3dd8c7705e61e6c4b989771096223448985d10eaa1a6c0dc826b151a2372135c56d002e3f8c16482bd055a1fc435987f309fe09aa2e8c6b51496256c4c9432180421742135c69b0f2210243c9828b00a601c4190826a8f371f4c3e78d3723f20ce4397875d9ace2dba333c96512be25a44788b0f12262dec4c18a0b0aa63ebc6788d5e890f005c15e87b50f9613e406440b58d661fcc3ff8017057a1ed43e580c9016a13ec3f884ff090e2ea400587cb09f22d846618db30336199c01984170d321cbc672871d85e60fc2333c19b070233bc178831d01f5121e00b82bd0f6a1f2c06484fd00190cd66b0898e84d7292c4c98553289502d600b82bd0f6a1f2c06484fb0f96005c15e86b30fe61ed406482c9055a1ffc3f8807909f21f2c54687b51ade330c69b897312e225e459088130f764b74a15943d287634ec3aa855501022f1a00bc7ff0fe201e435987f31d8e1f943f585491d7602d413589ab066a35bc1828ce90aca005c33385dd141a121c4fb46679436266450281690f362c9219ac7eb066a26d20efc1df05ad0cd63f989a104d6267c19a848780f23aec3ff8b2512ca23947638565134a1524213c9a317da26b219ac7e504d61fac3f880b523ba1fcc03c87ff1d7626ac19a85bb1b4e178c70c43358fd61f943f880b523ba1fcc3ff826b1356269c2f18a1b140a2c94590888b0fe61fc43f28ebb016a09ac4d585e314362664502884d235e27b2135c0b51d761acc3f587e51d8e1ffc3f8807901de35bc2938ce90aca1e74135833514d109ae2a4826b060a1edc4b2891f11ca109c2ee8b990b7e1442213ca33144229544c58a591c0e0f4432380530cce067c14443059512177452e426b8eba177438e40b580f21fac75d86b31d8e15243ff87f10fe602d41358a35141228fc5188ce9130e05a4318890d16421e74732426b816a01e43f586b31d8e1ffc3f887f3060a09ac5228ba1066b1acc67487f100f2298475d8ec70ffe1e745328c77169e258a135c6b30fe601e43ff8ec70fca3aec05a8549066a286c5288ce90aca26642df826a866b1acc3f980790fe21ffc76387eb1d7602d41828549066a2c44472890d12ca18c431787b7090e109ca1f8ce91d6a2682213c6b30fe601e43f887ff1d8e) (q (ReplayFast.packedGroup 6 0xbbc7828151155e00dc30887650f5e151c26286e696cf2d9c18a82c71ea7421414382ef09f2012205bc0b716f53d2e184904092af14b429985d912ad3d1e1cd82c7073e0b2c73582ea9e7b0dac7b04f3b8ade0b2403780ce9e6b0af48d74f2f806600d41bf4dc79b8e378a216c64507960f4c495879f19961ce446c88570f9e063c4b888af126615fc2be80450962200443688d308c21bac2168ae9176a2bda57dcafb14691b5e487890d11ca2c8436b90ab1ed53cb65158a2d144a050c5134f29981625f278eca79144e2fec5364f1b945632445384f159e1e2622782c2ef05d205441c04efb940e3c4c5094edd8e723ef246ac8c50c5e038c25488d49d7f282c4de89d71e0a260a75dcde71622243478792d69d6b27145068a531e1e262a741ca1d146628d45188dc51e5630c45dc4e6f9426275c50a87a70c9a3962736c9cf12fa271c4de89bf1ccb13845d74e5984b209c2725c5dd221938668ba82ea856309641584e0791e223946e28dd517d24ca26e8c2bd16e235ec7bd8b5f0a7a02726e1d11d1b4f2d3c7b44d7b857a3dec0188155039e0f3a6b4c1d3285d357e2ad8f690a22413402d80551ee135560f982ee9aa7165c7738ce69a233e9404e8149025933e601b81c703de1d8c1244ccf838e356434d4b298cea19cc0d88b2887e700dc0e683f2999326644c58b69131131ce01a8761205d241624b912912091cb610f872c9657177451a4b0194ea29842ee8a5495f73784317436186c20ba2567c59d148510be899823f085d29f6a368b3a93fb1a6c2c48772929f23b45878f8d12ae14ca482c6d90d311e3e3ad8ea5206916de52885b7159e1e3a45fc1671485166e2cd881e902f27f450989e5109a26423ebca5b149a273c4ca8a67150a154c2ec81690b2e392c62747c38f6646246b546818576376a2e8c1b9086117362ee8d09021b11a40864521832e0732285cf8d16123e62255ce1d0dcd127e0b3849f0dc21b7c89980252251127e0b387130e2a44a489986e689131e947d044698f9e08d43e9440389c2165c8a243db8d7a24641f38fe308a618fc6398524863f33e442b4215920a28f2108c0ff00fb05fc096406580fa13fc03241bf806a0e02032c06500fa012c108412987a22612032c1290cf606fc03e80070fd61f8c3f787ed00ca0c7c1ed8015080611a472682eb042a399c3888007039e0024025804f050e2c0c3d687af070219cc0198be1174911a6028807c8807141403e4215863e0bbc9dc8021042904a603e85050251085601282150b9a205a108c1bf00fa001c3f6831f1f66009401085cd091104a64d387ed0fc606fc6b7807d0fde019418f821107b604a4506805100960bac1438339057a3e34584867e87b713fc03e4129863e01f4094804b050d04a618f80650fda1fbc3f1807d037e35bc10880390fd60b3c15e812906720144595421194d6297c50d899902d2154c27f8a410b2a30e431889ed121e0af49b341bf8fc613ec0f64129a3d204a4529898d13c2338c7c641298252262c51989ff13bd06d64c989e70aa630e2094c7a11f1a25cc4b8897711e222bc489852d134a3f342ca8fbb118a15fc2be86310956038c1d7816910a6265445f8f2b080501f6032831f0252084403e8285037e0a1a03ec21119e204a4077807d102e1ba43f587e30fde1fb4032831f04da0ab415e8fe30f5a1ebc0da828b26ca014c024810119760bbc72682eb0db607cc0e683390d36003428183bb1dde26dc5ce83db1322292451c89e513fe298a1edcd6f247e4f348f4897312ea247c472884b11e2251ca248db11baa4ca483b8d7b0e72333a0dac31f043e42140da8ffb05de33942e8800b02a2008c65d83810dce00d423a4211863e0f6c14387af04210f6e03e88170e461c4418f812901de1ba43f587e30fde1fb4032805300920bbc17593b903aa0ce400590a7035e066c15e87ad0cee2bc41e1850b160248fc1ef89b725b21f444b8893307b50f7e4c88a7d14ae28e44f28a6325b215642ca8e6c8423019418f801500fa205c388812901de1fac3f187ef0fda0a1c7b782bd0f5a06bc338800d0a060efc6b78cc30e8a113c4d791eb0fae25cc4788dd513463b244d3412980fa205c18f812916461c840388a931ede1ebc0fbc6710a4904a6094807d102e1fac18f81f704220f7c234849f004e1ca40389136893f0194250849d09f600544a787ad08a511a640b86e90fd61f8c3f6806508d213e427d8d6f09fa253c3d68b9d1b6647ac90389af25b2269c4d18afb135511a6552871700e20fb21efc31f047a066c6888fb300e22a92108c31f0f5e32220fbc07d102e1fac3f187ef0fda0c7c7fd82ef02a207dc14384fb1fad07de1778151057a3f8c3d687af19ca0e048e5803510fa13f427c84fb0d3640047eb8fbf0a4904a603e88170042085427d85d080fb1f8c032831f0f8607dc7da807d19520844290828a80fb21dc0cc8211001a0f7c094807d050e1eb41dd867287bf01d401382871f66127c3d6867283ef16f40f6407d804204a47d94065863e0b241438065050a3bd4077806b0ba206640068211004e1fb43f787e307be129c3408d6f1986332401881f7154a11a436f872f0f9e1fb44d5897311ca0c7c164828700d63bd407780650ba20a140cc82110fde1f8c1ef8cc9006207dc552800d004e205c24f80330fd611a436f877519ea) (ReplayFast.packedGroup 6 0x1f8c66088e504ae0dbc05742579412283c6f38982815f1f9c3f288810fc602ba0fcd26713a102be4cf82f5134a096c41a8c67130a095c4cb409b8a521fa427c85010a0a07e405780330c22026c3f091990fc61f943f384cd1982151c2a487ab0a82239413b94868a83330448789651cda10646278a09141e39bc4c14419950a28644cb8a691cca28b213bcab70f4e330447282150c9a106450c899713a228fc2c3827714d110662d69266842b224c53240af83f214a43f484f90a0214142818a8f083208543f087e30fca1f9c6608ab7015e151c03d809b155e520c88390f30a824d844b2896911ca212c440888d1226521c73687a70c0636b463346038dee52445e784ac8a8328644cb89eb13a229a451f9499140512b65048983137a39fc50640af8fce1f943f187ab015e1dc40e989a1198226d44cd84ad033e067457881f3163912b61848c4f12ca23944408c13290d02be3f387e30e5e1f943b38d59033e26d45ef87ab0a922adc66092671356269446e825700ba39bc15a8bbf015e12b210ac1f90fca180c27c87e90a52140455b86130bae1f8c3ed8cc1054224449338541147a28d450e8a3b1466085435486ed080515062a08a0f131a2784184805d165d2446542899713a229a475d8a3e8a83237412b8f0f1cdd095e4ca901313250926124819d042e095a150ca8f03de3d4a0fcc5050a0607e430986110a864cd20fcc5290fd213e428087e10fc61f943f38cc105420aac7ce807b136a2ad40fc42a18fca13e43f485290a021f9c3f18cc10fc215043b284cd05420a9c03d89b503f32adc9338911141228d46d681f89223326c0fc8a171e72283a0fcc1f9189d0a863d782a10a8d150628184192176026483885468a532a3c4888ab30a82448c01b852903923e72294c911156615043f287e30fd213e428085050a060b3460b86af1aee2bc429d85288a83141428185410c261f6c98f4c17a3864082488ca8f0fba24445f1cb05082a2f8a488c7dd12221f9c28084f90fc633043ef87e50fd214141668d77136a2c7456f8373082a026c2a34b1d93524d844b2896911ca244ca4389631cda1bdc6d6908d134a3ccc4bd49118f5614ec34c4893a14228ea28ac89314390cb63f587110a2a1abc27c800f12221f8c3f78a8f0a06141458e927b1cc623fc7ab86e108ea1dd401184950062091c07d910706592c762818a8f0e220cfc7f9909f174a3294733491189f214543d6880da14e2a3a28ac4f9084b1c443398b0b118649ec0328e80815f05a42708e65101a243c488884b237e1094057427782d246cc02e82b514b6288428a873109c21aa41e186770ce6067c3748781128a212c440892b015e09dc2128799182d2ade509899114ae29e451c8a63144e425c2ca881891c727844e382590dee319c58e8ab69033238c73246f78dee20644de50a58bba336a850c99314b246cc4e650979322295c53191b3139542364fb89f3130246cc4dd4e718f3e373222cc45b08b10ef650d87a1141508fe11f8e71077a03d2845c55f134941de53687a5148d41a64e587a51385419612d8858a0c341044d74b33854e0a945998007039d02a605489b696572cac5194c5594923154525505fa5de290282ec9a3134e2ee44d750578aae0f444ad504f92262e8a822c6471361256e2ca895aa0870d4478c5041a70e26c2701d0f313ae380c4ea44a3894627ba817c347134140b67878990812b02540065029935626dc753c9a11336267c4bd8ea71349409e6218708992f325c2bb5025949217ac52b40a7814e2952811d0f3063e26ba604c9c7181226f27aac5650d6e103c3fb87db0f66151c8d28f5501220b32810c9b3134626b44bd89a5135226d44d883d10ab6470280fcb21115e1eec2bf82f301aa0bb280ec9b10de226b2107c3a504aa083c174425584aa0a92345c6511162063c34541298252261a384c7090d313aae0b482b31d55405e2ec8c389ffb0b7454792f482c318c40b0862e9ff7263c35b8a6113c627fc5238565081e3fde00a8cdc8ccf199c7444ff1a426425a7f4c08116d13f9e2ec8f129fc31ecc2b187f68d0315a416486af0126424434093db1ef6066ca368f571675337666e8d250a8e00cc8ab4c0f8aca1af4607840f1cd2130c6924fdd801652d2632cc6513393f6e4898de49fab17746e64def9bde26aa54dca9b140d3f4e50b90171d113f2e033828a9f8f019c00647238e464d12219c43323a53f065478503296a1594734840f0ed234927dfc2c90ae635da7dac07b16d12fe65fc840909e6130c6d746838d06019c076828705d604b416390be8d070b243414dbd8e1636f27d4c96d0f9d3aae7558e649f43002c1e09134971f1af45c74ab98d5e2ae27cbc00b1b653e5663d84c90dc13e3e0f986731eae31ec7f94f8599b204748834f7f8f661afc3fb49558aa625525e6c5890d3a36cc92a8bcc9753002c00387930d2619d25acc2c31bb642445ac8ba88b6f16dc4e94f77800e22b47ed84cd0ee53b9e77387b69eeb15c43fb4f738d4a1cec8ea87808bdb22ac4b2911520a217b27b8c99513d229347b7c0810a9e142a0dfc033037d3d864e289bd13a626e44e189c10bd616748854ee18b9604b26b6c2611dc235b27abc6e109921b92491c923006a07c417482471ea7140c2808b678dc21b9c24b84749247248c7a9828492472d9c15e892305d2))) (q (q (ReplayFast.packedGroup 6 0x140408d811d19862a3414592651d9607e4471865b13a9053628081670fd613ec0088075001e2b143f686af17120fd40f6937323d2053415b80eb006e02ac6678cbd035e330c5468d1503f23b2c4668e03130227e46cd89ee829b00443f584fb001e01d4562800b0fda1abc3ac822123d2059c5c483f503da175c30b8619029a03ac9c68f77025a1dfc6618a8d064e345402987930fa619dc6f989728443002c3f584fb001e1abc0b3811d0f8a164433a8619032e4e343bf40758fd613ec007801102ce07b403a87ed044232ec3e4811d0b22150c28085070c3200346508cbd270908860b384fb03da01d43f6800f002214049b982fb0a0e48740068cc3197a48d41bf40758fd601d40118cbb27f901d656184fb00ea0054007850122fa009c11087c9050e0a2c250849d0f5a1ebc0cb84531f2d088627d807500221fb427d87eb001e002c0b381ed22fa009c11092a90d6e09243e284a4849313d46a6803317cd08863f584fb001e059c0f68501001608841f787ed23d23cd45468af5136e0bec124803309de2f9a124ccc317121dcc1fa84350d362ddc3d981b9055a092217dc167006218645f342218f8a0882124c9dd1c120bea110c7eb09f6003c0b381ed0a0200543f684a523d23cd454689a515ea26dc11087b3055a09f42518ccf230a06740dc8249006613045f342498492330c5c484f507ea3fec3238b7713ba0bee6b689f48493292c4c989ff13cd08862bb843b09ce2e22008c7eb09f6003c0b3801108ee008c2498ab90fd6059c27d800f002211dc2318467001a2e241fa82210fda1f240f687ef194a14048f4858f0b16008c22a8f3519860dec24d803703ce071c12489b70e5e3bc433e897312e223c449982fb1b6100460b387eb0fda1fbc27d800f03da1abc0088865046653c2432c01104421eb43f584fb001e1abc35b87c902ce1fb43f781ed27fa0cac233846300ea00341448501032e46bc20b86a119861cbc4db8ef112e623c46d88729a73a26b2008c2210f5a1fac27d800f0d5e1adc35187c902ce1fb43f7845503da00449fe832b08ce118c03a800d051214040cb91af082e1a846618a8d0e5e26dc778897312ea23c44a38db127ce1bd44d642218fd613ec00781670dd2125c23b86a30d6e1abc39482210fda1eb4a7a87ef002313ec0b381ed29e248743cc89b7134a00441e89249124a221c7538c6688ef219461d84769407104c34c486589921dcca47803110c90ed63d183b492b7059c4db47918c6a30c45f744e989f2268c4d2850106b22de428089a906b21f8c3b885030a0a140427c87770fde13a43c885dd136d1e462ab84e10f22140491f895b180e242c5879059136d256e5068a1b142616547ea49118486074a274c6210fee24444db89a10d5e2bc43c98c53134a10942c481411406296c51589e90aae1e8c4ad94df078613a2501c9a3135217742ca8c0712162c3c82c899c922326944db8911140e283450b8a110b2a17745fd4911936e2de44888a5b13d23c6c56490589223188448889d91c1a2fec4f149118c4224445128a5516024aec82c49119346415c4d4458d8f2e1e8c4ec89e90b1a27aa449c7f1136520d604886050a8d1dc618280190ee11fe63d38347136a0c24294c9a51a8241d21acc9ab0fda26ac294899b060a00643b880a309f21404293899d134226944d489b504b2439c2ce87f10fce0c244d989b71ed60d6c3d1834712ca257c02c9075111a2c3c39f83588ee315a427c8505058634822d6c1bf1ea514a63fa89aa860b14a44d58305013626da182c4f9134a3a4c182899b134625ec2ee859523662c444868c071365145667f8da7189d0c16294809b09f23f2454781830a02140c3f58cc10fe616b41828a0f131a28d45298a69189e017464d8da6860b060c3f585ad198236b41828a09130e29045958a3f1672313a182c1830fd616b466087710a2a28644cb83051e1d1dc64cc8a1b15ba180e5a78de68a2b060c3f585ad0a2a17745068e23131514563f585151b5a060c2d68cc11d6a180c12b85871c7214449088c4f0d722bc41e3895f12d207e40cf88011136244c75088530afe18c40b180e28c071fac2e58cc111c22c44472889b121a25942be857f0c624d848ed87bb08aa03540ae86e905e63fcc09682ef1c1e066435c8af28b5b33044de897d138a271c4e089bf13a627442ac85dd1812243c48688e51642357c18587ba8b0f36b46f385418a2204a6094898e8a531fd4294430386062862294c7ed0a5103de07b89988a5325ec4da84f9134a2684280899b1a820174627896511ca144c104c55b134507e64bd899b056a26820edca091306281c2ad84ac815f39ec4bd409b951e141428084f91f921fa4294809b0fc61f943f387dd0fbe3304057890f12ca10649b081c30a8207cc37086e90f6d02be3f387e5156e1f8c2e58cc10fba0ce40c188e5015e08241b78377065e03fc0bf812d03b607e49b0896b1026161c58a89f28b0f326c289851100ba0f0c0949477131d076e66089c5138239b44e881db04ef30747b5420991ca3304a4386f7041226f44e7897d138a271c4e089bf13a23aac1858d5e84131e9c446888111ca330412b825911e607e41848c1304ea313c01d885712d61fe4409820883f3265c5348de7147d02be47287e70fca2adc3f18cc1042a19340fc80af290e1e9c2d640af8fce) (ReplayFast.packedGroup 6 0x1ba417582e901da03a40f886dd0db6003401b84fd077e33048f484d10f6e134c4b48dcf13551a7e0f981af19b248dc782442f81521c4c3a88fef0e22089438a8ef90e161ba458982c727ea429c143806715161fd400682ef05d61b7436d8339085e48fc85383bf151e185426884d3136e35bc66084ab225e29ec51f8a69149e265c4b994dd1d722ab2054cef901522c4c05482251df21c44385869f16aa15ac3fb469f8d3e1fda36cc94717d51a7e54689b700e21ba42e2856b0a4a13e44da867122ee0bcc3dc895f161e26a42ffcf8d134d0b164d789ab136626944d18def1b9909be4c685dd131502a638882250e2a3be4389870b0dd21a7c9ed87b30a9202a419282c50fea0a1c660805300ce37444da87b712ca23941378cc10f6e257c587896511ca48fc99f8513165502a634f87b30a923f843fb82f701522a145448a4f14f6297458d8a2c81531a7c3fb82f70f6615cc7f085490bfe3744033828705e61ee44b288f1135202a482e45ffa3ea2a342ff89b68d3f0b1c15e8a8d136e48fc4da85ff8bfe1a366a089a48c07471c51c45ffa77e26cc2fdc739135d146639c90248a1333046b784ab267e40e482f44aba25e33045c14473947a3dc452d4471934a44744d4422581d60894158c4fb002508960a686af1d8a059c388870b01d61fda0a6c4fb02ce1c443858877029a14041a9414d8dd21c4443b80eb029a26ac112934b13e626ec4c086030f6d089637480eb13560ac411289648563422483989c0844b239437481670e1603ac0a689b71d961e844d9801509ce26ac2bc8ef90202259c4af8969128e225448982b112fa261c4c48225181e2612158c16701d626dc76587a1056214044e142b191ca03ac4d58f93134907be23989b703de275434f8ecb12ca239423841ef8f463b2c95a81ef269626ec839855900ba259447288810a3238841584473951249e43d189ea88e31e8c346414d89ce059c388870b01d621dc11c814d14d627e476587a30f42278432d8a448473059c0b7cad30fed053627387110e1603ac43b87151df21ba4357814d02de02ac01b81e7047203d467c8473126905be2388761095616220a6c9b30032059c0b7850106a614249328a0513a6330c17f82c3011e411c0a6450986a6269c3d085e31d964ad49a589f1043638521a9ca8924f21e8452742258b4e155c2708c071c7218dc2f485e70a121d041a98785044a4f52284ca951cea21441a080e524d10b7e50289f113f2121c4fa41ef92fa00bc4c040eb8a122b0c16f88771df203ac27d800f0d5e163c0f78761231a162216fc71525723be427d8501001e1abc2fd859108e21b646128c531b5e1dfc2b88197006e19dc0b882de8bf717fc2fd858b03df00dc0f780f48eff002c0e3877e90ef13ec0774869a20e2b8c5754865806e1d845cb409781260b0c00c80970ffe374a2fcc5eb0bf23e323cdc0191e760b242b78c27029213fc27c80a08ef701bc95347598b2e392a365c6cb1fa11cce19582868def131c575427396ae09ca33ec00b08261d12334c6b716821f9c3f18f548ba31adc2078b410d3a1cbc2e8465b8586024c5c88a8e82b3056405546198f3e1e843d18a79149a27a42dcc6b707ab103c4568a8e840b266c33287b712ca247c90389ad0cc2198c4af889b12ce24dc4a38881109623940d181a5135226844d889af040a220c1848d3d0e62137c66a8ae5216a11742a183d5178a015c114897b0bbe2ed45cf88f9133e26744d3836f1bb5150e45988b910d220ac00f8af70bbe39e2273c4fb001d126e0378f1688ef15b47bf446794c6389c53544639c8a19a2193c93914d10c5e37b897f13720ad44eb42fb937a0d1c4e9422193c21e6c4ee41ed882e2e220a6ca4114d6294447c8a88802313ec0088ac1029a0ca40f6414d8fde00442dc82210fde0044560814d065213ec0f642b7943e291c5228317149507b62838509253221da0a6c0110b720adc2c987eb09f6003c0b381ed029a140417d86af1dc50bee6e282fb08c60c9c5328dd925e6427452544639b8a28245188de113e6364451a85e30ccd0c9e6e282fb064e118c50b8a0114e23bfc4e78e890c8e51ca231cdc50e662d442318a61144a27ec8eb84e10ccd118e3998dc50c8e118c97289be88c7191c3bd83d128323c82193cd8d0f42287c5228317a4da293217dca4115062a1c5178a75114224845f6414d85f600442dc82b70fd613ec007816703da487466185691aee05343d1831713cd0536541814d150d0bee00885b902ce13ec0f682c3059201d2008c7ed09f6004415b82fb0a020b0c3f5800f02ce07b42838509001a072415482a5011e0c9c3f78f2e864f105c0a0931e85f7140417d414d973a118c1938b17029a27ca231ca8d12362c3c4db83170f463b42193c9a3114226b218bc9e313b627a44f0926d13b10bee3f781671986004415b87eb09f6003c0f6895b05f61abc4cf94b91d950bee4cf89ad1986269454682fb0492268c4b9831713610bee6618a7f13d23bfc3238294856f13ec007816703da16ec49d82c30a024e12124ced125e5088627d816703da40a2008c5090021053651e8a411bc2276c5738cb480eb26dc1b2921c80231fbc27d800f02ce07b403a86af00222c8c64a87c90cea5344652401189f6003c03a86af0022059c0f68ac50016053427785890fda16440dc81c90f26)) (q (ReplayFast.packedGroup 6 0x1ec06741258fce03fc03b870b0e221fa41128cc100ce1ba400a89a70fae04944da89a113363eb44b2896911ca244c4d28fdf131a262c7958984824b089407f80771886049435e87e700ce1c543858ddd17c200d43b28d5103ea1f84373849f21961142092c6bd00ee03fc3f38067044a1c2c1b78c431bba2f843e1919880ef1fa407f87e700ce089477c87110e161dc454790ad0d7a01dc1b78f8480ef141403b80150b961ba41978211006621f422983c30249147e5348a1902d2265a092ccc1136a2f444b288e51142269207fc4f9024a1f9c03382251df21c4438586e913aa147c2b784ff09fa146c00685230f5600343f38067044a3be438987110e161ba43f4867703f2269c0cf819901fe26d2291c7e90fae27cc4da451f8e161f9c38881250fd2275403382251df21ba427f84fd001a181c335851f0a461ecc16187d7136a27cc430898186de359a430c32f1a2221841bb821090c31f84155918d098e31ea303c1250fd2275400c87e71df2181c03682c31a45181e27e84ff024a1fa4389870b0fce275427b8067044a3be438886e9130213f420d84ff001a269c4da87d713e627d404e886113f60dbc19c87df09a211544d5935f0f7225944b588f11026181c6d18d531d9228824fdc7ad054d27d601883770fc21eb459949f382021cbc3b38765160a00dc09789f113564d7c5ef8cd319aa138426f84d91f86281a4f8c0e9220d1f5e3eb8a169303003438587e700ce089477c87130e221ba43f4867703f2269c0cf8197033226d407f87670eca1f7401b82ab239a4d7c4cd87b912ca220463f899e81ff1b9c23a8033098e05fc3f081c306720cbc07f89810b2604b402989f10b2e271c7d889f893e327147d889f69303260448689171642204c5e892da930310647368ea113ee26044fc85d91b05275685686bd0ada0f9c1bac0151ddd04963f38067044a3be4389870b0fd2049435e89190ada0f9c1668ddd0cee13e427e806d0332149426d811f1aaa0dd42249129083a1334373412589f2269c38587111df2089403387e70fd2275403691e300321ba4092893900f647244f9832f13e204b44b2859317a226d24f9d1c909fe13f400680a102aa441a4f8c8f1134626ac2a88f8b1351049638587111df2089403387e70fd227542b7806d0dd2049409181190a4a0f8427f800d1aaa26d49af87b912ca23c44d189ab135e378c4d449d58dd227544d349ed809e027a4eac9b51b4a26cc4b789ab1d323c2a4ddca9d133525be5118a21130a276450389578b2e25562a99016927301b42b780ca8d07478ca27932d0a622ee4040898486e3223447889a71772205a170d18f05c10c9e19d919a85c3267c4da89ab13520cec8cd897a83ef2a145338a01132a285c990919b14b502a64fc89e1141e26347798a4480cf019c1128ef90e261c4437480a903ee00541708fef0fce0c9c1b886bd124a2a3c5b791e90b963304341800d07760efc777844d0f5e134c1438053135625546d1893892ab293c5218a31176e339a49cd1e9135618bc48788e50a262692492c1af102a359c91b81d286e30b8403387131fde0c9c3f487e703ee02a411287110dd20dc466c87e1151e2dbc2eb91e9198226d4260892513ca26445098a6318722922492d1e9134e31445dc44c19446287c4c28a07187227621b8c7130e16019c17087e709ee3fbc19380a9044a3be4388891106e60dc43ef8815006e2dbc2e58683001a0efc1e084d0864f1d9c3b286db006e0dcc17442e185c21eb49ed42e183ee02a41128ef90e221ba419382c705c2130449c81af1fba45dc27c82f3136a529c8f1888d11e226ac4d189a7102e15444924939951e2dbc8f18cc123d226d43db8965111a23c44d589a3134e205c492c3fb12ad16a60d7819c89831f9c03342e180ce1f9c19382c7055a07dc00a80a900ce089477c87130e221c2c374837509820ce493089250a9215942b68c430b523304170867121021132492c0150dd2400422984f90786330405c84f3114314444d588878ab225ea279ca3f146627cc4c38a09233628d205cccc111ca259405c44c18e161c4c03380a9064e0b1c1ba81f7002a13043d78d6b09e50b8633b83c307ba144400688e51f96259417982e089e71ebc3ed90010c260a82260c1f7002a02a403391990fc21ebc3b386db20021b440e9842f833a2a3a193c1f7002a02a403387130e163fac3d987e916e219c454787e716de15dc1ba844d077e10746a4832686eb13cc2608327a4c246620fbc0a900ce089477c87110e161ba43f3806b13660b2469393db285a1ecc95b8aed17be325c660804f136a02844b787b702aa259c3f089470e5e2faa054c0670e2a1c4c15e93db16e235ec7bd804f1ba200343a883c101520dd46168ffc815307d401b87650dcd019e77c871301523fbc3a881f7057a4f6c14380671ba107de21780a90e261d447f782251df21c4438586e90d3e2a3c19381f7110e26dc07c88a1124317ac4ee83471415238e3d78642914348fc45093cc910f48fc44189b7110e1ce43e888a192e22c84238c4711369221e53d89e5142628e48e390252215220e2398a868eff04640b88e0a83ef01c42e2856b03ee4a52193c0a90e263fbc217869f151e1d441128ef90e221c2c374877f06722dbc1938d6f198247a42558ecd14d627b450d895513311dfe1938d6f0c2a) (ReplayFast.packedGroup 6 0x10be20585670a8d0e9677c8f56874734bc3b8439f80ce3d5a1bcc53d151e13e404990a7122a1dc2150cf2f06fe091c15043758a8e184c30882a085c306bc54742df8b2a1e1a162c96d17ad09ee01a80310c2e0b7212ac9c31486262402e8dc283af17ac4ef417794ba29a42ec8a4e82eb287c3d28a26824b07bc4cc40b98bb2138479586350b2e147a03bc5551635019e05c817500ce13e44ea40678e2226d438587131df2089403b80b902ea075c12a8177024a019c37484f923ea4afc13d85eb138a00bc4fb427ba6be47d47af826f8f9e4d6c91442558ad6171427e84f909fe003410482550c8613c425e84c315d509560f98255023a03a4174861f15c61bda12ad10710d2131c8d44209824604646aa41d782ee1c2c38880770fed05de38587131df201dc05c8175024a019c38a87f505c205dc27c91f51d963f9416f934e82eb1c440ba89b482ef0b041ae93d122ea046412a83a482eb019c4cd8125017201dc3858175134a26bc4d986bd215a089438886e90f3e1ce40bb82ad058226a4238897b134216744b2805d06122394440827b1c42145a0bbc6bd1a5e0bdc0eb8d6f198240e43e74175934a1c2c5ef8019024a02e4388822500ee019c77c86e902ea08244d4911d12ca257c4788b0f02ee1e7c4d987391f7a1dc44d34177944e2644161857302ee30640688a4900f615347cc42098dd2089402e82091b8626a20baccc10f6e25944b388e5128e05d4051805d093e3da41378a5a82eb33043db89691226259c4a381ef136605d4137ca5706ea294a0f7c985131a09bc6f6417592ca23946608101058607bc3fb81751832034c0eb80531ed107be4d989691226257c587896511e215242b491f5225e35bc6ea87cf046a34c41d18e17167e38f473a412580ee26da05cc07701720b1417089b70dd21c2c11280670e2201dc91f80b9024a0b144da87f50d7a12ac7658d2f09720e6c0f7839f19b22a3a162c0b90fea1c444da80770e221c2c5ef8125247e089437489b7058a2d843e9897112ea2c844a389ab19ce296c52b83759d222882162ccc10589049603b923f0e220894385812506ea0de466082c5136d0e8e4b489130c6226aa1bcc7f501710dd635e8125067202e403b923f00ce089477c87130e221c2c37484b906ea1fd46978a8f1d960e7c66c81ef83de27e21bac4b91f921af46218ddd07ba003402882fb0a9215c46608d6f0b6e386491f850913690bee48a83a3073e1fd4770412581720494170c6bd0ada0f9c25c84f906e904963858ef901721fd41c28077044a040438886e917be48fc0928a85151229ec52e94dd145a0b845344125824a26da170c5dd1f522f5a092cbdf135626cc4d181250b2e295c24384f91485049627087b7228a257c4b487390e821cfc3e68b0f122627943198d091bd239d205cc077136e1c4403b86e90e1608940338125017226d44d089b3136e48fc4cd8a9d0612257c7c18b0f0fa213e428c4125936604944db923f136a26742fd82e1277e180c3fc899a85c3384450688fb277d08c62ea8a88824b02e44db40ff85f626e205cc9a1068e267203bc0770462049417087e900ce1ecc3f38711133626d49af86e9044a03fc66082ad134a02e44d590f304e6067c33b83c3193a269c7208053065e172c77c8379006a00c43b382a0871304ec54a437983a6324c1c487e106f23c040a5812c87131b6c21742e1846201dc38882250fce03fc033870b0dd21fa435e90f3198226944da89ab05c2026c293838905fb155c4d1423180ee08c4336843f05f90e264d589b30d7a1a8c1c489ae887f140c21f438981462684291896512ce25a4472888d128e244c4ce882913461e9c2708bd717aa18bc31b873b0712266c4d489a50bbe38e4422449f9b5a326c51a42fd846203fc3f382250e221c2c170c6bd136626ac4d389a9135e176466082fd1d0508c6092807701fe1f9c03382250e221ba43f4823105c219dc1e183dd087e12b45068a09093e283a256ccc1136a26ac25685239f5a339c4e244ad92ca23944d38c9d1349127e50c8a0b0b4a339a21fc505151e3ab46b442e1844a1c5477c870b0ce206cc62182e10eca102c57590cb08910b86003800b1d5a00dc56f89f08463019c03b87e90e2208943f380ff19821ba4108800b18862bc41ac819f05c2271452e89df141a08c47d642e1934226d4673896511022674851899a842324d41dd8ddc824b019c09282110ad2026a108c12501fe1f9c11287110e161ba41708a3f042228c2170c9b319820b844d38211842226aa170ca7b14ba29a45278fe7145904963f480ff0aca15d435e854900ee1c4411287e71982019c77c86e9024a310c6ee83c3087e10d41ee800d01da0b8417886db134a1f8428885d71622239475a89ab121a2594673851f0c390b8637483390fba1f7c56f84d10dba0bbc17989a50a2223844728aa912ca1f04964412583f2330405c84ad05c2521a03bc22501fe019c03b81250d7a15946218ddd07ba003402787af1ef50496033877100ee0a3407f87e7044a1c4438586e9134e26cc4d5857719820494108c9a90a921764673896503eb23c482e412594f628fc1088a5c80ef0a3438882250fce03fc660870b0dd201dc0eb812513660b0c85681f514f628fc52e8a69149e08467f3863a83eb269c4d59033003226a42ec8ce712ca23c47038f8b00a6)))) (q (q (ReplayFast.packedGroup 6 0xeac1ec91b31ed2014c898899a8bdf014c2f74925934a1444588890d024a26dc2ee8de9136520d6270909a8edf158c4d547558ac626ac2d3908a8bdf0bcc89845818eaa1b8222cc4590b0215f407185ef1ae11d6e2aa90548dff16dc5fe8cca897f0f9c35e856d08a6113c25f88448d231f2c7c685eb151a23a48b0468193ae25cc1de8a0b143609b43408a0d0bd607a47c68d370e5e0ce40328a190dfe283c3f891611d16359c66681e703991a061de8a0b14361a042f1861d0fe2283a340c973198a21dc4cf461d877a282c50d8a170bc617cc2fa8a0f0fda286443b89ef0c3a25944b98ed510562e9c27d8a088c3b178c507861d057a226407d461d91e222342f18a0f10ee27bc4eb861d0f6615c42b98a07130632cc04083f5200a444230ec2ad059216944c145f79bba19dc33981970f16314a2dfc6af09f23f02294c4e10c39081633d8309070a09b43da877713621bb468089a513521a344b28529123e23944d681430d4a1dbc62d8d35136e08a43f38b9f1ed226ac4ce8559040a0b0c4bd452992ca259c49b894711ca257c376864d1a7a26a422d845d0a5226dc3f389ab1f26327c4bd8c6d04b21e9c8744529961e1e7c3ad88330be2097c12e8a96876302144da43a5828626ba09ec4f90e7a158c3f687f513661f9c09e8fbf29a6006400783a5133e0ec491f8a8d136e17ec4da8ab90a510ec61648093164e42447978a7c874b3efc0078ce90d461fb416489b30fce0e940498b2706da42443408f7b0672001c0cd82ef05e616fc5448a7b07622a022dfc9b7248a4b6429443a5801e0e942d689b4874b2a3c0d781f3124a35641d287748b5b48fc4db868d05cf267481792d925f24efa09ec73d19d21a8c3f687f50fce04f407785f70b5a26d456e8a410b7e0b9c52f45ad8cb633a42b187e70b5a1d8c3b08691106a00da56ec5f70cb61cf4674813d0d460b243fa89b3135a2694077868d0df61edc4b2891f11ca2bb456e899c95db281c1e88ae79c262f2c28b4add8f461edc4af8b0f0fce0d1c9df8ed10e5e26c42d6ca8f03e616b46b345f78e7a1b04674413d8e7a33a436087e7136e1cf467487f51342196c3f6899f0d4626cc2938621133a1e8c4d689a3136a26946a78aad236a0f4487d90ff12ca04f439f8741123e2a542fb91810cc12b0e08d804c95831f9c4db473d8c420d622dac73d0b69205e40b89a695730be44d04ab3886e215a557c24725852ab637d9034955325347e2804b23263fd2301ca7b0c0629e2553c59d16492a2e5458a4a8c071ed453b860318792a2e2ce8c3c84772f3454380350062071c4a0823b07ed2a1e6e48bcc95073dac52c4a7f989a3b6a53ac0ef138244744e24a6b933e274e4cd925d005d1d0e3e589bd077a00ba39dc73b186517067d38b6f1fe607cc2e091a9006e473465e42b98b2e354c36690e884d726742b782c30fe641bc3d98eaf0fca1fc490386a300320ae44d189d314d6284c50a8a0f14361d0c13584f91415274e2b782c30f661a8ca5189c71396274c13584f9138529ae80e8a9d12ca24ac2b782c30f661a8c4d789b709f24102528c59d00010aee15d8ef4945f40643dd4a059d7a257a2a2c545192528062cb8cfd0a5927fe15e801693f72ffc5c549f9801e12bc077921c93ef17d482942b980de15bc54c87f11e2d053e7ff82b906ba2d1c551804d809a053c003404d809a053c00445f18be20d2c3e949f586123daa49dc2c3127527ce02e851493e31adc60d49d58aca103c3fa8ff69333155c63840c98192314a4b6cc311ac119c62b58281036219c489f852487432e5433a417d857a25242b7806f0ef63bdc00c80cf043a2a64613808f004e0e840be87ed2485253e15e81c9054a2c0c47dc1550139239e2b583db0f25237e0cb81b291871abc46145ed8bda2a5204bc569012d22862a68b1a90c316547f3484590fa2d4a29ac7a519b625cc478892b0a6a2e1445247f98b2e176461b8de28faf2df42a985e319c510b62ee85950d4a16dc4b988e5085a14423e6c5d90b3a39545e047c3a6260f223e0c56f0f651e4e2b280150d6e103c22784f911cd00ae2bf857d0966038c01584608c0b2e546ad45618c0a02442b04791839202523c3c34b196d1d6e3a083490fa1000658880011ed11cee77293d4869b195436941df84c220043fe882f069a077a38ac1c916dd16ae2a885aa8a1f1e9c287445f8f6a117a37fc5e31c61081e3d38206812f196c04b46cb855e1b2a2e8c7a30ba11bde3d0894e85231e9c14846dd8a1a2fa2341c28d1d3d19b63e593cc8cd7050c46f421196de084231bc5270d0518762a987908c2719147b946118d522a9a303d23d267d179691e8d3288631e8c21845e18f46329a2eac28d0eb517160a98d28852b1e8c14a45b78f3e3b722d2c2612085159e15a8f4a8a7b1e847d145238f42340a28cc5011dc506ae14681aa8a13152c2f0429384b60a4a282c7a90bc90866078821889ff1a9437f44ad8a9641b20f4c7a11f7903ee27d91ae81db07a4562400d81da0032073c0e7001903c6078800c80a30144006404b80960032027c04f001900e601c800c8013002407d409f8012027a003c00701f50276003809c8143001c05044ab9cca268a21fc98713163dac4cb43a391f628321bcc4f90a0a2a3c281837905520a9c6c3879306d22c1464983a31f8a10bc00c87e70ffd) (q (ReplayFast.packedGroup 6 0x349c00a87ed1886303c91f83df1de225cc91c94e481531af43918b8f0046349c00a81af04921fb45fc87ef01522d7c15e8d7b1ef6159489240a98fda1af40328ac11a4e005420389b70152267a203c565080e3372124c0650d7a1c8c56081af171e0cac6938fc725aa44c40d789b700ca267c3f68a8f01532a3423991e91ade330c12480a912e625dc44688f11226507c33f8b791ade42e45d14ac196161c4453ad3130ce631ec1f283dd006a3edc4254a598d7a16ac3888b5290df2f044378964948341fc0234367858e0d9c52c91251481296616382a91ef6065c9404a41813a5322212c6af084928b63898ef9064a286e7e392d492df3dac2f78f6892db014c898479189fa2dbc0f9884b1eae1e424b1c2bd129e2aa2498c151000d23ce5b781f315763552425c6e10dca132423a47918c4e180a31ec5eb141918ee184859d0bd60fc230fc2e919ca3c14121869a8c0746a417445d194d626da1d2c3a51359116601a80310c3d08e64db82390a1a11642e882390a1a11644db848f215a15d435e84b90c064b044ef89d7001e03bc6bb842f133e330c87f4603936e1e8c4d982390a1a116424790ad0aea1af42d685bb1aee10bc4d886ed0c0603bc4cf90ff0e85180e3768a0d0f223d822d6c00f0b59174620f863b14ba1e8c00780ef0b7649e211cc9b5047217443fa89b70c0626c42ba89b30fea42b44ce89b7091e18f44d087918f460d1c59a92208c7b0f6c4cd46039366123c85689db147628243d186ed068e43fc3e8899f12e22c8454e8d2714e917462d58a34847326dc4d9848f215a18842d5823913b628fc5198a3b0dda1d6222cc9b7083e116431085dd0b2a18f40b785d10c762a0453d859b84b236da22cc9b713661e4422c859d187a257c587853d0b361746856923d136612e4173459b8aea1af46bb842f134d116669389b70f2214342478579215a1af420f863b14d227443d187f504b2286411882af0fa210c44b9897112f206e4440888d1c0a215c59088af1d9e204c7b38dfb11e6195430185d113fa293c1118345010600bc3fd859b08b11e464d9848f215a299454089e70fea16743d18a15126241d418489cd1f7e0b9a31ec48f215a349c4e889b922421d6211cc239001d10be20787c7171202f4277842e8b5716ac25c87f68b57005425f451f8b761e6a247c48f015b036c4d3893d015a147a294c2c1220218f42048e1b240a0a941538791006d147e4db81df8fd22682056c1df015a2bbc4d9893d14361cbc4d889b713561bb40b389a90bb2165c28f899d127625ec2a981690c6224345908bc1216e0f144d6451f8b2e176437687a912aa25ec2dd899b0573096415c43c5878a446a0efc1df13690f161f38b6f032e19da0bbca1f149e28c46388a46815b036c4d38b870fc626d44d580ad13662bbc06d8b8712c6059c33d81771452276451086ed0f52176415c83c504b23714214c79b137d0f162ec87a919ce0ae46a9896504ca098c4788d810a5905de39789b315de2e1c0b38963143626a42cb8f2b02ee24343d48b212582339a0bbc5510bb2165c795890f11e233ac29640ad878a26cc06d8b8712c61f8c0b3817712de02b45068a0f13ae260c4b680b8815b26cc1e28b8702ce258c06d87e3015a05de5348a2d13d605dc4cb851f0a5102b65c3816713521cbc50d89b315de036c1e28b8712c61f8c0b3896f015a26ac2ec8597187a06d2056c16712ca25a44788913015a02e44f0898d0f520acc04085550a6238045e340b98aa202e2056c96511e2212c5908a5314b2277c4c5871b0aa21bb465982b302d202b421485aa92c72e1c3f18a1b01b6258c5c38167136626ac6608dc51346290451d8a591502292c6388f2b15ba29ba520ccc1134a269c4d489b5202a30747954963934626ac50d8b870e6a29044b1897a94830f144d049638aba26cc270816701b605a44d889a71352176431a890d1642059c4d489090f3b1bb4673473585861f02367c677032e377229dc2cb0f81123e49e8ac088330b2c95b40db81b60f1649e888481b72bbc50d872f01b61a6429d87b281b72bbc4d98a1b0e5e26c406d81df170e059c3f384f919822a3c34d8e8f032e026c69c86651482258c0f0cb1111ca24344b287b70831077e49e84a681b724f4253893d136e26844da87e7135626c44d986ed02ce0b243978aef1d1e196c39a82ad15aa267c9af8c651352268c4ce899b0b2e138491090eb236e28bc3ce896712be1b3c0f0813101c2036c7e1889503be0f142474ad595de1cbc56a8a1b151e1a6434d8415222516fe3f385be8933014c24c4add8436243254cc7a10f0e2c2481f4a898bc61e847d786310ef23ae44b29072943724f450d4a7d8b2a3c6a50dc9b70fc6286c4ad893d927a26c252fc0532769286e4d98a1b0fce2d8c4d84a1b93622bbc3578665143626cc4d589b51352268c4d6859719ce191c83e8969134a244c7958e46948300644da89a9134626b44d085970c8e41f45e089a512d2126c4898e6512f5126e164856f1532126a50dc9b313621adc57049ef8126376c7bd81f3235210bc57184c70dcd19f6357867c924b267c3dd935d05e64b54959476f8a020f622b1c6af0ce50f664d4856912f626cc2a4855f0aca15a42b187550ede268c49289b709c2177484d890f121a239459088af0f761edc5e0820d0e020bcc2bf857d020e) (ReplayFast.packedGroup 6 0x39c35e89b7040a2b4c07582c107aa1fd40a6899f24ba3b2a0a6cb4704923e9438993d081d7039c56980a90d7a27546618d43133e09246218ef91bba1d141ee8435001a35dc7a382fa81cf1af40b780e701d634bc166814d07aa0caa102c6bd02e3019c124414d815203ac073816f002a0a04007899b136a26cc4d08205135d03ae0b780e703f2005405486bd136e03ac49e85d101de05340d68171139e27044e189c52242273429e82f7970244720d6ca5d150a28fc5278997150214f42a7897311ca23c4a31930f0a4633041e183f51f0d05c60b881ad147a296c31d8a16835b06b41d18a0d1412260c50a8fdf159214f20d6c309035a28ec51986ed05ee14f20d6c309035a25944af8b0f124e07a44c541ad8612488454141719462282c521898906123dac4b28881087238842b3414d83f21e8430c83bd1b22293c4e18a4b1f122622075c0eb01ce05bc05486bd06a6003c077814d065e0f245e48fc9158a23fc0d6931307ca22b437080270b1e161421a8763025a27c40b8886486a7039c05489b707ee267c1a9874324ba4ad493a802f138a16742f590f887ef02a4075828d02de039c0fc86bd136e310c1248ddd0dd2019c77c83c307ba003401c804f1e7a2194097836d05e20bac36d82f3024636bc0ad83f50bae0fdc3cc87a11b22293c4e191ad13110fde0fc89a507ee27444be89c3138a153c2ce8bf287ef0bdc3e7846907ee1ee44b288f1087226244ca85370e7e320221cc8e500ba249c567851687ef293c4cb854f16e63b5a17bc97312e22c843dc843f147e249c52740eb81ce05bc05482cd05ee1fda073c16f002a02a435e89b7085e039c49e80eb001e03bc140899f1986331c4b98971111a23c459083f7080e10e444489ea88730be468089b0880f003c30e867e87ef265450b89e9109a2932075c9b701ce1af4054842f02de00540758281134a0fdc4da85ad14b50fde91f89b50b3a0b9c4d942818d7a1f1a075c9b701ce24f435e80a9085e05bc0758a5d13d628fc52789970a9e3fa2075c0a902de1af4217812b198626dc073893d01d611440eb87d112e22c844d485eb1515075e49080f88257456444140eb81ce26dc054816f0d7a10bc661916112e623c44b88b210cfe1a343db92c1068e220c61e8a3b13263db452540e781521fdc35e80a9085e101c0b7918f002a26dc2b8843901ce06bc6678865006603ac34e8daf07ee18e42a381b90e5e01ec341899c81d71af40d7867501d6103c62140e78d7a02a42178439151a267c0b780150ae2133420382f7231e26dc562874507ea1024207840d2252330c0958281051613ac0d880d5004e039c01b876303ce314c37081b90dd21e540eb8a5d13d62864130894a83af463c27683a30f1e075c87d44ed951a463c4d287b712ca257c44686f70baa153c4bf428185023f1c77c867489d7005426684ea8257330c4db82f304fa04ac33b867508661ba477c812311c6175c7c189b489d70a2c0d89313004e1b4431f8641025910e635e816f002a15c426680a9085e101c4db80ef1fde1a7c3a28a8f07ea102420680390096014421c44cd89da0f94229443999860b3c8c7826d1fde317c30f8e4d05d6009c0e6803706721dfc080911b025e220c096872f0db6164c3e88bc912e60f0c47284cd277e41d421c870122c9133651f8a4f132e153c28844398fa225e44098971115e25cc47888e5277e4454380843908a2144428b8807107a01842a789a688a334745184439887228c44c389db010214da21cc5110a2e201c42a883d01c601842bf854f148510be7ba8b5e880f019c35e86750ce606c40d7842f07ca009c1ee81bf080e3fbc00682ea880f48fc0b780a900ce1af433a8673036206bc217800f002a26dc4cf8407136a2684370872f099a130c9b184510ae233fa217c00f18f631f2203c99f001e26dc70e9133079e26d44d089b3247e26bc346873926c505be69380a904721af4203816f085e13ac2778657081a1d84268442f880e42b4054842f04721af421c8c530d9e330c4db928301de310c63d8f5b039910e620386bd215a02a411c842f02de0fdc20485750ec600dc0b9860101de10e2300ccc3251110e6621804b1bba022c21c80ca87ef1d1434e8daf07ee2ea480d8c42885f08e435e87f71d1e103c2b08761234d101e054823906571af4033800f049319d433988ff07ca0f7442540a98d7a26dc05482490fda1fbc239832b080e42b4217899b135e37bc4ce859b136110be69786bd085d101e4d287ed135637bc4cd89a9134218044bd432b936e1af4054824908e624f43f687ef080e206c195440784921fb4203881b9b3e26aa203c7ed0d7a02a41248473080e26aa239cb0b0e2223fc3398f950dc9101e8568cc30aea09243f68d6f0fde1af44db916112e625dc47288f1122626944d383df993a152c1e1862f111e14b209fc977122625cc47888e5193a152c7e783a91c7204fc6d0432b9ade00541958a53146a263452289c703d22b247ef432b87be1f3c564832a87bf1e841de8d911e2a270a195d1e90f9e25cc4bb88f112262e8c318862f0a5a134c1fa844d078614447544249815226dc3f787ed01de14044cf87431d960d043d08cc3215a2332054c6bd00ca02a440d801081531af43918b8f065602a45ec80650cee0f7414282c7151a0a2c7e38053078626dc560893d133e))) (q (q (ReplayFast.packedGroup 6 0xbfc58689a909f621fc59082ff04b609b41678109001e00a4100828106563d8c53087f314ce34048448a650dd2158c1e4819f262609e493d84b915b50cae100802916424c243f987b524be30ca140c02902121f2c590828126121fcc51e428196420bfc3dd90890dd2003c43f826d059e28dc3578675033e31fc1568d770fe61d546c892b484031fd40144109821200a601489a082132c843fa87b501cb330461940638f3e26cc3f98a1280532c8454e86e9112e0d049ea81d50052018c32c901d0b02096c4d7879f1ae9018e5908a9d04b6225c1a08e5d189e12345b2810910fe018c4138aff27aa218c197406380520e1413682ad00c626940fc89ad0ade318a031cb211ec6395a014cb21189e225c1a08b6502122a7424693d504b6397443f82ff050200f44138823103e218c438883b109e0cac4d98a9f065e31fc15a8063154e0394014820111621e8474b868c865f061c0d4432b96422a74627848d112e0d045b2810904b6397417f887f27aa0a04411883b104e218c01e850d00c60ad457f81871a5a06a2140c279030e26cc4138a9f0501062e32e818a864b13642ed862e862340f454742fb96420c42171c67312ba1caa16fc3ab07ad0b4e2ef82de85a3100425884b70af90a86325826710650a0643181a883c7191c413882310e220041d58ff90daa1cdc0f14249900e208c42a880107563d12110d20520220a9a0f2c00b109506c632480e11b5238ac22b8a9481eb053407a87f6822f24f43328c99022e3c9a07cd46b170234da07ac9b3036203ac2dd8793002a053435b842f0ae226dc0f2872f127a1a6c07a80ef158a0dec4f681c7231a2194198858f0b16114c320815a81eb26dc0f2873f0e8224f439781b101d616ec3c9814d0d6e10bc66189a501f203d44cb823113d6293c7b78a5c81f31a04478828081eb26944d382490d36463c3c380f90bd603d437d920e81f303e44ef898b0e36153c5e385ec81eb17ac2ce86911a6e3b9c0e6845503e203d20f2c1b101d616ec3c9814d0d6e10bc66189b703ca08840eb824913490a06505863d0cfd075e3e781d70fa109264b9897111e22c8411c86fb08e108e6053898f13c63db45234221936e079466180ef133e3bc44b9897111e22c842038aad135907966618a3f1432265c11889eb149e1f44040854f12e62da44468a5d109a0b8a0d8c9b3136a26bc07594c0835b41fc15083ce829b1fd40a6416f82861bec8e387b6829b03ac4db814d0d6e1fbc1d8414d81d61fbc1638c0d029a1ecc2a4857502de003c14e80f7035a0d9c1e78a41164d06b66b7838b120626dc65f82d317de23bc4788b1112e61b7430388e914bd05be16387b30aea30340a680eb0fde26dc0b7897312e223944788b2103621cbc3b082211b6206b48eb91dd0df61edc9f79370835b25cc4788db119860b1c3d98549136e07940778ac5133e41fc34e89b507ea236c29686fb0359088670d884683cb33044b988f1136e330c6d881e500a64b5417983f1136907966608971164225cc47285131b3228fc5198bc1146d06c616387b30aea152460687ef0d321a6c1fa8435087641fc29493b5158a330c0298d6f198214b42898a3082df0b1c3d98575181a05bc397869b20fe2aa20b7c1b1136e35bc077899f12c62a84110414d936e24f407587ef058e0534569801523d205bc077899f0472175c8ee81e512e22a84110894f108e49640238e1b07320124581840d050a418c30490e30b2108e68f489b7029a24f40d88971136a07964998b210cca24f464c8e2d0f6e0bcc90c937124be4b5457487a100a60b444d581e5134906c64db87cf0faa330c19c884682df26dc075814d15a647a4332893d1ade33044da832b0f6e25944af88e5161e144c3e780531986253c9da414d801e35bc65f8665053a240c1c58cc10a963b645398a8514ba10b453d40eb936e1af405480e701d608e40b782c71a5e2dc40d8814d197e1fd466091e91ade43c44b9897111e22c841248d7b029e3dec892807b24ae14c44928a4e849335bc66089b523d243c44b9897111e22c846d88c3d266e279a0a6c0e702de0b1c69781b10d7a2dc405480eb047226dc49e87f51aee053466091e91ade330c3a287cf07ea10d44b98971088623c4590852d0f6e293a0d8c6bd02de039c1638b711a5e02a40758239136e24f400780ef0fea35dc4cf814d0e8a0fd421a84431e4e06c44f58a85147e265c5278a6901023fc20d8ccc3035a26ac25689a4835b27749918351277d053635e82c71fda06c40a68bc90a521274395416f815203ac11c801501ce26dc0b7800f01de0a04124416f815203ac11c801501ce1af44db82fb050206b43fa8d6f19820cac192816f1b1d0cae51e8a3b1b2233ea0b7c0a901d608e400a82fb0502039c3fa91e9136e1af40d6893d0b3a05bc19281e90c32292c3768254864b24f46b7816f0f9d0bee05489b50152039c3fa8cc101d608e44db82fb1a5e0b0491f893d02de37bc3e742fb9ade43c40b7c97312e2239459092d1042903ae073816f136e03ac07785010493267c92e8d4281d7039c075816f8d7a0b1c5b8816f00ce19d433981b107ca0f741928a1b004d05be35e82c716e235dc0b78745081210d45168bc882df1af41638fed03621fd46bb814d179214a421d887d0ec236ba0a6c6bd058e2dc41f283dd064a009c7e3913081d7) (ReplayFast.packedGroup 6 0xf1c0888823103e200446784b284930b043f4876f1aed016e4d785dd0b3a1e7c6e689a280ab177461f8bf480571e9ca85400380b601542ca895502d20acc6738b2520d6122c124881f0306000c42788cf151e150c5268c3d0055241651a8b2b1a3e416240cc9c7139e25f44df89c11392165440c8c9091f7127c4c28987131e26342ca950a824304840c048e3936e07a44d3485d936e1abc42e448d891a1fda46dc0ef01ea29aa26ac7a111de23c458889730a221354289465792e6195c4bb459f92e222bc4b988e50b3e144c082857e919b17c42348a9491972cdc41593fa918327ec6dc46f7837e2d9a165d2b705961fda31dc7f50fe618ea190c7e702ce1a0437b83211c762d4a340c56d0d0121e60d78adf11124b3c3f048318aea412a377c7a70d4a24a44a18b4b19be184c6be44dd8f4e1a9432288b11062216426e8929128624dc113887919be184c37783f6917f059c3af869b0d3210342048b670e5b08f45c644658f2630347f18c0e833b059c547800b03e6359c5758b670dc224442328efd2456067224bc167092e2f6414488bf024e0dbc84a8b27039e01348834497a10a3e6c1e787dd0dce1b8424b872c917f059c5ec8289024e490ca3783331fd61d9410990990dc922f63748562806b00d43f043b9877219ca456c6af0ebe470c6c48daf18a6346c89486df120e1b9c8bf8c612265229e2228524911f0474026488980ce19d23b1c7632261220e17982f92262267c3b1c36f168a2b0c59343959f860e522f1d12524ad171e2f185d90b7b1d8c4db45438a864c1c4db4543934e059c6d241139446341453140fd8b8e32a42de8abd01fa044a271ca4f148e29341c58bc1117d0fde3988d3d02f637dc3c1854309c5046e0f58fb280130a1c142908505de0fdc024811b000e002440e487f80ca17045b78719039221f60f990668bdf17bc3dd465791ca23c432b4867936e1fcc5a3814d14d51c4e5878b7c889f25743398453089e2eb4395444f8ce6114c22787131d0d1bde5b784fd1f1e07cc03389050dee1d7c5b34863a15a13e404b46cb8f461b2a426c7f101ce206e35e856d100b13e43bf480380ce1e4230bc169184108de3f584f901cd064e5b58ec8806b00d40188616831f063c0c98236838320bc43381c085232bf447682908b33166433a47c79cf23a340b247c393b2261450f8a23114e281a3cac351133d1d0e94687428f1f1f9c03b89b68f0f01a46bd91248eff0f9c777476382ce26a23adc1f316dd1c6e164871a8eab006424d4743a61a0dfa1f1c56d07c51a061f389190d7a3bbc3408524858b0b148524321804a0c82391c2250f851c7e1b78bdb16891c6e03790f716dd1bde3b086e68de300d401889408dbb154c4bd46db928e30a219aca55066a278a2b3c56713791b563f782cc8acf26e42b389c28da3263452289e1010237aa354c99f1cfa25ea350c5251952524c5b7469f960e26b2320ca61142219044aa89b702ce2952348cb6f09f207245f8468d929e2dba343c995149a296c4ab89e88d07264452b895713c91a060618014842f2dec4d0402180421c7c10b8af287632d4c89f83b11c7519b698986788cbb26dc5d0899e8c03193439c879f20621f3c4b98971125624cc34384b11a7914ce80e87b683471e7c15482a70372180206cc8c1117a13fc0d1801f01b21ff2148c2910a65195e48983de8c8328443eb8a608c7f3224370463d915e2c846608c3d0f6e1eec2bf857d0e061c0408383af0962375a31dc5ab01d518e64db8d6f0cda25cc47889a710ae25dc48989b30c7237149948dd50a5a18ec2ca8f2b064a26fc4b988e51afe368231dca571772288231cc0e7100a26b230ec537143d186615789a08b5b1fac3da8a790c8a16b2306ccf714710a061408a488c030ce489d45f991fa25944b9857f0afa2fd471245ed8fe603d2087c2af021e223410345ad94e21fac539458f935e26842c5c347134e26a44d185f9134916164e189c512fa1d6c4df4077934e26a44d789b312f601dc4d14581944e292452b8991010215545b445678fae25f22a7d4c3135914f69f38a770d5228a229bca070fae2612294cc05136510b62a5842c89db1cbc38e44eb8d721c9c59444d58796135224acff3092a079226cc2a911f60a92262c6e7098e2d9a25bc315050d123635b8ad313e22752238c59719ce1eec2be857f041a12040838fd888af098c4964441875622d446883d70de2118221fc2bd12c6011c7bd443b94621654522423f9e5e0dfc123823e87ef00c401986031e0908c61a382311196284211ccbc104710e8e1fb89ea85ff10e41d18a9f05fd10e622087b6886b075c0778ef0885f19dc1db8af0880f14b45f988ef11e2200c590890f180a2884200cbc114490fde85989e287cb16bc6bc43cd80321fbc24d43c58d620f143c58eb087931f8c07543b1878a1d7c52c437b96160dec39187110ce64c4c560849324f632a49fe437b879a4faa1b3d1a10d410d4e54783bf082e13144838c7286630cc42d185a1104d0cc63dd87b7061a1c14413432f8c8a1bec306432b8786149217fca370b3a2952140c645148d082e83c81cc83171f9c4d540e58416467c0c54029805226dc1408b210f6a1f9c07242818052256a13cc02912b609e44d4415989de056213cc029136e1f9c72982018b2e26aa084c7a5142500a610089ab1642)) (q (ReplayFast.packedGroup 6 0xf742008a7d13d22384684874e8803169c3dd87b7041a1cfc5e082db13c627246848d0d10590f764db85dd0b4e25944b488e51226379453e4381936e17741c287b50a1a169c13682c7095e163410d87d306720f741c0895f12d2226c489857f180e03544ec8aa30f290e065e0838087bb17742d38a7d13d223942fc4381936e169c3da87bb0f6e083451289e30aae1b5c2e6421b8b4e25cc4b8897711ca2c844898a7d180e10020b8c48f184614ca03ac5010a1a003c03a84af043605c4077899f003626ac4db85a70a862fd449089d9221e27a203ac50d01de01d210dc1710a1a03bc4cf89ab136e169c4b88b2100521edc37d821b137208e63d18eca8437003c25789b282e31434077899f001e006c4d585a7144a086c4b889770052244c4e484af14e205c4603421b936e278c28680ef133e2fd40b8c5010a85043600d89a3135a26ac2d3801b021a26a4a2d8170821b08e44db85a70bba483c12985571922238458888e5113624344b2857f0c621edc3dd821b0262083491f810c84a7276482c8a06843719ec4db850d0b4e2f0463b8253043627a2129c5dd0f46342482c874f140e23846484239936e1ed428685a712e22c840b889a9022e16343d1923d043712bc1b041718a1a1eec00780ef26be12bca3541178b4e26dc4b88b210a661b0c3dd87b7041a25dc48988af12e623942ee857d0afe1204083812f1922281c87c8117133d04be5128c071fb1045e28685a7136e25c459085dd0af21eec1798977122625cc4728c91140e0c2460589bf07ba261200dc9ab136e169c2868117001e48fc4d485dd025e05c411c801b198a43e45058a130cd6284200dc23902e226ac08b821b0eee26dc286800f1352177491f841f0b4e267c129896512be25a4587889b12261f3c3e98469241e15f42bf929d096a04ec3228a9510ae214402280e30036040c465863284a708e409789ab022e086c35f89b70a1a003c4d485dd247e169c7b582530aea0e0432b89a687bb0b240044381a47e26dc3e9844b1f5603fa129c50d022e003c4d489ab136e3dac17981710b4e14cc11c812f04361ddc2ee923f23d21c4c1c085670fa623a419c8c4505d607ac0248fb28473045c3f9821a82e31ed431d812f1356045c10d86bf0eee26dc286800f1352177491f85a702e247a4362856704720e046a287cf0fa6179439783391d0a019c9a28ccd1ac607c412943818b4e14344b9897112ee23c4489867f04fb18c40b48a50847314348f486bf136e003c4d485dd247e245411c89770cae413a11ccd450fa6179447483391d0a36f41ee827d00a20baa0b8c21b0d7e26dc286800f1352177491f85a70aea349c4d3865702e104be4d5811704361afc3bb89b70a1a003c4d485dd0f6a04bc32c863b047233a41c0817182e217921c0c5dd0b4e25c459088af1ed60d842368a13137a166c23843619372313c4eb42398f6a04bc31d89ab022e086c3bb86c5136e143400789a90bba48fc2d38239133e43e44d042398bba169c167823912e22c843db8f6b12f625dc489897311ca15642cf85111816122c8b242398bca23a4547412f935a045c4d789ab022e04bc10d89b70a1a003c4d485dd0c8a08e43f98361052a267c4d0905920b625c480e8b211016248a1b0c9ab022e04bc10d87f3231e26dc286800f135217743da85a712fe275c74d855902d2302c610890d05e62c844918532847319144d58117043626dc286800f135248fc3f985a70e46241a097c21b0d7e26dc286800f1352177491f85a70fe633a44d789ad0e1e08e43a6874b0c8a169c2ee870f025e1f4c07f844b1ed62acc4b2412f8bba169c4b88b21115e1edc7b594110afe083417980d5020e0bac7268821070204bc54a42398bba1f3c4b88b21115e1edc299857d0dd211547f98a8e843726dc28680eb0109045e3da821b022e15943f9848c822f108410d86b7135626dc3da850d0b4e150c661892d022e03d453580ef06c2103420482390f9e23a4397869b16ce07c40e642398a1a26ac4db8421125a1ed407a8a6b01de26a466185430d6e169c4b88239164215d44d98bc10cae291a1b0c7090d321a740cd872f0ec242ec38e8360925b1fcc10d492983362d9a492c4ad04a9108610d87b50c75086e35b89ab136e14342d3842101d612bc49285431986269c387854b043603bc81c88ef1352249e3e78ced0a45249635b840f1cd21d1434e878b1751108635b89ab136e1ed42108565081e12342808e8f1bea26a4397901d0eb22672210c6b70cf6107c4d589b70f6a14342d385431986249407c80f501de269c4d689b31352152c5e086fb12ca354c7b084ad0842370a492ccc30cf626dc28685a7095e269c4d6870f0a9603bc4d484d50a460fd46fa901d0a66354c7b08dc312ca108602c84211b01045e4d585a70a1a1ed408b47238b4e1c8c4c18e5913ad248652689dd148e2fd437d8c56847314344b9897111e22c8411c8db0920f17744be89b9137a3c34605476f8a02003c03c85668d8b19644d589b70a1a169c389850113521774391898304ae275c2ac805d11c2239412c87a31b862c3c44d896504e21f3c36284708e4709b42d38c4f140a38d2389c26d136e26ac2d385431d7e313c7118e3512be1c4c4c4420582ce0812259c56509190ace7ae83ce844b0894391927b0ac504465888b21115e413428887bb187a) (ReplayFast.packedGroup 6 0x23c459689b3236627dc2db8808841f169c3dd8f63189e0bcc4cf8e1105d233641608f6502df07c40e7410d8a1a003c4db87b50b4e25c459089b302de04fa083c9771226301c50f813f137d02ee02d8039136e32fc07b921c807300e404ac9b70036016c07b87b5240629aa01cc50d136e006c02d80f7012a1abc35b8a6b1b8a03bc4d480bb05822d1c03d8039091e2da415b4039812a006c3da805b0a1a26ac2d389b701ee1abc53580bb05823d9434a869303922d1c077861513521adc02783c12186254c36f8ce7093a25944b484d111ca244c1108038817726ac4db86b70d5e016c2a1850d00361ed42d380f714d603bc4d4821b1b8a19ec14689b3021a10e40bb87cf08d225944af8969165a23c448989f7180e2a2440440958f6a1fdc00d87b50a1a26dc02d80f705820a940e481cb0f66152405d80eb15a6236c43389a900f6041c04a84090d321cbc5b48a4d04aa1bec5234107972e2194397901d16d2095205dc01b0a1a26ac4db805b01ee169c2a182c1054a07243d985490aee26cc0868ecb133e0afc11093dd0176104410784ed0d3103de02d801b13561ed428685a701ea371407b897312e2239459087bb05e62b5c89840f780b614343da80f51b8a03dc00d82bd0a8626ac4db85a71366041c08687d30f9e0ce4397893d164e0f3c11081c9158a4f744d4861508de10442688daf09a61b5c84d410d936e1ed428685a70f4205dc50f8c07121e24344728b210a221edc1e188bc820f371415e894f0aee35dc0238b2706722d0c0bb40f78036016c2a189ab136e1ed428685a701ea041c07b89b2820f14340078543003626ac3da85a712e625c47038b210bdd03de65f912f0f9e0ce439c8b27144e292403d8b4d180d01d62d387b51e5a086c78e88f506ad016e00d850d00b601d400782bd0f6a03d41ec801916be1b043fb839d101901d600d805b057a26ac4db87b50a1a169c32d84b3093e03dc28089a900ea086c36b87f70c5e211c19c83990faa44c44d9877900a6370a07bc9ab136e1774749405b80b6259447280f71336006c32d850d0f6a12cc24f89ab0b4e322a01cc039136d03de02d895f161e2594472801b135626dc286800f135226cc2ee80f7212e1e7c61740f7936e1ed43fb8f81180103ce9228eca80b7006c4d589b70f6a169c3dd80f300b61fdc7c0899f1efa3212079c01b0f6a12cc3b840758f6a09243fb405b935626dc2d387b50a1a1eec179801b001e26a42ee805b01d63c0c07b91ff189e46cc18188e12346226c608405b8a1a003c4d489ab136e016c51589ab136e143400789a90bba169c4d98c07121e23947389096807326a44d981250bba46cc60389be803726dc1b2850d007226a4077899f001e006c2578eca8037143400d8075135600e44d4812f01de267c00786af136e169c3da848f01e6110c83d93be81e7143401c89a901de267c76589ab136e041c2a185d70a1a006c03a8039135204bc247800f0d5e1ed463480ef133e3f7433e874507d62e9420a847b0b2203cc01b8223021a2a844ce410d8bd2179c2d3897116421edc3dd8ec3041a20b2083c50d003601d44d58039135204bc00786af01de267c083810d136d04be00780ef044904362d390391a7d041e6e28dad19d23b2a01cc075003626ac3da850d0b4e00e408386af207204346e282cb1b59041e4d585a7136e00e44b88b210f6e1774457857d09021eec106857f020e25dc4898973125601d432c810d025e0eac00f88b907ae155c6038423213629e4238842b0ed904be01c897311ca26ac00d85a7025d043601c897311ca25c403a801b1356169c086812f85fa1442086c6b90b4e2c8481b4039935626dc2ee80750036169c0868039247e1f3c0978f690a22014c1e182531d0a1fcc2f24253936e48fc3e7872f279a2d6c30380670cf21b8447f82c7096d04be2ab8253144e1ce43f98a2a807326ac00d8075021a26dc2ee86590a1a169c357812f0f9e1cbc6d7869b07ea10bc0cb80390dd2158c1e185110aae37146d6841904a500e64db85dd08d21f3c3e985a719ce354c256896512be25a425a889b122615fc09d882b152a22cc428803917ea094428b851306270eac23e855707ad094601e810501c500e6397867b136e177428689d913ba155c6038a030a2227a43a78039078e12bc36687fd04a226e2097c0750d5e26ac4db85dd0036169c28687a313b2155c28883c30ce61ba467389691226301c4f484af0bed04364db85dd0cb214342d388e11622239444d890d12ca15f42bf87b70f76035437482f3021a1e8c91e89d90d5e301c33a89e908e212bc363933d0faa267c19c88ff05d90436106857f020e15f424087d30f9e11a409d84b5105901d600d89ab136e169c0868075135217741c0923f025e27644f189e507ba155c322900f0d4e23844728cb907f21c143838b0f113620843e98469071215fa097c9ab136e17741c285a7080225cc4b8897711ca2c8445789130f6e14cc3dd857d0afe12043618107041a04bc6488a27104e191444f8857052a09641894401935626dc2ee85a70f9e1cbc20088e111ca226c4b2857d0f6e10342994401936e26ac2ee87cf0b4e1fcc200440d88aa1ba436f44018bba3c7439c8a7c870326ac03a89a9021a006c3f9838087bb276464889e287030e0433d89b70bba1ed42d3858d043605c43e784690d86))))) (q (q (q (ReplayFast.packedGroup 6 0x3664e189bf0d7a0f7a049c00102ce26a44d585a70072150c00d87b50fd23dac4af889b0afa0ecc4b489131366301c2bf896511ca143415e8b5f122a36ec6e28e07140e287c3268c210a22120c01e810b1c92235203ac039003600043f487b5136601d40499485240e0af413d8496812700040b389a90072150c4d585a700361fa47b5895f113615fc419804500ea0a3404982bd0c1e169c7b5895f113615fc022857d12d2244c4b288e512ce30842898511064a120c081813100a60eac144819f021a00847e18837109e233c41587fb04a2118439b833d031d024e7b589691226259447885a7138626f44e489cb0a9614c43e688c5216a142464040758002059c4d480390a8626ac2d3801b0fd23dac4af889b0afe15f44b4891312ca23c4472826d1366301c06c8bd3133e0dbc03a809281b30a042a5852d1f7638fc6c588ba8127169c7b5895f113615fc2be89651256247c15382a500f606e404985570a960a045248a4717362d249f8886f075e036416840938b4e3dac610896512be25a448f88e511e224ac44d89130a2238e49088f8b0afa15fc192848307560a045248a47173604c427f81ba80eb0b0c06e403980021f9400080930fd201d401c8167135226ac2d3850d0f6a037415e8b5f211e1a8c0cf810d1106117c24b94eb151d043650b8a1110de284a06ec9a10002059c4d489ab0b4e035c4b288e5118e266a06bcce70f76313c6ab91e0812701d401c800102ce26ac2d3850d0f6a15943f287e90f5e2e74049908f033e026c441845f092e14e416e409b8b4e285c5088999140d024e00081671352143404988191379024e949800102ce26ac2d3850d0b0e23944b290b680eb00043f4850d012e00043f289b305864adc2b487e9012600e403a89ef1946033c21e83750fb6151a03ac0010fca1a8c0b389a91356169c24792070a6640744b2896712be451448f8947126e226c26f8783135a198c8068203135e26c40bd8057030e177c2bf8bb501ba035c0f14039800200e43f488628073006c0008167135226ac01c80751a5e1fa415e8a17130626f410291b3142a23944b2901480eb000403a809a81773ce450b40958a22019c81d4039935602544438038812b000403ac2bd06f100e64d5801b0002169c3da80150ee21af42b28205089e0f0c28888e512ca313c958401b8fca00064db80010f3e26bc00d80390d6602541ea801b012a01d43b84095936e49740004075936e00043cf801b007227fc4d7400180721fcc01c877700361ed428689b71356025405d89a900020af403a85490aae15647bf8985012e371203ac26d0bba169c03a87d308d217c4086890d0c62385c1c3882f1ed620ec010410d8b4e30d203ac5a712e225dc489827c804325944af896911ca226c48985130afe302c7e6803d00c100064d585a7136e025405d89a90bba43e401c801b0a1a008403a86590002313c184896512be0fc44728b0f113611a42f8857d0afe12d44178825116e215412885150626145a000c6b90b4e177487c899f0eee0a3407b897112ee244c605895118ba000207bc7d30f9e0ce439791171ace1c2c74286e1152201440f8804f11d501d601089ab136e025405d89a90bba00e400d85a700ea52144e489cb026e4144a0893f9104203dc35186bf137e045c1fc88cc81ef26dc2ee80f7021a1d2c466413792ca25a447289131922302c4df868512f901d64d585a7136e025405d89a90bba43e403a899e8043006c4d585a7136e025405d89a90bba43e44cf80390d66008408687d30be20ce403a80210cf6006c4d585a7136e02ec4d485dd00721ddc4e48137181624344858b2118ee1d3a09bc5dd051a14344be89511bb624ec15389c31b8a01ec26a8e28821b26dc2ee85a712e225dc08b8b21122620c46278f2881ef26dc2ee85a70f9e0fc44bb81170612244c4188f28804300e4359801b1356169c4db80bb1352177414680210e5e1f3c1f89039061215242ac89511d8d008601c86b3003626dc4d5850d0d5a447c1fa81c90d9e0edc2198935004238bc85681b323d237e43748924817700e428689f8812b00e4286809513f226a204ac0390eee26ac4db85a70bba025416780bb161e226c3e987cf08d20d542be857f096a038416a8a9510661b341d9874f0ca21ff205dc01b13561ed42d388e112be1eec9b082f3017502564d589b70bba006c14687b50b4e016c470895f0f760bcc04a89bd01770af414380530a2615242ab8f7f140d02564d585a7136e257c3db850d0f76083448588e10bba00e43bb801b2366095c68682c31d5e281c2ab904d000218c44b881371b09016e587889b0fa6016c3e740758bba169c28687b5189e0c244b2895f07e22394587889b0fa611a42f8857d0afe3d0419c84b501aa189c4158a95155622cc42888d1004e094408085150a2e038c2ab83ab08fa097c1eb8ed308c1016e234857d0afe04ec25a88a2807326ac28685a700b6150c01c800f1352025403a897101762c8445787bb0afe0bcc79f40759356006c02d854301ee00e404a8075136e32fc2d390f10f9e019c719810d0f763d8c62782f3133e38441748cd905822d1c0f5804f07762b1a086c50d001e25944b488e5122626cc6038739144e42b484b40758a1a003c4d489b7197e0a343da85a71e060e2c03a81710a96107c08687cf08d2083c4b2895f11ca) (q (ReplayFast.packedGroup 6 0x45e34d8c43237904263d48756820b14346e287b5074605dc3d48406812b025400087dd0d3600043f2850d003a1f7404a80d3091e26cc0b389a9135646f41218521188634e406bcb9d203a100c4d140d382ce1a6434d91bd1886066c20a8f52812b00043f289b30fba1fa40b389a91356169c35787ad013600e403a896511ca268c64889ac80eb169c7b587b701ae0bcc374863e807b4a4461440398d5e123c2998cd10d461abc082402d935600040b389a90b4e143485b8d5312ca259c4af8969075e23944a3889b1226144c2888c290afe3f3401e847d015a1b0c46a401d800200e43ef801d005a196c286893b1b8a00043f280390fb6150c16181671356169c00c82210996131c6d7869921861eac85b896512d2239448985130c62014c0ae80d28073007401682c3000200e43b48b05044100e6000807506d2070c00e91831356169c3f2803912d2244c04a4105a03a30a204ac02d00021f944d989ab003a196c2a185a7180e0ddc46489a280eb1f84000402d803a0004016854500020074016809500ea1f8204ac769234a2c148ce409381262c143b4807481270af459383cf06f2203a03acbe3151d00e60b3935d115a51aa016c01d0002059c4d489ab0b4e1fa40168f6b0f6e0bcc37487e5007232345ec87631f6e4d743af86e0807326ac2d38001003a1fa401687e502ce26a43db86e91ed60bcc4d993611782188c2bd91e0805b00043f480011b5626ac2d38969122614348f48543174618bc269863112ca23942898511078623c400e84e112f605a40528a070a5e0fd4880401d851a00040b389a91356169c01c854300ea152401681090fd21f94049801d12ca259c4af896911ca23c444d89130a2615fc3188ba313660c9401e81311d7214c46408991131e1bec113401d812601d43d780010fca00e408487e902ce26a44d585a728d63dac00e82f30ec5024e03a87af021200e400081671352143404a90a701263dac17982871ef635ec2f140938cb201d400087e50072042428685770fd2107c01685490a86059c4d489ab0b4e25944af896911ca226c48985130a2215f42bf8631174626cc049803d08fa0eac75c80d91b3a19444c840958cb201d43d787ab000200e4084850d0aee1fa420f802d0a92150c0b389a91356169c00e8965020a239404a401d9ed64d84179836f003a2d12082c5a70a1a25944af88e511e2226c289851121a208542be857f007a11f41d583d70c9a04146ce88b310ae213c12e826712fa270c7cf80e2821301d400085750212045c09d87e9140d04ee0b38883061226fa08bc03900ea15d40848a1f144e028c01685490a860a340008167135226ac2d3850d0f6a040c7b58c2112ca259c4af88e511e2381c44d85110a621424721857d08fa0eac09980871902210c45a8441044e0f5a084c0390a8600040b389a91356042408b41378b4e09dc60341178b4e1f947b58fb91365042603a85750072150c0008167135226ac2d3850d0f6a0bcc3f287e91366301c487890d1c0e22bc029857f226203545a2935e805b01d401c800113561e5c0169077021215d408b8174821304dc00080750a9200e42a189ab0b4e1fa40848c2102d226443d28988826f00e4000813b20d20c2409b413b82ce220c09bc7e90211045e83e8daa805b00043cb80750a9200e42a18167135226ac2d3850d0f6a196408180d905e6045c2bb80a3005a301c487890d1c0e22bc029857f226203548348b4524b5045e4d5800102ce26a401c854300ea15243cb8659020603642d3841f005a1fa408488831e1e41a2084c1091415040e6d5800081b3169c7b58c2112ca257c4b488e51136244c28985110afa15fc1928483180e00f41d5813107ae3674459884f119e20ac12884610e6e077457240758072150c0008167135226ac2d3801b0fd203647b5807512d2244c4d98c07022e00b40518559181604245d1402d82061e940168a26822f26ac2d38039003600040b389a901b23dac4d98965123e01d43cc879720ee1bec0c79069022e04dc1394117831e00e406c807520ee00040b389a91356006c7b5906912ca247c47289b3022e1bec114813a831f26ac01c801b0002059c4d480d91ed626cc03a90770df6259448f8797057a2d7c3518663033e0a24029813b91f2269a09bc663055a1a8c3d941178df642a463a8a4881b3000401c87e90036150c0b389a91356169c17980d902164d7c8f08b4501aa15fc44d89b312be2f02085c2f302ce26a44418bd9033e043206cc2f300021fa42a18167135226ac2d380d9121a26cc0498c0711c2226c2bf80d5168a267c9af82f9057a245450340d985e6059c4d48b21115e1edc2be857f0dd2115406a8b4526be4d745af8bd90cde19b2049c2f30a8600040b389a91356169c4d98c07012646cc1848983215a281a049c0930ab2302c289896d1379024e081854b0a26014c89889bf215a25f203ac01b0f6a000401c87e90a86059c4d489ab0b4e14347b5896512be25a447288f11136244c2bf89b3180e01d40498833008a042c06c82bd122a37147038a071842014c605815d069e2612085c6590a8600040b389a9135646cc12e81030a9642a41d484831b39024e03a86590036000401c816713523dac4b489131356150c2d389b3180e259447888e5012603648d980dd020726248568a1e81bb152c29688bb1f75) (ReplayFast.packedGroup 6 0xf0c397801d005a478c2a180150fba33840488c431956407c477890d019314348f4862f1746134c5f2852c8123022c28691e9003600742a180390002059c4d489ab0b4e1a8c35e87ad203a30d4477890d128619fc4d982d3064a3f34242408b8a1a47a400d8543003a26ac2d3809080f3169c03c8965164a282c4eb8983142a2fdc3268a1280f3478c286888d11e226c440b89a70cfe1934849405982ce26a4021c97b064e268201cc99b00021fa400087e500f2022c01c800102ce26a44d5804301a6028c4d980c90c32149c2d380590113313c4d0405984b2259444688570c9e19444d082590b4e0c245de80590ffa022409840d3811600740008167135226ac2d3850d062e034c12c80d712ca23948d9897a81af169c6278d0d0f6e285c4c1870104e203940a2404380f2022c021802d003a00044d585a70195034e1b08b4f290d032e102899d04b22684a778c4e819300744ce40899086176c2ef8a95011216ca021c0790086006c04589ad003a26ac2d389b30c8a1bec21b90e8811700b44d7801d2179010e01c8527005a00740008167135226ac4dc89cb290a2724615803d8f4e169c5e089990df61a94437896512ce2c84874900d031224ac4a3822704ca0f2c1e980050ffa184c37788d7152a1cc42ef84611aa500e6016801d0002059c4d489ab0b4e1ed42a191e30072028c01e81030eee03242a5808b1372272ca4289c917821bec352896512ce257c6a988f10086089c14884b10a0a20ba045c54b0b4e022c4b2895f12d22394478889b1226144c8548e391f1615f42bf8c050c620ea4065813310ae2f4c6c982508197152c2968e391b160372045c5a7189e2f045368861011503268f189dd1386138c14085fc807b269c01e8079805a26ba01ec99b135600e4051801d005a478c2a1800102ce26a401e80011b561964051800102ce26a44d580790117152c2d3808b16222c8445782fb0a223d0c04ac2db0afa0eac76083d68117152c2d388ef121a022c28988e512ca32e47a191968117152c2d3890d0c6223bc7c581330a5a0ff402f8059232e05ac187885b01b219443fd40798a96169c28687b51402313c184863d12ca0364477890d11ca037201ec54b1bc6218452888ee8073266c4bd850d003a150c0008167135226ac2d391b311c223944768965189e1fa433f4035866a291a016c0010fd200f4016850d007247a42a1801d0002059c4d585a70f6a00d435986b7133a130404d868702ee2664320898e806b00f4016850d0072150c00e80011356169c01a853312ca25a447889130cfe302c4bd403582ce1d7c08b8034807b00e400e800102ce1434357803d0ebe22b43ef8034807b0004357803d0fd201e4016850d007247a42a1801d1356169c04583c30a2202464708b1111ca23b448689650cfe2e8c4d990150369022e3da850d23d2169c33b8443035e1edc384896512d20fd447889130cfe2e8c605810912fd00f601e80758fd2000201ec659005a143401c91e90a8600740008167135226ac2d387b513363afc62783090fca25944b491f3134e2394478891301b21e5c06e403980021fa4000801d005a005401c8167135226ac3f2803d091e02443578094807b000400e802d002a00e43f2867b02ce26a43e589ab0ebe022c3d686af013600f403a8b4f14f900f636187b5231e14346d685a7173a026c1d1807512ca259c4b4896b11ca251c48988130a2200f419282d30ea60d0c0b48128811700043af801d005a005401c850d0116280c34c86bb01a6470a04ac08b0002059c06480950ebe22b429f86988193000400e802d002a00e43f289ab0a1a36b40b389a9142e26544f985bf13350256000801d005a005401c87e51356268404a85bf11b902562d384e1136240544b48913175e25ea045c08b082610540008167012a1d7c5b3869b03362a3a04ac001003a00b400a80390fca1ecc1668167135226ac24785bf01231ed42d3901d173a14cc0f089670db629f2045c01d005a1ecc16687b50002005401c87e5231e059c4d5850d0d321a74384875f0ed21f6c85d819b1fba151c8e6901d0136267c23581f680731adc2b2840f0fca3372016c001005a16ec3f287e90cd200043f4802d0a8626ac00086b7003a22fc2dd809502ce26a42d3850d006a1da43b5803701221c24204821901164d7c9b089a712be152c44d8c210afe057401c4091800214340b38c428073035432f403582ce00d434d8c43039900b60008dab13561ddc04a800102ce26a42d387e9005a1abc3d6803901361d7c8e180750bae3f6c4b4402d8002025400e8167005a1d7c8e186990d3613bc0488a031926079c2624091806a082a016c777091e00043f489ab012a059c4d4850d012200b467480c901ad00b600e80010a1a00d40168daf18a61484217409180021fa44d58777012a169c28687690ed61f6c01b809102ba05240a380cb0a863714610863105e62434175938281971ddc24789ab012a00040b389a90b4e14342b48ce9256e151c15680cb085e035a065c19f11fe0bc44cf8ea113350246000876b0ed200dc00c850d020a15a46748091019633cc32f410580021dac3f4801d0a1a00b454382c916e207345f8402d8a1a37142a187771356007400081670b4e1ed480e8b9d020a05dc04d846b005904c609b89a2812b007400081670a1a1f7404a86b71d1e))) (q (q (ReplayFast.packedGroup 6 0x169c01a85590006107c0028c0b02d2243c4868c2111ca2c84457830d061614445e08094800b077c0004003806a028c01c800500021fa44d5800d003600b40b389a90a1a000c5098a07013602ec09b82f3151e0c440248d54800726ac01a85590002006c00e81671352169c605890f121a245c4728b21115e204c28985110006267201ac97b13560034293802d003a00040b389a9006a007e4ce801f135d00f6397819d01b500d64d68039001a0b242b4800500021fa44d581671352349c3a885030032008c78b881d035e0a141798130804b33640f9802192620bba00fc645007900164d5801b007209b400081671352169c4cf80050aae15643f4801f0df61c0c380897b00422a9ca358d27140d00864b2895f11ca226c2be857f1cf203844038823107a22dc03082df0a2d007e00289ab0ab225ec00081671352267c4d585a70a1a42dc4af889b0afe037c0708e7912d2244c4b3894712ca23946a980050ab2155c006803904da33a43518025006a007c0108ee90c661e247e1822b1ce900d62d3802508fa137c28b91450f120184115883b105d009625484b52289007e01c800d19d21a8c164800102ce26ac28690b712ce24dc4b288e504da00b42d380570a2e018441b883d107220ac403824b0602335400f85b5144d008600289ab0c5a00040b389a91aa612a426f899f0b4e143485b895f113615fc06f80e11cf21fa42ac8021103e35944678f1f201a0eac23087371b2d00860008167135226ac28690b712ca247c32c896b10262394006801b007209b4016801d0b4e0c04010883700c2145c1d58025021a2be47e191fb0721009610181a119aa200406d88d30d861182010cf1f201a198c1d581a10ff5007e5b689ac800b00043f4899f1356003400d803904da00b400081671352169c0128c070c5e0c9426f803512ca259c4af88e5126e226c288857d0afe39e41d580e101be015c37d802101b61b0c23088d7000a007a010c5a712be226c2bf80e10afa25944728511075639e40108f09103e192c4678d9708c100862d3895f113615fc070857d12ca239428883ab0602001446b8461176a45aa002c6590b4e257c44d857d12ca239428883ab107e001401081a10219015e1d583d71b3a22cc45c88cf1056007c230873703b21c0c1a64035933e00040b389a9154e2682012c90f121a239459088af0a221edc9ae946b0afa0f0c37484550cd900364d5800102ce26a42a1800d133e169c2868075006a47a40128a0b1746307455340258a1a00d48f4805700ea26ac00081671352007401680390036150c00689b3133e478c136802500f21af40338a75111100d602b8075135600040b389a9003a00b401c801b0a8600348f185a7059215d45b6946b134e25944b4854b11ca23c4489803480af01d44d5800102ce26a400e802d0072006c2a1800d1366267c8f1826d134e015c5138a1305f204da02bc5a71e26281c7249092804b015c01289910f9a29b202bc9e30f9a25fa012c261065e26b2006c01b1366003400087e90a8600b44d585a7004a3bec5054025801a1ed401c80010a8600b400e8167135226ac2d3850d004a29245138683180a04dc164890f05e60a1c0298e06804b006c006802d17be14346e287b5000200748f1854302ce26a44d585a7004a04dc603830b121e24344958e070c7a1a2c08840259346003600d803900021fa4167854304da00b400e8167135226ac2d3850d001a009469386bd23d2022c28883c3002a015c47788f11642243c65c92870f6e26cc5d1848322ca1bb40da40578a1a47a48f185a70f6a513c33f86870192243431e8489134d009600d848f003a00b48f18543007200040b389a91356169c299896512d223944788913136600942ba82c9134e152c01acf8b0a2618c403d805302ba0332012c5a70a6625a4489896511e214348f4944f0cfe00d45d182d30d4a015c0da400d8122006c01c80010fd2007401691e30a86059c4d489ab0b4e14343618c43001a034c8f480d700fa144c288805307860a1c7d9828b1fc600940f5821f0dc6432c89487b10c1101f600d801d0002059c4d489ab11c223944768965006a2f044d9400d8a1a00040b3803918861b0c04887b50fd2007401691e30a86172c4d489ab1a4e1af40338d1b01ae4d1436f802707724264025800d006601f2048c03900021fa400e802d23c6150c0b389a91356143404886c318861d9c3b2803706e6027c69386bd00ce035c33982eb077603c204fc00101221d9c3b2803706e614340b3803918861b0c3f4801d005a478c2a189a91356034c06b8d1905d2027c08d40d78a1a47a416785a705e63fbc3dd847b12ca257c4b488e511e2226c48985130a2219fc2be857f1746398472183ab11a9027e090804902b6027c92b40d38a1a00040b3803918861b0c00d802d003a26a44d589b305922534029881d074e034c2a589dd1492291c140803c81a7006c3da803900020b3c00e802d23c6150c1368167135226ac2d3850d0a26238458888e511da226c4868965197215f42bf84e3216e3dac16d8e3f11aa4592048c01b0f6a00e400087e9003a00b42a18167135214342e589ab0b4e520c04885751a4e0b243928533203a1ecc3df89651aa6400c4728455134e1114223854b094a3fbca8a40918002059c4d4850d23d226ac2d380390fd2022c28980530a22) (ReplayFast.packedGroup 6 0x264d4859d0002007416487e7198600a400687b5136e17ac07c800912e200e47c6910f04622762004c50d16423dac1798008809300f400087e71986001400687b50a1a26dc9758049135216740bb83a30bd608c43e9850b12e602044728540809300043f38cc3000a00a428689b701de267c5468049203a24f487f918f0945012600087e70a1a03bc546899f001a4bac01e80050f6a26dc02489e313b225fc4eb89dd1a762ab48878c47153225ac2d885af10263f0c8c7838c8093268428680ef133e098400087e7151a00f400280490e5e397c445918f12f63c644d3404984c200043f38cc30a1a26dc21a90ff12e61bec446898f15a2291a002c005007b00a44d94005803a003401e80050d5e14347ee8a8f134e00043f3803d1986003400e80051f7e1434014918f136e01244d480ef025e267c546893d198e26744b9897104c2223459088570bc252345d386550ca6020c3fd4049800200f4006801d000a3efc97586af00910016006850d005200043f389b7001e26a400289b3027a163c4ec89e51142277201ec00d003a143401480010fce26dc02b8fbf136604f400791f51352167401e805f0bd643e44cf806112e23e345ad88e90672019c1594061801a49dc02e405f8002003402b8029027a269a02bc01d057a1ed4286802900021f9c02b86af1fc221ec4d489a700021f9c4db87a1003a0af46bb85490d5e00043f389b70b3a01742f5903911de1f4c7c88f9880af143400e82bd214e2a3c02b405d803a2c44590896e80af14340078029001a1e3c0004005934200043f389b7001a00a4286800f1352015c4d980010fce48fc286800f1352167400e8029136e0b9c002899f0bf64d8a002c0670009015e28692eb025600f402b8a490b16277202bd23f0bd618dc58493cc809300043f38cc30a1a00740068fdd005226dc2ce9039086a1cbc2478c53039a090c11e8ccd151a17fa01cc0a7241d00d60b9808f01a1007600e80298fe2000200ec00d00021f9c4db86210a1a0074077835914d5007600689a300520074016c55b12f500764d4859d0052007400080350fea00b201ac59d139231c44e7402d8a1a1ed44d982ff18e225944c788e5177500a600680010fe204f44d987f5003a1f9c4db802d14d5007e3f385d0803b0004310800d06b200043f889a7007200a400e800d0a1a007c01a4039801a49dc4d34035936600344d480010fce26dc4d78b1b134500a600e89a9001a00043f389b700521abc35c8039006a26fc4e189cf1142272a01ac0010fce00a4357803923ea1ae400e89a90b3a00344db885d13661fd401e89f512ca257c4728b0f0be200d40248a1f0b6e36ea024c54d134d00d62898e3900be00d44d3403d940e282c4508a128073003439e800080530034000862106b200043fa8899051a00740fc8029133500d62f587a1161e226c59688cd0afe214407140299352167400087e7136e00a43cc87a1077a26241848cae805326a42ce800d00021f9c4db8029006a260c50585eb1fbe016c47040358b3a27d44b2895f11ca23c458785f1006a01747ef85130ab6287a01ac59d0a1a26244c28c791c9e3d447cc8e3906923202014c9a9001a00043f389b70a1a1ed4167802903b625c41a086f91f1a262200ec0010a1a0074077899f0fce26dc3f89380803f1abc11d401d8a1a003c357800d00021f9c3da801d19861fd43f8813d059a3f8200ec50d001e1abc28c800d8a1a00043f3800d0fe203aa006c0010fe2000400e87e7001a267c4db801f005e1e8c3cf89af0d6e0f544ce401f800214343da87e701ea266a00ec7b50a1a00043f380f50ba2003600087f500021f9c4db87f1010a00043f387b50a1a00343f880f501de26a42ce801f005a273c00e8a16805b00043f389b70a1a03bc4d4859d0f6a10e44af8b0f1136269c2f587a11f1a07a40b8857d0afe0ce4397845501aa1b7c1758efd0de5007e00087e7136e1ed4286800d0fe203d407789a9136624ec2ce843912be2c3c4d385eb042e267200ecc4f12ca23944bd8fdf134d003600087f10019006e0e881d3122209146b3400d8f6a1434000800d0fce26dc00d80850ae21f9c35b840f0fea0f54606850317120b3486280bd03fd006e3da850d0002003400d86b7081e1fd41ea8c0d16821a7416687610ac242ea00dc0010fce0232006c7e70fe203d2000c0010205000e17989228003003400080031356149c01c802d003a059c4d4850d0f6a007c3f48067000a2a3c00581af1d46008c9218e1f05920a12002ca8f03e62054370824503a5000e4d8801b091e000c4d5802d0002059c4d486ed000a289c5ef8402800b26ac26b800380021fa44d08039000200342b280031356059c4d485df0bb6006c016801d0b4e00143dd8965125600d469386bd002a33741fa803d091e26c44d786ed0b4e323c22e864d133a1e9c874868f04ca2b6201ec2e1111100d64d5800102ce26a40068527005a007400fc01f1359001601c80030bae00344d5800102ce26a42ef85db003600b400e87b505e60be4186830b133e001401a8bc1160e25944b3896b11ca251c40980490c4a00f477440498df6169c28983e500a6207c7e1828710561e243c182ad0c5208d41c940358002007401680390036003400185d705f2267c4d680058aca349c35e801519ba102c43c8a8e800726ac00081671352)) (q (ReplayFast.packedGroup 6 0x146011832309ee134422a83c10afa01442c9812c811f371402783bf0782031c047836723420a8c36f82210e2e49fa063c07b134e3e948928b6902aa1cbc1758abf0dbd026e07780451886026c3d68f7a813703bc0228c4301361eb4026c0ef009a05bc152409b81de26a43f189b7008a1ed476f807b0fd6023419c912f12e626cc47880c701362692063ca63271628e204dc9ad135610b44d3408d808a01940778c4308e61c443d686af1eba0aa402783c107760cfa022c7e30fde011403282370ee1011629387b51dbe1fac07789a9018e107c2dc808d015a481c3f189b7135617745478183134a16544d7879f0f9e25cc4b8892b10ae22bc2bf857d008a26b45838b4b09620ebc6be408d818e15942dc87b51dbe01943f580ef011a1fac04d8a8f210646a403687e30ee9023638c8abf036e2a3c28181f3285e33648d486230546102c2a3808d0989031e0328770810f00044da87ef1dbe26a4043893b0d6e16e46b780c68193270c21d8f0e818f00044da87eb091e3b7c00a89ab134e02a62ca850d23d21e840f4897312ee239447889130a220f0c06440878a1a00044da808700ca02a432d8304815300044da87eb091e01941678edf0a1a26a46b78dc5056e2da43d081e912e625c42cf891f11ca23c44578c4114fa148c2ca81070a5632442bf857d079636544df408780ca1fac35780a90ee2310c108403f8f4a00444d48527240e1fac24787b51dbe22c412c825d04be1f8c4db8d6f16b625cc47880c70a922da429683fd007e1ff41a4824d10860e3415a8086818f149c00887b51dbe1e9490388b104b21f8c6b787eb136e2d6c4b9892b04ba24cc24780c70f4a0ab43d986a3200e1a240e0822d01a353544d640c78f4a004490388b104b2267412d899f0fc626dc29387b51dbe35bc3f58b5b12e624ac12e80c70fc626dc90387eb091e0044068838d06720d24026803f0c160aaa068c24d007e23644d640c780221ed476f87e31ade47d43f589b716b625c4499848f03aa26b44d88ae91b95030e3f5848f00221f24374802103aa1b4c4d8402180420ba2060c0bf091e238a05fc6d912e902f63d186470dea2ba4331845d030e21ac57b845710d902ee68789aa816719744d040a78e6e21d2051c30704e9027e154907f1ef500fe775825f116100e601f803881372a3c0f98f56812b172407e409199b2441c0a9811d000d0236267930d0c35022e7f783e9172a19e203ec64905b101e63018075911e0bc2039c3090d9609647bc404d85d20bc4191804c80db09041228f3d05d2223c155405792ca257c4468b0f0fa6031a01ec3e71a561ac401e83c50ada0ec4292403d87ce34ac358867700ea237c88d837d16a6147402b803d00e601b49ab8ef9160a0502039c6b116a60f9c695867700ea237c88d851d00ae0df447f84f916de00540398e6b08a6049c17788450fda24bc3af85d080af0f9c393878d00da1b2201ec51d07ce1ac403a8b5300f200f402b40798a3a1ac41f38079089e00540618b6c80f31ac403a8b530fce18ec48c8079059a030c06080b312723be203cc51d07ce34ac358867700ea237c88d837d09f213ec5b78b530ee624bc171845900e6133405f85c280eb0f9c5b781af0ced018637286e1261a132485d405f802a206a02ec7b51dbe1fac25f40578daa2522017c30921f60fc43a4802e809332fc431923c807b2c8c03686a0806b26bc66d89b0805f313c4af889b0fa60d2c18488cd10a215fc128802e805b09b40fc89b700121ed44d0830909f213ec5b791f513523b2c4cf802d0fa61f3c2f888e90672119c2cb8c4f12be226c2be8f410afe12d406a88cd272e214419b8251020200be1ad825f01c500b600484fb135226844b88b210402313a014c7e71232462442640098012268200ec1f319b2189c0f2400d9612148a004c9af0fce26dc00487f10a9d002600287f10fce26dc13687b5001226bc3cf802f133e13ec4d48803127a224c4d8922112be2c3c0f48e46801326bc3f3923f136e26741a3810e800b00044d24003a08a26b2000c0010fea0024749800d00520004004813d000a000c4b288e5135a00344d1859d00520f4401685110ab62652001c59d003a00340148001001204f40028f6b0a66000ca35402d8b3a00b46384009800a00a400e800d00120af401a8a4d1416291c50f80490df61aac1e889a9223a16744b2891f11ca2b9a01ac0291366007400482bd000a00a400680010fce26dc286803d06720f3c153807b00ae26a400780ef00920724974803526aa2e7450a894d0df61534323849880af003493b80010fce26dc7cc805d11dd00f60048005001a00043f389b7007a2894508854d009226a47c6805d12e101260048005003a0034000850d001e03bc4cf8035203a11aa01ec0010fce26dc3d0850d0df601244d480ef000a00340148b9d0a1a003c004801d0002267c01a803c80930bdc7c6403580320af43f3803b12c615cc01a403d803a0af401480010fce26dc49e87d121fe25c49de8a14807708fc56281c9079d0026002801d000200f402480a30ae60b243d986a30012267428680010fce03bc4cf8a8d134e330c00e826d001a26dc31089ad13421bec13082f9155a43ec87f91b512ca257c4b585f30bea1d040b6891f112a0a84409882b05ae0e444d1885f03fa069c70940098012269a01cc03b052d) (ReplayFast.packedGroup 6 0x70a02dc19b00ea33ba014c0250fca1f9c05689b50fd20dbc0138cbd039213e484a83cf22d226cc16180790e3e07540cc87ad05e640ac33a924712ce24dc0684025804e2dbc01289b50fd63b7c013809500522d8427c80870d02016c0f9839f00da2d7202dc9b50fd626dc878897312562f7c830403594ca298c522864d267500a60148027004a26d43f58edf135200d443f848f09f201844d987eb173a016a030c027004a26d401a887f00521fac35b8f770b120dac0f380792655016e4d387eb135626dc34880ab0f5a2e6415485511f6900d60128edf136e26a44d585dd006a26ba022d42f189a2dd40db4035804a26d43f789a1005200944da8065136e26a43f5879f008a00d4626942f12e224744ba8947126622bc01681831dbe009c286899b136626b44d5873909fe26c43758601014e0b141fb84ba806b25c44998027012a01943e480350e3221f2022c8e916b500d69038027012a1fac3e48cbb018500a601289b50fd63b7c4d489b7004e06e40e4819b16c213e48fa8029005a00bc474806112e22afc4578cd91aaa0a8c14f80d50b061154373872f135e068c4d6402f805a26d43f589b7178626cc62a86ff135d00b64da87eb0d3d00a60128edf004e26d427c86150336065c0e4809500161fac014868122e2173c20d87c50e42180c27b847909a1009601282c1168e3d941ae802716de066c67782f1239a0c640034029804e019c5b781f300c1009601287b50fee00bc01289b7005226a4013828d008a09ac4d585dd136e00b43cf8a6d006a29da016c9a9136e1ed480e805112e224342cb87cf005a482488b8035057a1ad44c984770c62157420240519642339a01ac9a90b2e26dc63b895f161e00d2022c7b5004e01143c88045004e009401489a90dd2031c4af8b0f09f2009c4db91f50a8623a45b74045804e0af4022870d1fde2a4a022c0270eb63d5c8d48079164d00be01487b5004e00bc033879116de02340d78dbc805f00943a380250052009c022802f1355011635c89190ada4624402402f936e26a42ee8597004e1ae439a8777005200bc2af8b5f00a201143cf80631322289c4e583090aba185a028c971164202244cd40458d722d7c4db89a90bba009c39a8029005a03da017c0270d7200bc15e8b7116dd00be01491f5136e26a42ee8597005e26841cb8034805f009c35c8735139603dc58485848053023c013802905821c547b24029804e030435980290e2a0652014c9a9136e00940288029018e25a4489895f004e03043598735051a0b3c022854313562c3c0fc8597005e0ef402d402f8b2e00bc4be8c6b138500be92e8597136225ec4d3802f0aa60592063cce70f72271c1848a0e81831ed401287f6815702b40604029804a1ed44ff814f0fed00960128029135a023e01380878d5e00f434840298fea0024043899b004e1fc43fa8029136e1c6c27c8076811b009c033875b16de01842d44087804a26b2036c06d0ee9014601386e90b824072012c893136e01147768659074a1bec32c80270fea15ac0128b5f0d1a1a8c15d877b00de0bcc18d819f08c644fc19540258eee1ed44d48027134e013424785c11dfa2dbc3798024809b07a44b88b211375011627c8027804e001600289b4804f1ed476f89ab134a01140138dcb0fd61ed476f80ad00ca03bc4d48595009a1f8c4db8d6f23ea1f3c4d78dcd134e10b409f810701d62722026c02701de1f8c04389b6804f03bc02287b51dbe1fbc03287eb1352023401380511886013404788310fc626dc6b791f5136600548f489ab134a16540558e111c661ce481640ab8f9e2cf4054c0a90b2a2e8a047c7b51dbe1fbc03287eb01de26a46e280c706720dbc05589b71ade023c285800d00f6482c7bd873905862ada063c7eb0f6a3b7c3f7806501de1f8c4db8d6f23ea031c06982a5058603244d940d39e6e073a064c739156d031e4d4808f1b8a2da43e7807b12e60a9c15588f1058606e4a2a89b30dfe2ada026c0ef008a310c028808d0fd61cbc03681cf009a02ac15582a505861f8c027930d224902ae3da8edf1b8a1fac07789a906720dbc4db8d6f0faa023c4b9800d11e2482ca2a8dd5265210b44d7404d81de0134036c36b00d901360138831002a01143da8edf23d21cbc0778c4300a201944d481cf009a0ce41b6836f195a00dc4db8d6f09861f542268973078623941178c6f1349013615580271062005402880451f4a441c026804f07761ebc7774051804e023407780450f6a3b7c3f780651352310c02887e3136e35bc30a80ab127647a4063872f01a601ec5b48cc9148a282c0648a3081a71fbc3da8edf004e03bc0228c4300a21f8c30a808d136e02ac49d80c70ec200543f582a705561a5c3d78d24818f43f434c8b97081203c402782eb02b60c8c0c040ab8f6a3b7c6e280ef0fde01943f589a90f9635bc047809b01762bec4d587cb135218bc4d984e1144a26fc50384d51e1e3e64092807b26d1026e3d0890f121623c45878926811f29345228a47146210ec5fd8a1e80a303bc02280270f6a3b7c4d4833906da0dac1b780ab10ca26dc3b08dc50d320fd44d3800d801a3e32013c04501361adc00c80ef18861ed476f87ef00ca1fac4d487e30f5a1eac4db8d6f0c2a023c15482a70d261a5419c836d167624fc74a89a71f9205fc7c68971115e01445528d13004d)))) (q (q (q (ReplayFast.packedGroup 6 0x2aca001c9a90112008c4da8007001600944ce89a7018e1ea44b2899b04b2000c42b4023808a13e443b89a90fce26dc00587f1091e3b7c00387f5134e01344d04007808a002c03289b50046001c6ef40238dd2407435783a0800f00944ce80870fce26dc3d180450a3e1fd48c780650fe2002c247856b136a09b4167808f22c225cc4b8888d164200dc88685a10b46022404680070d5e35dc27e83a11b6619c40dc867707d21cac3dc81fb113a1f9c4db87a3068e37f414d4007810e1fc44d98025133a021c3f389b7059e002c03289b5008a1fc43fa848f0f46023c8b0897112ea251c88689a1068e25cc48f8037173a15e42c9800712f2204c499851f231e016c4d680bd1361001e00580870fea1fc43f389b7004a26743d1916112e22c840038045010e1fc43f3800b09fa1abc27784f903d9001e03289b526fe009404387e7008a1fd427c8459166215ac175815307e63f5c003802307d900de0058065008a021c3fa87f10fce26dc012899d0f46023c8b08971164215e428f89b511ce1adc3dc82f31342024422c815909de27f401b872d1e45024604387f1136601944da800b008a021c3fa87f10fce26dc012899d0f46023c8b089711642147c8c7856b07b61ee4185834702e2164c5b7818312f2204c4ba89471266123c167805b135a26c47a4833110e22bda02dc7850726134c0ae805a811f021c3f389b70bd602364d3808989f20112043c065136a0094022800b133a021c58987e9136e1fcc3d1848f10ee26a404489ab011717740288db481131ba480e86af1651021e03289b5010e02d43fb4087804a011428f8065136a059c4d487e5135613e42cb800b004a26742a189a10d0e021c37681b51495021e02888ef00f325ec6b089a680eb150c6a58a4480db18bc31884e11535018e478806c80af25944468025062e26744db8cc300ae018c12c80fe80db358442b8647132501160228067934a01860008908808b269400089b50fde268400ec9a5000226d4012899d136e1e8c03280ef13520b3c02285950bba0072022c9a500023b7c4d5401b8d6e1fcc20c89d48017002c76f800100362692005c01b0016001200ec0291335002e0058a8f003603bc4d480bb003901065048595141d00763f18027003a006c07789a9004a267416789b7198633c4014c259055e2dec1da80b7180625cc4b88191110222bc2bf857d008204e41d9880110a6094405180e2804f01944cd401d803603bc3f18d6e8017006c0778025001607cc00e8abf154a33646aa80e90fde1f8c01386f6803b006c07789a90fc626dc00e85dd1355007600d80ef135207cc3f189b7004a26743d18ff308aa3d5c8418c4300ca1fac4748971115e26cc2c180d5220e48cc5718aaf0eea007418285650ba500762b48547081e13a200dc0250052011439784f909f626a45b78cd9220e047406a806d00361fbc3f18aa5136e330c5b08ff303ae115473b8970803701b40148b6f220e13ec66c80d505e626a427c8045004a26d42a1801b003a1fa44db8cc300ce01847f940678dd23d7c4744061936e150c397845500ce160a00dc02916de33647f781f31e6201b427d910700c204741798045004a01d43748d171df212843fb875f00f21494141801b285d01e64da856d0a3a1ebc14487b9173a067c4b2891f135e2be44d6407580522dbc66c831b03e63cc403684f90a8613ec4d49107023a001c01980d509fa00947f9808b08aa160c47e88af11e2243403a85490ada15bc28e87af0f56105c14490630d3a18dc72d8ba280eb00a45b7910709f63fcc66c811d000e00cc63d806100620114012852504fe0a0c3d9942f0d26074a036c02916de441c27d8cd9023a001c0a38061012215ac3f686430fea00747f7849d09223fca00ed10719b2047400e40679b7e1f3a031cf2505323d3450540458eba00a65b7802909fa0b9427d89310046212c02287ef06be018c3c5876100ce3bf2031c4f9004a01141b18cc309f626dc014893106be047c10489a909fa0b9406a8aeb098a115425e805b1ade160c457897111d1011601482e509f613f4498802310960544012802716ce13140df87e50fc601d2014c339004a267427d802916de07cc6aa84f900c2018c0f28ff3210648cc7ab849309221cbc571803706be2b7c0a58627136e330c02d87eb1ade1dd43ec856312e6223402281b91336421c4d0406396de35541cc8b6f1aaa2afc37482f309f207cc005802909f60ce4379806300da2b7c3b284c50fca01d677e88ad00cd01b64da8543004a26dc6618f8280c72dbc6aa8abf00521bcc104862709f601840f9800b004a1f9c0df847516ce21a4013878b00b64c3477e803d09e101860f984db0929012e3fa8902805313f4014831525aa3554025402989f626a403289b509fa0ce40128b6f09f21d6c6aa82f31fde0c74479872f15c6091c013803302960dcc4db8cc30fa225cc4b8892b164222bc01484951fe6022c22a84930922016c2a1857d0b2e25643dc86fb14ce02d420e81130ada4a3c224405b8ad6190a014cd5d1369009e55a8f58804b009c27d802506de1fa43f1802900b6260466c910703e62ad408e91cd164e0076379801c80b72dbc0134029804e2dbc01287e30fca0dbc014805b0556361c67788eb023a1714003405b804a1f941b7802700b64254161806109f20272030d48302ae) (ReplayFast.packedGroup 6 0x1f9c4db8007001600764a480848017000c4cf8edf13662ae43f3800300160af44ce82c9000e267c76f89b709f2269c00e897b135a16947528aac803b260c50885a50df62584445400b8fce000c27c85d0800f15ac76f83db007a001a001c01d0fe6022401489b3134e26ac0148031136a002c0448003003a1fa44db854321e225c459080271bbe00a401889b500160224001801d0fd226dc2a190f112e22c844bb8913008a1e742cb863b1e5628a2018c7ef003900a63fa801d803a2682013c001001603bc51d8031146500962b680ea803b00944d28061003a009601487eb136a00d400580270cb24074012899d0fca26dc4d5905b1bbd00d63f880298016016c0138035046600a201ac7e7298a3b7a014c003004e2c1c005848f135626cc02d850d0016000c0138c87004a02248f1899d0a86269c4d88611005226d40a185bd178201446a9859709ba259c4af894308b640341318937044e226c82483f68053002c0018027190e016c0448025133a269c30889b10a1a004403289a91336096426e4027800626bc01480270fca26da014c089134e009c4db816713521f9c01487e3136a26b404485431356165c4d98dc7006900fe2b686bd0efd00d6044800313461af41904029804e019c4db4027870a000c012808923c6002c3e58063136a3b7c3f5801100ca009c31c8063136a01940128f4e804f02244d38025133a018c4da8027055e016c1678025133a002c03189b5002226a4001808923c63b7c1a387eb225e25c43e58d6f1366009c014859304b225d44a3848f006a3b3c53786810a7900d6032899b0dd2002c00889a90112000c012899d068e1fac8978979102625c44b9892b111a26cc3e58d6f091e478c16782591fa20d1401481bd0b26143c3e482f3071a0e3c01f877d0c561a0401a4063804a26741a38385011625cc4bc8881111a204c031899b055e081c0394063870a00944ce8347011625cc44688f100c6021c005901d00061c6c02f8385004a26741a3808b12e622344788063010e002c80e871b1256000c04491e3011a123c5ef808f006a269c2a180910aa23aca046c02500c60e144ce8347011625cc44688f1010e13ec1c28025133a0d1c0458973111a23c40318087001640744d487f1004a1c6c044808d1339024630e8a22811b23c403c89aa810f002c80e8001004a26741a387cb0112000c0778a3b1472114410386ed138228f404387f12651021e00580031d6e03bc04480250fe2349c8f48ab080c70e14012899d068e022c4b88b2112e624ac00080030112478c0058063011a021c0778a33147628e451883830f6e1ee48058cdf09ca168c18582651765021e4d68385004a26741a3808b12e2002c5908a9d011a018c4b9892b000602248f180870fe2023c8fe93bf0b261a02047c4fb0ad624ac012899d0112000c005871b07b641042c04087870a00944ce8347011625c45908a9d011a018c4b9892b13360e1400180250112478c005899d0e36017c4d380350fae14dc0438c151321023600087cb0006002c2478eb70fe2119c0288dde8117000c012808923c6002c58c85e50fe2150a043ca6f0e36264a031c97116420004012899d068e1f2c001808923c6002c3db87b9022a0c2c03180ef1d6e28cc51d8a31070613942d0845d2016115c411406392e22c843dc830b0f6e04541798593153a24cc4b9892b004a26741a380630b261f2c00180250112478c00582cf2946272c4e689c9138619340bd868109ca26fc23f83fb103e063445240638112000c4d6868117be2dbc81e807109d5016e00189ae80af1fac002404d8fd202c2022c00b091e26d480e8003004a26dc91f808b120500de000828e806328f43ce8a3480431fac1e4400989f20012003c0091335000e00380030dd2008402286af004a00f42b183e109f2008e2cc8bcd0de20732010c02100061ba4003800b004a2674167901d136a3b7c3f580110fde1f2448089a90b261f8c4d589b70bba1e8c01489a08043002c0018021203a26d43f587291365008600186e9000e011401e86af0ac619d41f0821d036613e42cc400380061abc022803d000e00945b784f917e2071c36783e90a361ecc010917507364022010c0030d5e0114003803d09f22fc436783e9004a1cb427e8b6f0b3221dc0188023001600dc3f1892f2056008201bc61f157a1fda018c04509f2011400186af000e00943f985f707c226a43f589b50fca00f400c8023179a1bc40dc872d039a14842cc8af30f1636bc20b8033037e028401889390232048c17640318a86015c0634003804a267400187e5136e1e8c0228ddf006e000c3f589b500621edc4b287e5136e1acc011805b070a01344d5405b911a001c022800b004a2674166899b135a2c7c12c86d100c6269a026c0030fe600944ce800700061fac4da87590bba002c4cd82b9142900de00187eb136a00c43db895f161e1acc0118045004a267429d87e5136e268482c89aa8063000c3f589b500460802001c0030fc602240128cc30046002c00180111ade123c4db87cf12e6001c4ce87ef1366266c12c8857035600c45ce80be806326dc005848f000e0114012899d12921adc1568431037216244fe803103ce2dbc53f861e8007011427d8089004626d42a180070016123c012899d1352000c3f489b7198605c43e787591a8e25644b989c70c8e)) (q (ReplayFast.packedGroup 6 0xd63f28167135200642a48b95136a001c2a1801d0b2e000ca358969122601b44d9402585120a1403881670006490c19984fd1fd6084c0f280688033001c012803509361f8c00c804380de15bc16487c1000e126c00184451dea0a248aa8524806b019c0124031947235cc7414025801a00740038003133e26dc0128d270e36012409789a90bba00c4012871b134a000c00e800d136e001c0128d270e3604bc3f589b3009226a42ee826f12ee244c2ca8de48063014c4da4025936e0b240068007000600948fa804309ce35bc018803500d6310c5528f5d1af652f41e74031800e000c4cf89b50062014e660800121f22822021c0250006267c4db80070592003402189b50002150c6a289711642020c757879b001e28246608b248087000c546899d001a00944cf89b7000e0b2400e87eb006a26cc897800f12e625dc4d48d6f11ca244c14a89a50502152c2ca8c070a16144c31889a300f6014c0ae857501990096001899f136e001c164800d003a2d6401387f7133a2a3401a8261001e26a42ee8d4512e2225c457806b154a26942ca857d08aa0204372400d803a000c01287eb001a010c397848f00ca016c35782c90cb61f8c280899d151a26dc4d487a30bba34dc4b88897010a4524035c06b0e650216001899f133a0984040c1d5210a2b2c16b405b804a1f8c012800d0086019439787eb091e3a3c27c805b0f561eb428089a9003a36b44db85dd134a1654036890f121a239445785130afa014c22a828919ea1b9a032c72f0fd6123c74780031e22280c34d84150a0224a41a94043801a00943f5800700861abc67484650c0a3f745474063803a26a42ee8dad000e000c4cf87cf12ee244c4d2859503de01b47e94043804a1fac02189b280b7372c0124043801a009400e8003133e010c02d8ce90b76196c35187e3133a26dc550897112ea25dc4578947122630a428089a9134a16542ee8c070afe0a5473c8a2501c23c7c37e405b801a00943c98043003a36b4001899f0a0226a43f189b70bba26942ca806d12162c3c5d88983140e307c508404389f2003600689a6804b00344d38025000e006402187ff00b613e4049405b80b6020a021c05b000e1fdc0128019136a0004003804309362692021c167007726a44da801d231e26740018043133d00ce4da8001000e000c4cf931909e5009600385bb0d6e00940318464804b16ec4da8001001a00740038003133e28c450589891292018c15682bd0fee26740b383271351003603280050a4e0194003800d0fd600cc35780810aee1f8c01240338fd626cc03289a500761adc0068033002a0212019c033135200742ca852700ca001c00691e90b8e28444c78c0b0136129a042c0331352149c0328007001a47a4253801d0b2a1adc2e38527000e1e8426a809b015233b429640818f661f8c040403b8a4e0194003800d23d200cc4d4801d0b8e26942ca806d121e2394213400d801a1e84253400d80ca001c29385bb1b8a1fac4d982c9006626a400e85c70006267c3f189b700762a34662800d0a1625dc1fa807b122601f40ae8811204d01f631a86310b2a4eb201dc7e3136e019400385270b76371416487eb000600cc4d48c43003200ec24781e916d225cc03d88f116062c9c29181cb1e5e0dfc1fa946d0f562e2201dc5bb0592000c212894d00d6207455283c11f424c4c1948bd880670194293800302ce12bc040807d0b7600cc04180110a3200ec00c87ab28da2b32019c06502ce12bc00387f7003a171c0b389b70f42000c4cf8007198a25d44a3897311e20194293807d0b76371425780810022230c07685070a5a14c41f783f500f600645ce80850f563a54067803300d613d455294fa810b2b1400880ed136616ec003801d0f662fc45d58f110d3214846148761018a1ba40af407d80ca059c2578081136e1e84003801d0b8e149c001899f01f6331403e897311e236c2041c0070fed01f64bb891312e2225c4b988f1111a149c032800723d2059c4db87a10af200742e38003133e2674a0f867f000214c47b68fcf1f9a26d414a808300fa00444c786af06f502064db801d0006267c15682c9057a26746fe88c080cb13ec032407791e201e2032c00300e6149c03287a90d1a2672039c17d0a3d019600e86dd0a4e1a340328dfd13390196293868d135200747c588f71122000c4cf899d231e2f744d040638fd6016e05a89b4808b25343c38f7a806b0f8c1e640318e6a15bc0038003093601bc3bd8019226245544534029800e26ac4d789a702ce26a42ec87a5005200c42a883fb006a26cc4be87eb140226d201ac167135205a46f885510ff100c62ec8003133e28ac4df89850fd60bd42a98169136a165c610402982ce26a44d185d90aa2138468581928027149c7234009804e26cc4d082bd0032001c3ff89af0006267c4d1897b09c215740b48009136e1e7c39c8c4b12ee244c31a85d71bde004c0bc8b1e80131f8c00440278fd6002200ec9ab000f3b7c00089a50fe2001a005c003133e26746ff8db8800f1f9c4db8003133e391c29389d31c8e268400580070e361f9c4db85270006267c1a0856b134625ec2aa801d16be2674040850b1bbd00763f389b70d5e13ec03b400b934226cc27c8003133e3b7c3f389b709f626a44d387a10bd64a4487d40079dbe1f9c4db800700160ab400e400b9dbe) (ReplayFast.packedGroup 6 0x26dc0038009271d00460058009003a001c001899f02ce26a4008893b007a1f8c4da89b30a86165c78389a712be226c73c89a10012266c004800326be002c4cf8f0712d6204c4d68969122607e400e825b04e625ec05781a50aa60cf40b040118006267c0b389a90016002400e80110d5e26cc3f189b50b2e3c1c4d3896912263cac4d14011803a1cd43f180110033269c2a8802a8023002c0b389a9001200740038003133e26d44d985430b2e01b448682791335002e3f28003133e00240038ecb000e26dc00587eb136a00040048003133e1e8c4ce8011138228246c882790682196c4548b14802326dc27c925c801b000c90e400b800e1f944db80090006267c7658027197d002600e80070006267c00680090592002c3f58eaf136a0044000800f198228e450e8a09164a26a44b288f11bc6009c518400b8012006400583e30085002e004800d00320b245b6800b240e00740038003133e003c4d489a5000226d43f189b70bba0a544ce8b59005e43c40dc8973160623c403d93f68033003400e8011001e26a46878011000a268c0068011001e26a400489b3003a001c0128019012e1f8c91f89b71faa269200cc011001a003c00389b3006200744d48861134d004600480070ea9002600487e5002226d4003800d0032002401385430016000c4db91f500b649c402489af12e625c449589b100422d7c2a489a7241a14d2010c6a30d724ef490b40098022001c3fb800d135e00444da81671352000400c89a50042007400c800d005a00244d3402d802226d400c852700a500ae2a98984804326d400e81671352165c0038003133e391c29385c70f86371c5bf40118fc6008400580111352006400687eb091e00744db923f0bba018c27c8034804300344d7801d001600444d487e3136e177400c800d0fd62f7c001899f0f3e4d6c4b9892b0012410200cc01900560af448c8021000900ae00c800d04da007401587eb0fca26dc02f876f006500ae00a8019005601743f180e68057463c4ce801d0006267c4da8059000e16ac07340198032009600689ae803300340059207003a000c4cf80251352006428680010b2a26d43f5848f00560af404f802d008e060c83f83cf067205543f1837f136e088c2ee879f04de21ac4b88269196222bc2bf857d01be0ebc2588a96805700944d48019001626743d3800d240e000c4cf826110b221cc419891b10ae251400089b50fd6123c00e8015005a26c44d989ad1c6e01e437587810cc20fd42b28cd6804b003400382b0803300340059207003a001c001899f00320af44d2856d16be1a8c35f80250fc626d4332859702161ef44b2895f123e226c4d686630cc2067c1448bd900e20ccc27c81fb16de150c2bf857d03060eac23e8da8804b002c24782bd001a481c00e8003136e17743cf826f12e624ac34481b916060f3c0aa84f9013a011200cc003133e267413085790016107c00e89a1135a26c400c848f13661bac26e40198fd600ea005c00b134a006400e8887001a002c007804100560064012803300ca003c01989a9003a1654001899f133a09843f189b7151a48fc2ee829500aa1f4c2d6897312ee239444689130a2614442ea8db9026a0c9401c80a5075a2b644c84041803200948c7402b80560064005800d001e00940198007065a1f8c6b7803480570034005800f1352010400e8595003236b40128003133e2674130804f1426281c0158a10809f001c00680190016003c001899f135200944ce826100ae0104027803280af26a44c887a711f5013e4ce8003133e00742ca87eb04c226bc3d3831f121e12ac4d940418016006400e8dad001a003c01280330fd626744d480071412261c51e93ad02d224142534033936a00cc0008c58804b002c02b802500060034005800f00320074003804f008201a43f189b5000251ac5048987147a28749d6896912262eba034c7e31981010600789a9003a001c001899f136e0104034404f804a0af4006800b0032429c04f8d7b000a0cb4892804e808317746d68595008228e44c38a3d06821e7c0b4807d167a1f4a034c01d001e26a44db85dd000e36b4001899f00d23c743cf826f12e625dc472891300da29f2034ca39141228f49d6879f0ccd0096006800b001e0064002802500ca003c621843e80cb000c35e8ac0804b0064005800d057a00140018d2f0fc6027c04c81ad008d002e00c800d000600942b6801509f200fc00582bd16be011435f84d9032e066c0e2828917b201c455d8743164e027498687e3092d002e00680250032005427c803f00ca00648c784f9001a001c00187eb0fc626dc546800b225d019600e8003136a016c0b389a90fca165c032896528d501964ce80770039016e0038064804b13e401287e300320034003805b00cb150c01a405b8fd6181415e86c1008a1ecc28e84d9032e0a22029c0070a86268c00e85971b8e26ca012c007004a1fdc0138025001a47d40018019003a139c4d480b3136a00744d48597001a000c4cf80070a8625c45908053164a50ac2a98a0a80a707d44b94035936e000c8c7803480172ffc0054049936e000c0068007055a0af40138543006b002c5ff8d44804b26d400c800d003a001c001899f02ce26a43f28025057a13e43e18b7f134e150c05c855106e2243a012c7e5001a0094024855f006901263d98b950d81))) (q (q (ReplayFast.packedGroup 5 0x1fcc07540018012003c0068015000247d4001899f00223b2a006c0070fe60532000c00705821fbc000801701e9000600387ef136a000400880151b220032008c7f5000d003e0048015000e000c4ce8cc3001e004c4da800100221fc42f692b4802300240008a31136e000c4cf80070a8628d45c5897311e22b4c5c9400f933a001c0088015001e26dc001899f0fd61fc44da8d6f0002183414a4015800e1fcc0038015003600463f78010802b001c3f785b90fe600464da80010539002600489a30016269c00387f30022004c003863b0161004e3f780068023001c3fa87ef0965002e3f480068013001c004800b0fea288a005c527000e000c3f9800b12921fa416385d08017062c00387f30ada002c1608003058e4df2005c007122a1fa43f7804a8013001c00482c113461fcc2b6891512921fbc02640098b8e001c001899f133a1ea400487e90fde26dc4da83510fa625c459082790852001c3f987ef136a1fa4310800315a612e4917921509f60bcc58689a88013001c4d187ef000e1fcc00a899d0f5218842938009007e0132004c0070006267c4a487e9058e3b2a003c0130042009c008800b001200740b389a9136600a401680070cb200f43578bcd0fc61b3c4da83e10b2e008c3748051121a268c79589c30056282a003c9a10012266c0058009004e000c4cf8011000e059c4d9801d133a20a419d89a921e60bd40178d07071a269c2a189ad049e09343d487e3136a353c2cb950f236a3b9c32581b0805f000c4cf88a904f22422016c9af0053002c00480270022001c0b389b31352267400e867b0f4e1f8c4da899b134e150c2cb8dc70052032c4d1402b8006267c008899d055e0bd419d800921e6002c00e82790b2e0c9c517888b11522ef4139873b1366058c88a8187030a06a4149885f10823942014c011133a1e9c00e800900064d7c586902312c9009e27c802180ce004e008899d0012001c001899f047226da008c009000e000c4cf8011002603cc4db401380c2004a008c011001216e43b84013934a004c008c011134a018401040259d3a26d2008c011004a1cd44d0802702ce26a43f189af136a001c2a1800b1366269c00e85970006267c592895f1136259c4a389650d461e9473c857f01be0384014825b10ae193c32888010ffa16d44249049104500a6004899a804f004400480070006488a012c9a10012266c00e89a70b8e00240fc80150022002c001899f04b60bd40128167135200a401f89af12f626cc4d687a502d2154c03f864520ca215c64187c7122622ac1ff8e7307290096005801d0006267c4db91f526b637043544011802200864d38003133e) (ReplayFast.packedGroup 3 0x20d200bc0050012000c005807300261a3200ac4fb0011002e00589ae802713e4004400f801213e400387f50a85002e0048e470cf6003c0058013136e00344d98007000a00243fa80010fde31242a8898d0e36240a007c00f1c8e0022009c5d7136e001c00280090fea0b1c0018543163e05e46f7400f800e1fd400085270aaa002c2a1800d000e1fd44db80011892299c4db800d0002121c4d94005800e1fbc0078004802301d44c6400f801a26cc27c8003003e13e44d3899b0002000c4d5854309c2003c53585bc801f00042a88003133e004c012400d8fe6001a004c9a5006e001a000c9a3000e1fa400480070002)) (q (ReplayFast.packedGroup 2 0x240028003001601cc009800f0fea00044cf83510f461f4c4b988f10022006400b899d0f46003400387ef001e000c4cf83510fa625dc48989b5002a26a400085970a51006600b899d0f46003400380090fde00143fa800f0006267c1a887d312ee244c4da80151352002c03980130002107c5228a4d0032) (ReplayFast.packedGroup 0 0xe221400b899d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h58 h60 h61 h64 h84 h105 h122 h123 h125 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3321,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1067 6),Z4086,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1768 u3 3),Z2413⟩,⟨⟨Z484,Z3566,Z484,Z484⟩,⟨Z1309,Z4160,Z1309,Z1309⟩,(R u6 Z1915 6),Z2606⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,Z1490,(R u121 (R u105 Z2102 105) 121),Z2767⟩,⟨⟨(R Z791 u72 72),Z4018,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1585,(R (R Z2301 u41 41) u61 61),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1103 70),Z4104,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1800,Z2435⟩,⟨⟨(R Z526 u67 67),Z3606,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1356,(R u70 Z1950 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3780,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,(R u105 Z2150 105),Z2796⟩,⟨⟨Z852,(R (R Z4035 u20 20) u84 84),Z852,Z852⟩,(R u128 Z1629 128),Z2337,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3422,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1152 71),Z4122,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1837,(R u128 Z2481 128)⟩,⟨⟨Z565,Z3651,Z565,Z565⟩,(R u124 Z1408 124),(R u71 Z1993 71),(R Z2696 u84 84)⟩,⟨⟨(R u7 Z704 7),Z3826,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1538,(R u105 Z2207 105),Z2815⟩,⟨⟨(R (R Z919 u3 3) u20 20),Z4052,(R (R Z919 u3 3) u20 20),(R (R Z919 u3 3) u20 20)⟩,(R u105 (R u65 Z1684 65) 105),Z2365,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3491,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u57 Z1229 57),Z4140,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1875 u5 5),(R Z2562 u58 58)⟩,⟨⟨Z599,Z3707,Z599,Z599⟩,Z1457,Z2028,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z746,Z3874,Z746,Z746⟩,Z1563,Z2254,Z2844⟩,⟨⟨Z1022,Z4069,Z1022,Z1022⟩,Z1727,Z2387,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1074 6),Z4091,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1775,Z2420⟩,⟨⟨(R Z496 u3 3),Z3572,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4167,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1923 6),Z2616⟩,⟨⟨(R u6 Z642 6),Z3757,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1494,(R u121 (R u105 Z2109 105) 121),Z2776⟩,⟨⟨(R u1 Z800 1),Z4022,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1595,Z2311,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3380,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1118 7),Z4108,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1809,Z2444⟩,⟨⟨Z543,Z3615,Z543,Z543⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1962 7),Z2653⟩,⟨⟨(R u70 Z677 70),Z3786,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1525,Z2177,Z2802⟩,⟨⟨(R (R Z868 u2 2) u20 20),(R (R Z4039 u20 20) u84 84),(R (R Z868 u2 2) u20 20),(R (R Z868 u2 2) u20 20)⟩,(R u1 Z1644 1),Z2342,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3432,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1158,Z4126,Z1158,Z1158⟩,Z1846,(R u57 Z2496 57)⟩,⟨⟨Z574,Z3656,Z574,Z574⟩,(R u124 Z1417 124),(R u71 Z2000 71),Z2706⟩,⟨⟨(R u71 Z717 71),Z3830,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1543,Z2223,Z2820⟩,⟨⟨Z939,Z4056,Z939,Z939⟩,Z1698,Z2374,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z457,Z3517,Z457,Z457⟩,⟨(R u57 Z1235 57),Z4145,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1884,(R Z2567 u58 58)⟩,⟨⟨Z609,Z3713,Z609,Z609⟩,(R (R Z1476 u89 89) u125 125),Z2039,Z2753⟩,⟨⟨Z758,Z3878,Z758,Z758⟩,Z1567,(R u124 Z2259 124),Z2849⟩,⟨⟨Z1037,Z4073,Z1037,Z1037⟩,Z1736,Z2392,(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z3337,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R u70 Z1089 70),Z4095,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,Z2425⟩,⟨⟨Z507,Z3579,Z507,Z507⟩,Z1336,(R u70 Z1935 70),Z2626⟩,⟨⟨(R u6 Z650 6),Z3761,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1500,(R (R Z2138 u41 41) u58 58),Z2784⟩,⟨⟨(R u1 Z808 1),Z4026,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1611 u64 64),(R Z2326 u125 125),(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3386,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),Z4113,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1825,(R Z2458 u64 64)⟩,⟨⟨Z554,Z3623,Z554,Z554⟩,Z1378,(R u7 Z1971 7),Z2676⟩,⟨⟨(R u7 Z688 7),Z3801,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1530,(R Z2193 u41 41),Z2807⟩,⟨⟨Z889,(R (R Z4043 u20 20) u84 84),Z889,Z889⟩,(R u1 Z1656 1),Z2348,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3443,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R (R Z1184 u8 8) u20 20),Z4131,(R (R Z1184 u8 8) u20 20),(R (R Z1184 u8 8) u20 20)⟩,Z1850,(R u57 Z2503 57)⟩,⟨⟨Z578,Z3663,Z578,Z578⟩,Z1430,Z2005,(R Z2721 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3839,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1547,Z2228,Z2830⟩,⟨⟨(R (R Z948 u67 67) u84 84),Z4061,(R (R Z948 u67 67) u84 84),(R (R Z948 u67 67) u84 84)⟩,Z1707,Z2379,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨Z466,Z3524,Z466,Z466⟩,⟨Z1277,Z4149,Z1277,Z1277⟩,Z1892,Z2586⟩,⟨⟨Z618,Z3719,Z618,Z618⟩,(R (R Z1480 u89 89) u125 125),(R Z2060 u72 72),Z2758⟩,⟨⟨Z769,Z3882,Z769,Z769⟩,Z1575,(R u124 Z2266 124),Z2855⟩,⟨⟨Z1045,Z4078,Z1045,Z1045⟩,(R Z1744 u66 66),Z2398,(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3352,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u70 Z1097 70),Z4100,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1795 u67 67),Z2431⟩,⟨⟨Z519,Z3593,Z519,Z519⟩,Z1346,(R u70 Z1944 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3769,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1510,(R Z2143 u58 58),Z2788⟩,⟨⟨(R u65 Z824 65),Z4031,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u128 Z1617 128),Z2333,(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z368,Z3413,Z368,Z368⟩,⟨(R u71 Z1142 71),Z4117,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1829,(R u128 Z2469 128)⟩,⟨⟨Z559,Z3641,Z559,Z559⟩,Z1402,(R u7 Z1977 7),(R u124 Z2684 124)⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1534,(R u105 Z2197 105),Z2811⟩,⟨⟨Z898,Z4048,Z898,Z898⟩,(R u65 Z1673 65),Z2358,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z431,Z3462,Z431,Z431⟩,⟨(R u57 Z1220 57),Z4135,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1860,Z2541⟩,⟨⟨Z587,Z3675,Z587,Z587⟩,(R Z1451 u61 61),Z2019,Z2729⟩,⟨⟨(R u71 Z732 71),Z3861,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1553,Z2236,Z2836⟩,⟨⟨Z1008,Z4065,Z1008,Z1008⟩,(R Z1718 u2 2),Z2383,(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3557,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R Z1294 u58 58),Z4154,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1903 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3733,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1485,(R u121 (R u105 Z2093 105) 121),Z2762⟩,⟨⟨Z781,Z3886,Z781,Z781⟩,Z1581,Z2276,Z2862⟩,⟨⟨(R Z1054 u69 69),Z4082,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1752,Z2406,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3323,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1069 6),Z4088,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1769 u3 3),Z2414⟩,⟨⟨Z490,Z3568,Z490,Z490⟩,⟨Z1312,Z4161,Z1312,Z1312⟩,(R u6 Z1918 6),Z2607⟩,⟨⟨(R u6 Z635 6),Z3749,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1491,(R u121 (R u105 Z2104 105) 121),Z2768⟩,⟨⟨Z792,Z4019,Z792,Z792⟩,Z1586,(R (R Z2302 u41 41) u61 61),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1110,Z4105,Z1110,Z1110⟩,Z1801,Z2437⟩,⟨⟨Z527,Z3610,Z527,Z527⟩,Z1365,(R u70 Z1951 70),Z2647⟩,⟨⟨(R u70 Z673 70),Z3782,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1517,(R u105 Z2152 105),Z2797⟩,⟨⟨Z854,(R (R Z4036 u20 20) u84 84),Z854,Z854⟩,(R u128 Z1632 128),Z2339,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3424,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1153 71),Z4123,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1839,Z2483⟩,⟨⟨Z567,Z3652,Z567,Z567⟩,(R u124 Z1411 124),(R u71 Z1994 71),Z2700⟩,⟨⟨(R u7 Z706 7),Z3827,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1539,(R u105 Z2209 105),Z2817⟩,⟨⟨(R (R Z921 u3 3) u20 20),Z4053,(R (R Z921 u3 3) u20 20),(R (R Z921 u3 3) u20 20)⟩,Z1693,Z2366,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3495,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u57 Z1231 57),Z4141,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1880,(R Z2563 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3708,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1462,(R Z2033 u8 8),(R Z2750 u125 125)⟩,⟨⟨Z749,Z3875,Z749,Z749⟩,Z1564,(R u124 Z2255 124),Z2845⟩,⟨⟨(R Z1025 u5 5),Z4070,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1730,Z2388,(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3331,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1076 6),Z4092,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1777,Z2421⟩,⟨⟨Z501,Z3574,Z501,Z501⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1924 6),Z2618⟩,⟨⟨(R u6 Z644 6),Z3758,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1496,(R u105 Z2112 105),Z2780⟩,⟨⟨(R u1 Z802 1),Z4023,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1604,(R u105 Z2313 105),(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3382,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1120 7),Z4109,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1811,Z2448⟩,⟨⟨Z550,Z3616,Z550,Z550⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1965 7),Z2659⟩,⟨⟨(R u70 Z679 70),Z3787,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1526,Z2179,Z2803⟩,⟨⟨Z876,(R (R Z4040 u20 20) u84 84),Z876,Z876⟩,(R u1 Z1647 1),Z2343,(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3434,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1167,Z4127,Z1167,Z1167⟩,Z1847,(R u57 Z2497 57)⟩,⟨⟨Z575,Z3658,Z575,Z575⟩,(R u124 Z1420 124),(R u71 Z2002 71),Z2707⟩,⟨⟨(R u71 Z720 71),Z3833,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1544,Z2224,Z2823⟩,⟨⟨Z942,Z4057,Z942,Z942⟩,Z1701,Z2376,Z3211⟩⟩,⟨⟨⟨Z459,Z3519,Z459,Z459⟩,⟨Z1237,Z4146,Z1237,Z1237⟩,Z1886,Z2579⟩,⟨⟨Z610,Z3715,Z610,Z610⟩,(R (R Z1477 u89 89) u125 125),Z2042,Z2754⟩,⟨⟨(R Z760 u8 8),Z3879,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1571,(R u124 Z2261 124),Z2850⟩,⟨⟨Z1039,Z4075,Z1039,Z1039⟩,(R Z1741 u66 66),Z2394,(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z3339,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R u70 Z1091 70),Z4096,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1786,Z2427⟩,⟨⟨Z510,Z3581,Z510,Z510⟩,Z1343,(R u70 Z1938 70),Z2627⟩,⟨⟨(R u6 Z651 6),Z3762,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1502,(R (R Z2140 u41 41) u58 58),Z2785⟩,⟨⟨(R u1 Z809 1),Z4027,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1612 u64 64),Z2329,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3388,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),Z4114,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1826,(R Z2459 u64 64)⟩,⟨⟨Z556,Z3632,Z556,Z556⟩,Z1381,(R u7 Z1973 7),(R u124 Z2678 124)⟩,⟨⟨(R u7 Z691 7),Z3803,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1531,(R Z2194 u41 41),Z2808⟩,⟨⟨(R (R Z892 u66 66) u84 84),(R (R Z4044 u20 20) u84 84),(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,(R u1 Z1659 1),Z2351,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨Z421,Z3445,Z421,Z421⟩,⟨(R (R Z1210 u72 72) u84 84),Z4132,(R (R Z1210 u72 72) u84 84),(R (R Z1210 u72 72) u84 84)⟩,Z1851,(R u57 Z2505 57)⟩,⟨⟨Z579,Z3665,Z579,Z579⟩,Z1433,Z2011,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3840,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,Z2230,Z2832⟩,⟨⟨(R (R Z949 u67 67) u84 84),Z4062,(R (R Z949 u67 67) u84 84),(R (R Z949 u67 67) u84 84)⟩,Z1710,Z2380,(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3540,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R Z1291 u58 58),Z4151,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1895,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z619,Z3721,Z619,Z619⟩,Z1481,(R Z2061 u72 72),Z2759⟩,⟨⟨Z772,Z3883,Z772,Z772⟩,Z1576,(R u124 Z2268 124),Z2856⟩,⟨⟨Z1048,Z4079,Z1048,Z1048⟩,(R Z1745 u66 66),Z2399,(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3353,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1099 70),Z4101,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1796 u67 67),Z2432⟩,⟨⟨(R Z521 u67 67),Z3596,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1347,(R u70 Z1946 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3775,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,(R u105 Z2145 105),Z2790⟩,⟨⟨(R u65 Z830 65),(R (R Z4032 u20 20) u84 84),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u128 Z1620 128),Z2334,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3415,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1146 71),Z4118,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1830,(R u128 Z2471 128)⟩,⟨⟨Z560,Z3642,Z560,Z560⟩,Z1404,(R u7 Z1978 7),Z2685⟩,⟨⟨(R u7 Z700 7),Z3823,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1535,(R u105 Z2198 105),Z2812⟩,⟨⟨Z911,Z4049,Z911,Z911⟩,(R u105 (R u65 Z1675 65) 105),Z2359,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z434,Z3469,Z434,Z434⟩,⟨(R u57 Z1223 57),Z4136,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1866,Z2547⟩,⟨⟨Z590,Z3689,Z590,Z590⟩,(R Z1452 u61 61),Z2022,Z2730⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,Z1555,Z2238,Z2838⟩,⟨⟨Z1013,Z4066,Z1013,Z1013⟩,Z1720,Z2384,(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z474,Z3559,Z474,Z474⟩,⟨(R Z1295 u58 58),Z4156,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1905,Z2594⟩,⟨⟨(R Z628 u69 69),Z3735,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1486,(R u121 (R u105 Z2096 105) 121),Z2764⟩,⟨⟨(R Z786 u72 72),(R (R Z4015 u20 20) u84 84),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1582,Z2280,Z2863⟩,⟨⟨Z1057,Z4083,Z1057,Z1057⟩,Z1754,Z2410,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3325,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1071 6),Z4089,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1773,Z2415⟩,⟨⟨Z493,Z3569,Z493,Z493⟩,⟨(R (R Z1317 u89 89) u122 122),Z4163,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1920 6),Z2610⟩,⟨⟨(R u6 Z638 6),Z3752,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1492,(R u121 (R u105 Z2106 105) 121),Z2770⟩,⟨⟨(R u1 Z795 1),Z4020,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1587,(R u105 Z2307 105),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1113 7),Z4106,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1803,Z2440⟩,⟨⟨Z528,Z3613,Z528,Z528⟩,(R (R Z1370 u89 89) u123 123),Z1952,Z2648⟩,⟨⟨(R u70 Z674 70),Z3783,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1518,(R Z2169 u122 122),Z2800⟩,⟨⟨Z863,(R (R Z4037 u20 20) u84 84),Z863,Z863⟩,Z1634,Z2340,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3425,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1155 71),Z4124,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1841,(R u57 Z2490 57)⟩,⟨⟨Z569,Z3653,Z569,Z569⟩,Z1413,(R u71 Z1997 71),Z2701⟩,⟨⟨Z709,Z3828,Z709,Z709⟩,Z1540,Z2214,Z2818⟩,⟨⟨Z935,Z4054,Z935,Z935⟩,Z1694,Z2368,(R u128 Z3199 128)⟩⟩,⟨⟨⟨Z450,Z3498,Z450,Z450⟩,⟨(R u57 Z1232 57),Z4142,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1881,(R Z2565 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3710,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1468,(R Z2034 u8 8),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z752,Z3876,Z752,Z752⟩,Z1565,(R u124 Z2257 124),Z2846⟩,⟨⟨(R Z1027 u5 5),Z4071,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1731,Z2389,(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3333,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1077 6),Z4093,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1778,Z2422⟩,⟨⟨Z503,Z3575,Z503,Z503⟩,Z1322,(R u6 Z1925 6),Z2619⟩,⟨⟨(R u6 Z647 6),Z3759,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1497,Z2117,Z2782⟩,⟨⟨(R u1 Z804 1),Z4024,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1609 u64 64),(R u105 Z2315 105),Z2888⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3384,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1122 7),Z4111,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1820,Z2453⟩,⟨⟨Z552,Z3619,Z552,Z552⟩,Z1375,(R u7 Z1967 7),Z2674⟩,⟨⟨Z682,Z3789,Z682,Z682⟩,Z1528,(R Z2191 u41 41),Z2805⟩,⟨⟨Z878,(R (R Z4041 u20 20) u84 84),Z878,Z878⟩,(R u1 Z1650 1),Z2345,(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3437,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1172,Z4128,Z1172,Z1172⟩,Z1848,(R u57 Z2499 57)⟩,⟨⟨Z576,Z3660,Z576,Z576⟩,(R Z1422 u84 84),(R u71 Z2003 71),Z2712⟩,⟨⟨(R u71 Z721 71),Z3835,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1545,Z2225,Z2824⟩,⟨⟨(R (R Z945 u67 67) u84 84),Z4058,(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,Z1704,Z2377,Z3231⟩⟩,⟨⟨⟨Z460,Z3521,Z460,Z460⟩,⟨Z1269,Z4147,Z1269,Z1269⟩,Z1889,Z2580⟩,⟨⟨Z612,Z3716,Z612,Z612⟩,(R Z1478 u125 125),Z2048,Z2755⟩,⟨⟨(R Z761 u8 8),Z3880,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1572,(R u124 Z2263 124),Z2853⟩,⟨⟨Z1041,Z4076,Z1041,Z1041⟩,(R Z1742 u66 66),Z2395,(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3341,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u70 Z1093 70),Z4097,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1789,Z2429⟩,⟨⟨Z512,Z3589,Z512,Z512⟩,Z1344,(R u70 Z1940 70),Z2630⟩,⟨⟨(R u6 Z653 6),Z3763,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1508,(R (R Z2141 u41 41) u58 58),Z2786⟩,⟨⟨(R u1 Z811 1),Z4028,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1613 u64 64),Z2330,Z2908⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3390,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),Z4115,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1827,(R Z2460 u64 64)⟩,⟨⟨Z557,Z3633,Z557,Z557⟩,Z1387,(R u7 Z1974 7),Z2679⟩,⟨⟨(R u7 Z694 7),Z3805,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1532,Z2195,Z2809⟩,⟨⟨(R (R Z894 u66 66) u84 84),(R (R Z4046 u20 20) u84 84),(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,(R Z1661 u41 41),Z2353,Z3158⟩⟩,⟨⟨⟨Z425,Z3446,Z425,Z425⟩,⟨(R (R Z1212 u72 72) u84 84),Z4133,(R (R Z1212 u72 72) u84 84),(R (R Z1212 u72 72) u84 84)⟩,Z1852,(R u57 Z2506 57)⟩,⟨⟨Z580,Z3666,Z580,Z580⟩,Z1440,Z2016,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3841,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1550,Z2232,Z2833⟩,⟨⟨Z1004,Z4063,Z1004,Z1004⟩,(R Z1715 u2 2),Z2381,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3545,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R Z1292 u58 58),Z4152,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1900 u69 69),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z622,Z3722,Z622,Z622⟩,Z1482,(R Z2062 u72 72),Z2760⟩,⟨⟨Z777,Z3884,Z777,Z777⟩,Z1578,(R u124 Z2269 124),Z2857⟩,⟨⟨(R Z1051 u69 69),Z4080,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2401,(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3359,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1100 70),Z4102,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1798 u67 67),Z2433⟩,⟨⟨(R Z522 u67 67),Z3602,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1348,(R u70 Z1947 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3776,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,(R u105 Z2147 105),Z2791⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4033 u20 20) u84 84),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u128 Z1623 128),Z2335,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3417,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1148 71),Z4119,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1835,Z2474⟩,⟨⟨Z561,Z3644,Z561,Z561⟩,(R u124 Z1405 124),(R u71 Z1988 71),(R u124 Z2687 124)⟩,⟨⟨(R u7 Z701 7),Z3824,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1536,(R u105 Z2200 105),Z2813⟩,⟨⟨Z913,Z4050,Z913,Z913⟩,(R u65 Z1679 65),Z2361,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z437,Z3472,Z437,Z437⟩,⟨(R u57 Z1225 57),Z4138,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1869,Z2548⟩,⟨⟨Z593,Z3690,Z593,Z593⟩,(R Z1453 u61 61),Z2023,Z2736⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,Z1561,Z2241,Z2839⟩,⟨⟨Z1015,Z4067,Z1015,Z1015⟩,Z1722,Z2385,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z478,Z3563,Z478,Z478⟩,⟨Z1306,Z4157,Z1306,Z1306⟩,(R u6 Z1912 6),Z2597⟩,⟨⟨(R Z631 u69 69),Z3737,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1487,(R u121 (R u105 Z2098 105) 121),Z2765⟩,⟨⟨(R Z789 u72 72),Z4016,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1583,(R (R Z2297 u41 41) u61 61),Z2872⟩,⟨⟨(R u6 Z1060 6),Z4084,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1760,Z2411,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3327,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1073 6),Z4090,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1774,Z2419⟩,⟨⟨(R Z495 u3 3),Z3570,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4164,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2615⟩,⟨⟨(R u6 Z641 6),Z3756,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1493,(R u121 (R u105 Z2107 105) 121),Z2771⟩,⟨⟨(R u1 Z798 1),Z4021,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1590,(R u105 Z2309 105),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3378,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z1116 7),Z4107,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1805,Z2442⟩,⟨⟨Z530,Z3614,Z530,Z530⟩,(R (R Z1371 u89 89) u123 123),Z1958,Z2650⟩,⟨⟨(R u70 Z676 70),Z3784,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1519,Z2170,Z2801⟩,⟨⟨(R (R Z866 u2 2) u20 20),(R (R Z4038 u20 20) u84 84),(R (R Z866 u2 2) u20 20),(R (R Z866 u2 2) u20 20)⟩,Z1640,Z2341,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3427,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),Z4125,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1844,(R u57 Z2493 57)⟩,⟨⟨Z570,Z3654,Z570,Z570⟩,(R u124 Z1414 124),(R u71 Z1999 71),Z2703⟩,⟨⟨(R u71 Z714 71),Z3829,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1541,(R Z2221 u123 123),Z2819⟩,⟨⟨Z937,Z4055,Z937,Z937⟩,Z1695,Z2372,(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z453,Z3501,Z453,Z453⟩,⟨(R u57 Z1234 57),Z4143,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1883,(R Z2566 u58 58)⟩,⟨⟨Z607,Z3712,Z607,Z607⟩,(R Z1475 u89 89),Z2038,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z755,Z3877,Z755,Z755⟩,Z1566,Z2258,Z2847⟩,⟨⟨Z1035,Z4072,Z1035,Z1035⟩,Z1733,Z2390,(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3335,Z141,Z141⟩,⟨(R u70 Z1086 70),Z4094,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1780,Z2424⟩,⟨⟨Z506,Z3578,Z506,Z506⟩,Z1330,Z1926,Z2620⟩,⟨⟨(R u6 Z648 6),Z3760,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1499,Z2135,Z2783⟩,⟨⟨(R u1 Z806 1),Z4025,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1610 u64 64),(R u105 Z2320 105),(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3385,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z1124 7),Z4112,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1824,(R Z2456 u64 64)⟩,⟨⟨Z553,Z3620,Z553,Z553⟩,Z1376,(R u7 Z1968 7),(R u124 Z2675 124)⟩,⟨⟨Z686,Z3791,Z686,Z686⟩,Z1529,(R Z2192 u41 41),Z2806⟩,⟨⟨Z880,(R (R Z4042 u20 20) u84 84),Z880,Z880⟩,(R u1 Z1653 1),Z2346,(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3441,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1178,Z4130,Z1178,Z1178⟩,Z1849,(R u57 Z2502 57)⟩,⟨⟨Z577,Z3661,Z577,Z577⟩,Z1428,(R u71 Z2004 71),Z2716⟩,⟨⟨(R u71 Z723 71),Z3837,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1546,Z2227,Z2829⟩,⟨⟨(R (R Z947 u67 67) u84 84),Z4059,(R (R Z947 u67 67) u84 84),(R (R Z947 u67 67) u84 84)⟩,Z1705,Z2378,(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨Z463,Z3522,Z463,Z463⟩,⟨Z1275,Z4148,Z1275,Z1275⟩,Z1890,Z2583⟩,⟨⟨Z616,Z3718,Z616,Z616⟩,(R (R Z1479 u89 89) u125 125),Z2049,Z2757⟩,⟨⟨Z766,Z3881,Z766,Z766⟩,Z1573,(R u124 Z2265 124),Z2854⟩,⟨⟨Z1043,Z4077,Z1043,Z1043⟩,(R Z1743 u66 66),Z2396,(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3351,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1095 70),Z4098,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1794 u67 67),Z2430⟩,⟨⟨Z516,Z3591,Z516,Z516⟩,Z1345,(R u70 Z1941 70),Z2639⟩,⟨⟨Z656,Z3764,Z656,Z656⟩,Z1509,(R (R Z2142 u41 41) u58 58),Z2787⟩,⟨⟨(R u65 Z821 65),Z4030,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1616,Z2332,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3412,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1132,Z4116,Z1132,Z1132⟩,Z1828,(R Z2461 u64 64)⟩,⟨⟨Z558,Z3635,Z558,Z558⟩,(R (R Z1400 u20 20) u60 60),(R u7 Z1976 7),(R u124 Z2681 124)⟩,⟨⟨(R u7 Z695 7),Z3806,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1533,(R Z2196 u41 41),Z2810⟩,⟨⟨(R (R Z897 u66 66) u84 84),(R (R Z4047 u20 20) u84 84),(R (R Z897 u66 66) u84 84),(R (R Z897 u66 66) u84 84)⟩,(R u65 Z1670 65),Z2357,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z428,Z3456,Z428,Z428⟩,⟨(R (R Z1215 u72 72) u84 84),Z4134,(R (R Z1215 u72 72) u84 84),(R (R Z1215 u72 72) u84 84)⟩,Z1854,Z2511⟩,⟨⟨Z584,Z3670,Z584,Z584⟩,(R Z1450 u61 61),Z2017,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1552,Z2234,Z2835⟩,⟨⟨Z1006,Z4064,Z1006,Z1006⟩,(R Z1716 u2 2),Z2382,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3546,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R Z1293 u58 58),Z4153,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1901 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z625,Z3724,Z625,Z625⟩,Z1483,(R Z2063 u72 72),Z2761⟩,⟨⟨Z778,Z3885,Z778,Z778⟩,Z1579,Z2271,Z2859⟩,⟨⟨(R Z1053 u69 69),Z4081,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,Z2404,(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3372,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1102 70),Z4103,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1799,Z2434⟩,⟨⟨(R Z524 u67 67),Z3603,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1353,(R u70 Z1949 70),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z668 70),Z3778,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1514,(R u105 Z2148 105),Z2792⟩,⟨⟨Z845,(R (R Z4034 u20 20) u84 84),Z845,Z845⟩,(R u128 Z1626 128),Z2336,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3420,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1150 71),Z4121,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1836,(R u128 Z2475 128)⟩,⟨⟨Z564,Z3645,Z564,Z564⟩,Z1407,(R u71 Z1991 71),(R u124 Z2690 124)⟩,⟨⟨(R u7 Z703 7),Z3825,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1537,Z2201,Z2814⟩,⟨⟨Z916,Z4051,Z916,Z916⟩,(R u105 (R u65 Z1681 65) 105),Z2363,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z440,Z3488,Z440,Z440⟩,⟨(R u57 Z1226 57),Z4139,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1874 u5 5),Z2551⟩,⟨⟨Z596,Z3696,Z596,Z596⟩,Z1456,Z2025,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z745,Z3873,Z745,Z745⟩,Z1562,(R u124 Z2252 124),Z2843⟩,⟨⟨Z1019,Z4068,Z1019,Z1019⟩,Z1725,Z2386,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z481,Z3564,Z481,Z481⟩,⟨Z1307,Z4158,Z1307,Z1307⟩,(R u6 Z1914 6),Z2600⟩,⟨⟨(R Z632 u69 69),Z3739,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1488,(R u121 (R u105 Z2100 105) 121),Z2766⟩,⟨⟨(R Z790 u72 72),Z4017,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1584,(R (R Z2299 u41 41) u61 61),Z2875⟩,⟨⟨(R u6 Z1063 6),Z4085,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1763,Z2412,Z3320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
