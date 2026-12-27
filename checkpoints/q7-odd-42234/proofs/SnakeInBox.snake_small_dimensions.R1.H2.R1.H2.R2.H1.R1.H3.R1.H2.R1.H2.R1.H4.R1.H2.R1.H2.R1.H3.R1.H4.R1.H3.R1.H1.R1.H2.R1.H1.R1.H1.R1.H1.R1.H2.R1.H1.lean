import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1835048 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 103915996881045) (lf 14564384981) (lf 3260687)) (node (lf 84628054252196339615170568) (lf 33539064504349) (lf 123710025162911) (lf 3424585)) (node (lf 123708011454621) (lf 15235342531) (lf 109412288176132714901618730) (lf 1245208)) (node (lf 12685025453) (lf 6510223437) (lf 111830139851395718072385586) (lf 123159932829786))) (node (node (lf 1695903) (lf 1515577) (lf 122610379350219) (lf 3162395)) (node (lf 10404368998033204142098) (lf 12685058205) (lf 106389051217826615441096736) (lf 3359067)) (node (lf 1315079681447600162) (lf 14362984647) (lf 1941739) (lf 116560312827956)) (node (lf 12819243183) (lf 14430150867) (lf 8523833403) (lf 12819243183))) (node (node (lf 46731190542357) (lf 12953526455) (lf 14832853205) (lf 3195179)) (node (lf 14832345243) (lf 106115691372719) (lf 1925347) (lf 3408241)) (node (lf 1384489) (lf 1053955576194228418) (lf 140203907735759) (lf 131953610063926)) (node (lf 132503030833321) (lf 121510330785941) (lf 140203773386943) (lf 132503030833321))) (node (node (lf 47832447000599) (lf 105016045559987) (lf 53332690001951) (lf 3359035)) (node (lf 14966579355) (lf 96718788228421268288241712) (lf 129757942939812) (lf 3359103)) (node (lf 129204227498147) (lf 5302214727) (lf 1085498367919390896) (lf 128655746220096)) (node (lf 12550856883) (lf 999917878962176150) (lf 3350935) (lf 12550856883)))) (node (node (node (lf 13020446866) (lf 846776247694688404) (lf 15101272277) (lf 3178773)) (node (lf 101715631349911) (lf 106115557187757) (lf 140202699612375) (lf 3539279)) (node (lf 1335331) (lf 5704818755) (lf 131407411962059) (lf 98967321215016)) (node (lf 15906349229) (lf 132506252353743) (lf 15168323762) (lf 1835104))) (node (node (lf 1812111379) (lf 35737953558569) (lf 999920078253801626) (lf 3408159)) (node (lf 120407194820755) (lf 35738356244527) (lf 106390194929469984315408416) (lf 3318163)) (node (lf 12148088997) (lf 1663051) (lf 1974509) (lf 1474612)) (node (lf 12819226791) (lf 14698602707) (lf 15906611389) (lf 12819226791))) (node (node (lf 117108257235091) (lf 12416622761) (lf 15101305037) (lf 3522861)) (node (lf 12684861589) (lf 140200551866551) (lf 15772442787) (lf 3506545)) (node (lf 89464347826477860678565896) (lf 14832738507) (lf 1080995317913600174) (lf 117660227125306)) (node (lf 1080969475564880044) (lf 990910679573217428) (lf 140203706269886) (lf 1080969475564880044))) (node (node (lf 10256777031044749778962) (lf 103916399583387) (lf 69825364451415) (lf 3522875)) (node (lf 1318945) (lf 106115557171377) (lf 1908905) (lf 3473791)) (node (lf 837765199746654370) (lf 14027448523) (lf 1007733) (lf 119860995244116)) (node (lf 12550824083) (lf 1777753) (lf 3514795) (lf 12550824083)))) (node (node (node (lf 368669) (lf 93696104730989123407855638) (lf 1794139) (lf 3211543)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 140202699579599) (lf 3473749)) (node (lf 6644129827) (lf 14295867589) (lf 1071986469458690218) (lf 117659019165736)) (node (lf 3288719399) (lf 5839167571) (lf 7986667575) (lf 1917034))) (node (node (lf 10403111059) (lf 35737953542169) (lf 53332555817045) (lf 3227941)) (node (lf 981871590655615122) (lf 34638576148527) (lf 1013431976714764496) (lf 3473761)) (node (lf 25841275035683) (lf 12175328513094859710530) (lf 1941677) (lf 102266795671606)) (node (lf 35737416622121) (lf 14698569875) (lf 15839494332) (lf 35737416622121))) (node (node (lf 810733705035423890) (lf 12416524441) (lf 8265136760400524181660) (lf 3473717)) (node (lf 2214846487) (lf 140200551833759) (lf 15906709701) (lf 3424627)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 111225898279995991999184944) (lf 128655343566906)) (node (lf 3959857203) (lf 1761367) (lf 70926084087873) (lf 3959857203))) (node (node (lf 118209782161559) (lf 855787295844221098) (lf 69825364418639) (lf 3408193)) (node (lf 35736342732825) (lf 869299194305052832) (lf 59930565173323) (lf 98966247473176)) (node (lf 3020251173) (lf 13893198023) (lf 1007735) (lf 131955623329876)) (node (lf 31339638464533) (lf 6510288983) (lf 3195149) (lf 31339638464533)))) (node (node (node (lf 1679533) (lf 855785096552530070) (lf 104576584825608357357961242) (lf 3408153)) (node (lf 50031738724379) (lf 12953559221) (lf 9371954918370892693662) (lf 3408215)) (node (lf 1351717) (lf 47834057990211) (lf 1941613) (lf 131952670539816)) (node (lf 7449468967) (lf 6107619411) (lf 1769656) (lf 139653681234026))) (node (node (lf 29138736029715) (lf 106115288719541) (lf 51133398294557) (lf 3375401)) (node (lf 2214830101) (lf 69823216705567) (lf 1013430876934635680) (lf 3359083)) (node (lf 100617059377319) (lf 129206509461699) (lf 62129856929839) (lf 119858981978166)) (node (lf 62125695672361) (lf 102762089264516544363790356) (lf 115457138711704186634747998) (lf 62125695672361))) (node (node (lf 30238247673875) (lf 94905178124558541550665770) (lf 69825498701915) (lf 3424567)) (node (lf 12819112095) (lf 9371810785588751483038) (lf 129757943185604) (lf 3449251)) (node (lf 58827831894059) (lf 1695823) (lf 111225898279994892218925104) (lf 117660629778496)) (node (lf 12282405043) (lf 119311441748119) (lf 3219847) (lf 12282405043))) (node (node (lf 963857191877664914) (lf 855786745484361882) (lf 140202833862875) (lf 3522881)) (node (lf 10625612834976808796184) (lf 13356277955) (lf 109412288176133265261609034) (lf 116558433779736)) (node (lf 90673421238059478307651620) (lf 16040714439) (lf 1007699) (lf 1753174)) (node (lf 93091568025196665124454420) (lf 53332287332377) (lf 3326221) (lf 93091568025196665124454420))))) (node (node (node (node (lf 1335443) (lf 846777897163571364) (lf 119311441764505) (lf 3293455)) (node (lf 84628054252200188107194376) (lf 35738221977645) (lf 140202833862863) (lf 3457353)) (node (lf 864779649745649816) (lf 14161633475) (lf 131407546245323) (lf 128653061865496)) (node (lf 15906250925) (lf 7583965261) (lf 1859795) (lf 1785946))) (node (node (lf 1695919) (lf 35737953558581) (lf 122610379350171) (lf 3195163)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 106390194929471084095537184) (lf 3391835)) (node (lf 11342749859) (lf 5436399685) (lf 15906726061) (lf 117659824472116)) (node (lf 16040468655) (lf 14698586323) (lf 8255266907) (lf 16040468655))) (node (node (lf 46732801155093) (lf 12416639145) (lf 14832853197) (lf 3244331)) (node (lf 10805813397) (lf 140200686117047) (lf 1859779) (lf 3441009)) (node (lf 57727649128485) (lf 7315529805) (lf 140203907735727) (lf 139650191573046)) (node (lf 132504104607913) (lf 121510599237829) (lf 17114710238) (lf 132504104607913))) (node (node (lf 47832446984211) (lf 105016045559979) (lf 69825498701903) (lf 3391803)) (node (lf 12819095703) (lf 96718788228421268288241696) (lf 1908841) (lf 3383707)) (node (lf 129205167038635) (lf 7449731147) (lf 1085498367650955440) (lf 131954281152576)) (node (lf 12282388643) (lf 972895731106496662) (lf 3416479) (lf 12282388643)))) (node (node (node (lf 2751668233) (lf 846777897163456660) (lf 14564368537) (lf 3227925)) (node (lf 6789122479188201341064) (lf 106115557187741) (lf 122610245099679) (lf 3375445)) (node (lf 2885984291) (lf 5704884293) (lf 131407411962027) (lf 100066832859176)) (node (lf 8707709976289488486564) (lf 123159329751244) (lf 7852433461) (lf 128657893703776))) (node (node (lf 1812127763) (lf 35737953558553) (lf 990912328639266970) (lf 3178785)) (node (lf 120409073901723) (lf 35738356244511) (lf 123710025212121) (lf 3375457)) (node (lf 12148121765) (lf 58829979623499) (lf 16175177933) (lf 128654940913716)) (node (lf 16040452263) (lf 14430134467) (lf 1933532) (lf 16040452263))) (node (node (lf 117110136283283) (lf 12416622745) (lf 15101304989) (lf 3375413)) (node (lf 14832345237) (lf 140200551866543) (lf 15906709731) (lf 3539313)) (node (lf 101716705222821) (lf 15906480331) (lf 1144046262788145326) (lf 119859250413626)) (node (lf 1080969475564880040) (lf 972894631594852500) (lf 70927023743073) (lf 1080969475564880040))) (node (node (lf 10256777044239291965458) (lf 105015911276715) (lf 52232909938719) (lf 3309885)) (node (lf 35736342749209) (lf 106115557171361) (lf 16175145129) (lf 3506559)) (node (lf 1053937981860438178) (lf 14027448519) (lf 958563) (lf 123159530176596)) (node (lf 6863008549520194945170) (lf 53332287348821) (lf 3547567) (lf 6863008549520194945170)))) (node (node (node (lf 147339658756124) (lf 105015777091735) (lf 52233044189211) (lf 3227927)) (node (lf 1269787) (lf 12685107381) (lf 140202699579551) (lf 3490133)) (node (lf 11476967587) (lf 116561924366530) (lf 1071986469458493610) (lf 119858042454056)) (node (lf 4228259887) (lf 6107603027) (lf 15638143161) (lf 1966192))) (node (node (lf 12013723795) (lf 31339638497305) (lf 53332555817037) (lf 3309861)) (node (lf 1286173) (lf 34638576148511) (lf 1013431976714764448) (lf 3490145)) (node (lf 30239321546787) (lf 129206509478091) (lf 1957999) (lf 105565330604086)) (node (lf 62125695688745) (lf 8043744303020015894674) (lf 15839494332) (lf 62125695688745))) (node (node (lf 954848893111279762) (lf 7084382990303170461848) (lf 1826911) (lf 3506485)) (node (lf 2080595991) (lf 7084410014100092207262) (lf 15906709669) (lf 3506547)) (node (lf 8560118009301034123400) (lf 14832738501) (lf 111225344864161882050265136) (lf 131953878499386)) (node (lf 3557187619) (lf 103367511432038939215151174) (lf 3162371) (lf 3557187619))) (node (node (lf 118209782145171) (lf 855787295844221082) (lf 69825364418591) (lf 3440961)) (node (lf 53328528777241) (lf 869298094524989600) (lf 59930564976683) (lf 100065759117336)) (node (lf 3288703013) (lf 14966972619) (lf 974947) (lf 139652204838996)) (node (lf 93091568025198314593337380) (lf 53332287348761) (lf 3244301) (lf 93091568025198314593337380)))) (node (node (node (lf 13691617436) (lf 828762948696850582) (lf 104576584816600607743361050) (lf 3424537)) (node (lf 50031738740763) (lf 12953559213) (lf 1843297) (lf 3424599)) (node (lf 29139809902627) (lf 1468220762757849154) (lf 62129722712141) (lf 100067638165556)) (node (lf 7449600047) (lf 5839151171) (lf 15571026104) (lf 139654083887216))) (node (node (lf 46730922074131) (lf 101717107974313) (lf 53332555767885) (lf 3408169)) (node (lf 6241624093) (lf 69823216672799) (lf 1859683) (lf 3391851)) (node (lf 100617059360931) (lf 129207314800843) (lf 69826572574799) (lf 123157516910646)) (node (lf 62126769446957) (lf 102762974726248130400632852) (lf 115457138711704186634747966) (lf 62126769446957))) (node (node (lf 47830433718291) (lf 94905178124558541550665754) (lf 53332690034719) (lf 3506487)) (node (lf 14966595743) (lf 9371810785588483047582) (lf 129757943185572) (lf 3187075)) (node (lf 58827831861283) (lf 5436465223) (lf 132507192107217) (lf 119859653066816)) (node (lf 12550840499) (lf 122610110881943) (lf 3227907) (lf 12550840499))) (node (node (lf 1253401) (lf 1548349) (lf 123710025195679) (lf 3547567)) (node (lf 10625756950164884652056) (lf 13624713411) (lf 109412288176133265261609002) (lf 117657945423896)) (node (lf 11611234469) (lf 16040845519) (lf 811091) (lf 128657222615126)) (node (lf 103915996995749) (lf 5973385241) (lf 3162383) (lf 103915996995749))))) (node (node (node (node (lf 1597587) (lf 846777897163571348) (lf 15101272279) (lf 3326223)) (node (lf 101715094462613) (lf 35738221977629) (lf 140202833862815) (lf 3342667)) (node (lf 1008894837821505688) (lf 8338874188302428700867) (lf 131407546245291) (lf 131951596797976)) (node (lf 12684992677) (lf 62128917192781) (lf 1859763) (lf 131956025983066))) (node (node (lf 13825851550) (lf 31339772813353) (lf 999920078253867210) (lf 3244315)) (node (lf 120409073885339) (lf 1564735) (lf 106390194929471084095471648) (lf 3440987)) (node (lf 11611185315) (lf 12101532535098593296392) (lf 15906726093) (lf 119858847760436)) (node (lf 12819226795) (lf 14295916739) (lf 8255266875) (lf 12819226795))) (node (node (lf 46732801187861) (lf 12416639129) (lf 14832853149) (lf 3260715)) (node (lf 12684894365) (lf 140200686117039) (lf 1859747) (lf 3457393)) (node (lf 89464347826477860678582308) (lf 7315628109) (lf 140203773485263) (lf 105565599039546)) (node (lf 864788446912544936) (lf 121510330671253) (lf 17114710206) (lf 864788446912544936))) (node (node (lf 47832447049751) (lf 103916399648939) (lf 69825498701855) (lf 3440955)) (node (lf 14966579351) (lf 96718788228421268019740704) (lf 7584161833) (lf 3408255)) (node (lf 129205167055019) (lf 7449731143) (lf 1085497268139327664) (lf 139650862661696)) (node (lf 12282388627) (lf 999917878962077846) (lf 3449251) (lf 12282388627)))) (node (node (node (lf 1245321) (lf 1499191) (lf 15101272217) (lf 3277077)) (node (lf 7969714099905612644488) (lf 12953559227) (lf 140202699612367) (lf 3391829)) (node (lf 2886000675) (lf 13758931139) (lf 131407411765419) (lf 105564391079976)) (node (lf 1433647) (lf 131955422773452) (lf 8523800663) (lf 131956428636256))) (node (node (lf 82814444134824463330082835) (lf 31339772715033) (lf 999919527894007962) (lf 3211553)) (node (lf 120409073868947) (lf 69823350956091) (lf 123710025212065) (lf 3408225)) (node (lf 810742502202319010) (lf 58829979639883) (lf 16175177901) (lf 131953475846196)) (node (lf 16040583343) (lf 14430134419) (lf 1933500) (lf 16040583343))) (node (node (lf 99516339658901) (lf 12953526441) (lf 14832804045) (lf 3391797)) (node (lf 14832607389) (lf 140200551866527) (lf 15638225093) (lf 3359091)) (node (lf 128105521160357) (lf 14027432133) (lf 1974385) (lf 123157785346106)) (node (lf 1466419) (lf 990909030104334484) (lf 70927023743041) (lf 1466419))) (node (node (lf 118207768879251) (lf 105015911276699) (lf 69825364451407) (lf 3350935)) (node (lf 53328528793625) (lf 869299194305118384) (lf 61030211084363) (lf 3539327)) (node (lf 1053944579064422562) (lf 14966989007) (lf 958547) (lf 1736788)) (node (lf 1482805) (lf 5973401685) (lf 3383707) (lf 1482805)))) (node (node (node (lf 1417373) (lf 105015642841239) (lf 51133398212635) (lf 3277079)) (node (lf 50029859676187) (lf 12685107373) (lf 8265145767599913156766) (lf 3539285)) (node (lf 12013887651) (lf 5839052867) (lf 1062978719843958954) (lf 1376296)) (node (lf 7449468971) (lf 5704933443) (lf 1900760) (lf 2080894))) (node (node (lf 14161207443) (lf 35737953443865) (lf 53332555816989) (lf 3211559)) (node (lf 2214830107) (lf 69823216705591) (lf 1013431976714698912) (lf 3514795)) (node (lf 30239724216359) (lf 129206375243971) (lf 69826572574827) (lf 116560447045686)) (node (lf 62126769446959) (lf 1744981) (lf 2089087) (lf 62126769446959))) (node (node (lf 954862087519248530) (lf 1531963) (lf 53332690034775) (lf 3522869)) (node (lf 86441664369572614550798358) (lf 9371810785588751548590) (lf 15637979301) (lf 3539315)) (node (lf 8560118009301034107016) (lf 15906480325) (lf 111225898279995991998988336) (lf 139650460008506)) (node (lf 3557187603) (lf 103367511432038939215151126) (lf 3187075) (lf 3557187603))) (node (node (lf 118209782210711) (lf 855787295844155546) (lf 123710025195735) (lf 3473729)) (node (lf 53330676293661) (lf 6644359235) (lf 61030076801099) (lf 102264782405656)) (node (lf 7315267629) (lf 16040714443) (lf 974931) (lf 119861129461846)) (node (lf 93091568025198314593337364) (lf 5973401625) (lf 3260685) (lf 93091568025198314593337364)))) (node (node (node (lf 148439304618014) (lf 855785096552431766) (lf 104576584825607806998102042) (lf 3490073)) (node (lf 50031738707987) (lf 12953559197) (lf 53332555800609) (lf 3490135)) (node (lf 29140078370853) (lf 118211393151171) (lf 62129722712109) (lf 102266661453876)) (node (lf 11879702699) (lf 5839151123) (lf 8523833451) (lf 11879702699))) (node (node (lf 46732801122323) (lf 101717107974297) (lf 53332555767837) (lf 3424553)) (node (lf 10805813403) (lf 106115691405495) (lf 7181459523) (lf 3285391)) (node (lf 95668787273890) (lf 129207314768067) (lf 69826572574767) (lf 1490998)) (node (lf 62126769446953) (lf 102762974708232082422267924) (lf 115457138711704186634616894) (lf 62126769446953))) (node (node (lf 30238650343447) (lf 94905178115550791936065562) (lf 53332690001999) (lf 3522871)) (node (lf 10671579287) (lf 1581121) (lf 127558517031076) (lf 3219847)) (node (lf 10994736874783114616866) (lf 6376005711) (lf 1085498367919587536) (lf 123158187999296)) (node (lf 12148170915) (lf 122609976631447) (lf 3260675) (lf 12148170915))) (node (node (lf 18143619768341) (lf 35738222026805) (lf 123710025162959) (lf 3211591)) (node (lf 10625756967207516225564) (lf 15235326147) (lf 109411845445267746617638954) (lf 119856968712216)) (node (lf 12684992683) (lf 7583965263) (lf 811059) (lf 131955757547606)) (node (lf 103915996995733) (lf 6510288921) (lf 3211535) (lf 103915996995733))))) (node (node (node (node (lf 1597603) (lf 828761849185206420) (lf 14564384921) (lf 3490067)) (node (lf 119307280507029) (lf 11658630518499183001628) (lf 122610245099727) (lf 3457359)) (node (lf 1008911880453079196) (lf 1613893) (lf 130307900334251) (lf 139648178307096)) (node (lf 15906218149) (lf 7584096337) (lf 1728691) (lf 139652607492186))) (node (node (lf 1543675923) (lf 31339772813337) (lf 999920078253867162) (lf 3277083)) (node (lf 102815008776339) (lf 35738356244535) (lf 106390194929471083827036192) (lf 3490139)) (node (lf 12148056227) (lf 12101532535098593280008) (lf 15906726061) (lf 123157382692916)) (node (lf 16040452267) (lf 14295916691) (lf 8255135803) (lf 16040452267))) (node (node (lf 10182981046451145187346) (lf 12953526453) (lf 15101305045) (lf 3309867)) (node (lf 14832378013) (lf 140200686117023) (lf 15772442819) (lf 3482023)) (node (lf 89464347826477860678582280) (lf 13758980293) (lf 140203773485231) (lf 116560715481146)) (node (lf 1080961229026328744) (lf 990910679573217476) (lf 17114579134) (lf 1080961229026328744))) (node (node (lf 10256632915856673923090) (lf 103916399648923) (lf 52232909938767) (lf 3506491)) (node (lf 14966841503) (lf 96718788228420168508112928) (lf 1974505) (lf 3441023)) (node (lf 129205167022243) (lf 100949364644900102929465414) (lf 974965) (lf 117661971955796)) (node (lf 12550824099) (lf 999917328870719638) (lf 3482023) (lf 12550824099)))) (node (node (node (lf 1376393) (lf 93696104730989123407855654) (lf 1008925627905638552) (lf 3293461)) (node (lf 7969822186296669536392) (lf 103916399665325) (lf 140202699612319) (lf 3424597)) (node (lf 6644097059) (lf 14295802051) (lf 1071986469458690250) (lf 116559507521576)) (node (lf 3288719403) (lf 1728595) (lf 8523800631) (lf 139653010145376))) (node (node (lf 10134659219) (lf 35737953542185) (lf 1810525) (lf 3277089)) (node (lf 837756402579759250) (lf 69823350956087) (lf 123709890961617) (lf 3440993)) (node (lf 1368103) (lf 58829979607107) (lf 1941709) (lf 139650057355316)) (node (lf 1450033) (lf 14698569923) (lf 1802428) (lf 1450033))) (node (node (lf 117110136348821) (lf 12953526425) (lf 14832803997) (lf 3424565)) (node (lf 2214846491) (lf 140200551833775) (lf 15638225061) (lf 3391859)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 111225898279995991999184976) (lf 1523770)) (node (lf 3691421747) (lf 990910679573102740) (lf 70927023611969) (lf 3691421747))) (node (node (lf 118208171548823) (lf 105015911211163) (lf 69825364451359) (lf 3375425)) (node (lf 53330676293663) (lf 869299194305118368) (lf 61030211084331) (lf 92369177608216)) (node (lf 1417261) (lf 16040730831) (lf 958515) (lf 128657088397396)) (node (lf 33538930286629) (lf 48934106603545) (lf 3178765) (lf 33538930286629)))) (node (node (node (lf 1679517) (lf 855785096552530086) (lf 104576584825608357357961290) (lf 3326231)) (node (lf 50029725442067) (lf 12685107357) (lf 9371954918371161129118) (lf 3359063)) (node (lf 8338730055520019054755) (lf 5839118407) (lf 1071985919098699946) (lf 128654135607336)) (node (lf 4228243495) (lf 5704933395) (lf 1900728) (lf 131957099724906))) (node (node (lf 1220629) (lf 11511056563710617518104) (lf 51133398294605) (lf 3309863)) (node (lf 1946378261) (lf 69823216705583) (lf 1013431976446263456) (lf 3539297)) (node (lf 1324083581899038754) (lf 129207314784459) (lf 62129856929871) (lf 117659958689846)) (node (lf 35737416605737) (lf 102762974726248130400632900) (lf 69826438225983) (lf 35737416605737))) (node (node (lf 1237015) (lf 34638710399003) (lf 53332690034767) (lf 3359031)) (node (lf 10805829787) (lf 9371810785588751548574) (lf 15906414757) (lf 3252619)) (node (lf 58827831877675) (lf 15906611405) (lf 111225898279995991730552880) (lf 116561118134336)) (node (lf 3959873587) (lf 122610110882003) (lf 3195139) (lf 3959873587))) (node (node (lf 819742003801809042) (lf 846779546229620890) (lf 123710025195727) (lf 3506497)) (node (lf 53330676293657) (lf 6644392003) (lf 61030076801067) (lf 105563317338136)) (node (lf 7315365933) (lf 14966972615) (lf 1007715) (lf 123159664394326)) (node (lf 93091568007182266614972436) (lf 6510288981) (lf 3293453) (lf 93091568007182266614972436)))) (node (node (node (lf 1433759) (lf 855784546461073558) (lf 122610379350227) (lf 3522841)) (node (lf 10404224882845128286226) (lf 12685058221) (lf 106390194929471084095537232) (lf 3539287)) (node (lf 1315075283132653602) (lf 13826056386) (lf 16175177963) (lf 105565196386356)) (node (lf 11879702695) (lf 6107586627) (lf 8523833435) (lf 11879702695))) (node (node (lf 29139004497941) (lf 12416639157) (lf 15101305051) (lf 3457321)) (node (lf 12684861595) (lf 140200686117051) (lf 7181459491) (lf 3375473)) (node (lf 100067236438178) (lf 981897982156300482) (lf 140203907735787) (lf 128655075131446)) (node (lf 106114751766697) (lf 102762974726248130400518164) (lf 115457101795695841518534718) (lf 106114751766697))) (node (node (lf 47830836387863) (lf 94905178124557991190806554) (lf 69825498701911) (lf 3227961)) (node (lf 12819095707) (lf 96716463925156082222497824) (lf 129757540286628) (lf 3416479)) (node (lf 102816082665643) (lf 7449747535) (lf 1085498367919587504) (lf 1572928)) (node (lf 12148170899) (lf 999917878962176198) (lf 3326211) (lf 12148170899))) (node (node (lf 84628054144109948558278664) (lf 33539064504365) (lf 140202833862871) (lf 3342663)) (node (lf 123705863938201) (lf 13624729795) (lf 109412288176133265261412394) (lf 123155503644696)) (node (lf 15906218155) (lf 62128917192783) (lf 679987) (lf 139652339056726)) (node (lf 103916265447589) (lf 123709622509781) (lf 3244303) (lf 103916265447589))))))
set_option maxRecDepth 524288 in
private def p1835048 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf7a349c6930faa07d243cc2ad0b75205640a85b890ef01841158859055e21d642e82108767000c00383b28bff17fc00e4873900a128a359c6b50d651e9e00087a70c551b8637086e30d7d21c60ed827290df0914048486d880e1812427c59d109d21ae07b84a290d3010c0fb486787ee21961c3849e90c71734157881710c3083c42fc6e70cb31b6432c485d8d3a1ad432d485b8d321b7c36748598b2201841ea485190a207d242bc1bd0aa1215621785aa90a70e441db48518d2e192a427c5350b7121361d880ae909709ec2d8484987220eea408c43f0b5d19e607b88108bd717ac33c484783ae0842422c23f03b2080a421c2a70421175e36e85d68be317c400e4841839e084201fc03f03e920fe13e82e28bdf17bc009483d8722175602183ba8ba717542e9483b808607d241cc15702b6106420b8099013a0cbc19587a8906f0e8c21347f3906e1f7429587f2906f16bc2d6844f0ff900ce01980768fbb0a743ee4505906e112428248378fea20da080c101089612ca41bc5ab0b5a112c3ee433f866e0cfa41ac5c30b8e0b1c31c483386a60c4a418c71509ca1e4a416c8290a5e14c4416482f905214b4295882d8672006c415c29d0b5d20a62d585ad05360ce2413c2330016020a19cc4450671209616185c690470a6410248218b3e205a341c6c70d05207e15a8806903b061400d481b8496165a40cc4070b3514fe29f85c2902f163c15785bc902b1f0c1e9469b8db21a6a409c3e90b311a5e37186968c0b092c2cc435f8496166a0a4c1bd02910d761ae835e8bc300742f0860490230e1c25345e5844216621dcc5e507711a3634686df0d59203e17c831e901b08fc2cd480b853216ba31ec6d90c79202629485ac8ffb14ac3fe47fb857a1fea403c45f0b1a16f2402c7cf0d551f7e2e287df0b8d200e0d480248bcb1a3c25485e50d5d144e28986e09003139c2ca47ff8c9a19c21afc35f0b71193636f864c8ffb14b400d461d8d6a1872310c6db0c410efe217827b0b5d0ee61dc856d077d17f600e80a10bfa188e36e86228ff7078410c42018402137a31fc1d9047e08622f3c5e70c7d1fe623f85c68fef113422787f58a62006a3f9c44d0b551fc612687ef89d2165a3f6c23f0b310cee19d86e08fd710142cc47e9880216523f3c6570c951f96202847f096e0f841f2836b07560c7a3f1c47f07c11f8612185968cab17ac32a47df8926150c01247dd8536006a2f4c5e90d251f6e20085988fb307dc3ebc6930fab1ad432947d38dbe1a323e8c4050b291f3e37186e08f9b12241f347cb88121652330c2410b2d17b62f686608f9309042cc47c78a4216b23e2c5bf0f871a6c36c86e68f83091c2cb47bf83b208fc10d47bd853216b23ddc6270c8b1af432247b986a6006a3d9c40d0b310cde1a483368f470e8420083e080fb073c37086e70bda1794325866f0cb207d4171807d04211ae626e84db06aa0c4a31cc3790a15143637186b88a1706b401240a38146141e2d78297052a006c282c52f0b550cee3718638866f0d2c2d5415f82be09d20c3c2cd05960092051c0a30f16168c3c08443088a006c14a818684d313142c442638a82170a0c3c5a30f02059622184450036058e29885ac815b1e8c00040a3814614143c740a384c6028c0b2816702c6167c0c38781067a0cec19b80a50012009400d80ad03d2111413445058146098c28681650a0a0b3401283730b85141605182630a1a1712134c27301ce109a131c2630b0609a4290850e8667018410842658a261a5a131c2630b5e0994060852704c616b2134c0a304c61412132c2630146059c0b182650f02167c3c7833304d2141628285ac8667141c2d642698b8a09ac2c4426588560ccc222801a84c709a43c780a304c609940b38163052e0a4c3db801b0f66162428585c48f67160c2d583530669178e2f1868d0775144e2f6868a866b137c26c84e9025909a6051826902ce058c2cf8781052e006c199c443085602961d883af0011028e05180a50b06161413b8333066a1e3c2cf8781052e0a5421583398886006a19ac333014602942c2827704f20b343d987b70a250cce05180a50b0a09dc13c81870f1e0b34165802506661ed2052c0a3014a1e3c19a87b30a2e1ee413b827503ce07a419c80088f7302943c783350f661edc2884335814a1e3c05182cd04ea09e40f381e900120cd428a87b7852e149a19ac3350f6b0a5c14a801a814b028c2cf8781014a0cf40c382770f57079c0f48008830f0a5c3da40a58a2a149c14b844504ee161c21540a3814602fc29387b68147029405180a78a4e16b2052c0a703ce09b400480a50f021ee42cf80e10b8e1e3a052c0a50a4e1eb2053c7ab04e2037c05385110a2e0d2c19c80090f72029419d801b004a061c0d481168f7302c406085ae86730cf419c8781004a167c165878e814f037c0d680250a8a0dd43c780a70b3e1e0405285268f6f029c05f829500360d242d547b58b3e1e0414a83370035029e28a8513098e132400480ad014e1e042cf878f0f67151c3d8c545004917c62fe85d9802617642f847af8baa00f42e9c5d300011eb6263833d0a291eae26384c900111ea600080130ba61b6c2f747a78db6174a32bc6e30cad149e293852500351e962c782b50b751e8e00e85d70dba17f23d0c5fd00391e7e17e82fb0a1d1e761d583ad0011) (q (ReplayFast.packedGroup 6 0x23163f285aa86c31ca43c4879511ca074420085990b2a139c45b83610dce1ba4327887d118a1f9419f84e709c61e4c38a88c90f220ff429a87010aae093c0de875e91cb1e540e884010b2a139c45b83610dce1bac32786b3118a10bc3c488c9093d0cfe29884c10b5a06140be84df0a2214541878375067d232627383870f252316200859904421654425c3a1112e0f1c01b84d1109607d21b0c5bd055a23244278792804f009c1b048c387d60e4446246a58d66127a332c4c10a42143c2d585ad066e230a1b0c3610f2918a633286a5107209621b0c7790dbe22dc1b08628918b1b9c375868f0d362312314c8df0f0618a43c448e384fe17ba470c4c10a4216ac2d684d906a6230e06684508c531b7c45b8255118618a437585950b2e103c12782450dc5230e1cc83d30eda10c446185bd0d7a0ab439e86610ebd0d8646f83610e51237e1f883ed0ed50d861b0878291971f0c2dc436186c21e22461c6e70dd61a3c35988c286c30e64273876d0f2610c443386af0d5a1a3c34d868707760edc20c8417008600f404d83608fe717ac3764027804e1e52306c52110a9009e3948789004e0fc43bc4609837a08bc17040278dbe1de445b80270f0513c637386e50dda193c33185eb03ea096c45782e3016a00a406780a1008e182c31243c3856a0842013c715073207441da83c3055a08bc13e88070dce1b94376864f0d36180c33185eb111e07d41e983d504b622bc08d802705ea026430643c391921fcc25d875f09e21e4c29484e709b20c442ca87dd078616ca278c399076a213c29a86e70dca1ba4375864f0d361a1c43e86b307aa12fc25e839909ca0e1c2a7860909e2027420e47f3873207442ad86e50fe623263af88c90f211fce42787930fe61d7a304c5d30c12219421a8433119604742f748dd874a0c3c18248db86d60e2a46cc2b9056e17c2306c0470bba183246bc5990482091437b48d58816234e122859891a302743d448cf8c22019a466c40b1161232e0e88435086617bc13f81f9111e009c119804691932244227844d118f149c3ee85ac918b1acc1e988c3893e0c8e19183b6918307442ad48bf8bb6189245ec0d1005602d404f48bb8ee616343b348b9848a165a45bc5a10b4e1e1a448c5ab0b5e0a74293436187a60f541b08323093e1aac3e785bd0d7a0adc44848b5881e1662459c1e3027922c61278598914b156c372489f86aa0d4c2d5435d8bbe18ba05cc6ff0dfa0e4c218849f09460d742fa862f01f202d405c841907761a3c352474b8c461e82371c6c70b42167c3a546df8dbe1b8c3c084690eed1b8e22c845f0ee91b7e3c7877f08aa1e1a368c1d7041d1b1e36886c68dbb124444f46d9870a0dfc2f846d781b6041236ac31109bd045e0d381ab022d1a7601183730a2e1a740b446d3855a0ad439946d18b7a1af445246cd8d7a1d04427873e8d8f1d1440b87308d7b163c15a85bc8d6b007c24c46a981ca01e2353c6fd00c21ce2351c3cb01960f1a336c1130cd91a86153822905c11a76287817f0a2d1a2607b823505cd19b60bd812c802719b400940018cda000230bc66d0c2d0076354801c8c1f1aa430745f58d7a17d22efc6bd0bbd177635e85dc8bb71b5c2ed465f8dae197a318c6d70c61184e36b86128c171b5c30546418dba1902301c6d90c05156e36f855a8d0f1b7c35146638dbe198a300c6e30c0119ee37186a082f319ec0bc46698cf619a230fc67b0c3d00b635a802c8c931ad435346298d6a1a722fcc6c70bf1160636a85808c0f1b4c2c046038da21602300c6cd0b010d9e34483668bf31a1c1b341798c9205e206ac62901a900b6303802c803b180c00e45f58c020072009c5f9002517ce2f980128bbf17d400940018bbe00022eec5dd0001176e2ed80009073169441c407d844e01f243bc59110ed218e2c78862903f168440f47a58b421e92449c347112522be07b823105c51aee2af836f0ac9193e36c864e8bf71b7c35d40bd817a0bba0cdc5fb003906660cd8199041d17de00986a90bed1b1636286c70d61175e2eb80008327064c0c8820e915b0a342d648ab81ae02f408248a987321da2453c7a50b76229615687329147228c2c785910efd228e39b858d0e8522863ca889d8b1a1de241bc3a3088216bc41b82d7884a062405f833700350b5616b801f05a91f96227844d00351f7e224844b00350d6e22e84a706b60f4a36dc01700320a8a367c20704060324029418791421f7c0c381a10a86170c23f88a109ce22722adc6cf0b01061e450802509260b1c16880d901c6170c3f2855b030e0eac18f83e5080e139c451859704a614a436d48a38b0613ac3ce85290246136a36dc5ad0aca0a7c0e241878926038c16888a1030e1b6c1f3880f063e0c042c485290b5a07ec44a48a18922098a44fc4930049225627384e08ab7156c44a489d8abe158c295838a91370b3c012489983a2073c3984897874210041e4489587160d3c2d54885858a009236dc88507cd0c0e213842906060d022fdc6db0bf5224e17d834090b7160442d83d29123007403386010d7a1852447c1d103e522360e78332911706f42ac468f8db21a3a444c1e10b11186e36c861a8d031b64340465d8cf61972443c1d90b11221618f8005000e0c04441c1eb0b11220643e867490cb0fc4432487f8aae21f636386c490f7077c2c447d58742) (ReplayFast.packedGroup 6 0x117c231846508a6004408d811d031e20b42dd82ad056e074445387590bfe1e841d4860f05ae0ce429885ad04f6177c02181f50ca617a42ea8395072e176a0c7c0110286117c231846508a620b40c741f1888a20aa0c7c6e70c9e17f43728663023a046c0e88411031e0adc15687590bfe1e841d482d704ae16b413d81f5007a07c42b0418f8dce193c2fe84110746063c3ac825707520b5a1d1c6e70c9e17f437286630cb2074420885ad04f607d412d803d0086028431286230c2601a410884a50eb21bdc1d18732894b1bb42f582e103621e820a1c0110b721b9c32783650286188415c85b9105a042e08d86ed0bd607bc373864f06ca17f40e886eb0d661b94331860b04ae148429485af0ec21d8c13d810b03ea096c01e80cf0bb617cc21d83850949182e37685eb03de1b9433186e70cb207442d6860b04f61ccc12d80d304210d9613f811d111d050e0088365105a0adc20885b90dce1b9433186ed0bd606dc32785fd03a21b4c0a18621911e09ec0b241438dd221f430585190a521d8c36c854f02861552305c6e70c9e16b42d5827b085e07d446180430eb2177e37b83a3880e235a1b2c411002216e437386e50cc61bb42f581b70c9e17f40e8816504f607d412d803d0086028431386210c5603e437586b30bbe10ec25183e90c8505960b285ae84af14c419c41b78c9e17f40e882ad04fa0b8444781f504b609640d881b7023600f405086250c4e19140ae81f18bb6042e1ca84bd0c050046008845f0e22042c1108599080e1bbc118860a82170044229845f0e220ea416b8339088a110c0e88255021614cc2db81f10e1a09f40b886ef032b010c45787ff03e905c61d4840707c20f7c037806d015e10b41b882ff0682002429384c902c21442085c41100221194229845f0e220ea416b833902de182c156810b0b7500460e8801103e21c34156827d0b7a1b9c37286ed0d36198c2f5825b04b222bc0ca86ef02e208841d1859907d2101c38883910c060f4c1ea811106ca0bd412b41718dda17ac37286630dce193c13e82ad0822223c0f78171021507c641787190a6a1902008c5b90dce1a6c372866300220ae40f8860b074708840e8827d0462096c37780d30b320fa42038711046f0e441ea41f180220ae42dc86ed0bd6182c0f7c27d01de0b8a008c5b90dca198c373864f03a210440f7801102de09fc19c85ab02e2223c0fc803d008607c40ab85210e2d07c612e825901420ad415686250cbe08da0b8c27f03a205c412c882d055a1c32085c6e70c9e17f4372866303a20ab413e825b04b2223c0fa8029021507be2dc86eb0d660e8c0f7843d03e21c3441788670e3107c611080f51026128a0f7c3a30b7210440f781f10c1519061b9871683e3088437586b30dca198c373864f03a20ab413e825b03f200a405085990c4e0fa41c085de83df0e8c11085b90dca198c373869b0d1e07440f881ef105a1c3415682310446096c377859907d2101c388839110920f54307802b119d0e8e2dc86e70c9e17f41d1888f04fa182e416870c8bfb0744140804503e90e8e37286630dce193c0e88411105a1c34156827d03ea096c12c803d0217042c05086250c62047a0c7c6ed0bd61b9433186e70c9e0744156827d04b609640fa82e1005202840c7874a808f009c02385a107451586311864102ba097401480a08a4719043d044f18982148c26f432780160c9a023c027008e0e8e1b08772808f074420883610e1e0e8c229846508c6117c3b383a905ae110c19c8561105a14c43ab82ad04fa011c27885bb0ce619c4327866303ea096c12c8029016e06542fe404784fa074437386e50dda193c33185eb03ea096c17088af05c600a405a81b1008e182c2ff4561844208cc2cc84070df113c62d6827b0fba06043ab82ad05c222bc2dd81bd0df214cc3b884070ac2236c1ef42d78b5e16ac16b842687470744208882d0eae0ab413e822f09e216f21b9c891088611144634361888216bc2d58189074620dc290852f003602fc064842b079a0dcc44940278e52009c3c440b98cd21bb2013c79506c2009c05c87148c1f10f421d85d8817322dc30787a70171095e3d0802b0bad02e63c188b70b7214cc2de82ad056e0ae40e8876d072610c412b864307d2101c05c86650d5e1ab438188f38c061a1c27a841684af10c41c981d10466010c2ea868b0d2a19ec32a841904ae07d2458c2330fb3010c3ec85d48c1f183c3d3c4590f05183e3078782870310ec1c04647880e22c2307c6eb0d661b9c34787a70c1e1db41c984310baa190c1f48407093e1c0c1c388e109ce1c12321c8f50b31183e37685eb0dca1a1c33186e70c9e0744156827d045e22bc12d888f03ea09641708099013a046c08e81b102ba191c321860f0bee011c2198393082e180c17b85da8f4f23cc373868f11ee0fa437281d1073e1bac35986870eda0e4c21886030832175425184bf0132027404d87a701f123de2cc876d072610c42ea88f58ebe093c38048f38dda17ac37286870cc60744156827d045e22bc12c82e1037a23cc20386f9072610c441c48f38b2a139c3c948f1870e0ff424f45d587f21752477c45300ae1e8a201c3a1080623b603883e0873f12f41cf855a87030e0424f48eb837a0b82474c07104310d861b0802691cf06f4344436186c21e543c188e588b21e2219fc521067e))) (q (ReplayFast.packedGroup 6 0xa842d748498ad615a428d832b09f1070e0e185648d530fac2c5804501ea1a344244035806a1aa21c2c385087623aa07ac0f5087a128a47ec7790b220844030870091f706ec2f848f9819a030413a48f7817e02ba47ac4470b5505ee0bd8168820b031c08248eb88be127a46dc0dd00f1235e234884e918f0e6446348cf835e0b82463c46907a9230e2cf84690b79095e1cc845507a906a62c68256832f06a409e4191832e064417047a986121ea2458c3ef10b122be0de83870aad20fe02b883e85070a0c08e81f282e70a0c0f9817305c122462ec8610894b0474252483f81d2023241ec223054e20fa349c04307de1a4c41e48798b321654274825290ef195c35542bb8b1e0aec02ec05d04210d8e02c836290df08443f3c7e703e9219603283d490a30b1c2e341ef855607ba238c45510c90db6238836c909711e42e3483b88aa1b62107c2af041d20de2d0887881c3039c0708274839305440aa819f03912076203881584a21662409c1bd0d411fd62c5839107de010c42888588faf0fbc43b47b98b220cca3c5c68d09451c5e15f85c684cb0fac1c8885904ca175206dc0db020d1b662e888648c870a7c150801a8c5b16b42d5829f05421ee2303c5ad0b56136c066881c85d70e441f780430d260ef2080c4470b5616bc0c4810100360d4425884b905d6036c0814101818a032408045e5859209c2051c0a30b4e1d322b0c23f042d148e0fa87d70775075601c81d503e913de1f18377101d11ce1bc880e872b0e4c20c436d8a760c5c40a403f807e1c5215bc5e90c0d0576118883a8203111c1e784b909660db41a6838c807f004401f810108a6074412a879302ba10342048405072a11cc3ac87670df609f411782b70ffe19a21cac43f0b5616bc36d8189054602fc0628429096a0da41c6415d8f26114c12a862d0bca057432686710ebe0ade15686d882bb11cc3c1846f08da0d942d081d1072a1db41c9875f055a09f436c888f0ce619c4337811b0c06198c3e78259056e16ec27b852302b90e560e88779072a1fa2239c5a103a211cc23884690eb60ab413e822f0db219cc338866f0c9e198c3e7888f03ea0d9412d82b70b76046c05b87a10a6a1582316c43f096616ac2d780c503120a8a080c101080a1de4234882d0f05040622981010a0900fe01f862d0f25190622585ae8c5b1d7c2fcc22f0e2d0e56223884a81fb16841ca403f80221e4c3c587bb105a1b9c32c864f0dda1ba4372878b01fa00fc0bcc4050ef100fe43e82dd0f921e440bc85350b4207443c1873d09ca0e0c1cf82b5044a0844368864300b204cc01f87a881fb1b9c37286e90cb21e2c16e849b0bf219843e484e307d2103420487910a6a1ba443e86e70d36193c30d87010eda0e0c11980fc8bf316840e887910a6a1cf415a822504221b443c1806300ca04d4099839f0bf202b207ec043007e190411b88270c5a017c07e47bb909e1e423d7c4090b310ade2d082b70a7a16ea3d6c52f0fe917e61be8317065a17e21e4c44707420f223d3c82d0ee917f622385ae886f10fc23a84b284ff107420b809d013210dc3d4417984fe04740dc81570a3a05e20fbc1d106ca17f40fb87af0bdd1e2e3e3874b853a141238bc5a1055a1b643f985bc8db309f447545df83c6177a35dc1b90ab1199611a80f705c917d62f586b6862b0c5433240fb8bea03ea334c233107519961cd83d282e308c40b8465f87220f4a18dc00b06350c96038840710dd0c6e193832506120c6a322c67b0d551906119803f06ca1762317c2ad0c1309f43044623855a16f2310c387064d17fe2ff84248c17137c336851486bb10d430540d18946127c06880f9070a0d7230ac2ad0c2709f445743838706146c2a7460b813210622ffc0e1085517d62fa862e8bbf04ec10b45b78cc619c201fc1d1050200fa0b8c1d102e10ae615c82b70f410f0e0eb83c28abf12fc2e9436386c60bdc05640a181a600ac05044a582361ea21cec39d00560f521cbc397007a0eea008c0110e510e8e020808287171aec1c5425788be08da008c0110f11011e3c685350f15009e26084da8023011c01380110b4216943cc825506e60ed43e3852109821b6c2d5833902fa06143d6818f8626137a008c0110f2905c613e819482871d94153874282171a4c42440118022042c117882d0ebd042e41680110286042c0c7845308be16dc2af82550a6616b42d5827b0db6111444782a30c9a060433883a30a661d7c45782e1037a05c20c7c0110216129412b86e70b7a0ab40c742578c9e223c13d82570b5d12962d6827b111e192c3e78394821720b4085839508a6117c23284a50abf1484298852906720b5c1d4877d0a6a1dea252c2550b5a16ac36d844505461d7c2d681810b56111413d85b708be114c2998255094a193433888af05c206f41d18170894b16b40c085ab088a09ec08e811b0a66074420882550bfa07d401e8043074605c40de85350a7a0b84338866304b6096405087bb02b905c638281710ef90e8e273855e872b16f40dbc2ad0ebd063e29085290ec2213c3b1410b905a063c15c84650215063e20886ed0bd61b9433186e7036e1d7a0a1c0110286114c232846308be063c1ca882d0b760ab415b87a503a2229c3ac85f50752177c30a82d707f2010c21781f71162194c1cb861d00d6002c04043958dce193c310418f8286) (q (ReplayFast.packedGroup 6 0x1be438788e70ead087e3af88730e2902f605f80bc8277161c09d821e85b7143c0d3851485b31d3c1ff873c815302a4004426f8e8a0abc398426d805e00220b0c4c902c21452130c899125108562d5821505b20ebc17d82fd04de188426a888904da0ce413088ad05b51a7634e879f8f2614d43c8469d8b761ba443e85570f2509860d0826084db0ebc34e826c85b316ac1a984cd09aa0b62130c2610b1109be17e82fb075e1454288879f04de10b407389608d3b0b2c246802484db09b4216462181ce224a2e0c33904d70a540b2426184d609840c542158b560d4c26684d5042a144416c800705821a74073802489331084287837b0a950b66220818e85ab10842e0850e85830ebc002833d12b5085626685ab060e257c4b182f9061e25ac10a843f01ce1264011882d05b1085627484e70b3a039c20f8453085e0a942438475004a085416a83e9080e221c16086210f1b25d44bb878d0b9a1d724bbc5cb0b9e1d8a4bac78f0f3617443b2462189c625b44ab85bd0dce1bac34086b30c421dac3b8897391e21be2310c94712e200442c587090e4e1884378497190ce1d324abc7550ee6255c397496d8aea1db4380878912da1ca24b7c78f0ee61cbc3b2878b0e0d25b63c5875e92d7258c003800512be16ac20f84cd091a162444d862d03d50b5641682d492bf16ac4b18005075e257a4b4c7470ee600fc39049678196033410449638b5611044b14965835a170a4b1c8330b5525861bd802492bf0bec4adc95b0859224e01080df112610b210ac3e30b120854019864705a92576321888292b7030406f80ae868f00fc3a74313868e0bec189495983a209f412d49578b1600424aac02305a5254e0ec820692a3090c2cc482387ee1dda136c26d0b111e660ec88228b3b1e642d0859d0ea11e663aa85a50f31253e4a58794929b084c2cc4941928216f2288c1ad034a14424a5c58f0e79078e26281e30b11024638a874f0ebe1824394408f811e0244061805492931e243a7875f0e52184c38049478ea61d8c396878d02e21c124a2c74907221d1a4a1c48d085125063c4864188be1de21f7c64107de1be41f9876a87df0fac1f786fe8c831ddc3b383f90df50d3639e85910ef10ace1a6831285630ac415987a08a0b190428248f98b060f8c1f08377036514b614f852d0b5923462c282069157048c35c40998132234244bc5ab0b5e0a7614e87ac8f5310c42ea45438a861712028c3cb0d4601422b1c1710e01147e184827e87470c2c3d443558d66129a170c4b908fa0e32139c2bd04e509d61c684b881e303c41d141e98ac615740c181c480a7032c029419d824e081a0bfc357033a0bc417680c7049e006c0bf827504e222ac06b81e9087e02c20cec3570306006c06088f904e606740f381c70a3e05aa0dfc24d05da0bbc0df80c70035032644b83c701920d5400d41f385c21ffc0f9493f88021f521e7c7ad09a203241e7493d8ba206f433248858b5e16ac29586428dab170c2e280e7090622121e0c3c1053e0a8436a43c18b0e082414583c10f5a16c2145c587009e0822144c28b0512006a49dc32b0be11b562c1801b0f5a1b520e9c5d70bb2074c14149398b8a231c10f49378f360abc3b14935896612dc1a7838c926711fc3fc85c3059a18e41ef83e5075a01da3e6c375075210b43e684251263030449147e3880a1f8a0b4c5150a1e069c0b448eb91d616aa491c0dd1245226e168889a925f0e34258492d880a0f7a495c55b0dca16fa494c71d03ae1c6a493c3eb08aa127a421c2231085249607182d2924700c405748dd8b8e23742e1478b87f203dc3c585d492430b3c48e491f892215162a285c2923b151c2e2491b835a15223f3c7e70f71054e0d0815291bb038c31c48c78356009203ac07507c109fe2d3827e864715ec191403f8b6a00fa199c22b06651fd60e787f4911b089c446427f872609fa191c56b06450c6e1fd831a807f07b401f47d98b161f62366c5a10d990cce2c683328d27162c34942eb8b160baa132c58b04c91fd611387f482e3162c0b848a78b42229a434c58b10d1188e2d08622841f163c107488d8b222232141c22f050518562e786148bab162c2ea435d8b4e0d721c0c3f7070119a62c58668873f168c1cf469d86f61a72461c58d11851af62c688c6872f162c1cb43ff8b421af20b3c4c902cd0f261ff83c88bcb07842f243718986237217fc37105fd05ee089817a91b700c446d4919825a137a48bc61f0d29245614685ae8d9f000c09386ce9227079c2c4435f880e0d7a488c1e10592085a10dc1d900e208f410d490f83b21b3c1808003032d2436021822703e91f361d487cc908f0a9c42348fb857e17121a2c7c90c8e01da0bbc17502ee0b9a1a1c345068612a22b0c1d90ac106a61f581a89043173c22c882085ff0bfc18f48b38a3e16aa0dac1b511f5086610c88b30439242e2728149801608d40a44333855e0cca439c1bd05cd0c06103802f0d9d06ce180831e828f03dc4394131836604c40a347e189d61f820cbc21b032e0862484c00500a51a8615381d70d4216de2db825882cf059c28a429183b6080c147c28f0522006a483c1dd098a081c10184db09ba03241aa818900350f1e1d083c6920b131426f43c788020f1a481c357019a006a47fc8ff08961f7c3fe8901852a16b247fc5af0b560a5c3fe48eb8a4e) (ReplayFast.packedGroup 6 0x16540e6818b109a103a054c1a50b86171c0d6834106e60b4c06f85030886111419c82c1014e149c0be80a90a12181a1a0c1a50b2a07340c58597109a247c127840e839b171c0e6889b105e14b40d285c30b8e06b416980df0682160c29fc42b0a52181a1a0c1cd0a7e0d02307c127120d170602182270fcd08ae264822b0de10d6e28c854e85cf09f40e8839107d603dc021823102e2057408582ab0552192c329864d0d2e1acc338835b05ce1e840dd860e885b165445c840e86270c4c16d817b0a29109e128859687631dac3b387570ee61c8437c82ad0c2a1fcc4034341884e10b41a48341076221c22b1c23f0b2d13c60eb822b1051132611182270ded109631184410dc90dd61ab834f0ac906961b081a509ce109421f8374884b10ac0b285c70b860b5c2d583af0a421eb4441891b017e250a1bac4e7034a062c0b281f109d220b405785c7054a170c21783390b520614278890509be246c48f80a50b0a0dd42128197048a1324394874f0eda1e243af88990ac5140e2e185ab0a0610a2054c0a90b061452264c7190ea61cb43b185c1045e074449843b1800a0ec4441842c834b069421f8811085616ac29087ad08f702fc062830308520da425a41a5905a13a427380af0f1a06941d488ed0b26101c0b281f105ae09ec19c85a9030a13c448284df0b0a130c00482fd129e1ca43ca89370f3e1d3c00888a70b161bb43b585eb09910bf60398196834b20b4273878d09d222840d2820790a61db4394858b12b90696450882d09ce1e3427480af09c606740d2859d0f261e5423d87150f121d7c46481bd0d39069629081a483e305942158642833b13a4057823f12ae0ec41d7800903b2049c367819d040e01343d640d7902210fc0f887dd066e0d4406b82fc80fb09f403e49378f1a1dc449b894692bb1d3c3ca87890b960042442c2b7076d152e3b9876b0b9e1d5a1a5c43f102216ac321834b06a2035c2a5452d8a5a0ce4442495789d208fc43d888692ab089411986f28f63171c2e1892105a21ec20c5c3a90315214e429879a92631df43b886930e09247e2e385c31096246a43dc4cf0996081a2dec6cf032d142e0ee86ce834b130426f81a5024e029443d80088317171c2de85c30316247c2854923823200dc4a948f784660baa469c40d11a523b61d483e107be0bfc21245bd8b7a170a215c52f085510962128931085916f62de891b0b8d23060e8858b0c1217ac2c0486f80c600f443741258a62049426f488386ea0d02100c2010b6121c600384c31105213621f85c302c221c41d888110b8e23dc426891a90e310fc16b484d86ea10a2425c02112a920a615387b88f9b01943d045c18ec609f439641618042007c2a440a9885a058405445bd86f21f322a5c01706ae0bf226ac0d905a50cf62d2833c89a30b3c2e2418b8912038c06f818b085901b6036800888831684460442b888616aa10dc3a903b223b410d88e9090e122c401442381860314102433d83a2180217ec425109a10a217cc74903a21c8a139c6430b61081e0ec84df040e130c262896084d7013410540af89a202ba133c47b0b7908662fd84f8842b078413941cd891a098a0e5c5c10b5506961d7833d060a143c1bc854a83170bfc1f3416b90e209dc0d2816a82db130c2628008815f0bf410a85c704ce10fc220826b12c60bf41d782f9088a0bec216892307ce0d4c273882909d20014057801f0396001c010833909aa13342178215060e108c2a5816d031609ec32188a10e52255c3cf895b12ba08640e6842b04420914425858b0ed6117c3b3484b802225a43a482eb0de91b4e36981428bff0e1c3b5426b89aa133422082fd04ce0d4c0c78313075e10b4060826b00350bf62ff821505fa212c27388290f2622663c4887f8ba21d7a35ac7770e4e0bac37f45ff85fa099c273843f084720a43c6441f82fa145217ec44105fa122c243848908ea139c13384230842107c229842f042a133427480250a96003c19c84451052057c06d859d0d6a221c192896d12ae25d437586b310a617fc43f858b0e4e23c4378487f92e61daa429c7710e5a162c44c46b58f2a16743c9894f0ec21bac359878910ce1db2220c30f12c50bf6273826708a610bc10a830705fa212c22088290c5a1714299842b885612663b6858b0e5110ae41184e309d210ac3c987890eda219c346885288571df43b387770e221d644338387037a21fc35842fd84ce10fc19c896305fa001c35a844109ce114c1a9842f09aa13a445084990f2a1e7c215859d02da16e437586b3105a072c0c586430e521e4c2ff858b0ed917fe4b4801112e110ae2e0826682bf0a540af426792c600141d782fb05fa16c421585ff0b12099c47b4979914225d23b0c5bd0ec2213c49b47618ec2205c39f49758f3e16e249bc9370e8111ee3af82af0e7902ae055847b0851152e28782db0a951ad601186b492d709342cc496184da065a421c6d3114e1b9c37686590bd62584421875e92c31d044afc70b0c121cca4adc4cd0b11237e3af82a70e79208e46f88230ecd24a618f83e490e706dc2de437786ee0c7a3a8c6cd10e61d4244cc753007e1cb2449c0310011050e0a18754836f06dc3a74889855e1d1206bc47b01ae10a2439c84f0ea5035e06b84b48477076411d82028c431dec42c87028277009409d800882eb155c0ba854e8993)))) (q (q (ReplayFast.packedGroup 6 0x1bd2083c423020d072e32c8164808f011c3c740ab840e111203ec24b0f65019e1b584b6804701f40338475004611d405541c5839e22920e0c7330b9a1d020dfc8db04f106de0e781f882231e7c2dd40ab887e20440e58915052e1ed41a88337096a12c4055840d020501f6033807d09120444011407d905a01f20bfc17f122901f60e0807c83471314489419d869e04e62b2855d03460712048c3f707fa1be203ec7950f2604e4088878d0046114c16c807d01221bb42f587890ebe06dc38a893d0e0102463ca8067080e181409c894f022201f43c6802308a60b6437586b310a61e243b680910c1a219a048c78d129e214c3a7879f012200420b8c211047222220a9c251103101f609c81110046114c0a9800d129e1e340ce807d015f13a412480ae80fb05c43a6876b0eba1e3c39d86ff0e4e1b34156858b00f905c64a7878d037e1d4437685eb02e21d5c37c87350e421d1c07b883c837f1d540a183030ee505c60b8875e833b13a406b4153903a019a09cc0670222008c24584870272101c1ed81f102a61efa09cc139001e044403381bf03e208fc0ce859a83e31e543af87890eda1e340b841bf843601c412282fd011d04e612180670222008c245848712a2101c1ed800d09d204e20a9c8030c7d04e6012813902a608720b8c1b70e021ca40b8874e833f090c3f74189844608a43844165844621020aac8610b75054615b85d4827f06fc0bf404d8496076c1478291040a04ac026801a80cf0444033411f8bea12a2088c16508561ed2085c1b50bd60b92057c1290c1e05540a8819f027d019e03381f10e51029612487ee8143216442e84f080cf008c03380a10e9e20b42be8479114211dc22981ed087e20442d5827b03121b6c15180c503821e4c3b687950ebe173407e86e70c9e0574380840d04e90286011806708f22284229876d0ef21d3c3ca858b07221104372882d0ebe188c2e681c10f25019e0118453082202942bb85730af615f43c4876d0ef21d3c1f5882d0ebe09f403387950b9e06dc31183410dce1b9434d866303520f4c12d825905ea0e740508111117d019e3a7882d0ebe09f43b687890afa15cc2b584bb08a6123424781c1004a1e4c44c82e706821c0405784430f221c5425e84bf037a13941c38067085e10ec2d585190ab21b0c3278283023d019e117827d07d6042c36c803d0d5e1adc2eb869b0bd6184411b881303de019a0f2c85d111902be29085470a221712052c023105a1de43b683910b161d3c3c484530ebe02943ca88a10b9e1092052c75f0ef21e24246848f004a0b542b8834d059e150c3c9889906ca09142ef80a5117224842e284e30f2214cc4638321042e0e1c2c281e50012110c0578715060a06f419484210aae16ac360851904310d9644c874f0ebe09f40e8876d0f121c0411880f702ba193421e8671043d0b56247848d004a06343a7875f0eda1e2422981c10f262264173870108861c541b287910a8e148426085c505aa16aa1b2c22f068207441c8858b07d6169419e885b11821aac325831705560e041b285f0877f0b1448e42658fea0efc132444584621bca221c2510fdd10f612188b485830b043bf442d8dfe173c38341c189ce0702213c4eb084d07ae002800703d507e62c5890c823f162c2f785f30ba618c401e81f503f208bc08f44298b16011421e83ba85cf162c173438b8b160e2a1c2c5b5070906562c581948697073c1a542fd80060bf21eec4cd10f505fe0bf88ac8673172c19c43cf8b9a18ba064c18b01910cfe1b0833e87871d2c28243b183a2210a173c5d105cd07de2c581f6875f168c314438b8b2221ba1c4c5b50ec10e164508940832b08c40ca410b8b16042a1b6c5b512f10da62c6836c8203102408040b98b4202e21a5c58b0b810bf60f282fc82d7076c0b5417f8b5205fa1a0c43d0d510ce61f5838482bb162c0ae43138b520f3a183c431124d08f619f88e0843708f410d42d7890a2142064c18901910ace1c987a88473163c1e1422b84aa1b4a103c2dd045504962628124834b08e43cc403587ba00d20c5c1891205009e2908026824703bc25140238046069406bc4c10a42136418984da81730ab441b80b912b102fe3b387570df213c439a40a9810e065a048c0910e8e162c38e4091929e1b4c45386ed0bd60242011c1a50152008c45c8595017e0b5c1d4840e815310fc1a588110b56062406b86db08f60a8a011c0a9129e008c0d282b305ae16bc2c183a904f6165c41681f10f1a02940918251040d048e130878d0442253c2ce82530316048c36983b109ba0c1c35a83030f3e229c37685eb12910c0e383872f02e21d92159c1a5017f110c222833902ca1eb40c2860709c2130c4194023834a02fc01141e98b9e1e2a05fc8b3087e0d02011c82f0a5a008c21f88110b561b6c3fe80c5017e12d41c483028047069401183a906820b5a0e0c1650a5214fc2d584c3067206140c0889505661592011c1a5085a06940e08341105e16ac16b85af0ffa14ac1d780bf0b2e10a418182511106008c1b481e88683110c22283390ffa16b40c08372838320bc29681a506820ea42cb82d704a6110c222833903821ff41b9c38b0ac90d060d281cc85831d642e78776839b103c2ca418b8e8e1d343a489450e8a1d5437a873108be1f5a0bec7270e3e173c39740a981521ec405481a51172) (q (ReplayFast.packedGroup 6 0x61426188331129020e29484e70c5a020a0e3c1dd03be00220d0c5d9057217dc335856f0ad20a1c12d809b034107162b585690a3a055c27d41a18ade15a42f785f711b2066c3358159050e09620ccc5ad0b5e1eb42698966830f05f414f82a10f5a061a02fc12b00bd061e3ef85aa82d3030429088eb0f8e18b4066816882fb16b42d785310fbd038e24180e282e7139445741658b8e17140b0837b0609051e469823f0ac60b9c269890e827f1fe4202847f05a216642e18213027b18e41f2413790ba0d92061c0c302170bbc17981a1038d03d626085210f8e16ac066801b030a0bec0c740ef8a4a16ac19b835301a9038e2428024815715bc2b6856904b6107432486668147071440b409591d604dc149407b8eea01ec402826280f71d64410877e80d3008c21780c10fe201ec09e806909d60252034c4eb0fc220740c3859507d201a43ab876b0ed21cd437c854b0ee6051c410406989d616541f485970442061c40e83d10fc201a43c0875d01461c9c39d86ff0f1e0e4c2c581cf0b1e0abc09f868b0f9e195c33d86010b7e0f4c10782bb082e043c0cc836280d301a438f875b0e6602ac37b406983d201a40be842d0b9e1e1c055c2b30d2a195408540698156163c15780e30dce1bac376868f0c9e196435985eb01ea0e0425180f701de1bc42c581cf02ca0e5c0b9889100d1038e41088170af2038a0f4c7390e361bcc3a1839303d104f6221813c84c71df43ac85d110cd04f63b6807b0fe2008c060842f0f121c04394813d07261e0a09ec79310fe17543e986ad10cd038e392875b0f021e2c37e40ab8f0e0e4c4b7407b8eda114c3f88023018210bc07185c30522171c0d682a5059a009431c826301561e24115807b08861bf422a86fa80f701ec1fc82888157114c09e881d05120e3c2ba857f07260f9c392875b0f021ce43c286fd00ae02ac0ca887704210a2614487d30d5a1e4c38087890ebe06562e8819485131ca409f85d50e01038e3f8802301821b7c07187870f1e1cbc40e870705661f4c35686950caa10bc38382890fc21d0c085c10b036d0a263c787650f1a1e6c0cac3870439038e01187f1018210bc47280e2827f162c1dd804308861bfa09ec3e9102a0d02071c725033e1e0423284630eb6173c208842b0446073c0718785084e1bf40ca810b84f62022071c42b07ee1d6c2e783870fde094437e804301ee065410e83b9050a1adc185810a810f0a2409f4079847e183c094808703b2065c406807907b2221a043c1d9047e065c00f80e3027a1582017c60f03b2254c0cb8087005e09b4180816d061e13720e6c7070dfa073437d42b18d8a155213ac4590ed5064e2d380fb0ee903e63a7875f0e7a13c438040d18b1a235c37586b308d20e64372868706ba17ec331853503ae0ad4032806304be034421984150a0209d425e84bf0a3a0262068c4170946034419780f90a3a18ac2af84fa80bb075c2a7855106fa064c158805d0f41107e20f84b088d7230c3e186bc88c30094241854488bf0afc0bf444b88ba1f0216cc3210ff211fc16c83c31096135449a432186421eb422582970b5d0a4e2d7844b014d076e42585c506f6171a0b5c7010f2619e43c440c183b60a4c2d685af0f8e1eb429880c112ce049c0b5445d848e1ef414c880b08be0f0c22e445f85321ef4123826b8f5a134c135445d888a0bbc2e380c70dad111616382c5020a0bcc0c181c685ab206c3e08701127a1d7a10ec0f707fa12a20ffc4590c45075623f82d881ab1484260860a813b10c41c987d880bf1f7c2d9405b89d2148419080d68073169c04d80eb055611ac02f82d501a900b60e88399013a016c01c81d5005a194a0e6c58d0d7a11a4465409784820b0c10e4095884e0732041c4e10b2e07fc2d6407f8f5a16aa035c5a300160e1c218839311e2105c1ca86af0d620cac196861b0d0221f418d867d0cfe185c22085d901e6025c0208095010601fc116806a8883147435d41078496076419288e901b2041a21fc4b1096e107e063810285f7062c06684c709be0d4c17d841f003510f635286ea884b248c04142a98eba1cec37f84f10e9909be07d822b884a0aa43b34143828608ac137443b8d4e1dd2215c739055e1d6a212c2a91151108e37d877710d61d62210c9170105072e40b82af03961b9a208c73b08b21ce20b8c66f0f9e19cc32c858f0d8e23bc0b843f38822163c1f9873a882309841e9817107e71c6c37987330c2a1cc21e9c7270eba1cec1578164873b1fcc309439188020e841c8439b89d21fa21c8c4f70f45039601080e506ef203c49f405187420f2c028802f000a1e8c1bb83e286cb01842c883f304ad0d26038808e868302441fd86fe864316b42d582950fbd0c6642b86e1114d0c1607d849486070d5c22842a987260e443ba41b183620aa433242f586de0dec25b42e78b5a16ac09bc4490c85007609b86350c6e175c00e839b08ba0c641e941698982149c26f812b024e05a41a4801a81f70d8401140cf819e02d407d42d992ca1fe216ac66312b10b3e3af88af0e2906ee0dd851d0aa10ade13e81d10b4a0aa40ac85b70c1106e628e81b90aa10a4616485c6851f118443242838bfe1dc213ac4ff0aee13f2121c8811025086e3d188dd127d086611786ee842f1e4c418888b0e29081601b883e83f3102c40a41f18e921d1c4a287311162) (ReplayFast.packedGroup 6 0x17ba0c7c45908620acc3e986ad10ce1e4a0a6c3a1075606043ce403b812200bc084872d0de21c94390872f070e167c21884590b9623c435786ad0d621a3c343887d076e0eec20b83090616010401d80010ba61a142f7813d03021c2209ec4e5088205d429d8330827701ac00d81b2822f01dc081c2f506de107a078c07701df036449a40c581e210e42f186188127024c37b82190de1024e049823304621c32049c71f046a1c2203bc93501de040a035c4050b2a01ac01ac3ab00ee00d4062840508fe07542e1811711360de4049411788fe24cc492884b125103161d483a100ee070a04ec6130c121bba049c94d07c900d601a84910b8d00d62e3803500ee1e742c3858307ae124c01285c50b2a166408b814d04a500d61d683ab0b8e124c2488035027501de09e80c507420ea43ce8587071e160c3c4807708a60f5c24984910b32009411083bf058a17140d3811702321e0c049876f0e061cac39f81cf0139024e394876d0b4610c40b6868b0d2a19ec32a8701072a21a4049827904c101de062873d106a0eb406285c7058e01dc1f282c5004a170c2a0871704c20e8409e878907520eac1c785830e021e0c3b6872902da089c04e8695023219540db827b001a1ae42d685af0b26111209ec3ad05ae1fe4202847f0daa0d1409e40c58f920f5c412406b831e14c43d6852f018a160c2c3879d074201ac1d4838f034a006c2cc81b304821e244a787830f261db40b6879508b2172c28987ba818b006c3ef85af018a0b84259418f8b06161c3ce83a100d60eac0e285ab0b5a11243ef8185031d07161d083a907560e3c2c185ab0b3210bc419822109be04640e18241115a09843c4876d0e021f6439441c38036054a0d9c3a10752054a0d2c00d067e06760b480468333148426082ff01aa11cc28741538ebe1c043c187930eda06643c4400d8736006c01187f109d2054c3e8819d033e00343af87010f061e4c3b68199827205b42188198833b13a43e8878883331a340ca418189d2131445540af840e132438f400d89d2054c00680ae82db1c043c187890f521ca20a5c32d1275040600d81010f5d04fe13a876882731e0c1c9876c8253050c3a487770df60b0439187590e6e0e7440b40f581c6171a073c5c501ce170a066c2c705e1006e273852901ea165c2d585ad019a0604174801b06a60d3c44a814b0271047e39786f10e3e1c9438e87230e3611a405040f58a52139c2b285950b5612bc1ba837281df24d400b80c7125d02a615681ff0fe61992041c83b0d8a05ca03fc5af060616b203cc43d0c45014e202813f05b1011e07780f4805f1264023802f10da014a017c047010615341af800d0f8201fc11f802f025208ec14f80a8805f01fc406823f008e0d7c01782fd02da01e2054c129039101fe023835f0f82165c124804700a61f4406080830a9a05a403f80a908a62264041854d018209242ca87d10f120fa438a874f0ebe237c0b585f505a901fe041854d106201fc3ca40a982d203040ce85c280a7014c26281dd00d7049c0cc82a10f5a18b426f40538182020c0298247047e061c44c876d0682008c04184e90f121d3c38088c90ebe1e0c38a88df01ee24f4218811e80a7011c3f580470f3a13a427183d10182020c02984c10986132c26783dd11a209b43de85ab085e01fc3ca81db03660f9c22988990eda0d0401180830f121c043c887830e2a219c322806a80ff020c2a685b50f1a050c03f4053808e1e742c481df00a6002203fc0830a9a159c2b4879f034a0442029c1df038601fc0fe80530b5d01fe10580a9054201fa0e1c4d303f616b2054c20b0c86062c18684de808f011c2b18047038616d40c380830a9a02a43c680c10ace15a427184e900461b7c0b488730f3e0696374887d03430b3c3c440a983b208fc14c81a50f921fc410181270152103a023c047049606840d4c2990f8209ac2d641a1838616d40608143030e020c2a6878d0eda15a401183850dbe1bac359878910ce10c43c140d190620b3a023c1c30426020c0608187008e03442b485b50a9a1e340a188070dce196407c40d18b6a050c2a6878d0ad20aa432c86e70709011e109818707de070c2da80c1010615342b685670ad220b40b486df01a2011c37f873b0e9a0ad43e2885881a316d436f82dd07de020c2a6876d0b1615b42b385cb0ea21b9c37286eb0d36198c34385fb0d6606a40f883390d4e10c41ae830706fe1e7c068873f038a0682068c5cb0ada15a442c862110720342109c1c30b6a061c06080830eda162c2b685670ad21ddc3a487370b96084c16e882d02d21e9c36f877b0862213c29a86e50cc61a1c2fd835d082e0714424832d0341084e060874903860ad404181870eee172c1f785b50eda15a401183850dbe1dd437584310d66108a0e1c779030e0304041854d038605a43ca8165014a112c0ed81e99236170c07383048387067c041854d0386112c3ca41c3830e208c0ec823f0046020c2b183dd110e06641d982a1032e1eb402b85ab085e1e242b3878304ae1a6c357883b0ebd06b62e68836833b171c0d6819d047e076c2a4419d835a142c2cb879d02c20b4c096c3dd110d020e3c9808309ce14a42d585ad033a1f7414d8353069e225426c81c3098a04b20cec5290b5a16ac27381e911fe0a543da8069033907a629485ab019a139c36d82a30c0e))) (q (q (ReplayFast.packedGroup 6 0x11e02d804700130804262800880b7049c1e68047862209ca016c44f0fca1eb4095802d041216140e3830f09bd00b63f2812b089e1eb41e284df024a002200cc0190a5e2462009c5c30b8a0b2c36e4007880a1814002c405102a003c24d8013005a0f841f188f908fa203c18f8007008e001407f84ad0f5a137c19a81850b65001604684b90196111c0024047871a0d4400c8334805b10142cc849b00260224016845300cd00b62028599010a022402b88d30c8e20543c983210042253c202859904421d3c0a18437079222dc02387950f3e16fc37386ed0cb217ac11c871b0382257a010c49b00b620042cc802d00fa008400987e3011201aa010c021010e00b4469805b10021e4c03e8599049e1654274800f044203ec1a6877900ea0c843a7826101021e0c38a873d11be1ca41cc81bd04fa01dc017876d07da06cc059869f0b0212f425f85d701e203bc22980e307aa06343e640ef80b61664016824f1002008419080ef0b8503c61be8537062e0cb42338366816709f432a865d0bd607d4423820505bd0206016805b0b32093c3af407791ea0c4c2fe40758f22008601688d300b6166412788010276042429084c103b61444010406b88fe019e1ef8067126900b61e1805b100200b409d810901ea1484260884b0a220202016c05b100200b423f80b300d603c40b0811680d711fc02d8599100208fc0358075125a01dc1b5843e8167016c0598932805b016c3bc802d030e21e2016c05b0b2a13a438a875f10021c0407d87830b32088411f80b30e521d3c079863b0292047408d810104fa07441fa800b073200bc3b6802d11ee01041d140f381661d3c02d8599047e1ca413e81d10b2a13a438a87010c9a19a4080876c81df03cc2e3402181c6009401080ee81e7016c48d81611096234c08140f18b92212c07840b3859203cc14885c50ff2091424280e30906069c0df408181c603c202dc3210e9e05e41528405081209bc017840d07d203ec04087750ece1bec059818700b60f0c25587590b56024c290877a81670fa42028409005e09bc0bc82a506421d3c04080fb0eea1d9c20686fb05861d6407a877b030e024e0c9872305f2010c13e815d0c96194c2f6867b0bd2256412c83bb077a104c20a815702b6147a040c081033e03ec20483210e9e02040bc801b028e1db4161840d01261e0c380875f0e52074413e86930166215202dc32102f2102400d85c30786076c02d891a8103020439e405b80b60672040c3210e9e05e41528409081a0fa43b6870101021c5405287f10e521d7c13e834a810301840eb800b045a1ee432d861d0102010c0f9417982f2171c2558506837f07840df893883ef2554378822d0e3505e60f8854d0e9e05e4204840d01f61e0c3b687010b8a171c22980e3095606ac2d785ab04f607dc39e856101671ca40e8840d0e0210243b6802f07861eb40cf875f012602cc38a815d05d600b432883090616179c252814883ef1fd40f9c1870e5107c600d879280eb120403a41df8802091411f805083bb217c40f40dd882e13d42ad40b18162037400140b19126037405841d589ca222a038c40700e1072e074832480e701cc1c840098986002209ec1c70411049e1e08127009503d609e892101e9072621083ba838b23243c44171841a05c2094c5b5025103162e68318806303ec018404180820312057c0af07e505462c58150829320c40a44035844600d204ec5d1013901e62e780788387006c0b240838ba2020a0aac58f02a906de00d845c8367073c1c5418f8b9e07fa0b9c591051d01562e8817280970e9402a400980960022039c07300110126024800880ab0e9c0044005800a0152058c0050161000e00180b082931c54380879302921d7a081c1030b85060638286f70dde182437a41238862048a0bac0fd0e9d05360b6876c827b2484168846081431d3439d875d0dfe02843bb413b82120b3416584608213171c2e2854701c502a62348737055e1d62047c7930e9e1e0c38a87010ebe1e240de80a880e301c4122800f05fa041c04740d984960362082c071072103ce48882c90b8e17142428483118d029e05382950f6e2312053c5af089e029a051c59f014503662058598815f02bc379871b04621cca05ac2f305da036408240918b1e072a043c0fb0f22168c3c14053922a22b415f8357010d00ee28387e50a622402018c1e105920a442e2837b02c2152449c81a70bca09e414b80310161004e0008407102a004c3c4801b0f26014c01d875e80a7006c029403b8e520004007803b074202442e687948123006c01783210f2a252c1a3403b880e0e841d68245069100d60e782af0b9a07ca009c647000301ac3c480350f2a0e843b6838f0f3a0eac1d483a1006a006c01d80910276000437e8013085e225a009c3a90f0a0e841d5879d071e0f4400981810e25004e2e583870baa1f4c35684a901e6127c23184650d221a0c43e84e5064e0c2c009867f0635004e00985e10a7a05d2000c38f0f3a0eac1d483a1006a006c01d80910212167c2188459029a00042e581a50e0a1c643cb8043056608cc005868b0d2a19ec30f8655082e10644138081065e0cac05a802b0bba12940fb86271179000622c84310b3e02440178109031e1c143778867070e1abc35686b10d1e1a1c43e8429076e0e5c20b8309061600042e98685027a) (ReplayFast.packedGroup 6 0x1c45188150f2601f43ca832101f61d3c3bc87830e521d7c23485cd0bf21c52039c1dd047101c6451801080df1e243bc806788aa018607d878280b709043fd82bd016a0852028c40712a2003c0338070809f008400d82c3104a1f242e281650dba0f6c0d5809680970cfc0714049913207c2013c15902ae052a00fc0610cb21a6c199805b0eb50026099813501590016050800500ea0ca407d802f004a1b7c004801b003e0124027804b0a42009a025c78d005e102c1f486df0f2a15a41b686eb0d6605ac3af4049805e00943ca801b09d200ec3a787290f26013c2b3878d02ea1bb42f58715079e1d7a00fc02f067e1654274800500ea03ec01780250dbe1e5400d801f0ace004c024844d0fba1ed43c681750dd221f43c482cf0f25012602485aa804f130416d8515004e012c0bd4049805e0c4c2ca4025888e10243e5817d062616aa002c009003600bc0398051000a006c0178329001201cc02887930c8e10041d0839b00ea1e5407d801f0ace15a403b808501aa0f1c1e586a300261f943d681250092130c1b8831d0b12137c0f5866d030a02bc3d1805700de02c4012815f054a044437386e90cb221f416783d2815f038424b408580ea00bc194800900e6014403b801b0f26191c20083a107361e5407d801f0ace0c3c1c8805700de01b4262826903ce04543a78085015e1f54229837b01ba145c35f8013034102be00d87290ace066400983b0810b125c1bb405188020e8402887e912b60e44072803280e700bc20080730b3101d603a808480e701cc18781de810b00843c440758142006c017833f00761d3c042802101f6002405780c903860a9405e81db033e235403a878308aa1de203ac72900ea1e4a05ec0210386006c0f440af814209ec00d802f067e004c01d874f010a008407d80090ade15b42d5842f0fca05bc3c8875f0f061ca43c980af03861de4152808308aa0ebc38a865903f2067c07c40af80361e4c01088990ebe007c017856d07361f6c10d8715059e088422982b70d821b2c34385eb06ba07bc0a540738742077c0f18072814300bc2d687f70b5d021601780bd0f5a113c415404f853a02f2016c6b110fa0152004c009005d007e017801f001300b40278008809700bc260852109b2059c187804b0109007e01784e30f9603d43f8801f00d61e5407f81f90736006c2b385690b2a0d8419f819f07d21b7c1c486e70dca1bac37686590cc61acc2f5803b0dbe01ac3ca856d0ad21d3c0a18129023e0284057879312b210ec20a8470803f03d43f8802f0736138c3e5801b067e067c01d81db020a007c2a480e6820b0c1401289650b8d040e15884a681ff1fc43af40f5803620c2079c74f055a18540c040f19042217c107404f805e00b43d682a1009d02f601785ab0b5a11343ee404f8f5a00bc093804f017900260178273062200bc093802d00120f3205ec0bd09ae0f3205ec28b009e02f203dc7950dbe01ac133807b0dd61acc3c9876d0f121e0c218847080f71b7c3bb87750ece10c403d40ef81f21de2071c23d09d2067206fc44d0fca1f740b140dd8f9e1b8c3ca40db826a1c52065c2f30306042a044c023011102f601683cd06220c3c321813c80cf0e842058066816b02f405840b383da07dc38582270ddd02a61bf8457093d027622d8122811b06b419d890a811316e42dd80a9085502163d5858880ef191c035c01b0f19000e06f800280cf041420183250d46036a009c79f0f261e5429985c308a6019c2ca859700421e2407d80870f221e0c009824f103622e4203840b11321ca439e834d005e1db409c81cf0862219c35788f30d59004e3cf87930f2a019c2ca83e90a66171415285c308a6165c01087890e0201ac3af88990026092438a893d0cee1acc0b540138e021e7c3ca80fb0f0614cc2e282a500421e2439480770062004c39e80850ef101de3cf87930f2a008429980670f12165c03588990ebe16541f485c5054a170c22989490cee1acc044406b8e0203ec3c182210b8a0a942e187c111f61984162873d04c21b743bc813711f9019e3cf80670a661e542e2802101ce170c0358305011a212c01d879500d602343bc80fb0f060e6403b8792811b01ac3bc80fb0f060e64033873d0f2a00843c487910a66039c2e1830506b20d342e282a508a6021c029808d0e9e1ca4130809d0d321a7c343865d111a1c04466876d005e10c406e409d81f61e0c1cc87930f2214e404383650e0223341f8802f0eda095c0b983150862018c0cd87a10bae12fc19e8603110a1a2c1d7830b0852238a046c0a5036d01ae00687950a6617142e186dd058a1d7c009874f00ce0a942298021010e1e4c3c887891132071439e8715011a1ca4436870107fa03dc035893c811b06f413e86090d4219d4277887d03a902263c485d102d502160f2836481031f940c581830169019e29987950b8a170c26882c30dba019c3c988d504de01de29985c308a6008407d80870f120e1c3c887830ebe22643bc876d060e10c435686b109d21a1c43e841709da085a033c19f0a661714164874f0b86134436e82c3054a114c01080670e521e4c3c48075870e1d7c44c87790e02027407b83f100d70d5433b40678b86134436e8021047e1fb420783dd024e221a02dc3f50d79011e023802d8fca0a7c0164047824e011c3d6804f05420f3426b830f0279)) (q (ReplayFast.packedGroup 6 0x8fc3ed85990ac601641ec812c802f006c007801f00061d3c3af87890e2a1e4c44c8387037a005c01280310e52041c00c87010d5e1b0c11a893d01ee0ff410e8689036207541558177068605ac05d806108ae17c2018c01f11321c543c4875f00061d3c13e822f11ce087c0e58700804b007c00d879311321e24418867510fa0b3c0d28012803318f430d80170e2a007c3c4875f0036003c083823f0e02052411a80f707fa002c2124017803e006c3c98899002e00b43ca40178e2a1d7c39e822900061d3c46f801b0f2606f400f88990f12005c1e786650e5200e4380401780061d3c2d081d70cde05c43e7802310421e0a003c0450007005c00c801f00621cf400381cf00060d3401f8087003603ec48a805302fe004c3c1842f0f2a1b7c15287930b7e1b9c37286eb0d1e196434d86870d661de41cc888d082e0014380892b0f1223343b685cb0081005e00b875e8033005c3af801f003201a448a40198032102c00f80170ebe093448a80811159006600b896b0ebd005e00b801f05ba012200bc0170f2a0b7400d802c802f0b740188003069a00fc043873d0b6a007c00d80fb00f6000c3bc80310e7a0b7400f8007000600fc04382af00360e14374887d0dce19643c9888d007e004c380878903f20342003c0c10e51000e006801b003e001c001803b00461e0c01f80870062004c00b83930182117c0bf87890f2a253c15284590b7e1b9c347814c802f007c003803b08be0142003c01f000600ec03b4003800e000c44f8018800f101c40080068007000c00b8019809a00ec323875f00361e4c011878300621cf412a876d0f121ca40248431005a1e5422c80248007101c40a803b0046006c06087ad115a00642c185870f3a137c3c481130232000c13d875f0e2a1e4c01780310e7a17440de8729005a00d43ca405180a21e5200cc407102a00ec0d18019098601b447c40198f5a0304011833500320a5422885b080a30a0c3b587f10e1e1dc4272803f0026008c04380310e7a163c09f85cb0b721ba4456887d06b500fe00f803e804b163c3c1802f0272167c0e78223102e024405188630dce1b94087864f0d0e106420b802b01a60bdc2ed8625004a017404f403f814e016a018c03b003e1e243b6805100f207c400d801f0026021c0118783086200c43ca805f0dbe228401f4079803e016e011804a80a3016c00f805100ef030400d802302a501d600f8788807f00fc2dc405f803e016c0354003800609c2018c01b0061017614281f480b307642de405581be225a022c1db017900e616e878901b200e4011876d0f060fdc21884590182006c3a78793007b0e1c03c4039913a01444a5402d8ebe1e4c010878901f61e0c01c802f0eda04e4218804b002600b438084430e2a20c40de805507ee020c36186c90ef21a3c31e864f0d66014443683bb076e0274054873d0e5200f4022830b0612088c0e984a50f42036c0a2402d81f6008402580130f061e24218879300b2003438a802d03290166010878907f203dc07d804b0f0610c43c9806f02ca128c3c582a50d6e1ca42f580a5127a1c5201cc75f0f2600843c480590e0200ec19f80130072065435786b10cb221f402a8715001a067c077403980421e241fe838700761d3c19f80f701f61e0c2178433086a16ac2d785190f5a0324150806f0ef202f4394810300720d640da405983f21c5406c87290ebe1e4c010878900760cfc41888d50e9e004c39e827d04860b3a00ac20b040600540e34003800609da020c3eb0cbe0c8c183403f8dd61acc433402990ce1abc347816c804b00a405b809e802b242400a80c2803f01d403b8321004a07c4080872900421e542e6874f055a168403a801b012a004c07d8783003e1fb411f81d907d21014052850b032e22844878057023211ac0e6808d0e21007e01080950036004c3ca85cd0e9e168416e8075003e166420288a301121b9c32c82dd01dd007e010809501f61e0c00d8013005e1e542e6874f055a0b7403a82210492007c39f87350de61c2c1c983fb09ca06f40058041007e06b406286e90dda147428d887d0bd617dc2ec855705ca18cc04685e706fa03ac09081310f4100fe010894e803f00843ca858f04421d3c00d8095002617343d286e70dd221f437286870cc60ab40eb85a102aa092407d8783005e0b7403a803f0c06043c00f87030df21bbc1cf84e5018a06e41c1805e803f00843ca874f0036025400985cd0f4a1b9c0eb80fb05ba007c02e80590f2101763e8877880b300843ca858f04421d3c00d8095002617343d286e70cb2211c02c80fb0f061b940eb802f073e168401f8603097e175c374887d0d0e198c16e84e300ba06ec1c1805f0ed900fe07d8138804b0c8403b801b0f2600843ca80fb0f061d3c13e81d103da0ab42d082dd00ea126c00d85cd004a00bc03e822b010a035c2ca859700260fa41108093035a02e401f86e70dca1bb40cf864f0cb2198c2f580bf02ba096417187030df605641b480ce812700bc156858d11761dec04986fa810b1e5427488a1007d01f601087950b9a1d3c13e81d1055a00343b687010e2a05743ff860880b703ec146805a80ef0f0c3af405f8a3200843ca874f0b42026402f84f302b209fc20d846f08da10e42f8405f80421e543a785a104ba097c13d814300be211203ac40d0b32093c46980210036) (ReplayFast.packedGroup 5 0x80470006001400082470351000e0028001048e006c3e082990fe2005426987bc800303ec00080070ed9000600f878900361e4c1c38011000a007c1da87830fe20674027873d0e52002c00080bd001a070c1ac82a50026000c11287148007001412783b5005e0e4c00182610e7a1ca400783f708621d3c3bc801707760edc1cb80370612002435584a101d2022c02b8875046d002632b86970e2a1b440b98008802f000c3a7868b0cae1a5c38a82110da20c540b980630011004e39e801f0e02005c3bc400180160ed400280110fe2067401787830726006c001804f04c2008c39480131062225c1c383f70862007c323800101661c043ec80430baa054408c85230d2212ec13d887d0b1201fc2d681eb018e146406586b90aa6164c0d782f1019a0b1401986dd07c1002e1da800500221fc40ce802f0f060e4c00d8003009e0984011872900260fdc218801f0e9e15cc1a686470e021c540a687910166002c021868b0a460724286827b050203b42d68519004d00463c18431000a007c1da802f0726000c3a7879508b21fc40f885cb00520044323889c802f09943c4400d804201ba003c055000b001c07f8004800f001c0128794800f01d400d8977002e1cf4001874f001a0ffc00386e6801b003400c4007802e1cf401c8223000e000c1308659041e04bc327801d00ea006c4bb874f04fa0a9c002800d003e008c1ff81290dda00ac2f588ce803b005c39e858f00ea006c4bb80390446000c3a7827d054e00140a0800704c2008c033881f00e61e4c37386e50dda019403188630cc617ac0c88259021a0fc434d801c805713a4001874f04a207e40a7802f0232223a011c0030e9e169c03040058ebe001c394801b01f61e0c3c980030e9e09f400380170e7a06240128023000a15b43ca85a1001a228c0a1801f00d6098403a8459031e03c404885f901561b9c37286ed00561c4404d869b0cc61a1c2f58259082e20f40c8810d093a0072012c0fb001a005c0184023801a005c003801f00061d3c0358070802f008c006c00d002d008e012876d006a006c011802d1141008e01280230f0601d4218803500361e4c00f80030e9e1d7c0378779005a0fac01e87948073001c3944025833e23543af80070e5201d43bc8067004a006c03a801f00061d3c3ca806b114203f43f980f2800f006c01a875f000e007c01680390f2900d600f80488033190403a4007814a05a400c8035002e001a01ac003003203ec00d801f0f2a01ac4a7808e803300640ec823f0ac60f7409385888033007c3f68019081d009e27d802709f100c600f804b000d009600f878903e215342e8802c8033)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835048 : (runProg 6 (evenMask 217) (s1835048,get4 s1835048 0) p1835048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h51 h60 h62 h100 h114 h115 h122 h123 h125 h128
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u36 := (R (R (R Z4107 u51 51) u100 100) u115 115)
  have u124 := (R (R (R Z4155 u51 51) u60 60) u115 115)
  have u126 := (R (R (R Z4156 u51 51) u62 62) u115 115)
  have good : Claims4 f s1835048 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1312,(R u124 Z2252 124),Z3386⟩,⟨Z551,Z1487,Z2415,Z3654⟩,⟨Z781,(R u65 Z1682 65),Z2726,(R (R Z4026 u51 51) u115 115)⟩,⟨(R u70 Z1097 70),(R u36 Z2022 36),(R u57 Z2929 57),Z4132⟩⟩,⟨⟨(R u71 Z312 71),Z1375,Z2304,Z3441⟩,⟨(R Z602 u5 5),(R u126 Z1526 126),Z2457,Z3733⟩,⟨(R (R Z870 u2 2) u50 50),(R (R (R Z1797 u67 67) u100 100) u115 115),(R u126 (R u114 Z2784 114) 126),Z4052⟩,⟨(R u71 Z1144 71),(R u121 Z2093 121),(R u57 Z3118 57),(R u71 Z1144 71)⟩⟩,⟨⟨Z434,(R u124 Z1408 124),(R u126 Z2361 126),Z3519⟩,⟨(R u70 Z668 70),Z1565,(R u121 (R u114 Z2519 114) 121),Z3827⟩,⟨Z951,(R Z1901 u69 69),Z2840,Z4073⟩,⟨Z1202,Z2150,Z3257,Z1202⟩⟩,⟨⟨Z484,Z1455,Z2389,Z3589⟩,⟨(R u71 Z727 71),Z1609,(R (R u114 Z2593 114) u122 122),Z3880⟩,⟨Z1037,(R u7 Z1971 7),(R Z2909 u128 128),Z4097⟩,⟨(R u121 Z1255 121),(R Z2219 u123 123),Z3328,(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1320 u122 122),(R u124 Z2261 124),Z3412⟩,⟨Z559,Z1509,Z2420,Z3688⟩,⟨Z792,(R u36 Z1695 36),Z2738,Z4032⟩,⟨(R u70 Z1103 70),Z2045,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z4141 u51 51) u115 115)⟩⟩,⟨⟨(R u1 Z373 1),Z1380,(R Z2326 u125 125),Z3462⟩,⟨Z619,Z1536,Z2461,Z3756⟩,⟨(R u114 Z886 114),Z1852,(R u126 (R u114 Z2790 114) 126),(R (R Z4057 u51 51) u115 115)⟩,⟨(R u71 Z1153 71),(R u121 Z2102 121),(R u126 Z3204 126),(R u71 Z1153 71)⟩⟩,⟨⟨Z451,(R u124 Z1416 124),(R u126 Z2369 126),Z3534⟩,⟨(R u70 Z676 70),Z1573,(R u121 Z2532 121),Z3831⟩,⟨Z977,(R u70 Z1940 70),(R Z2855 u115 115),Z4080⟩,⟨(R Z1213 u72 72),(R Z2166 u122 122),(R (R Z3262 u123 123) u128 128),(R Z1213 u72 72)⟩⟩,⟨⟨(R Z496 u3 3),Z1462,Z2394,Z3596⟩,⟨Z739,Z1624,(R u124 (R u114 Z2688 114) 124),Z3884⟩,⟨(R Z1051 u69 69),(R u71 Z1988 71),(R u57 Z2915 57),Z4114⟩,⟨(R u121 Z1261 121),Z2223,Z3337,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1345,Z2276,Z3424⟩,⟨Z578,Z1513,Z2425,Z3712⟩,⟨(R u1 Z811 1),(R u114 Z1736 114),(R Z2748 u125 125),Z4038⟩,⟨(R u7 Z1116 7),(R u57 Z2067 57),(R u57 Z3015 57),(R (R Z4153 u51 51) u115 115)⟩⟩,⟨⟨(R u65 Z405 65),Z1387,Z2330,Z3491⟩,⟨(R Z628 u69 69),Z1545,(R Z2482 u128 128),Z3761⟩,⟨Z899,(R Z1875 u5 5),(R u126 (R u114 Z2797 114) 126),Z4063⟩,⟨Z1168,(R u121 Z2109 121),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z1168⟩⟩,⟨⟨(R Z468 u66 66),(R u124 Z1421 124),Z2377,Z3568⟩,⟨(R u7 Z691 7),Z1579,(R u114 Z2579 114),Z3837⟩,⟨Z1001,(R u70 Z1947 70),Z2881,Z4085⟩,⟨(R u57 Z1223 57),Z2170,Z3284,(R u57 Z1223 57)⟩⟩,⟨⟨Z510,(R Z1476 u125 125),Z2399,Z3615⟩,⟨Z751,(R Z1637 u128 128),Z2706,Z4016⟩,⟨(R u6 Z1063 6),(R u71 Z1997 71),(R u57 Z2919 57),Z4119⟩,⟨Z1283,(R u36 Z2228 36),Z3373,Z1283⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1371 u123 123),Z2299,Z3433⟩,⟨Z590,(R u126 Z1520 126),Z2433,Z3718⟩,⟨Z845,Z1757,Z2753,Z4044⟩,⟨(R u7 Z1129 7),(R u57 Z2076 57),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4161⟩⟩,⟨⟨Z424,Z1402,Z2336,Z3508⟩,⟨(R u6 Z644 6),Z1550,(R Z2487 u128 128),Z3801⟩,⟨Z929,Z1890,Z2810,Z4068⟩,⟨Z1176,Z2139,Z3232,Z1176⟩⟩,⟨⟨Z477,Z1450,Z2385,Z3575⟩,⟨(R u71 Z720 71),Z1584,(R (R u114 Z2588 114) u122 122),Z3861⟩,⟨Z1019,Z1958,Z2885,Z4092⟩,⟨(R u121 Z1246 121),Z2200,Z3320,(R u121 Z1246 121)⟩⟩,⟨⟨(R Z522 u67 67),(R Z1480 u125 125),Z2411,Z3619⟩,⟨(R Z760 u8 8),(R u65 Z1670 65),Z2721,Z4021⟩,⟨Z1079,(R u71 Z2003 71),(R u57 Z2924 57),(R (R Z4126 u51 51) u115 115)⟩,⟨Z1294,Z2236,Z3380,Z1294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1317 u122 122),Z2253,Z3388⟩,⟨Z553,Z1492,Z2416,Z3656⟩,⟨(R Z786 u72 72),(R u65 Z1684 65),Z2729,Z4027⟩,⟨(R u70 Z1099 70),(R u36 Z2023 36),(R u121 Z2942 121),(R (R Z4134 u51 51) u115 115)⟩⟩,⟨⟨(R u71 Z313 71),Z1376,Z2306,Z3443⟩,⟨Z612,Z1528,Z2458,Z3735⟩,⟨(R u114 Z875 114),(R u36 Z1800 36),(R u114 Z2786 114),Z4053⟩,⟨(R u71 Z1146 71),(R u121 Z2096 121),(R u57 Z3122 57),(R u71 Z1146 71)⟩⟩,⟨⟨Z437,(R u124 Z1410 124),(R u126 Z2363 126),Z3521⟩,⟨(R u70 Z670 70),Z1567,(R u121 (R u114 Z2522 114) 121),Z3828⟩,⟨Z964,(R u6 Z1921 6),Z2841,Z4076⟩,⟨Z1207,Z2154,(R (R (R Z3258 u123 123) u125 125) u128 128),Z1207⟩⟩,⟨⟨Z490,Z1456,Z2390,Z3591⟩,⟨(R u71 Z729 71),Z1610,Z2647,Z3881⟩,⟨Z1039,(R u7 Z1974 7),(R Z2910 u128 128),Z4098⟩,⟨(R u121 Z1257 121),(R Z2220 u123 123),Z3331,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z1321 u122 122),(R u124 Z2265 124),Z3415⟩,⟨Z574,Z1510,Z2421,Z3707⟩,⟨(R u1 Z798 1),(R u36 Z1704 36),Z2739,Z4033⟩,⟨Z1105,(R (R Z2059 u72 72) u100 100),(R u57 Z2956 57),Z4142⟩⟩,⟨⟨(R u1 Z379 1),Z1381,(R Z2327 u125 125),Z3469⟩,⟨Z622,Z1537,Z2462,Z3758⟩,⟨(R u114 Z889 114),Z1860,(R u126 Z2793 126),Z4058⟩,⟨(R u71 Z1155 71),(R u121 Z2104 121),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R u71 Z1155 71)⟩⟩,⟨⟨Z457,(R u124 Z1417 124),(R u126 Z2371 126),Z3563⟩,⟨(R u70 Z677 70),Z1575,(R u114 Z2568 114),Z3832⟩,⟨Z988,(R u70 Z1941 70),(R Z2857 u115 115),Z4081⟩,⟨(R Z1214 u72 72),(R Z2167 u122 122),Z3272,(R Z1214 u72 72)⟩⟩,⟨⟨(R Z500 u3 3),Z1465,Z2395,Z3603⟩,⟨Z745,Z1625,(R u124 Z2691 124),Z3885⟩,⟨(R Z1053 u69 69),(R u71 Z1991 71),(R u57 Z2916 57),Z4115⟩,⟨Z1263,Z2224,Z3339,Z1263⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1354,Z2280,Z3425⟩,⟨Z580,(R u126 Z1514 126),Z2427,Z3713⟩,⟨(R u65 Z824 65),(R (R Z1741 u66 66) u100 100),(R Z2750 u125 125),Z4039⟩,⟨(R u7 Z1118 7),(R u57 Z2070 57),(R u124 Z3098 124),(R (R Z4154 u51 51) u115 115)⟩⟩,⟨⟨(R u65 Z408 65),Z1389,Z2331,Z3495⟩,⟨Z633,Z1546,(R Z2484 u128 128),Z3762⟩,⟨Z900,Z1881,Z2806,Z4064⟩,⟨Z1170,Z2112,(R (R u126 (R Z3210 u122 122) 126) u128 128),Z1170⟩⟩,⟨⟨(R Z469 u66 66),Z1422,Z2382,Z3569⟩,⟨(R u7 Z697 7),Z1581,(R u114 Z2580 114),Z3840⟩,⟨Z1002,(R u70 Z1949 70),Z2882,Z4086⟩,⟨(R u57 Z1225 57),Z2191,Z3317,(R u57 Z1225 57)⟩⟩,⟨⟨Z516,(R Z1477 u125 125),Z2401,Z3616⟩,⟨Z752,(R Z1639 u128 128),Z2710,Z4017⟩,⟨(R u6 Z1069 6),(R u71 Z1999 71),(R u57 Z2920 57),Z4122⟩,⟨Z1291,Z2230,Z3375,Z1291⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1372 u123 123),Z2301,Z3434⟩,⟨Z596,(R u126 Z1522 126),Z2435,Z3719⟩,⟨Z847,(R (R Z1772 u3 3) u51 51),Z2756,Z4048⟩,⟨(R u7 Z1130 7),(R u57 Z2078 57),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4164⟩⟩,⟨⟨Z425,Z1403,Z2340,Z3509⟩,⟨(R u6 Z653 6),Z1553,Z2488,Z3803⟩,⟨Z935,Z1892,Z2814,Z4069⟩,⟨Z1178,Z2140,Z3233,Z1178⟩⟩,⟨⟨Z478,Z1451,Z2386,Z3578⟩,⟨(R u71 Z721 71),Z1585,(R (R u114 Z2589 114) u122 122),Z3866⟩,⟨Z1022,(R u7 Z1965 7),Z2888,Z4093⟩,⟨(R u121 Z1249 121),Z2203,Z3321,(R u121 Z1249 121)⟩⟩,⟨⟨Z527,Z1481,Z2412,Z3620⟩,⟨(R Z761 u8 8),(R u65 Z1673 65),Z2722,Z4022⟩,⟨(R u70 Z1089 70),(R u71 Z2004 71),(R u57 Z2926 57),Z4127⟩,⟨Z1300,(R u36 Z2238 36),Z3382,Z1300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1318 u122 122),(R u124 Z2255 124),Z3390⟩,⟨Z556,Z1493,Z2418,Z3670⟩,⟨(R Z787 u72 72),Z1687,Z2730,Z4028⟩,⟨(R u70 Z1100 70),Z2025,(R u121 Z2943 121),Z4136⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1377,(R Z2323 u125 125),Z3445⟩,⟨Z616,Z1534,Z2459,Z3737⟩,⟨(R u114 Z878 114),(R u36 Z1824 36),(R u126 Z2787 126),Z4054⟩,⟨(R u71 Z1150 71),(R u121 Z2098 121),(R u57 Z3123 57),(R u71 Z1150 71)⟩⟩,⟨⟨Z440,(R u124 Z1411 124),(R u126 Z2365 126),Z3522⟩,⟨(R u70 Z673 70),Z1569,(R u121 (R u114 Z2523 114) 121),Z3829⟩,⟨Z973,(R u6 Z1925 6),Z2846,Z4077⟩,⟨(R Z1210 u72 72),Z2161,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z1210 u72 72)⟩⟩,⟨⟨Z493,Z1459,Z2392,Z3593⟩,⟨(R u71 Z730 71),Z1612,(R u36 Z2666 36),Z3882⟩,⟨Z1045,(R u7 Z1977 7),(R Z2911 u128 128),Z4101⟩,⟨(R u121 Z1258 121),(R Z2221 u123 123),Z3333,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1322,(R u124 Z2268 124),Z3417⟩,⟨Z575,(R u126 Z1511 126),Z2422,Z3708⟩,⟨(R u1 Z804 1),(R u114 Z1725 114),Z2742,Z4035⟩,⟨Z1110,(R (R Z2060 u72 72) u100 100),(R u57 Z3011 57),Z4143⟩⟩,⟨⟨Z391,Z1383,(R Z2328 u125 125),Z3470⟩,⟨Z625,Z1538,Z2465,Z3759⟩,⟨(R Z892 u66 66),Z1866,(R u126 Z2794 126),Z4059⟩,⟨(R u71 Z1156 71),(R u121 Z2106 121),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R u71 Z1156 71)⟩⟩,⟨⟨Z459,(R u124 Z1419 124),(R u126 Z2372 126),Z3564⟩,⟨(R u70 Z679 70),Z1576,(R u114 Z2570 114),Z3833⟩,⟨Z992,(R u70 Z1944 70),Z2859,Z4082⟩,⟨Z1216,(R Z2168 u122 122),Z3273,Z1216⟩⟩,⟨⟨Z504,Z1466,Z2396,Z3613⟩,⟨Z746,(R Z1635 u128 128),Z2703,Z3886⟩,⟨(R Z1056 u69 69),(R u71 Z1993 71),(R u57 Z2917 57),(R (R Z4117 u51 51) u115 115)⟩,⟨Z1269,(R u36 Z2225 36),Z3341,Z1269⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1360,Z2285,Z3427⟩,⟨Z584,(R u126 Z1516 126),Z2430,Z3715⟩,⟨(R u65 Z835 65),(R u36 Z1748 36),(R Z2751 u125 125),(R (R Z4042 u51 51) u115 115)⟩,⟨(R u7 Z1126 7),(R u57 Z2072 57),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R Z4157 u51 51) u115 115)⟩⟩,⟨⟨(R u65 Z409 65),Z1392,Z2333,Z3500⟩,⟨(R u6 Z635 6),Z1547,(R Z2485 u128 128),Z3763⟩,⟨Z903,Z1884,Z2808,Z4066⟩,⟨Z1172,Z2117,Z3211,Z1172⟩⟩,⟨⟨(R Z472 u66 66),Z1428,Z2383,Z3570⟩,⟨Z709,Z1582,(R u114 Z2583 114),Z3841⟩,⟨Z1003,(R u70 Z1950 70),Z2883,Z4089⟩,⟨(R u57 Z1226 57),Z2193,Z3318,(R u57 Z1226 57)⟩⟩,⟨⟨Z519,(R Z1478 u125 125),Z2409,Z3617⟩,⟨Z755,(R u1 Z1656 1),Z2712,Z4018⟩,⟨(R u6 Z1073 6),(R u71 Z2000 71),(R u57 Z2921 57),Z4123⟩,⟨Z1292,(R u36 Z2232 36),Z3376,Z1292⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1373 u123 123),Z2302,Z3437⟩,⟨Z599,(R u126 Z1523 126),Z2448,Z3722⟩,⟨Z856,Z1783,Z2757,Z4049⟩,⟨(R u71 Z1139 71),(R u57 Z2080 57),(R u57 Z3116 57),(R u71 Z1139 71)⟩⟩,⟨⟨Z431,Z1404,Z2342,Z3510⟩,⟨(R u70 Z661 70),Z1561,(R u57 Z2505 57),Z3823⟩,⟨(R (R Z947 u67 67) u115 115),Z1895,Z2815,(R (R Z4071 u51 51) u115 115)⟩,⟨Z1181,Z2141,Z3234,Z1181⟩⟩,⟨⟨Z480,Z1453,Z2387,Z3579⟩,⟨(R u71 Z723 71),Z1587,(R (R u114 Z2591 114) u122 122),Z3868⟩,⟨(R Z1027 u5 5),(R u7 Z1967 7),(R Z2906 u128 128),Z4094⟩,⟨(R u121 Z1251 121),Z2209,Z3323,(R u121 Z1251 121)⟩⟩,⟨⟨Z528,Z1482,Z2413,Z3644⟩,⟨(R Z763 u8 8),(R u65 Z1676 65),Z2723,Z4023⟩,⟨(R u70 Z1091 70),(R u36 Z2017 36),(R u57 Z2927 57),Z4128⟩,⟨Z1301,(R u36 Z2241 36),Z3384,Z1301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1319 u122 122),(R u124 Z2259 124),Z3408⟩,⟨Z557,(R Z1507 u62 62),Z2419,Z3684⟩,⟨(R Z789 u72 72),Z1693,Z2733,Z4031⟩,⟨(R u70 Z1102 70),(R u36 Z2028 36),(R u121 Z2944 121),Z4139⟩⟩,⟨⟨(R u1 Z370 1),Z1378,(R Z2325 u125 125),Z3446⟩,⟨Z618,Z1535,Z2460,Z3739⟩,⟨(R u114 Z880 114),(R u36 Z1825 36),(R u126 Z2788 126),Z4055⟩,⟨(R u71 Z1152 71),(R u121 Z2100 121),(R u57 Z3124 57),(R u71 Z1152 71)⟩⟩,⟨⟨(R Z443 u2 2),(R u124 Z1414 124),(R u126 Z2367 126),Z3524⟩,⟨(R u70 Z674 70),Z1570,(R u121 Z2531 121),Z3830⟩,⟨Z976,(R u70 Z1938 70),Z2847,Z4079⟩,⟨(R Z1212 u72 72),(R Z2164 u122 122),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z1212 u72 72)⟩⟩,⟨⟨(R Z495 u3 3),Z1460,Z2393,Z3595⟩,⟨(R u71 Z732 71),Z1613,(R u124 (R u114 Z2684 114) 124),Z3883⟩,⟨Z1048,Z1979,(R u57 Z2914 57),Z4113⟩,⟨(R u121 Z1260 121),(R Z2222 u123 123),Z3335,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1344,(R Z2271 u100 100),Z3418⟩,⟨Z577,Z1512,Z2424,Z3710⟩,⟨(R u1 Z808 1),(R u114 Z1727 114),(R Z2747 u125 125),Z4037⟩,⟨(R u7 Z1113 7),Z2064,(R u57 Z3012 57),Z4146⟩⟩,⟨⟨(R u65 Z396 65),Z1386,Z2329,Z3472⟩,⟨(R Z627 u69 69),Z1541,Z2472,Z3760⟩,⟨Z898,Z1869,(R u126 (R u114 Z2796 114) 126),Z4062⟩,⟨Z1163,(R u121 Z2107 121),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),Z1163⟩⟩,⟨⟨Z466,(R u124 Z1420 124),(R u126 Z2374 126),Z3566⟩,⟨(R u7 Z688 7),Z1578,(R u114 Z2571 114),Z3835⟩,⟨Z999,(R u70 Z1946 70),Z2880,(R (R Z4084 u51 51) u115 115)⟩,⟨(R u57 Z1220 57),(R Z2169 u122 122),Z3274,(R u57 Z1220 57)⟩⟩,⟨⟨Z507,Z1468,Z2398,Z3614⟩,⟨Z749,(R Z1636 u128 128),Z2704,Z4015⟩,⟨Z1057,(R u71 Z1994 71),(R u57 Z2918 57),Z4118⟩,⟨Z1280,Z2227,Z3372,Z1280⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1370 u123 123),Z2297,Z3430⟩,⟨Z587,(R u126 Z1517 126),Z2432,Z3716⟩,⟨Z840,(R u36 Z1751 36),(R Z2752 u125 125),Z4043⟩,⟨(R u7 Z1127 7),(R u57 Z2074 57),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z4158⟩⟩,⟨⟨Z421,(R Z1400 u60 60),Z2334,Z3505⟩,⟨(R u6 Z638 6),Z1549,(R Z2486 u128 128),Z3764⟩,⟨(R (R Z921 u3 3) u51 51),Z1886,Z2809,Z4067⟩,⟨Z1174,Z2138,Z3231,Z1174⟩⟩,⟨⟨Z474,Z1431,Z2384,Z3572⟩,⟨(R u71 Z714 71),Z1583,(R u114 Z2586 114),Z3854⟩,⟨Z1013,(R u70 Z1951 70),Z2884,Z4091⟩,⟨(R u57 Z1229 57),Z2197,Z3319,(R u57 Z1229 57)⟩⟩,⟨⟨(R Z521 u67 67),(R Z1479 u125 125),Z2410,Z3618⟩,⟨Z758,(R u1 Z1659 1),Z2713,Z4019⟩,⟨(R u6 Z1077 6),(R u71 Z2002 71),(R u57 Z2923 57),Z4124⟩,⟨Z1293,(R u36 Z2234 36),Z3378,Z1293⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z1374 u123 123),Z2303,Z3439⟩,⟨(R Z601 u5 5),(R u126 Z1525 126),Z2456,Z3724⟩,⟨(R (R Z868 u2 2) u50 50),(R (R (R Z1795 u67 67) u100 100) u115 115),(R u126 Z2781 126),Z4050⟩,⟨(R u71 Z1142 71),(R u57 Z2081 57),(R u57 Z3117 57),(R u71 Z1142 71)⟩⟩,⟨⟨Z433,(R u124 Z1405 124),(R u126 Z2358 126),Z3512⟩,⟨(R u70 Z667 70),Z1564,(R u57 Z2506 57),Z3826⟩,⟨(R (R Z950 u67 67) u115 115),(R Z1900 u69 69),Z2834,Z4072⟩,⟨Z1200,Z2143,Z3237,Z1200⟩⟩,⟨⟨Z481,Z1454,Z2388,Z3583⟩,⟨(R u71 Z726 71),Z1608,(R (R u114 Z2592 114) u122 122),Z3875⟩,⟨Z1032,(R u7 Z1968 7),(R Z2907 u128 128),(R (R Z4096 u51 51) u115 115)⟩,⟨(R u121 Z1252 121),(R Z2217 u123 123),Z3327,(R u121 Z1252 121)⟩⟩,⟨⟨Z549,Z1486,Z2414,Z3651⟩,⟨Z778,(R u65 Z1679 65),Z2724,Z4024⟩,⟨(R u70 Z1093 70),Z2019,(R u57 Z2928 57),Z4131⟩,⟨Z1306,Z2250,Z3385,Z1306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835048 ok1835048)
