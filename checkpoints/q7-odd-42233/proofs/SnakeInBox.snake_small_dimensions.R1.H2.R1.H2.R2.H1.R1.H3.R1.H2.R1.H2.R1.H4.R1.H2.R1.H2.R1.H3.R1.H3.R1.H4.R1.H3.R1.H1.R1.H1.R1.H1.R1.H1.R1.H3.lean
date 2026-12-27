import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1831831 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178773) (lf 286739) (lf 286739)) (lf 7449468967) (lf 110514274869385) (lf 15772475619)) (node (node (lf 119307280507029) (lf 3162443) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163456660) (lf 16040730831) (lf 7584194667)) (node (node (lf 1318945) (lf 3506557) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 972895731106496662) (lf 9372026984762366017710)) (node (node (lf 26940786663461) (lf 138551351017536) (lf 26940786663461) (lf 26940786663461)) (lf 106115691323553) (lf 53332690034719) (lf 8523833403))) (node (node (node (lf 13691617436) (lf 3408159) (lf 13691617436) (lf 13691617436)) (lf 62126769446959) (lf 58829979623499) (lf 108203214755541699262988326)) (node (node (lf 102814874558611) (lf 3277149) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 12396716465226540220488) (lf 110016824881924623630434348)) (node (node (lf 1008911880453062808) (lf 119856968712216) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 139100906021021) (lf 1794139) (lf 132507192074449)) (node (node (lf 8560118009301034123400) (lf 2064508) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 123710025162959) (lf 2089087))) (node (node (node (lf 12013756563) (lf 3522861) (lf 12013756563) (lf 12013756563)) (lf 864788446912544936) (lf 7315497035) (lf 62129454243913)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 6107619411) (lf 62129856929871)) (node (node (lf 29140078338083) (lf 138549740404776) (lf 29140078338083) (lf 29140078338083)) (lf 69823350956079) (lf 122610245001371) (lf 974947)) (node (node (lf 129205167055019) (lf 128657893703776) (lf 129205167055019) (lf 129205167055019)) (lf 47833655337027) (lf 9371954918370892693662) (lf 70927023841377))) (node (node (node (lf 1252017190694215698) (lf 3350935) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12550824099) (lf 15906611405) (lf 1925227)) (node (node (lf 4228112411) (lf 3539313) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 103367511432038939215151126) (lf 140203907735787)) (node (node (lf 56627600613411) (lf 117660227125306) (lf 56627600613411) (lf 56627600613411)) (lf 17114325179) (lf 123709890977997) (lf 8523800679)) (node (lf 12684992683) (lf 127007486173379) (lf 123709890961569) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 3162391) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 128106595147913) (lf 15772442787)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308695) (lf 14966972615) (lf 8389501035)) (node (node (lf 53328528777241) (lf 3408255) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311917) (lf 53332287348809) (lf 9372022478413690945710)) (node (node (lf 89464347826477860678565896) (lf 123158724870216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 869299194305118368) (lf 69825498701855) (lf 2072701))) (node (node (node (lf 1695903) (lf 3391779) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 12175328513094859710530) (lf 131407143526599)) (node (node (lf 120409073901723) (lf 3440993) (lf 120409073901723) (lf 120409073901723)) (lf 12416622745) (lf 123709085573321) (lf 139104127639757)) (node (node (lf 6644129827) (lf 139648178307096) (lf 6644129827) (lf 6644129827)) (lf 139101174472877) (lf 52232909840411) (lf 1085498367919587536)) (node (node (lf 58827831894059) (lf 126458199326806) (lf 58827831894059) (lf 58827831894059)) (lf 15235375299) (lf 140202833862815) (lf 115457138711704186634747966))) (node (node (node (lf 29138736029715) (lf 3375413) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 6241755205) (lf 7584161833)) (node (node (lf 10805813397) (lf 3391851) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 6107586579) (lf 62129856897071)) (node (node (lf 3557105701) (lf 1474612) (lf 3557105701) (lf 3557105701)) (lf 11732417495893935505438) (lf 999920078253801626) (lf 1007699)) (node (node (lf 1053944579064430763) (lf 128658296356966) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687899719) (lf 53332690051105) (lf 70927023611969))) (node (node (node (lf 14429659287) (lf 3473729) (lf 14429659287) (lf 14429659287)) (lf 93091568025198314593337380) (lf 5436465223) (lf 131407546245347)) (node (node (lf 86441664369572614550798358) (lf 3473779) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855787295844155546) (lf 122610110882003) (lf 132507192058063)) (node (node (lf 96218610196643) (lf 128655343566906) (lf 96218610196643) (lf 96218610196643)) (lf 17114325151) (lf 139103053766813) (lf 1900760)) (node (lf 15906250925) (lf 1035941177416278210) (lf 1013431976714764448) (lf 3178765)))) (node (node (node (node (lf 110512261243017) (lf 3408153) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 128107668971721) (lf 13134604257418583752740)) (node (node (lf 7969822190145161560200) (lf 3408215) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954128038) (lf 1712209) (lf 68726792478765)) (node (node (lf 10625756967207516225564) (lf 3539327) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115557187765) (lf 15101272279) (lf 111225898279995991999184944)) (node (node (lf 128104447402121) (lf 138551887888456) (lf 128104447402121) (lf 128104447402121)) (lf 4765294659) (lf 69825364451407) (lf 114852565098911132447113276))) (node (node (node (lf 1812111379) (lf 3408169) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 120410416439491) (lf 1071984270166999206)) (node (node (lf 1286173) (lf 3539297) (lf 1286173) (lf 1286173)) (lf 1581241) (lf 132506252353741) (lf 1135039063399416012)) (node (node (lf 15235063971) (lf 109962437656616) (lf 15235063971) (lf 15235063971)) (lf 7084401006900703232156) (lf 104576584825608357357895706) (lf 1085498367650955440)) (node (node (lf 96218878664867) (lf 139652339056726) (lf 96218878664867) (lf 96218878664867)) (lf 5167980613) (lf 140202699612367) (lf 115457101795695841518534718))) (node (node (node (lf 99516339626131) (lf 3506485) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 13758980293) (lf 132506789404873)) (node (node (lf 14832345237) (lf 3285391) (lf 14832345237) (lf 14832345237)) (lf 94905178124558541550665754) (lf 14430134419) (lf 61030076833871)) (node (node (lf 99517145063587) (lf 126455917625396) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117051) (lf 53332555817037) (lf 111830139851395718072385586)) (node (node (lf 7315234859) (lf 131957099724906) (lf 7315234859) (lf 7315234859)) (lf 12027736546106405347394) (lf 106390194929471084095471648) (lf 70926084087873))) (node (node (node (lf 963857191877664914) (lf 3342661) (lf 963857191877664914) (lf 963857191877664914)) (lf 93091568025198314593222676) (lf 6375989323) (lf 131407411962027)) (node (node (lf 14966595743) (lf 3449251) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 122610110881943) (lf 140203773485287)) (node (node (lf 127005338443943) (lf 109964048269376) (lf 127005338443943) (lf 127005338443943)) (lf 96718788228421268288241712) (lf 1008927827197264028) (lf 15571026104)) (node (lf 8707709976289488486564) (lf 1646665) (lf 1859683) (lf 3293453)))) (node (node (node (node (lf 147339658756124) (lf 3162395) (lf 147339658756124) (lf 147339658756124)) (lf 8781505959783715651750) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 50031738740763) (lf 3539287) (lf 50031738740763) (lf 50031738740763)) (lf 104465551376534) (lf 62127843418185) (lf 68727060930637)) (node (node (lf 123708011454617) (lf 105563317338136) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665325) (lf 15101272265) (lf 111225898279994892218925104)) (node (node (lf 6789194545579406164104) (lf 1835104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 123710025195735) (lf 16980476092))) (node (node (node (lf 12013707411) (lf 3195179) (lf 12013707411) (lf 12013707411)) (lf 132504104607919) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 4093911069) (lf 3457381) (lf 4093911069) (lf 4093911069)) (lf 106115288703129) (lf 1080987069898670284) (lf 1135039063399170220)) (node (node (lf 15235113123) (lf 123156577386536) (lf 15235113123) (lf 15235113123)) (lf 1564735) (lf 121510733439179) (lf 958563)) (node (node (lf 129204227498147) (lf 131956025983066) (lf 129204227498147) (lf 129204227498147)) (lf 13423386818) (lf 9371954918371161194702) (lf 17114579134))) (node (node (node (lf 98966516727957) (lf 3440955) (lf 98966516727957) (lf 98966516727957)) (lf 12148170899) (lf 14832771277) (lf 16175145161)) (node (node (lf 2214846487) (lf 3441009) (lf 2214846487) (lf 2214846487)) (lf 105016045559979) (lf 1761367) (lf 69826438291535)) (node (node (lf 98967322140834) (lf 139650057355316) (lf 98967322140834) (lf 98967322140834)) (lf 140200686117039) (lf 68725718605853) (lf 15168323762)) (node (node (lf 7315365933) (lf 139654083887216) (lf 7315365933) (lf 7315365933)) (lf 127007083520195) (lf 123710025179345) (lf 3219847))) (node (node (node (lf 84628054252196339615170568) (lf 3375433) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 846777897163571364) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 3391869) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 118211661586583) (lf 140203773485231)) (node (node (lf 15503515811) (lf 123158187999296) (lf 15503515811) (lf 15503515811)) (lf 96718788228420168508112928) (lf 1826911) (lf 8389615707)) (node (lf 4228259887) (lf 99135754527527676485877768) (lf 811043) (lf 3244303))))) (node (node (node (node (node (lf 141841429446674) (lf 3195157) (lf 141841429446674) (lf 141841429446674)) (lf 7449600047) (lf 119311039013063) (lf 15504007363)) (node (node (lf 119307817394327) (lf 3195211) (lf 119307817394327) (lf 119307817394327)) (lf 12416606375) (lf 13893198023) (lf 68727060930667)) (node (node (lf 35736342749209) (lf 3539325) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 999917878962077846) (lf 8855513644349823500462)) (node (node (lf 89464347826477860678582308) (lf 139650862661696) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171377) (lf 53332690001999) (lf 8255266907))) (node (node (node (lf 647215) (lf 3178785) (lf 647215) (lf 647215)) (lf 35737416605737) (lf 58829979639883) (lf 128108608643271)) (node (node (lf 120409073885339) (lf 3318163) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 12396716473473078771788) (lf 139104396091627)) (node (node (lf 2617548835) (lf 126454038577176) (lf 2617548835) (lf 2617548835)) (lf 106115557138605) (lf 52233044189259) (lf 132507192074417)) (node (node (lf 8560118009301034107016) (lf 2080894) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161600707) (lf 140202833862871) (lf 70927023726687))) (node (node (node (lf 14161240211) (lf 3211569) (lf 14161240211) (lf 14161240211)) (lf 1080961229026328744) (lf 5436448837) (lf 62129454243881)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (lf 12953526441) (lf 5839151171) (lf 62129856929839)) (node (node (lf 3557072931) (lf 139649252048936) (lf 3557072931) (lf 3557072931)) (lf 69823350956063) (lf 120410684874907) (lf 974931)) (node (node (lf 129205167022243) (lf 131956428636256) (lf 129205167022243) (lf 129205167022243)) (lf 56629748359235) (lf 1843297) (lf 70927023841345))) (node (node (node (lf 1252047977422446610) (lf 3375425) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12550824083) (lf 8707854109071898132676) (lf 109412288176133265261609034)) (node (node (lf 6375596059) (lf 3359091) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 103367511405016791359471638) (lf 132507192090831)) (node (node (lf 56628003282983) (lf 119859250413626) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 139103322218715) (lf 8523800663)) (node (lf 15906218155) (lf 127008023044291) (lf 123709622460577) (lf 3482023)))) (node (node (node (node (lf 13020446866) (lf 3211543) (lf 13020446866) (lf 13020446866)) (lf 16040468655) (lf 128107132035269) (lf 1053968771877191842)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416508055) (lf 16040714439) (lf 7315742797)) (node (node (lf 53330676293661) (lf 3441023) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810925) (lf 53332287348761) (lf 1974385)) (node (node (lf 97318121824421) (lf 126457259802696) (lf 97318121824421) (lf 97318121824421)) (lf 869299194305052832) (lf 52232909938767) (lf 114852675792889672658419804))) (node (node (node (lf 1695919) (lf 3309861) (lf 1695919) (lf 1695919)) (lf 11215908654132681343016) (lf 120410416455883) (lf 127008828350631)) (node (node (lf 120409073868947) (lf 3473761) (lf 120409073868947) (lf 120409073868947)) (lf 1515701) (lf 132505178595529) (lf 139104127639725)) (node (node (lf 87650737709102135901454371) (lf 98967321215016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472861) (lf 50033349713947) (lf 1085498367919587504)) (node (node (lf 58827831861283) (lf 128657222615126) (lf 58827831861283) (lf 58827831861283)) (lf 8338874188302428700867) (lf 122610245099727) (lf 115457138711704186634616894))) (node (node (node (lf 29139004497941) (lf 3391797) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 7315497029) (lf 7047028777)) (node (node (lf 12684894365) (lf 3441003) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 12470404365078690807826) (lf 69826572574799)) (node (node (lf 3557138469) (lf 117659824472116) (lf 3557138469) (lf 3557138469)) (lf 12953575611) (lf 990912328639266970) (lf 811091)) (node (node (lf 1417261) (lf 131956831289446) (lf 1417261) (lf 1417261)) (lf 56630687883331) (lf 106390194929471084095537232) (lf 70926889525345))) (node (node (node (lf 10671546515) (lf 3522881) (lf 10671546515) (lf 10671546515)) (lf 93091568025198314593337364) (lf 6376005711) (lf 131407546245323)) (node (node (lf 10805829787) (lf 3506547) (lf 10805829787) (lf 10805829787)) (lf 846779546229620890) (lf 119311441748167) (lf 132507192058031)) (node (node (lf 11342766243) (lf 131953878499386) (lf 11342766243) (lf 11342766243)) (lf 9371810785588751483038) (lf 139103322218701) (lf 1900728)) (node (lf 12684992677) (lf 1035945575462789314) (lf 1013431976714698912) (lf 3195149)))) (node (node (node (node (lf 11275534473) (lf 3424537) (lf 11275534473) (lf 11275534473)) (lf 12819226791) (lf 128107132035209) (lf 13134568226422138634276)) (node (node (lf 1269787) (lf 3424599) (lf 1269787) (lf 1269787)) (lf 104465954128022) (lf 53331750412361) (lf 8389533805)) (node (node (lf 106113677910169) (lf 92369177608216) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 123709622509721) (lf 111225344864161882050265136)) (node (node (lf 128104984289445) (lf 139651399532616) (lf 128104984289445) (lf 128104984289445)) (lf 5033730115) (lf 69825364451359) (lf 114852675792886373586534460))) (node (node (node (lf 1812127763) (lf 3424553) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 129207314800843) (lf 1044962122311188646)) (node (node (lf 2214830107) (lf 3375461) (lf 2214830107) (lf 2214830107)) (lf 12416524441) (lf 132506252353737) (lf 1135039063399415980)) (node (node (lf 11476983971) (lf 1376296) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401632412) (lf 122610379350227) (lf 1085497268139327664)) (node (node (lf 102816082665643) (lf 123159932829786) (lf 102816082665643) (lf 102816082665643)) (lf 1459208065542299714) (lf 140202699612319) (lf 140203773386943))) (node (node (node (lf 99516339658901) (lf 3522869) (lf 99516339658901) (lf 99516339658901)) (lf 1482931) (lf 14832738507) (lf 15638257865)) (node (node (lf 14832607389) (lf 3309935) (lf 14832607389) (lf 14832607389)) (lf 94905178124558541550600218) (lf 14698569923) (lf 61030076833839)) (node (node (lf 99517413499043) (lf 128654940913716) (lf 99517413499043) (lf 99517413499043)) (lf 12953575599) (lf 68725987057755) (lf 1859795)) (node (node (lf 4094042157) (lf 138554169589866) (lf 4094042157) (lf 4094042157)) (lf 12027736550504854511682) (lf 106390194929471083827036192) (lf 3162371))) (node (node (node (lf 1253401) (lf 3211591) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 7449731147) (lf 129207851638955)) (node (node (lf 10671579287) (lf 3187075) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 119311441649815) (lf 131407411994831)) (node (node (lf 15503532199) (lf 1572928) (lf 15503532199) (lf 15503532199)) (lf 96718788228421268288241696) (lf 1135030266232520860) (lf 15571026104)) (node (lf 1433647) (lf 44535120453701) (lf 843875) (lf 3326221)))) (node (node (node (node (lf 1417373) (lf 3195163) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 8560262142083443769480) (lf 61029808136231)) (node (node (lf 50031738707987) (lf 3359067) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 864779649745649816) (lf 109961363914776) (lf 864779649745649816) (lf 864779649745649816)) (lf 103916399665309) (lf 15101272217) (lf 132507192107241)) (node (node (lf 8560118009301034123428) (lf 1884262) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 123710025195727) (lf 16980345020))) (node (node (node (lf 14161191059) (lf 3244331) (lf 14161191059) (lf 14161191059)) (lf 106114751766697) (lf 1679437) (lf 7584161895)) (node (node (lf 6241394717) (lf 3539301) (lf 6241394717) (lf 6241394717)) (lf 12953526453) (lf 1080987069898670280) (lf 1957999)) (node (node (lf 8338730055520019054755) (lf 126455112319016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244527) (lf 121510733439131) (lf 958547)) (node (node (lf 129205167038635) (lf 138553095848026) (lf 129205167038635) (lf 129205167038635)) (lf 13691822274) (lf 8265145767599913156766) (lf 140203706269886))) (node (node (node (lf 1237015) (lf 3522875) (lf 1237015) (lf 1237015)) (lf 1532083) (lf 15906513101) (lf 16175145129)) (node (node (lf 4228128799) (lf 3457393) (lf 4228128799) (lf 4228128799)) (lf 105016045559963) (lf 52232641470487) (lf 69826438291503)) (node (node (lf 98967590576290) (lf 105565599039546) (lf 98967590576290) (lf 98967590576290)) (lf 140200686117023) (lf 68725987057741) (lf 1024117)) (node (node (lf 90673421238059478307651620) (lf 139654889193596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 118211393167559) (lf 123710025179297) (lf 3227907))) (node (node (node (lf 84628054252200188107210760) (lf 3408201) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 846777897163571348) (lf 14027448523) (lf 1062978719843958954)) (node (node (lf 14966579351) (lf 3416479) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 122609976533143) (lf 140203773452495)) (node (node (lf 15503581351) (lf 126456722931776) (lf 15503581351) (lf 15503581351)) (lf 106115691421881) (lf 53332690034775) (lf 8389615675)) (node (lf 7449485359) (lf 99135754527527676485861384) (lf 7181492323) (lf 3260687))))) (node (node (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (lf 11879702699) (lf 114912455614601) (lf 15504007331)) (node (node (lf 119307280507017) (lf 3244363) (lf 119307280507017) (lf 119307280507017)) (lf 12416606359) (lf 14966972619) (lf 62129722712141)) (node (node (lf 53328528793625) (lf 3359103) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977629) (lf 999917328870719638) (lf 9372026984762365821102)) (node (node (lf 89464347826474012186542088) (lf 1638472) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115288670369) (lf 69825498701911) (lf 8255266875))) (node (node (node (lf 148439304618014) (lf 3211553) (lf 148439304618014) (lf 148439304618014)) (lf 62125695672361) (lf 58829979607107) (lf 128108608643239)) (node (node (lf 102815008776339) (lf 3375457) (lf 102815008776339) (lf 102815008776339)) (lf 12953526453) (lf 114912858317001) (lf 132507057873101)) (node (node (lf 2885984291) (lf 128653061865496) (lf 2885984291) (lf 2885984291)) (lf 106115557138589) (lf 52233044189211) (lf 132507057856721)) (node (node (lf 1400875) (lf 119861129461846) (lf 1400875) (lf 1400875)) (lf 15235342531) (lf 123710025162911) (lf 69826438225983))) (node (node (node (lf 7748434236364146507923) (lf 3244337) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1080969475564880044) (lf 6241787981) (lf 57731273269289)) (node (node (lf 12684861595) (lf 3506535) (lf 12684861595) (lf 12684861595)) (lf 12953526425) (lf 5839151123) (lf 69826572574823)) (node (node (lf 29140078370853) (lf 102266661453876) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 999920078253867210) (lf 974899)) (node (node (lf 837765199746654370) (lf 138553498501216) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 53332690051161) (lf 70927023743073))) (node (node (node (lf 10268893331) (lf 3408193) (lf 10268893331) (lf 10268893331)) (lf 1482805) (lf 1695823) (lf 109412288176133265261609002)) (node (node (lf 6375596055) (lf 3391859) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 103367511432038939215052822) (lf 132507192090799)) (node (node (lf 56628003266595) (lf 123157785346106) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 123709890977949) (lf 7986798679)) (node (lf 11879686309) (lf 127008023109831) (lf 1013431976714764496) (lf 3547567)))) (node (node (node (node (lf 1122313) (lf 3227927) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 128107668906181) (lf 7315431461)) (node (node (lf 7969822186296669536392) (lf 3342675) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819259543) (lf 16040845519) (lf 7315742765)) (node (node (lf 53330676293657) (lf 3473791) (lf 53330676293657) (lf 53330676293657)) (lf 68723570810909) (lf 48934106505241) (lf 62129856946225)) (node (node (lf 128104447402149) (lf 128656283091016) (lf 128104447402149) (lf 128104447402149)) (lf 869299194036617376) (lf 69825364451415) (lf 114852675792889672658419772))) (node (node (node (lf 13825851550) (lf 3211559) (lf 13825851550) (lf 13825851550)) (lf 11216124826914795126824) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 837756402579759250) (lf 3490145) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953526441) (lf 132506252353743) (lf 139104396091597)) (node (node (lf 11208532131) (lf 102265856147496) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 104576584825608357357961290) (lf 8892402629997261095088)) (node (node (lf 10994520702001000833058) (lf 131955757547606) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 140202699612375) (lf 115457138711704186097745982))) (node (node (node (lf 1243008891927830546) (lf 3424565) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 3557187603) (lf 7315628109) (lf 62129453998121)) (node (node (lf 14832378013) (lf 3457387) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 14698602707) (lf 69826572574767)) (node (node (lf 10773132750418941878306) (lf 119858847760436) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115691405487) (lf 999919527894007962) (lf 811059)) (node (node (lf 3288703019) (lf 138553901154406) (lf 3288703019) (lf 3288703019)) (lf 56630687948871) (lf 106389051217826615441096736) (lf 70926889525313))) (node (node (node (lf 14429642899) (lf 3547567) (lf 14429642899) (lf 14429642899)) (lf 93091568007182266614972436) (lf 7449747535) (lf 130307900334251)) (node (node (lf 10805829783) (lf 3539315) (lf 10805829783) (lf 10805829783)) (lf 855786745484361882) (lf 119311441748119) (lf 140203907735759)) (node (node (lf 127004935774371) (lf 138550948364346) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 139103322218653) (lf 1769656)) (node (lf 15906218149) (lf 1035945575865450695) (lf 1013431976446263456) (lf 3244301)))) (node (node (node (node (lf 13423018121) (lf 3490073) (lf 13423018121) (lf 13423018121)) (lf 16040452263) (lf 8560262142083443769540) (lf 13134604255219157598244)) (node (node (lf 50029725442067) (lf 3473751) (lf 50029725442067) (lf 50029725442067)) (lf 101167016493206) (lf 62128917192783) (lf 7584194637)) (node (node (lf 123705863954585) (lf 98966247473176) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 14564384969) (lf 111225898279995991998988336)) (node (node (lf 101716168319113) (lf 1753174) (lf 101716168319113) (lf 101716168319113)) (lf 5570601027) (lf 69825364418639) (lf 139104127525053))) (node (node (node (lf 10134659219) (lf 3457321) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 1946378261) (lf 3391845) (lf 1946378261) (lf 1946378261)) (lf 1515689) (lf 1008921229322191048) (lf 1080994218401956012)) (node (node (lf 12013854883) (lf 117659019165736) (lf 12013854883) (lf 12013854883)) (lf 9298010295745849426076) (lf 122610379350219) (lf 974965)) (node (node (lf 129204361732267) (lf 126458467762266) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342723) (lf 140202699579599) (lf 17114710238))) (node (node (node (lf 85772108734610) (lf 3359035) (lf 85772108734610) (lf 85772108734610)) (lf 12550840499) (lf 15906480331) (lf 15638257833)) (node (node (lf 1302559) (lf 3375473) (lf 1302559) (lf 1302559)) (lf 94905178115550791936065562) (lf 14698569875) (lf 69826438324303)) (node (node (lf 99517413531813) (lf 131953475846196) (lf 99517413531813) (lf 99517413531813)) (lf 12953575583) (lf 53332555816989) (lf 1859763)) (node (node (lf 7315267629) (lf 139653681234026) (lf 7315267629) (lf 7315267629)) (lf 113812943986883) (lf 106390194929469984315408416) (lf 3187075))) (node (node (node (lf 18143619768341) (lf 3227975) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447573) (lf 6375989319) (lf 1071986469458690250)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (lf 35738222026781) (lf 122609976631495) (lf 131407411994799)) (node (node (lf 11745419427) (lf 117660629778496) (lf 11745419427) (lf 11745419427)) (lf 96718788228421268288176160) (lf 1135028616763637916) (lf 8523849851)) (node (lf 3288719403) (lf 48933703852103) (lf 876643) (lf 3162383)))) (node (node (node (node (lf 1679517) (lf 3244315) (lf 1679517) (lf 1679517)) (lf 35737416622121) (lf 8560262142083443753096) (lf 108203214782563847118798918)) (node (node (lf 10404224882845128286226) (lf 3391835) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542185) (lf 62128917192777) (lf 8389501005)) (node (node (lf 1008894837821505688) (lf 1245208) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100906021045) (lf 14564270233) (lf 132507192107217)) (node (node (lf 8560081976655523119240) (lf 1917034) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161584323) (lf 140202833862875) (lf 139104060407996))) (node (node (node (lf 10403111059) (lf 3309867) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 5436448843) (lf 7047274569)) (node (node (lf 6241361941) (lf 3359079) (lf 6241361941) (lf 6241361941)) (lf 101716973658265) (lf 1080987069898653896) (lf 62129856929895)) (node (node (lf 1351717) (lf 128654135607336) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 121510733373595) (lf 958515)) (node (node (lf 102816082649251) (lf 139652607492186) (lf 102816082649251) (lf 102816082649251)) (lf 13691846853) (lf 9371954918371161194654) (lf 140203706269886))) (node (node (node (lf 47830433718291) (lf 3277117) (lf 47830433718291) (lf 47830433718291)) (lf 1466531) (lf 14832738501) (lf 15638012073)) (node (node (lf 6375612447) (lf 3482023) (lf 6375612447) (lf 6375612447)) (lf 103916399648923) (lf 52232641372183) (lf 110620845065368920025317422)) (node (node (lf 98967590600869) (lf 109963645616186) (lf 98967590600869) (lf 98967590600869)) (lf 12819325103) (lf 68725987057693) (lf 8389566517)) (node (lf 11879686315) (lf 127007486189767) (lf 123710025113761) (lf 3326211))) (node (node (node (lf 84628054252200188107194376) (lf 3424585) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 828761849185206420) (lf 14027448519) (lf 1071985919098699946)) (node (node (lf 14966841503) (lf 3441021) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 999917878962176198) (lf 140203773452463)) (node (node (lf 1035923583082487970) (lf 128655746220096) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115691389105) (lf 53332690034767) (lf 8523833451)) (node (lf 7449468971) (lf 119310502125765) (lf 6913024067) (lf 3293455))))) (node (node (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 128107668906183) (lf 15772442819)) (node (node (lf 119307817394325) (lf 3178833) (lf 119307817394325) (lf 119307817394325)) (lf 12819308711) (lf 16040714443) (lf 62129722712109)) (node (node (lf 53330676293663) (lf 3383707) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311925) (lf 1777753) (lf 9372026984762097385646)) (node (node (lf 89464347826477860678582280) (lf 117661166649416) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 869299194305118384) (lf 69825498701903) (lf 8255135803))) (node (node (node (lf 1433759) (lf 3277089) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 12175256455500821782594) (lf 131407277777063)) (node (node (lf 120407194820755) (lf 3408225) (lf 120407194820755) (lf 120407194820755)) (lf 12416622761) (lf 123709085573325) (lf 132507057873069)) (node (node (lf 3422871587) (lf 138548666662936) (lf 3422871587) (lf 3422871587)) (lf 139101174472885) (lf 51133398278171) (lf 132507057856689)) (node (node (lf 58827831877675) (lf 123159664394326) (lf 58827831877675) (lf 58827831877675)) (lf 14161633475) (lf 140202833862863) (lf 115457138711704186634747998))) (node (node (node (lf 1220629) (lf 3309873) (lf 1220629) (lf 1220629)) (lf 1080969475564863656) (lf 7315529805) (lf 7584161865)) (node (node (lf 14832345243) (lf 3359083) (lf 14832345243) (lf 14832345243)) (lf 12416524441) (lf 6107586627) (lf 62129856897103)) (node (node (lf 3020234789) (lf 105565196386356) (lf 3020234789) (lf 3020234789)) (lf 69823216705567) (lf 999920078253867162) (lf 1007715)) (node (node (lf 1053937981860438178) (lf 139653010145376) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 53332690051153) (lf 70927023743041))) (node (node (node (lf 10671562903) (lf 3440961) (lf 10671562903) (lf 10671562903)) (lf 93089501971846011145191444) (lf 5436465227) (lf 109412288167125515646877738)) (node (node (lf 6375858207) (lf 3424627) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 103367511432038389123694614) (lf 140203907735783)) (node (node (lf 1324083581899038754) (lf 126456320278586) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 17114325167) (lf 139103053766861) (lf 15638143161)) (node (lf 12685025453) (lf 963883583378350274) (lf 8302034753247350751392) (lf 3383707)))) (node (node (node (node (lf 40134926082057) (lf 3277079) (lf 40134926082057) (lf 40134926082057)) (lf 12819226795) (lf 128106595131529) (lf 13134604257418583752772)) (node (node (lf 7969822190145161576584) (lf 3359063) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819161239) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 10625612834976808796184) (lf 3506559) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 95507501207548606221221916) (lf 53332287234073) (lf 111225898279995991999184976)) (node (node (lf 128104984289447) (lf 131954818023496) (lf 128104984289447) (lf 128104984289447)) (lf 869298094524989600) (lf 52232909938719) (lf 114852675792889672658288700))) (node (node (node (lf 1543675923) (lf 3227943) (lf 1543675923) (lf 1543675923)) (lf 11216124835161333678124) (lf 129207314784459) (lf 1071984270166999238)) (node (node (lf 981871590655615122) (lf 3514795) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526425) (lf 123709085556937) (lf 139104396091565)) (node (node (lf 11476967587) (lf 105564391079976) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 104576584825608357357961242) (lf 1085498367919390896)) (node (node (lf 10994736874783114616866) (lf 138552827412566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4899512387) (lf 122610245099679) (lf 115457138711701987074490430))) (node (node (node (lf 99516071190675) (lf 3473717) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 14027432139) (lf 16175145191)) (node (node (lf 12684861589) (lf 3342701) (lf 12684861589) (lf 12684861589)) (lf 94905178124558541550665770) (lf 14430134467) (lf 69826438324327)) (node (node (lf 95119098552483) (lf 123157382692916) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405471) (lf 1810525) (lf 679987)) (node (node (lf 3020251173) (lf 139653412798566) (lf 3020251173) (lf 3020251173)) (lf 12027664488512367419458) (lf 106390194929471084095537184) (lf 70926889394241))) (node (node (node (lf 14429708439) (lf 3178821) (lf 14429708439) (lf 14429708439)) (lf 93091568025196665124454420) (lf 5302214727) (lf 130307900137643)) (node (node (lf 12819112095) (lf 3252619) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 122610110881991) (lf 140203907735727)) (node (node (lf 11745435815) (lf 139650460008506) (lf 11745435815) (lf 11745435815)) (lf 35738356228129) (lf 1135030266232520908) (lf 15571026104)) (node (lf 15906349229) (lf 1035945575865442498) (lf 1013430876934635680) (lf 3260685)))) (node (node (node (node (lf 13423149193) (lf 3522841) (lf 13423149193) (lf 13423149193)) (lf 16040583343) (lf 7969930299079227113608) (lf 13134604257418583506980)) (node (node (lf 50031738724379) (lf 3490135) (lf 50031738724379) (lf 50031738724379)) (lf 104465954029718) (lf 53331750395977) (lf 7584194605)) (node (node (lf 106113677893785) (lf 102264782405656) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472891) (lf 14564384921) (lf 111225898279995991730552880)) (node (node (lf 128105521160357) (lf 1785946) (lf 128105521160357) (lf 128105521160357)) (lf 5570617411) (lf 69825364418591) (lf 16980476124))) (node (node (node (lf 10403094675) (lf 3162411) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 981897982156300482) (lf 1071983720075411622)) (node (node (lf 6241361947) (lf 3424613) (lf 6241361947) (lf 6241361947)) (lf 1515673) (lf 1080978823360118984) (lf 1135037413930401964)) (node (node (lf 15235080355) (lf 119858042454056) (lf 15235080355) (lf 15235080355)) (lf 9298023808193998979228) (lf 122610379350171) (lf 1007733)) (node (node (lf 102815948431523) (lf 128657491050586) (lf 102815948431523) (lf 102815948431523)) (lf 112163609419970) (lf 140202699579551) (lf 17114710206))) (node (node (node (lf 98966516703378) (lf 3391803) (lf 98966516703378) (lf 98966516703378)) (lf 12148170915) (lf 14027432133) (lf 128108608430249)) (node (node (lf 2214846491) (lf 3408241) (lf 2214846491) (lf 2214846491)) (lf 94905178124557991190806554) (lf 981902380672499858) (lf 69826438324271)) (node (node (lf 94569275629730) (lf 138550545711156) (lf 94569275629730) (lf 94569275629730)) (lf 17114341567) (lf 68725718605901) (lf 1728691)) (node (node (lf 4094009381) (lf 138554572243056) (lf 4094009381) (lf 4094009381)) (lf 118210990497987) (lf 123710025212121) (lf 3195139))) (node (node (node (lf 84628054252200188107210772) (lf 3342663) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103915996881045) (lf 7449731143) (lf 1071986469458690218)) (node (node (lf 14966579355) (lf 3375485) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 122609976631447) (lf 140203773485263)) (node (node (lf 127005338427555) (lf 119859653066816) (lf 127005338427555) (lf 127005338427555)) (lf 96718788228421268019740704) (lf 1135030266232406172) (lf 8389615723)) (node (lf 3288719399) (lf 99135754527523827993837576) (lf 811075) (lf 3211535)))) (node (node (node (node (lf 1679533) (lf 3277083) (lf 1679533) (lf 1679533)) (lf 62125695688745) (lf 1663051) (lf 108203214782563847118798886)) (node (node (lf 10404368998033204142098) (lf 3440987) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542169) (lf 12396644407632502292552) (lf 8389500973)) (node (node (lf 1008911880453079196) (lf 117657945423896) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139100906021037) (lf 1008925627905540248) (lf 132507192107185)) (node (node (lf 8560118005452542083208) (lf 1966192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235326147) (lf 123710025195679) (lf 139104060407996))) (node (node (node (lf 14161207443) (lf 3457325) (lf 14161207443) (lf 14161207443)) (lf 132504104607913) (lf 5167996997) (lf 7047274537)) (node (node (lf 6241624093) (lf 3408231) (lf 6241624093) (lf 6241624093)) (lf 12416622761) (lf 1728595) (lf 69826572574827)) (node (node (lf 29139809902627) (lf 131952670539816) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956091) (lf 122610245066907) (lf 1007735)) (node (node (lf 129204361715875) (lf 126458870415456) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 9371954918371161129118) (lf 70927023841393))) (node (node (node (lf 47830836387863) (lf 3277119) (lf 47830836387863) (lf 47830836387863)) (lf 1466515) (lf 15906480325) (lf 1080992019110232232)) (node (node (lf 2080595991) (lf 3506545) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 103367511432038939215151174) (lf 132507192090855)) (node (node (lf 1368103) (lf 1523770) (lf 1368103) (lf 1368103)) (lf 12819325087) (lf 12839366271999406604316) (lf 958517)) (node (lf 11611234469) (lf 118211393151171) (lf 123709890961617) (lf 3350935))) (node (node (node (lf 88520954929301) (lf 3457353) (lf 88520954929301) (lf 88520954929301)) (lf 846776247694688404) (lf 14966989007) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 3473789) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 999917878962176150) (lf 9372026984762366017742)) (node (node (lf 1384489) (lf 131954281152576) (lf 1384489) (lf 1384489)) (lf 106115691389089) (lf 69825498701915) (lf 8523833435)) (node (lf 4228243495) (lf 128106595147973) (lf 6913024035) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p1831831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ec3074b938de21ed226ec4dd07f12e4612d8758971f1d6c3e586470f161f8430848b791e222da5c6ca170eb1204e478881297132e244864b8b8eea1a4c5588b5b0f1521f6478887c9713230c30e4b878efa1ea2339c67305d92e1602080ac9707094c3ac4b81807a0b9a5bfc6e70f692df626f861d16f7230c44a486996e221a25bcc63b0ec22ac459b87aa9673142459c4b77966e1e9a5bac3070eba1e3a5b9cb5916552dc646e88da96df0cfc3d44b6d8d022d925b5c6c507922da656687a696cf001400484d696cb17d430847f98ff20092456c8af11592d8e3bb86830f1521ae00380ab10d528ce519866496c30ac41c64b5f8ef60bf43c748358ef620d25aec88f11492d6e52288f696b31c3c482c90516af241c46a4b5584aa0b9a5a9cad70f1d2d4656b87a6969f173c3c78b4d94e2229a5a5c2b7011d2d2635e8b478bf618725a2cb350eb12d0e3af814914812d0628b8adc96571df4595418183021c4259fc67f0c1d21d643a8024967b14543b74b3b821a173a59cc49d0b952cde48588c191e2230259ac005000e182a599c89111f623920c3c229030d2cc61148710965f1f2c3c54b2d856a2bf2595c6bf0f4d2ca626a80ac958b17d434086bf0f8a2b143084b27856a0a52592c2bf0ed52c8e0bc8636964305e43194b1f8ac61e6a435c4390a991f963f2886a963b1b3c30e4b1b8b0a1e9a58cc49d0f961c623f0c7e1116d2c5e155825304f12c5624e870e96271f4424e871896231b3c30f4b0f8762183a586c3af07820fda585c6890f192c26327876a905b000c41687d791ea1f5a500ca01004929de025826a8fd31fa400c47d5875a10623e9c7d50fa5234e1e484de8ffb133453b46dd804a1b743fe88a311a52c1e0d381ab0a5e14b4582c0970136109421089f6960729743084b018f8e0cfc3d6488191e6220257fc39b08a20eea57ec1730341298e1958a6295f71bac0bb863095f31ed43dc835b147d262623080210ada1ada4c3caf9131214444c34af98a2a14644d34af788ba0eea576caed0c8e19244984af58dd61cc2579caef0d5e1ab4509802115e30cac3cd4aef8f2e1e641948a1295db263c325893e95d72ba44c5864b12752ba631e863f1261284e2b48a1289571bb4255873095cf0d5c3dc4ae5864e09ea568c3dd0c5d212e568884a946f1bac51b4ae382d60a5243fc8dd10fd2b860bc829495bf07ac0104add85821db256dc2c10ed51f9e45986c50fce24143d84ad982be0a5256bca5b11ed2b5637087b495a71f9c4828aa895a323ec4184acf8b0a2aa4566ca4d09bd224e4788892911f241c4474acb8452062242fca4511650d2601283490ff6234442f44a7894e118a564c32f065a2b22549c3c90c3911ae2358a9295931ab401047ff84aa0c4413c47df804a1f7c3ff4ac785fa0b42562cabb0f4d21e645e890710f12a362668a8c95871d8436c87a695830aac3b74abf81560bb255ec3270f3520ce47888329577296c4594ab981fa084c1b54ab795661e3a545c6ad15152ad61ab8a6a95671f844264ab18d8a2abe2f9861c8c2f17cc31046138c261ce430b4a7d869629f2556c1730c612aae12d836105cd2aa62c287630f552a9e2da8aa58df61ed2551c7a71543296c4524a9f951e204254ec21300592a6e327876895330aac3b64a97951e219254ac15f14912a4e23687a695230aec3b64a8f91f6212a546c59909fd22d647d88b495171abc0104815915e2052544c6590ed120664798818950f197452f44798f5611e43d44a85804a027c3fb881b91ea206a541c25b062e0b9a540c4df08ee1e9a53fc327054a0e2253ec25b052529ee12982ab052520d617b878e8fc71f8c41a4a798ea2212448388e294ef16ac219854c94eb1954161876a94e71b9c3db4a7191f623e2537c5110ed129b652d884894d7094c152829294d310d42a648538fca214a533c2c3047e0682532c6ef0059298e194802094c3094c153829494bf0afc3b74a5d9172213a52dc907120929662d68504905f23bc417427185621daa133c2670e7a09c252bc2cf10ab1f9c42a4a5585621db2529c3cd09be11e430e4a5189be293e3d88a4d912623c44854a4b85761daa43ac7f911de21d22c5c7650982162c1e684de9493094c1558294948f092417e8268948b241c45e4a4388ba0082520c5f30c2128a628d876c83eb114c51441ad83ea06b251fc48b146128f60e1867c947717d43408664947305b432a8632946f1ba40164a358bea1a243314a3391ee231e48388c69463085c0164a2f8eba0c1c3e1878c945b11540f18020945706f41764a2988aa1e5a513c75705ba151a512c0a90059288e0d982e894430d941b1802c943f1bb43da48c391ba230a4f3c9e700052876055854691731f8c45c4a1b8c021d6250cc54b142f135450ac4d30015284e2b3802094230c844fa4a0f86420c7c0104a0d84c2282e131800a941319dc33e81ef08aa0082503c0a313e92816217802094071bdc0164a018fee27fe00c87d98fb21faa4fec6bd0c3d1f4e3e9800293f7181c21a867a93f3182400549f7800600643e988f30fd127d635586a9004127ce12a831105cd277e3aa89de93e31a4c4f7c3070f1927b63b2861c93d70f544f4c4310755279e01287d711ea1fda4f2c7f700491f863f088fc93c7133c268800a93c301a428049df82e618ca4eec15104f9) (q (ReplayFast.packedGroup 6 0x26cc2c689a6934b15fc2c289a49907271c4d8857b137906d60da8678990311fc244841a8d67070c3594495893612545004c7f81e2047263ec211042a04ea63dc1770c6d31e6622867498ef00ac242867d11ce0712328c6510c5d31d63bd877712d131ce2448485075531c608685d0962317ec3b08b1098d731ac34489d498df1af43314c6d81ee02b2635cba513a930865d386890c1d2e962fa860e97371a4c34489d09717009c2e045bd8c12095c3ac45b98b7a00a42dc4b0b8ef61dd44b74ab181f601c2541c6030c5d294e13d828104ae055a4f8c06d0525241e0ee867691f70bf43bd869311e22acc3c648f5803a02b2479c67511ce1ae2478c149147123be13e827b03d6055a476c6530edd23ae124829d029209a2474c4350755239e33a81e30cf9239608682a306f1238e0a38a4091bb1efc5c548d18c7e294a457c7cd13e122763e08b9a913718ec55848978eee2c2a430c34b15050066430801880072184001402591a200923eec8d10fb91f6e47787da901b23bc406480591de2012441c8f5110520e647a8838900723d4401483791e620da404c8f3101120864788820911b23ec472412b91f604aa436c8fb1139215e47d88568ff7241c3fd485b920e226a0edc86d03b52106436885a902f21b440b483f915e225a3f7c8dd0fdd1d464768750905323ac3a8482191ce1d423fdc8e30ea11fce47487508997223426541db9082076a3f7c83f03b504ae414812a81d3208407440258ff6009200cc7f300311fb63f680188fbb1fbc00c40038fba000a3edc7db000528f63048a3c960f1e145834b8b8c762e2a562c77d15892d663b18b58971f1a4c5c74a538ebe2e9242fc5f310bd010e3b28a5280830104021486b89aa21aa4f8c75b13e1228e3ae88a2861b1d741864be18f962f825cdc76317352ac63b08ab096031e045804b0b8eb62c2a55ac63b15692fde12e8bf697bb0b1c6104b5f855e2f725a1c75d16bd2bee31f8b42948f181457d4a398eba291a51ac605147128be3ba8a2e839b1ddc51a41ad839a06b25d1c451174531a612d8bfc98cf043414f837298cb034c2bb8c63803e0cda630c3e50c6d317e48287a898bb123423f873098b71cac2408732831f0d2c0c74c5987e61c3a62bc4330c021bcc33a4c55942e1512629c7c11331233646e88cc98a303342b84c4f8cde152a626c269109b23c442648c98b1a265a3fbc8fb11911fae060838886171dd418686d5004a1fdc47a87eb06161a4434780189897031c1734c4981ee0b9a623c04900ed311635286a70041310e0dd82e48feb1fd40124c4183c6071a61fc5a30f712d1e1e48b46861b1574186878e86171e343c5830d0616156c00c48a380960c3413547f18032228c3f84c3d8b1a130426f4c3b8eae0b9a052c0a5001530e6341878c986f154c4cb45e38bc61cca61ac72b08b61cc25acc7bf093a2d645cd4c338436068a46dc8db11ba22aa618ca71112130be28b876c985b2cac56b8b6298571dd43c647d78fae000a3ecc0190fb2210a614c3170f31309e32e876a984b1a044ce4135826a04cc1724c23920a1c42610c0110a3a023a60fc779183b154c3c54c1b8a9e173a60cc6c51335305e28e876e982b1b3c3d34c1383860b92608c68313392e061318b80981f086c0af8198980b13343ac48f981d6030408e418f855a096c14881731336303c0c786390ee218f431d8985133e146428e823f1815063e156818f133e1ffe32d876a831f096c1568a7d0522057c0b9899b02de30144d18ab5117e23ec47c876b055a29f412d829102de30144d1818d031e1ffc1c3894905de0c5c3af89a10eea1efc349878c981f0ab453e80ed04b60ab4148838d031e1daa606c45d07792d5e38788bd96ae22f2605c38d070e032c08e4c098cba2cf2603c65d0edd30163db87b9091a03ec0164c038982265a600c7110f1a2d1653888d68d670bb417280c514111ac6358801f0d65010e0218b4497ff1ddc51d4ab58be61d84362861e8fff0aac1298279064e26843ad87ff12be1dec177876b0eda29d45ec86391336267c2f9869317fe292455a815f13461efc3b086c50f1a2d6c30f4bff84fa00d40408bde97fb05cc1484bfb8c922cc25fcc9cf0ec626a25fbc17905312fd600e801b0d692fce2a281ef018a07d401040b991fa22a42ae878f0172173a5f8c5970f552c863028b2097df2e243d44bed86be28fa5f5c56b0ada00825f4c5830ba611a426f4be7803a007c1984be5856e1db25f1c0fd06d52f8624e86bd0c821a0c3874bdf84fa09e4067805497bb0d54033829297b71f3c5ba4bd98cb62c925ebc36717ad2396472875097af2f245e04bd58f721ed43778bc097a72f243738b7f1536193c3db85b709de2a7431a4bd18dde2f3e1b187b6979b196c5e5c2b50ed52f262da8a1e978f1dac1438634978b2efc5dd8bc38f72287c5e0c36900592efe3778bbd86ce1eda5ddc5b70b6a00b25dcc51515112ede2db802c976b1ee41ad802c97670d9c0164bb1805a28842db87b8974b05245d28b42975f03e42824bad805a16dc5d5c3690f712ea62a38549074e10e25d3c5f30bea27223fac8f30fe92e9652e826897470e6c21c485f8c3a217c3074b338ea22ccc26f4ba1804a01843fd88d1101d2e7e124826896fb1d945be4b9d8eee1a243c54b9b8eea2c6a5ccc7750f152e5e1148718972b) (ReplayFast.packedGroup 6 0x3354235855b1106174a40fc84d11e10b56290885911fa242c41e8851102a208c5a1855b05fa1e34186852105aa203e3d382fd0f1a19fc19f8345068e0c2c40785c992e6267415885c8901f0d141a38ced13c9172635d846515861b2c4cd899f0c02193c31787290cea1dc4227840309690b561a283470492161c2c285c9004a279440f880f13fe074416a809f19c6311a411c8fd1686156c17e878d061a208a676cb430ab60bf43c6830d0d3e27fa411c33f0a4225cc48e8823185e2652675c91d159a265241ec8fd121621645a1855b061a0d141a3824905fa2e7c17c8ce7027e27fc3f882d513ca20f42c381af06161e9a411c58510b20cfc1a283470492208c67289ff05f2074442482d5111e027c674c4c500661382673c24905f209ac3ee8031103e027a672c90b1152209467289e49047242c454881f10320094411858719cb11ac08785d294af0be40e88a5710912b36266851719852a0646187f288db165454041018b2a2b3456140b18b9e1e9c2e5810108da0e241c687f503ce208c19a80b1021d33562c38cd4859b2524166899899c700cc0314ce18266071266fc3530059337628b8be499b7097412f800a99b30f940164cd785a2024c2a3418383f608040c14cd588d6172a669c51511093346362897a999b17d44d54af18ad22bc2617c2c5185d0be617c8145173d331e28e888499330bc40838372859b0b343c089a296cb206c41c81af05aa00c404f43fb801e0fea24dc69509361c3a536c1490c250b361668a6d134102ce48887e51212215c485884d04920cfc17880b294db268c4998a6d0b0a26546668b64950b07f45424b6594da15e42c28995099a2fcc50985690ace2d9443388d91216326433f81ef13ea2a2c0f4899d133e1afc3d48bfb067225cc158838699331e641778a6303ce25cc19f837118ce1ea4114891d0d76267c28b8bb90e5e326427e4bf38f361e5c5f9854696cb052445b884d173e23ac17789730f321e6c579867f0ad2267c4fa8649158b2d944ce4a6d829229b44b98af3133e1924562899d085332242b38569085132564fa879898a312145d142cd92920b344cc470d8dbe18ba1e8c84112210b364d183d1059a24ca24bc74b0c210b364d08c51092e33444cb8c510f4e1eac19f897304e20ac431c876d0a0e145c28a891d130a0a840078cc7133a32242a787ab067e0ce43d38149059a1d2c38688a90b9e04041c6838904360bbc0c4884b173d1c360a488b710661854308818907621c3464a4cc78cc21b3c6638cae892f125c668c57f132d332e150891c892f29b46658497199b0a6c150876d0a2e247224bc149121621345cf82ef092e333431c864b0ed214544c24497921621345cf82f905f60924136890f115a17e42fb8cd10a0e145c28a8973133a24744c28c890092153c3ed85cb092e1fb2668c5f3121e22b43b68973133a266c1628c891536221448e854f133e2614667c49d0a1e172a666c90b116e184433f8798999729b40a4890b116e17d466585170a2a24744c2864b001e2b14308868b054232564268833173e0bec17c8c94999729b4664ca5512e5331e327899a811701a404548cf89921f6a350c6a10032233a095c1ab0255331624e86bf0e1d330e03484fe9983058c0b089e6997f12443994cbd89221cba2a8c5511977125c2e54cb984520dc265bc069052532d611488e49967274424e898c996322b42e54caf933a2cac4cf4cad81a615c2655c2b70a3d32a64cc85091309329e52687a6994b1b144cf4ca39552319c650c7e5122120761e48b7c900b08a414e83708ee70b143b940b384d60b446338373016600c406b809f009a201440e4c9f8bf61b3c44689090f4d327624583e6993705e40054c9988fa12d21e8c5b905920f4210fc21f0e2d325e1a38345140132560c2818903ee1f6411747ef8eda0ac415b89188447051c1798223034e1fba649c05b0525026e04d89f6992320143f648858ca61da2214c9f514c61e621e8c42906720f444af88850f0e265a442c933132e26544a484c104921ed444287fb109223ac1ab8972910b17cc2fa899b0de226721e8c3d112bd11be124888c87a3269462889a3126626644cb8995129226843d5814914da1304124890b121225cc45b8893104221b42f985f70bf217d44ce8c890a9e14bc296809b0fb622141e8846f09bd10a63dc8428991f216c4638b070cc910a64af8429191b268c3b189948fdf1a343f74c8b856e1daa214cc5108522522628c7810f0e26f2214c249134a268c4998999132a2684536814912e610a4237c5070a162474220c2c50ed910a64cb84c118a222d4436888d0be617dc2fc85f5133a32242a7852f0a5a026404d87d70fb622141e884df107e243c3d587a7068a11cc4f243d188de0f44214864b076211043094c898f2e1e6c19589f498a3265c260889109be13841df805b18a1203640687f8990f09740be4c85911a2422628c2b105261d543ab825d04be002c6418a630f3631441c44c8383ea0eac22f845d0f2d220e08787dd104d0f4623783d1000621da21dc999132e15ec4ca42cd8f5610ec45488a7109a21b41668b9e88771eac1a283470492172c2e7846b020227941c4888305de298c5cf843b1092216c3fd852d0bee17d42144a6d867e23ac53687aa859b0b3429748eb85e223aa4d9c7810efe258a4d2cc83134a))) (q (q (ReplayFast.packedGroup 6 0x138a34cc173056a067a2c8c049049a09aa292c307053e213445b875b04ce09a402580490e9a092c30886150d3a1a7c1d789f6868b17ec4fe41fd823202420e7c591158506be36f8630825319fc3518ac4824b08f43974111804a24ca071c125039e06ba05bc3c516d100960fe80610222267c01282fd0f0209242e180b712120d1423c81490c921a4c3c688fd11ee22dc42688550c2209bc16782d1025217dc071803113cd02de17e8781049229c442b8b430f1a33ac29282d10d3202ce05b830c804b267c08885c3102e146c28885191996141c19f8781123a26544c2858d0c9a003c05988fd11fe23dc409884d10fa2dc452d8024902f0cfc66441118222146c4cf8ccb11f51fbe03d8817113104464cf88fb02220a843f745258b26164417e878104922d0c67585250aae156416889ff108227944888344995f1a4c387408b8232022a5b2c8411205022e157808a83fb24cc3c0824900c232bc6838b6513ae260419f82f1053a07f25b2c5790592267c67b85110a3233e45b2899499f3158c3cb879b17ce07bc19880c5019615242f5847b096d33de4cf8d0119ee2a3c4328973067e33e25b2c7810492165c2ca858d12ee0cfc178829d19f2219c4328863109a215c52d8b9f04d60be416883450f5204fc05a8b649a1b032c685c1ef0661341e68389a0876f0ffc1cc83b69a0f267c52a851915da295428d8ccb1a0e342c42788b916d9342e685890b116e2db2685c6bf0f021ea40a48b6d173e22cc16588c7147534263248b6c9a0f209c4ce4d0585de2e7a680c29b0ed932be6578d009a0732542b6879a9a03267c4b98111853a0442657c061133e268467e8aed104e32bc48588b7133a2db60a48b6c99ff14444ca4cfd8a32295267dc7a716561b144e44827991215b441341fd83fa33e25f4c8b90fe50d163c083450d9a1ea2413cc89192a0ca45f547a5831206140fb822e89bb17ec446444b8d02183a088c781067e33e465087aa804b0bec00782f90f02165c2ca844b0f521b3401289e5104e2fa4088849909ba01ea225c7a5192e1264387844b07f507f6433886510c6213442b8a5b05f22e7c16881fd059d33e61788cb899ef23ac4b94cf58a120f24679c61d0e96137a678c64f0edd0b3615182cc99df33ac67687e90ab61a643c54ced8aba0c043c7480f805a002c12e880e99d70bfc34d878c83032ad4349818114810dde151810d06ed17fe2ff81610c3d2d365a685d499d31f944584cbb878232ea05ec10b017a173a2e4c84d04d507f623c87a9027e038c0fe89e50d7e1722673c49d126133965598b4299c733ac4cb4cd5956609aa5c4c6d9078e2e245614cbb8986137a652c6390edd32465a18b4d0b952d9635f8b6513c921ce43983ce91db14744764b4b80d2145c5a54c47867e25ca5f4c2a105f60be44ff4a9f867e20161788804950b0cfc3d54a7798da152a40fc81f0a89295e2f8861e806700cc168492189aa097c3ac48258aaa2092451c33f11430bc463348838a12127459c80bb0ba5216624c86850e1d212e12e883d8c121d62412c0970a5d208e07b8044903f03dc2a5480f82ea0a42405c85710c9202624a85d2900311344ff45c9907206ba17dc24905f629da030c0611291074617f878d03a20b3a10fc6cd043d160e24983c507f1157e34f88e2859b0cfc058410f8f560d141a3878f0f16172c66a82ff088e2802058c2f7021a0dca030c9a31266157c03082cd054202c44cc82c91616171449085c9186e160a058c9990abe0a8414e829b00c20b341a2834706720b245858789186e2d0c47b890114b622b44cb857f12e6043c05845c999ba26922afc933133201842af82cc8b8b154c2bf858396862b5c3d5455f932e154c5a1881f11f911de652899a80c301844d1403381be00cc04f439781ce160c4f2406180c22662059c24905fa2d0c3c6844d01660c3405d80bd11462a7c03e430d8abe1f7445040b3828a0be40ea884b03110186166806112660b24585852104920bf4059829d054225cc48e8c2f132a1614554890b121221344498a7110ae2d0c186878d05a2156c34f87e90fba1fb440c8807021e0e5a234c659133d0e5e674804d013e09bc06f813f09ca13841cb87da8167148412484690a0e02cc55487ab08ee17242e240b381663322234c521049211a42e485c50f56207c48545c9861a2acc45145c58b0e162412482fd0b8a23f447b884d10aa296c13582d1059e1ea40248a848b8b161c2c4824905fa2d0c3c6855b0b8a27fc4f285c90f52242c484884d10ae339c16845c984920bf40fe82cf103e21622e2c24914ad11a612482fd08ee1614554890b121221344498a7105f209ac5a1830d08d2156c648804c88ef24742908ceb132a15e461787ab016625ca030c06112650c2e48088ad0b9d0b562ad8cba80c30b241668b0b05aa0a8414d833f12e62474617899500c2043e28387ee80c3161419f8973068a0d1c19c824905fa1e24164810f11fa23dc480884d1126296c45687a70162156c2ae830b028a09bc234804d100220243fa806108ee1392234c02f098a1382185c9ff10462792087c585067e0d141a382fd16860c343c6855b0cfe1a7c4ff880b104a33944f2810f11260c2c48788ad0ba62fa423484c500c21392185c30b0f4d0b5616a881f11fa242c5a185c5101d0c2e18585c885ab207c16a48238b0e) (ReplayFast.packedGroup 6 0x20cc03d8ad90309380e13087589c0315fc2a985ca9bff09a4133824d009937f600782a3031137ee2c28b2a9bf3096c1b082909bef094c03482a9052937d61298bdf1b7e00146d04cc58c9a33126f9c7c1173137c63ae82fd0f1937be09781569bdb0c743cf4deb838619da52cc4cd14b137a60b582909bcf0d443db4de5800a04b45ef45f98bf2048c308482d905a059a6f1cb370f5d37865a987a88c1b192c00782a3021a08a424e85d3115222ac419887d16e206241fd860d1625377e2f9861e9bbb057409d41d384a6074a6edc4cd172137663ad86890bea225c30882ef027a09e26ebc12d02ad375634b87e898bf1afc62f8bfa9ba70e841f44dd18d461e5a6e7c4c10b1a234a6e6c2b70edd35de1108d76990f0a4c64382969b97016c53d488f89a61d622cbc05f0b2e1382236c88f14b611b250ec4d5143937263268acb801e0a8c5654dc78ef60bdc3c64dc5827a29026e1c4350a890de611483789b8319042fd8d909b7f09f401a8bde9b7b04142e74dbb874a0fa26dcc0ab05d536de34486109b6b1a4c6d5cdab0c1d36ce28e80589b630e7c1dd4daf8156152a6d6cb370f5136ae45c88ff0f1532162608c851a8136a63a487a687df106c1f7841c9b4f0d2c6d380c313e5369e152827a9607192c0a48b0311d5369618e825505c9368e34086629b430a546988292970f1d845c34d9f800e0152405c80b059d36760e1867a9b3709f413c80cf1b350c6618c831b0041366e0f780209b33195452f4b01948a223c67984df09ca1b643a584c3098a2c02679ca45111e33ca6cbc2bf0582004a6cac75b1b271f346004d918a1a20726c7c46101a60082467c4c7119d36366c4856d17d62a2c6c5c31f0f3136263cd879706422a2a6c3c9f5065e1e6a342c7390e6e1a142108662961f1d6c34e8b0e8abf1d6c2af4d85954e323c6c1c02d0b6e0d6c3dc4c8f8dfa0d643db41fb8f06323a06ec7a908f203740fd89e49b0318c431783d9193535fe01f8ab09afb1d5c148829501f201c26bdc6bd12a535e613e803b17bd35de1138a009aeb034c06382e89ae71dfc2c687a69ae303140564d6f8d2629026b6c1df038935ae19380cd0f3535a6064838a9acf033408e4d65818e02ba6b1c6010c6d358613d827f057e055a6afc5850b951e4e18387928307058c0c1861e9abb19646a74d5b8a3222126acc2b51aaf196c3b84ce599ca28e267cc6010dea33e26aac6f10f6d354e07980709aa316345954d4f8a321da26a6c05b0531352e178824911a1352603782989a3f347c0be4d47840e0e3268fc2151a3d350e2608d429a8b0d5403845f7875e17dc30a4ad980b62b626a1c58d09c135063bf858d0f5534fe260857b09c11a6632a86989a7b151424686749a771bdc2d887bc81bb036c06e87aa9a7308241224d37855e01a453e4d35804e01c2699c76100c134c6109817c9a5f08540be4d2d8eba08a41838c009a570dc43c68d2994e22192693c3570f6d07fe0ff81f706e1349618e827e9a4708a4181c49d0e2d0516181814504d134860e082ec9a3f083433b4d1d83820d8c1764d1b860e1f0c1b84595838e0baa1e2c595078a137a68cc6550edd345e10882ec9a2b1f3434987929a2719643b84d118daa1fd20fec51b03f9109e2398393084d21761628a28861f1f7442e830e888b19242224d0f8416090a64cc33d19312ce62bd8b389a0f16743dc4ac38af62b0a680c16f06a60a5a67cc1c10ced2dbe3c08b6e99ef1dd45ba4ceb8b4e287a664c5111521316628b8be9858e1db24f6c3c90bf627b25b6c75505061d9c3194b698c6218dc32983e69603188402f8cc0958b048408d85db01de1ee2561c7d11671234e3b288d293db1af44f64a43803a006c35b49ef8eba27ba46ecb7b0c4121e63b283c90c8a003c310887907f1221e32c841c90ef0cb4197802090871e643cb832d065e290a1f7c39907dd20ae06382ea902f0b9c0f082ec8e1b2d54175820f1881171e3ad8307053a05241f944998c9217d435f860f08eb2fec235c8b511ad11163af85f517d22db21f9c8b7109a18443a68268879f1f1c580890517f508ae078811a83f30d841724181887e0eca0a6c6010e19039e3df87750d261d6c2f9863b0ec21b140a687a90f4e039c0fc81810c3a217c46e88bf1182112445a8a7111b229043c6870f017e075c3f4846b0fe906063df86c50ec21dd40a687a903f21e9c31d85f30d261d6c0c088d911ae22dc5388a410c1e1e2c3c68449017e075c1f941d385560a420c0c7750f7e1b143b0814d0f4e11d40e987a903f2039c31d85f30d261d6c38787f50fbe221c43b81810c1e22e447f878b088a171c24f418188ea0e4422183cf0b0a127a0a6c6c50c7617cc3df87750d261d6c4858909121a22dc4608a7116e229043078ab503021e2c3c6871103ae048c22481f7017e27fc3f88843105608ac517814c83a71b143b0863b0be61efc3ba86930eb6074c3d3890b121a22dc5b88c590c1d074e0e986c50ec218ec2f987bf0eea1a4c3ad88d911ae235445b8a7114b62904307878b0f1a1ea40eb83b1017e07e41f9c9ff102d074e36287610c7617cc3df87750d261d6c387871109320fcc30788b31172296c47f87a90f161e340fc8817017e074c4ff41f98d8a18ec3df869303fe07e455a88bd0e2127f630188998c0a002a40bc47501ce27921e0c4c30782)) (q (ReplayFast.packedGroup 6 0x2752780c9950eca2fe277fc3930ae6123a55dcabb0c1d3bf635f8b589df71f343e589789df3265448e850b13313bde5cd875f116a29c477a87470c1d3bd64f789729de70c840104ef188c219d2777c021085e31e2776c2550cee1a946228e438632390a19ac01d003e0cd2775c26305d9370e2698dc281cb04142e780e500f51b4e0b186d30c3d2d262fd8b4890c3284c19485690ac621841a580a91dd30e1c1c582af02393b9e19686af0f31349612a8d249dcb1d5413e409b812e026a771caff08313b863a087350292184276fc9f10d0211d276ec0f704b60bb462481e1038d3b6e12f802d02f639225b2c2fd1b3a2d9416849df8dde1eda32bc65707b2277a76cc5a70f69352612e816b1a9139e637d8e789daf0f8c0054d4986d2352276ac30706e53b4e1ae835f00593b46037835505313b3e1a582e69d9b01b44fe4ecb891a03f45184ec980da13442824cdf86aa337a763c6f50de600b2762c7310e5207a41204ec38452364a760c0cb0235200612982a71001018e0178062848b0c9408e419f8342067c0f282449d7f094c1538e209d7b034402a4ebb97be3ae602a8eb78036055a75ac1e504853ace23e83e69d6305ec1b382909d5f0d843de4ead840e090a755c4611d560e2c1c380cd058a00840f182e905ca23e407582630ac602ba755c46103d200840638d7505ce081413082430d46071a754c6790cea04e40e24d118dae3442753c35b0f6d3a965e887b70dda00b2502c79504f6014c545480182e60a52191c325064600820eac5470a8a028c50240dd860e1f0c3ba886711fa242c68d8373145e2dd40ea80dd01762002751c7530cfa239c6704ea189aa002a56dcadb15ba147432f4e9f86e22a5c1344e9d856e0ad40094c43863e310a115c5ef045617924b1c7850f06258a74dcd7d1d3305ac0054e9793e2297447842d783c20722169c2d705a6093c128830105fe27da74ac6530ed53a4e3e88e9296ef1b3c5bb8b109d2708a41bb4e9182a209e2564c79b15921e5a53cc8eb0ebe17cc53c4c9d8c6232743194e8f8026105a0dfc1bf00593a360f187989d171bf43db4e8985d603d40574e87862a0c4c0104a0188422802519c5f5112e1a245194e8586960a42741c58d1b213a060db82e49cff1b8c372802c861f07641874d6585d60b9407a8d649cfb0b9417381bb1cf7028c0104e7987ba18d273bc6a30cf139d6260857b11a536de2fa8db69ce707ac0ad4e71856632da737c8770f3207b413f4e6d8fae27fc12581449cd71edc6f8829897df1ce439a87370d8a19045f74e698eba0442733c5e90bda116425b4e6583de07b414042b980a60ae45294e638ca6106420a851d00253986190831f05b60084509842f0a91382e14a86331c1618c272fcb450e1d296624384cd0a9a29642a28e5d818e38ba624c0fd1891124e1e3849307f1396e12f800514920aac01a88ee9cb314244694de38ec21b146f18ab4937b39644ed8779137939663ba877f1375395e3e8895a9cab19ec33a82110389394e33a86790c12083c0e24e518ace15a443b8c949b0f361c3cb4e4f8efa1e043ba834b136625b421489689b53230c48688c5107e1b143b185090f8a16146d488d29aaf0b0c6ab4b7b96f61392411c7550ea603ec4114e4d89060e8421b4e4b8caa18c2724c06d0531391e00380709c8b1bf43de4e2f81e638ba721c0a305d5390611e838e9c7f12dc2f24e3d96de2b5c6e34e3b8a2213f271cc17b0c6138de44689090f612d463bb8b51173938d66e3888795ae2a1236eca5b10b61eac3d3852d040611cc36e441b8cb212cc28c8d130bca0b141618013110e106c1cc8af69c67114c21c4e31803615da717c03d015938b631e863b131d38ae2f98b949af725546bd8950880b30dc4cc4401880210142314e29827a057c10d819a9c4f11ec22784b89c4b2bfc2a68545018e11742bb4e238af62cca5a4ca81169138860b782909c3f033c19b4e1d856a386e176813302f9386607d8df09c2f0d9c7084e158b6a384e37b87b49c231be43db4e0f842e1c0a706c2090341382e07c8a3e9c130da45d94dfb853a23426f8c21500592cbe61b8b2e99df1dec677402582fe009224cc681093104463d081108b8b1f042e24d6f84ca37ea64fc761193d30863308c209a131f146f84b1d8c7635ba4f8c75f1a111c063b08b1c8dff097c4f845738dfe00ac380456f8ade00742b94cef8f9633ba012c7a1004936563498d949b6b1d6c6da4d2d8f9a34b267ac76519e912663e384988223099408841d18ef607422e2c77b0b8937ee3d08060993f1df464f4dc18d7a3702679c76519e511b63b1846c87e71d7c1f948798a1a21e2166c7c9059902c63e780b098431d6c61048fb8ebe23ea6f8c7631bf5368e2fa8da28b2f1d8c2cb4a858f022a126a5c29d1a950f163b183c48f271d743c94d158eb634526b7c75b1add051614e814499db1dec67648a38f92228a412c7871049160e284858291c718fc4714c77891a31da58ec5fb163936763bd8df08abf18fc2af4b9d8eb62e726a1c64113d92e1e3678b869a831d8c6a04d018ec6350a0e7c77f039d33de3e18cf698f7181463d48eb8ebe23aa1c9c6091b390ab61568d0083030e4c0c041f984b607e2670c20d19c1374e2418dd29adb04bc6b64ad195a200b26a9c03d1aa5381e18b879a9c0b0ce43d44ad99026) (ReplayFast.packedGroup 6 0x6e433d4b1b930625d44bc8f0d163527e6280875900da27e2109c5450426152a7c8c9ab13823e2c5544f8f8522002c0ba802c842703dc1094f8d966e1ec2407c5ab0b5e1bfc40748f593aa276c47a87e117393e2e4b4833f12f93e260a48956836b06d436286bf139106d64e586cf13a101fe0da807f1f0f0e7c7c2c4d317213e0e2cd848e80ff2bdc03f4f7f84aa3dfa2cac35d04b616524ebc60f117222d447f88d70e22275c5ce89d09f0306ec33d4f7f84c205627bec7550c123ca27bdc02d1cfe10cc33c4f799e4a06ec33b867b08661c1a7bbc5350cea12343834f75913a25827b9cf731eea270c3e389789eeb1f143e4897e9ee7271c4ec87d113053dc663589a29e7f15940104ef79dee3cfa7b7c95f134604444a44bef930a267c4ca89a313360f245f74b87933a2e1c4d14f6d84fe09e41548054970f2e1c4cd4f6b81a2034c13f42a7854e3d2a4d7c9d3132226bc4e68d4313ad0dfe1bf85ec8647094c1914f4f8276002a67dc25304fd1ece4cf89990fa225ca0dac7b300fe3d3c29a81b501fa117457b8db1001233ea7b4c0611e3e25b27acc2fd05ee251a794c04500153c4e3bd85f31b69271678989c50f922602789c7c30f8225e26d5cf331ed11f9e59a8f670a991ece03f845d15fe0e6457b8db1077a001c269840d1ece1ecc2b1854d01fa3d643f385c100563c4a3f3c501051a1d623d9c07f08ba0ef46d88af708160e6457f854f075a18e47938c750f663d3c07e87e7005a166c32c86531e0a26847998daa8fcf15e463a8f270a9e0ce431c86590cba194c7948ba71ed63db44eb844b0fce27327b6cf3318ea3c9c6d587bf133d3dae3b083531e1f3c3c49d4f4f80fe2bfc57b80071ece134c2a64dab974e36aa3d9cf27000e3d9c26986390a9a03f43d985b10b3a2a74016863704120d645d3872f1e66268477d8f4e9ed322d4538878b08953d9e06380f50159315650e800a80ff315403f4cfb98ee00b203fc07f19f62bfc79181b5005a285c2a28c77091a36c400f8e52836b085c0da8e529ecb2cdc5c34b8d84b62e327a6ca1d1e9a15127b1c02d090a36be26a8dae9eb725647ad8d9c9ec312f42474f5f92da276c08889569e63259c362896a9def3bdc79887cd130539a64b08e6912953d761298dbf05293d6e4ea868313b13d662d88e089eaf092417882d09eab276c3b089cc9e9b0e6c0054f4b84a609f27a2c0611e7b1d6c3af89569e6f3cdc5424f2f807a01c278dca170a9602ac005407f80fe315657f8cfb142e152c05582e100160e7c3ac407f99f601fc3cb8c5495cb094c5724c5595fe3c8c62a836b1e36115c109802d142e15142d5859b05621964329865d1e0a26847808f1f04a623ba78dcaff1431315657f802d173716c462a407f95fe33ec50b854b00fe009c22b8653008235c43cf440f881e1e043be8968881f25bc3c289d480ff2bfc67d8a170a963d341a9807e842700dc78d407f95fe285c2a5854517363c9c0138457081e10342bc821307320ce41d686390ca619745d38f291e8a1664780807f1e623cf203fcc750f56242c48488b714e2112c7a38f2f05de094c1558a491cb609ec038807f1e952e6e01384570c720d642ce865317363d4e7a889d713021f444e24f51933e1f344b94c7598ea25b43c289d297373c9c4d08ba7075a2e6c7a7c9730c1e22e44af88ff1b8d3d36013865908ad3d2e01e80711e3602427a4cba71e4e268c3d5890b116e112c5cd860e8897274c22589d69e8f2e6c3c64f45804e00ac79d85010b813d0e6358f4180c2257a635c761133523d663589da88af0ee41de800711e9102e205845707790ffe00e801f06650e661ff839907713cfe4ed8f3d93ae1f1c4c04f2f97361d6c7978abb0f553cbe3ad895913b2260c63587e1115d184e30a86130eb63cba79dc2890ed93ca61a98f289e731d7c30a4f3799420b3279acad912153cce5cd8f2e9b6f1d6c6db4f2d837a04ea790c365005933ee7908cfb15fe3cb407e8f2a9e631efc77b4f2f93a61a044eb4f2d8a9202a4795c35d00593c1678289a09e1f272c4e4849912f53c0e7818f0e9e4300240028f210ea60eec57f801d14ee1512786cb0b0f0225b24d4c7ab0f523c3436289a89e4b085c10786769e4333ec792840d00120eec57f801d1e42007c32e8a9902b93ca6794894313b6273c4b789d51306276411486bd05ee3652794cb0b1e1f3c3c4ed4efb9df6267a793c75b13413c9600483b89e433c84791c0fd01ea1522790c005005a2a74056820f0a961d5c09d4f1f8eb601844b789671e3b039c4b54f1b818602b278cc249158d22f66a188bd17c10236046808f0192015a78bc4cd09f90c8e1918f15854a09e2788c40d07fe13f267dccfb005600a4004800507762bfc1dc801d081a02b47888f1394aa0daa788c5b10a913c3e3ba877d13a533ee67d80090cb20ee2748c2bf1d212fe615f827890bf2e6c4ec89cb13a226b47838bf90d9e1d6c42f49a9937e16144d44f0d93b226b42c289c29e1718143ac4f0980b60a52783c9cb0792263a67dc36100120eb431c83bb15fe0ee422b8393081a0ffc3298eff0b56166c67d879713412fe63b08bf899f715e467d8f059e0a27643e089c29e0b1efc7824cfb933e0d2c67d8a9912a2039c4ac4f058f96271a77bc9d90f8625fa67dcf031dee267c780890919f6268a781c7750eee)))) (q (q (q (ReplayFast.packedGroup 6 0x29b416585350af211742a783ad0c722bdc1cf8fdd077a3c9c7cd865311ea2e9c7818fd31b56242216ecfbb05ba282c40b4a6d85961174511c6590779276e108820d0c6d271608389e487370c7c51143998b8e23f216ec261036e0bb2165c399000e134c1cd839f05ba0b2c2a24541856e3dd216ec79f0a96207c3ac82dd1ae10b2e4ed839907360e7c62884d30012001c03f83ad0c7227141658fa70b66084c6368d71003603042a0865d0ca6055c4e38cfb1e4e2e9c799860f1176214c4af8f4b126625246a58972938f0e2c68787b68a833e9c636801d0779115e4cc8cb5133d0b2e4e289db0af20e641cd839f18a2134c03f83ad0c720b2c2a08f051e4e115c206865d0ca6268c2258a9910bf3c147b48a770ec2259c17e89508a830b2c1cd84d3000e0eb420584570cba194c42f85991e4e31d42bc86390a96084c2a08f471fa63ba45364457804e115c2a5485f9dee152c2a0cc6d138e03043b385ee859731d42bc83ad0c723f74782896b13423c9c3a0865d0caa268c5d381b51e023f4c42f844b12be15047a4890905961fdc5ff47418c7226847828009000e1d04329817d1e02074c78f47419e4e0eb44d08f331e0a31d41de8741003a007c12981571eda0bbc3c688fd116e2e944ce496b8b5616bc01647419e7a3ccc78287411f8201847348faf12d6257477e89648e831d0430788b911fe3d6c3b189611b3a252a7f1c48d0e093f762cd8fdb8b3e00b2118c6bd1339056600481590cbe0ed41184fc384aa0c4415d8fc29fa73c0473d4a6d9e66242c45b8a6d174a254a536cba514da24f27e1c2e5040a0e1a118ce87046200824edc3990736271432c84d3000e276a7c3ca650f6d29de4b68f5500c1276e1de801d14ed271e3f58c6c938b3e1c1cc4983938a276c4e387cf13053e7e12a87589f171f0c4b94f4d84b60b927a3c96f13b63f7417b89829d033e2c3d34d3d929233460a4893298ab0c4c118c1b304613146269881f1a7a3e7a228c00b0626304a1ccc39908a22bfc2a244518f2e11422a0c9c913aa26344d589c113a206d46d48a9288a33eec22883990a8231442a580a31f860eec1dc801f081a3f6a225cf03174e3f740da844b0f4e3d543b08fd31391112e4858909116e29c47a3844a88a315041cc8fbb00fe31547a6845104c23a0262acc5504c20b9409c875898ab314478d454187323eec2a08c55143a15142a381d5144e02a40f58433001618246684c5580fe3eec7f18aff1e3515067dd807f1826315403f8fbb18263c6c2a08a0b05cd3f8e1c985411fad19ce3aa85410ce5304e1308c129fc30b7c33d4fd784c23f5a7efc5b304c602ac68e8f629fbb27547e989da9cf706d43d344518a8a151c2288e7a9fb302a41764c2396561afc6114fcb8912123431b4f2d84c21814796817700593bfe0db813a87333eec26a8aff1f961e5c7de8fd90776007c7e183b90cba057432c840d003a0e6457f840b09aa1d5c7dd807f00163f6c17380a91dfd3f6e52a83369fb30ee432e86590776007c7de8fc300fe057426a87570ea63f640054eff8eae1d4c17381350a7e3bfc7964fd98f721edc2d88c7d0e053e267c4894098730c1c61c4fd58eae1d4c7ea437993a225f41bc893c9faf070c1764fd5805a05a47964fd398421f8444b4fd1805a05d47964fcf8152167c2a44f2d9e5a00b27e6c5b300593f2e1c9800a9f8b19d47cd87069f773eec7e24fc980c23ebc4b5892d128a256c35f8ede9eeb3dd40384b8b80562e2a7e3c17b052109fe4a1895904fe260a7e2c0871e4e0ee432c865d0ca63f0c7e289a318d63da67828f689f8b0eec00e8aff15ee01fc7e382b11f893f1e1dc840d0776007457f840b15ee01fc1158fc5970a0a4c7ba8e2f0a92152c2cd84d51f1d3f0e1dc840d15313f064ed896f12b21d74030422b856e08aa7dfc51b1521021e7dd80871f7b194c1dc4fbb95ee1e5a7a5c93b12f623ac4a84ee984a60aac7a58759026223ba043c07f1a0e0eb431c8af707760ee457f801d003e103432c865d010e2a443dc87b7066a16cc6878ee89e27257c7a989a113363c4c4cf408792be021c4d0899b133e184e4998973129209fe3498d4a810f0ffc00e8b85003e021c3a9821304fe04c46b040879a0e257c7a9801f1e4e1d6426a8087027a055c097867b18ea2e9c4d089730c260bdc3f08f469f7308a46ca4fb7933632a63b2899484fb32a44ca4087803e00747b683ff05762a443db827d17be021c687838c970b1d5c2a5881f1709221e44388349f4b3d647d289449f6b019c016497f8f022a144bf87a69f171eac7c586cf1f553ece34187109f6313547d1496b92d604444aa4faf92d204444a94fad807a002a7adcf5b12dd3eae4b3833f12f53dd607d80f30a913d3e2cf8f4f0a912c6e58d8b6f12da3dd44b24f4f81d617aa69ec4331a7908c611881f099a306fc7a7497f99a225fa7d4c25317f13d3e33b8df11e9d3e9e2a3854b0b622e8a7d1c02d1f46002a65ac91d126632d44b94fa5860e256a3f5c0c50fd53e8e3ab8175053139664cd8995133239644c24fa18eae31f450b4d69819e35a27cfcf9b00593e760168c7b0015179e2cf85e69f3719d4108867a829f053c09d4f99804e1c1a797c6931b39179e2a485e701d602b2159c02d02de0a4414c82b31e5d3e5e1e882ce9f2b00d40054f938c1206fc33b41b98c12) (ReplayFast.packedGroup 6 0x40347fc42d794b2383a0b5c5451cba15320a7c16b029e0b5c74641b9942614e435581b890c729144314ef1918e23526cac7530a723bc4479422184421b246ca5015890e10e2809c9c1021a24926b8c5630f6a403480984d5163e1ee46b890151c1d404e3da8563202540562438548a02715142438e0f0f7102b60148007086202b42a650118f2e27d43358549018a1e6a807c48b090e39a2806c029004e1c0a52cc48b14b131be2fd8c6e91cf10cc4734f479e8e1ee2805c7b92003085c5e04fc9886623ca7a3c217099a03d451f8a5900593bc62178ef09d4b00742308b289843284c2b381e72001238e1b2800b110313547a34333818a0cca346c4530a990b3e3bd82ce817f22d453887f7017d199e6228afe88931e147e4442786c23a920ebc68d11c502fe3bb8b9d1842225c3448db708920bbc05f81d705ca1fa40d288810cca109c333500991d624ca636c99b132a14cc4c24bd5944a2f5207ac5ad01f203d4636854ca00f257c4ce86891b8e25ca636c4a318d940161b190038d66002a800c4b50e5d3ffe33b875505d93ff63bd895e9ff716b43da4ff986b616cc3dd48e989a623a20fbc8c316e21b246ef81f70e213fde4fa85691feb28443cd4ff3837636e26e2ca1304760e1a0ccc6810efa39ec5bb8c231216057c10d88b71b8a06627f8cb37113511be3c0846e9fdf133474d4dab8ace284c0aa8322989f028c6278daa9fdb13341298cc31bee32dc2d585af153939467288d869c9f094c14883391c9e1ea274dc4d309aa3a6a7f5c1c302753fa606480cb04f5249e48b8919106a249a7f3c99f01ce26827f2c6a51e91390e0ab8131025e390a77fc2611dfd3d6e3928f5b15153f4e10782e69f9309243fd4b298a8a2ca42a44fc58d5e0ca43ce4fc19d0e0d341c54fbb966a3e9e1318758982b1df460a4de984ba37a27c9c8b514e22c3c7894e7d9d0e39f27c1c16f00593c4e17f8f129bdf12c46f749d78ab61a745cc45878eea161c2c48ced1e261fa44eb87a885ff1a7c17f8c2a9eef182457f802d0dca3e4a7b4c967106a25ea337c0a319f619bc7adc0cb0bd53d2621783929c8736ac217867a9b57095472180208fc322243f047fd899a02ac1318dab0ffa0bb42d781c100591ace30482610d653d1e1318daa9e7f213406e4ef38db20f3430e47e193ca128408385d08613157c3f08308988739f46218ef29e3f21dc3cf4f1399da325a6f7c6a502b237ba184c69f061230aa474c60711d1058e0b186db1bbd37be352842f0ac2118a59fca1303a901fe31c83ad167e01fa0efc1df1bdd07366ec87570399376645a8a711bb103ae07580c18182046a788cd3d1b6d38c60a48db6839b1fdc5388b9d1c620732787c06d07ae002a659c9d1138232cc3874efd8052167c5d448cd919a2432761c2f71d851f7e032800a8bfb014c14044cb8bfa1872001c0030995128e282840709fd0fde3ef888b07ed110e0248cc0859f0bf412482ce87ef0fdc1fc8443094519be0ea85490eae19bc1754ecf84b63b3a618cc3117b539a61d5800a944b16c450f42e185c210c42a6421984c20bb410c8a249b73098c6dc442d89a6151c2a280a3085a0082718c54f083e15126d5c0ab143a205c173854d19f6034c229857693d727ac0054d8b862604d477f44118bd610442f44d0f8eae0bb267dc5611e7d31b66e9850495ff10cc371867493af1b6c3fa48f58d9e2df2206c43100590eee00f8e3087372d54175820f038d0b2e0f5833682b30b2c22e839b00fd021e269802d0152153203fc08700fe1ee40ac8aef010e0b2c22e83bd0776134c788865d14462bfc2a685630ad2001c6d8807f08963c042068e2f015a00a47e28a7b14ed10361658159076f362c5094159859611741dd84d3010e01fc0ac8d071c4905660ac82cb08ba0ef41dd84d3000e10342058aff010e38942a68565015a03ac2f64159859611741de865d14463c9c1dd84d3081636c457f83b7010e153c03f83ad0c7238942a685651c7602a40108f011f0215cc247802d036623d47e1815891eb15cc7998f03174e3bdc47a8dab036a3c3c45f861f02be086410d89d698a321dc7b64bff8eae14ec40b4a6d933212744c249fb863209547b649c793aa254c67b897c90bf12b47c145338be62a4a1cdc6530779021e165845d1446021c03f839b1a0e0ef432e853315de1eca3a0c7650e8114de4e087d112f914ce2bb8f530036033406989c68737021c165845d14460e6c225cf0515de3dca1cdc5630bae295477b4087859614dc29a857908ba01fc1d6863914da021c2cc85ad0b5616bc299865d0ca636c40168fc50736112c5778c0504a629dc39a89a30ec23c3a225c5771e4e268c00d80d101a6112c42f88438556294a1cdc8430736284a421c57701a60e7a299cc0d05950b7674382e8810f29b4165845d00fe0b742998a1315de210c3cc87b7063e078435d808713f60ef432e8b83933e2dee499899d12e62d1e76f89488e832d1c1e48b7a8a670b7403f8d0714da0b2c29b845d0a9e0eb431c85770036033406983bd0cba194c4e38f13073f096c17342dd94da0b2c299845d0e82284c2b182dd17160e7c1de865d0ca63c047bb8d8b15de2e0c53bc9a31f92282e3af89488e8329b4165845d00fe282c5c583bb1b620ef42bb80090cba194c00d8f77038e35d43a042dd859614dc03f82dc9417)) (q (ReplayFast.packedGroup 6 0x3c32686c567142621dc0f6879888f703140658ba90a9211ec2f54b2988d2002a546c7e5196911a60368da082d72c7c2b18af114c607d422d8f4f1651056605d816b0cba0ad4546816b08d2056405d85211a1a13642668acd17e608ec3858f731346266c732c7610d8a257c4a4899912e6338c5b78dc59942228a11dca130ad2159c15a8a63047637141c78355023934360b5865d08d2266c78086391346128e3628411930a26544cc8da918d905ae234870b02b202ec32f816b1d4a158c28c8b1f08222954686879682d71334251851500da05ac27e83a10906002c12e8c050c123992752cf011d352f9628e8be49d37282c628c70b134626643e28f6e88d311a432d899e951b158c5468e9a88d3266c752846902b202ec32f8a8d15e631d467a8c509d4b11a405d865f1d4a2c7c2b18f5b0f2d3a9605d865f15e63c040ac8dab98a231d64d189990f9225ca628ca0b1e8105660ac899a9823158c58f879710ee115422d8f4f1d4928c66d58abc82b3056415f865d01762a0431c8c7518a23b0c6088a310ac63a6e79f8e9b17e528c65188f011ee6268c791895f16de3d5648588c118d93c8e362897112ea25e46d4853298a3094c05d84cd180a39445f98b350ace15a4509815518a13c367918b289ccb10e400e85671c5e151a492ca8115de0aec5788327157a284c56d803983da399401c827882b3304405d8a810cbe31d478e81591ee62494761415984a60aac05d8a810cbe13346028159094605ac09883a9039924965408a3118ea18e44928a8115b52496780892512c225bc496896512d2256c2c282290d02308a492cf0112e624cc20789a3067e24944e0868118bd249619f8b6f121a24445b887e516623a4c34089249d8702ec540899e98eb094c1558aef157a11846cd81ed1425304672880ba95033b9c5098ac8817702ec4cd498184523a7a01cc03900a925b66088ec285af3f243dc40f595022a4a001c143000502ee80c80f5017618e457382d70f6a31d432e861312da25044ab89812016352c37b8f3298eb3cf44d086bb133e26543b28b5a85af0b5c3dc8e171c2a2f02309c99f0c26257a580c27d1ea63cf44ca89d99602257a13fcc750ec23d544ec827f12dd31d677b8f3d133e3d7c63a80e704fd3a3e0148f989d1b118435c4cf58ec2268a518c1b50d7a275245ec99d130a266445e89948fcf23044498999132a161467a40f581ea26820acc2ab1d1903d60ac8f0d099a02ec3dc82d70f6a03d470a8a30839b3e5447741599342073405d8ff90d62056480c8d070f6a40347078a3f0902121c74782bf1452094c74d87590fce1512747c65f15b6146474750198176405e7f389a29ff307347868d071f931ed437c86f71781371e3e68dc696b71a4c4af897318da1f345ad8dc69e3b146454c4e5f9cbe1e2a761c77b12663b0c4b94f0d8176303a63acf1d12dd303e4cf80e713452056792836a839b26844af88150cba09f415f80bb039a268c793863915ce303a40ac0bb039a268c40a8f3318ea3c9c31c8ae7133e267449989730d7a3b0a6cac9990f96267a40ac1cd017618e440a865d12be268c13e82bf1e4e23c4607cf53132a2c063b28999133e26144b9849d0d260f246e388fd11fe22dc43e88c116e22c741fc8617163204f40068c0e902b20544af48f18f721ed41ac835b1405205605d81cd134618e47278ae70e4b1d4c3bd8f27133e24cc4b986931d861aec3de8d9506d238242198fc9003a2ca20e6cfe70177266c0e68ad5134602ec4d043238b0a3cda05dc1cd0e4a02ec3e189730cb22a344af8def0cb6196431c83231ff226144ca87a38ec20f247c789331292247415088f1109e21244618b010f4614ca05dc1cd0e4a3c9c56a8f0d017620544af865b0ec2314a79fc51b17c9314e499894912e623ac14e833f1e7d205632d81cd0e4a1964546830c89b720fc414430d95320aac727851b09aa134c6298df48177257c32c8a8d1bde196c19189850b8614847fc89950cb618e41e48f8f00ef17cc3b08933129234f448e824905fa0a844688b9f19ca1a7c34e884910a20c3458087fb102a012c05d84db00ed3fe615886590cb6005c08c851b011e02442f480650aca015a7c7c50d12390c8e15d8e4f06463efc26a84d318a735f457fc12d00151c966298761039a2b5432d895f1e8a19647fc895f039a2b54786865b0e4a261413e8e4f097e26644b9833f132a2b3e3b083c9159d1c967fc81cd0576196c32c8a5504a6393c28f875309aa134c5af83eb1f1e10cc3718aff0e4a123a7c7c25319be3e3a7fccf270ec2073456a865b1f223d027c9c52511f93e462668e4e9cbb133472e84fe9c9f0aac2de82531dd21d646d086071f292c6e7c886cf163507364cd8bd5039a393a746cacd1be9393e80b89a2839b26847938e8d17aa196c31c899912be26744d18a590f821d8403082bb039a22fc4848b1102be393a5c3cf01174e26644ca895f130a268c52c8585113a1f045c489091f262e1a746c99b1d1a2f5432c8a8d1ff1405e3b08e3c9ff33c0471ecf27134225cc4af899d1346296434487c31c793a365ea865b0cb218e4546899513363c044d08985174e296454988bf116a0ac44ce8db7027a34f47df8df4951b14442668a8d1cbb13f46e9816a970f13647808ba71526230c4868b8694b3267436789a285af1ed416b87b88a73) (ReplayFast.packedGroup 6 0x10cc25b44a38c1e0b5c42088471e02267c4cd8e2d0945211e42380031ca211ea423c2d70c1e3c040568847072e3a6c4cf484790820b5c001847b0852183c7b9895f0f0205621e8c33f16de0f447ab484185ae268a3f8cdfb0a8d1f9e22a86b48f47145427f8f0f09f91dce28b876e88f70b5c3078003015a11ec13883750ed60ad4392cf731ee229da23dc56318222c7c3cb81ef02d62f9c23d83308823267c4cd89a314b238b4208469d98a2267a307c2d7000602b45408af30e4a37442b1860f17723c045058bcd0d391c960018af315021c942b18b1f0f2e2f9c54580cb018a17ac2568ba88e4b000c0568725099a2ee43078bf28e4b0b5c7808003179a2bcc5408daa8d3b31d47a0466b8a3a1da2307c5670ad2284c545879903ce12d63998c5b0969178e4ba87c9134d17264a789470f92256216bc0ad0ed60aac16b8003015a1dac15a8ae717aa35c44cf87b30f6a1aec5bd40bb817626622c8c5910c8a190449f4591931e190c49845878d8a19043f3455b8a3634a2272c51b1b9903062f580c10a9112867cd8d6d0cf50ffe163876a872f1474694439591ee296c58d89a282b326644ca89731346252448e833f114632845544003934205640018511015a1da20acc15913350a9e28d877282b30a9c0ac8ae7181d0dd6155876a854f05640018f27015a257c4cd899f1fce26544b9877b0c7617cc34989a30eca1f3417b87b50f1a1aec47e88ff16b622dc4608b710a32183c30e870f075a0efc248841482b3000c153815886671ccc39886a70e110a9e158895f015a1da44b982f713360a6c28889950eca0aac15a894918a624cc12488d113461a2456a899c82872ba44c289950f46268a03bcae90ef626144ca89a3079201da059c23f0342068c0968e7302b60e3c0f685e28067074405982d0800700cc573800280a325244cf88fb1265000e4d08003055626640288003006602b43b7851d0a2e141c1ba8f531e4e257c4cd899f132a22f431d89d90e4a393a028c00306ea3d4c793895f133625cc4cf877b05ee1a4c3c688fd120622dc3f28b1d196a04f41298fa9054e2f7c1ff805109aa15dc199400386ea000c4cd80b1856a184a001c375015a050c59e8e5d0a2e266c001873f133e00544af899912e625243098985123a3d64349863b115e0a7c47e88ff07e62dc409e8c331625000e0a184d906ea3c9c290895f12e625244cf8f590ef61a4c2f9863b115e092405888fd123a22dc4268821053e164458e860f072a000a0a1cfb71332266c7fe8375015a3d4c793895f132a25cc4a4899f0c263d642f9863b115e09241108b0111fa24044818c17116e213441088ad0fca3be448e8b1d0986131414f8c6705f604340a581430fae326424a83970ba50dd65ea80328647405c4cd40338066266a058c0ad0a2e305c72e4033a02e266c4cc8cf513420c8c26680330cd6260c05882ab06ea268a191c0330cd602c4780899b133226844c182ab064500ce0198998845b172406e4033933633d44d089a300661334116866b130602c41bacb0b1e4e257c4b9894904920cfc2a38093158e2d9442b88410d3a1a7c48489030b0e2a12019c03313350c8e79389a31616257c4ca89731292092417b833f0be62aa448589091042215c25f8cd680472c2c78089831e4e257c4ca897314060bdc2c2855d0ab638d434f8022845b266c33580b1006602b43b78517099a0cca019c9a11e0219ac4c1870b1e4e02b42908b0b15f2257c4ca855d0ab6268c4b9858505ee38d434f876f0047006444587f1108e1fa440c8f011346260c4b989950b0a2a1448887e5121e22b448488571216224c19f850700660fc428e8323123a05fc08685d306ea1284011822c806726544c28e5907921d3c01984e495f33c043358af89637260c58d433384a6151c3ac8dfb1dca09ec774815506652bfe12984d509a635f457f8bde9bf700dc06180549a530b1c3b74a039406257a57ccaf912bd02c62a78f27015a19ac3b5829b1bf61da428b80b119ea395a058c98312ce27344e789bf12f63eac4918f691a5202c272bce570ed537ee4af8f011bf5395e4c182ab056a3d144af4dfb93322be64c18f27140726844d1899512e6161444343239342268c4998995123a0c8c4b9466b815a09c20a7c461029d0566056876a829f116439940bb8f82268a056c0bb02b23b0c0568563163e1e5c0f78f5b02d60cc46b880c50cd502b67618159015a2be432d80bb0f6a053c3cb879b17ce07bc80886b4829f02ec3dc83690cb61ed410b85671426280c7078041090e3d9c2a687530eae053c50b4a03842e280a57ccae702b119ae3da87970cd61522056c0ad02b202ec3da8f5f1e8e3b0c3dc82d71c1e121c752856700823d9c2a684bf133e2be429b8f231f3237ec72b89649f3326fc3e8897a9bf709247cc87d105e224e43408dfa9f3309243c28975125e1d942224f23928e1f444a74af982b21ed435d8ec31ebe02b416b8b828083010479140ad9ebe197c0ac80bb0f721ed45778af915e210a41ad8e0f090e12047528a130f2a07a47cc8767058a004c20b8af709a602b27ccc76d071e147408e4f5f82b23d3e3dc8a1f1c113c8e00384d5202a1532761c15901761ee43da8a811ca2383c2438ea50ace343443b8fa9017605645408e510f6a1ee470784871d4a343456d82ab1be93a963dc879717ea))) (q (q (ReplayFast.packedGroup 6 0x8c54c43ff800616c42d9802d06ce074c1f7c2150f6d050e75f8e4e8067052c019409f8586301a019c033133501de32d8d288067257c001809f0b3a166c2cf85790066158c3cb879b03de01dc2148af315e21f9c5c28995005a267c52c899d0c7629542838519130a1d041588353192501de780807712e626544d1899f0f020cfc36287b11216244446087e5153e24cc09189850c8229da03bc5630f2e19fc4b98d4b07fd00ce001809f0b3a166c2cf857904ca01dc01940918a3212cc6ab801307dd023e1538119058a146c262865b002e02440478065005a015c11c83531ad101de4d0802d00ee268c3df899f047215742e689a30f7e267c00a8587028501de4d089a31e7a3f9c29082390aba01dc2e6c119058a0d4c1c640778b86005403b85878cb602ca03bc985132a3e3c03b40b3858602cc6ab455d8cb21464158877080673c042e185210065113611b8c148067099479e824912e6268c4d082f10f861e04443833f16362a14226890914e2215c019409f813e052e2f9899a813f266c001809f0aba3c040a5857912be267c4cc89a30f021f1436287a71216161c4c28fe71346267c362895f0f0226643e287a71216230445b826508522bbc3af899d0cfe1a7431d8611156a308c32e82c31c5115762d885b305620d5c52a802d0f6e37c41058291052e0e3412f8083156114d61ac8e108297052c1ca8f008297052c4af44c5858a130e28e8d128297099457983951e7a268405d814a872b16c42d9802d01e30d644ef409f9952257c04f83950005004628e80110cba32042e080fb01e22f721cac57904ca25cc4cf87b3072a268c3c0833f12fe056448589110b0e1f944c288050a3a0adc6038932872b15e426185b30b6226545f28a6d04fa26141e484c5072a2672262c63b0d7a1a043878cf311a9130e4cc81d1056a048c28f876c83a325cc1788933196a2a5c47541238cba2f2a04fc95f013e000a058c5e31361027e04f857912e626840588c750b6216cc0e880d5024626144998b030cfe1e5c3cc8a65184107464cc899512e6099477c891d03a2147c4c28769079218f432d89331a7a23ac581800f109e19fc3f1887f1bfa0fe4532821b197907464b9891d021a19640e883ff979a24ca0e8c8eb1a96214433f88ad0f2e1e642a78a130b9a079c65f40b1813e268405882650ebe052e5e68060816316cc2d88999132a25cc12485790ebe02c406a827d130a0f2431e8123126623ac581829d109e2124547867f118633cc43287970f32299430b8c990a6a284c0f0814b1cee26720a5c78509862ccc26286d11981048e32d83fe81ab196433540b192e60bc44cc82491df2247414f810d179a24cc46888eb0cfe21443cb88ad1835027e4af809f1df609944cf80d5133e1e2405886130c760e5c58040d592e609947ac8579123a0a7c3bd875d115e1a4c31d822111fa240448183f3109a22b43f2814b13323be448e829f021a0bec64c8808813f257c091878913061dec124875d0af214844b989a3132a26644438a8516360cfc2a7844d0aba242c484882114e2215c25f84c51082074404987e90a962064242809f01aa1702091c1230b6216cc1ca4c158cb61caa1cace170059048e091875d0f121dec1ca8983200d048e2d885b30245130e26183cb1665048e091882d92e61f3c4cc41238ef609243ae900711fa240c45b884d118220843f282651eb225cc4ca8999133a23ac26184c5126630541cb8985079218f429986171b6e0804091882c982b25cc48e8c6706723e1a0b5c16b15dd290634b814b1481043e3e0810e97ab1d6c61949a98f4226a25b2c681182908ee2b1823a901f203c78b422b8ece08aa306c77f0c190f3628783cc82031d940804aff899a2bfa234c00508d10c263ad83088f9b1f345ea4b5b81fa2d923cac77d16b50c963ca8c2885730c9415c4a9f8f8e2a7a299c63d0a65058e3b0816295cb181c5724c5184be392227bc31b09ed30e63788ffb0c02355455387b50b6e30e2627cee717d62b221cbc65d072d30e654e8637005a083c33e8f2508aa393236ec77f0db930ce3e08f1285a71dec16940f58eca03d260bcc4f0041179e7e785e693533c044d44b6b8ec62daa60ac77d18bd2b3e2848ace981f1f0479b466f803619ba115c2b1045518363b18c84879b1f443064101879a04025c4c76117110f463c083d088d3097c23442218c7608820fbc63b03ed0c263e1830897ab1ddc61c439b84aa0e6a5bbc2611b15221e3e1888696cb009c76e4b5b8ec22dda3cac7951d552c8e3e28cc496371f0c71a4b0b803e39ba15cc01b05712c0e3af8b028e1b0954386402584ca0092056c76301590bfe3ad82fe95f31d8c779434d869a3f0a299c7650a6527ae50b89ea82c718fc0b14ae58ea63df2563c4d31f612a4e12e8fd08da717ec3694a778eca2a4a519c7771465280e3e08e0093b30aa47f649598ec2305247dc6f92009222e7ef8a1c908f3d8c50e48418ef63c62364c2571d21144e3028b228117144c045460f8a1239d227bc2531b4d12de3a98fa089470a94572447b89ee35fa16bc1ef1b1d05964ff87e913ca1f4c36481650c3d07fe36481ff0c3d02b62c28c148007000c23d8e511336183c001847b085202b425b82d71ee6128c420899f09b2148473244b78852158c6088b1f0f2e2f9c4fa80c501961da42a485eb0a32) (ReplayFast.packedGroup 6 0x2b3415b8cb70b563b4a1a8cff7076d050e54e8294817f145c2668acd00d2376c2d58dbb0a0102b644b8f80802300444ca402399aa1e3a008c0ad004611344cd80bf002202b4579802306960ac438b815f0572063c4cc899d1342268c05d8aeb02850ae632c8270817f02b4011801104b60d2c73e86a51e920ac4149827114aa178c32c800b00ca147a056c011004602fc05683230022008c7038aef142607a443041438b0a1e5205fc011004610a43bb801108520c8a056c3510a721ee43db85b11be20ac46fc4011932a008c15c82550286004454080bf133626644ce89a112661134416863f134602b41558dd9121102fe15c8bd90023050c5d3802305720954290801108223d4c799888b133625cc4cf899d134224cc31d86bd17f6235c1b080be91170ae415f8143004600442088f5304aa266c4cf899d134222f43b2863b0d7a2a1c6ec851d117e222a208c255063a1e643cd8bf5142634340f18db91ed9004619180110572008c18e86c902863dcc7808255055609e4097841080230044191418b84ee0baa008cf731e02050c01182b904aa0c740c58b350022238c0518f6d03be10466d28339073725cc4cf89a3133a2d9449940118286062c305802305720c747808255057e2fe413d815514260e6c2168dfb002210420c5c023057209544ef80230572050c0c5889c91c709541cd82eb003e006c0ef89fa913b09541558b911b42134c0e6418b80460c7412a8bf902aa284c44e839b1bda117c22a80a9142e151447d800a8287008c15c89250286095430481c3138a3bb4371802d01520bac7f2831882870ae447187531c9e0ae449288e30c0e1d4c011800b03160d740a1418b946239fc15f860704aa00b4423843303162fe477282d71f2a19e416c8a7a831728c401680ab0ea610cc2a6847f1cfe196c15f860704aa295c6dc827b0cda3e54396818b1491295e518802d015610cc2a6847f108e39fc32d82d71ef61cb416c818b03a528c61af8a2580d629ea4efc4d50eb1271637281c11dd9249649282b9004639443bb492580460ae449287530c0e1824191831d138a3fcc00549c5942637b43548c16924b008c15c88e30646070c0028255063a369436482eb014627d47b68f791c85238e01188e3057123ee63985c091c709543ac85e31d4122f64cd899f117a268244ec3190042028c1cd404f809e002a44bc53d05d10c0e3208302911f205c0e344cb893a132a38bc25b0521132e6bb871687971d941e584ca91170ad46fc888b02be295a1b2c5b306ca1ee23c9cb4d0f25222e5c882b51fdd21fe26a8b90821304242e74819820e174a34bc9ff138a174a1d9c25b164d060e36284750d2e1a54114829d0c7617cc45b883311823ce40c1889b15f217fc1c883b310de21c43fa87d300320d0c12683051d3d11d623a8afa8abb1af424e8d430c822d5a15cc2b900460edc7fb867f0aba20621bcc93d053a0de2428cb970e1e1af449e48199336267c3d9899d0c761af440c8b7b11b21c3c0918a6c876f0edc3cb4819918226544ce8d430d7a26140918b7a857325242ae83231342157450582b88eef20645108777005a214413180ab1a391dde0548fd7004e16cc47185c7886a021a15cc023133625cc4cf830705721ddc4ce88191442171c47e8d150a9e222c428802d0b6602a46e1866690a31be40e088fb0c0e185e21a867c8b8f008c4cd82b90eee26743a4863b0d2617cc45b88931182171c5ca8933075a185a40cc5b11a7610cc37b8a3d142e2e6c2a683bb1d1a0b8c33c4617932a266c3b280231442185c3de88810d761be430e802d077e02a447486679fae002a30bc5790246396215cc63b0d2626543b288af11fa23042e38933056a37e40af861707920ae2309c3bb1d191576011855d0b9b36242b38569141e2a2c3cc455d929226844ca855d1306268c3ba86130046266c4cc89730b9a10cc371825b147a178c0058daf0156153c6328bdb05ce23dc19c8ad28c272524011855d0c262e2c2e080f701f603f433389a08fc7098c62488171c3e011234ec25b0526387414c4667934626544c1899b0b9a3f5c12d829305320ad40be4613929226842ae898313461dd40118995133626644b985cd04b6178c309890914e23bd45ed867f0a9e28740058f7703860d7c7ec46138eea2aa444e83390d76220480145e38c0e223a2e6c99912e629644ce8307113a2b5c44b4587886a070c005455d804611365e88a251f9a2f4479087b8872b000c2cf859b07290f3e15d8a5504a6337c14885db1a8e00b21cac2bb005a08e452a8cdf0bb60e32122c95f13362524001859d0af225cc4ca89a30f020cfc1228a810ac61e5c4cf867f0f8e1b145bc83cf079224cc15cc12313090916001859f0b3600b42ce89a312e63c042bc8f27134238f47f38b1b0dca19fc226830c804700cc011899b1292091415c855d202d0ae64af82450aba000c4d0877b072a17041388a55179a3c9c31c86590a3e2e1c15c8e4f0ea6199a1cac0fd01f629ea122c55d000616c42d98395048915765188924848b2a4415d802d1342267c1ac87b70df2082c45e838d070e14741224395872a000a011c99b0046257a259c3671d7d0ffe15f8c26861704341854023800600cc4a483ff00462a045c58be3133e25cc4d1833f18ea15e46f1815f03a5008e4d18fe70e1626844d189990a42)) (q (ReplayFast.packedGroup 6 0x1c414c813702f9199e00888f913b23f744fd40cb8cce032a516cc41145a002401683eb10bd19be3378c4493f700446c6888104b63cfc1db89fb005a01c4256829901961cbc0be82d70269295e1ba88f9002236344ec8a5713423c9c78083b714be0ce401684ad1d8a1aec24380c10a9e2994518ca31134529964b98a61860e252252fc3b704b6220403882990d3a05f401680a3026a12b429c833703ce1cca52bc4e5002128c67c587751bc127ee12081dd03ce0b92384c0290b5a1c224efc1ed02b527665e688f8938b33ec216496b92ba343c2a3419d804e00ac1088df105da0b940ce80a30595032e2f580eb0236151c0658c3a92bb28740de81b3085a002a492c47b158d23e6008867311c700cc00182450b36167c1e789488ce7004415988e30b36167c2f140c981920e3a2f1ca5506960ac42ed838d0e2e081c01642b380220acc2b183228b8f146c5f4892485670c8c2e388e3134600443cd87971e7e283c22a82b312e61f1c4cf44bd931e1f1c4b842b3934606d412d80110b3e166c78088f90a960b6c15984bc8b8f096c00888e30b36178c76985c70ce6182478d48f988f63b4c56345c78022238c2cd825b172224842f1853f0b8d238e008888b83160c8a407ccfb03a9199e28d85e48b8f3b4c33345ad8b0e02a444086668b0f009c01485c6876f02a4013825b06be1a74176881711020b9c0338cfb085a3dd4005858702663bf40e9801d066d062e2b18b1f076e381c1908a0f08b607d42f585e51f9e146c08d40118022062c2d680030fff0d843dc418b80fe00440c5851514a90ab64778759166a3aea0c5c07f055a0044617818b000616bc2d582b10ffd0ab6008818b000601fc2d785ab14aa09c4278865f055a00b23ffc02d0d7308e41a98c0a8ae7007400d86b8886329644cd43df86460b7616187fe847700a401380a90016021c0e3845305b9062e03f834b0316096c1588011196e1c5c2668b91026e05f4103820d05da23e41c64237864a381a0c5c01100fe0ac453e806f06961bfc12d8cb7099a238c47d8de9005a002c21883df0a9a1514051823b0aee116422e8461091e23a42b9823f0cb61cca0a1c069056e050c65b416f846e05bc0d0407f80fe222c54089830316000c2bc880f081e25744cd89a30ec23a024aecf27121229c480389a0901f004403f818b000616ac2d78f910cb6297c278880e917b196c10c488b831601fc5e68c751346282c7a147fd8e4a26620c5c07f03162ee400844119fa60baa1a8c7330e52082c120418b8022222c1a884cd04aa10441558df51dd2077c6fd818a86a3268c45e835100fe17344c1888b133625cc48e8933130a252432289a1060e256c0a48f9286a3222c1a888bd134231ac00884cd107a096c2f1899b12e624744998985129234f40058ae9054614943fe833901b9256e7938c2b122f1a244ce483d84c220f2471c2b511f625aa445cbcd00fd1c964c2850f123909fe160877284330b1c3b9420f84fe266a0ccc9a313361d847b7407f84320044266807f0332222c107872504a60aac6fa8c0508d23ba40988eb88a030d0c24a420f8a2a133403482b70ee6083c2048500911701fc0088219000615e4471851711150f5e1eb8a4891c7066400b807f0432000c2bc8011041e222e4d1897313323dcc4cf899b133a24745368985021a143c44b420f93b201a415b846901190666008819903a314541464199856a01fc0088219000616bc2d5857903a2145c2788015041e18e40cc880f94c20f5e54e8a7a841f00b40b78e0d052d074615a876c833300547b989a313361d84505899f0332267203fc9a30022133403f8515051a08640018e4f1ee616bc4b5820f1416267c0e889651a6626fa0e8c94903a2257a107c515099a01a415b8501041e11a41eb81750015185e21a800a851b0ad4603407f8432000c2bc8011099a01fc727865f051a0adc3b9428d93463dcc505899f18d601844b2895b12ba24b41e6891680ff004410c80030b5e16ac15a807f09e23e0c107c295052e1d5412e825f06d6083c10b8617001501fe15a80110432000c2bc84cd12d61dbc0b7807f0b7a094c53085e306f101fe7b98a0b1346267c4cd895f0f021d8431c84cd0d8a17cc3d3890b116e230403f861d077e23a428089f9051a203a10cc219064516462c889cb127619344c5486381a20162279c54d1c66151a1bcc06d001508667b9888b002213347dd8219134606d44cd87610a2e15cc1bc84bd84b6267c1cd8b7b06720c747748dfb05cd0de62668b91056a23ec25e896b06f112f627983a51d320eca1bcc2b511f613345c8825b0a2a1414037802d048e10ac1d48a0f001604e4175853d17e5091e2a2848f0ace12f210cc8bd111615cc7b9801111c608642bc896b134606d412382ab1705091e1ae825b174e1dbc38b863902be08346d282e505de091c4bd879512f9091e0da82470f2a25444e58edf1275091e0da89c912a6404c3b0861f10c60de210cc4cd1722096c78b83a5001604dc09c892507b63b4c10c82e503ce091a492c65f0ed1238e00884cd1722222c7b982b50ede18e447d896b1e2e0efc1d2800b1bd20ce44cd89a311c6267247dc25b06ba3882471cf650e0122f62088010913b1e7c2318a0e912f174c550895891170d44191486183d605723bbc1ed02b914e60f78336889b01a4571441184b6) (ReplayFast.packedGroup 6 0xeec0058ed70756114c2bb8d7513b6071a123c003019609142668567141e098c1f284fd0a0a14545c089fd048d098e2b38ddb0c0214e2122c4cd143a27f45c840cb8006032c3aa86030c0a002c0558881143a205c50940cb881600ac01480030196194c1ee8ad10902098c12288810596002451a8af71cc50b2e50b8e2513d5091612282638816000c06583dd143a19bc50685410015032e20580030196091c440826307c2002c5068f0b0a760b9c1768c650266074a131c2471e4e000c0568f7313462684799854f173223fc5b88881005600a413184d3081a38941d54263941a002c3ac8a350a762bb417382ed05de069409986370d7628cc6594247800600ac014856714260ef45ff875904c2098c506900f07c2103412340ad98ae02b430940cb8816000c50e85650cde283400583b909161ac416586891d66120c231831901950b2e001840b0aca1ac433783b9143a002c50686891d66120c2318549014600840db82e505961ace0bc8efe8d13150400146738bea2672337c02b0052134c20685448917000c2058565143a002c245831d01971b24065448b8cce1954245466782f20e522a0c1790a262fdc14884870a81159650e86f31b86400a205c003081622044fe840b1102000c2b286130cce194c2f1860b07b22834005875902ee14ec68b87048ccf102c2b286131102199c3378f8507cd19be0018f85141a002c3ac855b0a7628ac38246678006178e2d68cf9005915962058881000615942f186530ed6182c1ec8a0d00161d640bb8705096e25ac4ae80a305ca09cc165460b8c6618bc10a87048bc7178c1f383a109a615122f1c4bb081615943588881000615a426987590a8e0954054802d0916167632a81710c6515a60018a0d00160ee43ac855b0e0a25ac4ae84b70146150c172846315bd159644080030b5a370c005841b8d661bd4016440b8006106c205453990d627f222fc003143a27f2205c40b015a117c2b38a0f0196122a217c6bf1339102e22f8003143a10bc29c865308161d5c269800b02ee1c144ae84b705ca0c7c6d2815c82ef18c40bb81331fb200b229cc003085e287422f84bb0a721d5c26983e70772002c2ad870512d6257425b8543113a36943bb455b8c6e3e740998fd88a7b05e42898bf705221c1415b8d348a731d6412a848b891613164ce8491933e1afc4d1448b9ee62e0a056c567141e284c2b489f5037602b222fc4390005102e3ac85450a8e102c506442f88be1d5c62186a9085e1e7c7f0854888bf1d6459f8a270d561e7a21cc2b518d1106e30089fd10d6159c50e440b874202a41f6c6331be218ba1f5c3a100150ede24384830c5d0e56318848b0c6509161228a1280670b045144003802200cc2ce800306c2341a159c65b0ab502fe15a88fa8123007c2b081d480670044019851114aa00440198599000602fc048415382a6002a05fc599099a38ec5dc8dd30a9a14446ed80bf1b7603ac25685ec8123004401985991116000a019c01111c6004401982b30ce6131432c80910b36106a159c0110066146454482b2870b03bc2f643818bf61992156c643166109165ff8b90847b0104005408f99f610e41c2404184c62afa019c01111f201040198245072a2522020c0110082023c12a8311057609ec1a5831113e60e2408c8dfa811f01041a5808e818312b42cd8731047a0e0467d85ea811f23e40088d8d008203040158027011e0ab21c2c1bd05be2862156c2b10bc629f44408070836708f467d85eb070a1daa060c8f900220104059825b05623cfc53e82911aa6386a059c65b0166156c00a404193b2030402040cb84aa2d5417280a30156077c7b64041808200440658211042e08540d940cb80820d7406541318eea1eac56b8c2a8197032c020802b07da23e40088131092217643b48639055a2e9c2bc8041004e00ac4ec88f90022363412d8f3f134224947dd8ab10532057c1db89cf1362264c4a1887912510ede7c5899d061b1e544cd41318196010401583ed11f200446c683b7055a009c0158d8d04b63cfc4928fbb15620a64106820705ca0bb4098872e855b07046f782ad14463ffc055830c876f1cc4394820504660ab452186b70a72115422f82e51b721d543ab82611cd10ab63528c45077a028c775830c8367096c79f829902eb354c17640cb80820d741568639008200ac1f688f90022363444080cb08160c3447c80111b1a3c0c4408041004e00ac793825b1e7e26840388ac705322e4410681750c160ea4172854505de153c78081b311fa23044cd8a5918d906ce4e386890f21032e01380cb19f606cc119872f05ae3d32156c04111f20ab400843a58bbe1da2186c6b311d2002a156c0271b1a096c79f835d110201c414c820d040e0b94176872b0263028c29c404193b20104060c25500223cfc18682ab15fe37d45c881310559010600888f91b1a27647ee8a57074a1c6c39187210d76199c19c8f271e02096c79f83b7134200b424386e30182153c2b0856519f6010408d80710bda1d9c14a8da1025a04cc0f882ef14610e9600888f913b23f740088d8d04b63cfc1db802d095a0fac397824103ce006c0ee83a487d712b46c683b71e7e096c3378a43145a14e41d2c11b05d617ac29e853b10be2e441d283ea8ccf004447c8d8d13b23f7452b88810cce1c8438480cb19f62ffc12d8f3f1722))))) (q (q (q (ReplayFast.packedGroup 6 0x193c3b586010c0a180c3a981350c9e062c015800b0dd212b44408ec5050e0a241d94091815a000c04386050c0602440c5819c8123000c04386010ea6024409ac23713f90246056818b0006021c30086050c061d4c0d0800b015622042a68339090e120c5e3865502e1021e0568003010e024432786e9095a0edc398872903d233ec2f585e50a92146c0d980ea8123000c05680870122062c5c68009026a07ac0f88fbd0d620d2c119822b1d0e06da119cbff19f507c6130800900060e543b58769025a04cc28c83b90d6208cc1bd837d03e20bac67d80a304560082119c395025a0edc5bb8cfb048908ae21584a683d7000c0568087171a04d40f582330caa1334048818b03aa1524051822b067205c2115c17904c2001438b854108fa08aa0dbc26105ca0b9c0db80a30a86129c01041eb84c233ec29d81b705d607ac3594233971a000c3338086837710bc4cf41a187ca38ea0cec00b069622020b8cef704c5024612384330de6239c50b8cfb0a89021e05680030122193c0ce80870012291c01680a909e613343b4851907ce2c82043c0ad00060244327819d142e08dc00589c502e206ec04383a1034106ee3278233074a2bd20d0c1a10006024432783ed0152096c1af82e68343000c048864f142e02b40ce823702e2002c4e281e705ae0e94399419d8c9e1b7c0a68195101e271426681a0832b06ec3538676812302b40018091171a002409a84cd032a29d411d865307ce09cc0168f2d069a21840ce427384c200240028027069e1c142ad423b8c1606863b4851907cd0676130812d025e067431b4195826a13345c680090006065432983e7012202b40c586551dee098400281a11e5a009c382855b038f0ce413141a1826a13345c680090006065432983e701220984002812d0c6e066c29e4195971a09840488003032a0684796802701521c1417581330c610686130812d025e18c40cec19b05c9065609a8003015a13345c680090122182c1f385190ede00140c5819506320c6c1398d970ac212bc79685e7174610720cac0090c160f9c002819510c23cb401387051b010656130816d1c961c141058c7d033606540ce4135826a2e32048c003015a02440c58ed30b5a106a048ca17000602b40c58091101e06840e38a1d1fe600b416b8cf8838f002c21a802d0dea23ca0d0c5871f4e002a056c003015a17340d087530c0a18044fe80ab143a08dc2a683bb005610ac0e34237815608dc50e41a1800602b4327823b0cce0682065c01d18c502b600181a10056032c3a986030c0a180400580ab143a153422980ad0776071e2bb81c701a636e2056c1a101961d4c00186050c06002c055854d0906121c50e84530c0200ac0568339141e36e46208c2908963b24165865504c50b2e19c863502e6098a065c0ad0696032a123c433048d04d61308f0b0005032e0658f05047606840568339000605e40ea83950caa04d42668263048f1bcc51e413584c23e7c2a2854d07760b8c6ee40cb847609843ac80cb1c0e14ec12340cb815a08ec00182610eb2032c60281a1067205e41ca86550269098e646839a826b323409a424784c2159c5098a0f036e0baa11dc0ad0342285c43f875905c2002a11bc68d10d506e61f68a9d147e18c20d0ced30159066e10b8704826b3dcc1cd40cb84c239840dc81c30f3e281c17540ad815a173444080030c9e27f406586e9072a18bc1f08c9a8197000c32782710b9a000c32780cb04c2291c0bb802d0dbe02a440b82e705da04cc09a801d01a62ea209ac1d3066d032e2e688810006193c09a800b09a605c406583a1010e153437580a30c6215dc103846108b21cb20b8c5450a8e02a41f583ec826b22042f18c450016028c50b8a68819717341dd80030c9e18cc317800b0dd637c426981c701523e7c63282e8815b000c06581a1015a22040cd8dda815b000c06581a11102066c09a8171015a08dc130823b05ce14ec3ac423b9e0a098c4d142378336000c50b800b1c4a08d61f089e8833727f40014171826a000c06581a111023c1411b8171001209840cd865313460f9c131855b05ca0844382419b84c2000c0d083bb02ee1c1463e821105ca0c441234171846e000c06581a1110204d41dd8f331e4e153c782800b0476134c0168f9f02e2194c13e89a313422e6448088ad132a26644cf8a6d1abd05c6782860b07b226744d08b9d11fa22dc0ad817115da3c420b8c2c302e208d40cd4237826a000c06581a10c26178a0d0ca75046d04d60658003143a117c0d085650cde002c50681d50a92028c09a83dd0a8104d670386b1141a3c144d183b904c604d417281b70042118c240847d0c6d098e4d082ef12b623dc52d89951332267c684899c848b0e5409a8e8708c6120423e862e83ab121c24185128343032c7038a1d000607543ab84d3048a002c35882630ca6182c0bb862d0e0a082c25b821112d60b942a183111d0e0c4c200815d05860682131c0cb1c0e091435881d509a6287425d83e70ad109160ea80cb1c0e287400185ad083628520eac0cb143a000c2a28547015207540168245141a3c2c0054247831e0572122c95d1c0e10b41d083130b3a0b947bf86b118a907560658a1d1b8611440ea40cb8006032c2668245048e22043098e2513fa0b2c62b82628597000c06584cd048e22044fe8e25048a184c2f182639c06) (q (ReplayFast.packedGroup 6 0xc742d645b18f5e1cfc3d645ad9d1236921acc2bb08160c9c5488abd15b60d6428c865e86b30d641c487b9019a31fa1acc35b06b2359c1c781e9048516763e5875b0d26307a204c10d0a1e17520c8c27f0a2e02ac6fb80690322102428145998afe2a122c3c32d0f3115de3a6824b049a1f6c66087f90db6187a26ec6bd055911463c184dc873f0c7c5088450867b1ea46508d1a81d31e1c04c8103067a163c02f839f01d115a61248a788acb1d8c680858d194d1586260877f0b1a2daa2adc2b1052f0d5c14b45498cb6299a2a3c3c91b52226a2a2cabd0816150e5fa841a8a83094c15d81d314d614fe0bc84b881570b041298b4b196e03bc055453d8caa094c4008ecd034114ee2f285ed0a73033408d44ff88461b44331409f8a32027a27eccb1121d0c6629a8e151b050c0e1148641093a003c08685d5115222ac419887d16e2061c1fc861b06050bd617a831889df221c4b944bb825a12e6477803502ed073612982ab17162f8c0e98a7b02f207340038ab082db1d4c26984d5001605b464e44b78a9e06f4564843282e309546c4831d0f322a2c7b580c702e112be4d181bd094f300c4ca44a580aa03443ce448b923e269c59d89748907193c1ba44638b4a144427f445f8d2a3752228c79b0d562faa225c06901190fce0a486490d260fca084c555021110ce20289a08813102400b431f8f321e5c18f8bea845b0c1c116442f8caa1daa216c601085719540d0441185c2172a1eac0fb08390c4e18989d4876b0ed401683d5082110762dd81bd0b81106e23085708823129420c433b843a0cec1bb440d890212342f6440b864e1e62200c7990f2e0fb62b5887687d717d43408abb16550f8e35389070e55083637c820c87c33d644a241bd87c2000c0de823900590f862d98baa87bb100c31a43bd8a0e221413e405180a2257a1ddc65516490ee666d865707b2398a1dbc99f12da26821d9cf6b1ed90eae79389a1133e0b844c286471cbd09164ce895f133e0b844c287850c8e09146d143a1907e138a1cfc8571ead0e6e4cc89731292228448e4395954a2f043dc437b9786267a1b2c2f104921e1419d81a9101620121b1c6810f0a1b0c0d48b311de228ea139c25300ce09ca1a7c687044a1c421a6c85909950cde7138ee286330bcc4ff43138f0a17d4599431188d62c4a174c2ab04a63ac2171c9c1129e27c449c42e194da267a123c79b048e1e5a165c995133e26144f6899a814f001c053802c84eb05cc73c427385520a4a131c1071aed091e5fa8d0a848b3bc438740a7814e13ca11ac603046a00b211ec8eb14ba27c211dc6030eb108e61b38e8a846f0974785419f82e6067a119c625052908ae1248e9e841b0d9c3de41f1853a244a0e3cf4b12cd06f62d88aa480471d7401141b786ae0ac464341a182e60ad47058bfc833b19545e541779d7623ba054c04106ca02a208fc973126626141e6891c81970b0447640a9808202a42d88003005a02b637e8bce81573fa408f40a98006010404880a3954a00b2048c3631c89023e22c84b8810f2a9451040418006021c04886030c0a180402080a901fa02b2020c0030082193c138808f00821734001864f0122180430286030eaa021c05185ab13fa00b41ae8eda814717045c5800b091211fc24680ab108e18d40c583bb02e609042ca82d70e59023e00180410c9e024430180870b32166c6a78fdd07ce1bac0bd86348083000c04886010c0a180c3aa804106960ac47e3800b0156062a020c0030122021c051862513fa01042d58f2b18a101060018091014601047b989fd0caa02ac30086050eaa021c5c581c70315010600180910146189432a86010c061d54043859b13fa02ac0168411015600b472d817706ba032c0208817011d05de2b18a0f03ea36ba051c0030122181430187550ea6021c0bb80a30912002c01685c1015613ec2778411008a1dbc13a80cf02860162051c1771ee6000c04886010c0a180c3aa8087014600ac2d5848d001602ac165818a82ef000c04886010c0a180c04385990b36353c1f380a381462a740cd86348147028c01686350016083402040a39fc6084411e4091810e000c048864f0b9a04cc051859f015203f45c88757142e31241768fd702ee0bbc0d286bb1342267405d8a32815b009c0ce40a38006021c048864f0266028c523802c8147028c00180910c9e021c09983ed036e17041f181b9034202b400541b782663f6c375823915ea30d42ee8fc083671dd45a987a682e3077c17540c18f7e308a051c0870006024432781330146291c01680fd01f62fda051c003010e024432781330b9a285c7cf80c10dbe065477780a302e2167c0d94171837205c401640c18006021c0488b5b0c9e04cc0dc80c1001600b4056c0ad008103063278133000e00b40db86eb026a030439841338912123431740918122021c0018b910eae134c266853f171a06f401380fd05da3f5c099870516d106f601681bd05da06e410b865303d70f9c63d41b78b823b5c1f641b381fa06cc0058435103e31941cf41b381f603f43f141a18b8233641f6419d941a062e44782ec82e31bd40e0867d0082185a09ac20b040e18c2060c5d90ed102b610682110c61024604380031f962e440bc8a16810f000c056818b010e1d4c30186050c0202443278135018208dc00540c180161ba40608880826b) (ReplayFast.packedGroup 6 0x25cc0b0852d0a5e088c582437b8e1633ac5df802d0b520dea1ffc659048b0dd450540359e4e282c0978003132e266c036899d179a267c1188c250c760dd454c83ff0a0e261401a89a309662664170854512e61ecc122855d0e1e265446f8517115a2474358810d0a46174a01aca0b1e4e2f341ff8a9906ea266c4cf863b00da309420087c70f8a25cc4cc85c70a2200d2200c98500da266c118899f0006265c4ce87350e7a2654288899905c215fc5b942438ac22652036c06d1e4d08661c4838f0412090a036c06d141621dc6c38c95043201b45058d8710ee325406680d10f321aac09e84010576294c1c78193164910060368a0b10ee1e64351899f1b0e325468186ab0802261432382e101a219fc4b987b309ae24cc5298b970582236448e88331595135e0368a0b10ee361c64a80d1057e094c13d440181a21002250c0d105760ffc52944019416048c42142578ca60dd210cc2531ed5054632a821880db282c79386a90802102c09784a104ae000c4cb899b003e094c3a6875900da24cc0a88e1703ea0dd475486e10cbd05464c2864504a60aac4cc897312be1cec39a8737134631d419f8599159e242c4ca8191123a1c94333800f021a0a8c09e8ad880db007c79386a90e9a04bc12987590eee0aac2008999081625cc4af84a104ae000c5e687b30f0a01b400584d702a2113433347858d52007c70b81f51d5219ec72a86f716ce35240df474d9e4e1aa42008999081625cc097895f0942095c00f87530c0e1824727800b179a1ecc036879708a6385c75486f720022894016406d933e000c4cb899b134615fc19f8bef1bc601b454a44a184ae12843a98a0b07fe393a250cf2714161aa409784a114160ffc12b8f2714161d343c247a983ea19d23c2c2ab158214746fa474d8e9a04bc35484a183ea12823bbc009074e39523a6c65d05562f946fa473f8b5200b239ec7390e6a29dc59b8d728e5b22b434a42579e4e282c0fa82568e5329b42e942578d52102c4b9812f12be1004300801f003a1cf439a87371caa128433d8675000a095c7b681a50d761bc417789a318ea0cfc7cb87a887430e84414419184a60adc65b8df715720642391c2491691105628384148e37095417547158ea619dc243867a8e1b1bcc63047098cee19f422a84368e0b0d7469046f585562bfc0978ee9039a1fc21b5c02900560daa1f6cd8707da340a01cc0390b0d1ba628d82bf0a0e094c25986f51b7e063437446f58caa13642598f0104a6000c32d8639025e0afc53d8295067206345fc88770ad6361c20789a3036a23247aa87b08dd3136432a8003094e196c09782bf1eba074c52481550672016c5f58d87081e1ba446489a28dd3136478089a309c206d4527403584a60afc19384a304f2064c0c68387006a2922259c65b057e17ac2d385a9096600b22f5c4010a362b9c3da87b920021bdc2408bf5158a17ac16b85e78ad6179a372c6c51ae50c165e683048dc709845b38f0a8da32fd43cc46b3954e1aca182c19d06091ade5538a210d671ee47458bb6860b0c140c787b302460b844c289990a9e266c35b86b28d9326144cb8999132a129c13e8ac316ba234a35bc0a9132e0ad43b685070b9622a4452889314b6183c4ca86b706720d842d989a28d6f096c6f482930dfe13b4005860717211ace4cd818f0f660c142a78231133e266409182b5130a0b843b68c250a0e1904387856f91b6172a182c18f015215bc097854f0af225244b98999132e15f42bf85810af6268c4ca87b50f7228840e88c59178a2a9c70a86bb0672261448e899f0f66266c4ce86410d6222ac4588b710fca0d341828c668d631f4424e84088d4f22b46674695934626644cb82e114051a3612982ab1b42009c07c817d03a51a267f4811c8cdf07b40ab46678eae35e230dc8db0e29185e2bf8998882310444cc460b9dae18dc3058a9c8c27064c1c74035806a3512305c0fd175d179e5fa80390d69176632a8a4a889f1b7c00e86a50e5a113c2ec45e38a362a6a0d7c601035d17763b184df1f1e26122ecc60118f117561b487b683bb077412142a9855232da29cc5390bc917366a08a4d1a0109d61b3836904ea00b2101c7a704061eaa2e0c64f0caa04422b6c49d0f96154c72f40f5898203d2231c02d0b4e384a1acc35914950ea62c688f4874b0ad449e433384ca282c25787fb109225cc0f0c26514160bc469e8268822b3744351856b0ada2fac2b1879903ce07841d486e50dc600b41998115189e2522199c563097e129c28885a508c60e9407685ec822b0e7c08a82858492257a08ac6a31ba215ac2b685630f322fac0f381e107521b8c372802d0dbe1aec2e08c4f073e0e9419986390ece196408a867b141610dc1d38759050a268c23189b3111a22fc63641158d4637442b5856d0ac61e645f581e703c20ea437186e5074a00b462781151e7e016208ac6070c12002c41388230bda045407580ed15c90e9639083a4875319e4504872f075212b421b45c19ba22fac351879903c2158c3708ceb0f2e19dc33c856b0c0e10da118c231133d16ce3b085b10b661eaa2ddc2ab04f516ce3bf86c51371118648588931cb104be23080a9025d118618e87990f36118412a80050b663254010870d006e2c2a2d9c01b01a23582097c31d0f321e6c23082551aca078c01083b301a204bc6b045ad84aa))) (q (q (ReplayFast.packedGroup 6 0x1ac0e4cbbf0dce2dfc255802d01fa1eda035c51f094e053c0ae89a50b723234141828b07b2100c1fe873115ea28dc314862d039203fc1dc813b00d6002a145cb6d0626194431a8a830ea62264145804486271c7451b8e6301fe36c414586328507141c01a8339050e0c7435d871d05060efc7318db10c650a0e141896f062626c2141c2831c6d0c761ee873085eb1a8c33f82f48273096c173835f05d616541438a37027218c217ac515130a24cc33989490c9600d40a486111176214c4b981e112bd0a0e3a38a511999053e4b189690f0e26da053c77d0d9e1ec4466838080ff029c3cb879901a61dac3b4814f0042298c0f387330bbe12d420181db037a01fc31982830eb22c8450b40a78f2e1e6406987530ed2053c010887714c6079c399872b18b6177c25a8db30806076c0de807f029a28dc37589fd1046029a0a7c76b01a6007c0a7856b08b20e0c1a8830517b20cc201bc6810c921f1c5988b650e6a1df446b87f71b46126421f874511aa296c2d884711476215c53885210b26148c2bf8529173a00dc0d482d105ea279201bc6810c921f1c59888d9116e17d45b287350c2204f43b1877d11ae1fdc51d81a5168e268401b896112ca144454c403784aa0c7469282eb006e030c2d644a19cce00740668e3e8887009c35c441b84a60a4c53f80ed0d11102e26b87b688032fac1948e40857b0af42fe43cb864e1e721e3c6bb14110f163cd841b0f310f0e19786d0872b0c9c644840b192a1aac25042f389fa2a1213bce151c2e2eb211cc2770949088e3e38b6e81930c9c54586af0e4e032452941db8f2e32b43cc41ab803615c2036c9a30d8a313c4cf4035941600d40368483133d01b601a870b0356088c4d1806d0f6608e41ca81878b4e1cfa036ca0b06ea088c4d181bd132e06ac4b9803500da267431c86530caa26147938a0b184a24cc097822912be0d8c0c386bb0d821ed42bc83c313322c4c1e688df11c2247445687e5168209f42a8824505e6069c0a381da8787088c4d183778f6e1ed407e8ed91765061e036899d0c7200d40d589730caa24cc7938a0b025e257c1b18223134630943298985037a265c39b8bfb11b2235c46f88e110661fdc45687e50d0a368c51d8423034e09144cc8033123a0a8c0078acb030e04f40af82ab1eb909164c281bd132e170c24e8245132a09f459c857b0aaa1a5a122c6b316820ce4749891c844706ac4b9803500da267435f87c7044624345b882450caa30945fd8932868b19346914223835625cc3e3806d133a1afc39a8b6f12be3c9c0978a0a83570d144ca806d133a1c2c11189a30d7e00d439d87350e6e3c9c5058c25025e0aec19385d914962a444af8e95126618e42838985069e266458f851b132e24742c6800f06b21ec4485890910fa224c3fb8b0d078a13842cb8a3b00ba06ac0d489e686b30ce42a0434f9a122414591434580da2674385822313461afc01a87350e6e282c6128cc9168217646698999126626143e28b2311aa296c7028540844701b40de8f271416151401982bb064e2af42f3840a82cb194c138403580da088c1a2835906ee00d44d181650a2a0d5c28041659522282a01ac0350a2a0f0a01ac06d1336088c118899d006a24cc4cf835913321f1432187350006265c2bf8b2b121a2dc41a7899500da267439a87c50afe2cac48588c10e722be41e589090fee1a1448788ad11261cec39b8a5517ca141c48e85650212165c02e816486ef00d411183450562197c3b54079854201ec03c810508850d6650582bb06b214643b6435986b2268c0018997199226542c68223133e266c036899d0e7626146e08fbf12390d6601a82231e4e0d645054345844625cc1e384b70f6626644cd80351266267c321806d133a1cd41bb8cdd123a157446c88e111821f941a28e9302be10022aec99f133a309426e4377896e266401a89330446267c114899b0c8601b41188003132e1cec39c89950af6140419c8a0b1532141c5be83c9130a2f9448e8c2506ee21a45fd45018f721edc80684d7891a107225bc223006a282c259c3751e3a197a1ffcc3f051314442d183690eda1ed41448a3f0a050f1e01a89330446267c4b982291336190c03682310006265c4ce873513461f1c1ff88d9121613747d98b2b16de19fc4d0857f078d0ffe111899f12e6268c3e38035126608a44cd864300da08c40018997133a1cd446086d30786141c1ff89990afe2cac611890d121e24443438b71115a1f942598d23123a2f944c244b38afe1f1c08688970212140474943ff8a32144416543c793320c7c4af422384460f0e54c8a0a844700d40018997133601b44ce82230a2e14444cc8bc5134615fc1e188c3121a25642598c750562282c23482531bea04b40bb43c3844614444cc8003132e3c9c5e289a30afe00d449983ff130a145c48e800f13361914283806d133a1c0458883c70786057c259890b121e244440988ad0fca12dc4b98c750546043403d807d0b9e016c017854f149233046c489491932257a25bcf2704e20ac4505846904a6128c1938ed11d7a1e743448727071d12ce0368a5913461cd439b87b108030ce40e98a0a84471ce4036899d0006265c2838995006a24cc4cd83ff130a191439d83c90752268c39a87371e4e0dec4cc857b0c1e2df444888950d7621b44618a0b02e2349c31084b712be) (ReplayFast.packedGroup 6 0x46c00d815d1526026e04d899a8237046c2f485ed096215d20a7ce670942046a075c511014e1d5c0a785e50bd212b40758ec10f360b9c1074199806a06620a7c5110ed2081c08d814e840f03340a7c5ed095a197a095c3e908fa00a429d40a782560a2426680a70256053c022836104ee037a0fdc2ad19ce21420e3cf3b0a0507162a1824682e33094387414f82562f5c2668433014e04ac7a98e0906c209dc2da899f029e1ed435d899d13421a0c1d541358ef215b2095c4d1099e1ee42db85b508f63e8a094ce0907ca144a06fc2470a860452064c51114a9029e52a84e915cd0206022899e80f315fc4ac406d88462802025c6011aaa1bc45c980fd083a31dc2448512808b0204036804b14aa141c03c80a7008a19643278035130a265c4cd89490be6257c3c3824901923cfc66e8999132a1d941e48e228193029c4cb808112be1e1c03680450cb634f44a4864f133624cc32c8985006a012c52a836d00f218e4385891d0192268c09a837b0a3d0326150800f049217cc3b0846f0ff620c445f88b3109206240b18f3905f20bec11783b10fb1020602580450cb60d2c1928d8880db012c1588a55014e011432d84a3064e03243ce8b17025608e46eb8a491cb60204103404b814e011432c864f0cb618e40368bc519ba012c09782ab1532094c23485070a22268c5ef8985132e24cc4cd897312be24744cc8c7501aa1dfc3b0813d067e003c151810d1e6a1eaa025c0450cb22614022864f1336012c0368bc500f2029c022864f0cb6026e4af89a30ec2071a025c06d19ba2f1403c80a7008a1964327865b0c7236346c4899918ea153c01a89971266266c4b989a3123a252439285f31a7a31ac3bf80d50096003c151810d1712173c45488a7116e204c460886d0bee01ec29780df0aed01b603c80a7008a1964327865b0c7201b46c681711b12266413e8949006a26144cb8933133626542bd860f029217cc1e48b7d11221aec45a812903b6007c0fa84590e5e09041028bbf0cf22962036c95f038a01e405380450cb2193c32d8639132e266c4b989950be61e1c3b28139153201b479f809b133231d44d1833f159d01b64ca891d0a3e0dec0368e83134507664a887651295075e1e488dd11a507160228659130904ae2f08400822b1e645f381da81373b9c56482c100662f1405380450cb6094c5df8a050482076c22c872f0dda07ec800827280f3011432780a70cb2261432d8933094e2f144d187430c72337448e800f00f2026c4a482ab025e2a641298df50a0e144409e899712e6257c63a8999054616640868f348137011432d80a71266129c66e891d054201e4327899b0cb226145e289a30e9e1d0c3a5873b0e9218e44cb8973098e012c4cc8d8d0a22257c3b681e1067e2c0c08a884f1092267452c88b9118621540eb868b0bfe026c7ab404b92e605241508265001e1c2c3c485c30e4a1f242bf810d1b5636242a785cf1152229445b8813109a296c57d861500fa05144ac83b100961a8203cc0a7094e337448e80450cb624cc32c8985001e193c4cd8bc513461d0c3a4863914aa0ac4283851108d2110c103894904720a840a489971332035426484c7025620c443d890900f20614249875504b60974660895f038a0d1c3d886bb14b21a8c33b412b814e265c022865b12660524150864f133619644c2874f0e961cec31c870b0f1222d45478afb0c2a09a413683b1025207640258c2912be1d3c3a586a10fda233c0b0812a80f30a840078811106221ec0c2849302be3c2403c4239803e006c2b88fc4840f128c12980c904722f7a0e4c931126a234c49d41c7932e1e1c09cc95f1266266c4a4856912e5029e022864f000501fe4a48973133224cc4af891d11d62a5c451404580fe2a2c0228d8915921e6c1958bcd0ed2029c28a8d5d02721e8464687a11b5504e65e68045159201fc545879b0656029c6c486af0cfe268c5df8241039225cc4af89491266352c4cd4135978a268a053c0450f362b245e6807f0d462a2c1958d890cfe26744c289330bea25cc4a48b0312bd01ae49682491255011603f86af00d61c7c02287b70ed60df41048bcd048101165e680a700fe1a8c3578989142604e4253806b0e3e00d454580d1018e2c2424183bd056209041048207040a04d431a8d750be21d4c3aa860311320efc0a7804500b6071c3a2895f00c209242e441c7806a32341d0899482731dac1588bcd00d601fc35782410056009c10480a71db627f409a406b8ed60ad403540d58c2e265a035c3750ed2141c3b5807f0d461abc4c4806b02722f14141828501aa071c0fdc02d083a1bbc3da41c78d5e1e8425786a3174e0a6c54580cd018e284c16b854f0cfe0a2c5558369029e1ee43db85790d761c740e3895f002612bc01a82f50eca0c4c4a9892b129a18fc0fd8b7d11660efc3ea8ba48627092419942f5929624d46a58974838f2e9c4da89c912ce071c0fd884885170d6c1c5428582722f143b4876b00fe1abc351898919550a0e62e8a1e827301ac053c07f0d460dd43578a8b018e284c4c482d70cfe09c47b889a31b56096c17382eb067206944cc89970afe266c053899c80d70dd43b5807f1516031c35786a305ae04e40358285129102c6058848a80d701fc35186af05ae2a2c063876b0272322c138837505361da406880cd1426262435682f50a3e)) (q (ReplayFast.packedGroup 6 0x2ba002c005015d01c60028070814f050c29e80a702a508ce01a899b12be08c41db422f85460c0a109c2390f6908364828b14841300ac013841d041907b67a889a083d71e9c4bf8f3083c700d47b741d5962a2cc44b841d181a2385c1b4846281a31ee43db86f9030d02361c7808d071102260688088839b2484425800a837f00b43798ad0811b082475a406980d20adc00b8469015602320cdcdf906c21ee43db85a90b4e37c20bdc32f14a505de55b826881bb03741838c4c82870adc03481430eae2b844f14143856e145c66189e107ca05dc07e817b0eaa050a0bbc6ff02ed05ee28b89e107ca330c07e8143147e097412f860a82ef3b5c27d8bf682b703f40dc401990de21c441b87f50fa600640d68581099220920acc9df02b6007c25a413b8caa0ad409d4155858e146c68c41538caa0ad46048237002a04ee34c8afd03ca056a089c19d0005015628f81c68083146400a401d803a284c02a8113065a01040aa82bf17f20a0412c8ebc808300745098113065a054c02a80030106010201cc32d0ece00e2041c2ab04a608dc0bb87590c4a396a020c055002600745098113065a054c0418563008a000c0de80410276094c3ac89fd1dd22b040e68e5b1bf6147c31583370a9904ee09d801d1426044c19681530106015400181bd00820aac1298ee9046e05dc37f8dfb000e0dac279413b803a284c089832d02a6015400185af0b5600b4155817b1cb6094c11b8176822707bc0de804112be04ec0898083003a158c02a81bd008a3dcc2a78169188e05640e8898505c224744cc839b19d2102209dc08312e5044e041801d0ac601540df4083803a158c02a856714c6284c57781e9056201961c7838701de359a02ac01d0ace284c00181eb056e0194577876d14c630340f181ed03d20e3c1c380830226015409d875706a6248412e8235001504ee3ac84d309aa002c0bc813a80ab1d5402a41538eae134c26a81530765019600e856303d6153c02281bd0082084c4d1827d1ee625cc4ca82e112be32344cc858505e5007602281bd00820074032851b0eda2b74162824680cb019400e81eb04260adc0228003037a01043a9875709a613540058179052a0a44033819b03aa0dac7e58af11e19066e1f3819b1f39019600e800300ca1d64129822e80cb0adc3aa89fd00ca0a54312876a845f01143ac81bd00821e6c1238a63065607d45c24213856e000c0de8041099a30bc28b815100d227840c88773002e0234311892083df06f44d141eb998e000a0e3c2b51a3100760228003037a00740e38041048e0eec26a87970f3607bc3f382131dd1071e00e84d5008a000c0de804115de2fd43cd8a6303ea152c5c28e2f00aa1d620b5c22f133d0156158823304e100760228003037a01040e389fd003a2bbc53a8bf50f362af45c28861180a1d64269800b00aa194c4ca89a30ec605ac11d895e82d71d642698c0502d63f742cd8c7d03d508ee022899f006a0184117c7c513310156138801d808a06f40208247038e011400181bd0082007402a8b8504da08bc11d401d803a2fd478f426d838e000c0de8041170a09b411dc00b09a608ea136c003038e06f40208b850c0a30147ba826d1822166c2cf83d684db000c0de8041170a181460286f4845f0afc4ee41c78f2e011422a86b503de1e6a0dfc1bd008201fc4d1416982d206f4054840e83630b1c2174087810e1ee20cbc64d04521a0418889f082d3065c0b489b6832f1e0c4ce41698f06265a01ec25b06c21ffc3db848d201a1c0c735821103f20bb4190803d015d053e04d89e30eae0adc0a7844d002d053e28b84d1056e112a075c29d115e0c1c1f988fc813701bc04d8998814f0b0c0a7409b814e268c25f89e3099a026c4a4872501d601bc3ab899f0f8a05a435d81bb0d8a266c0cb854f191210ca0cbc9970efe035401a84bf0ea6104445488a7116e21b4296841f0cea28f4751867f12be18c472586390b823b844994169932e1dfc4cf87c501aa0b844c2872502d210444528a5b0f4e1eb43b0833913360ac40bc829082d3267c3e280d5006a153c2198e0712be32243cb8249133a19fc64f899b14ea34f432385f50e1e11ac308414f93c628d42758d1881d7026c03780a71ee613344f180eb0e4a268c0a78973123a0b8406a810d0ba6229452d812b056a266c6f483390b65053e4c289a312e6247406a8933079a267a075c06f1331026e03780a7099a026c4cc80451292260c21989bd0e4a25cc48e89a301aa26841858b748137295427682dd008a01bc05380351346268413882b114fa193c63580bb1e8101be2888a5514de01bc2d085a5005a14444f187570ea6026c32a865b02d203ac3b6819702763f540df81b117d6091a04dc06f0b42169423d80a7099a134426784bf029e193c7d18ed30135053e32f806f0b42169423d84f509a2133c4f18f9d1d962fda075c0a7064501be28880a701d629bc037822f1da60f940e3403792a6251c4aa8037129901be32789e30a222fdc27c806f0a26053c11cc40d090214e2117c64f0a220dac107c14f040f03bc73341f192aa0f847dc892a82571d5c3a9842a8237046c48c81f11229046e08d82a1053e24ba08dc947054624aa075c511099e1db415a812b038e140c03780eb029e011425f80a70a221db415a84cf0256140c03781c701d6053c26689e30ea6) (ReplayFast.packedGroup 6 0x3c744a8811b0292066c681839f05de257c7d5822a8337272c3e381b51dbe27220bac175132d06363418b2282eb267c283851502ea26144d1849d1406229c538859c830f1cb448041758a222662028c51100a2266203fc60104a63012028c511080a1334008851702a60144041837480a3268c499891d12920a843c4843301521f04008805100fe193c138416f8dbe19da07ac77d0d7e368a068c327011a09e2056c29d043a0d0436b833c81470a2459b8ab48133094c2dd406b805e268a021c0c301e500be0218377005e01ac37386fd0df60e2c0c3802d0052081a035c377005e1da403587b9042e02643768721070a00b204cc02f0eda1da402183770b8e197c161820f005208e2035c04306ee061c377802f0eda1da415a865e80870ffc1bb81bd01a2061c37c86fd02d203d41c1806b0086028c4a681d91296130409c406b87fe06f4253817501ea0ddc06881870dde1be41ff806b12ea26ac4d68043047a257a035c17501ea0ddc06881870df21bf40b481bd00d626d44bb87650ad205ba035c06b113e0994017876d05361da431c838301ea0ddc06881870df21bf40b486ef03e615e40de804312be02b4123854f17d614bc29681cb012e02640c6876500da27220c6c265027105d603588cb113e05d4132838301ea0ddc06881870df205a4377857907fe1aec0de892f126a24dc49e893f0982096451d89410086257c123854f160d01ae3af8265005e1db414d87690c720e0c1bb80d1030e1be437e8ba702d21bbc1ff81bd031a052449d8935126e1d942608821008601aa0bac02f0eda0a6c3b4863907060ddc06881870df21bf45d386ef07fe06f447e818d029224d449b84c102e9063642688b70ebe184433f8f33063e1e64682895e82eb23dc3af838306ee03440c386f90dfa2e9c1ff893b126a24f43b2844902df010c4af40f5805e2952068c377005e0344478876d1aba22143dc837f0952383a068c3770f7200bc6ae888503a200bc707900d1e7e084a056c0ad04920342056cf33174e3cf405680d181a2255a056c0f5098202b449b40f5933e03d44e489cd1d2e24ea07ac7650ff622cc47b861115f63e24457892e81a3251c6bd81f0815b26ec4dc8e97136d010e1b0819b0ffe1edc61f82b70b52010a051c02f153100ee3ac88ef0cce00ec75b8d9e805f02b4017836706d2061c05140ad8a222654056895f005e14640de81d106ce05a40c380d1008a1ed435d816f056a1dac2f5863901e905be0178367030e03443da86bb008a07440b480ad12be14640de84b30b2203d601a899b130a265c5d38949049203d2068c02f06ce0da4016818703a20d5c0568519143e0344799895f133e268453880351b8e25ca068c8bf133626141188532815b0d840174087933626744c28641059500be288851b01a200bc04387b707321ee48068043830e169c108825b02ea39aa017ccff01a21e8428884af0a32257c0178043071605a44c2864713361d941e48035133a1c8c4a440438716010c3c4802f0e16034428d81d306ea0aac1298a7b0c7236fc0c6812d0d1a05f401582150f760f3c1194043805e1c2c4af8cff01a21e8428884af006a146428381bd0716010c3b280ad135e274c4dd8991117e231422883c9107e09242718dcb12ad02b601780d10f6e1ee40c385d70bb6082c10a870b03a62d8412340438716266a017c99f01a226740178a73133500be4af8cff01a205a43d08511095e00d428c8507037a170c3b285fb015a05bc14d82ab056225cc4a4824908920bc4424826b132e00bc3228984805f00d44c285fb0eca1fcc46186d3105220fc021888d0792234c19883a10b1e00bc5d0416f8c3233fc288851b015a05fc022895f0f4212bc3b5863902de25240e9825314f612ec6fa416f8bf61d9401a8449134222cc71840ad8a32146c00a83a91266196c0b780ac87530ad4499439997a202b21c5ce8b015b061c3dc4087810e02b40c343838a320a321bec65515590cc600788bf06610dee5e88bc91761027e04f80b281e303c45e48d8286d71d8c61e43638a260de414786030c6d0d6e26085531862137a1a9c2b114f90d461ab81d2869b12e46d042a589ee0a941a58a7d13e603ce1a680f300090d367d680f3015d0cce0d783e319c109762c983430f55054e29e8152809730e402541a18caa068419984e504ba094c00a813a868f0aac1298179052229241a2c0f900e107363268b96826707346e184350266207c20e43378b122062185c647093a35dc18587190d9a1fd422f4333814210b2198c6d3066101a628b8068827b04f46e443318a1a0f24260876510f62244271858b00be0fda197c51d08810cb61cc89ee864b14543298ac0863b0d0c5f843138b1236f20ebc5f303ad060e3af8182821f1dd408743118fa20d32185c7d109950c0e3a2857681bb1d7406e422d8eba08b2034c14300d107ee3e881fa807b06f401e41778eba05da0ebc76503ad0bce3e482f285f717ec1d4422f8fa208ba17cc7b308ad0bd63e78792858f336c4fc42ad8c920d8a154c035165d0a2e3e38b6485131d8437242858bf613fa141c7631aa10a063e4859882db13340b642738fa20d12136c63b1481097e4f187a284b31d743e6423b84b61c1211ac2530551028632b8cda80af10a400e400b8142002a01dc03b001500fe01f800a800f001c02b40af800e)))) (q (q (q (ReplayFast.packedGroup 6 0x2abc2ff828505fd0c7612e820313c90c6e66189e10af20efc7f887a685ff1f5c439409f85fe027c47842ff86ae00bc280412d96ce212a062c12d02f9026606280f280870bbc17b809912be0d84555804314f509ee4cc899504ab16142bd81d5934606f44cb4063801e0cec40680628303075458a893080331e0c35e8c6f0702126c3888019030108165f2865f191506de3cc8bf5078905be01782370409030e1588a7d069605bc76740af8eb61a4c1148d2a809f0bbc18d83c71b25001612a827b04f2077c38d81b71bf6030c00280af009d0bee4d18169137a0e7c4d942458f821d6c4eb40df8f8a037c5a282fe846f011415d832703e6361c06683c482eb05d454c413b846e04ea05bc7630f861dd405682451a2202dc3fa40f786c22efc21380fb01ee1a7204fc3190a6a00bc1ab809e85a300bc022835715ce29543db8501177613c410a855a82cf2d9c2de407d8ff220bc0b3407b87920bea031c10d054601ec031807c835306a4036c1a700d9064e076829281a327344df89231276303c4bd40a1808a0aac0d180a103260342167ccdb16510b2e35d86c50f6e268a13ac8db16290836106807884df1d7c4a94259893a15bc58a42478c36174a0f8c10d18e2173c21e846703e108e63b082950526057c11c42458d221a3c3f4423f8d8a2a8c667423d806a307a11cc3391f1a377a119cdb7134108c648b878a82e70e4c2298172845729240e98f3f068908963b5876d0a2a197a10cc67d090a1c22102c1bd0a8907ce193821903d2161a0eec20503b907a61c781e9043107be15587570ea600ec1a641b78052056a092c0b3024903f637886010c5e07cc07e41a584b63a120d1c253064e3c520b7c7eb01e505663008ec70c6d0496161823f0cb615245ec81a3025a0562073c0e7004229c43bd82fd0eba1e2416489a3005e10cc3c88b430cfe245c6ca882d15aa1b8418c8ea70f6e107423f8485024a394a073c02103dd027e3db81b70dee0f52010c09f0042000c3d08a7105fa1e2416480bb1b3a19fc023895b133e180436f864f066619da04fc0e70042000c5478a7104ca011c4cf864f054e027c045c91d01160a8449940e782de25ca010c16f12e60ac4010408b99a228e2010ca710042011c584899e808f1efc7974021933605bc3d0877b0eba092407387610be622344b98997094e2a3c53882fd0eba0924132899f00422d0c05d85111aae34f44998b9f04de0a84023808b123900862538857151e1dec17e875d0f12092413282c90866149c02882d11aae0ce469e89330042332c5cf416f90ae29c43bd875d049228bc19f8cf70cfe0b3c42081a50456245c0b7899b00061d842f98225132d05be300816e845729c43bd88af133d0896293888c834318040d0400780b2001c3ef8cdb0525085e7fa879684273f1c7da829282e700243048172841f336c3ac420b99a60c8a0f3c3750ca60c8a0f2c1630db60d046d641d183a2146454841d19496194c0018323064e0e541e183c4833700d44cf899d191a30b208cc8c91329034e14a8de51b41033e47e88b71dc101ee08682a300f500ee1558253068e00ea010c2a7058a04641c68389066a079c01080d3019e17bc0fe8413002d05ce33b867b090e10da01bcd5d1a9e194c4af899f053600d428c819b0ec225cc01a86c5006e1f1c19f8b6f0222244449587e5197100de1778d0312e60cfc17880371255056e76982e481df017c02e89e681430aec1938387071e03bc6b5811c812309d415a80a117f900ae0158027083a024207ec7b502b61eda01cc4c503a200e435d80fc810b071c1be817303ca147c3aa8085164d03f63da87b706ce03f43b5802d050e122431a42078d0630720f2c69906fa05cc15a8afd0eaa0a440f28d3883e712243da41f18a1e27fc3f041d99b8a0a020a3c763063a29342cb41038686040c76a40df8c9a089434d8b1880e31fbc6804039837600e2035c02f003a151201cc6bb134601ac2ea87b70f6a00745de8357177600b4232803917ca267c4cb802f133226140e886550d761ed42bc802f0c721ecc24e802f04fa00d4612899d126625cc5cb85f50d86065c46c88df11c2252445b88ad0fca18442a88147048900e635d806b177a1edc1b087b517760d5c01c812301bd00e603586bb0f6e0d844af87b5177a2eec1ab83390baa00bc0ec865303e20aac54c83c3007237d40ab8dd700e229220f8cd7b02361d7c12481f113a224f44be8537029208a41788e9e83e3267c35e893b047a25ea0ecc7b5177a1edc1b08bbb06ae037e017801d0a3e2a6406f40d184a6106c06883550d1101ae03581ef03b201ac0de81f080d701ac4ce41f1837627520e5c5531be615fc353890080d726840e88655126617d40e5898500d6124401781d102d207c44cf8999132e154c3e5859d171e24040a488ad1672252448e8b41132907c635d899f0d821b0c4cb8de712be07cc01a81f083e700bc283850f152207cc4a741f1805e186431c81f1133107ce1508e9683e3003c3e5849d0aa62d8c47e890110fa22b41fc83fb1672333c1c881f107a5076635f899e80d7267c0ec899d0d7e01aa0ecc99f03a2072c32a8639133224cc7a98f3302d226840ec897283e3160443a41d9855223fc5b88a6d172d0746118899a8397267c4ce86530d7a266a0dac8a70821066e4bd89cb051a24ec11487c71e7e) (ReplayFast.packedGroup 6 0x6de0228039034604bc00c81f080b304bc0a78b9100321e2401b81a300d202a412d8a1b107a181c1bc879903b60c840fa80591e520b6c16f82991a5e19e20c0c12f029e2e443c48037008a02a412d867f03020b5c0db83c50cda20aa0c0c2170032068c0978045007206040f8c6b7039f069c5c14181808a1e2401b803902d2006457681a3025e02a44cb81e51336268c0d38761039e15fc73d8181133d02fe41e8607059d006605f8789006e0c140ce801903cb085c01e4019833a02fc3c48037060a02a410b8018833f17344ca40bf979a02fa0c7c7610ef20c1c5ba81b3169e23dc36c810b14b600041b787aa817f063c05f82b503ca00bc19181c70caa067c272804083cb26844cf8693031e07b405489970ef20ad401a84330f1623f448088b71126230445681e5085e0c8a0f2c9a1133202a42198693031e25cc15a803504b60d8421c899b0be618ec71583ad03ca1d944ca8c091ce22614358891c83cb0ad412d83610526016c21c899b1bf2057c4cc818f12e602fc05489970c3e188435d83bf1d5e15e45dd83d50d92265423f865d082a34fa00cc789006e26640228039034e068c01a899713461dfc2bf8973133e26744cd8c250c7625643b0820d0f2a308c1f5890b121224340fb8227116e21b43fb8b710bf200620e7c9c312f2253c4e08edf1271069e3c48037034631d201ec045007906064868b71121622dc0c082e281a7094c069417f8c1237aa0bccc8f154a2ed20adc9e303861c5207dc48d1d1e16fa04ec357052e03ec04e412784a6180409389e302f2070c386815a828f0abc12d821281e70b94176832101e5026612d8211042a08ec1728099053102f605e8808828309847f540b58f06223412881a680471dfc5ba8ab3060e05dc67282670e9e1d14125852f0a5a06cc05a8473004500666378285084a006205cc775115223f448580b90b961e2c3c7810f088e0c3a093c6011f3d02762058ae6809b252411a8994806301f401b40018eea0c74401881b19ee240445688f710b623f442687ab0686080c183875d00460004125809d04d609a4298804d028207c2011ccf711ee216c3ba87ab0686080c183831d0ff2206c467852f0062008c126809c820329341b5407d805e268c4cd800312e61f0c3ba875d0f120c8c0e782b3123a05fc2f9802f13461d846ac85070a3214444c28995094e046431e814702020f240eb8d9116660804093807c839f1e2401783230006265c0f985570ab2268c4cd876112e60c1c3e187750eba09944998d3d1aba2bac14e81e5061226143ee87e9100e073c485884d0a4a37fa0e7c76104ba073c3fa41f3805e268c4cd87610006265c4b983070f861dd43ae82650f1233dc47e88f7116e224c4608a5b04ba073c1918d5d130a18f40f98d59126634f414e81770bee0c0a0f9c02f1346141c2888dcf1329020e1a381ef0105030e158834b01860a4c148831501e63f5c11d817c83431f3c41a41538caa00e41188b450f9618e448b818082530ba45dd81531c121bec09441538556094c0958a7b0a7e074a094ce0902520f944f183630a09027e158876b0246196404f413b8d0604d207bc0f70ffd04ae095814302a5038652d885b0f561e9c101852d0a5e03842398348806300c405a809c822301fc00140f58bb2000a053cde705621ffc0d28a7d091a386202ac0a700a9021e1808c96810304ac09d4037934200dc04381f301ea02044a4895f07da2a642888375005e268c19f899d191a265414586e9126503d604381f3134200dc040895f005e268c02281a1007200744cb8111174e31ac01a87c704921e0411183d11216242441087f70a5603d44ce4111805e00744cb803513461f1c124833f008a08e43b1860d022200942fa83a5085d08e60228039005e268c3e3826506da2dec4ca865514dd06864af8239006a00bc4d187c71e7e01144c28995191a3e3c08881a1005e268c001899b0ac2265a11cc035005e268c3e382f10492099419f85110eda0a6c15a8d3d130224ca040c081134107ce01789a10152265c1cf812f010e00dc4d185c304b607cc11c802f0152265c022839f007204bc1b689a3133e1f1c5bd82b5085e1db44cd85070a22090a11cc045007205a41b6898f131a12f45a38931056a10bc3b6898b0a0e261c2c6856500b608e20f9c0450c722f2c57640879342021c4b981a381520c5c0614087934200dc4b980871992292c54882bb1e7e01140d189950dd2197c0f983470bc219bc1e54087805e015c4d1895f0f02252412480870192129a043c24f104e26742fa8045133e00d4222888d126622fc1618a750eda1444043424f805e032464641a7918e1fec3318665049e109421081a713ed06b601c8b7a806f14643b4865d12662684022899f008a00dc01c851914aa3c743b4865d1ab600bc4d181ad139225f44a9826f0ec21f1c7d784750cfe0c7a01bc51914aa3c743b4865d0eda356c001802f13460e7c01b41ad8a32295478e87690c7200bc6ad800305f6265c1f889a30b860cc417f824b049a09244af831f0cfe1afc4f888b3116a231c46b80f51476108c21284210fae1f6c444883b093e06b438943318d7e251c3e38b4685ff00bc4d186bf0a3229546ad82ff12f61f1c76f42ff805e268c35f85190ed218e46ad800305f6265c1f887610d0227c422288b30982131c2648a45118e)) (q (ReplayFast.packedGroup 6 0x6ca02ec99906da1de401a80690ffa24740868b4f0b9e0c1c452894914b6120c03c899a8053002c4d08001005a268c4ce80a9132e00d4164897301920ac469b81a5086603540af805900521d0c616899f04e22c2431c830c80b3334c5dc8322805324744cc899d006a2614014803d933e1a0c0e5402992e60ac40148b0918d500b64d187c3017603244b940019346002c4d0899d003202a44cb82c9094e2654000802d0f861efc4b9899f04e2295467e86390c9e141c4c2807b133500b616480a90032002c00089a1191a26544d18119133a24cc01e8949054a00b44b981e7133e08a44c286830c9a030201ec2c90152265c00c800b1342129c4d18119000200f46468995133a24cc02c899f0506242c45b89f080b302a44cb800b1342156400c89330ef20b246ae8f3f130a24747c7800f0542016403885650b9a340436b86d501b622441a48a71016e27ba02cc0a9132e26842ac8557003224cc01a805b00ba017c02c835312e501663bc80b713de23f447b884d1126296c2368cbb1cda0c7201ecc8d132a268c4ce89330ef200d40cd80291aba3cfc4c2891d1f1e0a8c0168949015a33dc47e88f71126296c42d846d19761384011813f01dd00b679f8d5d130a3e3c4ce848305560dd4069899b086218e402d87408003268464689a30232129c4ce8933132e00d421989990176066c01480011292120c2188b5080531de401a80e111ee08c2000cc2d0ef233dc183829d11ee06cc52d885b0daa0004297852d00460c7404a8425027e1f5a005c00b008a1e2401b8039034604bc00c87b31705004e05486e2801702a400581a3025e011400c8997011e004c014802d0f6e268c0d38f01133e0fc44cd8995007a242c144402d803204bc0d18789006e0fc40548045132e0ce41b089a3034e2694780877f00b21eaa014c789006e0114054899704fa00a419c8361005a268c0d38995011230647834029808a1e2401b80a904b61edc4d181a708ee265c4ca877f04fa159402d829902be267c051899a802702a4005812d011e00a43c4803700321aec04c817d002600b438b82b70a3e1da2016c789006e02a4253833906c2268c0d389a508c216c2009c0190152002c096808f013205f4014825b0cd6004c07980a50eb20d7c5f6802d090210641ce8af7042d02661ae809881e719a43038019005219ac009800b0f1200dc35d80a9025a023c0d1804502fa029419c835f06c22fb401689a3034e269424085b10832244457b87e50f3e031e17782f8814b096c14c80a901320064014866b0026023c005804504b6354c0798fd705ce19c45078759007e11ec1da87ff1d1d023e01480a900161e2401b81a3132e096c50d860116ce031c07e89a3034e16e43bf808f198e3be405286bb01f2016c2b2899481f3068c3c480370052096c50d86010152002c5b380c701fa16e44d1808f198e029400c82990c5a085c07d8a0f08b2117473140a584b638e43178ad107b2029401f82e701fe0c84090408f8f1200dc0548b670346011400c89970f42069c4d285b9011e0adc4cf811f1331023e12d808f0525031e054800b0c0200a43c48037132e0ce41af835d06c206e40df89a3034e1bcc13e862f077e2654044c1011a8100a6054800b0f1200dc0228019132e096c0148a1b0c02194c5b38017042e031c15b814106be0d741b0802d1346069c2dc86f3011e03e41e280cd0111050610b860104b60a4407d862701f1031e005802904b6085c3c480370ca609f430080a9132e147c4ca876d018e35544d181a70efe03ec07c86bb0c4e35342b240fb98960f1207cca0f14221ea2063c0a9094e1e2401b899706720d7c1ae8361050e00b44d181a7134a1bcc6a08d6312160efc44985dc811f09f4300825b007e0e8c1d3808f00ce0564763828f0cea084c3548f60811f016c3bf89951aa6391c2b280f90d760b9c5088674805300a430386090ea6011400c8789006e04bc054825b040a085c431808f1f5a03ec1738321018d03ee02d800b0f1200dc77c80a9132e0ce41b089a3034e067a063c2170f1200dc054857108b23254177801900521d4c3048607025e01141028863011e2bdc009800b0be2197c31c81a304b603cc0a086710ece1edc20b8f01077e031c43382f8818f0114460899b133e0b2c30e408f842e096c79480c713ea32542b882db05be07d414c8679013205f2014c0450032197c1f880a900161e2401b81a3025e265c12d875916ce00a410b808f06720d844d181a71e021dfc07d408f84b60a6468f817d13ea07046ba40298152002c5b380450032197c3c48037007e0e8c1ce814902820adc3b38e9d1c8e105c10b8029011d0526054800b16ce00fc022801906be08147234141803202a412d80f30e2e07040be40fb93520166485899f133600f64b98933129226540a48182804f25cc499899f13322614117891c8017068c097804500320164669800b007200f2005c0590a2a334c3c48037025e011400c80a9001603ec5c8883d0c0e097c1bc82c707b60504013835f014a1a720a0c789006e00b470b85be81f701140ad89e3038605fc769817301320794383400b8d5628440ae800b0ea6278c26781c30282304c76981f9051e0f6c28180fb0431002e50889f504b62e4441e86070cda002c1754059836e060402c41b78032068c0978045007206dc01ec03d039d) (ReplayFast.packedGroup 6 0x1043b189a30362012c01c87b312e624cc4c282e1184a08a41398247007e235a020c04500321ecc4b984d903620064065827d008a267c01e84a7132e00cc12a800112be010439488a7114a21b452d88250502010c02589a2808313640d88045133e032c01e84a7132e00cc0858041008700d4000895f007224cc4c2899d184a09cc2fa88d7016a2352020c01909b2032c13e8045133e00cc12a800112be361c025854f134629b4179403f8fee041c08589970f0e24cc4ce8a3b1b460ab4036403d806609540de89a309061d8c01e899f134600d4000895f134225cc3498b1a807b394400e403380322662011c1bd1336009c2c8801900d2008c13b8039007619fc4cc81fb10d200ca01dc01900020452019c03312e600ec00c8069129200044af82f1196900ee01380190f6500ce013803185560892016c2290002257c74988e506720cfc17781d313462c5c1f780c4804f266c02289a10043136400c800112be00d44b98999105a24cc0018985186e191441a88fd1202240c409887d115a1f94034891d0ffa0a8c007849301ca018a00cc019004e25ca00cc02f134600044af8973067e00640108949057e10bc01789a30006266c4cb802d0a0e144428c8995130a0f24044402d806e1e240178d590645008600c8973006200840aa891c804300dc000895f005e268c01088650caa0bdc19f8073053e0dc410d81c700822cb200cc00112be00bc4d1803712e624cc0168949006200844328a9f133e00642f1891c803300dc000895f12e624cc0168949005e268c0108865153e267c6ae8985067e0bdc14e8371043a0dcc4848891049200c43bd8103003232344ca847901ba08b428687f9027e012403a83c10fb500b601b89330002257c4b982f7005e268c19f877b00662474151803b006e00b4288805e805b24cc4b9802d05463cfc48e402d806e24cc000895f12e60bdc01789a3067e1dec0168483007702bc4cf402d806e25cc79f82ab132a00bc000895f13460cfc3c4800301a6265c02d85cd0646141c02f402b8c260232013c02f006e1f0c4d140238ffa10cc013899a8033193c5374013908a1e92005c4c109b61382003c0ed02390016538823c800302a401a82c90016268400989a300460464646800706da1f0c002802b133600044a4830700fa00b421986c503650006015800501520004011812d0032096c155834c805b26844cd87c306da04644cb803500fa10cc4cc8ef9031d00ae00280131346002c4d080070f860db405480010046323408c84a70cc2006449989970ef200d430c860100561c2c24186df032a193c4a48e390c5e0c1c120844f1c9a19d433f89ef02620cb447b83430c961b744c28d5d086500ae4d08779133e00ec01e40058026268c00589a1000e1f0c0548001004632344ca8119094e006449989970ef200d415b802b0c0223b44c2802d133e08a4326803d000a1a4c177804f0f1a0b6447e88ff14f6224c5b8805b09ce07341fa84e0807b00f4499402d8ef2120c67885e30c9e25242838999029a0efc1ad402b856e004c4d1800b1342001c3e180a90002008c09680191266265c3bc825b1b42019c3ef86070eb20e9c19184c31cfe065433a8aeb02ae19fc352832d1b362522003c0a90002006412d8973018602a40008023025a002c4b982b114fa00ac3ef825b0c0e1d641d183a716be0d2c152801300322c2447681471d8e005c33a88f30ae6116c003848f03fa16e2015c973056229f40d2834b01520004011812d0032096c6a9823b05da05f450d8b09007e077472380ed0719008e009800100160064054825b004625cc1588d3700b20a9404d8b91143602fa011c013001626841b680230a22017c1918023001626841b6851100be096c000802b1e7e267c00c89330556329411480a9132e1de401a8a1b0c02049c33381df0d26013a015c36d129200c40a18cd300de286a011c00b1342004c01689a3003224cc0548997006a10cc06a802b12920a7467b88f714b6216c69e80228057002c0098001003202a4155802909062a6428b80d309da393a014c1751341004e00589a10152265c3bc8019005e029c1b0843312e620b4009899f0056240c3f2802909b201744a4804d00860be202ec97301d624ca014c0a9001626840178433014e25cc416802b0002004c4cf8361003224cc4cb8779025a0824014817d03a600f607589488057265c3bc803516ea1e3c02189488053002c4d0802f04f6265405484a70026267c0538973133210cc4cb8779003223dc480890310b622b43f2852f1586024c4c28aab198e031a009c3610055000600c800b134224cc054825b000200bc0538361086625cc41680290026267c015ca7301ed004e017827b0152129c4cc899d132e1de401a8683040e23fc47b8b7110b61374297899b012600ac009818a805300bc053882d12e626644ce8019126602a44cb8779006a0dec4cf80390d06081c47f8b7104e613744c28cd31335000600c800b134224cc05489970ef2096c4d18001005a00a41b6803d0a22017c105805c80bf2a6c54c807d129101764c2899d006a267c0dd8f3f0d061934114891d166234b460088d912920bbc41982ab027a09e201ec9a3134226744cb80350866266406a805f0ec2266c0a18cd3123a261402e803c80bf268c4ce8035185a267c02e8cd30a2a19642188ac114c2))) (q (q (ReplayFast.packedGroup 6 0x44cf87b3130a145414681e3003709dc0d6400d80220064000895f003a09240068003132e129c3c3801b132a266c21d8765004e26141cb8138804f266c3b2800112be000c4cb8787006a00cc1e4850902962cca00dc01700321ecc4b989950002257c00e82f100323be40068003132e1e1c2538249006a005c0198255133e266c48e814b0eca043414f80e90ea21fcc410863b10a61f9445c88c3115209ac0ff826d0179003600b80330032006c4cf899504aa003428f81c7023d0036019801b130a25cc00b8019133e0074000800d036224cc0cb804b13390036019899504aa006c4c28973002e00643d9899f05c209f400e8035002200044af89a3191a35bc2e08a85010a242c486890f0d7621f45b888ad0102220c19b800d0c8e126c2c1830a8037007401980190002257c6638027132e06f44d18c7512e6265448e82f10035009e29086530002257c00e8249006a005c0198019198e3be4013854f086625cc4ca8555133e1ecc21d891d05e20434074801b1346024407e8797126632d401c899d0cfe08a4433824706ca21340a28494804f00646638ef90a42194c00e8017006600044af899f0f6625cc4ca843b123a0bc4086801b0b9e268c458809115190076008894880371e0419f8ca2802f005c00d8b09008a268401981bd132e154c15b8bd30081006e00080110032006c6d5801918ea268c00b804513420044000895f129225cc64680e7067e050c432839a8037268c00b801b0ec604ac4ca401b803231d44d18045134200044af877b002200cc4a4897301ce0cfc43289090b8a228c5428aa90af2338a00bc0451342004400c800112be00d44a48003086620b44b98835049223f4426801b123a0a7c00b8d5903c1005e02289a112e600cc00c8011129220b400184330002257c01a883511fa21344cd8997002e268c00d891d021a3e943bd8507169e15e47a7401b8002257c02289a101ce2244001801b0a2e1474253843b1cb1006e000895f00ee402200bc57f0059004601980190002257c00b80110582006c02284c3134220b401a80030866266c4c28973106a265c47e88930c1e265445e80268037005c008801d003600e4008899f002e0064001899b130a2e9c3208b41130a09f4253899508762072010c03500722684799813513090046008801b0062044c4cb8017174e00e40108169006600044af8973007e15f42c080430aaa266c4c2899d133e18f434083111de200f2021c019002e006c0108031006625cc01c87b313362614170899d123a267c204863d0d0209d201fc011004200c400d811300661c9401f8b250c7200e400c80430a9e1e5c3d982e1123a267c33f870f021a237c4568728808700440108031003600cc3928b250c7200e400c87b3130a26744cf868104b100fe4cb8033003226840f68f33086600140da403197b20042016c761110d004600b8021005a009c01889a1006600440de89970aa60102008c01700360084018802d004e268c00c8c751e0200040b4827b1d02004401f4031808a00b6010801700322a64018851e8043008400b80190021008609182ab0036005c0198019133a25cc48e89330086011401c899f0f661a045fd88690059006e00b800300360064024804d008a2684219804113362f64010404d80920aac00b801b00320134027c76d04ee147a026c003132e00cc00c800112be268c63a857f0e4a1e1c4b9899b123a267c19f8761021a1ca455087aa8093005c00d80490246000c0b381ef1c9d012600d801700060aac0218045181200c2021c035003200044af89a1086620b44b982f7106a240c3f2804118122cf432c82f8808300d400c882d0002257c4b98835120222b4019891d021a3be413d85ce807f268401989970aa6005c78089a30002257c00c827b01a22424538803f0eb620d4493850b12e900fe48887e5121e22b448588930aa602c4260860f0392246c166897080370b0400b801b098600761cb8ada8037006c0de8661002e006400e8045133e2d046c3854f133625cc21d86c8803b00d4000895f037a265c3c38017006600644d08433105a266c4b9898505ee20d447e88ff11ee240445b889316e22154456860f132a09fc01086390cb6267c170814b163a088465786931b6a2c3c35d86c716320ebc00e85d10af216043de89e51aee0ce441c809701c60b4a00ec10b04c5006e00d80331346005c00189970afe0e5c00c800112be06447808035094e007402289a1086613ba00ec0191e0200cc4d1857f0002257c3c08c7508c207aa00dc9a30582005c00c8001003a3c0400189a5007e006c727816713ea1d4c68f868d102a074a01fc0190002257c4d08433006a13ba00ec0010032064200dc01b00a605ea00bc017008a267c01f8b41007e005c021801d132e0eec02081291345010601f8325008200ca021c3bb007e01fc4cb8325006630e44d180418afe047a01ec6650352198a014c08306e9005e01e8995008200641ba8655002e02ac094804109060dd401a81ed134200044af877b006600a454c8051133e01fc0a9404199a600fe4ca803d80660064000895f006a00f44cb803f134210cc2418973133e1ecc17b81a11202240c45687e516722614065819d05f100fe022899f04ae136400c803f0066095428f8d99023d00fe02284d9007a00cc12a80190002257c065899f04fa) (ReplayFast.packedGroup 6 0xac15e4005933e004c00389a11b2a26643498015132a00444d181bd132e10cc002800a8023268400a8995002609ec00383f104fa267c349864705c226646ca803500120034008800112be1e845ac87630d9a1afc365801701ea24cc06f8019185633bc1228087106e1fd4554890b1212243c45b889310ae22b465d85d301ae036416984e101c6125a00cc763000e0044000895f11ee240452d88ad0f56220c16a8c96802f004c00383f1002a09f44cf89a10d26266400881870551005666e800f800e0fc400987fd006a003400482bb04ca0db4008800112be266448e800f008a292c5ec8b091342052c31c89330006266c2028997002a268c05d80d50ec22e2405c88b711822c3c2af8163002e23dc4808a5b115a1eac0848c96802f0044000895f19da2f544ff87ab13ca243c4568312802b003c009800707e200340048a9101e2147a007c013133200d4004800707e200344cf800f134606f44cb8a911496147c31c83190072267409d806b1341003e0098009001a003c4d080a11495003e009816b000e267c48e8999006a003c4cb86930395003e009816b000e0fc4170899f123a26643fe8035001a002415d800112be000c00a890b12122434487887d14e22dc44568cef002e09ec4ca851f0ba636643b78105126618e40078583043e1fd200bc00300262664004800702220eec4ce818d12650056001801302d6001c4cf8999001a002415d801502220eec4ce89330d06193459182531bb2235a00ac7a100260034004800707e2004413d8c8d0a3e1eac6cc83588027004c004800d1f7e332401480150012094c009800d1f7e0aec1a640158012094c0068fbf19920aec6f2822a802700dc3c4800d0012292c017865507bd002600b8001002600dc01789a3002a267c3df800d001229d40f140178026093c0064013802a00d4004800707e20034000895f0032268c009805714ea265c00d8c2f0ffa0074030899f056209c431c8999093a15fc4a48933123a34f4150800f002e22a446c85cb0a9e322401c8170802f1d1445b8833109a3b840c482690cfe086c1778016803b00644d1801502d5006e004800d14ea005400c89a30002257c4cf8035129226644998c8d0f8a0092009c0191346005401a8009000e0fc4000895f13423c144a4899f05c2266407388a71212004c13e8c8d04f61a540f185c1165632440b6899d0a9e18040994013800e0fc4004800d0026054402a4013802a26844cf894900323c144d180070002257c0f189330c9a004a00cc00d00120ac46c28018802b006c004800707e200345848a9b058a147c0788014803701144d0800d0012193c153891d000e006c499800f12920a84000895f01ce20c469e808b0c960614427815f117206bc119899c8037001c1f880b30019005602289a1001200344a4801b0c9e1dc405d800112be0bf4124800707e2004400a891d024a147c0288d3d12660a840bb401b8562003200cc00d04e20d5c0bc87b70c4e027200bc0650f39004e0238693019d0026001800707e200344cb80090b8625244cd80130032005c2bf89a3063218f45e2899f05a2008200cc009001a141c00383f108821c9200bc0090b862524009899b000e0034000895f0032268407388d7002e0c644ce8be101e2267a00bc9491342002400b899a8033170c009899b000e00340088045185e267c48e8019063232244d1854f0ec21f1411f4019808a267c003899b0c7a265c4ce8039184a00644d187c504190066168800c802f00044af80e7114e170c00383f1001a268c34a876105ba005a009c00112be09244cd8035000e0fc400884a7132a09f421d88d30eca22440a5888c8017229c59c4009801226644cd8511001a001c1f88013133e355c42e8aeb0015004e01b8789005e1c2c191400b923a00044af80371292039c41882fd049200d401789a30ec200344cb800706da00444cf8d57029624cc0458d3d001e0a84424818511a21fec0b0869f119e004a004c9991292266c4cb802f13462654000895f006e039c4488007001a373c42e8f8e800f2614003800d05621dac52a86530a2a027a003c123001a09c400c801b1e020074001800d0cb20c8c3c4832f14aa00dc20389a50046002c00f832906563ab40038d3100122d9c09b820e800f00341588293000e2d8200fc789006e0034158801f19121e740f48bf5023a0d540c9401f80ca3ab400f81aa80471e2401b800d05621d543ab8cdb1906298c0ed83c50f3603340f4400b9df20034158829500b6000c4cb8035002200044af899502962524124800a803b003415c81d08037059400640198a2a295400640178f821d746b740118002257c3c3878103a900360068017002200cc00c800112be006c00e89490f6625cc4cd824905e2050c095811b196a219c42681e0803b005c4cf401b802e267c008894912e600cc006801b07e2004400e802318b224740868725093a06f415a801700320004013803b009e0712013c03300322684219869305e9008e006801100360fc40a78619002e00cc00c800112be268c63a87810ec2267c4a4897300061b144cb81d9123a145c18d401d8022186400b80190002007463a8198803b006c1f88619001a004400b89730046267a00dc01700321ecc00e80170ec2268c013899f001a004400d4027801a0ad46048984803b003400b80110032)) (q (ReplayFast.packedGroup 2 0x292c5488b0913422d0431c8507000609ec4cb8433094e26644ca899b1cb21d940eb88911126057c538886d1152242c1a88825021e268a002c00b1346003c0068009000a30bc02b899f0026001c4cc89950a8e266c53a8237126630941a7899c801700340048005064e292c02b800f00260aec0b783c5022e) (ReplayFast.packedGroup 0 0x3400482bb000e0fc4000895f006a004c0078005008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831831 : (runProg 6 (evenMask 217) (s1831831,get4 s1831831 0) p1831831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h60 h91 h106 h114 h122 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have good : Claims4 f s1831831 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1129 7),Z1829,(R u121 Z2525 121)⟩,⟨⟨Z557,Z3661,Z557,Z557⟩,(R Z1321 u122 122),(R u71 Z1994 71),(R u50 Z2754 50)⟩,⟨⟨Z739,Z3878,Z739,Z739⟩,Z1491,(R Z2220 u123 123),Z2854⟩,⟨⟨Z952,Z4100,Z952,Z952⟩,Z1621,Z2386,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3462,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1172,Z1860,Z2618⟩,⟨⟨Z612,Z3746,Z612,Z612⟩,Z1389,(R Z2034 u8 8),Z2777⟩,⟨⟨(R Z791 u72 72),Z4023,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1517,Z2276,Z2891⟩,⟨⟨Z1002,(R (R Z4121 u42 42) u106 106),Z1002,Z1002⟩,(R u65 Z1679 65),Z2413,Z3211⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3534,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1210 u72 72),(R u6 Z1915 6),Z2653⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1417 124),(R u57 Z2076 57),Z2809⟩,⟨⟨Z850,Z4046,Z850,Z850⟩,Z1543,Z2317,(R u57 Z2920 57)⟩,⟨⟨Z1045,Z4142,Z1045,Z1045⟩,Z1748,Z2433,Z3267⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z3613,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u121 Z1260 121),(R u70 Z1951 70),Z2700⟩,⟨⟨(R u7 Z700 7),Z3832,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1466,Z2193,Z2834⟩,⟨⟨Z902,Z4080,Z902,Z902⟩,(R u91 Z1573 91),Z2357,(R u57 Z3010 57)⟩,⟨(R u70 Z1091 70),Z1784,Z2474,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3422,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1144 71),Z1835,(R u121 Z2532 121)⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,(R u91 Z1354 91),(R u71 Z2002 71),(R u50 Z2758 50)⟩,⟨⟨Z752,Z3882,Z752,Z752⟩,Z1496,Z2228,Z2858⟩,⟨⟨Z977,Z4105,Z977,Z977⟩,(R Z1636 u128 128),Z2392,Z3158⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3479,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1181,(R Z1875 u5 5),Z2632⟩,⟨⟨Z622,Z3760,Z622,Z622⟩,(R u91 Z1404 91),Z2042,Z2787⟩,⟨⟨(R u1 Z811 1),Z4031,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1522,Z2291,(R Z2906 u128 128)⟩,⟨⟨Z1019,Z4126,Z1019,Z1019⟩,(R u65 Z1685 65),Z2418,Z3233⟩⟩,⟨⟨⟨Z424,Z3563,Z424,Z424⟩,(R u57 Z1223 57),(R u6 Z1923 6),(R u50 Z2660 50)⟩,⟨⟨(R u70 Z670 70),Z3803,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R u57 Z2083 57),Z2813⟩,⟨⟨(R u50 Z860 50),(R (R Z4052 u42 42) u106 106),(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1555 u27 27),(R Z2326 u125 125),(R u57 Z2924 57)⟩,⟨⟨(R Z1054 u69 69),Z4153,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1754,Z2439,Z3274⟩⟩,⟨⟨⟨(R u91 Z510 91),Z3617,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1291,(R u7 Z1965 7),Z2727⟩,⟨⟨Z709,Z3839,Z709,Z709⟩,(R Z1478 u125 125),Z2197,Z2838⟩,⟨⟨Z925,Z4085,Z925,Z925⟩,(R u91 Z1579 91),Z2365,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u70 Z1099 70),(R Z1795 u67 67),(R Z2484 u128 128),Z3372⟩⟩⟩,⟨⟨⟨⟨Z187,Z3433,Z187,Z187⟩,(R u71 Z1152 71),Z1842,(R u50 Z2563 50)⟩,⟨⟨Z579,Z3718,Z579,Z579⟩,(R (R u91 Z1370 91) u123 123),Z2011,Z2762⟩,⟨⟨(R Z763 u8 8),Z3886,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1508,(R u124 Z2255 124),Z2881⟩,⟨⟨Z987,Z4111,Z987,Z987⟩,(R u1 Z1644 1),Z2396,Z3183⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3509,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1191,Z1889,(R Z2642 u123 123)⟩,⟨⟨Z633,Z3764,Z633,Z633⟩,(R u124 (R u91 Z1408 91) 124),Z2051,(R Z2800 u114 114)⟩,⟨⟨(R u65 Z828 65),Z4036,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1528,Z2300,(R Z2910 u128 128)⟩,⟨⟨Z1031,Z4131,Z1031,Z1031⟩,(R u50 Z1705 50),Z2422,Z3237⟩⟩,⟨⟨⟨Z453,Z3569,Z453,Z453⟩,(R u57 Z1235 57),(R u70 Z1938 70),Z2679⟩,⟨⟨(R u70 Z677 70),Z3823,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1451,(R u121 Z2106 121),Z2818⟩,⟨⟨Z873,Z4057,Z873,Z873⟩,Z1564,Z2331,(R u57 Z2929 57)⟩,⟨⟨(R u6 Z1067 6),Z4158,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1769 u3 3),Z2459,Z3284⟩⟩,⟨⟨⟨(R Z522 u67 67),Z3641,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1295,(R u7 Z1973 7),Z2739⟩,⟨⟨(R u71 Z721 71),Z3861,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,Z2203,Z2843⟩,⟨⟨Z931,Z4090,Z931,Z931⟩,Z1609,(R Z2377 u106 106),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z1105,Z1799,Z2488,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3441,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1158,Z1848,Z2594⟩,⟨⟨Z596,Z3724,Z596,Z596⟩,(R (R u91 Z1374 91) u123 123),Z2023,Z2767⟩,⟨⟨Z784,Z4019,Z784,Z784⟩,Z1512,(R u124 Z2266 124),Z2885⟩,⟨⟨Z998,(R (R Z4115 u42 42) u106 106),Z998,Z998⟩,(R u65 Z1670 65),Z2409,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3519,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1198,(R Z1901 u69 69),Z2647⟩,⟨⟨(R u6 Z647 6),Z3780,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1413,(R Z2061 u72 72),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z837 65),Z4040,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1534,Z2307,(R u57 Z2916 57)⟩,⟨⟨Z1037,Z4136,Z1037,Z1037⟩,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2429,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3593,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u121 Z1252 121),(R u70 Z1946 70),(R u124 Z2690 124)⟩,⟨⟨(R u7 Z691 7),Z3828,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1456,Z2170,Z2823⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4062,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1569,Z2339,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z1077 6),Z4164,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1775,Z2466,Z3320⟩⟩,⟨⟨⟨Z551,Z3652,Z551,Z551⟩,(R Z1317 u122 122),(R u7 Z1978 7),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3874,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,Z2211,Z2847⟩,⟨⟨(R u91 Z939 91),Z4094,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1613,Z2382,(R u57 Z3111 57)⟩,⟨(R u7 Z1118 7),Z1824,(R u57 (R u50 Z2497 50) 57),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3413,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1130 7),Z1830,(R u121 Z2528 121)⟩,⟨⟨Z560,Z3663,Z560,Z560⟩,(R u91 Z1350 91),(R u71 Z1997 71),Z2755⟩,⟨⟨Z745,Z3879,Z745,Z745⟩,Z1492,(R Z2221 u123 123),Z2855⟩,⟨⟨Z973,Z4101,Z973,Z973⟩,Z1624,Z2387,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3469,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1174,Z1866,Z2623⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,Z1392,(R Z2035 u8 8),Z2781⟩,⟨⟨(R u1 Z795 1),Z4026,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1518,Z2278,Z2892⟩,⟨⟨Z1003,(R (R Z4122 u42 42) u106 106),Z1003,Z1003⟩,(R u65 Z1681 65),Z2414,Z3219⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3546,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1212 u72 72),(R u6 Z1918 6),Z2654⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1419 124),(R u57 Z2078 57),Z2810⟩,⟨⟨(R u50 Z854 50),Z4047,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1544,Z2320,(R u57 Z2921 57)⟩,⟨⟨Z1048,Z4143,Z1048,Z1048⟩,Z1749,Z2435,Z3268⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u27 27),Z3614,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u121 Z1261 121),Z1952,Z2721⟩,⟨⟨(R u7 Z701 7),Z3833,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,Z2194,Z2835⟩,⟨⟨Z905,Z4081,Z905,Z905⟩,Z1575,Z2358,(R u57 Z3011 57)⟩,⟨(R u70 Z1093 70),Z1786,Z2479,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3424,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1146 71),Z1837,(R Z2537 u114 114)⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,(R u91 Z1356 91),(R u71 Z2003 71),(R u50 Z2759 50)⟩,⟨⟨Z755,Z3883,Z755,Z755⟩,Z1499,Z2230,Z2859⟩,⟨⟨Z978,Z4107,Z978,Z978⟩,(R Z1637 u128 128),Z2393,Z3179⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3495,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1184 u8 8),Z1880,Z2636⟩,⟨⟨Z625,Z3761,Z625,Z625⟩,(R u124 (R u91 Z1405 91) 124),Z2043,Z2788⟩,⟨⟨Z814,Z4032,Z814,Z814⟩,Z1523,Z2294,(R Z2907 u128 128)⟩,⟨⟨Z1022,Z4127,Z1022,Z1022⟩,Z1687,Z2419,Z3234⟩⟩,⟨⟨⟨Z433,Z3564,Z433,Z433⟩,(R u57 Z1225 57),(R u6 Z1924 6),(R u50 Z2663 50)⟩,⟨⟨(R u70 Z673 70),Z3805,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R Z2086 u42 42),Z2814⟩,⟨⟨(R u50 Z863 50),Z4053,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u91 Z1561 91),(R Z2327 u125 125),(R u57 Z2926 57)⟩,⟨⟨Z1057,Z4154,Z1057,Z1057⟩,Z1760,Z2456,Z3278⟩⟩,⟨⟨⟨(R u91 Z512 91),Z3619,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1292,(R u7 Z1967 7),Z2729⟩,⟨⟨(R u71 Z714 71),Z3840,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1479 u125 125),Z2198,Z2839⟩,⟨⟨(R u91 Z926 91),Z4086,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1584,Z2369,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u70 Z1100 70),(R Z1796 u67 67),(R Z2485 u128 128),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3434,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1153 71),Z1844,(R u50 Z2564 50)⟩,⟨⟨Z580,Z3719,Z580,Z580⟩,(R (R u91 Z1371 91) u123 123),Z2016,(R u50 Z2764 50)⟩,⟨⟨Z771,Z4015,Z771,Z771⟩,Z1509,Z2256,Z2882⟩,⟨⟨Z990,Z4112,Z990,Z990⟩,(R u1 Z1647 1),Z2398,Z3184⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3510,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1193,Z1892,(R Z2644 u123 123)⟩,⟨⟨(R u6 Z635 6),Z3775,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1409 91),Z2054,(R Z2801 u114 114)⟩,⟨⟨(R u65 Z830 65),(R (R Z4037 u42 42) u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1531,Z2303,(R Z2911 u128 128)⟩,⟨⟨Z1032,Z4132,Z1032,Z1032⟩,(R (R Z1715 u2 2) u42 42),Z2424,Z3257⟩⟩,⟨⟨⟨Z459,Z3570,Z459,Z459⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1940 70),(R u124 Z2681 124)⟩,⟨⟨(R u70 Z679 70),Z3824,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1452,(R u121 Z2107 121),Z2819⟩,⟨⟨Z876,Z4058,Z876,Z876⟩,(R u91 Z1565 91),Z2332,(R u121 Z2942 121)⟩,⟨⟨(R u6 Z1071 6),Z4160,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1772 u3 3),Z2460,Z3317⟩⟩,⟨⟨⟨Z527,Z3644,Z527,Z527⟩,Z1306,(R u7 Z1974 7),Z2745⟩,⟨⟨(R u71 Z723 71),Z3866,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1483,Z2205,Z2844⟩,⟨⟨(R u91 Z933 91),(R (R Z4091 u42 42) u106 106),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1610,(R Z2378 u106 106),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨Z1110,Z1800,(R u57 (R u50 Z2490 50) 57),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3443,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,Z1850,Z2613⟩,⟨⟨Z599,Z3733,Z599,Z599⟩,Z1375,Z2025,Z2768⟩,⟨⟨(R Z786 u72 72),Z4020,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1513,(R u124 Z2268 124),Z2886⟩,⟨⟨Z999,(R (R Z4117 u42 42) u106 106),Z999,Z999⟩,(R u65 Z1673 65),Z2410,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3521,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1200,Z1905,(R u50 Z2648 50)⟩,⟨⟨(R u6 Z648 6),Z3783,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u124 Z1414 124),(R Z2062 u72 72),Z2806⟩,⟨⟨Z840,Z4042,Z840,Z840⟩,Z1536,Z2309,(R u57 Z2917 57)⟩,⟨⟨Z1039,Z4138,Z1039,Z1039⟩,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2430,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z474,Z3596,Z474,Z474⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1947 70),(R u124 Z2691 124)⟩,⟨⟨(R u7 Z694 7),Z3829,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1457,Z2183,Z2824⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4077,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1570,Z2343,(R u57 (R u50 Z2951 50) 57)⟩,⟨⟨Z1079,Z4167,Z1079,Z1079⟩,Z1777,Z2468,Z3321⟩⟩,⟨⟨⟨Z552,Z3653,Z552,Z552⟩,(R Z1318 u122 122),(R u71 Z1988 71),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3875,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,Z2214,Z2849⟩,⟨⟨(R u91 Z942 91),Z4096,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1614,Z2383,(R u57 Z3112 57)⟩,⟨(R u7 Z1120 7),Z1825,(R u57 Z2499 57),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1139 71),Z1832,(R u121 Z2529 121)⟩,⟨⟨Z562,Z3665,Z562,Z562⟩,(R u91 Z1351 91),(R u71 Z1999 71),Z2756⟩,⟨⟨Z746,Z3880,Z746,Z746⟩,Z1493,(R Z2222 u123 123),Z2856⟩,⟨⟨Z975,(R (R Z4102 u42 42) u106 106),Z975,Z975⟩,Z1630,Z2388,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3470,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1176,Z1869,Z2624⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,(R u91 Z1402 91),Z2038,Z2782⟩,⟨⟨(R u1 Z798 1),Z4027,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1519,Z2280,Z2897⟩,⟨⟨Z1004,Z4123,Z1004,Z1004⟩,(R u65 Z1682 65),Z2415,Z3231⟩⟩,⟨⟨⟨Z417,Z3547,Z417,Z417⟩,(R Z1213 u72 72),(R u6 Z1920 6),Z2657⟩,⟨⟨(R u70 Z667 70),Z3791,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1420 124),(R u57 Z2080 57),Z2811⟩,⟨⟨Z856,Z4049,Z856,Z856⟩,Z1549,(R Z2323 u125 125),(R u57 Z2922 57)⟩,⟨⟨(R Z1051 u69 69),Z4145,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,Z2436,Z3272⟩⟩,⟨⟨⟨(R u91 Z503 91),Z3615,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1269,Z1958,Z2722⟩,⟨⟨(R u7 Z704 7),Z3835,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),Z2195,Z2836⟩,⟨⟨Z911,Z4082,Z911,Z911⟩,Z1576,Z2359,(R u57 Z3013 57)⟩,⟨(R u70 Z1095 70),Z1789,(R Z2482 u128 128),Z3339⟩⟩⟩,⟨⟨⟨⟨Z141,Z3425,Z141,Z141⟩,(R u71 Z1148 71),Z1839,(R u50 Z2560 50)⟩,⟨⟨Z577,Z3706,Z577,Z577⟩,(R u91 Z1360 91),(R u71 Z2004 71),(R u50 Z2760 50)⟩,⟨⟨Z758,Z3884,Z758,Z758⟩,Z1500,Z2232,Z2863⟩,⟨⟨Z981,Z4108,Z981,Z981⟩,(R Z1638 u128 128),Z2394,Z3180⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3500,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1186 u8 8),Z1883,Z2639⟩,⟨⟨(R Z627 u69 69),Z3762,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1406 91),Z2045,Z2793⟩,⟨⟨(R u65 Z821 65),Z4034,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,Z2297,Z2908⟩,⟨⟨(R Z1025 u5 5),Z4128,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,Z2420,Z3235⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3566,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u57 Z1226 57),(R u6 Z1925 6),Z2666⟩,⟨⟨(R u70 Z674 70),Z3806,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,(R u121 Z2102 121),Z2815⟩,⟨⟨(R Z866 u2 2),Z4054,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1562,(R Z2328 u125 125),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z1060 6),Z4156,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1763,Z2457,Z3279⟩⟩,⟨⟨⟨(R u91 Z516 91),Z3620,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1293,(R u7 Z1968 7),Z2733⟩,⟨⟨(R u71 Z717 71),Z3841,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1480 u125 125),Z2200,Z2840⟩,⟨⟨Z928,Z4088,Z928,Z928⟩,Z1587,Z2371,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u70 Z1102 70),(R Z1797 u67 67),(R Z2486 u128 128),Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3437,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1155 71),Z1846,(R u50 Z2565 50)⟩,⟨⟨Z587,Z3721,Z587,Z587⟩,(R (R u91 Z1372 91) u123 123),Z2019,(R u50 Z2765 50)⟩,⟨⟨Z772,Z4016,Z772,Z772⟩,Z1510,(R u124 Z2257 124),Z2883⟩,⟨⟨Z991,(R (R Z4113 u42 42) u106 106),Z991,Z991⟩,(R u1 Z1649 1),Z2399,Z3204⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3512,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1194,Z1895,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z638 6),Z3776,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u124 (R u91 Z1410 91) 124),(R Z2059 u72 72),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z832 65),Z4038,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1532,Z2304,(R u57 Z2914 57)⟩,⟨⟨Z1034,Z4134,Z1034,Z1034⟩,Z1720,Z2425,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3589,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u121 Z1249 121),(R u70 Z1941 70),(R u124 Z2682 124)⟩,⟨⟨Z686,Z3826,Z686,Z686⟩,Z1453,(R u121 Z2109 121),Z2820⟩,⟨⟨Z882,Z4059,Z882,Z882⟩,(R u91 Z1566 91),Z2333,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z1073 6),Z4161,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1773,Z2461,Z3318⟩⟩,⟨⟨⟨Z528,Z3645,Z528,Z528⟩,Z1307,(R u7 Z1976 7),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3868,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1484,Z2207,Z2845⟩,⟨⟨(R u91 Z935 91),Z4092,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1611,(R Z2380 u106 106),(R u57 Z3106 57)⟩,⟨(R u7 Z1113 7),Z1804,(R u57 (R u50 Z2493 50) 57),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3445,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1168,Z1851,Z2615⟩,⟨⟨(R Z601 u5 5),Z3735,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1386,Z2028,(R u50 Z2770 50)⟩,⟨⟨(R Z787 u72 72),(R (R Z4021 u42 42) u106 106),(R Z787 u72 72),(R Z787 u72 72)⟩,Z1514,(R u124 Z2269 124),Z2888⟩,⟨⟨Z1000,(R (R Z4118 u42 42) u106 106),Z1000,Z1000⟩,(R u65 Z1675 65),Z2411,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3524,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1204,(R u6 Z1909 6),(R u50 Z2650 50)⟩,⟨⟨(R u6 Z651 6),Z3784,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1415,(R Z2063 u72 72),Z2807⟩,⟨⟨Z845,Z4043,Z845,Z845⟩,Z1537,Z2311,(R u57 Z2918 57)⟩,⟨⟨Z1041,Z4139,Z1041,Z1041⟩,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2431,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z478,Z3602,Z478,Z478⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1949 70),(R u124 Z2693 124)⟩,⟨⟨(R u7 Z695 7),Z3830,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1460,Z2188,Z2829⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4078,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,(R u91 Z1571 91),Z2345,(R u57 Z2953 57)⟩,⟨(R u70 Z1086 70),Z1778,Z2470,Z3327⟩⟩,⟨⟨⟨Z553,Z3654,Z553,Z553⟩,(R Z1319 u122 122),(R u71 Z1991 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3876,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R Z2217 u123 123),Z2850⟩,⟨⟨(R Z947 u67 67),Z4097,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1618,Z2384,(R u57 Z3116 57)⟩,⟨(R u7 Z1126 7),Z1827,(R u57 Z2502 57),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1142 71),Z1833,(R u121 Z2531 121)⟩,⟨⟨Z566,Z3689,Z566,Z566⟩,(R u91 Z1353 91),(R u71 Z2000 71),Z2757⟩,⟨⟨Z749,Z3881,Z749,Z749⟩,Z1494,Z2223,Z2857⟩,⟨⟨Z976,Z4103,Z976,Z976⟩,(R Z1635 u128 128),Z2390,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3472,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1178,(R Z1874 u5 5),Z2627⟩,⟨⟨Z619,Z3759,Z619,Z619⟩,(R u91 Z1403 91),Z2039,Z2783⟩,⟨⟨(R u1 Z806 1),Z4030,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1520,Z2283,Z2898⟩,⟨⟨Z1013,Z4124,Z1013,Z1013⟩,(R u65 Z1684 65),Z2416,Z3232⟩⟩,⟨⟨⟨Z421,Z3550,Z421,Z421⟩,(R Z1215 u72 72),(R u6 Z1921 6),(R u50 Z2659 50)⟩,⟨⟨(R u70 Z668 70),Z3801,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u124 Z1421 124),(R u57 Z2081 57),Z2812⟩,⟨⟨(R u50 Z858 50),Z4050,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1550,(R Z2325 u125 125),(R u57 Z2923 57)⟩,⟨⟨(R Z1053 u69 69),Z4146,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,Z2437,Z3273⟩⟩,⟨⟨⟨(R u91 Z506 91),Z3616,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1290,(R u7 Z1962 7),Z2725⟩,⟨⟨(R u7 Z706 7),Z3837,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),Z2196,Z2837⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4084,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u91 Z1578 91),Z2363,(R u124 Z3098 124)⟩,⟨(R u70 Z1097 70),(R Z1794 u67 67),Z2483,Z3341⟩⟩⟩,⟨⟨⟨⟨Z161,Z3427,Z161,Z161⟩,(R u71 Z1150 71),Z1841,(R u50 Z2562 50)⟩,⟨⟨Z578,Z3716,Z578,Z578⟩,(R u91 Z1365 91),Z2005,Z2761⟩,⟨⟨(R Z760 u8 8),Z3885,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1502,Z2241,Z2880⟩,⟨⟨Z984,Z4109,Z984,Z984⟩,(R Z1639 u128 128),Z2395,Z3181⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3501,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1187 u8 8),Z1886,(R Z2641 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3763,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1407 91),Z2048,Z2794⟩,⟨⟨(R u65 Z824 65),Z4035,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,Z2299,(R Z2909 u128 128)⟩,⟨⟨(R Z1027 u5 5),Z4130,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u50 Z1696 50),Z2421,Z3236⟩⟩,⟨⟨⟨Z450,Z3568,Z450,Z450⟩,(R u57 Z1234 57),(R u70 Z1935 70),(R u124 Z2678 124)⟩,⟨⟨(R u70 Z676 70),Z3817,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1450,(R u121 Z2104 121),Z2817⟩,⟨⟨Z872,Z4055,Z872,Z872⟩,Z1563,Z2329,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z1063 6),Z4157,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1768 u3 3),Z2458,Z3280⟩⟩,⟨⟨⟨(R u91 Z519 91),Z3632,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1294,(R u7 Z1971 7),Z2736⟩,⟨⟨(R u71 Z720 71),Z3854,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2201,Z2841⟩,⟨⟨(R u91 Z929 91),Z4089,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1593,(R Z2376 u106 106),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u70 Z1103 70),(R Z1798 u67 67),(R Z2487 u128 128),Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3439,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1156 71),Z1847,(R u50 Z2567 50)⟩,⟨⟨Z590,Z3722,Z590,Z590⟩,(R (R u91 Z1373 91) u123 123),Z2022,(R u50 Z2766 50)⟩,⟨⟨Z777,Z4018,Z777,Z777⟩,Z1511,(R u124 Z2259 124),Z2884⟩,⟨⟨Z992,(R (R Z4114 u42 42) u106 106),Z992,Z992⟩,(R u1 Z1655 1),Z2401,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3517,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,(R Z1900 u69 69),(R Z2646 u123 123)⟩,⟨⟨(R u6 Z642 6),Z3778,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u124 (R u91 Z1411 91) 124),(R Z2060 u72 72),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z834 65),Z4039,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1533,Z2306,(R u57 Z2915 57)⟩,⟨⟨Z1035,Z4135,Z1035,Z1035⟩,(R (R Z1742 u66 66) u114 114),Z2427,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3591,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u121 Z1251 121),(R u70 Z1944 70),Z2683⟩,⟨⟨(R u7 Z688 7),Z3827,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1454,(R Z2112 u106 106),Z2821⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4061,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R u91 Z1567 91),Z2337,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z1074 6),Z4163,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1774,Z2462,Z3319⟩⟩,⟨⟨⟨Z550,Z3651,Z550,Z550⟩,Z1312,(R u7 Z1977 7),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3873,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,Z2209,Z2846⟩,⟨⟨Z937,Z4093,Z937,Z937⟩,Z1612,(R Z2381 u106 106),(R u57 Z3110 57)⟩,⟨(R u7 Z1116 7),Z1823,(R u57 (R u50 Z2496 50) 57),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3446,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1170,Z1852,Z2616⟩,⟨⟨(R Z602 u5 5),Z3737,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1387,(R Z2033 u8 8),(R u50 Z2771 50)⟩,⟨⟨(R Z789 u72 72),Z4022,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1516,(R Z2271 u106 106),Z2889⟩,⟨⟨Z1001,(R (R Z4119 u42 42) u106 106),Z1001,Z1001⟩,(R u65 Z1676 65),Z2412,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3531,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1207,(R u6 Z1912 6),(R u50 Z2651 50)⟩,⟨⟨(R u6 Z653 6),Z3786,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u124 Z1416 124),Z2064,Z2808⟩,⟨⟨Z847,Z4044,Z847,Z847⟩,Z1538,Z2315,(R u57 Z2919 57)⟩,⟨⟨Z1043,Z4141,Z1043,Z1043⟩,Z1746,Z2432,Z3266⟩⟩,⟨⟨⟨Z481,Z3610,Z481,Z481⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1950 70),(R Z2696 u114 114)⟩,⟨⟨(R u7 Z697 7),Z3831,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1462,Z2191,Z2833⟩,⟨⟨Z898,(R (R Z4079 u42 42) u106 106),Z898,Z898⟩,(R u91 Z1572 91),(R Z2351 u42 42),(R u57 (R u50 Z2955 50) 57)⟩,⟨(R u70 Z1089 70),Z1783,Z2472,Z3328⟩⟩,⟨⟨⟨Z554,Z3656,Z554,Z554⟩,(R Z1320 u122 122),(R u71 Z1993 71),Z2753⟩,⟨⟨Z735,Z3877,Z735,Z735⟩,Z1490,(R Z2219 u123 123),Z2853⟩,⟨⟨Z951,Z4098,Z951,Z951⟩,Z1619,Z2385,(R u57 Z3117 57)⟩,⟨(R u7 Z1127 7),Z1828,(R u57 Z2503 57),Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831831 ok1831831)
