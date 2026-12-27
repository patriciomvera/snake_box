import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (node (lf 10994520702001000833058) (lf 128658296356966) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197695649) (lf 123710025113761)) (node (node (lf 47832446984211) (lf 3522881) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849705) (lf 5436416069) (lf 62129454227529)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (lf 66524816023605) (lf 16040714439) (lf 132507057873069)) (node (node (lf 10773132750418941878306) (lf 116560715481146) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723570810909) (lf 12765696389844770185242) (lf 811059))) (node (node (node (lf 1417373) (lf 3178785) (lf 1417373) (lf 1417373)) (lf 7315234859) (lf 13624729795) (lf 6913024035)) (node (node (lf 18143619768341) (lf 3342673) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 50032947060803) (lf 136904835915977)) (node (node (lf 10805829783) (lf 117657945423896) (lf 10805829783) (lf 10805829783)) (lf 136901614297257) (lf 132506252353741) (lf 9298240007368015970476)) (node (node (lf 30239321546787) (lf 131954281152576) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971885) (lf 68725718605909) (lf 2072701))) (node (node (node (lf 3422740499) (lf 3162411) (lf 3422740499) (lf 3422740499)) (lf 8707709976289488486564) (lf 117111747322053) (lf 129757943210180)) (node (node (lf 32437673631771) (lf 3457381) (lf 32437673631771) (lf 32437673631771)) (lf 103915996881045) (lf 7315497035) (lf 9150666052578913616040)) (node (node (lf 53330676293657) (lf 126455112319016) (lf 53330676293657) (lf 53330676293657)) (lf 9150449853405299277976) (lf 6241820693) (lf 132507192058063)) (node (node (lf 100617059360931) (lf 119860995244116) (lf 100617059360931) (lf 100617059360931)) (lf 11732417495893667069982) (lf 139103322218709) (lf 141304224751857))) (node (node (node (lf 10182981046451145187346) (lf 3473719) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452267) (lf 12027664488512367419458) (lf 130857454854310)) (node (node (lf 981871590655615122) (lf 3457393) (lf 981871590655615122) (lf 981871590655615122)) (lf 101167352037526) (lf 15906611405) (lf 68727060930667)) (node (node (lf 3422855203) (lf 1474612) (lf 3422855203) (lf 3422855203)) (lf 103366643761306) (lf 6510272537) (lf 132507192107217)) (node (node (lf 89464347826477860678565896) (lf 123159932829786) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238779568176) (lf 52232909938719) (lf 3195139)))) (node (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 1884262) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545760) (lf 1153045214564942032)) (node (node (lf 100615582834835) (lf 3195205) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607917) (lf 110514274869385) (lf 57731139051561)) (node (node (lf 14832345237) (lf 3441021) (lf 14832345237) (lf 14832345237)) (lf 35737953443865) (lf 62128917192783) (lf 139104127639757)) (node (node (lf 99517413499043) (lf 125356808634426) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187741) (lf 122610379350171) (lf 141303956185273))) (node (node (node (lf 385055) (lf 3178789) (lf 385055) (lf 385055)) (lf 7315234853) (lf 55530236715075) (lf 59930162520101)) (node (node (lf 101715094462613) (lf 3424599) (lf 101715094462613) (lf 101715094462613)) (lf 31339638579237) (lf 12175328513094859710530) (lf 132506789388489)) (node (node (lf 12819095707) (lf 131951596797976) (lf 12819095707) (lf 12819095707)) (lf 136902151184565) (lf 1761493) (lf 62129856929895)) (node (node (lf 56628540153895) (lf 116561655005256) (lf 56628540153895) (lf 56628540153895)) (lf 9298010295745849426076) (lf 68725987057749) (lf 1711436586065559612))) (node (node (node (lf 1220755) (lf 3457327) (lf 1220755) (lf 1220755)) (lf 7449485359) (lf 954875284611965122) (lf 1062977070777794724)) (node (node (lf 50031738740763) (lf 3424615) (lf 50031738740763) (lf 50031738740763)) (lf 103366241058964) (lf 6241755205) (lf 109412288176133265261609034)) (node (node (lf 123705863954585) (lf 138549740404776) (lf 123705863954585) (lf 123705863954585)) (lf 94902964506261946789871642) (lf 14832803989) (lf 1080995317913796814)) (node (node (lf 819750800968704162) (lf 128657088397396) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691372719) (lf 139103053717709) (lf 141304224686273))) (node (node (node (lf 99516339658901) (lf 3440955) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 118211393167559) (lf 1908841)) (node (node (lf 1946378261) (lf 3391859) (lf 1946378261) (lf 1946378261)) (lf 35737953558581) (lf 5302214727) (lf 68726792478765)) (node (node (lf 11208532131) (lf 116560447045686) (lf 11208532131) (lf 11208532131)) (lf 68723839311931) (lf 6510256201) (lf 141303419363505)) (node (node (lf 128104984289445) (lf 1785946) (lf 128104984289445) (lf 128104984289445)) (lf 11806208974138999439392) (lf 123710025195679) (lf 3293443)))) (node (node (node (node (lf 145140366901257) (lf 3326223) (lf 145140366901257) (lf 145140366901257)) (node (lf 129205167055019) (lf 1917034) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 1153045214564843680)) (node (node (lf 118209782161559) (lf 3293511) (lf 118209782161559) (lf 118209782161559)) (lf 1080969475564880044) (lf 128106595131529) (lf 66527500509225)) (node (node (lf 2214846487) (lf 3383707) (lf 2214846487) (lf 2214846487)) (lf 106115288719541) (lf 12396644407632502292552) (lf 132507057823917)) (node (node (lf 125905692598437) (lf 138550948364346) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 14967070923) (lf 16712007864))) (node (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 55531042054213) (lf 13134568226422340206628)) (node (node (lf 101715094446217) (lf 3318163) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608782372) (lf 120410416439491) (lf 128108474212521)) (node (node (lf 14966841503) (lf 98967321215016) (lf 14966841503) (lf 14966841503)) (lf 106115288604825) (lf 1794263) (lf 62129856897071)) (node (node (lf 10847144907794660253730) (lf 125357748158536) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 35738356244527) (lf 105180088500219139439820828) (lf 141304224653501))) (node (node (node (lf 1220629) (lf 3375413) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 1026937276964864197) (lf 13208364209916567371814)) (node (node (lf 87421711769747) (lf 3391851) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579666835947542) (lf 13758980293) (lf 131407546245291)) (node (node (lf 123708011454621) (lf 105565196386356) (lf 123708011454621) (lf 123708011454621)) (lf 94905178115550791936065562) (lf 1540282755446259734) (lf 1076488969238724782)) (node (node (lf 1035927981531652258) (lf 1736788) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 864796144299327662) (lf 9298167940976811344028) (lf 141303956119745))) (node (node (node (lf 810733705035423890) (lf 3162431) (lf 810733705035423890) (lf 810733705035423890)) (lf 35737416605737) (lf 127008023109831) (lf 57731273498665)) (node (node (lf 4093878293) (lf 3252619) (lf 4093878293) (lf 4093878293)) (lf 35737953558569) (lf 14027448523) (lf 68727060930637)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (lf 68723570860077) (lf 5704851481) (lf 9445818464107210014928)) (node (node (lf 8560081976655523119240) (lf 138553498501216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 122610245099679) (lf 3482023)))) (node (node (node (node (lf 13423149193) (lf 3162395) (lf 13423149193) (lf 13423149193)) (node (lf 1053944579064430763) (lf 138555109113976) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11880144576919061954627) (lf 6778806339)) (node (node (lf 963857191877664914) (lf 3342667) (lf 963857191877664914) (lf 963857191877664914)) (lf 3557187603) (lf 1044945627757707400) (lf 128108608659625)) (node (node (lf 4228112407) (lf 102264782405656) (lf 4228112407) (lf 4228112407)) (lf 106115288719529) (lf 132505178595529) (lf 139104127590573)) (node (node (lf 1026915284316102818) (lf 117660629778496) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115557138589) (lf 1810525) (lf 8389615675))) (node (node (node (lf 1204243) (lf 3408169) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 117111478853827) (lf 130307766132933)) (node (node (lf 828750302635278484) (lf 3514795) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464596172608667668) (lf 1053955576194228418) (lf 136904835670185)) (node (node (lf 35736342749209) (lf 116559507521576) (lf 35736342749209) (lf 35736342749209)) (lf 7084382990303170461848) (lf 1794195) (lf 13503516619794991923246)) (node (node (lf 127004935774371) (lf 136352864600136) (lf 127004935774371) (lf 127004935774371)) (lf 34638576148511) (lf 139103053766869) (lf 140754468831420))) (node (node (node (lf 46732801122323) (lf 3522869) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 56630687899719) (lf 131407277777063)) (node (node (lf 120409073885339) (lf 3309935) (lf 120409073885339) (lf 120409073885339)) (lf 105015777091735) (lf 14832771277) (lf 129758144315562)) (node (node (lf 1008911880453079196) (lf 128654940913716) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105015911211163) (lf 8120885333) (lf 13577312605488510992432)) (node (node (lf 89464347826477860678582308) (lf 131955757547606) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 860289795624386718) (lf 53332690034775) (lf 1157563658807279808))) (node (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (lf 11215908654132681343016) (lf 1035945575865442498) (lf 66527500755017)) (node (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (lf 66524279136297) (lf 13893198023) (lf 110016382146554406048989228)) (node (node (lf 29140078370853) (lf 138550679928886) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311925) (lf 8120967193) (lf 9445818464106941382832)) (node (node (lf 1400875) (lf 131956697071716) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 1843297) (lf 3211529))))) (node (node (node (node (node (lf 141841429446674) (lf 3260685) (lf 141841429446674) (lf 141841429446674)) (node (lf 10994736874783114616866) (lf 131956831289446) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197630113) (lf 141302345474257)) (node (node (lf 47832447049751) (lf 3547567) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 44535120437257) (lf 62129454227497)) (node (node (lf 12684894365) (lf 3375485) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 16040845519) (lf 139104127639781)) (node (node (lf 10773348923201055662114) (lf 117660227125306) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 95509714830349899919622172) (lf 12765696388745191309338) (lf 203417839222834))) (node (node (node (lf 1679517) (lf 3211553) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 1630403) (lf 7181459523)) (node (node (lf 1677910037) (lf 3391829) (lf 1677910037) (lf 1677910037)) (lf 3959840787) (lf 58829979623499) (lf 136904835915945)) (node (node (lf 12819112095) (lf 123155503644696) (lf 12819112095) (lf 12819112095)) (lf 136901614297241) (lf 132506252353737) (lf 9298226494919463764140)) (node (node (lf 56627600613411) (lf 136352327729216) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971869) (lf 51133398294557) (lf 68726792364093))) (node (node (node (lf 3422773267) (lf 3195179) (lf 3422773267) (lf 3422773267)) (lf 3288719403) (lf 125907840344261) (lf 129757943210148)) (node (node (lf 50029859676187) (lf 3539301) (lf 50029859676187) (lf 50029859676187)) (lf 103366442524836) (lf 5436448837) (lf 1925227)) (node (node (lf 10625756950164884652056) (lf 128654135607336) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1531963) (lf 5704818709) (lf 132507192058031)) (node (node (lf 127005338427555) (lf 123159530176596) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405495) (lf 123709890928797) (lf 141304224751841))) (node (node (node (lf 86321931657363) (lf 3522871) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 113812943986883) (lf 1071984270166769830)) (node (node (lf 981886983818403986) (lf 3482023) (lf 981886983818403986) (lf 981886983818403986)) (lf 855785096552431766) (lf 8707854109071898132676) (lf 68726792478821)) (node (node (lf 6644080675) (lf 102266795671606) (lf 6644080675) (lf 6644080675)) (lf 104466155389082) (lf 8120885321) (lf 141303419363561)) (node (node (lf 101716168335525) (lf 128657491050586) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779568160) (lf 12913153249393488019486) (lf 3219847)))) (node (node (node (node (lf 13020446866) (lf 3211535) (lf 13020446866) (lf 13020446866)) (node (lf 129205167038635) (lf 131957099724906) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595480224) (lf 1013431976714698912)) (node (node (lf 118207768879251) (lf 3342661) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607913) (lf 128107132035271) (lf 66528037642313)) (node (node (lf 14832607389) (lf 3473789) (lf 14832607389) (lf 14832607389)) (lf 66524816023593) (lf 62127843418185) (lf 139104127639725)) (node (node (lf 125905692565667) (lf 128655343566906) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472891) (lf 14832853195) (lf 17181909224))) (node (node (node (lf 647199) (lf 3195173) (lf 647199) (lf 647199)) (lf 7315365933) (lf 55530505150531) (lf 55531981545509)) (node (node (lf 101715094462601) (lf 3359067) (lf 101715094462601) (lf 101715094462601)) (lf 33538661834789) (lf 120410416455883) (lf 132506789388457)) (node (node (lf 14966579355) (lf 136349643374616) (lf 14966579355) (lf 14966579355)) (lf 101716973658265) (lf 1794261) (lf 62129856929871)) (node (node (lf 56628540137507) (lf 117661166649416) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808193998979228) (lf 68725987057693) (lf 14020088513050138345532))) (node (node (node (lf 10403111059) (lf 3178801) (lf 10403111059) (lf 10403111059)) (lf 4228243499) (lf 1026932878649893058) (lf 1892455)) (node (node (lf 50031738707987) (lf 3457383) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 7315497029) (lf 109412288176133265261609002)) (node (node (lf 123708011454623) (lf 1376296) (lf 123708011454623) (lf 123708011454623)) (lf 94905178124558541550665770) (lf 14295802005) (lf 1080995317913796782)) (node (node (lf 1035923583082487970) (lf 131955623329876) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115691372703) (lf 139103053717661) (lf 141304224555201))) (node (node (node (lf 117108525703317) (lf 3522875) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 127007486189767) (lf 62129454243941)) (node (node (lf 6241361947) (lf 3424627) (lf 6241361947) (lf 6241361947)) (lf 31339772813353) (lf 6375989323) (lf 68727060930661)) (node (node (lf 11476967587) (lf 117659958689846) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 8120967253) (lf 141303419347153)) (node (node (lf 101716168319113) (lf 125359358771296) (lf 101716168319113) (lf 101716168319113)) (lf 106115691421857) (lf 123710025162959) (lf 3350935)))) (node (node (node (node (lf 110512261243017) (lf 3178773) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167022243) (lf 136355548954736) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 1153045214430625952)) (node (node (lf 118209782145171) (lf 3342663) (lf 118209782145171) (lf 118209782145171)) (lf 3691421747) (lf 1044949476249747652) (lf 132506789404901)) (node (node (lf 4228128799) (lf 92369177608216) (lf 4228128799) (lf 4228128799)) (lf 101717107974313) (lf 114912858317001) (lf 139104396091597)) (node (node (lf 125906229469349) (lf 1523770) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 14967070875) (lf 140754200363192))) (node (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 55531042086981) (lf 13134550210374361710628)) (node (node (lf 101715631349897) (lf 3342687) (lf 101715631349897) (lf 101715631349897)) (lf 11363464596172608782356) (lf 129207314800843) (lf 136905372803273)) (node (node (lf 8191210140627843104918) (lf 100066832859176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184553) (lf 1761475) (lf 61030076833871)) (node (node (lf 10847144912193109418018) (lf 126457259802696) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 35738356244511) (lf 123709890977997) (lf 141304224522429))) (node (node (node (lf 29138736029715) (lf 3391797) (lf 29138736029715) (lf 29138736029715)) (lf 91277957943850287122169894) (lf 1630279) (lf 13208337187768711561254)) (node (node (lf 102815008792731) (lf 3457387) (lf 102815008792731) (lf 102815008792731)) (lf 11437233557518980268054) (lf 14832738507) (lf 130307900137643)) (node (node (lf 123708011454617) (lf 109963242962996) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559979) (lf 122060220711062) (lf 1974385)) (node (node (lf 1384489) (lf 123159664394326) (lf 1384489) (lf 1384489)) (lf 864796144299327646) (lf 9298167940976811278492) (lf 141303419248833))) (node (node (node (lf 954848893111279762) (lf 3211583) (lf 954848893111279762) (lf 954848893111279762)) (lf 62125695672361) (lf 963883583378350274) (lf 66528037642343)) (node (node (lf 6241361941) (lf 3375481) (lf 6241361941) (lf 6241361941)) (lf 35737953558553) (lf 14027448519) (lf 68727060930605)) (node (node (lf 29139809902627) (lf 126456051843126) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 8120868889) (lf 9445818464107210014896)) (node (node (lf 8560118005452542083208) (lf 1835104) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744801) (lf 1008928926708908190) (lf 3547567)))) (node (node (node (node (lf 368669) (lf 3277083) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 2031736) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 6778806307)) (node (node (lf 963870386017198226) (lf 3178833) (lf 963870386017198226) (lf 963870386017198226)) (lf 3959873587) (lf 1044949476249747592) (lf 136905372803303)) (node (node (lf 6375858207) (lf 105563317338136) (lf 6375858207) (lf 6375858207)) (lf 106115288719513) (lf 132506252353743) (lf 9298240007368016167116)) (node (node (lf 1026919682631049378) (lf 123158187999296) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139101174472885) (lf 53332555817045) (lf 8255266907))) (node (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 125907571876035) (lf 130307766132901)) (node (node (lf 828746454143238280) (lf 3375461) (lf 828746454143238280) (lf 828746454143238280)) (lf 103916265447589) (lf 1053962173398212802) (lf 9150666052579048063144)) (node (node (lf 53328528793625) (lf 117659019165736) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433594024) (lf 981902380739608722) (lf 132507192090855)) (node (node (lf 100617059377319) (lf 138551887888456) (lf 100617059377319) (lf 100617059377319)) (lf 11732417495893935570990) (lf 139103053766861) (lf 140754468700348))) (node (node (node (lf 29139004497941) (lf 3359031) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 56630151012419) (lf 128108608413863)) (node (node (lf 120409073901723) (lf 3375473) (lf 120409073901723) (lf 120409073901723)) (lf 105015642742935) (lf 15906513101) (lf 130857655943338)) (node (node (lf 1335331) (lf 131953475846196) (lf 1335331) (lf 1335331)) (lf 104466222637226) (lf 5839167513) (lf 13577312605488242360368)) (node (node (lf 89464347790445215167578120) (lf 136353804124246) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1581121) (lf 53332690034719) (lf 1157561459784024256))) (node (node (node (lf 30238650343447) (lf 3375425) (lf 30238650343447) (lf 30238650343447)) (lf 11216124835161333678124) (lf 1646665) (lf 66527500754985)) (node (node (lf 10537361557) (lf 3473785) (lf 10537361557) (lf 10537361557)) (lf 66524279136281) (lf 14966972619) (lf 132507057873125)) (node (node (lf 55528357437477) (lf 1490998) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311917) (lf 8120770585) (lf 9445818463007429755056)) (node (node (lf 58827831877675) (lf 136354743648356) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 6510338081) (lf 3227913))))) (node (node (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 10994736881380184383522) (lf 136354877866086) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 7121298999747529801888) (lf 141302345474209)) (node (node (lf 10256777031044749778962) (lf 3424579) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 106114751766697) (lf 114912455614661) (lf 66527500738633)) (node (node (lf 14832378013) (lf 3391869) (lf 14832378013) (lf 14832378013)) (lf 66524279119913) (lf 8781650092566125297862) (lf 130307900350669)) (node (node (lf 99517145063587) (lf 119859250413626) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187765) (lf 12765696389844702937114) (lf 2039929))) (node (node (node (lf 1679533) (lf 3244321) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 1663171) (lf 7181459491)) (node (node (lf 88520954929301) (lf 3424597) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 58829979607107) (lf 128108608430249)) (node (node (lf 14966595743) (lf 125354526933016) (lf 14966595743) (lf 14966595743)) (lf 106115288703145) (lf 1080978823360118984) (lf 9298240007367613317292)) (node (node (lf 30239724216359) (lf 138551351017536) (lf 30239724216359) (lf 30239724216359)) (lf 7084401006900703232156) (lf 68725718605901) (lf 1711436586065690716))) (node (node (node (lf 10134659219) (lf 3244331) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 125908377215173) (lf 127558718357668)) (node (node (lf 50031738724379) (lf 3359079) (lf 50031738724379) (lf 50031738724379)) (lf 103366442524820) (lf 6241787981) (lf 61030211084363)) (node (node (lf 123705863954589) (lf 131952670539816) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399003) (lf 1531274456545656852) (lf 131407411994831)) (node (node (lf 127005875298467) (lf 125358553464916) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405487) (lf 139103322218701) (lf 141304224751809))) (node (node (node (lf 99516071190675) (lf 3359035) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 118210990497987) (lf 127558852591782)) (node (node (lf 1286173) (lf 3539313) (lf 1286173) (lf 1286173)) (lf 104465886920854) (lf 5436465223) (lf 59930565189709)) (node (node (lf 2886000675) (lf 105565330604086) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 5839069209) (lf 132507192074449)) (node (node (lf 128104447402121) (lf 136354072559706) (lf 128104447402121) (lf 128104447402121)) (lf 11806208975238779502624) (lf 123710025195735) (lf 3227907)))) (node (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 136355146301546) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933327044768) (lf 1153045214564941984)) (node (node (lf 100615985504407) (lf 3211591) (lf 100615985504407) (lf 100615985504407)) (lf 864788446912544936) (lf 128106595147913) (lf 66528037642281)) (node (node (lf 8117414157133615939732) (lf 3506557) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023577) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 125906229436579) (lf 131953878499386) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665325) (lf 14832853147) (lf 140754200363192))) (node (node (node (lf 647215) (lf 3227941) (lf 647215) (lf 647215)) (lf 11879686315) (lf 55531042021443) (lf 59930162274341)) (node (node (lf 88520954912905) (lf 3391835) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834773) (lf 120410282221763) (lf 136904835899593)) (node (node (lf 12819095703) (lf 138548666662936) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 1745091) (lf 62129856929839)) (node (node (lf 56628540203047) (lf 119860189937736) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 68725718556749) (lf 1711436585126035516))) (node (node (node (lf 1237139) (lf 3211569) (lf 1237139) (lf 1237139)) (lf 4228243495) (lf 1026937276696404162) (lf 57731273482279)) (node (node (lf 10404224882845128286226) (lf 3539303) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 7315628109) (lf 109412288167125515646877738)) (node (node (lf 106113677893785) (lf 100067638165556) (lf 106113677893785) (lf 106113677893785)) (lf 94905178124558541550665754) (lf 120960574849172) (lf 1080995317913600174)) (node (node (lf 1035927981128999074) (lf 136353669906516) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 105015911309487) (lf 9298167940976811344076) (lf 141303956250849))) (node (node (node (lf 117110136316053) (lf 3178813) (lf 117110136316053) (lf 117110136316053)) (lf 62125695688745) (lf 127008023060679) (lf 66527500755045)) (node (node (lf 2214830101) (lf 3473779) (lf 2214830101) (lf 2214830101)) (lf 31339772813337) (lf 6375989319) (lf 62129722662989)) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 6510256153) (lf 141303419347121)) (node (node (lf 6789194545579406164104) (lf 131956428636256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 123710025162911) (lf 3416479)))) (node (node (node (node (lf 11275534473) (lf 3277077) (lf 11275534473) (lf 11275534473)) (node (lf 837765199746654370) (lf 138554572243056) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 6913040483)) (node (node (lf 118209782210711) (lf 3162443) (lf 118209782210711) (lf 118209782210711)) (lf 3959857203) (lf 936859236700815496) (lf 136904835916005)) (node (node (lf 4228112411) (lf 98966247473176) (lf 4228112411) (lf 4228112411)) (lf 101717107974297) (lf 123709085573325) (lf 139104396091565)) (node (node (lf 125906229502117) (lf 109964048269376) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 14698504347) (lf 8389615723))) (node (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 11953868503918762827842) (lf 13134568224772871192612)) (node (node (lf 6789122479188201341064) (lf 3473761) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363446580124630417428) (lf 129207314768067) (lf 136905372803241)) (node (node (lf 1318945) (lf 105564391079976) (lf 1318945) (lf 1318945)) (lf 136902151184537) (lf 1761427) (lf 61030076833839)) (node (node (lf 96218610196643) (lf 128656283091016) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211759) (lf 139103322218715) (lf 139104127525053))) (node (node (node (lf 29139004465171) (lf 3424565) (lf 29139004465171) (lf 29139004465171)) (lf 11879702699) (lf 56629748359235) (lf 13208364209916567142438)) (node (node (lf 120407194837147) (lf 3342701) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835849238) (lf 15906480331) (lf 130857723322570)) (node (node (lf 864779649745649816) (lf 116560312827956) (lf 864779649745649816) (lf 864779649745649816)) (lf 105016045559963) (lf 6510272597) (lf 62129856946225)) (node (node (lf 26940786663461) (lf 125358687682646) (lf 26940786663461) (lf 26940786663461)) (lf 864796144299262110) (lf 9298154428528259072156) (lf 1157563659344281824))) (node (node (node (lf 954862087250813074) (lf 3277119) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446957) (lf 1035941177416278210) (lf 62129454243913)) (node (node (lf 6241624093) (lf 3408249) (lf 6241624093) (lf 6241624093)) (lf 66524816023607) (lf 14966989007) (lf 68726792429645)) (node (node (lf 55528088969251) (lf 131953610063926) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977645) (lf 8120967241) (lf 8892402629997261095088)) (node (node (lf 8560118009301034123400) (lf 126459138850916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171377) (lf 1008928926440472734) (lf 3383707)))) (node (node (node (node (lf 630829) (lf 3490077) (lf 630829) (lf 630829)) (node (lf 3288703019) (lf 2064508) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 7181492323)) (node (node (lf 963870386419851410) (lf 3211601) (lf 963870386419851410) (lf 963870386419851410)) (lf 3691405347) (lf 1044949476249731208) (lf 132506789404873)) (node (node (lf 86441664369572614550798358) (lf 109961363914776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184567) (lf 123709085556937) (lf 9298240007368016167084)) (node (node (lf 1026919682631073957) (lf 125357211287616) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139101174472877) (lf 68725987057755) (lf 8255266875))) (node (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 125907840311491) (lf 128108474179749)) (node (node (lf 828750302635278472) (lf 3391845) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916265447573) (lf 1679437) (lf 8855486620552901755048)) (node (node (lf 35736342732825) (lf 123156577386536) (lf 35736342732825) (lf 35736342732825)) (lf 9150418326558640242840) (lf 1744981) (lf 132507192090831)) (node (node (lf 127005338443943) (lf 1638472) (lf 127005338443943) (lf 127005338443943)) (lf 11732417495893935570974) (lf 139103053766813) (lf 139104060407996))) (node (node (node (lf 46732801155093) (lf 3408183) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 56630687883331) (lf 131407143297191)) (node (node (lf 120409073868947) (lf 3408241) (lf 120409073868947) (lf 120409073868947)) (lf 104465954168998) (lf 14832738501) (lf 1941613)) (node (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (lf 104466222637210) (lf 6510272585) (lf 13577312604388730732592)) (node (node (lf 89464347826474012186542088) (lf 138552827412566) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356260913) (lf 53332690001999) (lf 3162371))) (node (node (node (lf 47832447000599) (lf 3408193) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783085) (lf 40136939708425) (lf 57731273269289)) (node (node (lf 12684861595) (lf 3539321) (lf 12684861595) (lf 12684861595)) (lf 35737953542185) (lf 16040714443) (lf 139104396091627)) (node (node (lf 55528894308389) (lf 105565599039546) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311901) (lf 1794139) (lf 1007715)) (node (node (lf 58827831894059) (lf 138553766936676) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728417) (lf 53332689952801) (lf 3178765))))) (node (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 138553901154406) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545776) (lf 141302345375905)) (node (node (lf 87421443301523) (lf 3178821) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 128106595147973) (lf 66527500738601)) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 1712209) (lf 130307900350637)) (node (node (lf 125905424130211) (lf 123157785346106) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187757) (lf 14967087323) (lf 206716307046456))) (node (node (node (lf 13691617436) (lf 3277089) (lf 13691617436) (lf 13691617436)) (lf 4094009381) (lf 1613893) (lf 1876069)) (node (node (lf 84122774184073) (lf 3359063) (lf 84122774184073) (lf 84122774184073)) (lf 33538930286643) (lf 12175256455500821782594) (lf 136905372803301)) (node (node (lf 10671579287) (lf 126454038577176) (lf 10671579287) (lf 10671579287)) (lf 106115288703129) (lf 1080987069898670284) (lf 1957999)) (node (node (lf 56628003282983) (lf 1572928) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401632412) (lf 68725718605853) (lf 1711436586065690684))) (node (node (node (lf 10403094675) (lf 3309867) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 125908377247941) (lf 129757741613220)) (node (node (lf 50029859659795) (lf 3408231) (lf 50029859659795) (lf 50029859659795)) (lf 101167217803412) (lf 7315529805) (lf 59930565173291)) (node (node (lf 106113677910169) (lf 136350717116456) (lf 106113677910169) (lf 106113677910169)) (lf 33539064487979) (lf 14832804037) (lf 131407411994799)) (node (node (lf 127005875364007) (lf 126458065109076) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405471) (lf 139103322218653) (lf 141304224686305))) (node (node (node (lf 117110136283283) (lf 3391803) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 127007083520195) (lf 130857387475110)) (node (node (lf 2214830107) (lf 3359091) (lf 2214830107) (lf 2214830107)) (lf 1515577) (lf 7449747535) (lf 68726792478797)) (node (node (lf 6644129827) (lf 109963377180726) (lf 6644129827) (lf 6644129827)) (lf 35738222026805) (lf 8120885273) (lf 141303419363537)) (node (node (lf 97318121808009) (lf 138553095848026) (lf 97318121808009) (lf 97318121808009)) (lf 11806208975238511067168) (lf 123710025195727) (lf 3260675)))) (node (node (node (node (lf 40134926082057) (lf 3260687) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361715875) (lf 138554169589866) (lf 129204361715875) (lf 129204361715875)) (lf 9445602263833815416992) (lf 9445746397716005126304)) (node (node (lf 118208171548823) (lf 3227975) (lf 118208171548823) (lf 118208171548823)) (lf 1080961229026328744) (lf 128107132035269) (lf 62129453998121)) (node (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 62128917192777) (lf 132507057823949)) (node (node (lf 99517413531813) (lf 136351925076026) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 121510733373595) (lf 17181909176))) (node (node (node (lf 148439304618014) (lf 3309861) (lf 148439304618014) (lf 148439304618014)) (lf 11611234469) (lf 55530505183301) (lf 13134568226422340206660)) (node (node (lf 101715631349909) (lf 3277149) (lf 101715631349909) (lf 101715631349909)) (lf 33538930286629) (lf 129207314784459) (lf 136904835899561)) (node (node (lf 14966579351) (lf 1245208) (lf 14966579351) (lf 14966579351)) (lf 136901614280857) (lf 1745043) (lf 62129856897103)) (node (node (lf 10846928735012546469922) (lf 123158724870216) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 35738356244535) (lf 68725718556701) (lf 141304224653533))) (node (node (node (lf 1269907) (lf 3244337) (lf 1269907) (lf 1269907)) (lf 7449468967) (lf 1026937276964839618) (lf 13208364209916567371846)) (node (node (lf 10404368998033204142098) (lf 3359083) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835947558) (lf 14027432139) (lf 131407546245323)) (node (node (lf 123705863938201) (lf 102266661453876) (lf 123705863938201) (lf 123705863938201)) (lf 94905178124558541550600218) (lf 1761367) (lf 1080995317645164718)) (node (node (lf 1035927981531660455) (lf 138552693194836) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 105015911309471) (lf 8265136760400524181660) (lf 141303956250817))) (node (node (node (lf 117110136348821) (lf 3309885) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446959) (lf 127008023044291) (lf 57731273498697)) (node (node (lf 6241394717) (lf 3539315) (lf 6241394717) (lf 6241394717)) (lf 66524279136309) (lf 7449731143) (lf 62129722662957)) (node (node (lf 93469629776035) (lf 123157516910646) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860085) (lf 8120868937) (lf 141303419314353)) (node (node (lf 8560118009301034123428) (lf 136354475212896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389089) (lf 122610245099727) (lf 3449251)))) (node (node (node (node (lf 13423018121) (lf 3211543) (lf 13423018121) (lf 13423018121)) (node (lf 1053937981860438178) (lf 1966192) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 7181475939)) (node (node (lf 819742003801809042) (lf 3195211) (lf 819742003801809042) (lf 819742003801809042)) (lf 3557187619) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 6375596059) (lf 100065759117336) (lf 6375596059) (lf 6375596059)) (lf 136901614297269) (lf 123709085573321) (lf 139104127590605)) (node (node (lf 810742502202319010) (lf 116561118134336) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557138605) (lf 999920078253801626) (lf 8389615707))) (node (node (node (lf 13825851550) (lf 3375401) (lf 13825851550) (lf 13825851550)) (lf 12685025453) (lf 112713432342723) (lf 13134568226422339960868)) (node (node (lf 720660063086346376) (lf 3490145) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464594523139899412) (lf 981897982156300482) (lf 132506789159081)) (node (node (lf 35736342749213) (lf 109962437656616) (lf 35736342749213) (lf 35736342749213)) (lf 136901614182553) (lf 1794243) (lf 13503521126143666798638)) (node (node (lf 100616656707747) (lf 131954818023496) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211743) (lf 123709890977949) (lf 140754468831452))) (node (node (node (lf 46731190509587) (lf 3473717) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 56630151028807) (lf 131407277777095)) (node (node (lf 102814874558611) (lf 3285391) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 14027432133) (lf 130857723322538)) (node (node (lf 1008894837821505688) (lf 117659824472116) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399583387) (lf 5839167561) (lf 13577312605488510992464)) (node (node (lf 57727649128487) (lf 128657222615126) (lf 57727649128487) (lf 57727649128487)) (lf 864796144030826654) (lf 1826911) (lf 1157563659344281792))) (node (node (node (lf 954862087519248530) (lf 3326271) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446953) (lf 1035945575462789314) (lf 62129454243881)) (node (node (lf 85837127663781805736280084) (lf 3424633) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772715033) (lf 16040730831) (lf 68726792429613)) (node (node (lf 55528894275619) (lf 136351656640566) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977629) (lf 6510157849) (lf 9445818464107209818288)) (node (node (lf 8560118009301034107016) (lf 128658162139236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171361) (lf 1004422578034032798) (lf 3178761)))) (node (node (node (node (lf 147339658756124) (lf 3490079) (lf 147339658756124) (lf 147339658756124)) (lf 3020251173) (lf 1614019) (lf 6913024067)) (node (node (lf 1253401) (lf 3244369) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 1663051) (lf 132506789404841)) (node (node (lf 10805829787) (lf 116558433779736) (lf 10805829787) (lf 10805829787)) (lf 101717107875993) (lf 132505178579145) (lf 8855504637150434525356)) (node (node (lf 1368103) (lf 128655746220096) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 53332555816989) (lf 8255135803))) (node (node (node (lf 3422724115) (lf 3522857) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 125908377182403) (lf 130307497435301)) (node (node (lf 828750302635262088) (lf 3424613) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973625493) (lf 5167996997) (lf 9150666052579047833768)) (node (node (lf 53330676293661) (lf 125355600674856) (lf 53330676293661) (lf 53330676293661)) (lf 9150449853405433495704) (lf 6241820741) (lf 132507192090799)) (node (node (lf 127005875314855) (lf 117661971955796) (lf 127005875314855) (lf 127005875314855)) (lf 11732417495893935505438) (lf 123709890928845) (lf 1153060608667254972))) (node (node (node (lf 46732801187861) (lf 3424567) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 56630687948871) (lf 130857454854342)) (node (node (lf 837756402579759250) (lf 3441009) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954168982) (lf 15906480325) (lf 62129722712165)) (node (node (lf 2885984291) (lf 138550545711156) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 8120967255) (lf 141303419363565)) (node (node (lf 89464347826477860678582280) (lf 1753174) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96716463925156082222497824) (lf 52232909938767) (lf 3187075))) (node (node (node (lf 30238650327059) (lf 3440961) (lf 30238650327059) (lf 30238650327059)) (lf 106114751783081) (lf 44535120453641) (lf 66528037642341)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (lf 35737953542169) (lf 14966972615) (lf 132507057873101)) (node (node (lf 55528894341157) (lf 109963645616186) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810925) (lf 12765696389844770185290) (lf 1007667)) (node (node (lf 58827831861283) (lf 1867876) (lf 58827831861283) (lf 58827831861283)) (lf 106115288670369) (lf 12986944728738600452128) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d725f0c66b0c5d2f7e15f8644914b23e44524bdd8d021e945198630917f23e445f48639106218a5edc6150dd629425ecc04b06b92f5e0dc866097ab0eb416e4bd38d2a19825e8c8e311c12f3e0c986990c892f2636f8bc8979b0014004853a97971aa43bd4bc98c2e18c2406c80d005d2f1e3498640916f22e445b4bc58f2a1b843d24bc38dd618ba5e0c6dd0c852efe3cc836f0f5120f63cc883c94df1e0c0ee8a6f11cd23de51486eb11ed2dfe30a8b7e977b1ea40be8bbb921e2ae41584bb99222236a5dbc06d017d2ed647b878697671e4418e87d897630c8c05e4baf8e5218743274bad85260ac25d5c6dd0f712c860be8a8690b72c8442d4ba988da1a8424d4ba780ba0ad25d2c1a90ca11fb60d487830ca21fb4474485f91f2217a464c8f911912e8e0be82b1155a2a223fac78311ce1fd442888bb056a150c3194ba181220c6c05e4b9f82fa0ae25cec1a9173709dc0ef4b99809e03825cbc2770eb12e5629c80de972729ac3184b91838a199a5c7c1c50cc922062da87ba8fe71fcc4404b8d85360b42519ca33117d2e2e18b82c29713143c3ab4b878a1e1d725c2c4590ca52e0e03e8b81875e0b425bfc1a90ca51b9630b86e5086618ba5bec7950dc61e9a5bdc6170dbe19fc3174b79800620c43f0c9010fc1202e405802e96ef0a4c1684b7580b60aca51ac301052a0d9c15847fd8ffa007a47bca3511ed2dce3428a51886218ba3efc7df14a12dc61bc87a896df01741594b6d8c5e28d445f4b6b83f607fc2c0857f018a032c25284a314992da65568630912b23fc44a4b67883a13442274ac78f922d9455b8713158d2d963dd87b90b962b9a581c52116052d8e18c8b61837e07d255bc39f156d2d7e26d84d70c812d7629885290ba92d6e3a181c30cc12d665ac85c50e2e1eda5accacd0f6e1ee42e38ab696af29b425b4b2d88e22cb25aac4dd08912d4e04a803696a313742274b4396862d4449b868313612d463478681127d2d3e3a18778969b26f434489fe96872d0c4fc4b49968a1c5c38c8b4896972d1438a8713169329740138b47873e1eea5a2c7b70f720e7452e4b43936e1a244a24a5d8b7a29725a0c33102a602f259fc39b05892cf6235865e94ef1d0c53b4b1591f61e1a42cc859162a1e1a59dc77b04b61dc259cc23d004d2cde0c28b35836a07ca599c1b705c12cc62f58b2f88d2154a596c7410cbd2cae0e282e0965308ec0134b27833e1982592c32f0f1d2c8e197878c9643244445d48a991f222a258fc1a903b9229e48888a6963b09dc0f04875901e235c43a45158a2a138a58dc4590c9d2c660c986ab162f1bec3214abb864a2aea58ac7f311f922ce1c282c2902322cc3f5c02f0fd62042589c36f06992c4614982b4961f0c5c3c84b0d81ba0d8a585c70f004d20fe3f9883e907723e441d4b098262098c1ea4b0796021ea2582c4450c812c0e387877a95cf1c4c5734b019466215257fc6150c9d2bf630a865295f70f0c16f4af9837e198257bc8bd10712bd6236865e95e7098c01b4af18d4e1e2a577c69b0f152bb618b878e95d7214c43e486d90da0e0a574c3290f1d214e4838852917b241c45e4ae78e2a009a572c6b30f152b8e42d891110f51fbe3f788f6903323fc40c4ae18d722aba56fc13107ad2b76375866b150d2b6e1cd831108112b66145840c95af0e441ae4ad591f6232c3284ad3888e009a568c31705bd20f61b487a88fe31fc441e4acf8f06214448888e6959b1c640134acb8d462b26199878c958f17243db4ac58f522b0e47a8ac1920e241255fc7d10f152af6194878c8fdb1fb44634abb8516103a55cc7f310b12ade1ce8026956b23d4483885305692ace3e2878e95631f0c3c748a3920e228a557c32d0f212ab64608856955710ec0054aa9951a23ca553c8f711f2237a552c59d0f512a8e22b864e906723c44194aa18f8a0c743c648658fea219254fc6950f152a7638187b8953717b43084a9988da1992447c8f1111d2a5e30e878294d329a44294a95862e0b82549c7cd0f152a4623686a10cc92a3e14a836f05612a3648888c4951713740134a89886218ca543c6150c612a161cc8397004d29b62698a6c8403090c1004a83912a23fc4434a818c8a190c26f8711004d29fe322864309be1122539c50114e529f610986da94f7185c36f86ca94f306e4351866494ef1d0401b4a758c2e1b8c36448cf9222233a539c267006d29c60ec88c514df244441b4a6d89aa1eda535c8bd14d3241c47a4a6790c2232e47188ca947328e400148c18fe22302532c07d05a1298e0d482ce94c31fb442982b28fc71f8c02c87e10005297e32386410d5e065a525c00302fe292a52ec5bb004d296e1ca8a3e94b30e541c9802694af1b5c36d823f09aa009a405c80b14ab007c3ffc7e30ffd294e394865094a31f740014a4f80b2017c526c0031497007c3ee88ff0ff92926001889b11fe1f72523c2cf148b23cc521c91110b5290633f8630947f1c2c3848026947b1bac51dc3790f4d28e601787e11202202a51bc80b005d28d63d28a338fde2422518c5330a6a002a517c1b90cc928b63398786945706fc3324a298cfe1e1a513c965144b0c2c4994a23938e19cc4e54a21944227ec502866b1425288651089f50ce627e2510c66d0cfe280a50fca1f144226fc2af89c2944315ac2ac89d2943f27344ed855513dd) (ReplayFast.packedGroup 6 0x2f9a672c17d0c6d338e6568ce18a56274266fca3f0f7132b64b08cad13e5337630f86211471336639d865e995b32b464c89d119b215ac50d4cd993a2252c66c89ff193e336e2b6892e993f1e2c3c786950d4e0c8c19a8a09193e285a66cc2950ada24bc3c5878f05ce0c8c19a897b134e0ebc476836710a2214c403887d0c2a0f8466bca0904ee1a6c50b4cd5860a0dae14a836a99a707546454cd18d2226c2667c8d711ce24bc191897a999b188c4354ccb8c8a190411e8196999309dc1f04cc781220b7a1b5c36b198b05e415841b383c2077c0ae81b2995b14a46564b578e062d5c661cc030f6d327e4bd8c9f134d2d5e38c87b9047608c432386d70db210fc27e8b56998333044e18557135d33062aa855d135132b66568caf13e6277c2ae8cbf997626f265ec6a70c8532ee356878a99730cd43c94cb78a0211ca65ac6950cbd32ce4f98cb18abe277a656c9ff195a32be4ef89f30abe286a656c9df12c227cc2ae856112960a5464c89bd1956269c4768851100e18546518a089957326c4974ca986461e3a653c0cb149932965088ca1134d328e350878a994332542e585c9147e2adc3dc4c9f86ce327613b88b499370cd43c74b6b903e233c5b586ca99331e7c4f44c979926274264ac7b70f760e7c51f4c9393be15544f94c918c2a21aa647cc8f06160c044984c8f926a0c144a84c8d991a0be4182894c991b24c4177893291db0d9c47645d993e6277c2ec89e899170a6c1674c8989ea13fc24d4c87875e0da41f04b0b84262c2a642c50d0a12202a641c06f07320b12640c9f30b3a27a263fc9ff0d0e252a63ec4470c8d31ee130826502dd31e60e1866698ef084c38086d698eb1a7432f49e38f2e1e544f14c7198e231ce50886e313fd31c650889ff16b3185c3174a0b96b2282c37189f896ff27fc4a58a0916fe25ea637c7991325319e09780988af3319c2bc85750af6248a2bcc9af0af22472633c9ef125615dc4dc4c65825e02725f8c6830d1a27ea5d1cba312660bcc4894ba386120bc448b4b598dc21bac4fb4ae38f2e1e644c2491180da02e247cc00511f1241e1b787990dd623fc58087a6917305ac45c49018d1a1e1a47fc17d151d23e603388f1858e0b1411d819891df1a843c848ed852a0bf4475c17d0561239e1d782f107c1238e36a82330db5235e0a0830907d122e61178196916b0a6c1d782f103520b3c458cae307c122b60bd8a86915717fc45a875c912f0a4c63344b98ce212e2448c7cb16b121e612a8c64803f21e400f487790f221da001c8b1000522164588890805f235c01747e991ae1fa23f3c8d70fcd1f9647887e4905b23c441647fb91e21fea441c901112d210e480884290572404415487191fe21c2420c8ff1081203e47c880e883323e420c486b920e2fc2433c907115921264838866900f2444403481f922222aa40ec88310d5047645c811c81ef22e407b425391c6094a3c1c8ef0f05203e4758782900f239c3c1480391da1e0a20cc8850831094e4248252823b207c08e40f7903a03da017c80f005d007e403801e9003200400f47e99006007a001c7e900051f9e3f380028fcb1f940014b6b8f3a2daa344c68917452f763758bdc97b719d45ed4b4b8f922d2a5fcc61517f131b619b8c3687a71a5c1e94c6b866e30aa4cfc31b133d2c863388b2094eb1e5453a4c698d5a1e4261ac22f186930e63e28c38983b0ca4459421d864a3072100c21d04012fa62688be890531abc3c847dd8c2a187c310800303061f7447f882898cf1e0414e81810c613196116829098c7050417f83e298c300941d54c5f8716220254bc4710ccd23a648388e9152d31760a6840e98b7140c27a877898b31dcc27b877a98af12cc3a286d498ab0bb453248d391c6234a629c46d0925314600980be90ab23e442a48d1920e2342627c4430c911c0637f8701004d2026404802e989b08cc10b4c4b87021ea2128c251049e0b3a02dc05b07020aca624c0f30565201600f88b11009311e3f78786988b04243054c438f2a310637087a6987f16744e048e18ee6136c3bc48b591c2238c45a47e18fc2000a3ffc279003e1ffc4264c3d848e09141674c3b84220d6a444c901111130e61c587b8986f1ae43c94c3582d6066a619c013016930c62cc87bc985f139c3ae4c2d82da0d6a615c013017930a63cb8c278b3a1e92482c907120a1e9a612c1ab0c421942611c51d0c1521d63978731005e21d41df4c2184260d6a60fc4270c6530760c988b297731bac60c48c59772231260dc7d30a461de260cc7590f4e305e56088dc982b110c3204b0b86c60d6c07e8a568e3b1c0c36b47118e222c2a38dc71b004a1c72609c79514f5304631886370c3210d2607c1bf05b930363418b96981707141724c098046008438f43d388d619921e8c3d300620f425ccc35b06c20f3c5cc4c07879e29ca602ca690561300e2e585c9004d30062e285c7004d0fb61fc83ed05b92ffe011802507492ff609883d497f7143c39486750dc21d5a5fcc66d0f0e2aa43294bf7858e0b0c0838072933f0f2c04682de9317262c1b4899e97eb0bc45f9c29b075e0b3a5f8c8e90f052fbe0c3864297db1a9c3244beb852a0a4c4b144b982fa2fac59044258b2e109425c4a018c2a185c500480991fe20225f5caad05612fa620e84b897cf0a541584be58f2a1b8c3d24be384ee)) (q (ReplayFast.packedGroup 6 0x506184814107cd105e1e58b4a834718840d1865084e71074268844a83b7222452a817b1821046e34b8b048147028c1a182951296046c637836f082e286c26082e705fa0c0c4d387cf142e21644ff817d0d061bac3d38909121622fc41d885517a22c846728631056e282430c861b116a274421884331a0a017c02c89bd0ff21f943508011100234941398727164e076a45ac9f311de17fa455c55d13bd21664a58417143613041738c69137a21ec42c89d090f715a44f9485993e60b9c63485ff937a17ee2ae8d328983252c4f984c113fe17ec47f44c193e613042fdcab9121e2efc64085a919c113064a5841714360dbc4f98295151e0acc02885fb13a216a46958bbf125e2424487885f0fe615a44de8c69066a0c8c26089a68bf7349c4a5841714362a3c0b8836f052a0acc028850d137a00643d089f30bf6269c3ec86a70aee04fc4978bbf0f222424487832310be1fcc260c97b09820ebc66945fb882e286c547817106de0a5415980510a1a26f44f987cf142e143c2bb813f125e2efc19a80bf121a04d445b85fe8a1b1ab4683441786de27cc18288590ad627fc4e88417177e242442a87ef151e05c468b441793e615ac4e8813f8a56320208dc94b13e6028c50e8d3d0f8a1f044d38a1706ce0bf413b84170a1a27fc0be88ed0d06215c4298bd10fe221f40f081d911ce235c1f48ccf07c20034126897b125e04d409f85fd1a421d744ef86ed0dde295408d450d93e6105c4a587c5134e1f0450b827705fa0d9c286885310fa17ec1f4450d93e6105c4a587c5134e1f0450b827705fa0d9c14a82b300a2130443f885f1a4e27442aa8d2b0ad2277c49789bd0d5a31a4191897b075e22d46458a09033e2a6220bc94b0f8a269c3e08a1704ee0bf41b3841713fe05f4476868310ae214c3f8887d03b2239c66783e1033e2f544bd441792961f144d387c1142e09dc1b3841713a21434429887d199e31a43f3c5691379143620b89d112961f144d387c1142e09dc17e8367052a34ac159892f00a215542b484c113be26f443f8c6910be0c8c4bd83af059e22d40cf8a911411105e4a587c5134e1f0450b827705fa0d9c20b885310fa239c46b83e9199e25ec497813518d200644de80bd0aba02444ef441792961f144d387c1142e09dc17e8367052a0acc028852b193227a46a085990f5e130443e887b10ce167c29e84168983252c46b83e9199e24bc09a80bf18d2006220bc2fd06ce2f9c0b98171052a0acc13b881f100e16042bf80cb082e190c68487e70cd214342608815115605040304d418a5215344ef84451a7f15744de4d3d93e6286c69a856b13a134ee29889de9a7314c44f44d378c461f9269aca1b196332c44f94d338a52277a042c03b0109091e30a8a0883bf091c0ef4d0b8a5627a2017c02f0285059e0b38d0a9a0b05f46828ce29a632b0442e4d2f8c86191c35684489a5b2c045df4d2b86062dba694cb010565349e294852b0bb1349613986f30eb1348e3508af49a43024405e4bb181222ec268fc4f30a4d347637d86409a37191c45c86d89a332104101459f8b3e03142c0402f805e209a65fc1c105b932ae07d804700e1327e51f87bc86db0a541b64c498d2e2bd25bac7030f790db61b68c48968b0a541b68b748147028c4b04af186e21e9c110834a8bbb1bdc45644a18cf606a4523878686d70da40a083e281472d142ee894b1956252c1b78c81177e240c432834318de0a5465f89e9069a03140658c9f13a2243c3f9881f12121fbc42f885513e62f9c1b582b311fe05c40b989ff1a2e286c68c84a115e225ec05182d08943018440988150fbe1fa4250857e9a2f1e1c2ba86691a0e26f265fc94b1956252c64f8c81177e242442a89f311fe27fc68b8a1b1a3624bc2bb8cbe95e334344d388d704ee2bc450b4d1b995225ec1d78c9b134d346629485d89a2f2744658c5291961327e64f89f2987f16a461f4d07888a19122eecd0719c1046e08d85dd146d345630a86710c65344e2d887e9115d344651987a69a1f0a243bd4d0d863a1e3a685c6c7040534265f3836b02e62932683cb4513e6252c64fcc9f19570c1417e8303143632ac4d34c9f8b522efc4848855052a0dbc2b582b311fe286c02e89ff193e24ba682c059056d34064658802968b2d144b04cff8f761ee438c8a5c99e31a7457a4ce38c3618643f04b4593e62d1450e4cd7884e1912656ccb508de29fa631c16d04292d2e1e48036968b338c6568b4b19b61e74508894b0ad6286c5a289a705fa2d144d38ca91a02335a5a2ccf3147e2d125a5c295129615ac50d8b4b05fa33c44d34b4b92960a545a58d05125e017467f89a706ce318a682cb4b129615ac50d829519e2269c66bc367052a327c654878b13fe1e3c4bd88ed10a2214c521887d059e333c0d48cd69697252c2b58a1b052a15b44978b4b1952340e4d38d01875e25ea67fcb4919e62d144ff8a3f02fa284415a8617159d33c64a58b4919e62d144ff86dd147e05f46788a1119fb185c67dc807117618c25a5cb4919e6326c5a58b4513fe24bc50b86dd147e05f402e868314220ad430b8b6899f323043184cf788e200da67ac249049e0762679c5bd168d33c631386830ce22d2c5a18ca3140533be311880e98c701746318aeb056533b614a836d19d7017c1594ce9824a102a673c6930c8521660be868710b2) (ReplayFast.packedGroup 6 0x2de65bc81ae98ab0a4c62a4eb990a60ae275bc6150ca13ad60ce816e9d670c8c04c4eb18dc6185c5be863106ca05c41614eaf82d20662756c30b1ac93aae37787fc9d5307dc0fa816903353a9e21084749d4b1bf43db4ea386f20a4c1594ea186fa3a7e2d787a89d3b0c8c3c84e9b85ea0b5213ac26f04e93a662bf87a5093e1b7436a4e9787ae05b41b14e958632303a749c18d05912c76347800f06122c72748c79906d21e9a747c5351d1b01cc1644a2b8d3228aa745c68d172d3a26163804517ed3a1e09c83e29d0b03741b04e838dc618c25b6c6eb16d93a0670983e29cff16a45e24a518d02294273ecbfb0b5223745608bc49cf7143c218875719a618ba73cc2eb097139de435885d14c939d605f80bd008a02726cec49b1b3a1272739c36912c51dce14587729ce30e441ad46c98dbe1b22737c2e11c2e0b7a736c2130db1399616382c3020e3992735c2c31cd30e341c780269ccf0b1c16186430c8a041c26f8e65847e009a731c6a3155d39863d287a90de20dcc3fe4e5f865a0cbc00a4e5d802a125a528c6df14a1396e29c8e598a6e002a72bc4e10216009a72ace530b8e300457383930f71394e3dd87b7072a2b9a728ca3f07461eea727c8bf10aa360c3194e4d8a461822725c69f1c9306f43304b6b8f362daa723c5230fa6184a46ac6610cbe119c0e2800a8df3007c46a86f894d728a45358b7a9c8b019c03780e098cf01346334e4385260ba41674dab85ba0b84096809880eb12746d584988093012403a480b8f3e21aa13ac2751015364e1758d928897137c2254e418f8a328271fc4d1096d38f611b82909c77170471cc7c70f6d38de11782149c6b04042054e3381fe0382602c2ef052630143c34a4d858a0b241968198949710cc2168a4a915b2a1c4568a4c99eb069c67a865098231f2c6084a4d82ea2932718c3190786303a717c177052e0ad2716c09505bd38ae35a87929a5b34b45474e298e8e3752713c1270131389609380e09c471d843074e218d3e2be21bac37502fe0ae270fc367052a12e26fbc1cb04ca37da30cc4290c3218ca70ec61f1c3718843f24e1984b20a4257dc31b01222bea70bc2630395385613b83791831384e560887c9c231e643d34e0f8f2a1ea2706c831035d0936126824507c1382e14f886a909f20cc4274e0987220b22703c79511d138162d087970f51380e3e68aee9c0309dc287875a998b0dd46624dff96f206c26fec21106c537ee41681829bf321f45608b709bef097436b4df584ce0f5a6f9c29305d20edc04182d099d70ddc6754df18d461e426f7c7cf0d661e4a6f6cd290f4d37ae0e486609bd307243334de78dea339426487a49bcb00f406644c186fe13026f1c413094d378643182d297931a0c5e44ddf8f0e377640388f295ab06a417c8ad512011fb6394861d0fd9376e12d828e9bb309bc12887589baf1f2c3dd4dd584221b5a67ec68719f9374e39d8cf099fb05f467e4dd18d0e05f45c9cb930f0d373e3e88ae89b9b186430d87de9b970cdc3c74dc98c32186c52648e784ee239a5d7c459175d371e0be868304ee361443f83e09b8b02fc05d812102b1370e35084729b831ae43c84dbf80be36f6219842d149936ee4038902824b04940ac4db98dee0dec3d64db78e0e1c140134db58352187c16980810fc936ce1978db180da0b126d7c02300421c8a6d6c6b3093936ae21184f308f136a622e845f1471369e1d083a3004d2a2e3dc87b707420e8c5454da58f721edc321810b165136861c983951b41368e43187829b43300c01384df0f6d366611d8d989b3f203c48487a69b3b106c23c4d9b8a46184a6ccc0fd07552986530885c9b2f05f44a54d9586ba08c41b14d93852619ac30a8b21097206a445d8379151a290c32882d31b230b3c08c88749b1f0da464e4aa78eae2a9c3c34c4d86ba0d8412f8c4c9b1b064c3214d8b86f20bf40be8d849b133034669c8bd11b92f2630b8cd31791076e28881db113904f61be813d07d1361e3d387a506fa0dec26288a09b0b22fc42a86311b071e041584d418b821edc3dd823f1a82009c26d86090c260fdc6c0c12502a9350608181071a8110d625f84349aff10c46beccd30c5d35ee0c98d798e0e1c1416182c71aef041c0134d7589a6009a6b9c61b052e203a525c177149535c61bf86f70f4d35be30d829710d535b618b82dc9ad723143ac48b3864e22ca6b4c2d1049a0b4a6b3c05305320aca529c61d14a5359634387869ac7054c05f4d618e7619826afc57b0aca276a6aec67b0f0d356e2238bc69ab314843094d5782a60c6c05f4d5591ea1e1a6a9c7c70f7529a653482b29aa3057c10f82029a9f19fc49f416382c6060a5e0c171178135363e88c9a99df1f4468647e399de18943f14d4b8dd61d5a6a4c903103e15fa6a3c81d121d351613783e09a87054c3064b6f85fe2dba6a0c7c30b821534309860d09ea135c3c5848f0a49349e30f886a9a4b08fc1d24d218d062f2268bc60d0c2613d42924bc982fa2f22448c8910b8e2d1a608cc950b8e3042682c5ed0bd600da669c8c11005333e0be81dc959b1c5c5664ba182a62e82608cc9519be2d2e1ce8c0095331fdc008427b83c20774122827a9143144400f88a0916f141c30948b588661bb467248898dbe18ba42cc4af0a49028e05189608b5716ac1b987a886e30dc4260c6f30f4d))) (q (q (ReplayFast.packedGroup 6 0x17a4091860a9faf135c2244de59cd237927eac12d024e0d8a7e9c26307ad012e093804b01393f4636f86171af90ea6011802507513f3e05f882900313f360be82fd03b9220e3e98882955319b475b8aa90f0d3f2e2b589f29f931aa45824fc78ad615644f985e513bd1cd639a86509ab31f4c6ac4fc5879210327e1c28b0d3e07d27e0c3a10e2a1ee27c8c027150a3e4207bc18501ed3efe29186109f7b0a8c4034fbb8d323ee60c38a7e9f6f063c1654ca78d321982062c0c5194d00be089802e9f6b348436f8d88927b24f434689ec9a8f351c1a642e386360b8a7d9c27f03d93ec61e683cf006d3ebe53b86669d2b305c74a4fad84b21dda68cc5031a313eae299800a9f531d1c3a280369f4f20b44004fa58626303a60cc27718313e8e081815492831a344a04fa1802a126a7cfc1f503e608d41484f9d8a4a182a7cdc661038e2cf27ccc235051d3e5e0c682c69f2b1cfc7c9c2810ee9041627087c51f26102c082802704660d6a7c9c4e10472009c07f835c9f2301a41624f8f837e0b827c6cee50122331c4cf8f8b96622bca7c4c5a10b053e1e1c987b9046638cc027836091c71b6c4718c629f0b14e40054aeb87c22bac1584f838f9e2b927c0c323064200527bfc6b91efb0c843c84f7b9ef6246c17a89169ef70c3417d89649b03184c6c086089ef336ac0db800a9ed72d947b58f778f721edc2e48da69eeb1a345534f738a5a14bc222800b1ee3061c3224f1d8e0a1a5465a86611e3a05b436d414184ee05027b7c18505853db63dd87b71ed71c4c6d34f6991da18545674cb78cc232dc3324f67831a191a0b2c3af02c93d9610780369ec706241d082c89bbb18746ee4f618cce198434b84729ebf187479d4c7d9ebe0e841d18c7c9ebf0b247ad8549159a1ef27aec361025203827adc06f05910e1e1c48387004d3d6634b8b3c9eaf191c22385471eab29643de4c7d804e2b3463e4f5394fa1b5c52d823f09aa1c9272ac7c71ca93d461e182dc9e9f0384013812907263d36104835a8e7b1cf439f80369e971b5436c82610e7a00da552c57d15c62a927a4cf49127e19ec4fa4f498cda1a1c4a04e3386c20d6c0948e329e8f0d6c1ae820b01b2009a7a2c69d0e8211ac3314f438c2a19b43174f418a5a14bc163818500153cfe0818db09e7b0c045164f3b852a0c046eecddd14593a0e30b8e829e7308ec0cd4f3781fa038279acda70f723cce11e82c89e63064c6c6864509be39920b2c2f502c93cbe306861109b214920b2c1650f0d3cb629a80969e57384c7484f2980d20c9c1624f278d42124a77eca3f0dad388e3af8e22982f0b843328efd0cc121b660b875687bb0bac0d486710c2a05f431988bb11862a34521883f15723adc32982cf05a633d40ec82b1056a13bc08c822507ba03c4404886c9e4b09940e44f238b7e170c0134f21943a1e5c4f44b938cfe2e4a10ac6d90daa098410a4e519ca21eda78fc1a90cfa194a715c3330f9e38aa78ec4f9084212da78dc6a30cc1024e04982e49e33061c63d4f07824e3c1a78bc60d0ed6182a78ac6930cc13be634b86609bcb03641b04d1984ce04c401b4c858d6e3be2609c1311e21220e0a9861082cb23f43f988f3148623d44248ac10f320da414d883d1d220dc4645834d0696133407586e10ffa09340b28d189087160c2bf81171bc91b9635b877a85130a2420746e3853637722fec33718a1129e043800a848708b414640cd8086033207bc1b903e5015e2d48be51216234c6098a751206207c5e88909117e243437186170f2a2db437286310eae1d64216815f043e14241218c85146e210c44187e10402129c06580570b3e0dcc2fe80f69e2713fc5794f118bce00da6d6c6b30a4637bc3048335066600546d6849b08362d42787c94f053625325c0c2e917013c366dd87a49e170ba417e89329e13263437589889e0f012c06f436b85e60ebc1b54c3f82fa2eb25f0c61517c1278661f89c30b422782782c08b00ee02fa781c4f1099e149a532c32106c605b40e54a6194c22992780c4791dff126424d84d7089d3bf60968a729df7004c0fb4ef9802607d277bc265006d3a3e61f87a49b271bac6c947ed8cee1fb2656c5291d1d1d2e34a8cac8e9303ec01345d18e9200d43a545cd8b9a008c2e84e7b8d0239ea6e3c2fd1b8d3afe3408ebe95ab19ec56a4af18f322bc26e8c3051ba132b66248cac8d93185c3644e1f85fa387a662c2fd198916ae3cc85aa9ab71c3c6ad48b58d0622d21b8c79906e1167e3cf859e999b1e6c6664ed78f323b5a2eec6710bb92ebe33a8bae94a3185c5284e4b8e86392a21ac4130869059e110816698c709746314ea789f23a9a71bc16b1c6d2cf659e80369c4f012c7134bd986ba0b940938bd901313bd60cb86469de709dc429887d11ad3bc61918c689ddf0e2c3dd4eed800a06345fb4eeb86f22eb61748bac9dd31f143db4ee782d21992772c091062a0b82038c00500e13b8e5fb8e89000a39ba770c79906de37b276fc05d05da0aca473c36911cd3b760368edb86560b1a76cc37917753b5e1b787a69bc337844664ed58d2a1e42769c16b03313b461c887bc9d9f084c36b4ecd81020b4a765c06d05912c564608b149d9306dc16e4ec7800a01da5c6c3af17193b16195806d18a13b0e002816917ed3b0614982d29d7f10c475ec5a916d93aee30d815d0c61) (ReplayFast.packedGroup 6 0x82c842c6d70db212cc3a75083a0f62742840ce6d001541fe109800a940b28344a38a051426268c4ae87950dc241f63948e14a0f715644ef50798a62287a250c2f909412d263e28b489a57252c4b08d2b125d41de4f9907599b62742839c5b7004d049629b8124a0e31ea450e495b92b62f144ac5069821241a282dc03320b5415e18982c6824b14ac82b863d024a1374697906f8a624062836ca8505850fbe1f783f10c2141ae4e885730ab22482834c10b0591419e14d87eca0cb0c54163506386de0da44a85061931220f44ce505fa00a0f6282bc52b20ad3eb61338faca0bb0624005505b806a0f6282cc9f10abe2772444c3591111415e8288124a0ab1f1468650538f8a326a6bec29b1af9414629b8b50a09f273c4ee85591431222645e8ac10f4a2222826ce690591412e17a8786a09340ec2248025042935ae13b87290dc235aa823ca1b20561e1a822ca1b208726f42b189de9cfb284450e89d1137a285c5048e7d13e541064c98a1d12c240d476b503f943626f42ba89f2a07b158c2ac89a8a077134420e8448a073274481bc9bd0aae277a81aca110dc2285a819c29506ce0d32818c9d1125e40be2b98a1aa05b1074005502b92f60bbc4b04045808a002a814c067001540962439024a04f2634770895aa04b106c239502386f2371a810c32b058937a63518de893a715a44e9501f81ba002a80ec1a914a5406e5088a172012277c50489bd11762a345d75019a02e274275fc9ff13a228444de8a1d142e27cc30b8ebea02f277c80ac5591435404e4c9879d142104960928e5aa02319a47ec488993fa283c4448a149417282c3d3500f94663a42806c9d1201721ec4de49b5936a15bc4e4500998e22872228c48f09ae11421d3c023004a0e9a7f6c487083611327f1c9ff12c225ec4a58a09134e31cc14982eb06f212e2092c52b02492c4e13b899c86b3282c7f689fc824b04940048b1306b218f47e3803701b604c42cb8be9095e084c22486d70d2e1aa43a74fc784c63ad6106816e86b32c4c0928009084e19a42278b67089a009426b8e6d090e0d64098803715e608341e68fc71fc61ae435990031da23ad27f6ca0f0dbe28527f1c131006e0f341e2820d15e639b47f18ed102de067435b8feca00f3dec3c34fed9fda286a7f1ce6d14363f8c35b8fed93fe28444d38a1712f60bd45354fe38cd239b47ecca1b143a27fc7f68ee89f8f1a847e343599cda19a47f1859701b60d64298803715e6099c1e283cd02de31e40b88fd90d721acc801c94b143a28245088a1712f631c40d488bb151a294a7ecc6691fb21adc50f87d70c113fce7f98a1c9fb3286c50089ff0c66230447d8ee992963ab44d34b13824a3ba42478487200618f43568b1317d2401401b8fd90262401401b812d0aa6287a802c26704be1b5a801c1251dd2121c004844f16ce2e140118b13004a0014334803701be099c2cb86d50a6231e42fa8fc70d721acc0ce8dcf07a22bb43e183c920033ffc4a58a1d13fe28244c98a11134e285c13b872906d22ee27ffcc6f14393f963e987769f8f286c7e389d09fbb3a444d34ee980121134224863d09a22c4e5898b85826204a42cb4b13806e2bcc12f816e824b14ac0924ad58d5e0fca48cc9df14122e144de43f38146264a10cc295162504960928035006600247f2863d043212ac27884fb1a5e0f542988a1f0c120fcc30545ef817602f4080807687d7187432843a98c3a2b5210ccfe50c7a049401a8033001200141ec83d507d634bc18e8023004a037c2cb85ef0bce140c36a821902de0b6c77480230d5a1abc00c800507520b0c03b80bb014625fc4c1856512310fae0928fdd07d53ff65428ff586220b0a1f5c03300120014298859701be008c07c8449091e182c50f43a987520fac05e8eec9fcb04940198009000a113c5b3802301be3fd42cb4fe19fca2712092c52b02493f7e1938db0824b04940048fdf0d661a9c2264fdf9fba04947ef80090d52112426b85311fc21d8c3048ff794363fae7e589d09fbf14c47f58009024a2d9c22784d70a623f7c3b18609143d049629581249edf0cb47b74fef865a0b0a632cc65142d3d564fe8a07129225e44af83dd85260f726c9ca17143a31964a589ff141225846c9897a824b3d5400480051fee1ab431e86af08923fbc00c80230bde179c6328c391da21edc09280770f1202fc7fdcffb13bd319635686af0032001463285549ff726f47fcc565125d3fde7aa8009089e2d9c22684d7090e1a847f88ff58bde179c64b4a01940227dc30e89f498cb00d40198ff507ae319460e833500ee02ea7fac3c30fb232a27f9c79514213d562958f551fbb17bc7f54f559eaa14c47f78487091e1a5c7f88fdd143d3fc673685d10a093fbe298863d001211247f084d11cda165c2e883590cb205ba7eec6090c160fcc7ee4f558a563d527f6c8f5117a31c27aac5311eaa3fae2f38a1e9fd31ef43db838b0fb53f9e0db816e9eab0024227853109ae3d5450f86090c160fcc3eb4fe58b5227aa5bdc2c305920cac039492393b627544ec8b7b13ad15567f28555123e15844e145558aaa156c4914fe593a626fc2b689209eab3f8c2558f549fc7165c1aa87bc9fc318f4004844909a2135c2cb850506b211dc32d816e9fbf14ac227844d09ae121c2824fdd895600247edc52b089e1ab47aa87d69fb3)) (q (ReplayFast.packedGroup 6 0x433486a85e70c1631060a9906a911314e40058d8f0f7a14ac34b844909ae40ec349863d0a723fa487590d50cb7179c2cb835702de196c32c90908f5b18f429c88890f5a42a40058d8f0a5640ec875844909ae0094011853108ee08740928c410ec71d8c1d587d30c12179c7ec4763a1d60d7461685931d6a18243b19090988314ac81d8d8f21d6112426b853108ee1afc87485e71fe12d561bc8c408f5b14ac444844909ae14c423b903b0c7a14e46c790a91caa1eb2444c52b20f214e400586a90886363c09288890bce17a484a4889891e363c092860b0c123f6c1fe8151111127de1098362843b14ac10e49f5870a3f7a444cf4d004d08766c78125043a13745a88b551cd20d7406e90888f5b1afc840800b21d643b210ecd8f024a40b429c8ed1084e19a410e844f089a11447f6802318ae1acc35c86a11e96002c73689f506ca0e145008359111218bc46088bd121623743d68949140e285450789a50e5230324fac35b02d6438a3d6cb7d0f5a27cc2d489c8911328041ac89f513fa27e449f899d13ee3f843ca872904ee22246604f4b8a723b44875800b1cda17448488037041a0d6c1b2838521cd315e10e844f004a008c7f6844d1b1e049481685391da2109c7a5869d0d4a315c3ea800b1cda43bc808838506b60834147840708160c9c0ab50ef806600c406d874d06c63a360b6866698af08742268f4b089e008c6c78ed1024a14e462b90ef00160e141ad853902d63a32877c6a5084e404262bcd8f024a40b48758c571c5200da7a5cf4b21513f6601b8eb518f6095c3bb4f4b843a113c0128d8f1da21134092902d084e19a487590ef0d6e3d2c878819902d60d6c1c28fd8a1e3109c6c78125205a3b4429c821d089e43ac877844d0d6e11447a580232022391c3e9838502a642641ad80730bce0b2c1ff8fe504c21d42877cd8f024a40b4875821d1fda114429c86bb001639b40c290ed8ba2424487450eb81b617a42cb50e99d6a06d401b421d9b1e049481685390c7a087435386950d5e34bc01190e306ca307429c8ed1210219a4873cff3143a282450b894b134e439650890350e52306210ec63d1b1e049481685391da2087434b84490046135c74690cd0d2e40fa86ac5310c7a4352866c63d19ce1f5c29c90cd0c12430c2f390d5a04a411275aceb5006d411685990b7006d087610e86a92089425601b820d211f164c1b14e8d870a22cc746421d9b1e3b44092853921121afc224821d09ae40fc8669038a11318f42218e69209a0d6c1ae90890e9140b62688b671cd218f41ad835d209a03743a482092059363e83780df1b1e42543db87bd0f8a43545ff908ea1ab14ac6c780df212a41bc3de83a106ca1edc3e287c30f821e24092844d0d721a8486a86a10d72327286acd6d1d5e435464b50a3824e02626c7c52b1b1d071e0e382dc9e0f252c4b090e5134d363e06f906f089a1ae46c783f320de037c22686a10d66109c3348f0719de428a783d06f01be113435086b3089e008c5b3845116a20494213866921462b5416f81271e0e165c2f385392139363e83780df089a1a8435986691b1e109c75ec9ff143a282450b89d113e618546378ebc9b1f41bc06f844d0d421ae435981250cd2109c2278d8f214727fc4c98a1d1412285c4bd86150dd631bc6be4d8f804a0c5c6b68dcf1d5e0e9c16140df8a56037c83786ad16aa1edc3e189d38a62274a64ec9931412285c4a589a7193a25ea06fc52b01bd319e50e89199326282450b894b134e363c4bd40dfa0de1ab434a86a70c7a04946978b5501be246256ac7890646360248cc4d700461ab481d8b550c7a2b5448c86ad0d2a1a9c6e78e7c95ab008c1d390e712331a9c34a85d11ffe1ab435786690a6214e456a84772122246485190ab213a42e41918c66a1cf14e487150e58dd6387a660c8dd0eb1274e66089ab13a626fa871c2c905860cbc03950e198de1ea24a7cc6f129d2fd60d48bf4929f1ea4831894f16e225f286fd0632176253a86ec08d006d311e4848c8f188d436e29590d98a6240e248cc993142228244a5897b053606a430e89191005435e2a78d32a1ab331c77150d385ba02a4172509ba136357c2b389aaa1a303bc1f450cf8dc21d62866c7d70bca1822865c5392171432668189929233232c48c4127825e049a863c993143a269c81a8e90824f049c2cb50c58e8e00da861c5e90b2e047c307427d84fa0902860c9610602269a824c3130585037e81d844920921b5436c90a70046001406f80330e9d42fe1a58115019d42e601b90b900153d7e3ce8f5ea0d741ac4ed89cd0ab624aa85ec351069a092c1014f0f8f323c3a85dc37912f942e60e082e4a16f31ec72d4e35820e38d285acfa703012c4e589893ea16700dc63c800a94d329a43c350b1943642be4ef90ad8ace24ba855c5e9214542a6298852b143d037e06f8f650a06165a853c6d504c21b625e1c2ef060e245a123c9ff048e2f0a852c0310e9d428e2cb860b023e037a850c18f05853c462f48f10a13f052c7234f0f86de0d425f5cbeb1e1d427616e800b038200da84dc9210ac62472804c9ff142228748048a3317c942662478608a12f05f44af50958b722d42849c329058942462f38504a11f14ac22750458a624112846c6e11341422e10586d8978727fc50b8bc3143941be295906ea11308240055087a00a) (ReplayFast.packedGroup 6 0x25c2830c123025a02f2784d0610f4a1ea478486eb06d22682165c325030a0b2a89ac2850809440601184e1172940463cc90109cf30a6c1b78e788f3b1e748805133860a23fa4eec9cf0ab22772831c331081938468318e10a263022c005512f925e44b62b989d094970164525512b8ace277a894c1110285449630a9124a24f28fc2de8a5b0f7544965438a4b0c5d3a161058e84a24716ec52c87b8a24309740b681d0a23f12ac25684789fd30f1c7f4511d855621aa7d9c1b51f653de629b85391ef1446e109816ea233040408182c4a22f16cc28e8608a22b114c889c8fb2223232c5bf4fbd9f7a1f7a887c307125d44360cc816b21d1442e14c87e4a21315bc4de51078ade2742882c633155a2eb2674c13119d1440e12f835ca2030a544034e65847a39925cacb950b2d3ae675c88f4a1ff0e1c1e2840aa1fb001403950fb864a063c0f650f9852a21aa4abc983052a255a87bc9950ade265a87acd710ff943ce218899695771f4c55d50f18662054c20750ef895e39b2876c109004d43a66f284af0db137966f28026a1ab00440f04f479cd23d1a272c4e50c9d43366d387bca153133431750998b66138a74fc3811d3d3b4e1178ed2a12f10cc37a862e9d6322f45608eb09f7f1f4c0a98fbea12b1f1c3df411f823e03e40aa508d82fa3a0a845c46500154226185830d122542162b9892ea0f341e40ca8a5d16e941e611d8703031a369c2578214a0e7265c2ac8998a0a300cc2f484249af70c946bd504f8b5e16b43fe4c1986d230626bdc1931af6191a6bcc63b1af137de30f864e838337dc82781c12109413e0b68df6a0230dbc14a834a9b6b18846da41df834e077a06fc63901bd3fa61e280369fb31e9c50e4f918b5227ca6eac8b90dad311e2ac89d098773b440ca8a5c940b18241fe860a9387191c0c68e5a935f0c9c7c8473f8e7e37524add00518751f6e2d9907285c70f0c171458f878a3f62258c4b1006d161e4e1856b135d123e1ae836104be085a243c18d001507a611d83aa824b14ac092852b01be1a5c8454125a0a207a206fc1e909ba14ac06f8537089d037e092853701bd08762c68d94824b18f429581e909ba049429b8d2e840f39a48714125a11218f4295858703d21374092821d14ba16f42da839319fe1f6c1039079090e123c2c785d112b610ec29c8a04843b07a426e8125043a009c06c9010843b42242c381e9024a4234243848f0b1e174410e895b8b16141210ec12503d24224846843b0b1e3fcc10e86b1004214ac31e84dd0b3219a429c8531209e256c1038a05806e036c7f4800a92b72814623895aa11b14ac845c1e909ba41e24adc7a90f4a256c50883792119422629581e909ba1aa483cc537089141ae49c81a912d1411630a8b1aa07f40fc4d3458f8b1e422a81fc3691325163e2c78d94a05b08c436c501182160d72801ca1714cf28244a58a11134e25ec4c9901d14ce2fd27f8c40b0f121012519ca331d05362e6c589088b0f161c0f44fe984120d8a0f4c53703d13f8619190a29fb7140c3a64ebf9fe63afa4acc38506523f6a4a1c94316b225624a1cb5919ca250a7edc35b04aa101a103c387040e009a7ecc28308153e162ab855b12393d3614984b8938726a42ba89c29e970a0c01b427d92aa05f449c4207840e09f24d7c56f135d289e51382f505f224d273ec28d0eed363e01b8cc181b60d8a62bc5e9006d310627f85030ccd124675a8477838600da228c20902dd07a66c7852b0a7211dc5b3908108ee14ac227821d03d2113435c849100462d9c3b185390a62363c1a18125084e11443d08c390f6e1e243e18c57024e310262bc07702b202fc04c8c4185be2824444c9ff129625841ee897a88a314c429581e90ec611dc2278025043a113435c819d0d66008c7f68b6708a214e46c781250016310462b878f19820d7406d888899830eac19a855498af19a4213852b03d211dc22686b3188214e43b1800b043a113c01286b9033a008c03b84911fda2d9c2288d8f024a1e243ec8c57024e0b7c8014c578a6214ac44483fd017e1552620c53908ee14ac0f48763089a1acc00585d1089e009410e86b9033a008c7f68b6708a2363c09290eb2122222401b83ab041a1f441b18593213111de29581e90a72363c356903b210207a4295863d1a5e008c29886ad20761abc29c8d8f043a11dc61c87b70f121f0c03b80191882049c2f78ffa988305647e78ffa8f5b3fe44ef447783d214ac31e8d2f09ae009401185310ec61ab423b903b0d4e363c10e81250f5a3e123f6ca17129625ec14987ec8f5b174429587ad1cf922261ae8c2d0b263fc475a47ada1d6424401b8eb5041a30b41b183ab0b261f4430447638d2a1a8422641e98a6214ac6c7876303d2395450f4763824a363c3d681e90a56113c012821d089a1adc0ce853100463fb45b384511f0a287c87587628cb7425c4a441e98cb614ac3d68fed16ce114429c85311b1e049435d800b2102174450f90eb212200dc874820d036a07a4134465b8a561eb422780251fda2d9c228844d1b1e087434e86a5033a22243de8fe921d614e4005865b208922263d6852b089e009410e844d0d4a067434e8fed16ce114429c8d8f024a420429c800b21de41142958531143e14c429585e70c16182462087d68f5b1eb4444852b0d2e112426b903b0a7214c46c7903f21d6)))) (q (q (q (ReplayFast.packedGroup 6 0xffc2fe85250c2517f63e185fd0dba404c4d3870313fe387c4a586b90f1517f64e88295100e1e0c42888630bfa0a544d39175129632a45fa897a8bfb0a542fe917487ff1f0c2da87bb054a1edc11f83a5020627446cd90368793037c64b8a1d0bd2179c70889d107920ffc49090390d5a27fa490c7d119722b243cc836f052a0a945678d2a87ff1e6414a8807120641bc76b43c9854a38444e883c907fe277c2ab89210d4e1acc4d849219f0a1a262918e2b002a36721e4c7d11972054c19a918f0d6a006473a80bf017a022401b807705060f2471a43ff86de0a541ff86b50d663e14490893b0d1226aa1ffc36f052a0ffc01b8921177e26ac7158bf6977f2cec7158def0dba464449d43ff8f320a542ab880712062efc76b85990dba26f43e885231c8e0ffc6f74e1193a238444ef519185ce12e28bac9a716de24ba708c295054a28741b78799100e240c42885571c2200dc36e89bd1676285c4d386eb16de27fc4978ef10d5a45d44bd4b3b8f9a1acc2918b3aa31f0cd46f7518d8e5239ea8c5c2ff122d462635a916aa283136c29343ff87fe1dea855c28503223bea822c7fd10021f7c416805905660adc17e8182a0670ecc8194f298dde05fc54340df81be286a456c671115939861b88e6081c700140714d418f863502530c29314c129262988a48820b041461c439987323ca280ec66f20893f0633b901c9ee71ac47b94b578a562d5a7b6c7c71f8230047b648918f962242730c7991cc13d3e87590aa91630ba44584c198f32306256ac31d15a9038e7a780e29f9f19ac8a04b558f2a2d527a9c2131ea51ed66348fce820b1ed40824dad8f9e36b279ac0251e6944e62f4913892b30f144ac50cb8a6e432a7ddc0091f753e3618a8f8c9f131e5c7c44ee1852a3b825c0c293170143ee14290fa9e1f0a5478742198f3208625cac3db1729426e3c2909a9bc712fc6f14e3f883a38fa72bc23f1cad3bee1988efaa30f1c0c32151858e5e28da8b7c03d2179453e3e1878a9b5745bc3214a679412299c33b894a81bf14c406f914f1b55313e3d88c4f1b4d460e4ef8993125e269c4bd829b1b462e0a8c0c1950c8545fe0c88642a2fb27fc3358a669cf71b7c73d517b8f821e2a3cec2b30f3a21428bcc36b032607dc0f9827f03a1037e29880dea2ef1f4455e5049832641221b5c18d1ccd037e1b58c9713be037c65c900294c301741768a6086d7287406f836b13be3a74801d15f13a10dae1b5900313bd45d6321917382e22eb2801c0df13a2156c48cc919138624ba1b5d00306d52e565ca82f312290dae1b58a1ca2e3063453f516fa076429e8538e370db145ae19b878c86d7264c06f916b06d645b6197879086d745ac1b5831714910dae4e8892f13e616a44d3883d121e1fcc1b5897aa2d7264c06f80a3138641da88bccdb13e544061978c6899731f4465c4b8385360bcc5c1506f8dd6285a801c7cd1b57037c3c54bf78d1224ea5cac2e905da246a5a4c29b1b462fd2524c5390a6e36ac8a88bf693a728742d489d081f7011c07d807293870cdc3c8460f860624ba278c4e109b21dea06fc52b01bd109618b8ee281bf41bc52489d301be1f0c2da8881228e1edc3818acd01fa040c212859709e2183a06fca4920de274c35783f316921a9c35780df0cd22e548018703138533fe67f91471b4d2e5606f83170a7214dc005818d1dda3e5c32380691599274e8378a4913a645543e185b511021edc11f8b95074a430e081860c972b22042da8cf3156e29b426d90c31729274e524906f2202445c35c89d2a2031f0c2da88810f6e369c26a84db218644028b4cb851729445e8378a4921b21af48aa87c31102445c6d3515b8f862bb28abca110dbe30346698a86a29f1f0c64b50d98f823f0452e8f6c9e0f09dc5754a4994922822721c2eb0606245a458c8b11c852926298852b20de455c29590d91492453c7838a1d1326285c4ff894b12f6258417589069e0f453c5248f0720de33bc8ad4f07942e28744c98f0713fd429601990a4a2cf18544ff50d9a0de1ae486c516589c21c9273cc6eb1cf1458e4e8916193be457e2ad892ea2bb0a544b0515b94920fca8acc72914212926295853120de29248abc6ad2071406e1978069029e3f3a807c9d1200310c44de4a498a6229226bec235046e0b22524ca1d13fe29248a7906f0cd235f435c89d1137a10c480d4d7da29e292464b906f0cd2373c8004a4993fe41bc52486b9229e264c6be8a171ef31bac4e889bd201e269a6bed14f132641bc52486b9192e19a47bc8c6f0c2a285c37589d1137a35f44bd4f798fa20cb46548f7890db21b43d24a49a0de325c8a786bd08f619a46e7899318ce091e63786150bf2373c29c85370016056c8ab86dd142e252c4e889a718323a443978909121622fc4078bd1048e425c1518be3085a2924288515783822a546b6812d200a0f52807d00f17b545562988c968d130c0c34451538b6e01da8a8c1690015453e83790db8d66436a8a6c55713a1452e11a823b081545262ac89caa28f1c5c2dd87b69afb10c46be4d019a023c7a8a2c07d05ee0b4a525c05f1495450e46788da9a8f0a6c3cc83691d220ebc6a3514184de1cc45dc513f8e32062c323513d959a1ef4323823b074944ee0c99056a153132485448239046050a89ccdb70d9e16dc06a8596a26f27e44c4899d02ca) (ReplayFast.packedGroup 6 0x38520dac037001612cc109816f0c7e39b2093d03922aa3dfc04d83cd079e3bc46548e9d06461f0c3348037023e0d647f98a09142e269c50e89611296456470a411f8966396c53e91910e4e1b745048a17134e27fc4b08cff1295026e8b1809b006200d40da8127068640e48aa811f1b2604ce35c801322d60cdc6ce86071ce9047e0da812722aa40e43e185b50f761edc63683650dba28244d389ff12f625844a591951e99026e0da8127068640e48aa83ab14ca026c35c8d928137455481c83ab14ca06d40938aab0ba2026c01b85e70a2e14e4099800b09620d741ad811f04121f6c30544b19fe60d64500897b1f46182c2cc8a1d16762582099c51708c612c4848409b806617a406d8539013604cc3c586050c0e165c8288be91c792aae8aa9039075629946ca8037096614e429b800b184227dc8dc8e6c875706d40938343207245540e08bf71b2506d6093915520723dfc0da83ab084a03760188035042214dc1b180dd1c4d29963e185b50f760e5452c851d1b010eae19182df197e022472c41b59efe06d40e08c37006e179c28b85390132299417280d9023e072c61683ab043a182a0e0cf11110106d67bf8ca91d3a0c8c3e1866905ba0b7c61b81cb185a0224759836501b245f40e090e6824f455481c86ad1a5606d455581b5024e455469590390d5a366c75a81cf0a723e7a75ac5391a5630dc04c8a652196047c2c685930a2e182a6cdcd9b22a906d68b38539006200d429b800b036a061c75a5167a072455469586ad1b36396c8b38187206e447c3228c2d08861144013516797de396a88fd03722f938f688f84929b37365401b85e722cd049e8aa8d2b20721ab471e812715572aac06e91b695572aac106835b06c6366c06c917d0c852aae5558cca824f049c65d4d2b8b6a34aa093cef1039e1ab43e18127006e179c29c8f9f22cf12cc8b385b7235a1f6a7cfd1c1238646fc21d84430c7e3e7c00551bfa37e19128e1d1bf0c8547068e086450c8240dc0f451c18876110c0058d9b0c863e7e22887209b3722e46cd81e8824f17a46ca81269c7b3bc43568013066e38f40188539013a17ba71ecf9f03a2061c6168e3d03ed46fe45c835a86ab39a41aa8e5709aa165a8dec35d06b6036406e8ed321c546ee5858e58a37303648be4207847a081a496c9cf137615c449651b7a3620d8a8dac031006a098477b836306b607c406c81e8a3671f3435a878aa36314e41068e58848f1a9c54940df81be091c6e78960a35f0cd40a98e74a35b082c6db86d8a357372c35e878aa24f1f0c8934d2b8f8634ac3dd51a994121fb650887ed12c13b7e1498edea2cf14dc29c908122ce165a759c363041a05b45328eb305b942e610e87da9c4f427485c83231c4d469e081860a970b191411e8640899f036c26790ea90b3048c0198b8510b2182a8d2c29305d234a26cac53701b614e44fb800a824f052406d81331b2a1f6c09384cf8c16133c82850a3866e20a261bc0db00620f3c53283631b2a14e41ae808d0fb614dc851800b164605b48288d6d00460eaa440c7c30b6a220461b8a5909b618228d1ca1723431bac4ff519f80ba0ada8cec3431b25466e0e881f4820b1f140828eee85030a048ccc1bb03e9270e35a89c2a207440c1b04f55939e27f44dd84311ea9455e24d849909ae149a212ca09134e27fc50b894b142245643358fb522ae25840b88424a31b1ae48c689d0a32f1b7c606519585d20bc44984b7785d22dda8c6ca01141227fc4f98a17137a4634508517f8b7a2974566917ea32708ec0ce51918426070473686d705ba12cc133874ea30708f40ce517d847e0eaa599c0911665449e8938c369a5334a43d45123a246396a8b3c0d91b6d451e19a8c68a2471c148774fef83263fba86ccc731439387e4e88e1f13e541fe3878c14a06f008c81b506f8c86191426f8207206f00843905003831a446a7c2c021032a2a02462ca09134e287450b8a1112f6252c81a91590cee3f044628b969ef30cbc71ace691cd60b140ca8069004d387e2d48a1c98771c0c61d81258c8e04943214e119b2a085a6fbc9bd1de225ea3fbc45d1bed05e63fb87fd002205e40f04def81023b026cfc6a71a39366e06c83629b130a4c4074d2ba28e296267fcd89164130de89187b697ef1ae44e14bbf88a6124a532c2df14ca0b9259dc2931e192c8e25a907e95931ab43c94247932625841238ac90f8633fa564c9d113be2b24591831718d240e2591cc67159f0cb43578f3095931f343538b2322bd091e5048961048e43642da87c31ca2404c50087c3142e40e48ad917d18da460a123cac922ce091a564c7991439091e5648acf134e28744ff8a1706d23de4335847b15c2091c8734acf942e269c50e89ff12f60da4375829b1b3d2b263e68aed0f9a269c4bd918305362c8c43586b510ba2fd44a5492183ee07cc12b81d08bfb299c50b43f780ca002a1e4c66b181a23145d240df81be325c1e483f70bfa282248cc333186d17f630a87d113fe149665d903887ef0fdc2da87c30f6e282430a861d07ff27fc3818a1087ef282481c861513a2179c2f483f713be28744ff86ad2006156c778891887ef187430a803713fe284437d8b3a879328244c980df192e179c1e485b50f861edc3dd83ff156e136c30983f70f1d0ffe3e185b50f6e1eec11f8365054a2ffc1d28103020e)) (q (ReplayFast.packedGroup 6 0xd4019888101661a8c34a87630e36087410383571cd246f41eb8c37062e165c16182c503121d221abc4ab0a29081e04d9155026600cc01a8e5b043a02cc34a86a30a6206d44408207186e165c06c8357075a28744ff896106b2285c4d3902312950d5e0e2800505ba29242798ad4840f026c8aa8133006600d472d821d110206d405986950e3600243b186a10d460f5c103844d232605bc1ab859709f213f4333444d86b60d7410480d90b2a14540134207840e30b210ec7db0b1a082410e836107ae08ec0e284508167396c00480050136455409981b5006a00cc44083ef095a06e40e2816902da0f5c1b18c2d0b1a02cc243911f0c8502ce38d80b3089a081c28a8e68840f2d0c1b283591fe6287410387a6816711ac28b87911dfe182c059801486ab269c16bca17129630344ff41b598be396a099d1550136380c8aa809b0266396c0048531036a1f44565878b0d2a1a8423981eb006e12444ac919305ad07ae004800500620f1c3a68604836b14c472d80090266026c0f586a108e606d416b84910062036c3a68e8d06c10b5e0b4816b05ae199a0dac5311cb6002404d81eb0d4211cc099915511021a54351800506ca0d5424880310e9a18141d68a1d0b1639a42d981b486ab0d942988e5b0012026c0f586a108e6455444081330d2a1c6c1ac8669000a3fcc0b4823b0cce1f6c3938b230da6141c50e87a712162f443ab8a1683d7396c099809b03d60d54248803101b61d341b0816d0cc10d560b4816b0cc20b5e591835a83d7026c8aa85311cb6002409988b108e61e44002888105ae07ac734838f0576397c2d9851d09223d3c5f4849c83d70d941738009116211cc00281eb23261244018874d0c0e23541d684ce83d706e478d874d04b631ec59181eb23690b5e8aa8009000a220404d8487223e190c320818b03d212143ed91a6840f242445f89ff201e250a099c09b1cb6001400482070d4214c423986890136455472d82070a621a8434a86a311021b2c7d882130012001406d83c706c23d4c32c813302de0d541c6910c840f026c8aa88811cb61b2c109853116520f3c1e380db06c20d946c7820705ae0d548778e6885af026c5948123025a0eb4004800502661e4417382d7099f133c2c5ccc912c1133e50a89791292257c4fe89a50cb60a4c78342d798d60b5a099c123025a0eb404d84cf003204cc42c9153016d04ce099892c840f026c3658b29024614c40048005040e44e473686430c82162c0b4860b090a19926c7c2130d962ca406d8361024614c40048a7d0cbe19847a9858b08e605a43228d2b890a182a365cd950d95332650b89a7129627fc3758dc6998319743ba4c618046318265fc33511dd317e259874514f930de27e84f91721304e2dd8a5d14b22e5610483609677269c664894a965314945798a730cc12c8e133874c95cb1a8475f4ac98f8a3bba555c9d114f326f4532c571125d29260e28b9118160b7427e8fe09163199432f82650e991b4e04d800b089a18143a691b7236242dc06c859506b6138c59446cba18a2c2a344d0c52165181e33081c302da363a302c667216605b466045d1942e27fc36f8a108a4b199477b865e899f11cc53c800a890f1a54243906e840f11cc1038a7e895b13f427c865e87df1984280866484bf110c52c4207a2a21992093cb952315047e7f18f5481bf1f348c440dd921228f204dc53122aa1e1406f91552072026c08f918f0d661a242f380dd1b59047e8aa809b0fa240e448c811f183a0e1419489591f322b2420782c51da6054c07d8360823f455404d87d118be40e467789190686047c6c983c50fa22b2460983c5078e0fbc28b8036823f455481c809b19de1f4448c8105233a455404d87d10a4903763e88cba8137455481c809b0f9a2b9204dd1550136047c06e8127040e23143e185b507221eea103d155224e133c256825f1cd21c940108e85040d097e2d984af21d637d41eb825f0db5133e89184ad0e0e1f6c6f282110da643ac1eb44ada00a421c87483d70fb614e459190ea824f037408f809b024e46f41c88e69118a25ec29c84ad0dba282450b89a713fe252c30a83c90e4e46ea256c53921de3962093c0dd023e026c8aa8d2b024e23121d5c61d0d95070633b8b96824f448c7a340dd823e026c8aa903922b60c5c61b8c690f2219a406e8fb10a2e049c1ac8a1d1412285c4d389ff129628448ac8c0d1d622372093d1550bce0c5c29b84b30a72292472d908104260d541618361058a05a42c68a95014a182a06ed15520720c5c634915b05ba0b7c8de8e69071a16cc28e8eaf1d120b1c04480a50c16179c01b909d01ba10dc256871b2131047e04d8ae12071026e1a1903922aa026c08f83ab099e049c6c987c30b6a1eec0e08393033a3f1c72d44cf823e026c1d6903922aa299416b43ab823e026c1d691551a560eac258ca1d084b282450b89a712f625844a5837904ee06a445843aba2aa34ac81c811f01360eb409382d7826628720dac5e90246133a099c9d113be269c4bd8961125e0de4530412780260cdc83083d7006a04ca08fc09b20723dfc09381b5084a0f3c1e680370a6e12cc08f85391cb60b5c8408213230605ba0dad1552072049c5328f7f002a026c1e683cf0d5a31a416b81b51fe628745048a17134e25844a5903522b20eaa0dac5370a7206d403a43ab8cee) (ReplayFast.packedGroup 6 0x173a022c04508c6004c047809101160cc4299800b030a3ecc45983d8810f0cc4034814d18a10116231808f01160cc400980450a66002c0c28fb3006e11a424a851320d90116231808f0122022c294808701121adc35886690662004c0228153014a05340e880371c9a10dc00581851f650746213803504fe002421b81d121f6009a13fc00b05960e1475e404588c614a404486b11fda1ae40478331002631440348e85086e01140c28fb3006e274450d8fcb0bd609fa490c6b9143d118e198846308f301b47a0446381121ae480c427f8a3a12545a8860a837706141cd8b7a8113021c1988013011200cc047808d028e45e476281bb00123c020ddc3310112051c62880691d8a023c043808d002600cc6ce8921031e009c28e8c968113021c198801315f2314472e814d15c206ec01b846908c613cc724849d000a0224490818f004e110480c41bb9cba021c198801304fe3bec0fa8185037611e4045908a95f3021c198801300da019403480a5166a011457c849908c6119401b809d04fe466259ac009030a0dac59a80371c9211a477f4af9808a10dc5428027050a39ea043c33100261a940de8087006e11ac72e849b00ca13dc57c8af50139021e3528331002603dc043812d028e002c628846700d2126c24c84d71d0b2a1489a8026837b06f413f81f4809b01340054e7b9cd607d420282db03a139ae01a803104fe07d457984049cbb0cc40098c51093612640a684d71c9b2a147db8026966f2cdc01b447983a200d401884789c93002c04e8185036e07ca23cc4791c7b001c04e4c33810e051c6194e27860e0a6402982b484c31e2c3e882609c2322f47418ac10c2e44745be4df98d2e19026f4c06d192d37963db84db0c25378e27b85030c2136b66d68dc70a1937861648dc7831a36862968da09b5b36b46e1c5291ff536b685180191b353686297800a9b3701bc1978f3f017d29c617881a914e22e926cac52b22a9364e2b78a1a8b8b1f0c3dc87b70b8a369a6c7c9bd13a22ac62b785710ad2286c49789f3065e2ac269dc3371be134a65308df10135298619083331a5204cc86489a7065a25844bd89d1066e24bc4c9836714c234ea694c32d12c22744190897b05260cdc4978333134e27a483a89f3229e2874790837916de21444038aaf064225ec19b833305ce1e2c3be896105262744497805d134e41d44f987c3143a0de42d08d2896730b14735806f1671213e2958132848b057412282230362213c13c4d8d8d2a0fbc7b04d7586f209dc6fc83e0842b36dc3238195031a35d410a4d4f8f8e3932692c11302220b4213ac2750eb933de4e8900113fd0bce179892a99a708e411f840a99930a7c3ef4ca78d32363263cc935061e246a4ebcd8717c527264e4855913ad292e5258a6898d7051c8314c5fa0d2438a1a4c29506ce0d2262bc371209e39820d6c7310359315677d816903a130ae11782169827064c5f8c32b05852216442882e835b06b475b4be9837e329a42cc08d10b12e1e345868d126d2a0e5c38a13150627e25c3cbf11a9e251a5a7c2f51339289617a8a24968709dc86a4b0d90120dec3fe4ad599a62e1a365c7bb0d961eda3b1c76313661a2c5014ac98eda095436b4ab59e921e1a556c7111f912a0e34389449493395c7994a158d623dc24afc51709f2182c056849492b31a5c5c24949866230aa4a1cab50f0d24b624481f0920b10d45418de291c31aec72e488187f20ff473a4859862a0b7a3b1c6730cf226da143c287031e07da0c5c18b0c851d0e56680270f7a08ec32146d386563cc2365cc091a491a266d087ba83c70a1420281e304811a063428687126d196e1bc8a688c0f23b45568d208c0b119c24944218842197a300c4730cbd17c617e89128b270de48d2458d8f2a41f22c5c8bf15b916263418b6c8a2b241442e42f788b206a417b807d1bc23c7a267c7471c9112ae0df8321090f305c60743c58e8e1b6a12ec32f11dd083688c815883d7185c73d41338166026c09981eb0d361f3c10685f10f1a0cd48b1420d813602cc0f5869b089a083412bcb5b006d0836099809b03d61a6c3e780b3089a149410685f508de2ca412e8487001508362268c570e860a0c5a788e10c0243fa0f5c0b3041a036c09881eb13ee396a0f5c0b3041a04c406d85f1006204cc04d8257006200cc3a6800903d6370c303420d8166026c1e285370a7214c4106800b18be17d2106c5930a6214dc04d85e7041a396a1e2c1330166026c255810515920f0c1e28589006e3f6c60984ff1bd21132255c0b3013612ac34a86a10a6e14e42988593001608342f38ebe895702cc04d844d006e2ca40da908e826702cc04d81330d36113472d8b5b006e17a42f88c96890f06d4586444d89fe140c32f41338166026c09985391cb600242988593041a00c409889f70e9a181c6e1860486af285c4ff86811379083601b820d06c62ca413386a108e631e2130ca3b134d09762fa8cf70a49095e7088362840f096c12b8660836b09741308660826702cc04d8c41006a00cc72d8593038a3a5a059d155013604cc059869b0f9a1d0428d87790ee208e43ed86088167026c8aa8133036a00cc4408e5b001214c405987d115962afc34a86a10ec61c6c00c8207078646bc555421d93be25844bd8c55125d081e85c8357070e1132059ce5b0012026c8aa8133036a))) (q (q (ReplayFast.packedGroup 6 0xe447f78015045e3b4402382c51c121e240c6863f001614cc21184991ff5085e1178ed1042e2b340378e09046718fc2a64217846608bc76880470f820e446ce8e33042e009c38f806f0426293210bc04700ca137c26d852b042e005447c8789093938ce0328dc29b3b011c1178ed10f821f143e183911ce20d840948d9d058a14ac7224d9d86c204a418b8e5f0f122be41eb8fd3006a450429685290a5619846ce8e4508961532119c22f1da20084119852b167108be023806507221ebc7518e331d1a300c117854905913a3662f816b045e002c74681091d2e0b143c4841f0c813a360398027058a293426e87890c81011e1c887bb008e3a34751c5b90265011e1c887b90f76138473d80051d2e337c0138c4d008e3cd274bc02102122932746c3910f721eec2708e7b1c6608cc601802718be04240b58a4c80cb0e441978db105860b14099806900ca2ce411780271d1a1ee427087ba9d1b0e4419782c31b6204cc162806900ca2ce40b58a311d192ce61c88b389d1b1f0c1c88de9865e37a416248f987220b0c16288f91da601bc59ccf5d1ce1085e1c8832d1ede42841628b3900ce01bc3848c4d01c200c409482171ce13a1664491569cf70e443dc87bb153a2b3438c80ff20d206342474403996e108c332420d8dd630a20f2d16d041a3b9404881e50806154a739c729038123a63cd88e89a371c0c68d4a9991e6290c0d482f911f6232c33d86510f020b4c16781190c3e19540d187f10ac601f40408da90fbe2a640ef429184720a4251cca3906ed397629186b70935393614586b7183528e652d8a389c930a547b44dc98b823a926c9c06b029e02da6c8c5631a653616010820b1df9340e3c787910d6a1f6261ac46d0aa507b661a887903d9308e2df8c22966b11b420f8efe8117004c195808f01162cd40054cd7a2ae13dc24d4bb19f321012106c32f1762331c091820c998311b45d48d2309ee22c2643cf2b190d31b665a8c6b9e4a19925a9c0150939024e515846f037e1a641f78be90126002c6058f1916a53156190882892331f4448c4ac5958a1e1a61fce570216191c26e841d205a009a275c4eb0951180609989e8895b3d1401b4421884212b43004c33990228725edc5371cb6071465b4ba78a6e14e400581b9196d2dee0048cb6969b27442cd89e89683084c5184b1f92ca39cc4bc4af986c20d6c0948df4950f0eb41ad90c8934b16848044921934a16844cb48ff9a06322a22bc1a908ae1cbc32a46899dc242ec6f644978a2e1822217c5c10d110dfe4d3896112f63a8c50e42eda142009a078c92f05da0a4c16682a50c4e215441d88bf12960ce419e817d07b62e9c15882b513a20d9402980f1150e285c6908a1106fe1f141f88a1d11fe24844c9437f9a421a0c0be8497194a282450e8ca306fe1bac4de8ce50c6210bc6e44a879f061f3c4de8b4d15de003c58f8a0893c33c8440749219842368206fc9d101be364a1ecc6ed1d55037e23d88bf01be0f641ab8a8714390f664e88571125e15a44f989ff10aa1f0c4908c9b07b2269a06fc9d10ae224bc2b489f313fe037c4f089a714121a6c65c4a8793a215c4497847b19ee27fc50b8bdb0dd628246728d3b129524863e18ca91936372c4bd89a7187e252a1ecc9ff13a215bc50d88bf06ca0de41b38a1d1326248450b8a51142215a44f987c307b228e63dd870b180124864e8887b01bf248423d89d113fe215445f8a6501be252c17e817d169a360c54449e193a222fc30a866f151205f44a580df14c924861bc8367143a39544c945ef812217ba436ca090cee25ec0d482eb05261e94436890910be364445948d5833e3b02459c97b141206a476048a5832a009a440cbf7125d1dae24e85290a5e1d9c46a80748beb11142a680510c8a05c415c451382fa1a0c3758d8489af1a843568a0913fe05f456e44ab90aa229417f89d11dbe2dbc02e897b052a0ae44c98171026627a42b689f31efe252c0be89ff0d5a453c50e85a119ae151222ac45508ae28e224bc17d1a422b746528a1c891b10442304223950e1d6475d822303aa42d2231c9e113ce27c42cd89ce8807123400c43d98f860dde3dc87b707263002165c85310d635bc15c829904ff1f7c1bb87fc83c7395c7bb41bd9b6601b43d98da7033711042a640b58d4612aa031c013066206f41458fc31df600dc0a38063047a08bc11d906103c5018e009804505160cc47e18efb037209fc0a380270336018c8a884670876125c1658c6b081e04b408380b485971dac6fc40638662018c619427f8046009428f819b08861c44660849683a319b450441bb8d621b4a043c331002631540fa4045808a0cc400980bb1682021c4a4806d00ca051c0e8827f05960f640dd840304fe01144a4814700260cc43528437837a00da201c9211b3a12648ab84d7050e009a0ddc04500260cc405d80651292051c13f82cb03750f66845855284ff07440228b2f04fe021c00986a508d6126c2898027031e0a1477d427f806a01144a481470662004c13f86b91efe31b444084031ede466a13fc04500260cc405d806d1682287a0e8c04500260cc405d806d1682074464486b91fed07460098331008a25240a382cb1682074413f42cb830a3ecc01b427f80260cc402283f70175074629985f48377108c005404588c614a40458087008a06ec7d5408989c2) (ReplayFast.packedGroup 6 0x154c0198f2c97531ab45d4846d189213dc8ab4e7b801245c2739c28d0ee9375603483150589085673d87031ca22a74545810b0429346e38c9180890b12147eb4cc5865e3b5265ec8a50585315637d8cbc980f10242078259051d2cee084909294db1c0c54e87b70216009c11d8c3f1a5d21b64368133096e13f47998dd490db1b6479988b890d31c243db8a6d09ba346a243c69f037e121c190831f125e21a41728a1b0cc229dc04a912a90d321b424383190642286c18f89ff12c239cc5088617037e1a7c1d686650cc2301c4c99013134e0d9c14a880f100e21a4428834b146a45d40fc817113a205bc6d04487837e1a7c243486d837e1a7c307c313182e3e922aec1871b4104fe09f8a1c8a2b15744f9450b80a201ac30782b28383264c29585291b4232644ef81c12146061c49791870c86287436e836f1fb21e4462a8909066625ec42f82619706269a0e0c9930a56326414a82a50a2a28741b7871d0dba070432281711fb2242442a82b105ce1e420e0cdb701ca1bec50b86dd06de252c2958c991b420a5422289bd0f161e447be868f05ce1f4413089a71212242c48782771c2a21545e887f3190e1d743938cc507d22cec2858f1d02260ec452a81c114111c763208643214e22e471f84fd0dad145638191870c82429c45c8e3f09fa1c721ffc6c313fe14542958da11f460fc41ff8a1c87e314ac6d08fa313d20b9c3cb83f11f3d143e287886c9f47084c3208f531c7e39b27cfc9a706f21b7437d8db7142e28ec48787f316760eb461080fd13ed145617389ff21460c84199892f134e25ec29585291b42277c109818700fa461c321816f143a3c8436e819f06f214547604f7d854a1d4c3c587a10fb20ccc1f983f11b4119663c8878f0d661f62265c009000a454432c864285970bf40be86710c2a22f44298b210c660dd415a84cb085a1dfc1654f77833e06a44bd832301220b82584c323198e3b9458481e49ee31f0c6544123824604841724d499a921e927b4c6a51ef91396335872f09ca1d5a0d8c6150c3606c27aec6270ea60b5c4a584e70d062f8a032c03300c9216e4ff8a0912f6252c175885a88571f842158a5490b70a4c590885b14c517362e6810c9eab0a6c6d18c8a9ea71b5c27e86d8952f1d1454b4f4f9e9e00d4108835b04ce135629985310dae1b6c26a84b69e9f3d4c7a782c29ea73d4c18b8b4107ad3d4e60e838506523d3e76982c506c214a407d4af795ba2bdc7a644838dc209dc606868316b22f94393872b0eba16842d2866103b6120c0cf8b9a87e31e2c3c883f107f230826fec3cd1bf93d3613b868303b1394e52c87c10b92394a7a3c32f00da02ea7a2c3350f21380670089a69e8300cc01a83d499af25843a985f90ad226f479f86a104ba11b400a8cd70cbd3cfe35c87911e7e274435c8529229e0cdc2b0c92f13e615844ef4f3f8d72453c5fb91169e53011c4c942238cd63ca437782229e6727cc4e88cdb1e66274279acf1b13e53cce5fb87e687af0d841ad812907ad3cae3f389d09e4b15dc4f94f1b9a7e277a712c02318c238941ae4f119412269c4bd894b17ea264a0abd11902ad341e1098360937316746a48c288873119c21c8492925324a42b389d884d300dc0e18f650e8e09a2495d0311e2224ac297852d0a52002c6af818d13721a5c6834f11a0623c4434b852921353c66090860a9e233c448184ad38c8619040ca8ad29e2314bc29685290016426c0c68d069e0f24a42b989ca9dfb1a5c77e4f01847a066277ec44d0a492e9e3518ba693b7276c4e6903d0a6226fa4edc9db207a15bc29889aa93b726e42ab853113b53bb60978e749d8b0f1c1ad4ebda0c22bca5e7c66107de1d3217dc92f05f625ea2bcc61713fd019e192852f00ce0e6c76282c283df1f1455e406785da137c270852f179e136c19280671d7a00240dc81851dba05bc0f7871b0da23c6c29486610cce1a942398c41140a15e20f7c69f051607ba76fc4171f49019e19282c50586019c762c1851d7b14b400542ed864a320c54282ec9d771e9450e4eb5830a3682759ce5b13d13aae50d869f1ac206e45188da121053a8e2d089d09d2f36844e84e8d82a62522739c1bf0d3e358261cc6dd0dd630e450e4e5d8a522742722c9d11c6716844f44c7588d631d26d2c9c50cfe272a6cec315198d2f7e0098e5c967301bc6c04a7382d20722045c465011528ae5f48093037e28ac539812d05c12b662e087ba87830cc456c41c190e628dc1e0872f03810dde1bb8acd0b8e0e543dd4ab38fa21e4a301c6ad18d2111465d8e5f093a180c5ef854c95231c0c526c7b70c8223e626e8da48aab1d541f4453b8f76171c66f4423980615247b1407386522aca032c03507ad011e039853513be011c3e18065045f27cc10bc561125d01ce02387c10f8601941c8822f1da2085c211853b058a01cc07d8c0906c2084c00585330aa914ee0238423042e04cc1178ed10f821f140328391065a0c5c72f87890a760b2487180fb18120d8488186d104260724330800b0a66107c03a8ffa8a770e4411e8ed3033239c41b08af916720024094802318120f5c36d8035096d108e211822f1da21c6438183911fde085c09986dd008e1f043e2806501f60d8424781f900123bb40c6816d0f1229fc29d8a91141227a44d38a171422252c3cd91590756450c739442380ca)) (q (ReplayFast.packedGroup 6 0x17bc1d0852b0a6e14e482e8c5e8bdf11cc2da876503ba14ac04d81330a0217bc29886cb0d2a2f6a365ca111f6624522f7c4730b6a1d940ee852b013604cc28083f30d4645fc48e447383ba14ac04d81330bde11cc3e18a9f0f1e2c9419a86ca88e714ac2f78765122614c419181dd013604cc29b85390016071417082dd011a11cc61b8f4118821f14679916888e711cc59190b2922714c4489491d9422264c4bd829b1229244e2f7852b0136244c3b28ba6922b285c1ab8914922717bc3b2852b026607742808a11142e264c4a5897b137a1a3c14d8913122b27fc67b8fd0922704cc1f9809b0d2a39ec72d47658a56026c099825d17ee0fca34dca1112c2285c4ff8bc9129517be295853122c511be237865e8583041c11d82c1074914061ee884f202511d634782770dbe2b54690443193c61a6c50743dd94221e6c4f443778f860dda08fc0dd0a523caa07ec263039d037648989351226037407e89c3142d03f606e83dd01fa14d406e89f3142e07a44898a930f9a1a9c3c7894b0a623c84294811f132e26544a8899d052610c430a817d100e22ec68a411f92c214c479085290526047c23a873d0eca052454d44758a52192c2988f210526047c299850108ea15dc2f5c08f0bda154a280c5290c9614c47908293023e28c42f580650a022c2c4d9411f8c962804435885d17ea047a280c64b0a5214c429985ef0aa611d427980350a021844304814f0baa00942708e7c8bdf06a4173866900f23b047e289fe8a6b25ec0f4c91314620c8c2f78b330031037648980dd03d200642f7897a83d328c419b8b3312f5037648980dd03d2372c3e189f283d3037416685290ea603f4325891313e61f0c8d581e906ee299a0f4c78b10d21af206ec0fd13e625842988a310a6614a406e864b0a623c8416687531462252c50e89a7118a319c1758513042627fc7cf89151ea617b448e40dd92623c844b08a1d137a269c06f80dd13fd03f648980fd1a76282207ec94f13e603f40ee8a17122600642f7897b1296269c4b089130f861e3c173914f003217bc29485310cd21f0c0f483638d2a28220f4c277052633dc4ff817d03d22bac88290c90c2e28e450841e986ca0d9c3dd89931f0e300207ec9f3129e25844a58913003217bc29485310a6a14cc5188963142e25f44b4896512da25e44b985a105fa1e5c2898d7512e20eb48648695135a29fc0f4816b01fa0d8a4bec96312fa285a4d6c69514fe45440b58af917a525f629485310a66282479089d113d2269c50e85a106f2144c5b889ff12121a5453f885522e5258e7018a088bdf14a429a83230bdd135603284d48a270bf451e83790a2624224a7c913126b326c3e889f292631abc7dc491d8a6214d451885771a3227dc79b8c209237318488f8d2e922b14c429a85331462084c73686d71ea63a9c25b874f04ce38942a948eb8ae226f22f8ca1d13a223ac4978e33129e242442a896106f22dbc14a857112fd0bfe17f891b0be2245217fc91d06060bfc49a491d92a20c2449849138a522aaa475c997123615c44ca47c18c2a35fa34dc79b13cd15de5188f6509a911f62bb892e87bb077450b42f794c2370213ec1dd1a821e3a0eec27d0f8234340ee82f716ca274217bc1dd13a229348bd86b50d3611f4475427d85ee0f7413e48eb9f6e3f0a17bd05304fb1f0413e8f6b05ed11f63e08f6a85ef07744e8427da2f61acc13e8b65155509f68bd869b14122fac23e81dd1f6e45ec35986b50cd2185417b89a9138224e448f8955130209f48358303001e1e7c53742f788fa18545f58fb722f61acc34d86b50cd2293429482f712ce25b44b1896b0f3e1164888880285ef45ec35985290d6a0bdc49b893b0aca244a17bd17b0d6614a423e861517d63edc0d482f7135a26ac4bf8953123a01f43cf82eb1b460b4a17bc52908fa18545f5892f05ee277a23ec1dd22f61acc52689b1138a2494294856513a907760ee905322f61acc53c43af875e3d520eec53d03ba45ec3598d8e83bb14f48bd86b30f8207746548aaa87bb1f0459281dd949a27fc8bd869b141245ec35a86b3137a1e840ee896108fa24d44b281a905d623fc4be83dd16ca43ca23ec1dd12f645ec35a869b0d6629343d0894b1e222fd45b28cf7111107764b0885d117a18548bd86690d6a1acc4de81dd1f9223ac4998beb02fa2d94544896883bb218446587f110ba22f430a893512ca06a478f817d05d611f40ee48eb90ba214c45e87c1149a45ec35a86b3137a3c2c7e4893311d62c841b28baa9f9345ec35a866912963f1643088cb0fe2217445e861503523c7c0be8fcd08fb11f468a4fc392c227fc4c989a71296282464c8e48936726c44a9897f126e265472489b29f6f436c8bd4e538a56026a5b2c7c11ca62d923a8c03300621d427d9d15d13253eae19682c491d725344b888eb1265293638686a70f82293247cc8f90f6d3e960a987d3081d3e8e354907e95b70b7c56d812102ad08b6202839d045a0d6a1cec28f04aa0d6a144cc01073a0a227bec2831f8938be12d803686eb054c309427f9c5e0dd413f82b89e67170484a4c6b98d6197a796c7cb0f7d32563938a569677005474240898f7602243dc4a6d8f8a0e6c64a8b3b19bd1716728853b1cae1712434c86914d93c7619786af0d2a02447728d9d1af239bc0b690611ea62bca742ce8522ae) (q (ReplayFast.packedGroup 6 0x23fa2bbc3170a5236842bb88ff85ba2a5404cc12d0131065e0b4819691d705c458e488b8d5a2c123ddd1411609078e3dd81e31ca1030e06187ea9053362c51d47b582a60c6c206474995c20054350846d093214a459a419183223002367cdc718f918ee2f6808f186918e61808a29158628f22e6c20d1319165e14c8059056905de67186310c5e05dc215459192e219fc4ba458d832a110c4d74577838a3682111c01d0445049e15281268a1f1e046da44e58c2a13921e4c6150791142e16688fe896319dc2c6425b84b62b220d6c1dd1a81035e2e08d4e81a319ac0d6400b81ae002a03bc0d10015013e027800a807300e40054007800e01da070c00701c1001600280e0812f001404b4099800a026204ec005013910062d0893887e336dc7a9439d9e820f54133857686bf01ac2e184450a990d76790828f93d225ec4e889a70b420a4c174888a846700bc35780d503d329843c840d5805e1abc41482330c4e2584024c3ff143d00be024870301aa08cc6db80e50df61b744b081c103d227444f48a1d0b4226f44b08f2110f628743d2890f0fe6242c5e88a171412252c33b85f919de269c4ed83791c2a0bf413b8d7509ce1cc4475802f07d107a64b081c1137a1c0c50e894b01aa3c846db86dd051e18e40f48da113be0d746868ca9134e0bfc28a8a3b06f23e7c2e189091f66153442a850a86bb36dc36e870301aa28744b08da112963c8428a87d10b86269c2a6837905fa01446f68f9f1f650a3e3c889610e0628741f88a1e838303544f48703143a3c8436e86ad04aa31a41f881c084ab3bc44978a1d13a2168407c89a70f4a0de40a6c4ab121103e618e8c6880931c0c06a8f2104661b74258804901f22874367814c81f30124258870301aa08cc6db87050df61b7407c863b1e4228740a6ca0912c227a44a5897b13a2168414982eb0f4a34c453140f98e061bec25883db01aa08cc36e814c809312c41ed870301aa08cc37d86dd009203e40a6c0a30a1e287207cc0f9029a01242cb83ad096208cc6db87030dba1f440a885910e0e1c1437d83871842102c665828f1bb6095481d86da81f305342cb83ad096208cc3838db70e0a1c0c37d86dd0b220e1c1ce8ff101f20d720a6c6fb009200641d684b104661c1c6db8705029a0cd41af84010812041c6b183f288031f441f9435f866a0e1c202828f04aa0d7c3a487b480931ab42cb83ad096208cc06a8db70e061b748a3804918d228c43c583f918421642024d14700921ab45e68ccb0876002c02786ad18d21e2c20083f90fa217322cbc4b10b2e1b3e3568445228e14a400a80748b2f12c41198db70e0a1bec31d83f30df61c146db84b10c760f6c11980d50e061b742cb463b8fa2170c0a88d168b2f28741a1850f9e42285c4b0894b137a30cc28789f289631c0c06a8f2104661bec36e8597096243244b08a1d1296269c17e8f9f1b41165e7908a170b2e28747908a0912c227a44a5897b134e27442d086770526164c1db8e15076a3c3402c872f19b9165e50e896113d2252c4bd89a713a216848ca8d7481a7034c4fb42d5831a400c5858fc7039d08ce11983171af22c3a119c6cf0b2e2b3c3828f79002a39a406a87071b6e1c0c36e87db1462253c11982d5075a2a1c1ae82110e92034c01b904d0c7e18ec7fd851709390b567908a1d141225ec4e889a713d2252c49789df00fa06a45d185a105aa34c43d249db8cee2f8c4d3423380de170c119904c929f165c3828e690d9e1f6c5188f790ac11f6e109818d18423f1c1eb46cf86521b3a2cbc7030df62b3c2cb86cf9af21e422cbc329062e319a12cc40f04b2102206ac0d51b2916564d78c668b2328744c989d1125e252c4b0830300ba3b8229ccdf1129e2a7a1e2ca1b0387328c65f87d8828b1d148ab40d58a5614c44e889df01aa4052059ce5b016612cc36781450a6200dc0e18590828b02cc36784b30a56396c00487070fb636dc38286fb028a17a42988f6102d20f1453f86451a56197a1e2c6971f3902ce2958e5b01aa1c1c0598531078a14e436d8c630b2200cc7ac89da8b2300247b045398e8a44e401b43c5841e0f12210cc8d1435035629c8e59084202cc6db80d50a56026c34a859514ba1d1447183ee88431c1c3ed8db70a5614c404d86950b22165c25986cf08422f4c65a8a4d02d200dc32281451a5516462f485e70b22297601b8f650789293600481c31b19287e0e08960816702cc6db80d90b22396c4fb8d1914f9042e3818a1c816714ac0598531143e36dc06c8e5b1a0e042c38186fb0a5602cc38283870fae430a302c43b0c0928ce0a9860a941f00dc3a28b3c84b309647cc4a0184a220324f1c717088e1724271452f803204867a3832f176e048429785290139270e0369064938306a41758671199d25b6178896c936736fc15c49ad8f760e4c52d8cc28f771eec2e58cde92fb046c22287af159a25e6035854c92e70a4c0be8cfa92db0de41498bbc92c72c1c158488b9db22dc22cfc32301222cac518420182622ca200fc88711162104404801f0402176c2cf495180da37124a7c3330fb124d62398a1c9263344431b4913942227fc50e835714662df2331ca770cc51d964d3896121b228ea365c52b0bdd1a2634489608a6f156c4ef412794760de40938bba88e711cc29585b50a6e41da2f7c09b0d4634a229bc47314ba) (ReplayFast.packedGroup 6 0x24bc557894b04ee0b9c4ef82cd0bf22c3443f88df121204f46858661033e0cd442e8861117a1fc4241856513fe180c4de4b0d8f220cbc4978aaf1296217c593833495b7277c37087a116aa0de414982e9121237b442f8df3146e1f8c29589e10c46189433087e1033e37ba3f1c9d10fc6203a489c913009d2476027812112f629744bd88d71422047c6258a1702421c9c280891d161e2582300d0c70b42180248ec9a712f61e845aa83791212247423d8f690a2637dc0e484ab125d24764ef89bd1d3a3fe246bc04f143a04848a7404f823e013c4ef44778fb2328a027c9f3009e11dc6258ca30f421f6465f82168393247477c414190fe242409c8b0d0f4d013e49a804f08ee312c4f98a1d14de41d40908c4b1542269c23b8f3f129629bc4978309142e09dc00a89f31422047c477831712c213cc4ff8d2102fa181c4618993107e1fcc7a688d70282067c1b283ad17b1013e50e804f08ee312c50b8501142227cc4bd8f3f13fe252c30b86df0d0625cc4b0825d042d013e23b811f189604843938cb51df2119c48e89d11e7e2b6c15283f3085e2f34221804f039229648814adba22e29368808960923b11146d081690c891a6e3708c2688ef26f408f851513bd10be322816919950cd64ef914512f50c76149869a823f312c090811f08ee0c7419a8a4d085e047c489c121157d1d2e497857113a112063e2878a823f047c23bc1210f21047e294812118961c9c57a812118961c9c08f874b0cc211c60b48a30823f285c0908c4b142211c408f892f08ee29844a589bd0d1e14044e88a1d206a269c4ff8c7d0b42317c5de89e888ef1f646518ba288e31c9c0908c4b023e2bd48a7842f974624ba08fcc4b0e4e348c197811e835b28c432f866108e211da057c7c30f1e17042178ad904fa15340578a588243048450b8bf50d4206b42408f7115561ca67b885fb8f8609f20abcadb134a0f2c0ab41ad942e2fd434a89ff0d421a8c4a581210cd212040d6897b1422185c50b86df0a0224740238b7c835b04843e1897b1422285c5fa869513fe185c36f86a10d46252c33485010f1e25cc4b0852f0359120650b8bf50d4226f44f985690bf62742090cc4b0d2a04844898bda86b305c460e412194222874625869513fe185c24083590e521a8c00c86690a02285c489894b137a333c6408ebf13e62f740be8961024211f2667c9ff0c2e1404661c7d112f62ba45bec97312c1120650e89a7142e312c34a89ff0cd21ca43518a1106b214044a5851313d225845be89bd1212242c45f8bd109022d625bec9bd17ca2df42d0836513a236cc3d6c5290f5932362b289de98fb185c2c48be512162f44240c48117c525461978d9b12a1312e50b8bf5a2b22822394ca1714221a843948a089227244c50b915914121a5435089bd1d7e14546994913942e4564504869513fe1a84351850117ea317c6258ca90fa2144c4b09039166a270c1b281711225317e4de8a1d1422285c677852913a229442d088c113d2242c09990c698972aac50b91591412140467785130aee25825faca11142e4564504869513fe185c351894b0d422874370866917ca40244848cf7117e14a4318908d02e225844e188ff1b412f6e50b915914121a842958bbd8a0204cc48e4bbb82e23fd25d9c091198e39bc1098fb1165e346427d86da94731f0c51c4bab8d2a19025d1cf2513792d86313878518fe19b47558a0895a31a945b049a5873609641614911864e2442406c061000245ba3ddc5df0bc22032279c4450d5a127424c84f30f751f060b88d148ddf1bbc5204657804a1c5c77a4513943a269c4ff8a170a26252a1f8cba7142d0b5629480dd164a1f0c6a686572146331480d801917460b54633832f01222b447728f411d790b56662809b214645b43348b250f860cbc50b82d501222b441e78ee51e3a39bc002816d06c20d9450e89a71296439450442d5918a28c40c6821305aa31ec1f8874e8caf03748b68669164a1f0c6a687c102662eac2f58a1d13a233dc4d289e88bd7167c8b684d50e8e1d1432b85eb006d1356518821309aa2c2a5d5c7c1026603748b68669164a1f0c50b89d115ab3c8450e89ff141233dc4f486150b422db23e0c0dd22da19a459287c3065e285c4c98fff17561af44e88ad512f60a6c50e89ff137a282437587c09757264c06e8b250f8645b46a68a170d46167c5d3ca1d134e27fc4bd894b166e384c4734ba38a623c8206ec5f901b92d966b58bae89631b842584b3d8e62461259bc6eb1d2102be0578de490d3168441e4215842a21a205dce291b4239b41098c371f6200dc7ea8c0a811711942348013011602ec05e83f702922cda127c653049e193a59ac3151b612c1e74087a895ab2ccc51846e58fa60a2c29186e49593169c6254ab39e46350a517ca2f14612a263e38dc8950f305c16e42ab8c2a22f4560886b15ba0aac3d343c182a61f4c1e04a7d86f2381253cc7c3194529be19188ee94c71a845d98ca294bb0c7455941458d42167c2368d23002a0512526cca308da1f447428015066637c24edcc6917520ccc00a498d92b23c8a4bec695088a126424e846b0f7525c64b1894f82e214321fec97d19450afe15f81950c7e3c8c2a64139876e04e41f34159862e23bc69d8ca900da270c6d98019017608ec6cd8bb7011a009c1fe81590f860e9a47fc317038a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2425284a303fe031408f894b0d060a94481881f13e6055c2cd853d0b0217640398cd703ca0cd2090c11f129602bc4858bd1121223245088a17009e0b5c4de868f0666048409c89f3028207bc7004139866614f40278a11015e2424464890b17a2047c4a582d7137a048441d8a170f86453c09c8b250d2a269c19a892f062e23ac7714121942e1a3c50e86e106ee0ff48bb812106c50ff61fe8a168667285c08f894b05ae26f434780af12162f44508804f0666287437083771b9e0ff65c489f286ef285c5cb89a686671b3c4e842d7a2020b5c29e860302ae087a16bc6ad023e252c05789091192284450b82d714123f04587897a85af274408f9101002a24bc3568cc10a6d09f62988536823f2b3c19680af121222fc5088a1713fe047c6e089bd14a2397208fca11015e285c48488c91cc6047a0f5c1eb02ad047e4ef8a09175e2b844de40af866609f40578a1d142227fc30b811f13a20ff40278dcf05ae2b841968e63137a14a41ab8eb11412277c4638b1a85af02bc50e89a7142e09f45088c4306f614044ff86df0f4a03d4199861707fa17e408f804f12960b5c34188df11ba22fc4688eb11d0642a453a831702ea1ff468984a512f61f7c14f880e866709f40578a1d142227fc30b8a170dbe0ff4280896116aa269c67787d10f1619a43c783331986252a057ca11142e09f44ff811f13a20ff43e1837712c202bc2fd89931a9a372c4d3860712950dde1fe87c3164a047c4e885fb07f90afe6e785fc84fb047c4e883fd057e1f0c1bb8f7104f90dde08f83fd057e1f0c3c586af06ee2a7c65d89bd0bfa3534497856504fd0afe1fe8a11142e140450e82bf12c22d544d38cef0fa21e2c54f86af23510afe5088a17143a1b8408f89d107fa013c6d68603137a373c4d38acf129610ac3478b970d2a3b5466288df11ca2b4c58782e7125e20ec3f982bf12f6003c47386451736264c21f8447033e1c848268451205110ae1fe811f13a2180c4de8a17141219d450e8dcf134e28444a58b651a6510666e3864487fb047c4e881571422285c50e86e10a0204fc3d2421f997631a43ec8333002a13ca0abc9f313a2055c1fe821f12963cfc2ff421f941227cc29489df1a7e074c508804f043e11ec50b86770c3a269c13b841913fe37dc4a78a7088331b7c67f83c912c225ec0de8aec87fb27441aac22f1a650c762948c8d1379087e82a821e84ff34cc4e8415793e627440ab86a1137a09fc3e28c9b08f909fe4f98a1702ae1a844de869513fe1a8c00c894b1422269c23a896112a211f20abca11009e12044f98157039314a469d821713bd055e4d38a171296055c74e80150a5214b46d088ff038a258465b8fb512fa27fa0abca170a52252c4d389f313be055c4b08fb513fe3c6c47783fd0671055e10b825d0a5d047e508811f02ae07240f5827e843f25ec5088a170a02087c4a541eb8a7a07ac504900b1e7e0d544ff831d1422285c36f8a09129619dc02789a7066a33fc4b0804703ca264a1aad00b03d63cfc50489f3063a0cd47788cda866b282428085fd008e1fb218ec5010f8a2af455087ec83d727cc3f3804f142e284429e81eb13fe41dc4778c9318922ea423680ab1162140c2a941eb93e607ac4de8f3f12960c744b08fb5134e414c66d431d84ba445a13fc9f3142e39fc50e41c9823e27cc5088a171cfe24d20abc11f0a7a05040ab847315ca026a0abca11023e05044ff8a170dbe27cc29e804f0a023a3c50e81c91296055c2b4897b137a1a84504821f8fda419c79441c98a7a0504351918c82af14f44f989ff142e1b7c3348569137a1a8450481c912c2011c18b899303ca1f14829815683cb0c5c4a589f3169a27a430b8a170dbe269c60688df11b622fc5b586310bae17640b881e51dc507264a589ff13e62c8445e88dd0ada24bc8298354828327cc35687e6823f047c49a8a1d13d204e48a7814106ee1a5435786ad0bfa26f47b88a64828304e429e8a11142e14044ff814112c207244de8571125e3dc44bd8293122907260278a17027205044b08a110dbe269c28086a10d7228244a587ed16420bf40be8f711176230c49788cf157201743648597094a128c13f4141808e2ac44de86a10d72456c5334139957e1f0c09c85011b9e33bc3c7896112f60ccc18e41398d2a1abc50485011b9e33bc3f641218c3a2e94677897a823f284450b86e10f4214f428087a50b4227a409990c71b9e4102027c501142e284446b87a10dc2244c02789d1023e180475d411f8a021c9c0908a171896047c508872d0e56235c48e8913134e2b6c4b081391cc6252a09cc90f0fe6013c4e8811f0a021c9c0908a1718962844396872b11ae247448989a715b625844ef82f111ce264c09989e90b4219840cf813913fe33148af413984ee242c5e8890910761b842ab86170d0616244de875d1736109c283800d0939013e62585010e4e048450b811f14221cb439588d7123a244c4d38adb12c2013c685829d053e1e044ef8791065e24bc03e8aaf129609dc17386e10cbe1984229819f02822424485890f107622a446987f30aa2159409c813d0f7626f451b87e50392129420c89ff0d9a10ac10f8f4c828301f43708bc50f4e169c2d2837b028229544548a370bc21542027c04f0a021c9c0908a171896047c508872d0e56235c48e8913134e2b6c4b08791065e) (ReplayFast.packedGroup 6 0x35b4585806d07ee072c04d80e11bf9030613b86eb0ce218544c98fff06d23a4460c8fcf1212242c481872f117e2f444328add0bba18bc3ae81750986144444d889d1082202452a8203076603041a7413d83822584574878b0d6605340e08961003e17140da8a1d12962824576897b035227fc50b89a705e22bdc0b886eb07921c9c633801f164a24bc130809b13a20bc413b8a1d0dd619c430a8f2113d2168475d8b6d1e1a24244878433085a0a7c45f87f3027a22b2130cda104262c2c07e816e843f3684585821f0252001210fcda10426295c68341c18f161acc00f814d036a282415281c103fe394c51c8fc283ff252c4d382fd142e27fc50e85130dd60de43bf84b883831e2c359801f182233bc4bd8a17029a27fc0da8a091296287473c81fe829b1ab43c586ad036a1f0c3e887cd143a269c00f802f0c82222c3218443013627440b88f2113d216840a68c67051e25840c68f79146245820a6c6ad161e3bc44b0892f06f205345b841b5838206d454f41c19c061a848a78a1d0382087c52e851304ab31bc4278f20843f070470186a1229e25ec55f821e8383380c50b894b13fe1a0c350914f143a007c4b0825d22ee1d24587892f134e2e9c13b8993109e3c840e08da1042605ec1b2838f192a2ee20e0c9df0ab627420dac94b1c06285c3e889a704ee007c350914f143a3b5417381c112c22c3c301897b04aa1b743828c87132639a43ed817b0da206d46f5425593a2440449786a10c860634636846d0a6d07063e889a71c06007c350914f143a0de412a8ef1038224bc44584ab13a22424702827d13d10956350914f143a1f444d383791daa0b9c4a58e03142e09dc4bd82550526264c8648c8717822baa12ace03003e1a848a78a1d129625ec17582a519461f444d3821f0c4e3b541ff833913a204cc79089e9051e16840b885930c8619140288f9f1b6e10ec636814f0912013405b421f934e285c50e894b13fe144c0be86eb0d061df45b48eea83ff2874152801f18ca00bc3568cbb160a190c3e8809b02e20d720fec6d70db213f425b41ef99323c844c987c3135907ae63d874e83cb19940b68c6a82f70d6c57c83d704c619820abcfb106b504e601a80310bed03e6123918f134e293435689f303ba1e2c174837901f2367c62a844502e2274c69689631326047e0998f2081f30de417489f303ba1ab42808a1101e2274c7078963121205c4407861d0c8628243af8c49192d03c609f837905d225c2057c293100d013e3c283c50135007e50b8a11015e242445f801f12c2013c23980f9137a3cfc4a58d2113fe1ab407840f9809e11cc00f8961015e242445f8a11142e03e44a58d2113fe047c34a80f0823f28440578909003e285c07c894b08f623245048baf1f8214d44ef40f981f2013c00f8961015e242445f8a11142e27fc06f8a5102ae1f0c6e585fa81f3013c23986af01e307ac8a7804f803e2584057890b17a224244648a11142e013c50e86e101f2047c4ef80f113a205ec06f8baf14121a5409c8a611da904e634a89df129604e465c915e82f703e400f8961015e242445f8a11142e26f40bd89190fa2252c65d8d2113fd05ee4de80f1023e277c07c85f9003e258450e80af121e1fcc484885f10aa284450b8501134e0de4255892f02f6252c289827705fa37dc77883e906fe0a4c6f980ed0fc6208a0bdc0f1015e242400f8961134e28741bc814189562202078c0f9003e258450e8a11142e02bc4848855117e140407889bd0282269c1bc817b1efe25ec1498bad02e214ac286857913c105ee50e8a170282269c1bc894b0a26135c25882fd088a17d44c68a08828324643e8894b09ae1e2a078c0f9023e277c00f8961015e24244648a11142e2ebc50481410fa23534677878f153e2b2c4bd80f113fd050608f89df142e2844057890911922ebc504801f12c22874370890b17a2013c09c894b016a25ec149814113fe1b2c30b89e08283252c4ef90a31ff104e650b868f06ed047e29480f91422285c50e86e1003e2584057890f0fe6242445f85010a6227a406e89bd023e04e44ff86ad214609548a38df71296231414789a711ce348c23685330c7605c451889931bea199448d8c2c8273285c6908bf71295047e50b8a1d0dc2258445f892f023e27fc690894b1232269c1bc84aa823f258465d8c6904aa047c3e8833881bb11ec06e40f99422285c50e86e1015e242c5e8804f13e603e44de83fd17f60d5c3478a090a72252a07cc01f12c202bc4818a110a0203e44a581391efe015c4bd89ff0526185c403413981f2252c4f989d10ada2202090cd8912f5047e35c82f681f3007c4b08a11142e02bc48488c9117e34844ff805701f21f6465d40f9942e03e48a3897b22c63f044ed8a0880af32ec10f91470fb1007e0578903103e242c4698bd1121222fc5088a17009e140408f894b024227fc36f8a7b0d921a0c09c8a1d06ee3a0c638832902e205d40bd84bf183a264c0fe8dcf13e60ff48678757137a142402b853d120a007c21a405793e6287430b86df13a2387c02b87910d42026c4f485db16d504e6508812113fe285c057890910be22fc023899302721f0c592892f028226f452889d10a521ca46e789df04c225ea0a0c139008e047c8ad8a79057d04e602389930a02013c50880af1216234c50b812113fe29ec0fd847313d2)) (q (ReplayFast.packedGroup 6 0x104039897b129606a44d382f120ee011c4d340c38082269c4a5807312f60bc450481a913fe185406e8003026a011e72980c3008e264c64c83ae81870cbc32c40738082037400183170cb201cc00189df062e03744f9878f01be06f410b4073862e010406e80030cb20774023801f161214a45188ec3152a35b404a839c8083010400180dd13fe030c0398f83142e28242988a1d0dd618547908c331e1901064a5800313e603744ff80c300e63e0c092892f142e287437583db141211ec3bf811d0082231c56085290f4a026c5a6411d81ba01cc50e8f83142e2ba450489ff000627cc4a5819f035225ec72983ed13d22e2c10681710087162c48440418a9e27fc30a894b0ce2194c75b84ef0e6214c43bf8a1d0c2a27cc4f48c33041a1624484890d082222fc2308add111a224c0ba87e110ee1fac151804300820a7c1dd813b0bb60472092cf83142e01cc50e86eb0a9e282430a867108f63ddc2948e53026e04944e88b4d1d1e2a3440385891212194c75b842d117e13bc56e846102e205d44468c1d0fc20a8c4c940c39412000c4a581350186067c0d4897b19520fb46f440c3800627cc06e89ff1412185409a918f003e29b450e8a170dd6049409b8807103e2a3436189df129619c43298eb708be11743988e5313d21764619820d137216042c48909097e010c45f84a9115a030c44c413798de27d407341258dd6240c6148124826b277c001822e824b394c4f4411f8a563c82073c11f18dd037e0018c9681bb000c4f989bd115639744de800310f5030606f8908800703044de8003142e1f3406e80e715da14bc3d640e7818226f44a58003142e380c504867d03ba28743e6896115261a9c4ff817d01ce277c22c8c8d125e32a44bd813d16fe269c46388531dd5039e29480dd8006285c3e68aef01ba258404d8003142e07747908a090f9a03044a5824713fe33dc555817d0c2a345445d8ca9015f02bc4bd40dd93a2000c50b87cd018226f45928a6481671b743d54003826e1f444d38753003e000c4ff80dd143a03044de894b0d1e04d400481a112c2049407386dd005e1c14059869508923c842178e150e4e2f4a073c125034204d400481370fa21d4c00f800313fe037406080e70266084c73686d703fa40ec27e8c611756256c3a740e7824a1d4c00f800313fe030407386951b562eaa073c1a10ea6007c00189ff01ba049409b87d10182026c07385f0824b1d4c00f800313fe037450e81370fa2269c0d0896106f2252c17e813504ee0694017812502e222e40b481c11f66319c50f8aeb0f122f520e0ce6d0dae13f43a7826712b636644fb41a592c227fc34a80491da9049609a80090ea6007c00189ff024a191c22381a5042607f20d2c00313fe1d4c00f8647088e04dc32187890d2a049409a80090fa2037463381fd041e05b416e82e1025a0f520d0c135026e1f443a9801f000627fc06e80c10342063432186470f123e5c161854b0c8e0024697903b1cda0e9a09acda1026906863a9801f000627fc06089bd005e36dc6628dad0e95056669c89de826f0564654892f026e277c06085651379056606089bd000627fc09a8a9f141204dc4ef84590ea6007c01780dd143a252c34785f912f606a4646892f0a5e2584149852b1e4227a4680861f0c4204f44d38c6704ee10941d683b7076a056422b8655146e1c9c3f086d50dae2c2c01c820b083a297a0acc37905d6231c4668ac110c61fcc5b8850f07d2169c0a6c825028504f64de8c9b1ff104de2948135818204da073c2d5207103763e18b570429000e3a9801f0d8603044de894b0d1e00642fc80dd143a1f0c51c8c110a7617144c989a706ca258413b817d05fa23b442b885110a623043f88a4310ca21f430c8b1d03b224bc7b882d512f643244ef8b81034206941ef8079010204d405b87df0006041c4108847074a44a410d80e704060d2206ec0c101ba04de81c875301820b540608aaa81bb03744c980c10ea604dc3d08627027a144c1f88961161e1af40ac8576827b03744c9894b1b9e33bc6a689611c86241a06ec0c10ea626f4313801f029a03744ef914d03821d1c09e41c1803e1e84313852b043e368429680230042084c39281fc836b341c6d0414d86861e8406089bd12961a3c3a98a090d7a053429481b512c2319452e81fe836b0304587852f1ff504f60608753137a252c34786eb026e1e843138727027a28240a6852913be407446388c9117a0aac46f8add12c20d641bb414d93a204cc56a413d81821d4c4de801f0e8a00dc06e89df229a1c9c3a9801f018226f44a5868f026e04f44b08dcf1b42269c109827717720d940ab8af8827b1e84313801f0182144c3e883c702963cbc09589f71b4103764de85290ea6007c4e8857101ba24bc6e785ea826f1e8412a40c1836a04f43e180c11ca63c82060c13d0f9a285c0a689ff0f86287437587d1134e06d4504894b0ce211ec2fc80c1118222f448588dd1eba275a060c1b51412053409e87cd0f861f440ff8961129617e423d89ff143a269c50b801f0d86030437586710c2a2b742ee862f02e2109c09b87a706ca0b0c3c4832f1cbe3d3c03a41379296285c4d38277143a1bac00f8a090ce2242c4878bd10fe60ddc3ae8f5d0e4e1cc42618511113622744048a55021e039409b837d07d20f94173830905e20eb4163892f12f6) (ReplayFast.packedGroup 6 0x27420afc1eb01d63c3c0e3815f1bf621120f5cac11dae1e641b787a9099a0a5409ec13d10d507660e58ac11dae1bac3cc836f0f5213342608c431092214c14a8e9f18ae201440c8841105e071c01482b3060a060c000815f217d00a656087991d3e3b5c424829500b221ac06781150051072e560879906de1ea476b84cd0982310c4248853052a0a945f382b705ce0c1418380f312961fa4402880110362054423880d00b221ac01483ad2056303c70e8a088053404410c802902cd070e560836f0385071e3cc836f052a0d34787824b1aa10316560879906de3b5c06287a8833b34dc43540c5899a1e641b7829510d61e6431286e91092333436380c506a104f61148fa702c501ce09e819d15820dbc3d089ff00063b5c03986eb2366285a0e1ce0513a1070635a8a610f2506f62268200834307e40b68bd5069506764298ac1033a1e441738ed717822a3a0cec6af000500a601480ce82c718a40b140b3888a15342cc80b30c8d037e06f8b70832b1f2c650417985061f4c0a98fa5081a395c7d6414594863c4209fcee51c2e331a09ec52b0bde000a08dc67b0d2226f408d8a0882770da456241378f0a34f209ac00312960c1450d413392f60be44a5412585ce40ac182894b0d4a04760df8e9481f333844f440f188da28ba073c641170a1c8206fc5990a99037623084e909da15fa061c61b01770a8440340af82fa1a3418280af0dde08946e68178815f2014400886f0ff62d0c1c140739e4230cc8384057838e437416f404f847635da023cf2102663ffa020c51d08861272017d1870e06429c3208e3f088610ec01a8e3703f9000e00189f301ba0104023801f00ae2744017910119b500be4a58047142e037402086ad003e013c54887c5134e09dc017864302e2190421d84430006015c4b0886d01be264c7d9871d06ce2bac04d90c914de41da027c04101ba1ab4023801f005e190c0b886410876110c00180571296287470f807312c222e4027892f060634b44c9813303f9013e00f80570d5a190421d8443009e07f2039c0dd0082011c356802f0c82110c321819500e63bc412e8f790b2901ce00180dd0082011c00f805720ed00be00180dd0082011c00f805713a227cc01787030386336a02bc6ad00ae1c0c582404781ba0104356804712c201cc2228c691b5a397c388849d17da147c45240738082011c4b080dd2202000c83b404781ba011c7c189a6808f077450e804101ba11ec0018379008e387c0738b71121212ac4978df7052603e2023c1dd143a1ab42228d1d0a02011c4bd829301e1011e634844519761ab4061404181ba000c4a589ff008225840238a0900e602bc4d380bb03ba1acc50e811d1d3a00543598961134e077450e83790f160bf4338817d0ed6109c68a8e4f1186242455c82b10efe04fc3d4411d86f227fc5048615129619c40be897b1dd6441442b84270fe2232c4e08b7f001a114c24c40bb815e01cc4ff8047141218544a586710082258400f81ff0a5602ec46188cd16421b740928993023a25ec5d287271d9e368208ec11d0f7a464c1ca8da10426295c7a981ea823b172c6018393023904960208003014502ee4a589ff008225840238a0900e6037405789a7003e07fc50b852b05fa05f441f8ab91e9a23b40cf81a9132625ec4d680bb0b96300c3d9811d84162e6205dc0bb06ca296415c8441020b01442a640bb8f7a1c2c0ce911b1b4102be06e80731f06007c0578e41143902be06e804112c201cc7c18a17008e28244a589ff02fa000c4f980431a1501ce023809b000627cc4e889ff1412252c020896101ba01cc50e81dd142e007c06f80af19320fcc66d8105134e047419180ba823b252c13b89ff0ce225840be897b111206a40ec88390a860b2a082c1dd142e011c020896113fe41540828c39075a216a06fc2fd0606269c829892e815f252c4ff804112c2011c4e8800301ba01cc50e81dd142e02bc00f89f319b60c8c4f989d119b6252c4b080af07e602ee5d98c96815f282430a867102fa25ec0578293035221ac4b9883703b2231c3aa8ba480e727cc04d8b4d13d22744504867102fa1e840738073134e010c50b918f20ed010e021820c80e705f417e837916e220a44b189090dee0a6414b88551366393a023c94b13fe01044b0800313e6011c4d3807303ba287405d89d11c3e039c4b6897b19b6167c64b40bb8082258402389a700e6077450e894b01ba1a844ff817d11de328c05d8501142243643b28617121222fc42a86351dd6109c4bd80c39f021daa05dc003008e01cc0ee8a1d134e0374350804112c227fc4a58d610a5636846198f21038a25b44bd4073818601cc00f80470006285c4d380dd0d4201044b089ff13e6252c6d080df14de071449783ef0176264c1b38ef311d902ee10980bb14b6055a06fc0c31b42037400f80030082011c0398ca30d42028c4c9821302f61ec452c91931cda1b5c220816f1e06197479340c3803e285c02089611296011c4d382fd01ba1a844ff817d0006037c236814515ea1994635874520ee067c77b8f4d011e20e42a98853040204ac47689f7132501ce02380dd000611da023c0dd0d42000c0238ca308da1f3c3e281c314c62cea023c0dd0d423d1409a404181ba0104023825d0e91011e020800301ba09742b04041808214a40614041800603744ff8a090c2a))) (q (q (ReplayFast.packedGroup 6 0x33e0a983190d623a340098c51215602340208027020e042473580370a2e322451940c59d12061451840c18d562c0a05aceb51db9026e1828d64805f461c04d8d1b0e061904853802f09a240ec60190cc813730ec83c407d84623002039c0951f51016e7d4866680a72d8433f8a16809300a41828d54808f14c4295801e8087010c2d385a51009010e3d487a506fa1bd4402401f93a2405c001c043003e01240018919134e3cfc50e804706f227442f789e91c0a050448440498006010c00f8919134e3cfc50e804706f20a940e980b51efe285c4bd8f7305260ba44ff86eb17ee24bc0248a3b1bda2424029885f0a5614a44ef821d00fa27841da82d319c620c40d840498006007c79f811e808f000c00f8ae112c1007e023801f00061abc0f44047803e000c02486a314c2000c02486a3003e010c039804700b6285a039c7c30f19011e00f89d1137a287402389ff0dd6299400180490d46007c4de80431972398c4d38961018228ea024c01f00b6285c024878f003e27444de8003066e299202dc04300061f340e0404993fe26f4504866f003e026c4e880430f862b5200fc043018a1f444d387c3143a14ac05a801f03de285c00180cf155e1e444b0805b147a01244ff405b8006010c0678791064225ec5578961018a1f444d387c3143a02d400f80731212215477581710c86010c06287c3143a000c0678791066e24bc557896105ce0c844bd82931212215402d87d1134e0de46b38eeb12162f4442f88bf0a5602d400f81ef142e074c4ff852906ae1bac0bf817713be3764418807d024206c476040cf808603143e18a1d0a5602d400f81ef142e26f400186690d5e1a8c4ff852914121bac4ef80cf12c20354484831d117e24bc56e806d02e23b6a06ac0b5142e1bac00187a706ca3dbc29690291f5503164de878f0a5203144ef40b5808646cc00140738a56010c0f780b5000626f42958a1700e6189c1ab852913be03544b0832d0aca11e449740d580e6282436e80c50f1e033e30a84590086000c0e987c30fa228744d382ab14760de446389091f9e2bf445f89e11ae618bc149829908522de2062c003066e3fe205ac0430a52277c29581ef0dba000c69d86a3016a37c473184cf157e453c497801712f60b9c4b089a70522287403e82931476049c484817110be23540f8407393fe01cc00f8db7046636b40d24073848e010e00189f3018a07240628073003e000c02189ff0d5e03542ae86428087033c00180431e7e3cd2021c073142e28243358615019e277c062853d13e6000c50e86eb01d627a46198f210a2a17640218d491e1a2db44de8413086a05847bf8887199225ea075c52b0189033e29480c593e6000c4e880c51e7e1f9a062c073142e0314504800320ee428c4ff866b066e17bc4e88dc115a903160018d3b20ed01ce4f9807313a2031466d4073800638ac0ee807306a903160ee80031c5601ce19b8d0280ab264c014c79906de0a541528ac110a62124039815f005205c450d8a1701d6252c09a80a3226605cc15989ff00a2045406280e506da2d1467680e900aa1c443d5892f13a20d34787811b02a602cc12589bd0032339c05b8d57141201e44bd8d27116606a41dc87e510c2115442288cb02ce194a062c073054a286c07580a30bf2214c1b78295026a0acc014894b02e63354899815f15821e6476b87a9099a1fa437c88af018a16c402c80ce822b01cc1528a1b01d6028c2fc885306de0a5409a82b30052252c0b98cd52266057c5608799134e3b5c3d484cd01e61fa437c88af018a04f42d88623208903ae07581d30229058e2e18a8081d7057c50b8073143621244298ac10f320dbc14a82a50f5216ac075836d13e60d3418390c120560eb40e1892e827b1e6487c41158f320a540148ac106de1ea476b84cd0279033e2d6819d100100f60a98fa50a3631643bc8c5b1cae388a014c853052a0dbc15b8be702be212456087991dae1ea426680f30052189c0b187e90df2206c40a81c7060e21ac363834b06a2045401e81a1019d058e0398a1b10a60a541b78ac10f321ea44248af102c6467c2d483ad030e2f9c1828a351296072c49783ad1f22070c4d341cb860a252c17781ca82c7214c14a836f056e1e644248ac11dae08841a8803d15e204541d680290f5203cc0c38be705ce1e841a181c7060a28d41778307129601844098819019e15f45528163039725bc4b283c11785058e0b1891f132e118c0e1c28b0fa61ed2014c853052a0dbc15b8ac10f321ea40798ed7099a2f9c039886b00520c1c02989fb1b9a43d2014c29515823b5c63986c310a60dbc15b802913fd0686702806080532b043cc836f0f5203cc76b84cd10920a546b88d6f0fd2201440d8815108e203485e85a10051061e0af8a1682c736840c381a11fcd057e039884910a62b043cc836f052a3b5c3d48c43098213340e1853d02be169c0b18be7056e1fa44028815108e20341838a1a82c7057c4248ac106de01cc621879909821ea476b84cd0b4e2014423882f0fd220540b881c30a7a1bac429829510d6058c0e9813513fe0acc028880d016614a46af89bc82bf070c29e8ac10f320dbc3d48ed7099a130442982a5038e057c0e9830501460db42fc8d1282bf071c0e58ac11dae1bac3cc836f0f521304621884902bd071e0398a1a838701cc50d81c303b2) (ReplayFast.packedGroup 6 0x8b2190c46d0d3a0c765c78a30862f2b34035823086131aa422285231ee62d4a181ca5916ea06448c342fd866231720d0c1a114610be614590f0839f00ec16841cd8292023405e4007800e44c207ec1cd039e03f41328b0a85ef3ef444d42ef836e446a176cdcd0c650bae51381fe85d336ec74842dd93420bd44ba411d863204720f6c2dd03da0b7e6c889bc85bb32cc2e087bc85ab27fc5088a6b142d07b616b8cb30dba0b743e587c70a5634cc6d082d518120f74856806d13fe284450b89610c2e28a46e888f5129621ac00982931f6625ec5cc81b7063e07b216ac56705aa28fa16ecad919650b5e16b8107159a1b3c2a586410cd20b1c4b042d79966170469987bd0ace2b3416ac06b125d0b1e11880510a92191c3de817106ca3ae43c340e38b92300c2dc8a5901c62e5211ac30504690afe2af89f2856f11ac28c849a846b1a1c0be894281bf0de415c8d8305620144319877f084e037a0f9c1f3046a07d2150cc3d0ffd0a7e5c28641093a0a7c5af8720853f190424e84990e0a347a148c149094e02da147cd7b088e0bb213ecab71e59098638987be826304c47894075888a01d212ec4231b4109660c2905684ab01b47cb8da084971d1436d42478f8a0ce2119c39b1bad08c62a68c03227e3682117cda10a520714201422180da0cac0c982c6843f36840dc8b7a843b44c405b421b8d5608661898f30842f22947fe420f9ece3682101c06b0219080626f863f1ff907f6492856713a907be07a8d1283d7286c4ff8aa9141107a637486e70ff907763c088f314860be454c850f140105e63408cd1127d05ce4e2856f1361059e63987a481330b8404c82dc814b263c04ec9830ab22602044ca972189008e04e8023011214c431d8327014e07a429481eb014a2a1428e8167140a13740c3820082cf14c42368166814b027401180a50111059e77e8200814b11b431d8531064e029c0a9804503fa28c41618399031200147698eaf06c2199c1018ddb1f52086a044c09d0a620c9c04e8023014e07a429481eb01120e1405240a782a605e4723408983d60274294802303d2022454280a583fa0802044c02303d2059c04e81530a5225ec0f58045064e147450e80a50c16175c0448787014e391456240899e92110c04440a791ea219c4a589e913262824722858105360d1425040a583d6027401181e902ce054c28e8a1d0f0a0114193859909ba0224562836503fa1aec5df8218811319a47a4836b0926119410b4023813a14a40f5808903de008c1b283851ffe029c0118a85008a07ac4bd809d0a5202240f78385014a3e8c044809d008a07ac4bd852903de008c5428385014a110c0c381dd0d1a051e33d8a02814b0d9423180a5043a1e1c47a8ac1041e05cc4f3879f028d087649e856b1b49051e1b280a788c62b144e7856b13e10296231851f014a11b434e8dd30926109c63f9008814b118c7a4878711ea2b04107817313ce281c4fe829b0f3e3242011c221004607bc044809d0a5207ac0228327146214cc16182c5031a051c053822f0149029e0b4816b00461e14118800506c2029c2368faf0faa0962053c785043a08642298553014e3bfc35d821f0dfe417a118c08f0aa608be229846d0431051e518816902d61e140a3822f02623b1420484050faa1db43b48cf10dae08720a3ca31028e08be00283610be613ec2818c410db60872110c09d064e28c41618189135d087e204876f080908767ff8f490f0e23d456090d91c3e3aea10bc3f7226202e20f7c531013902962a980a50589022604e853107360274294808903de0e6c04e8045064e1e1459f82c3015a029410e803508d22cbc5398c8909ea140c24a863d042d08760f78327167e02941cd82c3028e011404e81eb0be6154c229846d08ca08741fb41ef83de087a10ec18d04333d248898786840700d482d8bb083df011419389a50f5e080c04e839b03d61e1459f82c300d208f456689af1d5e137c26d821903de11b410e866683df1e147a481ef222a1e1a10fc045013a14a41cd83270f0a1ef459f82c300d2173c01284d909ba134c10c821f013a07ac022878502be1e1c47d88cb03de114c23283f7031a2dfa0f7c49303de1aea10fc39b008a0c9c0c3846d1d5e3b4c33386d9043b376c10dcb230809086601a846914e6124c24a80a7165e140c0f782178cce1aea10ac3f70589083e57187a8841b45244ec420387360e6464f40898f920e64044409d826e080c28e820d14660274841420d840616fc84141e98f9607a2101ca851fbe420a100cf2113d228744e88a1713fe168447b41ff83fe24ec48089d883ff15643c389390d1a272a0f4c39b008a0c9c0a981e883fb0c9c16181ef831a28c204ec1530a5224440978e3d013a01320f4cf6d03d107ae0ee82f912f507a63dc840f0472301a0bcc523110605e468241dd808a252a0ecc1531c8d072e674861083930c6451541c7899619920e1c99f038329dc7cd41a58d4a03c20d0c31f166506760c98a8b0c91061e34b846d0cca11c4322417f92d215644b54177837e183a0b9c981132238144c2416793262b8c3cf89e682c340f44d5856f137d057e334864114410506018803302ae0f5a09ec1dd1435049e35b877282430fec0fa81f703723ce208fc645083629fa08dca3102d2190a08ac5bf1ab103ae33f86df154d035614583311909)) (q (ReplayFast.packedGroup 6 0x1efc1428c0080c7018c09342fd8f9610643df400785fa001a132c28b15ce1f24132441180261adc754823d03ed0e7e0a9839f0e3504860d2801302a63a3473a9061025e048472b913522c90486352860d0c16048428e91350e490e7e3e5839f0e3e136c25940bf81b2341c75940078026252420880bf006e001c0838e6a8823023c4a4439f850a08fc87842fd80261ac428b8c5119123112132c39f05f902f620886d4810f02f4776860c800f3b1c003406381aa1adc1458265010e1d0403144b38f9630043094305860a252a03ac6b1009e004c03a44b18d622fbc51842378a461ddc3b882370d6e0a3220dc3151c6902ee05d8fbc80430094010844c8827104c20d8026895f052c53b40c18fa60302256c4191da112ae2918bca894718745a444998886369a24ac2c50592064c19f4485862a0dac09f442b837e2f3a212c42b0849071e34b8a31189211b40e3448390320332212c425004d05ae1b0910302d51206018816b028111f61c88e7115ae03ec16282c906263b4a23cc7b90f6e109455b44778b4204ea170cb87128a1a444db404d81320134170431d88da0c7223ac69708da3b9c518424d8c3a093439a44738c3a1ccc551430986120d7c55644718b422b044338e988773190432386b11171077604181dc875b36ec70242f1944a0eb417883b880d72bcc0354463852a1e72230c69d150d11660e28a8688af1d64263875a84c73b941318d9c8447053c20d860a8037006c11140438f2e010a1bfc3e506fd115627d895e85b70b6416d44518afa17da226c57d0ba900162be800481c315f4070443f8afa12da218c57d097510be80f89e8885716f44f440d981b227a206dc0db13d110962dd89e8884717a44f444218bce27a220ec5e513d1106e2db89e8883316d44f444138b6627a2208c4b313d1103e25a89e8881312bc4f444078f42011c3d444058f42011c47b43ff8f42011c5b843f98f2a3842045c32b011503363bf80cc82430fe4090403d8fa600f20e1c69d03850e4e89b839287fb0f8c5bf413b8f3204ea09fc315027d0506762814085131f2c14440638d4a018a180c3010cb50fee774835c843f14a410f42b78d3a0ada08ec6a502390fce34b8604874f1d0463a41fd83fa0e4a16ec2dd074d05fe0bf83ac87e31c1c8c0405380a60d721f7c59107590e766d2839c87db41cc1da43a593ba0e921f4d02b06b90ebe4da83ae87cb43041ae43e398fe0d72140ca230739073620d84848147004c0e680a283e729dc71040a3837e004c35280a3050212b2051c1bf15a207cc70c8c0e8007000c05143e180062a0a0f5c00303d50f7e0018d3c814b000c052415f8006057a1eec0031d550f5e001892a87a7000c69a43d1800623821e4c003208d0f1e0018cae878b000c491433f80060cfa1a0c00306810eee00187d68773000c4a343b58006268a1d7c00314190cee001833a875b000c4bb43a78006284a1d2c00314310e7600189cc8737000c35f4393800627ea1c2c0030d81045e0018a20812b025459540cd8afe160c08b80cc85e7000c7bd897705e6268a1c1c77f05ea291c8254047808e3c821bbc30d125d0b967d882e486db0a6c6d18b8c848b0d945dd41d583aa09120b5c16b18550d8e28184f70c150d760018a1a839f15d465981a51379055e4ad86d90dae0f5c27e8156807f00fc0e74359862a369c6ea8cbc86a31a340f0434f80da40821a6c6510caa187c23043499462084c7a940e38b96038a1a2ca3f0f623d6a19ec1c514610c8e51881c504262a5c0ab42d78416300214fc171031e290460086dd1da109a67348447041d091e415818281db0c5412a40a191e6290c5bb829311fa1fcc47a885306ca29641f182b3066612f405080ed0645030614580c08463148c3548770832f0a2c192840682731bd452a41158a3a0dd2080c153022a2a147ef40ff85163e92073cf8d0045034e3fb87dd0ca2193c0ae8da90fc237cc70640ad93a224bc001902e814725dc4b48573122d01ae53b8f14809f11144ac86970c8a2c147b983450a5622e402782310a9a3c8c27085d31e46395c07f80a306c2264a027cf73088a256434b8645068a065c77c83d3160a02b402780b100d6434c6db8b22816314a400190b0815b1114388876100d62d4a027cf73088a1a5c1a28529160a013c18b824708420b5c50d404f80a23dcc34b84450c8a0d14294852b02e22c14027829f002a02c4634806b1b6e0d32027c003088a25647b986970c8a0d140cb8ef91bb601441e9852b1b422c1436e842106923c8405687051b6e09a4027806b0202034c19e8beb143a101434440ad9ee611144ac86970c8a0d140cb8ef907a614a42958da1160a1d3481b80e7027201c402080ad18450d362188421069a32cc4bb8a1313ca27bc506895d0d360a4c58082b4869b416450c43498a923dcc22289590d2e19141a281971df20f4c5828b2904ce0d2424e801500d62ab46db874c869304a40288727084222e436e850716be1d84293804f06c22fac1e88dd7143a286c8138f7512950b6e16d8c16868b111420c43398db21b5c85284fd1ded0cde0978f18848f23bc1238ca2866b422463c433391fa1fcc4798a43076e34941f1432f8eaa2cf4089c3e102260fa2196c30b0cf606a43c38a451d350ca61be90d086472954411414382860fa2116c153062a0e141e184090fa6) (q (ReplayFast.packedGroup 6 0x25841f2836705aa292c5c940eb934e0a940ae89ff142e28442a7847b05aa050451480eb084e23ec2838bd118a6465c352894a81b7285c50889a708f617e45fa872b034a252c1da89ff142e19fc50886170dbe0b545148b93085a10cc47d88f317a205d45f182f70a2102a60fe847b0bf20024164854f06ba28444e88a1713fe19fc36f8617015225841f28dd10f0e0b544a588fb086606945e888cb17ea28243ab864f09ca036a054c9a706ba0b242a781fd08f6002415280a9028205761da830d05ea09d449741419412285c5fa8a1113fe185c36f835d0cfe1e1c5c982d503d623d447d815d117a2f44465801b232e193c2728181110a123206dc48d0a22223c44f40a98722050460481991c120b0c06d80a90c762cc42488a3083330504604839102d608f424080270a3a137c69c8c53000a1a940cc4141872212b40a08a3085930d74163c0092105096644d8258857b0e4476882d702ad0a5e51887bd1802171c0c48cac84cf0e4413384d51462084c57c4275834225ea0a6c7e50299099e1c8832284bb22843ad425987b2144413a42378e0608dc25a840914b108de20c87bc81271a645f4809304ce10aa0fec1fd06b905063de8c010b8e05020fec00902db44244e8415f9b3a11f2071c15f0959036e87e80fb1899035e14b910a81331e7c064903280e30ec46a240539022178a026c40f01b61cf2004c3df0a52013402980091a161f1c2e080d70a46184c0a7814915ce114479980350a0608da029c04d00a60026004870d1c75014e3e385c103f900261ae804d151200244b089bd13fe1a1412c404d8a52014c2e08009009a368407184450a9a44fc038835f062e44f40138f570a3a05a44f190d308aa3ec2038c04d0b82038c222854d1ee6013c6d0805300120bfc1a08cab00e20264083816d16ea0d841ae90130373285c7d981b79412377450840e381c60d720dac171183d038e0048d0b009a06d44b089a707ca285c4ff8fb3132628a433f83670f3e23d4071886b10a606e43158d82836b01342e08009036a25841f28a1713fe28a433f88f504b2038c15e41b59b421704029804d001206dc4b08a1713fe19fc12c80e3036906de17381b7191d057e06c8acc8163158c4de40538b8202c402680530f8e148c309814f15ce1eda029c35d009a02c400483e90b82258450b815f13fe09740298a290d8623d415ec2ef0372327c213897882bf013c222835f159a057c163425d942e27fc33f896104b3038c50841fd8a46360430981031aa5078e29490ae836b06d42a68427037106d665581b5020e01c46d04185a00e07f433f8928809b0b7c1ae4009830a369c2e4800921ae066c79a81851b4e17241ae800921ae066c03686cf07420e441b282f1016a0f246d0854d1c72109c139804d1386429c16a404d870a0b5436c8c6316f63272004c35503c606146d385c91b8614a422080091b4215342968f6d0e120af402681c502da0ce20f1c1e3030a0e44367835d0a52269c4ff897b02aa014c522904a83db23cc521815582aa269a0f1c355030a00246e1415592f624bc4c98b8313bd00266d385c90746110428e8da11a16360400487b109c610c427d803302aa308a0c2c25d030a01b41648171069e07b4367835d05e21ef42a686dd0dfa109c252418584ba07b464f806f0f7a1bf436e8b7503c60d74178854d1b420d140c2842704b205c4252c3e113fe092e58a8636841330dc12541ed83da1294036820907a507b686b84a503da08242b041859b4206147ad42098b821b3c6d0854d1ec611047b6871f0f7905160a288f283db14a40f6414184122e540a0800483db0d7417881ec894b097429487bd0d9e3fec1e4c06d0791066e036819a8793153420f844a830b0b140c2833e85b7303c7c786a505b50dde1bb89a685e30bc4173835306ba0ed64d3830b12950d4e2948da1016a06de0db809885e30d74154c9a703f30bd44bd415b85e2289c1da40e3854a056c4d383e501c5056e4ff86171a161e6c361835d054a36840ad90d9143a37444a5816f12123b5c1fc899311ea1e1c1e482e7036e3d420b7c8bf0fde203c31882a90f0d056e1ae80258a5234cc1e3855f0ace17046eb892f004a2ada071c9ff0c2e0d74685879b0f0e23d443582a51f6622f44688ac10d863684294843501c6056c4a58dd11a421b740b7415b854a3ecc6d080e3052625ec14c89ff0c2e0d74294815b02e218c436e86df02df1edc50b87c71965056e6d081b713fe0d74699816f03f2056c1a98ec9063e42b221ad0d9147628720adc6171a161e6c6d0815b06ba34cc29e80e30f7a1b745ac86cd094a1f7c4438563086906e63a985c11b420d7450884b3182227fc51488f5117a0bbc3de86dd1e8618dc6728a0902e2252c0dc86a502de1b4433042ef90a6269c1ae82a51b42342c1b282ef00a215342208a5913263ecc3cf8a3511da21ac0b8894b0c2a28240dc86a502de199443c892c85df0a941ae8a6905722e7c7d9829302e2252c177897a89670a945088c1107ca0d7438184b3137a111416344b39b220d72030c1c5013100fe01f8060804b00944f985c90f96054c25984db0f6d12e620486d8885f1684786440f81b2103c63b842e881f103c36a44b780263c144a441278f96049c5a583750a3a2ada05fc4b508120e1c05f8026896b39b475940bd8e8a02f2093c7cb21e2) (ReplayFast.packedGroup 6 0x282417a829b09461874403878312963d541b68851103a06ac01986271eda25841b38a3501322dbc231834b010a07ec1238816806700244e880030f8e15bc4de85730a461adc4978bdf00261194045849d089e2d44019401b803a404c86482c700061f1c00489a713a225ec508899300ba27fc386801a80bb0bd430b836d1eaa01e40cf856f137a1a742368c350bda198a02cc9c51d5a1a1449c81a5135100ce5ff8260805f08ec7a986d9187e10fa00ece550005006e34988f9178d000e1ae82c9003607f400487a1003a000c01780a900ba042c69c803313a2323c50b89a71412252c4c98fb312c23cf4339827706ce1e7c5348f3b11ea23ec02f80590c42187c429884917a234243f08099167a115a019c0a9006628c414b84991ecd01760fe801b0592000c054801d00ba285c4d38a111412264c7af896080bb00bc164800303fa006c00480a9225e00ce1ac813f0e2e110c7b3402f80060074164801b03fa02840178703096100be8609013012606e2001c01d0592006c0fe90c9006601740178beb000625ec50484a11295000e017801d03fa006c164803300ba1c0c00486b117de030c8c38a910c820d945ff87b3058205c421d874302060194783800300e619cc602896080e7271c2b9892680cb004c10e402f83fa006c164801d0066017401786690d62056c0a2878680bb1c0c6248697030e1d148c385331a72110c21f90a680670074164801b03fa404c01985fd00ba2fac1f481b7142d01760fe801b059200cc00e901303760bcc50b897b142228244c9829b1bb900ce624869708da19944588a31023600cc59880970e322b34600814f06c50076164801b03fa0174381801d057a01cc8528065200a0d243a74065811208dc0328c211461019652c83950886195c00289f680bb006c03280af00ba01fc647405d80360b240fe8065015200244e88a1714222824516867311f6232c02e8a52815f0b240328009034244ba054c697063901960fe82c9003602a405783e900ca056a057c0af01520b2450b897b142228244b08a2d052623d44748d3881871ef40c88642815307f4164801b030e110c52c80a8815f07f4164801b072202a40328a1712f62844504894b18960ea2032c39100121ac40dd8193092a03ec56b83612206019456f8879224200dc0f8812d0aa6122450a8c4d0c9102a634b846d034a07940bd40a18d6244ec0c99049020e313c566819c80ff0b9c1c8807f058a0b0c19a806902d60634240821501c2038a044c7030d623054181407f87224122039c7031b0a1b5c60083b904be2dd200ec01b0e060af40fe86971bf2461c2218a59060622e40ab401b86ba269c00d82c9061a00741da8053834224ba00ec1f90037269c0fe80a90592036c0048787003627444ff8073003a282402981eb1a72067c47a861513261e7c4358fb31dca4212029c1fd01520b24039801d1412006c4c989ff0012274450b80db08f634e43cf87310c2a264c3c388f311ea153c2fc80a1018621ac4b082a300a6043c2b9892f1b3a098c1ea401d81e2022400e40738036264c4ff81fd01520b2406d878711e6290c47d88cb11ea25ec14d8b8d17e601e40cf807f00e6282430a8aff08a6154c405841c80e730d403980898e8e341203fc1fd0592036c3c388f31486006c4c9897b17e6067c4ff872700e6282430a807f0f3e34e203fc6e3132501ce2368666803b03c40398c34803707f41648009142e2744044801b003a07ac02ec19f210a024459882e4803b28244ff89d11a720d0c06d878711fa1fcc47d87f117a223d442988bd08f617e43d087270e5e1cc403f896101421dfc675801d018a252c13b82cb116a044c02c805d015d03160d0908481431cc430a878711fa1fcc47a854f0bf221ac6b7829900a615cc49781a1129609dc16582ad022501fe0af80c5079a341200dc9ff0112282430a80a9059200244e881fd01b61e1c4798a4311f6232c5e888f510a622f450b847b0bf225ec068811103d62e94612801b129605743bf80e912c233ac0ba80eb003a09ac08783b705a2028403c807f166236f489280370c661b741088171048230043de41758f0e23ec4658aff184a2f4447a88531146139422d86dd0dda293c58882b30c5a0d94618854481d300244e888bd072203a20aec94b11ea22f430a886b052615cc4b0892f07220a7c5f8411193fe07f405482c901b600243c388fb1196285c0448a0912f603444e88d3911fa1fcc4798a4317a223d442988bd0a9e11ec2fc872f02221dfc0ae801d076e3494199838305a20f9c11281ab00fe1d546de8f4282bb1dfc00489d101ca33ac51f82bd12c104463c388fb1196034430a88fd0fe623d42fc886b1c160a4c14e896100a60edc0ae894b04ee0cb408883e682bb0e4447a88bd01d30a7c161832b2109014e39788fb17a223d443388a3117a2cf4029801d0fc2168c216858101d21512044c9ff001227440fe80a90592036c3c388fb0fe2285c2368267034a25844a5817d1e9a067c33380890c764212062c15f079e0f3401b8b310a2e11a404882d90a0a03145b383d081e311b45c88a3081b719a408b80f107c1007640480db003a09620a0c87903ea07dc0c78c6281d7115c12e40db946e202452a83d908662f82054c1fd001202a4164835d2026269c50889d1142e27fc4c986df0c2e19fc06d80eb1f66))))) (q (q (q (ReplayFast.packedGroup 6 0x3c8c11f82390ef229dc0a581ca8093000c012864b008e25840248a1d13fe18e433f86eb080a28a44d388f511f623cc45e8ac100522f4452184c10f4e264c1c080e3098a13246f390a91a961d7431b894b0f0209240ea8e3104f225ec42582cf1d8221c408c83be81c700940018a1d145223d40148993158213044798a4311f62f4445e867f07f210142cc8639134e1bac32580e3129638c44bd829301d20a843ac40e9900a236412887ff185e1ce2071cce51ba2109c3c080e28143009437885a5176901260248d0b008d019639d86d70d3a148c032877504b6090a024c04913fd026e2b189b08093000c012804912c2285c1ee8487142225ec30b82930142026c4d38dbb086902860e789f28137000c4b0848712f60a4c1ee8a110c2e287404d89df034a26f4342878707f223d204dc003004a28741ee8c730142026c2cc8f0c809327fc001802512c2011c50e894b07c605f40248dd1176a092c3c08599084e038e08282348093000c50e894b1aca23d456088bd10a605f402480df81be269a024c003143a252c6b288f5117a42345088a170e761b7436a849f009226f46e980e1196501260128d6511ea22f45608de71ae22b243f4881b1002219c429804902fa186406b823505621e8c42140e18fa61a7404485231a1e3c8a05fc69d0a461272051c0f301ea0ae204dce47095e393202fc15100bd022634e81d9213e005453b82b71e96306a032c5230d3a1dc2023c04706b900260128008808f0f7c4e889ff008e019401289610132285c31c89a680cb011c03289610112026c4ff408992c20fa418283070111026e08b80990ae6156449780a313bd01968848961024a27fc4b08047017e34e404c85a1080a019404d8944817f000c2ac8961008e0e948b1820d0dd619fc5148405013623d42d0853f127622f4014824b078a1a94198898302e23bec16d8121050a02fa023c35d13a2011c7e540db9742068400c40d5804a15046dd83fe81a303443724047808e0d72068c28b06621042061c5a11a71011e02389d0815f00941c08ac501e629a2023c04713fd013606c87010099011e023910881270fa40d08304808f011c0e8804712c2421483d80990126028e5048615004a1e1c47a88bd158235bc6b88e9f10d60a4c14c897b1b7a06846cb8632812743041828fbf17be035409883c0808f0d744e88003015a028c4b080470ade41ec04b8093137626c449b809b804a1a1c0be809b11ea22f456088531ade35c474f8de70b2e1ff46de82ec81271cec04940a38006009405689610ade41ec04b89bb13620ebc63986171ba224dc0d08967052610bc69c409980062872023d0c107d2011c1824095863e025204bc63b0d3a29dc0d64095823a028a049c69f17ae28c202fc3890129011e3e9828b063202640f9403385161a7c5b14025808e000e001805f015d000e1ae80af00063db4019400386ba0094001809280c70c144b040038006018c60880ae80c70d7404b806313fe252c4b080d114220a4c03183050f36030c4e840d180c6258418289d114221e6c0578573125e3954057800302a61f2c06880db12d20c6c7be828903b21834682816081b7030c2b7855917d60a544bf89570636029a068c00302a625344aa831b0ade0a240ec8952804b009400140c5a0ee008c2c340af86ba00cc0578002818705f434386170fe902be5638fea814302c41ae40638126000c05083c70126000c56380af0126000c3e480c304ca40340d08062818741dc057c003012602860578ac7014102be001815304ca0cc41448d5904f90286049912f027902660a583cb0819025e00187c908f21c545738425168d02567f4840a80fb28c403e80f0812700cc1ae4089805e24ba019c0331fd600cc6584085810a015e20b8056810b3b4c7a982091e0101f604a8fa880f301e40cf82e280e726244c08b7312fd00ce0018891142e000c4ff803313a215cc2ac856f125e277c4de80e712c201cc57d8ba11f66004c608894b1422404c36f8cfc80e7000c608803313a215cc497856f137a01f44a5855913be000c073896112f60a4c4ff8a1714221b7c67e879b00e6404a03ec003024e30441cf403393fe285c00187cb07b617046858ca51dde1e6c03e894b006625847d98bc880fb000c0ca807d03c501fe4e5856f136d01f62e080030f960e7c3db407380060e2c0a987cb08320bf408a83750e3e145c7f48cd280cb272c2b781a5136d014e09a830700a5017e44880028067000c2e082328013349c70d886a80070d7400180091fd500be0d0907a803b0634759401b88b23aca001c35d0036000c00480331eda00bc4ff89a713a225842ac857300e600744ef892f1412264c69c81a10f3e01fa017c6fd0f8e00bc02f40338036000c3e3800913a200cc38685590ade15cc03989df137a01944974033801227444d3800313fe01f4504855913be395480989931eda00cc4b0407f9c92252a03ec00913a2006c00180738ab215bc4ef83211379019629186a9046202443bd8751166238ba02fc4190f6d01761858d5c80370d7400182c700363db402f8d39005e269c504896113fe39544c9879f00673924019894a805f3db437e87c71caa2a743db805d17fe00bc600405f8006006c37e873b0dae01763e38ea500fa14ea00dc2c70a9e000c004801d2192404c00d8d39134e27444bd8a111326) (ReplayFast.packedGroup 6 0x259c03a8916807f00fc6b483be80bf00b41ef8055000e023c4ef8079145a23d456081cb0ce6028409c88f31486295459e805f12f6252c04188b280bf023c51688f500be034203cc3db0bf20d0c51688f51582072c33980a1027223cc45388fb11962f4443382cd0786277c52a87fd100221cc4208895014e252c05b87f70346035c3f28143040a00ac1de80790bbe28dc13681a704a501e63398563018e117c2b386550aa201e449740c7946e09b4075402b8056178406384a9020902de3939159167a2c2c2f081b71d2d029e51688f51582072c09c8673014203444008a5511f6232c429862703a6017c3fb80d70012000403d892f00d7033c058405f8e4e456459e85e10ac606dc4de8f7313a100b607c800794120f7c02a8d39014e153c1a1808f07b619cc51680a111ea23ec4798ac117a21fc44658a430272072c003894b116625ec0d48a5505260b3c439888d02320efc43a802d187a077c32a805f0699001e51688f51582072c09c88f3148623ec46588530ce60284068862703a625ec149819100d624bc294800702d901ae1498a550ce601ac03d40a780aa2bec049c92f0a5244b202ac961011e282402a8a2c800f0cc40a98006811f000c50b40078d62001c25b407b900a200441781831c4e1f92035c1ab184a0b4c03d8b3c80bf11fc3ad4029931217344c3400386ba25840148003060e0c14860892f0fa60a2c00183e907820be40a984170a36378c3098e571fc900a61ae80291965011e05380da80530d744b08003221e25840498002803f14a4023400380be007c02f816f00060f7c027806b016e023c19d8ffb009e00640848149005104266ad86931cea053c38880270316368205bc16f016e000a035c16f07be000c02f806b0212013c02f8ffa8213052c0278693016e087c014c031009e1a4c00c802914e6100a014c693150200a40978d92816f1a4c05b406b82de000c027805f07be07440358ffa816f013c117408f82de073c001406b94ee1a4c32f806b09fe1142035c1530fa6220c55980290a3601ac8a5405f82de0f7c001852900be023c34980b7155503561e78e2c816f148c23681a51f41023e2f68693012e05240478a310aa63eec08f801902d202dc78a8ec702120484306405f82de1a4c5968a77006e149412b8c4908de392c103805f0e1e1124665405f8d261dd40e68bc680531a4c67381631e2d000e1ae8003208607cc001c02903a20f7c0b7805f141202644b089a706f2000c4de8679031e01062d08e5c8007026429186a9061227442d0818f0ae619ec497894b0bda052404780130c16000c02090ed016d017e2a7802903a2282404c8961134e0de402f89bd0cf2063c2d0827e80bf02644b089a706f207441ef816f061227442d08a7d0ae6063c484892f0cf621544a5805f034228444bd817d0c3a0a4c06a405f8d52148c37d81eb0e7a3e5436a8775006e13e40f3849a80530f7c0b7802913be07c4058402982de0f7c0e8802900be03064de8529220d017e0fa86a90fa60794060805f002a029c0a8838707ea13c202fc1e506121aa429187d30936010423481af006e0a0c02f41518fa63efc0a9858f1a0903060f283090fa603041458e4d035e05446f1805e83eb052c3e98523153500a61ae809912c207d401485991412264c4de836f0cf2063a0fac3df02de0c24014859903a2282404c896113263ecc4e8836f1a5a06e40b8861d142207ae3548b16805325840f58a090132264c4de80290cf235520f5c1eb03e70f7c0b781f18612420a0f5c96102de0f7c18480ad02de0f7c0f2830903a2282404c89931f6627444d390df005216840dc813b10ba193433d850b04ea252a0f2c5230fa6391c30481511a0a1c4414184aa83b30e9c12b8eb281f3277c2ac80f883ab342c0ac89d083a3342c4e8835d02b315640ac41cf8d26013c10f405580aa23d20b7c0d106b904863b3860a817733e40904025804a02ea010c02502dd000e00180208397009456441b9804a0eb20dbc02508e106be001844c835b009473b419f804a0ba20b3c02502cd06760128bb481bb009406e40b3804a02ca0ccc025160d0656012893083230094693418f804a2b120c0c003124105f6001837e82eb000c58f416b804a0eaa0afc003206d05760128f0882b7000c8634145804a282a0a1c0251bb904fe0128f0c827b00947504139804a130209ac0251bbd04c60128d86825b009451d4127800636ba090c02510050456012880e822700944034111804a21aa087c00316b9042e00183ba820f00942c04105804a1612081c025069503ee001872281eb000c38d40f3804a1e92078c0250f4d03a637b813881c3044c0a140d193fe03441e9804681bf2bec49740d180920264068811712c2282450b80250f0e23d437582aa81a3026406f804701a203844b089a71a160094336878711ea2b0451d86f50c2a22f407181d31592010c40088351a660094336878711f6232c47a86151ade21ac14980d708ba2fe412781ae81a3037c02380d11a65038e01286f70f4e089c31840d18ace158c49780d1137903860248a0881bf258404c80491e92011c55a88f5117a2b04429894b02fa037c55a88f51412252c7a488fb0fe20f6c6858d33004a22f40be8d1515ba18545608de71ae22b244358a551002035c3fc884d085209ec2b3801081131a74291808901c2)) (q (ReplayFast.packedGroup 6 0x18940a6407787da05fc4e4809d06d20a6c41e89091206045443286c7020500c6000814f07ee182c018828d0eea29dc253807701720aec0864031806a00c4228408198e60204033cea300cd0206639841300eb000c1f6817f00ea182c0a48a770eea09ac643809c80eb108c53b877504d6321c052406b802a04dc001869d00d6018c05680010a4606ec1958013050e127426f80fa80d7005409b8003015a0004291869d0656004c5ef80f7056e119c03583f70521018e1ee8002802b0004029805f026e000c027806300ea02040938089002a0cfc05f84411cca03ea044c001010608f411f8eca81070004791819b004d0206001813700be018c03a804f18e6078c03cc5230d3a013c03c877514ee020c0008da103120204765408380020524791819b0c16009c095820301030d94078807b921227fc3f783fa80f30004036869d1afa0a345ad8da080eb342c032873b0a461a7421c86ff1ac20e9c21f88e280c7000c027805f00a6018c639897b13fe264c4d38a110536185c0cf406b94ee3e4c01b40638d3a1cec5eb8da080a704dc0018053015a0004001805f00c604dc291869d062a070422c8031029221640468bfd0172182c1fb859908ce0fcc66c8c7300cf0f8c0ce405380c6014c00a80bf056e151c291869d1b42071412b8123066e182c0de8c0a80c700040df831308c1014e000804f0d3a0254029405f8002000c09b805f00461f4c05680010112019c372405f826e000c3e9811d0112070c190916280ab3f744c9405380da0c5422c88f0805b05dc0004029800206841cd8484804b168420240218f0e2b0c0a2401d80021114036854d1b42083c72b8e92800f0574014859d13da266c59b89ea8007026400080070006075400e8a091326269c50b867302ca04ec4bd85a113a203b40f1401d8002075400380031412264c4d38369003a25ec864829b0942252c58c8a110c3a06e44e88221125e06b4699401d934e00744e885a1027619a433d80211295007600083690ea6189c10d894b0cf6017409d88f511f623f42ce85a50b4e2b043f888cb0fe627cc74880ed061224bc4de800f003a009437c8a55049a11cc51b402584e208a40f040218432000200ec3b31d0d002600e8642800f02640018a091326075402a83df142e28b433988f501422b04433837100be1b0c01089d10b42315c0128895100200b44bd829b032204d400486210196001c2758f88805b15642b989df007e24ba010c05f1412285c516802d1296014c4bd829b0a5200844ef405380020c446418053042d017e5048a17145a23d44688ac10ce640d45088c4b01e205ac30e83470269015602a89d11fd641ec4e891090002039c89740558002000c2948cb3061204044de857b125d014e00084470e0a083a023c147128900fe0008f8d01b500b61478000803f000419382548007026400189df188e27fc00f8a090cda1e1c47a88bd1326269c09d88f3148616640018001141219b430a89df0ace24bc05a806d1e2215340da9064803f02644ff801f13fe282400189df188e000400189df0cda1e1c47a88bd15820afc0168a170dd62b7412280f0805b00044ef8101215900962d78373080d000e4ff8003003f28244c9897b0c2a19b414d8134800702644ff80030a5228244e88993134e19b4061813a800727fc504800106220f7c2fc852913a2264c00186eb142e011c84240038c2a19b43c388f5117a425c0ce85a10cda1e1c47a88bd0c2a2b0407188f3033a03c47a1837303de10b401287fc80030d744b08099000200fc8414001811e000c016803f003e0de400090c1031e014606189d08007023c00f800300024304068869708da01444808a2f12950146001869708da199447a8ac1025a1b7408d403f8a5200fa024ca17137a25ec4c9868b02c900fe0018001218203440279042805b1a2c4de401f8002269a001c35d0006000404c83e512c2282450b89a70ce60de40c7801f13a216840ac401f80020f940018a17134e258404c83790ce6063c79e88fd0fe623d45608139025a1bc400f88f3148623ec46588530a52277c01680af0652028c14c827704de034a016c001134e25840018a171e7a23ec465867307ca02641bc818f11fa1fcc47a8ac1027204b4378801f0fee214c068880101ae0c04158805102e202cc058401f8aaa0cbc0778a5480030d74000801f005a25844ef8125016100ee2108517146500b600f89df01620004024804f2106007e01683e900c600040e4801e805b024c001800107be01240a980c1005718ec34b8c4908da061c0e38fa90a4a110c0af810f06c500860d488f511e62a640888a430e5e07741694001813228240008960800f398408380cb0fbd0006047800107d20f7c1828307000e037c010802b13fd008633986150dd6008448480f1054e0abc05d400780020c1c18283e907be014c003802b925e01ac4ef4007811e264c7d989ff0c2a1bac76b8115121100064b08a09000e01541a180d10c4e023c1ef83db0ce628b447a88fb11e62b0442988671196290c09c802d0142072c03c87fd1002017c44a89df0fee035c0048143022200ac01d80010a1e25ea000c0011002035c3f48815100a20bc52a88731266060c2ac807b010200fc588403b8002200406b87e9102a20144178a5510e60d0c31383db03a6060c2ac807b056a274401d8563007e) (ReplayFast.packedGroup 6 0x5c154401985ba0fbc33f8b4e802f005401789d0801f19cc4a04009801e000c00483df002e003c0018c4713be00fc0994017801e000c004800305ce003c00b801907be00040a98bb6802f00047ef8399072e020c1ef400f8002005c007800305f6006e4e880452211005e0078003002a0bea007c3df002e24bc007912c802f0004022803f016a058200ac0b50001004e0008bdf0d6e022a007c00100060b9c1a94009925e0c3c4a5400380060262003c0130001000e00d8015000e000c0078017003e23d4560800913a240fc7024017801e005400380030d26005c000401380da3782007c0070036003c0108003002a004c17080308027000411083d6801f008400d80070026006c81f8001000e008400a80030dba329c170878701da0b3447e87f311f61fc447a8ac11a16006c32590e1099a169c50b8993125e1bcc400894b137a269c419800f04ee01c40d940218002005400380030d2601d46ad802700de00b401989090fde1e1c1eb8221004100ce00080f106ca3782016c0010006005436e8dc719cd007e00087870cd20b840b08a2f0326047a00dc01f0035009603f86e1075d007e00080150006007c1eb402192961a444de40179cf628c40b04015802a001c00b83570f0e23d4560802102b5005e00a80070006005c012803311ea1e1c016816122120162019cc73117a2b04078898b00660da44ca899d132e185c5b940339312185c0394025800e000c0128669043e05e2018c0350f0d00b64ca8685133900964c98017002a31cc3c388f515823f7200bc02d002a001c00b81790f0e23d445e8cf718e1005e000802d000e000c192869f0516161c01280331dbe00f400b402580021f4c14580030d3e0c94003802500022a140628aab0fa6054c29084f10c25009607f8abb032e005c0a5905b086d0056012800706ae1e1c47a8ac1004200544c94025804a001c821402580420024003852900c605e44c989a708ee2742010c025000e05840008025000e00841ab878711ea2b0450b91a101e20d947ef90ae804b0084294802500110086010800702c200b60008007004232cc0808ffa804314a400dc00702d900564d38a17166e27fa009c049134d00260038d391a160582003c003000e013c00a801b005a00840ff8009002500b600080090006001c34b801b002a11b462488b109ee140c0548a31145e0dac19f8b2f0156126a004c003000e013c00a801b001200b401081ff11ea2b044e883ed10d20272016c0010006001c34b801b08da312433287471f5200b40188a731cce0cfc31d83de806311b434b8a2e805b000c05480068013000c003804f002a006c69c802103fe23d456080090dba0152004c0010006002400340218002000c00381bb07ad001e00a801b000e00b4010803b002723d4560815a800f00840168015003600ec003805300260f841c986eb0061014e010802d002a006c01a803b8f0e08341ce8a290ab22752009c0150dba00b4003801b0216000c47a88f31582290c0ae859907be055400086a500260cac0a080870dae05247d4402d804200540128d388043000400d8007002a14a401080b507c20e4c3c388f51582285c37580f102ea264c0b289a68043006c003801503da0612003c021000e005400d8003005a0f843c388f515823a8c0ae4021800e005400d80031a7200b401081ff006b23d456080548063005450b4007802a006c001802d07c21e1c47a8ac102b600040018015003600b41f0878711ea2b040ae85991a16001c6d081c511f62f440858529004203c41b28b35142e00c4330866708d640942458b390a9900c63938fa90eae048c45b4021802a468a00dc0010006006c010802307ad00860008003003600c410083d700022564188869700ae26bc2358b5f0925006e000801b004602b4000801b0046078a00dc003002a00c400d86dd023a0f840ce85a113a2008401a401b800200c400a80031a1600ec02980f50d2e006a01dc0011a1600c401d87070e0a26bc056401b80020c4400d403b8002342c01d8053804602b201dc001002a00c400186dd062204741f0878711ea2b040788365007634e40308eb2807700041888085058500b6352802c80730f840ce4031806200e4056402593fe285c01289d0807300c40f140098d2e002201ac00100060c4429480611b4100c600080150006008c1938045133e015c010803500760f846398031007100ee00086971bf2163432140398002008c001832700ae005402283e118e606742cc803b07bd00d601a8003002a01f47d48a0f1eb219a405e820d234200c6751819c80430004193805708d6267c022804f1fbe270c1f08365072e3abc02d8020802b005405680310dba000c035801500be014c8648137012e019c01c80030c960fb40bf89c9013a3a4414d8c871a8e242448181130196217c3f786230c4a322c61e878703ae37fa01cc1370a46017c00a806b00061a7401880970dba00e4388822308460762033c6fb0dba00e61f6809d00f63a42018c015015a000c09b805f00d6019400a80530a461a7404b803100ea31cc033803880eb3e14000403998e60fb403a809d0b320f8c09d4031800204dc0018097013e017c0358065002a014c86485230bf21a740408fa319ce0fcc013818d01ca00e475980310b320fb40bf89c9013a01dc1b4829b1a8e066409f80c90c46))) (q (q (ReplayFast.packedGroup 5 0x16842d285a703021e8c4e5896912720a0482586f304ee23f43f487f3104e0382009c003001600dc36e85290026006c022803d005e191c21e903b006a39b40124023804600a201bc5291a72014c01b80411d4600e2020c037009e014c2948017001606941ab8041033a43dc17a80088083010469c4037809e14a41ef800b00061b742e88e2900ae18ec1a48036809f34e4294805300aa002c08b801713a216840274057801601fc375817280ab002c8d140538a520f7c001802302d9013e154819c8073005c0058a27007100067658000809b304c000404984d20002022c1bb0001010e6f08000807f03b4000403d9c6a000201ac3f7000100ce653800080631b4c000402f9db60002013cee50001007e03680008037064c000401386560002005c099001626f42b78d9113a1002e0008013002e000c1a181bb003a007c513802f0a46006c005894b134e27444bd8a090352168433d805d031e067447a88fb06fa156443388cb13be00cc5088e0707d607a436284828017000435481bb00ea0fcc7d18e69004e01a4749800b00621cec247403180023e8c73486a900ea00c424740338002007c0dd80fd200628c2018c0010df61cfc1f88e728037000c00d8012805f004c00e8fea8037006c00086a91f463e14734802701b201a4749848e803f00047d1841a8027026400f816d0002005c009801f02f200bc513878711ea2b0445e8137000601b4018854d1b42109c139841f089639b46384031800216647918167071a29241058156805f007c09b801302da00b60008179000601b44e18b3502e23b4c11d83651cd23c8c2a68d33084e09cc26f86d918e6065404d401f826e004c00b8003068611ec0ea802d144e00bc4ff83e307f6269c4e888f511f616842ac8ac110ce232c6dc819d027a007c37a80e914120ff43f4888d0c2a206c06e8111082a0332017c0010026005c0168a2703aa04dc3a9800300da00bc7a48ab511ea23ec4ff894b134e25ec50488bd15821fc446586150bba2e941fe804309de236401885990b7e2f94826873702e233d2018c00100da066c2a6904d084e1f02017c00100da004c00b802d026e000c34e802f1e4629240328c7300f100be000806d033639a48268ed302f500b609b80030042420c011c001062a3b94663809101aa3e2a010c00113862cd411d838f0105007e36e806518e5004e00080b502da000400f80b513a2156400989de80373acc000804d0035007e00080b51fd5006e1098d071cd21bfc25c40178002000c1ef89f513a200040018017045a008c88440178002000c4fa801a801325a42b789668007000c00483b50012000c1bb80090006) (ReplayFast.packedGroup 4 0x20cc41687fd11f62f4445e83df0bf2000c7458be309ce158c0ed4003a09623d456080f106f623cc52188fb17a222f417a8897026a37646e681b11d9900060078013003600241ef80170016000c00f8015144e1e1c0ce88f511f6166456087f10a9a03c46d0842706ca000400381711da6092c1b0835b13f22c4c49f804b02520d44002800d1b25008600780130036002400b899912d626fc17a8020801f00240079082804316840ce401380061b7402a8013003e0124021400f802a00fc007401b801203e2009c00921050046004800b0419003e1ef8003004200b2004c3df0016005c01b800f001219a401882e10c7631240c3846d146200ac23a8fa918f63f6c221810b1162053c08784968013003c0098008801f00dc00580110ec6011400740118006002c1ef8037004600260088529002e002451380510339002600880370a52005c026804506ca03c487b89090fde412c0044011802200dc36e81c7000614a400580170066004c51382e11a723a8c0c78365004a2d040ab4013867a009a008c00b00260044007c00f008d004629491070006005c00583df006e008c69c809f0a52004c513801b031e1e1c47d87f1045600a4378897b005e0df440087fb002228245ce894a805f005c4d340298016285a00dc017144e0f7c2fc800b013e)) (q (ReplayFast.packedGroup 2 0x5c005839d0032168401d8ac301e5000e000800b002a0f8400e82e080030f7c2fc80170026003c0008011004215644cb8969209623d447d8ac117a203c41b28003138a013449c8e8b17c6139c2b181308007006c00b8013000200842ac8997001e25a417a819d0b4e0044050904b11ea2b04078837b1002) (q (ReplayFast.packedGroup 1 0x484240038a5242bc000c099002e002c004801b000219a40018013001e001401882eb11ea2b0410680f30d1a1002002c00f0026000c000801b0012) (ReplayFast.packedGroup 0 0x1ae800313a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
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
  intro h44 h58 h59 h63 h64 h105 h122 h125 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1025 u5 5),Z4153,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1632,Z2470⟩,⟨⟨Z490,Z3619,Z490,Z490⟩,Z1196,(R u44 Z1810 44),Z2659⟩,⟨⟨(R u70 Z670 70),Z3868,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1388,(R u71 Z2003 71),Z2783⟩,⟨⟨(R Z866 u2 2),Z4079,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1500,(R Z2299 u41 41),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3469,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1067 6),(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨Z528,Z3696,Z528,Z528⟩,(R u57 Z1234 57),Z1857,Z2681⟩,⟨⟨(R u71 Z717 71),Z4022,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1410,Z2051,Z2803⟩,⟨⟨Z900,Z4098,Z900,Z900⟩,Z1525,Z2335,Z3158⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3517,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1105,Z1730,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z583,Z3780,Z583,Z583⟩,Z1312,(R u6 Z1915 6),Z2699⟩,⟨⟨Z758,Z4042,Z758,Z758⟩,Z1427,(R u44 Z2130 44),Z2838⟩,⟨⟨Z935,Z4114,Z935,Z935⟩,(R Z1559 u63 63),Z2367,Z3301⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3577,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1152 71),(R Z1768 u3 3),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3829,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1951 70),Z2755⟩,⟨⟨(R u1 Z800 1),(R (R Z4062 u63 63) u127 127),(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2230 44),Z2888⟩,⟨⟨Z977,Z4132,Z977,Z977⟩,(R Z1609 u64 64),Z2395,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1035,(R (R Z4157 u63 63) u127 127),Z1035,Z1035⟩,Z1636,(R Z2482 u108 108)⟩,⟨⟨Z503,Z3633,Z503,Z503⟩,Z1204,Z1829,Z2663⟩,⟨⟨(R u70 Z677 70),Z3876,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1392,Z2019,Z2787⟩,⟨⟨Z876,Z4083,Z876,Z876⟩,Z1510,Z2306,Z3096⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3488,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1076 6),Z1696,Z2548⟩,⟨⟨Z556,Z3719,Z556,Z556⟩,Z1271,(R Z1875 u5 5),Z2685⟩,⟨⟨(R u71 Z726 71),Z4028,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1414,(R u121 (R u105 Z2093 105) 121),Z2807⟩,⟨⟨Z907,Z4102,Z907,Z907⟩,Z1532,Z2341,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3540,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u7 Z1120 7),(R Z1741 u66 66),(R Z2593 u122 122)⟩,⟨⟨Z596,Z3787,Z596,Z596⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1923 6),Z2721⟩,⟨⟨Z772,Z4046,Z772,Z772⟩,Z1449,(R u105 Z2150 105),(R Z2853 u127 127)⟩,⟨⟨(R Z945 u67 67),Z4118,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1565,Z2372,Z3305⟩⟩,⟨⟨⟨Z459,Z3593,Z459,Z459⟩,Z1158,Z1777,Z2647⟩,⟨⟨(R u6 Z638 6),Z3835,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1376,(R u7 Z1971 7),Z2762⟩,⟨⟨(R u65 Z821 65),Z4066,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1485,(R u44 Z2234 44),Z2894⟩,⟨⟨Z990,(R (R Z4139 u63 63) u127 127),Z990,Z990⟩,(R Z1613 u64 64),Z2412,Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3390,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1045,(R (R Z4161 u63 63) u127 127),Z1045,Z1045⟩,(R u1 Z1644 1),(R Z2486 u108 108)⟩,⟨⟨Z510,Z3649,Z510,Z510⟩,(R Z1213 u72 72),Z1841,Z2667⟩,⟨⟨(R u7 Z691 7),Z3881,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1402,(R Z2033 u8 8),Z2792⟩,⟨⟨Z884,Z4088,Z884,Z884⟩,Z1514,(R u105 Z2313 105),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3500,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),Z1707,(R Z2563 u58 58)⟩,⟨⟨Z567,Z3756,Z567,Z567⟩,(R Z1291 u58 58),Z1889,Z2689⟩,⟨⟨(R u71 Z732 71),Z4032,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1418,(R u121 (R u105 Z2102 105) 121),Z2813⟩,⟨⟨(R Z921 u3 3),Z4106,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1536,Z2351,Z3199⟩⟩,⟨⟨⟨Z421,Z3563,Z421,Z421⟩,(R u7 Z1130 7),(R Z1745 u66 66),(R Z2616 u59 59)⟩,⟨⟨Z607,Z3803,Z607,Z607⟩,(R Z1345 u59 59),(R u70 Z1938 70),Z2730⟩,⟨⟨Z781,Z4050,Z781,Z781⟩,Z1453,(R (R Z2196 u41 41) u59 59),(R Z2858 u127 127)⟩,⟨⟨(R Z950 u67 67),(R (R Z4122 u63 63) u127 127),(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1582 u127 127),Z2378,Z3309⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3606,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1174,Z1789,Z2651⟩,⟨⟨(R u6 Z650 6),Z3854,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1380,(R u71 Z1988 71),Z2767⟩,⟨⟨Z845,Z4070,Z845,Z845⟩,Z1490,(R u44 Z2238 44),Z2906⟩,⟨⟨Z1000,Z4145,Z1000,Z1000⟩,Z1620,Z2421,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3441,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1054 u69 69),Z4165,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1661 u41 41),(R u57 Z2496 57)⟩,⟨⟨(R Z522 u67 67),Z3670,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1226 57),(R Z1849 u108 108),Z2677⟩,⟨⟨(R u7 Z703 7),Z4018,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1406,Z2043,Z2797⟩,⟨⟨(R Z894 u66 66),Z4092,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1519,Z2329,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z368,Z3509,Z368,Z368⟩,(R u70 Z1099 70),Z1721,Z2579⟩,⟨⟨(R Z576 u108 108),Z3763,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1295 u58 58),(R Z1901 u69 69),Z2693⟩,⟨⟨Z745,Z4037,Z745,Z745⟩,Z1422,(R u121 (R u105 Z2109 105) 121),(R Z2832 u63 63)⟩,⟨⟨Z928,Z4110,Z928,Z928⟩,Z1546,Z2361,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z431,Z3570,Z431,Z431⟩,(R u71 Z1144 71),Z1754,Z2627⟩,⟨⟨Z616,Z3824,Z616,Z616⟩,Z1354,(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z789 u72 72),Z4058,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1468,(R u44 Z2226 44),(R Z2881 u64 64)⟩,⟨⟨Z973,Z4128,Z973,Z973⟩,(R Z1586 u127 127),Z2383,(R Z3314 u127 127)⟩⟩,⟨⟨⟨Z474,Z3613,Z474,Z474⟩,(R Z1184 u8 8),(R Z1798 u67 67),Z2655⟩,⟨⟨(R u70 Z661 70),Z3861,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1384,(R u71 Z1997 71),Z2776⟩,⟨⟨Z856,Z4075,Z856,Z856⟩,Z1494,(R u44 Z2242 44),Z2910⟩,⟨⟨Z1004,Z4149,Z1004,Z1004⟩,Z1626,Z2435,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3376,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z1027 u5 5),Z4154,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1633,Z2475⟩,⟨⟨Z493,Z3620,Z493,Z493⟩,Z1198,Z1812,Z2660⟩,⟨⟨(R u70 Z673 70),Z3873,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,(R u71 Z2004 71),Z2784⟩,⟨⟨(R Z868 u2 2),Z4080,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1505,(R Z2301 u41 41),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3470,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),(R u105 (R u65 Z1681 65) 105),(R u57 Z2505 57)⟩,⟨⟨(R u44 Z531 44),Z3708,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u57 Z1235 57),Z1860,Z2682⟩,⟨⟨(R u71 Z720 71),Z4024,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1411,Z2054,Z2804⟩,⟨⟨Z902,Z4099,Z902,Z902⟩,Z1526,Z2336,Z3178⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3519,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1113 7),Z1731,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z584,Z3783,Z584,Z584⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1918 6),Z2700⟩,⟨⟨(R Z761 u8 8),Z4043,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1428,(R u44 Z2132 44),Z2839⟩,⟨⟨Z937,Z4115,Z937,Z937⟩,Z1561,Z2368,Z3302⟩⟩,⟨⟨⟨Z448,Z3579,Z448,Z448⟩,(R u71 Z1153 71),Z1773,(R Z2643 u113 113)⟩,⟨⟨(R Z631 u69 69),Z3830,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1373 u123 123),Z1952,Z2758⟩,⟨⟨(R u1 Z802 1),Z4063,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2231 44),Z2890⟩,⟨⟨Z979,Z4135,Z979,Z979⟩,(R Z1610 u64 64),(R Z2407 u63 63),Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3384,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1039,Z4158,Z1039,Z1039⟩,Z1637,(R Z2483 u108 108)⟩,⟨⟨Z504,Z3641,Z504,Z504⟩,Z1207,Z1831,Z2664⟩,⟨⟨(R u70 Z679 70),Z3877,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1393,Z2023,Z2788⟩,⟨⟨Z878,Z4085,Z878,Z878⟩,Z1511,(R u105 Z2307 105),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3489,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1077 6),Z1699,Z2551⟩,⟨⟨Z561,Z3733,Z561,Z561⟩,Z1274,Z1880,Z2686⟩,⟨⟨(R u71 Z727 71),Z4029,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1415,(R u121 (R u105 Z2096 105) 121),Z2809⟩,⟨⟨Z913,Z4103,Z913,Z913⟩,Z1533,Z2345,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3545,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1124 7),(R Z1742 u66 66),Z2594⟩,⟨⟨Z599,Z3789,Z599,Z599⟩,(R Z1321 u122 122),(R u6 Z1924 6),Z2722⟩,⟨⟨Z775,(R (R Z4047 u63 63) u127 127),Z775,Z775⟩,Z1450,(R u105 Z2152 105),(R Z2854 u127 127)⟩,⟨⟨(R Z947 u67 67),Z4119,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1566,Z2374,Z3306⟩⟩,⟨⟨⟨Z460,Z3596,Z460,Z460⟩,Z1163,Z1778,Z2648⟩,⟨⟨(R u6 Z642 6),Z3837,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1377,(R u7 Z1973 7),Z2764⟩,⟨⟨(R u65 Z824 65),Z4067,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,(R u44 Z2235 44),Z2899⟩,⟨⟨Z991,Z4140,Z991,Z991⟩,Z1616,Z2413,Z3328⟩⟩⟩,⟨⟨⟨⟨Z187,Z3412,Z187,Z187⟩,⟨Z1048,Z4162,Z1048,Z1048⟩,(R u1 Z1647 1),(R Z2487 u108 108)⟩,⟨⟨Z516,Z3651,Z516,Z516⟩,(R u57 Z1220 57),(R Z1846 u108 108),Z2674⟩,⟨⟨(R u7 Z694 7),Z4015,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1403,Z2038,Z2793⟩,⟨⟨Z886,(R (R Z4089 u63 63) u127 127),Z886,Z886⟩,Z1516,(R u105 Z2315 105),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),Z1710,(R Z2565 u58 58)⟩,⟨⟨Z570,Z3757,Z570,Z570⟩,(R Z1292 u58 58),Z1892,Z2690⟩,⟨⟨Z735,Z4033,Z735,Z735⟩,Z1419,(R u121 (R u105 Z2104 105) 121),Z2818⟩,⟨⟨(R Z924 u3 3),Z4107,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1537,Z2357,Z3200⟩⟩,⟨⟨⟨Z424,Z3564,Z424,Z424⟩,Z1132,Z1746,(R Z2618 u59 59)⟩,⟨⟨Z609,Z3806,Z609,Z609⟩,(R Z1346 u59 59),(R u70 Z1940 70),Z2736⟩,⟨⟨Z784,Z4051,Z784,Z784⟩,Z1456,(R (R Z2221 u108 108) u123 123),Z2859⟩,⟨⟨Z951,Z4124,Z951,Z951⟩,(R Z1583 u127 127),Z2379,Z3310⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3608,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1176,(R Z1794 u67 67),Z2652⟩,⟨⟨(R u6 Z651 6),Z3858,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1381,(R u71 Z1991 71),Z2768⟩,⟨⟨Z847,Z4071,Z847,Z847⟩,Z1491,(R u44 Z2239 44),Z2907⟩,⟨⟨Z1001,(R (R Z4146 u63 63) u127 127),Z1001,Z1001⟩,Z1623,(R Z2432 u127 127),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3446,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,(R (R Z4166 u63 63) u127 127),Z1057,Z1057⟩,(R u65 Z1670 65),(R u57 Z2497 57)⟩,⟨⟨(R Z524 u67 67),Z3689,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u57 Z1229 57),(R Z1850 u108 108),Z2678⟩,⟨⟨(R u7 Z706 7),Z4019,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1407,Z2045,Z2800⟩,⟨⟨(R Z896 u66 66),Z4094,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1520,Z2330,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),Z1722,Z2580⟩,⟨⟨(R Z577 u108 108),Z3775,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1306,(R Z1904 u69 69),Z2695⟩,⟨⟨Z746,Z4038,Z746,Z746⟩,Z1423,(R u105 Z2112 105),Z2833⟩,⟨⟨Z929,Z4111,Z929,Z929⟩,(R Z1556 u63 63),Z2363,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z433,Z3572,Z433,Z433⟩,(R u71 Z1146 71),Z1758,Z2630⟩,⟨⟨Z622,Z3826,Z622,Z622⟩,Z1365,(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z792,Z4059,Z792,Z792⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2227 44),(R Z2884 u64 64)⟩,⟨⟨Z974,Z4129,Z974,Z974⟩,Z1587,Z2386,(R Z3315 u127 127)⟩⟩,⟨⟨⟨Z480,Z3614,Z480,Z480⟩,(R Z1187 u8 8),Z1799,Z2656⟩,⟨⟨(R u70 Z664 70),Z3862,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1385,(R u71 Z1999 71),Z2780⟩,⟨⟨Z858,(R (R Z4076 u63 63) u127 127),Z858,Z858⟩,Z1496,(R u44 Z2243 44),Z2911⟩,⟨⟨Z1013,Z4150,Z1013,Z1013⟩,Z1628,(R u44 Z2442 44),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1029 u5 5),Z4155,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1634,Z2477⟩,⟨⟨(R Z496 u3 3),Z3625,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1200,Z1826,Z2661⟩,⟨⟨(R u70 Z674 70),Z3874,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1390,Z2005,Z2785⟩,⟨⟨Z873,Z4081,Z873,Z873⟩,Z1508,(R Z2302 u41 41),Z3052⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3471,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),(R u105 (R u65 Z1684 65) 105),(R u57 Z2506 57)⟩,⟨⟨Z554,Z3710,Z554,Z554⟩,Z1269,Z1869,Z2683⟩,⟨⟨(R u71 Z721 71),Z4025,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1412,(R Z2060 u72 72),Z2805⟩,⟨⟨Z903,Z4100,Z903,Z903⟩,Z1528,Z2337,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3521,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),Z1733,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z590,Z3784,Z590,Z590⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1920 6),Z2703⟩,⟨⟨Z769,Z4044,Z769,Z769⟩,Z1431,(R (R Z2142 u41 41) u58 58),Z2844⟩,⟨⟨Z939,Z4116,Z939,Z939⟩,Z1562,Z2369,Z3303⟩⟩,⟨⟨⟨Z450,Z3589,Z450,Z450⟩,(R u71 Z1155 71),Z1774,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z633,Z3832,Z633,Z633⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1965 7),Z2759⟩,⟨⟨(R u1 Z804 1),Z4064,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R u44 Z2232 44),Z2891⟩,⟨⟨Z987,Z4137,Z987,Z987⟩,(R Z1611 u64 64),Z2409,Z3321⟩⟩⟩,⟨⟨⟨⟨Z141,Z3385,Z141,Z141⟩,⟨Z1041,Z4159,Z1041,Z1041⟩,Z1638,(R Z2484 u108 108)⟩,⟨⟨Z506,Z3644,Z506,Z506⟩,(R Z1210 u72 72),Z1835,Z2665⟩,⟨⟨Z682,Z3878,Z682,Z682⟩,Z1394,Z2025,Z2790⟩,⟨⟨Z880,Z4086,Z880,Z880⟩,Z1512,(R u105 Z2309 105),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3491,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1086 70),Z1701,Z2560⟩,⟨⟨Z564,Z3735,Z564,Z564⟩,Z1275,Z1883,Z2687⟩,⟨⟨(R u71 Z729 71),Z4030,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,(R u121 (R u105 Z2098 105) 121),Z2810⟩,⟨⟨Z916,Z4104,Z916,Z916⟩,Z1534,Z2346,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3546,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u7 Z1127 7),(R Z1743 u66 66),Z2598⟩,⟨⟨(R Z601 u5 5),Z3792,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R u6 Z1925 6),Z2725⟩,⟨⟨Z777,Z4048,Z777,Z777⟩,Z1451,(R (R Z2169 u108 108) u122 122),(R Z2856 u127 127)⟩,⟨⟨(R Z948 u67 67),Z4120,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1571,Z2376,Z3307⟩⟩,⟨⟨⟨Z463,Z3598,Z463,Z463⟩,Z1170,Z1780,Z2649⟩,⟨⟨(R u6 Z644 6),Z3839,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1378,(R u7 Z1976 7),Z2765⟩,⟨⟨(R u65 Z830 65),Z4068,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,(R u44 Z2236 44),Z2900⟩,⟨⟨Z998,Z4143,Z998,Z998⟩,Z1617,Z2415,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3417,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z1051 u69 69),Z4163,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),(R u57 Z2490 57)⟩,⟨⟨Z519,Z3661,Z519,Z519⟩,(R u57 Z1223 57),(R Z1847 u108 108),Z2675⟩,⟨⟨(R u7 Z700 7),Z4016,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1404,Z2039,Z2794⟩,⟨⟨Z889,Z4090,Z889,Z889⟩,Z1517,(R u105 Z2320 105),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),(R Z1715 u2 2),(R Z2566 u58 58)⟩,⟨⟨Z574,Z3761,Z574,Z574⟩,(R Z1293 u58 58),Z1895,Z2691⟩,⟨⟨Z739,Z4035,Z739,Z739⟩,Z1420,(R u121 (R u105 Z2106 105) 121),Z2819⟩,⟨⟨Z925,Z4108,Z925,Z925⟩,Z1539,Z2358,Z3204⟩⟩,⟨⟨⟨Z427,Z3566,Z427,Z427⟩,(R u71 Z1139 71),Z1749,(R Z2619 u59 59)⟩,⟨⟨Z610,Z3817,Z610,Z610⟩,(R Z1347 u59 59),(R u70 Z1941 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z786 u72 72),Z4052,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1457,(R u44 Z2224 44),Z2863⟩,⟨⟨Z952,Z4125,Z952,Z952⟩,(R Z1584 u127 127),Z2380,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3610,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1178,(R Z1795 u67 67),Z2653⟩,⟨⟨(R u6 Z653 6),Z3859,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1382,(R u71 Z1993 71),Z2770⟩,⟨⟨Z849,Z4073,Z849,Z849⟩,Z1492,(R u44 Z2240 44),Z2908⟩,⟨⟨Z1002,Z4147,Z1002,Z1002⟩,Z1624,(R Z2433 u127 127),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3456,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1060 6),(R (R Z4167 u63 63) u127 127),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),(R u57 Z2499 57)⟩,⟨⟨(R Z526 u67 67),Z3690,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1231 57),(R Z1851 u108 108),Z2679⟩,⟨⟨Z709,Z4020,Z709,Z709⟩,Z1408,Z2048,Z2801⟩,⟨⟨(R Z897 u66 66),Z4095,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1522,Z2332,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),Z1725,Z2583⟩,⟨⟨(R Z578 u108 108),Z3776,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1307,Z1905,Z2696⟩,⟨⟨Z751,Z4040,Z751,Z751⟩,Z1425,Z2117,Z2835⟩,⟨⟨Z931,(R (R Z4112 u63 63) u127 127),Z931,Z931⟩,(R Z1557 u63 63),Z2365,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z437,Z3574,Z437,Z437⟩,(R u71 Z1148 71),Z1760,Z2639⟩,⟨⟨Z625,Z3827,Z625,Z625⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1949 70),Z2753⟩,⟨⟨(R u1 Z795 1),Z4060,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2228 44),(R Z2885 u64 64)⟩,⟨⟨Z975,Z4130,Z975,Z975⟩,Z1589,Z2387,Z3317⟩⟩,⟨⟨⟨Z484,Z3615,Z484,Z484⟩,Z1191,Z1803,Z2657⟩,⟨⟨(R u70 Z667 70),Z3864,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1386,(R u71 Z2000 71),Z2781⟩,⟨⟨Z860,Z4077,Z860,Z860⟩,Z1497,Z2276,(R u57 Z2923 57)⟩,⟨⟨Z1019,Z4151,Z1019,Z1019⟩,Z1629,Z2444,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z4156,Z1032,Z1032⟩,Z1635,Z2481⟩,⟨⟨Z501,Z3632,Z501,Z501⟩,Z1202,Z1828,Z2662⟩,⟨⟨(R u70 Z676 70),Z3875,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,Z2011,Z2786⟩,⟨⟨Z875,Z4082,Z875,Z875⟩,Z1509,(R u105 Z2303 105),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3472,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1074 6),Z1693,Z2541⟩,⟨⟨Z555,Z3716,Z555,Z555⟩,Z1270,(R Z1874 u5 5),Z2684⟩,⟨⟨(R u71 Z723 71),Z4026,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1413,(R Z2061 u72 72),Z2806⟩,⟨⟨Z905,(R (R Z4101 u63 63) u127 127),Z905,Z905⟩,Z1531,Z2339,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3524,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),Z1736,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z593,Z3786,Z593,Z593⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1921 6),Z2707⟩,⟨⟨Z771,Z4045,Z771,Z771⟩,Z1433,(R u105 Z2148 105),Z2845⟩,⟨⟨Z942,Z4117,Z942,Z942⟩,Z1563,Z2371,Z3304⟩⟩,⟨⟨⟨Z457,Z3591,Z457,Z457⟩,(R u71 Z1156 71),Z1775,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z635 6),Z3833,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1375,(R u7 Z1968 7),Z2761⟩,⟨⟨(R u1 Z811 1),Z4065,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1482,(R u44 Z2233 44),Z2893⟩,⟨⟨Z989,Z4138,Z989,Z989⟩,(R Z1612 u64 64),Z2410,Z3323⟩⟩⟩,⟨⟨⟨⟨Z161,Z3386,Z161,Z161⟩,⟨Z1043,Z4160,Z1043,Z1043⟩,Z1639,Z2485⟩,⟨⟨Z507,Z3645,Z507,Z507⟩,(R Z1212 u72 72),Z1837,Z2666⟩,⟨⟨Z686,Z3879,Z686,Z686⟩,Z1395,Z2028,Z2791⟩,⟨⟨Z882,Z4087,Z882,Z882⟩,Z1513,Z2311,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3495,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1089 70),Z1705,(R Z2562 u58 58)⟩,⟨⟨Z565,Z3746,Z565,Z565⟩,Z1280,Z1886,Z2688⟩,⟨⟨(R u71 Z730 71),(R (R Z4031 u63 63) u127 127),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1417,(R u121 (R u105 Z2100 105) 121),Z2812⟩,⟨⟨(R Z919 u3 3),Z4105,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1535,Z2348,Z3198⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3547,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u7 Z1129 7),(R Z1744 u66 66),(R Z2615 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3801,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1344 u59 59),(R u70 Z1935 70),Z2729⟩,⟨⟨Z778,Z4049,Z778,Z778⟩,Z1452,Z2170,(R Z2857 u127 127)⟩,⟨⟨(R Z949 u67 67),Z4121,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1572,Z2377,Z3308⟩⟩,⟨⟨⟨Z466,Z3603,Z466,Z466⟩,Z1172,Z1786,Z2650⟩,⟨⟨(R u6 Z648 6),Z3841,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1379,(R u7 Z1977 7),Z2766⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4069,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1488,(R u44 Z2237 44),Z2903⟩,⟨⟨Z999,Z4144,Z999,Z999⟩,Z1619,Z2419,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3424,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z1053 u69 69),(R (R Z4164 u63 63) u127 127),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),(R u57 Z2493 57)⟩,⟨⟨(R Z521 u67 67),Z3663,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1225 57),Z1848,Z2676⟩,⟨⟨(R u7 Z701 7),Z4017,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1405,Z2042,Z2796⟩,⟨⟨(R Z892 u66 66),Z4091,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1518,(R Z2326 u125 125),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3508,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1097 70),Z1720,(R Z2567 u58 58)⟩,⟨⟨(R Z575 u108 108),Z3762,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1294 u58 58),(R Z1900 u69 69),Z2692⟩,⟨⟨Z742,Z4036,Z742,Z742⟩,Z1421,(R u121 (R u105 Z2107 105) 121),(R Z2830 u63 63)⟩,⟨⟨Z926,Z4109,Z926,Z926⟩,Z1540,Z2359,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z428,Z3568,Z428,Z428⟩,(R u71 Z1142 71),Z1752,Z2626⟩,⟨⟨Z612,Z3823,Z612,Z612⟩,Z1353,(R u70 Z1944 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z787 u72 72),Z4053,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1462,(R u44 Z2225 44),(R Z2880 u64 64)⟩,⟨⟨Z958,Z4127,Z958,Z958⟩,(R Z1585 u127 127),Z2382,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3612,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1181,(R Z1796 u67 67),Z2654⟩,⟨⟨Z656,Z3860,Z656,Z656⟩,Z1383,(R u71 Z1994 71),Z2771⟩,⟨⟨Z854,Z4074,Z854,Z854⟩,Z1493,(R u44 Z2241 44),Z2909⟩,⟨⟨Z1003,Z4148,Z1003,Z1003⟩,Z1625,(R Z2434 u127 127),Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3465,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1063 6),(R u105 (R u65 Z1675 65) 105),(R u57 Z2502 57)⟩,⟨⟨Z527,Z3691,Z527,Z527⟩,(R u57 Z1232 57),Z1852,Z2680⟩,⟨⟨(R u71 Z714 71),Z4021,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1409,Z2049,Z2802⟩,⟨⟨Z898,Z4097,Z898,Z898⟩,Z1523,Z2333,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3515,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1103 70),Z1727,Z2586⟩,⟨⟨(R Z579 u108 108),Z3778,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1309,(R u6 Z1912 6),Z2698⟩,⟨⟨Z755,Z4041,Z755,Z755⟩,Z1426,(R u44 Z2128 44),Z2836⟩,⟨⟨Z933,Z4113,Z933,Z933⟩,(R Z1558 u63 63),Z2366,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z440,Z3575,Z440,Z440⟩,(R u71 Z1150 71),Z1763,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3828,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1950 70),Z2754⟩,⟨⟨(R u1 Z798 1),Z4061,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),(R u44 Z2229 44),Z2887⟩,⟨⟨Z976,(R (R Z4131 u63 63) u127 127),Z976,Z976⟩,Z1608,Z2393,Z3318⟩⟩,⟨⟨⟨Z486,Z3616,Z486,Z486⟩,Z1194,Z1806,Z2658⟩,⟨⟨(R u70 Z668 70),Z3866,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1387,(R u71 Z2002 71),Z2782⟩,⟨⟨Z863,Z4078,Z863,Z863⟩,Z1499,(R Z2297 u41 41),(R u57 Z2925 57)⟩,⟨⟨Z1022,(R (R Z4152 u63 63) u127 127),Z1022,Z1022⟩,Z1630,(R Z2459 u64 64),Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
