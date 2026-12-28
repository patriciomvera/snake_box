import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1825355 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 15235375299) (lf 140754468700348) (lf 141841429446674)) (node (lf 981871590655615122) (lf 1531274456747122756) (lf 3490145) (lf 981871590655615122)) (node (lf 58827831861283) (lf 1827035) (lf 123158187999296) (lf 58827831861283)) (node (lf 3825541145) (lf 62129722712165) (lf 3825541145) (lf 3825541145))) (node (node (lf 1695919) (lf 1695943) (lf 17248952513) (lf 1695919)) (node (lf 12819095707) (lf 122060287918230) (lf 3416479) (lf 12819095707)) (node (lf 15906218155) (lf 15772459235) (lf 131955623329876) (lf 15906218155)) (node (lf 105015911276699) (lf 9298240007368015970476) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 46732801155093) (lf 14832738507) (lf 3195149) (lf 46732801155093)) (node (lf 12013854883) (lf 122610245001371) (lf 138548666662936) (lf 12013854883)) (node (lf 16040452263) (lf 1062977070778040516) (lf 138554572243056) (lf 16040452263)) (node (lf 106115557187741) (lf 1974385) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 101715094462613) (lf 1712209) (lf 3440955) (lf 101715094462613)) (node (lf 1026915284316102818) (lf 139103053717709) (lf 125356405981236) (lf 1026915284316102818)) (node (lf 1387141674337476628) (lf 1974505) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 12953575599) (lf 17248886969) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 13020446866) (lf 55531042021443) (lf 17248805055) (lf 13020446866)) (node (lf 14832345243) (lf 121510330671253) (lf 3457381) (lf 14832345243)) (node (lf 129204227498147) (lf 1826975) (lf 138551351017536) (lf 129204227498147)) (node (lf 35737953443865) (lf 68727060930661) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 10134659219) (lf 120410416455883) (lf 17248952545) (lf 10134659219)) (node (lf 14966841503) (lf 1777753) (lf 3539325) (lf 14966841503)) (node (lf 15906218149) (lf 1859779) (lf 128657491050586) (lf 15906218149)) (node (lf 855787295844221082) (lf 1648378493627121710) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 117110136316053) (lf 14832738501) (lf 3162391) (lf 117110136316053)) (node (lf 55528088969251) (lf 990912328639266970) (lf 1376296) (lf 55528088969251)) (node (lf 62126769446957) (lf 16040927459) (lf 62126769446957) (lf 62126769446957)) (node (lf 139100906021021) (lf 13577312605488510795824) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 7969822190145161576584) (lf 131955422773452) (lf 3473729) (lf 7969822190145161576584)) (node (lf 1324083581899038754) (lf 9298167940976811344028) (lf 105565599039546) (lf 1324083581899038754)) (node (lf 846777897163571364) (lf 1925227) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 864796144299262110) (lf 17181769912) (lf 864796144299262110) (lf 864796144299262110)))) (node (node (node (lf 147339658756124) (lf 125908377247941) (lf 17181687998) (lf 147339658756124)) (node (lf 12684861589) (lf 990909030104334484) (lf 3408241) (lf 12684861589)) (node (lf 129205167055019) (lf 12986944728738600517664) (lf 1867876) (lf 129205167055019)) (node (lf 12953526441) (lf 139104127639757) (lf 12953526441) (lf 12953526441))) (node (node (lf 10403111059) (lf 129206509461699) (lf 3219847) (lf 10403111059)) (node (lf 53330676293661) (lf 1843417) (lf 102264782405656) (lf 53330676293661)) (node (lf 11879702699) (lf 1876069) (lf 128657893703776) (lf 11879702699)) (node (lf 1548349) (lf 16175194319) (lf 1548349) (lf 1548349))) (node (node (lf 954862087519248530) (lf 1695823) (lf 3375413) (lf 954862087519248530)) (node (lf 95119098552483) (lf 68725987057755) (lf 131952670539816) (lf 95119098552483)) (node (lf 12550840499) (lf 127558517047462) (lf 12550840499) (lf 12550840499)) (node (lf 9298023808194401632412) (lf 9445818464107210014896) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 50031738707987) (lf 14295916739) (lf 3391829) (lf 50031738707987)) (node (lf 95668787273890) (lf 53332690034767) (lf 123157785346106) (lf 95668787273890)) (node (lf 846777897163456660) (lf 131407546245291) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 11806208975238511067168) (lf 208915598770268) (lf 11806208975238511067168) (lf 11806208975238511067168)))) (node (node (node (lf 13691617436) (lf 1026937276964839618) (lf 17249050817) (lf 13691617436)) (node (lf 10805829783) (lf 14564253847) (lf 3187075) (lf 10805829783)) (node (lf 3020251173) (lf 141302345474209) (lf 119860995244116) (lf 3020251173)) (node (lf 1414164371881812010) (lf 139104127590573) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 7748434236364146507923) (lf 1053955576194228418) (lf 3514795) (lf 7748434236364146507923)) (node (lf 2885984291) (lf 1558297154291458122) (lf 119856968712216) (lf 2885984291)) (node (lf 11745452199) (lf 128108474425541) (lf 131956697071716) (lf 11745452199)) (node (lf 68723839311925) (lf 16040943823) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 10671562903) (lf 16040714443) (lf 3506485) (lf 10671562903)) (node (lf 125906229436579) (lf 123709890977949) (lf 1474612) (lf 125906229436579)) (node (lf 12550824083) (lf 62129454227497) (lf 12550824083) (lf 12550824083)) (node (lf 35738356244511) (lf 1859763) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 120409073885339) (lf 1728659) (lf 3359067) (lf 120409073885339)) (node (lf 8560118005452542083208) (lf 1843423) (lf 138550948364346) (lf 8560118005452542083208)) (node (lf 3825639465) (lf 1071986469458493610) (lf 3825639465) (lf 3825639465)) (node (lf 15235326147) (lf 1711436585126035516) (lf 15235326147) (lf 15235326147))))) (node (node (node (node (lf 1335443) (lf 8338874188302428700867) (lf 139104060407996) (lf 1335443)) (node (lf 4093878299) (lf 1531274456747122708) (lf 3514795) (lf 4093878299)) (node (lf 102816082665643) (lf 14967070927) (lf 125357211287616) (lf 102816082665643)) (node (lf 35737953542185) (lf 68727060930667) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 13825851550) (lf 1663051) (lf 17249050865) (lf 13825851550)) (node (lf 14966579355) (lf 118761350283414) (lf 3441021) (lf 14966579355)) (node (lf 11879686309) (lf 15369789635) (lf 138552693194836) (lf 11879686309)) (node (lf 105015911211163) (lf 9298240007367613317292) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 117108257235091) (lf 15906480331) (lf 3162383) (lf 117108257235091)) (node (lf 15235113123) (lf 999920078253867210) (lf 98967321215016) (lf 15235113123)) (node (lf 16040583343) (lf 1062977070778040484) (lf 16040583343) (lf 16040583343)) (node (lf 103916399665325) (lf 62129856913457) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 119309428007063) (lf 62128917192783) (lf 3522875) (lf 119309428007063)) (node (lf 1026919682362613922) (lf 139103053717661) (lf 128654940913716) (lf 1026919682362613922)) (node (lf 1387139475112755220) (lf 1908905) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12953575583) (lf 17248755897) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 11275534473) (lf 55531042086981) (lf 16040845503) (lf 11275534473)) (node (lf 10805813397) (lf 990910679573217476) (lf 3391851) (lf 10805813397)) (node (lf 129205167038635) (lf 1843297) (lf 1736788) (lf 129205167038635)) (node (lf 12953526453) (lf 132507057873069) (lf 12953526453) (lf 12953526453))) (node (node (lf 10403094675) (lf 129206375243971) (lf 17248952513) (lf 10403094675)) (node (lf 8191210140627843104918) (lf 53332287332377) (lf 3383707) (lf 8191210140627843104918)) (node (lf 15906349229) (lf 1859747) (lf 131956025983066) (lf 15906349229)) (node (lf 855787295844155546) (lf 1974511) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 117110136348821) (lf 15906480325) (lf 3522841) (lf 117110136348821)) (node (lf 55528357437477) (lf 999919527894007962) (lf 116559507521576) (lf 55528357437477)) (node (lf 62126769446953) (lf 15638225095) (lf 62126769446953) (lf 62126769446953)) (node (lf 139100905971885) (lf 13577312604388730732592) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 7969822190145161560200) (lf 131956429430990) (lf 3506497) (lf 7969822190145161560200)) (node (lf 11342766243) (lf 9298167940976811278492) (lf 1523770) (lf 11342766243)) (node (lf 846777897163571348) (lf 1630363545496281162) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1581121) (lf 17181638840) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1417373) (lf 116561924366530) (lf 15973728446) (lf 1417373)) (node (lf 14832345237) (lf 14967054547) (lf 3457393) (lf 14832345237)) (node (lf 129205167022243) (lf 12986944728738600452128) (lf 1917034) (lf 129205167022243)) (node (lf 12953526425) (lf 139104127639725) (lf 12953526425) (lf 12953526425))) (node (node (lf 12013723795) (lf 129207314800843) (lf 3350935) (lf 12013723795)) (node (lf 53330676293657) (lf 1777817) (lf 105563317338136) (lf 53330676293657)) (node (lf 11879702695) (lf 1603340847951945796) (lf 131956428636256) (lf 11879702695)) (node (lf 35738222026805) (lf 16175194287) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 1237015) (lf 14966989007) (lf 3391797) (lf 1237015)) (node (lf 99517145063587) (lf 68725718605909) (lf 138549740404776) (lf 99517145063587)) (node (lf 12148170915) (lf 130857454583974) (lf 12148170915) (lf 12148170915)) (node (lf 9298023808193998979228) (lf 9445818464107209818288) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 102815008792731) (lf 14295916691) (lf 3424597) (lf 102815008792731)) (node (lf 101716168335525) (lf 53332690034719) (lf 125356808634426) (lf 101716168335525)) (node (lf 1396149973103722518) (lf 131407411962027) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 11806208974138999439392) (lf 208915598770236) (lf 11806208974138999439392) (lf 11806208974138999439392)))) (node (node (node (lf 148439304618014) (lf 125358554316997) (lf 2105585) (lf 148439304618014)) (node (lf 12819112095) (lf 14967005383) (lf 3219847) (lf 12819112095)) (node (lf 11879686315) (lf 9445746397716005191840) (lf 123159530176596) (lf 11879686315)) (node (lf 1414164371881811994) (lf 9298240007368016167116) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 1220629) (lf 1053962173398212802) (lf 3547567) (lf 1220629)) (node (lf 11208532131) (lf 1558297154291458074) (lf 125354526933016) (lf 11208532131)) (node (lf 12819226795) (lf 130307497681093) (lf 138553766936676) (lf 12819226795)) (node (lf 68723839311917) (lf 16040943791) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 10671546515) (lf 14966972615) (lf 3408183) (lf 10671546515)) (node (lf 125906229469349) (lf 121510733455565) (lf 116560312827956) (lf 125906229469349)) (node (lf 837768498751226002) (lf 16175145189) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 4362592303) (lf 1728691) (lf 4362592303) (lf 4362592303))) (node (node (lf 120409073901723) (lf 14698569923) (lf 3391835) (lf 120409073901723)) (node (lf 8560118009301034123400) (lf 15101321375) (lf 1572928) (lf 8560118009301034123400)) (node (lf 3825639449) (lf 1062978719843958954) (lf 3825639449) (lf 3825639449)) (node (lf 13624729795) (lf 141304224653533) (lf 13624729795) (lf 13624729795))))) (node (node (node (node (lf 1597587) (lf 1613893) (lf 17248936159) (lf 1597587)) (node (lf 10537361557) (lf 121510330785941) (lf 3391845) (lf 10537361557)) (node (lf 129204361732267) (lf 14967070879) (lf 128655746220096) (lf 129204361732267)) (node (lf 35737953542169) (lf 68726792478821) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 1204243) (lf 58829979623499) (lf 17249050849) (lf 1204243)) (node (lf 12819095703) (lf 122060287819926) (lf 3473789) (lf 12819095703)) (node (lf 15906250925) (lf 15369789603) (lf 123159932829786) (lf 15906250925)) (node (lf 102816351084699) (lf 1957999) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 117110136283283) (lf 14027432133) (lf 3211535) (lf 117110136283283)) (node (lf 8338730055520019054755) (lf 999920078253867162) (lf 102265856147496) (lf 8338730055520019054755)) (node (lf 1450033) (lf 1044961022799544484) (lf 1450033) (lf 1450033)) (node (lf 103916399665309) (lf 62129856716849) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7969714099905612644488) (lf 62128917192781) (lf 3408193) (lf 7969714099905612644488)) (node (lf 1026919682631049378) (lf 9298167940976811344076) (lf 131953475846196) (lf 1026919682631049378)) (node (lf 101716973740181) (lf 15638241449) (lf 101716973740181) (lf 101716973740181)) (node (lf 12819325103) (lf 15638143161) (lf 12819325103) (lf 12819325103)))) (node (node (node (lf 1245321) (lf 117111747289283) (lf 17181819102) (lf 1245321)) (node (lf 12684894365) (lf 990910679573217428) (lf 3457387) (lf 12684894365)) (node (lf 102816082649251) (lf 53332690018385) (lf 1785946) (lf 102816082649251)) (node (lf 12416622761) (lf 139104127639781) (lf 12416622761) (lf 12416622761))) (node (node (lf 12013707411) (lf 129207314784459) (lf 3162371) (lf 12013707411)) (node (lf 53330676293663) (lf 1777877) (lf 92369177608216) (lf 53330676293663)) (node (lf 8707709976289488486564) (lf 15772442819) (lf 138553095848026) (lf 8707709976289488486564)) (node (lf 846779546229620890) (lf 16175194319) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 810733705035423890) (lf 15906611405) (lf 3178789) (lf 810733705035423890)) (node (lf 55528894308389) (lf 1810525) (lf 125355600674856) (lf 55528894308389)) (node (lf 864788446912544936) (lf 130857454813382) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139100905971869) (lf 141303419363565) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 1269787) (lf 1745107) (lf 3522881) (lf 1269787)) (node (lf 11745435815) (lf 9298167940976408625308) (lf 116560715481146) (lf 11745435815)) (node (lf 828761849185206420) (lf 131407546245347) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 11806208975238779568176) (lf 15571026104) (lf 11806208975238779568176) (lf 11806208975238779568176)))) (node (node (node (lf 1679517) (lf 125358017388738) (lf 2105597) (lf 1679517)) (node (lf 14832607389) (lf 14564352199) (lf 3482023) (lf 14832607389)) (node (lf 837765199746654370) (lf 12986944727638820388896) (lf 1966192) (lf 837765199746654370)) (node (lf 12416524441) (lf 139104396091597) (lf 12416524441) (lf 12416524441))) (node (node (lf 14161207443) (lf 129207314768067) (lf 3449251) (lf 14161207443)) (node (lf 1008911880453079196) (lf 15101272277) (lf 1245208) (lf 1008911880453079196)) (node (lf 12819243183) (lf 1603340847951945764) (lf 138553498501216) (lf 12819243183)) (node (lf 68723839311931) (lf 1958123) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 1252017190694215698) (lf 13893198023) (lf 3424565) (lf 1252017190694215698)) (node (lf 125905424130211) (lf 68725987057749) (lf 102266661453876) (lf 125905424130211)) (node (lf 12148170899) (lf 130857051930790) (lf 12148170899) (lf 12148170899)) (node (lf 1564735) (lf 9445818464106941382832) (lf 1564735) (lf 1564735))) (node (node (lf 120407194837147) (lf 1794259) (lf 3490133) (lf 120407194837147)) (node (lf 101716705222823) (lf 15101321435) (lf 128655343566906) (lf 101716705222823)) (node (lf 1515577) (lf 1071986469458690250) (lf 1515577) (lf 1515577)) (node (lf 13356277955) (lf 208915598639164) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 1433759) (lf 13893165251) (lf 2105569) (lf 1433759)) (node (lf 14966595743) (lf 14966907031) (lf 3375485) (lf 14966595743)) (node (lf 11611234469) (lf 9445746397715736690848) (lf 125358553464916) (lf 11611234469)) (node (lf 103916399648923) (lf 9298240007368016167084) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 46730922074131) (lf 1679437) (lf 3383707) (lf 46730922074131)) (node (lf 11476967587) (lf 122610379350219) (lf 128653061865496) (lf 11476967587)) (node (lf 16040452267) (lf 128108474179749) (lf 131957099724906) (lf 16040452267)) (node (lf 68723839311901) (lf 1958095) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 86871620378770) (lf 16040714439) (lf 3424567) (lf 86871620378770)) (node (lf 125906229502117) (lf 139103053766869) (lf 119858847760436) (lf 125906229502117)) (node (lf 1482805) (lf 1908965) (lf 1482805) (lf 1482805)) (node (lf 4362592287) (lf 15168323762) (lf 4362592287) (lf 4362592287))) (node (node (lf 120409073868947) (lf 14698569875) (lf 3440987) (lf 120409073868947)) (node (lf 8560118009301034107016) (lf 15101321423) (lf 116561118134336) (lf 8560118009301034107016)) (node (lf 4362543145) (lf 1071985919098699946) (lf 4362543145) (lf 4362543145)) (node (lf 15235342531) (lf 140754468831452) (lf 15235342531) (lf 15235342531))))) (node (node (node (node (lf 1597603) (lf 46734412128323) (lf 17248936127) (lf 1597603)) (node (lf 12684861595) (lf 121510599237829) (lf 3424613) (lf 12684861595)) (node (lf 102815948431523) (lf 1827023) (lf 131954281152576) (lf 102815948431523)) (node (lf 31339638497305) (lf 59930565189709) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 1543675923) (lf 58829979607107) (lf 17249050817) (lf 1543675923)) (node (lf 14966579351) (lf 122059885166742) (lf 3506557) (lf 14966579351)) (node (lf 12684992677) (lf 1925347) (lf 125358956118106) (lf 12684992677)) (node (lf 855787295844221098) (lf 62129856929839) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 117108525703317) (lf 14832771277) (lf 3326223) (lf 117108525703317)) (node (lf 1351717) (lf 999920078253801626) (lf 105564391079976) (lf 1351717)) (node (lf 62126769446959) (lf 1062975421309026468) (lf 62126769446959) (lf 62126769446959)) (node (lf 139100906021037) (lf 13577312605488510992432) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 7969822186296669536392) (lf 123159329751244) (lf 3440961) (lf 7969822186296669536392)) (node (lf 1368103) (lf 8265136760400524181660) (lf 138550545711156) (lf 1368103)) (node (lf 99517816152213) (lf 16175145129) (lf 99517816152213) (lf 99517816152213)) (node (lf 12819325087) (lf 17181769944) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 1376393) (lf 125908377182403) (lf 17181819070) (lf 1376393)) (node (lf 14832378013) (lf 972894631594852500) (lf 3342703) (lf 14832378013)) (node (lf 129204361715875) (lf 12986944728738600517712) (lf 1835104) (lf 129204361715875)) (node (lf 12416622745) (lf 130307900350669) (lf 12416622745) (lf 12416622745))) (node (node (lf 14161191059) (lf 120410416439491) (lf 3195139) (lf 14161191059)) (node (lf 35736342732825) (lf 14564368537) (lf 98966247473176) (lf 35736342732825)) (node (lf 3154468903) (lf 15772442787) (lf 125359358771296) (lf 3154468903)) (node (lf 855786745484361882) (lf 16175194287) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 954848893111279762) (lf 8707854109071898132676) (lf 3162407) (lf 954848893111279762)) (node (lf 10773348923201055662114) (lf 53332555817045) (lf 128654135607336) (lf 10773348923201055662114)) (node (lf 1080969475564880044) (lf 130857454813350) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7084401006900703232156) (lf 9445818464107210014928) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 50031738724379) (lf 14698586323) (lf 3547567) (lf 50031738724379)) (node (lf 11745419427) (lf 1826911) (lf 119859250413626) (lf 11745419427)) (node (lf 846776247694688404) (lf 131407546245323) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 11806208975238779568160) (lf 2072701) (lf 11806208975238779568160) (lf 11806208975238779568160)))) (node (node (node (lf 1679533) (lf 125358554259650) (lf 17249050865) (lf 1679533)) (node (lf 10805829787) (lf 14967054535) (lf 3449251) (lf 10805829787)) (node (lf 1053937981860438178) (lf 141302345490653) (lf 2064508) (lf 1053937981860438178)) (node (lf 864792845361676440) (lf 139104127590605) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 12013756563) (lf 981897982156300482) (lf 3482023) (lf 12013756563)) (node (lf 2617548835) (lf 14564368537) (lf 116558433779736) (lf 2617548835)) (node (lf 16040468655) (lf 13134568226422339960868) (lf 128658162139236) (lf 16040468655)) (node (lf 68723570860085) (lf 16040943791) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 10268893331) (lf 14966972619) (lf 3473717) (lf 10268893331)) (node (lf 125905692565667) (lf 123709890977997) (lf 105565196386356) (lf 125905692565667)) (node (lf 12550824099) (lf 1908841) (lf 12550824099) (lf 12550824099)) (node (lf 4362592315) (lf 1859795) (lf 4362592315) (lf 4362592315))) (node (node (lf 102814874558611) (lf 1728707) (lf 3539285) (lf 102814874558611)) (node (lf 8560081976655523119240) (lf 15101321435) (lf 131953878499386) (lf 8560081976655523119240)) (node (lf 4362543157) (lf 1071986469458690218) (lf 4362543157) (lf 4362543157)) (node (lf 13624713411) (lf 1711436585126035516) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 1695903) (lf 1630403) (lf 2105537) (lf 1695903)) (node (lf 10671579287) (lf 122060287918278) (lf 3391869) (lf 10671579287)) (node (lf 12684992683) (lf 1876195) (lf 128657088397396) (lf 12684992683)) (node (lf 105015911276715) (lf 8855504637150434525356) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 46731190542357) (lf 13758980293) (lf 3178765) (lf 46731190542357)) (node (lf 11476983971) (lf 122610379350171) (lf 131951596797976) (lf 11476983971)) (node (lf 12819226791) (lf 130307497435301) (lf 138554169589866) (lf 12819226791)) (node (lf 106115557187757) (lf 1958063) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 84628054252200188107210772) (lf 16040845519) (lf 3359035) (lf 84628054252200188107210772)) (node (lf 810742502202319010) (lf 121510733455517) (lf 123157382692916) (lf 810742502202319010)) (node (lf 1387141674337476644) (lf 15638241449) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 12953575611) (lf 17248887001) (lf 12953575611) (lf 12953575611))) (node (node (lf 837756402579759250) (lf 1744981) (lf 3408225) (lf 837756402579759250)) (node (lf 58827831877675) (lf 15101321375) (lf 119859653066816) (lf 58827831877675)) (node (lf 4362543129) (lf 1941613) (lf 4362543129) (lf 4362543129)) (node (lf 14161633475) (lf 140754468831420) (lf 14161633475) (lf 14161633475))))))
set_option maxRecDepth 524288 in
private def p1825355 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6ba112c17703ae0892337c36307d919b60dc804105aa058422a84a30b7d19ae31c83f28cd303c41aa462584de0a422c1c0410b0507660ec86248ccf0bdc208466580b202d2331c0f901fa04cc0a74661856606541f5449982961262326c0cd06b2052c326846703d9197e0358067013202d2238c471062119760ef841f0821196e12b82c88cb302840f4409d813a02d232bc04902d519560e581cd0031194e12580188ca306a408f81ae8c9f036c1a145e7819a19320dec5e7090a1242057c1bd015e07ca326c4870669192e04880188b0706dc16981610b060a0a324c307077a104a30ac41f0c29191e04f805c8c8b0ca4195800888c7118c2544071830a01c20e7c12b039d163e0fa821489070d640668482872f0e5c2c7464387020cca320c189016607c231fc1f700ab08fc10a4027804e015231ec26f05ba0a3231dc213068d10d621a85b68c7310d40b0463786ba0fb2314c1850c5118c61ae86308c3b06cc30e46338c660b0a2fcc1b30bf118d619783dc8c67028c164454d810a00ac026442f836a02cc0f7420785aa10ba00dc2d10a190046107828a8003006c2a68011040e0002318c31f0c3618be10f85748c5b02fc08a4629836618a2315c2210045081e10382808c5301042fc86278b260582312c1b3015a07ba19bc0cd066d188e12b85ce8b0b01042c280fe8c2b0acc30a462186ba140a07fc2ab01fd11f615683e688c30d141a0812901bd01be230847d00de066230fc09505cd18760a5818303d9186e18f835d0699186618f83408c2f0d841f4461583260faa250c1b30941041608283788c270a3c0fa82a28c23075c0da81ec873b044c1ce426584ca098c218460f84220d1a306c0ef06a9182e010825706fa048408a45378a6e14f41c285388c130cbc0a983dc8c0f09c419683dc8c0b0ca41a6460382fa05fc256453787060e2429b4093851e024c145460182aa09cc1ee45fd83ee08342fe45fb836e0e242fd843507e517fe00a807e8bfb0dd409083a288f702f423d45fb819a15e2255c16d02d6049c07044a1830603340af449983ae05f40f6412186ea04841be447b823a037a227c499089d112624c844888f3128423d446f895611e2231c46f08c5112e237844a887709f421d438f86420e3a2c5c3650b1515c6195857081cb047407245cf847e173a2fcc0b3030a07ba2fbc09505da125e00b81d2892b08cc161448d84660dea245c4950919115624b845488871284245438f871e0dd411f83408037110c00d45f585f210422f9c38307e510be1688518800310bc00045a18b42069a028c02b010a0142072c0bd01c917c616883f08bdf044c0d345ed84ea0f722f5c3c707e617a624f8490873b06bc0d380870aa50e6e1cd80170739179e1ac846c873f0054009839e8bcb029405485768bc70b8c17080188bc3005400b81ce8bbf106c1f3456389ea06d4282436786ce10fa20bc56308360eac20b859506c2103c18485dd852e176e2cb835287670ecc0f2840e8ac70c1c2b145d9827e03c22ebc309060e008a2eac3090045173613685cc8ba7078401145d1814a0a9a2e1c005000e170a0ffc2c5058e07fc11c44438932110a2e7c1f704711736156828c8b97105420645c9870a0fc21e5c14b079511ce24b8472890f125c24345c7883e0faa2e2c03700fd105e20b83ab0819170e0ad83dc88d3124c23445c186ba0d3a2dfc1b907e9124e24a84928b7b05541ee45bb84da0a7a241c3810669120624184808b730e0c1f8443b800a01f421d45b7836e0fd22dac04900d50dce1b981ae8b4f0acc2d341638082058a22ec49708b9126e193837488db052c1e3443f831a0fa221dc23905950e1e21d846c84170e1c1058332885f126c21744318862006a113c0ad03ba07c2112c1b303dd004621f801081ff0104141407180820582037c0ff02020aec15c806f00e2089c11283928b6707dc11f82188b6309bc16245af806601722d6c24904250ebe1a883af01e116ae28a84c906b214422d4c31f06890eb61d783ac8b4f063c1f545a586820fec1454395839a072c1ca444786420f721cac395003110ce00d8433088d168e0db819a8b430f641bb447188e2128423f459f87ea10d621a84548b3b10d4239459b860e16661de840c8b2f04fc011459586c20f9a2c9c46508a712842294485894212122c8c1b507e9163e1cc80188b1b0d8c2c5c19107d116261d5840e893f128424f4587855a0fb223ac2ad07d510e621c84748b0b058c2c1c475090611622c0c18d07d915fe21b84568afb0c04153445f85a20fd221ec43d08bd15ee1ae83e68857062c21583e88af306dc0af457784da0ab41504575868a0d0c125821284bb09742b64573877e0974011457181d60d8c1a843ad875a008a2b7c38506d515b60a180228ad7106c206456987b60674162456783ce15960f280228ac70ec420b840c8ac3079c1848412891301f41624437886e12222afc3050abb0c0c011455b864e0f722acc27d04f600220e4c1c9038e00622abc1570aab0564004455386ee0df4095855184860062222c22d003111061dd83b9004510c6222801108621102216c32d046a0dea1c9c001002210b424c843e87230e4c1c880188a9f06e41f9422f845e080a2a6c445003510d621a84a28a9707e40fb83748a9309dc13c80088a8f03ac1a8454580920a3a2a1c0850031) (ReplayFast.packedGroup 6 0x41601b814300aa041210cc5b30de6041401185590586182c12f82190c7b005c3694565802e0452082c143020a1b4a0d0c565001100de08681a1006e18f410786fb0dc518f608681a1006e0ce41f28565001209ec37b43d389120f4c161462d8046095c2b2c27d0d251316153829f0566191a1f2c23f03ee084a01bc3e5034204340f083390ab213142ae80368a6f139c31484c089eb13d41c184f687cb0c041f244c5803e173c37943e5821a156416282c30142173c122c02103d100de1ee82c5058600dc1e941a18aca091408686e300fa068413786e687a707dc00442458aca1bbc12286e307fa196c1ef863c866f1904151426789ee1aa427242458aca09bc08686e301421bfc181840b08120bdc2cb82450046028432d81d5026a07841e9826703ea07e41aa426780da08141ab8009006e0a341f283630956136419b85170a6e099c27984c509d206e431642678a6e195a122c24504cd1bfe2b286fd84de18fc161466986c619a237dc07d00111bde16486e983420f722b2c5650b6604342ac82c900fa0684373c00903f20f722b2c5b30de615942d982c904f6085a32dc02b0dd1190e29d853f0c8615022ffc53707e5159610b821b000a17fa116c015002e0742086c22d0cb60434377856489c3140c0dc84e0845b196c08686ef004604ec0a1826f045a0c941bb86e70b9e0b0c14b85788ddf02a405085b08dcf09bc00186e30dd20a32163c5370dee14ea116c22d065e1bd2116c01d021a001c00186e300fe005410a410d8cb6001c37786e7064a0cf4086802300f602a416385cf045a084a086c157027e043406246f983ce008a37bc53f07021502377c65b0ddd1bd60a1813b06ed1bbe003821704260c9419e8015047e1bbc379c0a901420b1a377c0030046165c03f813b05920f6c06246e9810a01fa32dc6ef04de1ba400f800306060b0c32d825900fe021437943378a7a13dc29c854109a20e140db83368de709bc14683df08191bbe00386e7064a0cf437782290c751bc627b850709ca14cc31484be8ddf1b9c19e83250dd2007c00380030dde01fc00a863a8dd71bac28e46ef86060b1a376c32b07b91bae16a852e8dd30d7418181570dce09bc16183dd04521a42373c007042d1b96052809f035d1a6e13d869a8dc709bc32d85cf05911b26340816e81a7034c36446e1876a104a36fc68107b9016e13c805b054d035618f835f01aa15d2362c29f0542088402c8022855f012415741bd89060e040de468b8cf2187232bc1b70d4a066e231819a8ca70b3c07f4641843e00222f5c1b903dd15b612f80a90ad9117e1ea83cf024a0532217c14b0bd5048e0da842f08ca127c22f40f981f603e4091814e825f0ca40044119877a1b12074c5d704ee0a9a05bc0b7025e0464074444f8b9a1a2c048865280f301e4162444584de16c403cc2c300f21112074c0e9089e033a307c1ed0b27164c0af45bb855a16ea1cac14b0c810a16200839507f9043e0878022839b0efc20741c18382072c0e6860e83830f6c0b781c1050a0e5c20141c187b6012c0b741bf838206fc00c460f87ae00641cb860e820f041c0d3431d84be008a18dc07900310b6e16f82db00310abe13682af051d0236024808d011e195c1ed828c84d30bbc20841c581b6193c1a2824b0389091e18d831d048e09a20b8c12b025205c236ec6790d391b6e16a85c88db30e441bb46d7811219b236ac02900b905060a080f0822b0dec1ba813d02291b4e1ba8379065e04ec08a46d184aa07ec11b46cf86c60d3a366c3bf082519b604f866c889f113c22641bb837605240f643b187621032365c05b00111b2607580f88d8f0ac414f46c5877e008a361c24104711b0605281e88d7f0b2c161808900fd1af600982ec8d7713dc1c484f28cdb00c403f4525882219b420642d389ae12bc26a817f03ae10ba103c2070a360b4c29246b98b660b2c161808904920bb2238c2ab016611c407f405f8082061402f46b78122074a2e9c37f06ea14da0f1c1e30ba51ad609a80fa8cdb029412e464d8282008a174c20707e10b96172801505d118b60c1864c8bfb07e42fe461384e2184a306c1850cd9182e12f860a8af30cac306448f865e123a1fcc1390c590cee19d8578817b02f41fc46478062191a359c3bd00451ac60bb815e8d5f055c1ee46ad84da0f72355c29507cd1aa60db866a8d4f06d424c46a5836e0fca060c0c101e11a8e33c8498866f05e406683370afe057a070c0bd01c115f613a857c8867077c20743a988660ea2026c00500991a8616783108d3f06e40b045fd841e17f2218c1470861122613e84888d3b06d41f9469b846a0b0a34cc07d03590cd61c283348d2f19e40f7469585aa16e210cc1f904311a4e03e82c88d2307e410a457983f215e2347c04905191a361c0836a80ab152c02a448f82260dea0e2c16d02d2024424741c38386071400c448f82560062219c433091d16061b185808d1709b4156828a8d13093404a80188d0f03b41a7468583c6104220cc4190d070efc0f0840e8b1b107c2c6468182a619fe0aa80088cb709bc32d85b084e709cc138800888630524218467d812a02240d54579849608521fcc11d02290e4e0dc83f88193032c0648392886b10d42bc467b876a103a02fc0b300bd19e624f84648cef0b4c1fa467585a60a0a339c465093e16fa338c11103ca)) (q (ReplayFast.packedGroup 6 0x5400983a083e3194408b41db83b6051c0f84437860a079c20843c7878e11a40f942d985b2056403e8670846b08d421b42d98776044416c832d0aab08d41be450380f21552038c50300e212ea2e2c1b300e21284256415b800a001c0ad444f871a113a0dbc3b5036e0c9c33d859b081a02a42cb8355004604ec1be86f504861b4206ac00701a90b661dd82d880ab015434d444f8256113a1f2c1eb07c90bd617a85c487330c941cc438d82561a22190c0ad062102f6190838d068202f41a145ef83661ac22f3c0410969171e124834087cb05ec0bf84ae86f703642ba40bd87ca086405e837a8b8b09d415882a10d8e107429245b185620f9a0bdc17702f612ca2c7c51d09b614842fd84ca845b107c1f440878c1a12c2042c2b307d9013e027816b02da08b4043404f805602140274569856606541f645658de214820bcc1790bf5155612683a28a8b062c2e3451f808a0022044c0890b8913ce05d8008891f001402e448d85861b5c165448583ae18a20cdc1b50d3a075c0cd43998732035c1a3424589fa135c0b184b280bf14cc290850709ca017c25f41d1803e0912043c127010e006208fc553023e0742222c09b014a01a2217c56507e20fd435d8389036a141a1a4c6fd069101fe0f3800904fa01fa1cec24105950d262d8865b0c490486119812085bb140c34e84f285b7043424686eb06920e1434e84fd0db6140216cc1e5043600220dbc3010819015e02b8008824304840db417182e20b6a16bc157035908fe0ac83dc84370cbc0ab839c80ff056403f41b785b6111208ec6550805038608e80e0834b033419a4145836a10ba099c26f0a8904b60db81988207145c099850a81c7056434c407f80fa122432881a905960b6c03f809504820bb203fc2d705b101e600b86bc806f01e4124835d0602086c16e836306c20b3401b820506ae038c37084110826107c1d282c700fe134c2a0853b0a12052c24240e380f2092410d826f06ba1a441ee863f06020b2c10a800705ba0b6c2c7836306c20b341028357091e040c071819d034a0b1c334812d074a051411f83f1090a14ea11fc4a3090e08fa21bc27b004601ec165421b86ba086a1e9c11f06f50c6e265851f0a3a13f40de84da859310dc25282c187e2145a11fc3330a2106862f384a280f301e413d81f706020b0a099c2d50a1d040e08183dd033a038c096813702660d52061c4db019a132a051c4e30a3e1414298805f097901e613a80a3018601e41e985690dd9043e20a83fc80f3028c061827500f2188c164819d0dda043a08ac41b0765041e1c28512818701e413a80a3006e030c1e9823f02ae041a087c6230341030e31181a102ae069c06183dc80f309d405181150582122416182c500f215a403d812704660024197810e858300dc05182c1034218fc01b80a3058209d42aa8446822b028c01b85ef022a00dc05185ef063600222d9c1a506f5123e1bd81a507b90b0624782c10b6517be0ab85ee8b67055c2d9431b860a056403e86710c5908fe16182c5047e0c6a077c0ef004517ce0dc85f28b67044c0d7456d82a20f721a4c50f05aa147a051c03706ba18fc10a8217002a0924137856d01460f74146834907be103a2d6c4a30a7a145a2b6c3db059218cc2e2455d883a199a29ec3f50ada13542df84e889eb0fd41f88563070613dc2c88506806300c4004448d89f213c416a84ec821f043c1bb864d0919102e0dc84e8867b075c2834339804615e4004431d83ae13f210cc375027a0dea062c0d1018907e635284de805300a400441a3865e043c1bb40a385860b24051865a821b15941fa85c90ac5041616984de806f041401b81a304f604340fc81f704f613d42054037806e0924082821906720cf431d826f0579038e0a880e2834707e40fb827b06f61bd42a581a3059602a418e4485866610dc24284a509220f1c2a085c90a7913d60f2855c88171ba416542df82160dea086c0a902190af62ab83dc81c7055c07141098152008a082c2df020a0ce401b8109057a102c1ba405584f60152143c3dd0c1219fa084c2df020a0ce437a803704ea0f7402a85ad050e0b6c15080a5006604240044055800a08d402a42d985b2006216fc30105bd12562d984f507e10b7e01b82df000a09ec24a45b38b6e13942dc84e285bf00dc2d982df020a09bc19c810d07ba171416585cf04b20084206860b883e07a22d9c5ad006d1236062800882130424011832f091915b60db81b509ad00e601c80088acb13cc2c88502820b0c04082407f858e0fc403f84a308ca121c19984f30a0614e435384cc820b041413780370432001424ac1f700a9086601b8249042901fe163807e80ab0154165410d803e02842e782ca820b00dc124821a80ff121424f83f10c85015604480a100fd00de086803700aa125419c86f5020a083c37781150c5a0022082c21900aa00dc1f28104892b015410c80370c7e041210cc055006e043434d811589120022082c56d06ea0de41eb81a30591015602a8105041e0434377803706721bd410c86f5022a0022082c03700aa0ce437a810d020a02a410cc60b0045041601b80550672043434d8104822b09f424a8022820b0f942b2821280ab0414086803704321bbc37e8115000a008c12f8054822b043401b82190dde09bc31f82c900fe005400986910229015602a863d0429) (ReplayFast.packedGroup 6 0x129c2408311016613ea137c233031e12d2133c01305d5097e166823504be145c28780210035097e2118284846b0d8411a42258cea145a09dc41b063e0d8409d80d9000e11f42ba413b84be087c18f83610276089418f83af0275097e18f8259801209e42de4255836a0fda11ac4290b6108961b383cd0c9d07f60d981fc84271aa4205866a8417194435b81a884130a341478249042a00140fa861300ba081e053829e83db10540f641e184da0a8c14f80a703c107f6313822483db0d8c23e41e18daa0174146800505c208520cdc2070a5a14d41678522829b0aac287413586c60fa2098c3d907b6080a046c24d05cd012e025818f056e023403540c9829a04c409a81a6815706e40a5867303d9028627786a509b9021e20284070155008617a802080f70514264407986be193a03ac383041603241994055877e1032019c31f0dbd00860198301004201ec0f080750dc20ed419381d500aa103420f807906ba0e3c32c86c104ea18c436f82c50542084c06382cd05660d041bf80870a1213a426b817b0869021e050819b010e1a740e7c3e502ad021e278808709a9066e2768623086a136a050c5230a6a14dc27c4079860200cc03a83b5081a107c19386e103d2078403d80210cb21b0413a82c5054201e41ef834e8113163c276407980f2140c1fc837680eb0c0401981e903c201ec050835d063e056413a83dd05860b2c03a8088826f148c27685210996038e0da86a70cf20fda03ac03303c202841ae8159063e0c0416182cb00f2131403a85c7003102860198301041209d411a83ab03c20e94050841101c6007c03d84eb09f6066c0eb806d0c12073c16581fd0afa0a7c111805300b20f7c09b835108b6039c0b9817f096908fe1b1843e8337066c27d423983ae05dc0b9419b858e066c28b4235803e097c13e420984120084180859900450826019807b0042182c01083010d66104a0f0c301082a172c20883b501420c0420a85990042008a09dc31f06b60d32099c31d0265028613a80a50142073c2be41338a3613f426d85f9096d04be05984b480430c04019807b0d9a0efc09d856b0b96103413a8021064e07fc37a837d06ba0f7c281824307460a8416280130cd900861808275006600741df807b0d9a04fc104840d0b9607840ea8021025e1824150806d0cb60f7c15983e304ba00341ec831f065604cc2558517046a0b6c24e84a9087a0e1c27585a305a508d627885350a621404297838503350826002832906aa09ec0fd86be840306d435140df864e0d8c06f40c984120d64064833482cb10040b283fc83ff007401086e1064e09720e7c1cf059507e61c484e4805b00b400441cf84aa07ec30441a3863e0f720bcc3830d51035e19280d7068505c61cb80190806049c1a14165873e073a0acc31f04b2173c1a08469068904de163849f088604dc2ff85630ade0b7209bc5410a7e1a3429d411789f6126426440cd83f213c2047c31f041e080411f408b894215fc2414033822e09bc17a8301055a15dc2dd8221043e149420a841b011e04bc19383b50ab61b843408033001207542f2859704ba068c045805d0d9e0d741f0834906fe003c03582cd007605642a08509026e03320acc1590a0e04dc133415982b213a431084c702f2135a0acc13702e104be24682390c120054336408f860216ec10f822104de18f40ff826f0ab618b416c8159011e00242af8234808b059402283dd0dda04ba17bc0450c8909f620980a10c120b2c0fd860484bf007420980a10c120b2c003832903f619a2119c41b0c2d07a61d5856a82e313640dc8170819b1424269853b09f2139c0a580cd0366183a0e8c183095904860dc85fa811f09bc18183b904660484165832d0df5022e05a808b011e0a320b8c639072503ee011864d01f504ce0e881e90b2e1ad201bc2b704de1a3c024818f02e20adc0c78133006e0fb20abc4a3095211541c38157020908be1dc8566845318fc1bc863f06760df20abc1b902bd04f60a580b3078d045e20f81170606166208bc41f0d06008c071c41f060a1a1206fc3b70d0d01fe2ba846101be005c109407d884a0f9a03dc07d060a079c21b865d0dc2157420a815700f6079c182801d003e01fc09e827b02a20b1408b80790c1901f6180825f071601f417b80e302af0cac0ab85ec81c70d7412f807d0c8a097c03e838b00460ef42ac8009045e172c35c407d8716000c13e807d0912008c16583bd046608a42e580e28717079436642f785ee008c19583bd04420d3217bc6450012087412e86cd004508761de821d0699097e2ae82f7083a16642b341f184b6097c1a6413d83e206ba09cc139027a0d3a0ffc1ff00110bb6085838b06ed07fe03e839d0911045e2fb81ff002a125a071c07905da045c04a80e2873b0e7421d425d8bce165c12e834e845f0874117463d82ae1bb231dc36301da0d4231ac3810a25179e1a8864d0699096612c8255069913ce27983508aa3179c141412b88d204aa1a2c1290aa20d02094c34502520d022fdc1770bf518ce00a80130745131612683a084030c9435741fd840207f413a84c5059518b60ab86348557142c15584b48c4b063c042462389fa05fc25b460d822e06aa304c2cb0d860b1218dc31b0a4104de0bb817d098503ee09b80fa847f08fc004412b8256074a2fdc63907e901fe182807e88d3))) (q (q (ReplayFast.packedGroup 6 0x9b415e409d8b56015a04dc3270579024604881aa803f0744158841d07560efc1de809d053a008c00f809a83a310740e841d987121a720e8c2f90819060634585f2825b143426c850b0b0612d204ec41d0be9010625c80410a31019e09685b680af144426484fb0302136201ac057013900be01a802f00cd0706124869083431a5c1fa411b8836046c1298108820f0eb42ed409f87ae151c2a44031820e1442002c421075610ca001c005013e000a002c031013e00120ccc0c90b81061e080813483070c8c28f41818342153a06cc1c101b209ca096c4630259029e053844082f71054207416584e60f72038c1eb00e102ae0c180aa82bf05dc0fe408184ee057a03bc3b5093500461388010801301dc004404380860022017c02f001100ae0158008806b00d40044005800a0202001c0030101058e1678320820b19e4082415f8bae0a7a0aec5350a1202cc260415788da13ea0aac4d9086a13aa09bc13709f9054e0eb8122829f180c2598181098d05262a0853309ee12fc283833d024614aa08bc11709d5051e291851909da12dc27e81230a3505062ab8446826b003c01bc26d0b4e063c159868f006e0c642da41338b3e057a08cc007043e0502024c0490cbd040615b81950cdd03f60a98154813b0a8404e806481ef087c30240e5818e15d206dc5490ae20a54337409b8136091a062c0c50966074425740c5818a061c0c284c6818b135c0c484c2811317e430e84ac80fb0c1c1d84073829a154202ec5090982139c29a8523090a13e202ac0550286192403e805d083a106c20a806f04da09d413c827707ae065c039835d0c6e15d414a84f280fb09e413b829b0612101419c40738a2e16ac0cd84130dc20e9426482c707e213ec252849308da145202ec055028610741368275082a0b940cd841b0c9209ac037800d04ee15241ed83d706c603542b880eb018a085c14a829b0d9e19bc36686e10ae605d40a7823b073603dc12780c701ca006402e8073035d017627d851702ae13d202ac54907ae0154203805d01d61b3a02ec055080e01f420e827504da10540cd8409083601bc13c81970c6e145c044856703ce088402e82a48113143429e84a308e6115428784d9004a0aac16e80890b060b6203ec3d707be0a541a6405580de01f40cb83eb052601bc03e819707d60ac40db840d03d20e94287807d04da065c1f4835d00aa0c6a05ec165040e0b2a03ec54906c61aac2b8406f883e03f202dc653096900961f2817b09ad0006000801d882a0732000c31f05860d942b484170002186c31d85710a92003403c85d70b86002402d811880030d9403e850f082e07b41b2807d0ad20c7c10f8575018e036c09a82210b82003400e8175026602f406a8009004a0004122806f02c61362037c4af0bde12c2000c133000212cc26b825f02b9000627582ab082e04cc2b98415061210440ea802109b2114c23281b303b2116421c8451087a11542fc85650c1e07bc0cc84b9097a051c0a480b102020b3c03782f1000104ce27e84db09da06cc2c98132826b07b418f8365043e15d4079841502690b7627784ed0962194c26a415582aa190409242d9897612b425984a1095d078615681e081f312d407c850c85970ffc2f082ca83c30a7c15181e1014e1b5414740a9881e02a420641e3831a05aa09dc41f0865049609d834c811b100404683fe81fb050c2cd81e280f30c7c0c680db00f203f409282d885b7086c2a442d981b6198a16bc007064a0dea169c1d709d50b2e1fe861f07fd0a7617e829c858b0c7c2a4827706f50b0e213858a855f0d8c2b4429d85fe008a142c08f08c109f62a481a284f70b44287424387ae09dc13a823786ee0df412182368213103420783b3021107c611081f10b75050e2cd8142839b166c2b38143882207342ea411b881a10440a181e70d6503fe28780fb81fe12d207cc65309b1034608982d6803b03e400e80fa818b034408d80c4846b0a8c11a829e80d70c7c0d1860100d60f6c0a98336819b02a42e840a1858e125405082d1019903c605d80f082bb008427f40c386ca08b203ec2b100f901c60ae81b302be01c42e280c280e301c428e424b84960a2a0b4c28b051a092c2a140e181c205a2137c3890be109a631a85108237046c07b425f859e16120dec28f04921732081c4fb09b209fc18584b50042105428685170206194c2ce85be80ab136427d81bd056612d4010850d059e194c238847708e60e1c25185bf0a2e105c02a851504d213240ea8394837b15ec28881bd0b2a145211ac29d014e179a0dec4fb09b208d40db8513037a022c27583a503cb103c2b081e50b36008a11ac4d9099201561b180210a1a0b3c09a85690b3605d425a8041016611c40fe82ef04d213ac02a86f8840f0e7c046406b82a616bc3208206806f0ab40c7804b009200dc033806b084e19920d6c6dd0c21050618f861b027705041a8410d871a0254196824903ee0f4c00c40838162020c0f9403784da0adc0258037055e1a3c12482ea8193186c10f831f06ba18c405d80f300fd01b611a850f00da0bbc0f4406d84de097c09d83610856008420d827b00da149c0db85c90a5101b61b0842b0276097c119826f04f6177c15483ab083606342f8837f07a20f3c130830f08fe11e41fa81b105720aec111806d093604340a881ad0236032213dc5df0552) (ReplayFast.packedGroup 6 0xe0018569000603bc20d85150812101c20f850f05aa00bc00d8077069e0c7c2d580c90bd204a203bc0ef083609fc2038409000600bc20f813f01e218c431280698b5600c402b402f864e07fc1a6834f0bb2030437680bf0442090a001c0ef083614542048407083e0084286850f05aa0fbc1ae836307c20f7c27d800f088a047c19380bb09520e1c00184eb036a045a001c0210716008c0178633016a01a4052854900060274068402f864e01dc1bb8231022600bc15e40bb85aa19dc1f8842f020e06c41bf8151017504a607383890a21047e1b1835d003603242f4835706ba047a077c0ef06c20acc2ef40ef8c2a19840e6851509d60acc0db85a70af600c400d85ab01dd047e01880e6820f17c41fa85bf03f21382082c27f03ae03fc25a862909b20d7408c831f05ae096207fc4b502fe075c09185170c52136407dc415047d01f620d836107561654079856b00fa0c2414b810681e7106c2c440ef81de130c0a284d681df017424880e681d718f418f835d0509039e0ab84c8811b0ffc1cf808c813b0cbc04e40e18262155a061c191018501ae00b8266806f00dc13682ad00d5037e23e81ed0b0e109c0cb406384d60e6c127406180c6018414740c980620fc205dc0e106ed02ce1be8257046d02be16d856c81530ca419586ca814f000c151409d8aa6044c08f4073833603fa020c363064e0ed406f858d069e03ac19383b5069a007c010809d01ee15242eb862b0dc201042b081d50bca0acc143819b004a13642d6814708e601ca052c5d70d89020e06e82910422083c32a86c880ff0a7c05382a280bb0084286801f04f6127c2db405b84c60bc41874055868204a41d0403d85e6058a019c1270c9500a61078140803700f400d8029003e006c0198193007a062c0ba83a50042053404e813b0a2e04b42754033807a08b400d4029883e11f200dc03d074a027428b803d074a03dc00d8029006618dc158816f09d6161c010819b063e0d3c31880bb018e0214006851509ea13ec02d807f0d02015202dc079039d01562548387063e073c0da81c5022d00ce01e801b0b0e0fa41f682b1004210540cd82c7059200f400d8587006602141f483ed0562008420a82c70a2a015426c82a90a1e144c0cd850b01420f6427d851705060fc401d84a902d605b41c381b1018e12d4288817f01660cd41e181f28067006c01e803307d901560cd82c7015d01061a682210542104c052825c806700f41d282b30562006c014858701ee0fa40198021082a0f74163819b0aae0284012805d09b2143c109850b00b60102019c01b007a0e9407b86df00530f5c1a6829507d9006e28a803d074a144c1d380830152008400f802900660f5c2a4834f01d602ec02a8631003500ce014803d074a00cc073831f01920d3a073c033003e02a401080290336020c16384d9015f028428780fb0a15028623984a3058100ce01e83a5014203dc01940a1831a007c01080a90a2a144c1d3801b8a1e16ac00d40298152007c010808302ea00f41d280f708fa02bc1ec831f0656032c01d802b0052147c2bb8409041613ac07380a102ba057c27340a1858e1aa408280a081cf05e428440cb84da0ab42e681c1051d02be01e8083074a03dc1a780af0aee175c35680ed0d02065a057c26d007a0e9407b82bd09d60d3c07380a9003e020c28a817500a602bc01480eb096a13ec264814b03ae05cc22e84670c220e5429a40af855a09b401e83a501ee0af4275834f0152007c01085130a2a173414782cd04920bac10a8469068603cc27d8517070606d412a84a9070e045a054c03d074a027604584150b9605ec054859b0bb9020e01e82b3011613ec28b801f0a1e144c28a818f032a020c27582d30992060426c40838042063c041850c811710541f34083874a00f42b0808b010602bc18f82c7096a0abc04e40af807a0e9407b82bc81170f5c2a4834d069e0884077408389b2145416880af0b72128c25384a908e612041c386530106022c27e4083830a020a057c4e30a0a16fc0c284a7095212041c380828117136401e858702ea14542dc84a7095212041c384fb01070e940dc80b30bd607cc0ea83c508260bbc189407582a2060c0d1404b831608b201fc1a509a100f601e83a502f607542e582ef082a007c010836306ba07942eb84eb0832145428685130a1e132428884fb011613642d3803f096a15e405983950a9211ac0f08481029a1a84285403f843e0a6c1a586de807b0084289851706c61324025801f06ba0d5c28a850d0a1e144413784a3090e11cc24184d90a8a0aa404184b5007a0ab4285403d8cea00f401f80748107107c2d3404b803e144c1ae82c706c60d5c28a804b00ae145a025c35d06c60d5c1d3850f003713241638517003613ec0a5804b096a0624286851104de128c25284a9090e124c1c3833507960e5405780cb03ba0992025c14b001e063c02482e90946129424e84a9090e11cc249846f070e142c2868511066a031c065804b044a00ec0b6815102fa06b4275404b82960f2c18682bb02fa089c04182648093063c15b804b0091079e15882770d8e0a8c17d848e82330d7408c41cb86ba18620bcc5050a0e05e426b418386ba09b4162416f8aae068a06ec5e303960b8c2f1839701ba060c0b783d90d02083c1a341838bc60374171839705120d1c1cc818283a3)) (q (ReplayFast.packedGroup 6 0x1434168800d0092145428e8389026d0036010801706c61434005800c802f145c0018009000a13ac3128017031a161c27e84b7063a188c01081230a19005e312800b00421434006c4fb0a2e0024168814f003e00142758149001a08042c840158a2e000c00f800509d60c740a3401386ba0c7c06c80dd07ba00b43408167041e16a2005c06d0a2d002600f850e800b00141bf8009063e00640e5820f03a10026005800506fe00240188517082a0ffa005c009000a002c018851706fe00640e482e1021d002e002837f0016006418f835d03960d0c1088033024e06fc0e4803d0b99001600280190016005413680ea800b004c00280168027004c010850c8027002400d801f0016005400e80130a2e00e425184a5090e124c2d580e70a26139401f85388017005400c81350016054401b86ad05ee00aa00ac019002a0ab42c040158b1a006413680290a2e040401280090042143400f80170c7a005401880390946115426c802b007600bc34f8500805f0b44023402b855a09b41044015863e00a41b18019020200240b7808f043a072c02a8567049a04ac00a402983da00662858003003a145a00bc361075607a420d81150212046c22f823307aa096c07a83528027077c20f81428013004c0048022802710540f2822f005e1042004c029009609b43168013002e0064004804e803309b41568093065a07dc0fa82190101005e009826d0c5a00a402580170032010c015804d009f155c1b982bc809b005c00c8607041a08ac02b402b8056181c196822b0b65005e009826d0c5a0ab4025810b002e0a2c2e6805107b2155c0fb82de802f012c13682ad002601340e3810b002e013c32883d90aae0b7c216810d03f60bac151829f03ce018418b83ea809f012c13682ad002601340ce86070135013608581a703560f642ab82df085a07ec053401384da18b4156802900960db4029837106de113c0b282bd0356004c00c8391009a013c02bc21f01c1013e156826d03ea007c14f82bf00d50136156826d051607d403f4013802619f40b440298096086c13980290216044402683d90aae0ab402780530032024c0fa808080a70934125404f86ea152c115809300310136025821b009d00a6025821b005201341ec85550aad013630386fb035d00a6025821b00520134028c607005606ba026c0510052012c10d827307b205442ab837d03ee0a2c15b804d0a9a0242028c029009619f402980510722007c1754051843616841bb81c3039206fc1ec832d0056082a014c02900a2014e126824106f1014602580290cfa0142014c04b043609cc148802904510146025821b04e6006419382bd0db20bb42fe8291051e0ad4175404f864e0592025c04b04da18b2025c04b0c0e0cb40cf85e508820df41188566809709cc04d4047824213ea021c2ad037900f604a81d2807317c41f984df03721402011c0230a2d00b6148808304220cfc08e401584e600541088291009a153401681a880230044146828b0086011c108832502e100be1dd85d68047142c001c01f000500362568153098d000e001802107de09fc172850f05aa00bc1b1804100a200c4155800d0046088410f82170476163403e80a1007a018c141818d0b02034c340803b01b60a640f180390386013a011c02f0082014401880030042143c011803d85aa0fbc05080f8804700f41df83bd004600bc1b1809f0bae0a9c054800300421434287804b09f615b407f84ea807b00bc1b1809f0006143c13f82ab0082014401880210a1a0fbc17282d50b1a03dc1a6835300fa085c1ec80ed00360e6c05085d709f6032428a828300e6104c15384a5094e00ec26c80cd0b2e1b04249848b0902078c1288513007a070c1b5823d0446093c1308315079202c42184051805e030c18f804106c6000c28782d504fe0fbc155800d00fa035403c81590a9201440b780f7043e080c1df820501d20a04029847708e6112c251805f0d2a028a028c0210a1a01a4287402f80de143c03e802f003601d402b402f80ca000c03e80590042143428783b5005e0f841ae851506d2053c13f82ab05aa16ac27d80bb094a129c254849309020e1c094805b007a0ea409781da805f0ed403e805900a20d3414b802f0dc101d600180650042143428784fb0206041403a84ea80cb000c03e80210a1a143c0db81cd003613ac032805680a3014410f8221000601f402c802107da065c07e8077076a08dc2ad834f017e152203bc00300fa0fb40cb80210a1a143c00d805700ea01a62758065820a13ea02bc2d500ad014603e805900a20f9a02cc50f05aa0c9c18f801b00af00c42d580c9094a145424980e680a3000c1f6819707de01f40a7802104fe0d341a8812501fa0e941da83bd080a193405f82d7054a1b9401885ab09f613ac03d81488007000c02880f30a29014628783c10006008428682d500ee107c028835706ba0d8c1f0811f09f60ed419386e101760bbc24e846f0572088c26485d301c6015c05784ea80a3000c0108051076a0c9c37080f70bae04e405940518ad20f0403b841f04fe0144312808500d20c7c0cc405180ee107c1de83bf080a008c0288099012e0f04287800305aa09fc1598625014a021415283d707b605d402c862f00d10166063847b035e0552028c3bf077a008c007807704fe0acc312805900ca014404340778286) (q (ReplayFast.packedGroup 4 0x115403886b106ba0c7c08c80e48003001c010804100020abc00640018042001c009800b003e0014000800f882a02f2003c4fb002a001c198826d055a002c00f857b06ba0c7c0f88235043e008428680170a2e07b406f85a50022003c14485e305c60fec06b8034802f001427581770366075c009800900ba0b440a981a108b61194090813300ce14540568499037602e405b80cf047211342248026800f0054002801309d606cc0bb801d002e00942d584cd0036058401d80068037004c00284eb08ae115424984a303b2145c20a81b70036133c1c080e6800f09b4156800b000a032c021828f042a001c0ad8164804b00240f6851700421434168812100760404015401d8026145400284eb03ae187423384550942144200cc00509d6075c009800b0012000c168852109b602ac26540178026145200ac00b09b1004e00983610bbe008420b82b30019004e1b0841b08f9003628b80150006188a005c00b001a105c00b801a801b002c006800106ba0c7c07e801305ae09f2006c00b082e1454005800d082a169a006c00d0016105c004801f0032008400e85ab082a02340a781b109f612d426482690279007607d800a8033002c00bc415036d00360058415030e09b423a80450055002e00b8363001e0d7400585170006002400f80050042) (ReplayFast.packedGroup 2 0x6f000e000400482b300421434002835d0116000a002c001000e00842868005036e1054001c5170006006427e40058042001c009800b003e001400780228013002c00084d9018a001c00280130012007c27584fb03ae06cc2b2808908ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825355 : (runProg 5 (evenMask 217) (s1825355,get4 s1825355 0) p1825355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h36 h58 h59 h60 h61 h64 h91 h100 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u27 := (R (R (R Z4065 u36 36) u91 91) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u63 := (R u59 (R u57 (R u27 Z3012 27) 57) 59)
  have u51 := (R u59 (R u57 (R u27 Z3014 27) 57) 59)
  have u43 := (R u59 (R u57 (R u27 Z3015 27) 57) 59)
  have u107 := (R (R (R Z4103 u36 36) u43 43) u100 100)
  have u115 := (R (R (R Z4107 u36 36) u51 51) u100 100)
  have u127 := (R (R (R Z4112 u36 36) u63 63) u100 100)
  have good : Claims4 f s1825355 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u65 Z1685 65),(R (R Z3207 u122 122) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z628 u69 69),(R (R Z2138 u41 41) u58 58),Z3762,(R Z628 u69 69)⟩,⟨Z1022,(R u127 (R u107 Z2420 107) 127),Z4094,Z1022⟩,⟨(R u27 Z1383 27),Z2754,(R u27 Z1383 27),(R u27 Z1383 27)⟩⟩,⟨⟨(R u71 Z313 71),(R u115 (R u107 Z1789 107) 115),(R u127 Z3299 127),(R u71 Z313 71)⟩,⟨(R u71 Z726 71),(R (R u107 Z2219 107) u123 123),Z3875,(R u71 Z726 71)⟩,⟨(R u70 Z1093 70),(R u121 Z2519 121),Z4119,(R u70 Z1093 70)⟩,⟨Z1466,Z2803,Z1466,Z1466⟩⟩,⟨⟨Z437,(R u70 Z1940 70),Z3373,Z437⟩,⟨(R u65 Z832 65),Z2317,Z4030,(R u65 Z832 65)⟩,⟨(R u71 Z1155 71),(R Z2588 u122 122),Z4163,(R u71 Z1155 71)⟩,⟨Z1510,Z2859,Z1510,Z1510⟩⟩,⟨⟨Z556,Z2011,Z3593,Z556⟩,⟨(R Z894 u66 66),Z2372,Z4056,(R Z894 u66 66)⟩,⟨(R (R Z1292 u25 25) u58 58),(R u124 (R u115 Z2678 115) 124),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,⟨(R u127 Z1569 127),(R u124 Z3096 124),(R u127 Z1569 127),(R u127 Z1569 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1701,(R u127 Z3247 127),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z668 70),Z2161,Z3780,(R u70 Z668 70)⟩,⟨Z1037,(R u127 (R u107 Z2427 107) 127),Z4100,Z1037⟩,⟨Z1392,Z2764,Z1392,Z1392⟩⟩,⟨⟨(R u65 Z396 65),Z1880,(R u124 Z3307 124),(R u65 Z396 65)⟩,⟨(R u71 Z732 71),Z2223,Z3879,(R u71 Z732 71)⟩,⟨(R u70 Z1102 70),(R u121 (R u115 Z2528 115) 121),Z4135,(R u70 Z1102 70)⟩,⟨(R Z1477 u125 125),(R (R Z2832 u51 51) u63 63),(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨Z463,(R u70 Z1949 70),Z3422,Z463⟩,⟨Z849,(R Z2327 u125 125),(R (R Z4036 u36 36) u100 100),Z849⟩,⟨Z1178,(R u115 Z2621 115),Z1178,Z1178⟩,⟨Z1517,(R Z2883 u64 64),Z1517,Z1517⟩⟩,⟨⟨Z578,(R (R Z2060 u72 72) u100 100),Z3617,Z578⟩,⟨(R (R Z921 u3 3) u51 51),Z2378,Z4077,(R (R Z921 u3 3) u51 51)⟩,⟨(R Z1317 u122 122),Z2700,(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨(R Z1581 u91 91),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z1581 u91 91),(R Z1581 u91 91)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1736,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z676 70),(R Z2168 u122 122),Z3827,(R u70 Z676 70)⟩,⟨Z1045,(R Z2458 u64 64),(R (R Z4106 u36 36) u100 100),Z1045⟩,⟨(R u124 Z1419 124),Z2787,(R u124 Z1419 124),(R u124 Z1419 124)⟩⟩,⟨⟨(R u65 Z405 65),Z1890,Z3320,(R u65 Z405 65)⟩,⟨Z755,(R u124 (R u107 Z2255 107) 124),Z4018,Z755⟩,⟨(R u71 Z1139 71),Z2541,Z4142,(R u71 Z1139 71)⟩,⟨Z1481,(R u127 Z2840 127),Z1481,Z1481⟩⟩,⟨⟨(R Z472 u66 66),Z1958,Z3563,(R Z472 u66 66)⟩,⟨Z872,Z2332,Z4044,Z872⟩,⟨(R u121 Z1249 121),(R (R u115 Z2644 115) u123 123),(R u121 Z1249 121),(R u121 Z1249 121)⟩,⟨Z1531,Z2907,Z1531,Z1531⟩⟩,⟨⟨Z599,(R u121 Z2098 121),Z3708,Z599⟩,⟨(R (R Z945 u67 67) u91 91),Z2384,Z4082,(R (R Z945 u67 67) u91 91)⟩,⟨(R Z1321 u122 122),Z2730,(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨(R Z1612 u64 64),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z1612 u64 64),(R Z1612 u64 64)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1744 u66 66),(R u127 Z3294 127),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z717 71),(R u107 Z2205 107),Z3866,(R u71 Z717 71)⟩,⟨(R u6 Z1063 6),Z2477,Z4114,(R u6 Z1063 6)⟩,⟨(R (R Z1450 u25 25) u61 61),Z2797,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨Z417,(R Z1901 u69 69),Z3337,Z417⟩,⟨(R u1 Z798 1),(R (R Z2297 u41 41) u61 61),Z4023,(R u1 Z798 1)⟩,⟨(R u71 Z1148 71),Z2570,Z4149,(R u71 Z1148 71)⟩,⟨Z1494,(R u127 Z2846 127),Z1494,Z1494⟩⟩,⟨⟨(R u107 Z507 107),(R u71 Z2000 71),Z3569,(R u107 Z507 107)⟩,⟨Z880,Z2359,(R (R Z4051 u36 36) u100 100),Z880⟩,⟨(R u121 Z1261 121),Z2660,(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨Z1537,(R u121 Z2943 121),Z1537,Z1537⟩⟩,⟨⟨Z616,(R u121 (R u107 Z2106 107) 121),Z3733,Z616⟩,⟨Z1001,(R u127 (R u107 Z2414 107) 127),Z4088,Z1001⟩,⟨(R u27 Z1377 27),(R Z2750 u125 125),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u65 Z1676 65),(R (R Z3184 u58 58) u64 64),(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1687,(R (R Z3209 u122 122) u125 125),(R u65 Z31 65)⟩,⟨(R u6 Z641 6),(R (R Z2140 u41 41) u58 58),Z3763,(R u6 Z641 6)⟩,⟨Z1032,(R u127 Z2422 127),Z4095,Z1032⟩,⟨Z1386,Z2755,Z1386,Z1386⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1852,(R u124 Z3301 124),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z727 71),(R (R u107 Z2220 107) u123 123),Z3876,(R u71 Z727 71)⟩,⟨(R u70 Z1095 70),(R u121 Z2522 121),Z4121,(R u70 Z1095 70)⟩,⟨Z1468,Z2805,Z1468,Z1468⟩⟩,⟨⟨Z451,(R u70 Z1941 70),Z3382,Z451⟩,⟨(R u65 Z837 65),(R Z2323 u125 125),Z4032,(R u65 Z837 65)⟩,⟨(R u71 Z1156 71),(R Z2589 u122 122),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1512,Z2866,Z1512,Z1512⟩⟩,⟨⟨Z563,Z2019,Z3596,Z563⟩,⟨(R Z895 u66 66),Z2374,Z4058,(R Z895 u66 66)⟩,⟨(R (R Z1293 u25 25) u58 58),(R u124 (R u115 Z2682 115) 124),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,⟨(R u127 Z1570 127),(R u124 Z3097 124),(R u127 Z1570 127),(R u127 Z1570 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1710,(R u127 Z3257 127),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z670 70),(R Z2164 u122 122),Z3803,(R u70 Z670 70)⟩,⟨Z1039,Z2435,(R (R Z4102 u36 36) u100 100),Z1039⟩,⟨(R u124 Z1414 124),Z2783,(R u124 Z1414 124),(R u124 Z1414 124)⟩⟩,⟨⟨(R u65 Z399 65),Z1884,(R u124 Z3308 124),(R u65 Z399 65)⟩,⟨Z735,Z2236,Z3881,Z735⟩,⟨(R u70 Z1103 70),(R u121 (R u115 Z2529 115) 121),Z4136,(R u70 Z1103 70)⟩,⟨(R Z1478 u125 125),(R u127 (R u115 Z2837 115) 127),(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨Z466,(R u70 Z1950 70),Z3439,Z466⟩,⟨Z858,(R Z2328 u125 125),Z4037,Z858⟩,⟨Z1181,(R u115 Z2623 115),Z1181,Z1181⟩,⟨Z1525,(R Z2885 u64 64),Z1525,Z1525⟩⟩,⟨⟨Z579,(R (R Z2062 u72 72) u100 100),Z3618,Z579⟩,⟨(R u115 Z928 115),Z2379,(R (R Z4078 u36 36) u100 100),(R u115 Z928 115)⟩,⟨(R Z1318 u122 122),(R (R Z2721 u49 49) u61 61),(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨Z1587,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z1587,Z1587⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z1741 u66 66) u100 100),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u70 Z277 70)⟩,⟨(R u70 Z677 70),(R u107 Z2197 107),Z3829,(R u70 Z677 70)⟩,⟨Z1048,(R Z2459 u64 64),(R (R Z4108 u36 36) u100 100),Z1048⟩,⟨(R u124 Z1420 124),Z2788,(R u124 Z1420 124),(R u124 Z1420 124)⟩⟩,⟨⟨(R u65 Z408 65),Z1892,Z3328,(R u65 Z408 65)⟩,⟨Z758,(R u124 (R u107 Z2259 107) 124),Z4019,Z758⟩,⟨(R u71 Z1142 71),(R (R Z2562 u49 49) u58 58),Z4143,(R u71 Z1142 71)⟩,⟨Z1482,(R u127 Z2841 127),Z1482,Z1482⟩⟩,⟨⟨Z474,(R u71 Z1993 71),Z3564,Z474⟩,⟨Z873,Z2335,Z4046,Z873⟩,⟨(R u121 Z1251 121),(R (R u115 Z2645 115) u123 123),(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨Z1533,Z2909,Z1533,Z1533⟩⟩,⟨⟨Z609,(R u121 Z2100 121),Z3710,Z609⟩,⟨Z979,Z2386,Z4083,Z979⟩,⟨(R u27 (R Z1343 u25 25) 27),Z2739,(R u27 (R Z1343 u25 25) 27),(R u27 (R Z1343 u25 25) 27)⟩,⟨(R Z1613 u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z1613 u64 64),(R Z1613 u64 64)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1745 u66 66) u100 100),(R u127 (R u124 Z3295 124) 127),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z720 71),(R u107 Z2207 107),Z3868,(R u71 Z720 71)⟩,⟨(R u70 Z1086 70),Z2484,Z4115,(R u70 Z1086 70)⟩,⟨(R (R Z1451 u25 25) u61 61),Z2800,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨Z421,(R Z1904 u69 69),Z3339,Z421⟩,⟨(R u65 Z821 65),(R (R Z2299 u41 41) u61 61),Z4025,(R u65 Z821 65)⟩,⟨(R u71 Z1150 71),Z2573,Z4151,(R u71 Z1150 71)⟩,⟨Z1496,(R u127 Z2847 127),Z1496,Z1496⟩⟩,⟨⟨(R u107 Z513 107),(R u71 Z2002 71),Z3574,(R u107 Z513 107)⟩,⟨Z886,Z2360,Z4052,Z886⟩,⟨(R Z1263 u91 91),(R u115 Z2674 115),(R Z1263 u91 91),(R Z1263 u91 91)⟩,⟨(R u27 Z1539 27),(R u121 Z2944 121),(R u27 Z1539 27),(R u27 Z1539 27)⟩⟩,⟨⟨Z622,(R u121 Z2107 121),Z3735,Z622⟩,⟨Z1002,(R u107 Z2415 107),(R (R Z4090 u36 36) u100 100),Z1002⟩,⟨(R u27 Z1378 27),(R Z2751 u125 125),(R u27 Z1378 27),(R u27 Z1378 27)⟩,⟨(R u65 Z1679 65),Z3198,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1693,(R u127 Z3245 127),(R u65 Z32 65)⟩,⟨(R u70 Z664 70),Z2150,Z3776,(R u70 Z664 70)⟩,⟨Z1034,(R u127 Z2424 127),Z4097,Z1034⟩,⟨Z1387,Z2758,Z1387,Z1387⟩⟩,⟨⟨Z368,Z1860,(R u124 Z3302 124),Z368⟩,⟨(R u71 Z729 71),(R (R u107 Z2221 107) u123 123),Z3877,(R u71 Z729 71)⟩,⟨(R u70 Z1099 70),(R u121 Z2523 121),Z4132,(R u70 Z1099 70)⟩,⟨Z1471,Z2806,Z1471,Z1471⟩⟩,⟨⟨Z457,(R u70 Z1944 70),Z3384,Z457⟩,⟨Z840,(R Z2325 u125 125),Z4034,Z840⟩,⟨Z1163,(R Z2591 u122 122),Z1163,Z1163⟩,⟨Z1513,Z2869,Z1513,Z1513⟩⟩,⟨⟨Z575,Z2025,Z3615,Z575⟩,⟨(R Z896 u66 66),Z2376,Z4059,(R Z896 u66 66)⟩,⟨Z1298,(R u124 Z2688 124),Z1298,Z1298⟩,⟨(R u127 Z1575 127),(R u124 Z3098 124),(R u127 Z1575 127),(R u127 Z1575 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1724,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u70 Z673 70),(R Z2166 u122 122),Z3806,(R u70 Z673 70)⟩,⟨Z1041,Z2440,(R (R Z4104 u36 36) u100 100),Z1041⟩,⟨(R u124 Z1416 124),Z2784,(R u124 Z1416 124),(R u124 Z1416 124)⟩⟩,⟨⟨(R u65 Z402 65),Z1886,Z3317,(R u65 Z402 65)⟩,⟨Z749,(R u124 (R u107 Z2252 107) 124),Z4015,Z749⟩,⟨Z1105,(R u121 Z2531 121),Z4138,Z1105⟩,⟨(R Z1479 u125 125),(R u115 Z2838 115),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨(R Z468 u66 66),(R u70 Z1951 70),Z3488,(R Z468 u66 66)⟩,⟨Z860,Z2329,Z4041,Z860⟩,⟨(R Z1210 u72 72),(R (R u115 Z2641 115) u123 123),(R Z1210 u72 72),(R Z1210 u72 72)⟩,⟨Z1526,Z2887,Z1526,Z1526⟩⟩,⟨⟨Z580,(R u121 (R u107 Z2093 107) 121),Z3619,Z580⟩,⟨(R u115 Z931 115),Z2381,Z4079,(R u115 Z931 115)⟩,⟨(R Z1319 u122 122),Z2727,(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨(R Z1609 u64 64),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z1609 u64 64),(R Z1609 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z1742 u66 66) u100 100),(R u127 (R u124 Z3291 124) 127),(R u70 Z278 70)⟩,⟨(R u70 Z679 70),(R u107 Z2198 107),Z3830,(R u70 Z679 70)⟩,⟨(R Z1051 u69 69),(R Z2461 u64 64),(R (R Z4109 u36 36) u100 100),(R Z1051 u69 69)⟩,⟨(R u124 Z1421 124),Z2793,(R u124 Z1421 124),(R u124 Z1421 124)⟩⟩,⟨⟨(R u65 Z409 65),Z1895,Z3333,(R u65 Z409 65)⟩,⟨(R Z789 u72 72),(R u124 Z2261 124),(R (R Z4020 u36 36) u100 100),(R Z789 u72 72)⟩,⟨(R u71 Z1144 71),(R (R Z2563 u49 49) u58 58),Z4145,(R u71 Z1144 71)⟩,⟨Z1485,(R u127 (R u115 Z2843 115) 127),Z1485,Z1485⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u71 Z1997 71),Z3566,(R (R Z496 u3 3) u43 43)⟩,⟨Z875,Z2341,Z4049,Z875⟩,⟨(R u121 Z1252 121),(R (R u115 Z2646 115) u123 123),(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨Z1534,Z2910,Z1534,Z1534⟩⟩,⟨⟨Z610,(R u121 (R u107 Z2102 107) 121),Z3713,Z610⟩,⟨Z982,(R u107 Z2409 107),Z4085,Z982⟩,⟨Z1375,(R Z2747 u125 125),Z1375,Z1375⟩,⟨(R u65 Z1670 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u115 Z1784 115),(R u127 (R u124 Z3296 124) 127),(R u71 Z311 71)⟩,⟨(R u71 Z721 71),(R u107 Z2214 107),Z3873,(R u71 Z721 71)⟩,⟨(R u70 Z1089 70),Z2486,Z4116,(R u70 Z1089 70)⟩,⟨Z1460,Z2801,Z1460,Z1460⟩⟩,⟨⟨Z425,Z1905,Z3341,Z425⟩,⟨(R u65 Z824 65),Z2304,Z4027,(R u65 Z824 65)⟩,⟨(R u71 Z1152 71),Z2583,Z4158,(R u71 Z1152 71)⟩,⟨Z1497,(R u127 (R u115 Z2849 115) 127),Z1497,Z1497⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u71 Z2003 71),Z3575,(R (R Z521 u67 67) u91 91)⟩,⟨Z889,Z2361,Z4054,Z889⟩,⟨Z1269,(R u124 (R u115 Z2675 115) 124),Z1269,Z1269⟩,⟨(R u27 Z1540 27),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u27 Z1540 27),(R u27 Z1540 27)⟩⟩,⟨⟨Z625,(R u121 Z2109 121),Z3737,Z625⟩,⟨Z1003,(R u127 Z2416 127),Z4091,Z1003⟩,⟨(R u27 Z1380 27),(R Z2752 u125 125),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u65 Z1682 65),(R (R Z3205 u122 122) u125 125),(R u65 Z1682 65),(R u65 Z1682 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1698,(R u127 Z3246 127),(R u65 Z33 65)⟩,⟨(R u70 Z667 70),Z2154,Z3778,(R u70 Z667 70)⟩,⟨Z1035,(R u127 (R u107 Z2425 107) 127),Z4098,Z1035⟩,⟨Z1389,Z2759,Z1389,Z1389⟩⟩,⟨⟨(R u1 Z370 1),Z1869,(R u124 Z3303 124),(R u1 Z370 1)⟩,⟨(R u71 Z730 71),(R (R u107 Z2222 107) u123 123),Z3878,(R u71 Z730 71)⟩,⟨(R u70 Z1100 70),(R u121 (R u115 Z2525 115) 121),Z4133,(R u70 Z1100 70)⟩,⟨(R Z1476 u125 125),Z2810,(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨Z460,(R u70 Z1946 70),Z3390,Z460⟩,⟨Z845,(R Z2326 u125 125),Z4035,Z845⟩,⟨Z1172,(R Z2592 u122 122),Z1172,Z1172⟩,⟨Z1516,(R Z2881 u64 64),Z1516,Z1516⟩⟩,⟨⟨Z577,(R (R Z2059 u72 72) u100 100),Z3616,Z577⟩,⟨Z898,Z2377,Z4061,Z898⟩,⟨Z1303,(R u124 Z2691 124),Z1303,Z1303⟩,⟨(R u127 Z1576 127),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u127 Z1576 127),(R u127 Z1576 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1727,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u70 Z674 70),(R Z2167 u122 122),Z3825,(R u70 Z674 70)⟩,⟨Z1043,(R Z2456 u64 64),(R (R Z4105 u36 36) u100 100),Z1043⟩,⟨(R u124 Z1417 124),Z2785,(R u124 Z1417 124),(R u124 Z1417 124)⟩⟩,⟨⟨(R u65 Z403 65),Z1889,Z3319,(R u65 Z403 65)⟩,⟨Z751,(R u107 Z2253 107),Z4016,Z751⟩,⟨(R u7 Z1122 7),(R u121 Z2532 121),Z4140,(R u7 Z1122 7)⟩,⟨(R Z1480 u125 125),(R u115 Z2839 115),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨(R Z469 u66 66),Z1952,Z3498,(R Z469 u66 66)⟩,⟨(R Z868 u2 2),Z2330,Z4043,(R Z868 u2 2)⟩,⟨(R Z1213 u72 72),(R (R u115 Z2642 115) u123 123),(R Z1213 u72 72),(R Z1213 u72 72)⟩,⟨Z1528,Z2906,Z1528,Z1528⟩⟩,⟨⟨Z590,(R u121 Z2096 121),Z3620,Z590⟩,⟨(R u115 Z937 115),Z2382,Z4081,(R u115 Z937 115)⟩,⟨(R Z1320 u122 122),Z2729,(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨(R Z1610 u64 64),Z3158,(R Z1610 u64 64),(R Z1610 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z1743 u66 66) u100 100),(R u127 Z3292 127),(R u70 Z279 70)⟩,⟨(R u71 Z714 71),(R u107 Z2201 107),Z3861,(R u71 Z714 71)⟩,⟨(R Z1053 u69 69),Z2464,(R (R Z4111 u36 36) u100 100),(R Z1053 u69 69)⟩,⟨(R Z1422 u91 91),Z2796,(R Z1422 u91 91),(R Z1422 u91 91)⟩⟩,⟨⟨(R u65 Z411 65),(R Z1900 u69 69),Z3335,(R u65 Z411 65)⟩,⟨(R u1 Z795 1),(R u124 Z2265 124),Z4021,(R u1 Z795 1)⟩,⟨(R u71 Z1146 71),(R Z2567 u58 58),Z4148,(R u71 Z1146 71)⟩,⟨Z1488,(R u115 Z2845 115),Z1488,Z1488⟩⟩,⟨⟨(R u107 Z504 107),(R u71 Z1999 71),Z3568,(R u107 Z504 107)⟩,⟨Z878,Z2357,Z4050,Z878⟩,⟨(R u121 Z1260 121),Z2647,(R u121 Z1260 121),(R u121 Z1260 121)⟩,⟨(R u27 Z1535 27),(R u121 Z2942 121),(R u27 Z1535 27),(R u27 Z1535 27)⟩⟩,⟨⟨Z612,(R u121 (R u107 Z2104 107) 121),Z3715,Z612⟩,⟨Z1000,(R u127 Z2411 127),Z4086,Z1000⟩,⟨(R u27 Z1376 27),(R Z2748 u125 125),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u65 Z1673 65),(R (R Z3182 u61 61) u64 64),(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u115 (R u107 Z1786 107) 115),(R u127 (R u124 Z3297 124) 127),(R u71 Z312 71)⟩,⟨(R u71 Z723 71),(R (R u107 Z2217 107) u123 123),Z3874,(R u71 Z723 71)⟩,⟨(R u70 Z1091 70),(R u121 (R u115 Z2516 115) 121),Z4118,(R u70 Z1091 70)⟩,⟨Z1465,Z2802,Z1465,Z1465⟩⟩,⟨⟨Z434,(R u70 Z1938 70),Z3372,Z434⟩,⟨(R u65 Z830 65),Z2306,Z4028,(R u65 Z830 65)⟩,⟨(R u71 Z1153 71),Z2586,Z4160,(R u71 Z1153 71)⟩,⟨Z1509,(R u127 (R u115 Z2850 115) 127),Z1509,Z1509⟩⟩,⟨⟨Z550,(R u71 Z2004 71),Z3589,Z550⟩,⟨(R Z892 u66 66),Z2362,Z4055,(R Z892 u66 66)⟩,⟨(R (R Z1291 u25 25) u58 58),(R u115 Z2677 115),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,⟨(R u127 Z1564 127),(R u124 Z3095 124),(R u127 Z1564 127),(R u127 Z1564 127)⟩⟩,⟨⟨(R Z627 u69 69),Z2117,Z3759,(R Z627 u69 69)⟩,⟨Z1013,(R u127 Z2418 127),Z4093,Z1013⟩,⟨(R u27 Z1381 27),Z2753,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u65 Z1684 65),(R (R Z3206 u122 122) u125 125),(R u65 Z1684 65),(R u65 Z1684 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1825355 ok1825355)
