import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140754603065566) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582280) (lf 125356405981236) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 47833655337027) (lf 53332555735073)) (node (node (lf 30238247673875) (lf 3244315) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 1785946) (lf 1450033) (lf 1450033)) (lf 7315497029) (lf 130857454854342)) (node (node (lf 6241361941) (lf 3457353) (lf 6241361941) (lf 6241361941)) (lf 66524279136297) (lf 52232775721031) (lf 131407546245323)) (node (node (lf 3422871587) (lf 3482023) (lf 3422871587) (lf 3422871587)) (lf 140200686117047) (lf 12765696389844702937114) (lf 8855513644349823500462))) (node (node (node (lf 13423149193) (lf 1157564758855778496) (lf 13423149193) (lf 13423149193)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (lf 127008023044291) (lf 9445746397716005191840)) (node (node (lf 100615985488019) (lf 3375401) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607913) (lf 131956831289446) (lf 132504104607913) (lf 132504104607913)) (lf 16040730831) (lf 66528037642341)) (node (node (lf 2080595991) (lf 3490133) (lf 2080595991) (lf 2080595991)) (lf 106115288719529) (lf 53332287348821) (lf 62129722662957)) (node (node (lf 55528894308389) (lf 3539321) (lf 55528894308389) (lf 55528894308389)) (lf 11806208975238511067168) (lf 12839366271999003951132) (lf 141303419363561))) (node (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 117661166649416) (lf 7315234853) (lf 7315234853)) (lf 119311039013063) (lf 55531981545509)) (node (node (lf 84628054252200188107194376) (lf 3424565) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11363446580124630417428) (lf 12396644407632502292552) (lf 132506789404873)) (node (node (lf 14966841503) (lf 3408225) (lf 14966841503) (lf 14966841503)) (lf 9150449853405433594024) (lf 66526963769417) (lf 69826572574823)) (node (node (lf 1026919682631073957) (lf 109961363914776) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 4765294659) (lf 52232909938767) (lf 203417839222834))) (node (node (node (lf 29139004497941) (lf 3326223) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 136353669906516) (lf 4228243499) (lf 4228243499)) (lf 58829979639883) (lf 129757741613220)) (node (node (lf 1270031589472165906) (lf 3506497) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 105015777091735) (lf 1761427) (lf 9150666052579048063144)) (node (node (lf 123708011454623) (lf 3506535) (lf 123708011454623) (lf 123708011454623)) (lf 35738356211759) (lf 136903762026649) (lf 132507192090831)) (node (node (lf 100617059377319) (lf 116559507521576) (lf 100617059377319) (lf 100617059377319)) (lf 55530505150531) (lf 140202833862863) (lf 1153058409375531192)))) (node (node (node (node (lf 1335443) (lf 140203706269886) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 136351522422836) (lf 101716705222823) (lf 101716705222823)) (lf 56630687899719) (lf 12986944728738600452128)) (node (node (lf 47832447000599) (lf 3211553) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416605737) (lf 128657893703776) (lf 35737416605737) (lf 35737416605737)) (lf 5436465223) (lf 130857387475110)) (node (node (lf 14832345243) (lf 3244363) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 1540279456911376406) (lf 130857723322570)) (node (node (lf 11208532131) (lf 3391859) (lf 11208532131) (lf 11208532131)) (lf 12819292319) (lf 14967070875) (lf 1974385))) (node (node (node (lf 147339658756124) (lf 3187075) (lf 147339658756124) (lf 147339658756124)) (node (lf 11611234467) (lf 116561118134336) (lf 11611234467) (lf 11611234467)) (lf 1035945575865442498) (lf 6913040483)) (node (node (lf 819742003801809042) (lf 3506473) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3691421747) (lf 131957099724906) (lf 3691421747) (lf 3691421747)) (lf 14966972615) (lf 66527500738601)) (node (node (lf 6375596055) (lf 3424599) (lf 6375596055) (lf 6375596055)) (lf 136901614297257) (lf 53332287348809) (lf 132507057873069)) (node (node (lf 10773348927599370608674) (lf 3416479) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 17248559295) (lf 121510666338460) (lf 141303419347153))) (node (node (node (lf 10134659219) (lf 3326217) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 126457259802696) (lf 11879686309) (lf 11879686309)) (lf 128107668906181) (lf 13134568226422340206628)) (node (node (lf 119309428007063) (lf 3359031) (lf 119309428007063) (lf 119309428007063)) (lf 101167217803412) (lf 132505178595529) (lf 128108608430249)) (node (node (lf 53328528793625) (lf 3514795) (lf 53328528793625) (lf 53328528793625)) (lf 1564827) (lf 136903762043093) (lf 69826572574767)) (node (node (lf 30239724216359) (lf 123155503644696) (lf 30239724216359) (lf 30239724216359)) (lf 6644359235) (lf 69825364451359) (lf 206716306915384))) (node (node (node (lf 10182836931263069331474) (lf 3227925) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 91277957943850287122169894) (lf 123159664394326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12175328519692063703115) (lf 61029808365639)) (node (node (lf 10537361555) (lf 3178821) (lf 10537361555) (lf 10537361555)) (lf 101167352037526) (lf 1744981) (lf 1925227)) (node (node (lf 123708011454617) (lf 3441003) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956063) (lf 136903761928345) (lf 132507192058031)) (node (node (lf 127005338427555) (lf 126455112319016) (lf 127005338427555) (lf 127005338427555)) (lf 55531042054213) (lf 122610245099679) (lf 1702429936633856090)))) (node (node (node (node (lf 1122313) (lf 141304358904033) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 109963377180726) (lf 101716168319113) (lf 101716168319113)) (lf 12027736546106405347394) (lf 123710025179345)) (node (node (lf 47832447049751) (lf 3391779) (lf 47832447049751) (lf 47832447049751)) (node (lf 11215908654132681343016) (lf 139653010145376) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 6375989323) (lf 57731273498697)) (node (node (lf 1286293) (lf 3178833) (lf 1286293) (lf 1286293)) (lf 35737953443865) (lf 14564384967) (lf 130857655943338)) (node (node (lf 1351717) (lf 3539315) (lf 1351717) (lf 1351717)) (lf 140200551833775) (lf 53332555817045) (lf 13577312605488510992464))) (node (node (node (lf 1433759) (lf 3260675) (lf 1433759) (lf 1433759)) (node (lf 15772016811) (lf 125357211287616) (lf 15772016811) (lf 15772016811)) (lf 99135754527527676485877828) (lf 7181492323)) (node (node (lf 1253401) (lf 3244331) (lf 1253401) (lf 1253401)) (node (lf 3691405331) (lf 136355548954736) (lf 3691405331) (lf 3691405331)) (lf 1712209) (lf 62129453998121)) (node (node (lf 10805829783) (lf 3359067) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 48934106505241) (lf 131957302050988)) (node (node (lf 125905692565667) (lf 3441023) (lf 125905692565667) (lf 125905692565667)) (lf 12953526449) (lf 53332690034767) (lf 9445818464107210014896))) (node (node (node (lf 1237139) (lf 3260685) (lf 1237139) (lf 1237139)) (node (lf 15906218149) (lf 1638472) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769540) (lf 130307766132933)) (node (node (lf 6789122479188201341064) (lf 3506487) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680279) (lf 131955422773448) (lf 136904835899593)) (node (node (lf 53330676293661) (lf 3424613) (lf 53330676293661) (lf 53330676293661)) (lf 1581229) (lf 136903762043081) (lf 69826438324303)) (node (node (lf 56628540137507) (lf 131951596797976) (lf 56628540137507) (lf 56628540137507)) (lf 1614019) (lf 105785658228184424664121374) (lf 141303956185273))) (node (node (node (lf 99516339658901) (lf 3277079) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 136353804124246) (lf 16040468655) (lf 16040468655)) (lf 128656686538946) (lf 13208364209916567371846)) (node (node (lf 14698111123) (lf 3342661) (lf 14698111123) (lf 14698111123)) (lf 35737953558581) (lf 1531274456747122708) (lf 61030076801099)) (node (node (lf 1008911880453079192) (lf 3342701) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 11732696719620923834398) (lf 9150562459341049888920) (lf 131407411994831)) (node (node (lf 1035923583082487970) (lf 1376296) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 117111478853827) (lf 140202699579551) (lf 1720444884832075870)))) (node (node (node (node (lf 145140367032329) (lf 141303956250817) (lf 145140367032329) (lf 145140367032329)) (node (lf 8560081976655523119240) (lf 125356540198966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118211393167559) (lf 141302345474209)) (node (node (lf 100615582834835) (lf 3309861) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 136354743648356) (lf 132504104607919) (lf 132504104607919)) (lf 7449862223) (lf 62129454243881)) (node (node (lf 2214846491) (lf 3375445) (lf 2214846491) (lf 2214846491)) (lf 106115288719541) (lf 14430036119) (lf 62129722712109)) (node (node (lf 55528357404707) (lf 3424633) (lf 55528357404707) (lf 55528357404707)) (lf 35738356228129) (lf 51133398294557) (lf 13577312605488242360368))) (node (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 136352327729216) (lf 3288703019) (lf 3288703019)) (lf 114912455614661) (lf 7181459491)) (node (node (lf 18143619751945) (lf 3195187) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339638579221) (lf 139654620758136) (lf 31339638579221) (lf 31339638579221)) (lf 53331750395977) (lf 136904835916005)) (node (node (lf 12819095707) (lf 3277151) (lf 12819095707) (lf 12819095707)) (lf 136902151184553) (lf 53332287332377) (lf 62129856929895)) (node (node (lf 125906229502117) (lf 92369177608216) (lf 125906229502117) (lf 125906229502117)) (lf 17248559265) (lf 69825498701911) (lf 9445818463007429755056))) (node (node (node (lf 46730922074131) (lf 3211535) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 123159530176596) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769480) (lf 129757943210180)) (node (node (lf 7969822190145161576584) (lf 3375425) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437260579666835947542) (lf 1745091) (lf 136905372803241)) (node (node (lf 10625756967207516225564) (lf 3359079) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12953493677) (lf 136904298930389) (lf 110621361578709332567638062)) (node (node (lf 10847144912193109418018) (lf 98967321215016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1613893) (lf 123710025195679) (lf 140754200363192))) (node (node (node (lf 810733705035423890) (lf 3490073) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226791) (lf 125358956118106) (lf 12819226791) (lf 12819226791)) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (lf 35737953558569) (lf 14564368581) (lf 109411845445267746617638954)) (node (node (lf 2885984291) (lf 3375473) (lf 2885984291) (lf 2885984291)) (lf 12953575583) (lf 12765696389844770185290) (lf 140203773452495)) (node (node (lf 26940786663461) (lf 109963242962996) (lf 26940786663461) (lf 26940786663461)) (lf 116561655931074) (lf 53332690051161) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 548883) (lf 140754603065534) (lf 548883) (lf 548883)) (node (lf 89464347826477860678565896) (lf 126455917625396) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56629748359235) (lf 12986944728738600517712)) (node (node (lf 47830433718291) (lf 3277083) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 139652607492186) (lf 35737416622121) (lf 35737416622121)) (lf 7315628109) (lf 130857454854310)) (node (node (lf 10805813403) (lf 3490121) (lf 10805813403) (lf 10805813403)) (lf 66524279136281) (lf 52232641372183) (lf 131407546245291)) (node (node (lf 6644097059) (lf 3506545) (lf 6644097059) (lf 6644097059)) (lf 140200686117039) (lf 14832853195) (lf 9372026984762365821102))) (node (node (node (lf 368669) (lf 1157564758318907584) (lf 368669) (lf 368669)) (node (lf 25841543503907) (lf 1490998) (lf 25841543503907) (lf 25841543503907)) (lf 127008023109831) (lf 9445746397716005126304)) (node (node (lf 118208171532435) (lf 3408169) (lf 118208171532435) (lf 118208171532435)) (node (lf 864788446912544936) (lf 136354877866086) (lf 864788446912544936) (lf 864788446912544936)) (lf 13893198023) (lf 62129454227529)) (node (node (lf 4228112411) (lf 3539285) (lf 4228112411) (lf 4228112411)) (lf 106115288719513) (lf 48934106603593) (lf 13429734148749316948012)) (node (node (lf 55528894341157) (lf 3187075) (lf 55528894341157) (lf 55528894341157)) (lf 1441187618644951072) (lf 123709890977949) (lf 132507192074449))) (node (node (node (lf 3422740499) (lf 3178761) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 119860189937736) (lf 11879686315) (lf 11879686315)) (lf 119310502125705) (lf 57731139018789)) (node (node (lf 101715094462613) (lf 3473717) (lf 101715094462613) (lf 101715094462613)) (lf 1387139475112755220) (lf 12396716465226540220488) (lf 132506789404841)) (node (node (lf 8191210140627843104918) (lf 3440993) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433594008) (lf 53332287234073) (lf 62129856897103)) (node (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 69825364451415) (lf 2039929))) (node (node (node (lf 46731190542357) (lf 3424531) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 1736788) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 1892455)) (node (node (lf 1270064574955225115) (lf 3522881) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 105015642742935) (lf 1794243) (lf 8855486620552901755048)) (node (node (lf 106113677893785) (lf 3539303) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211743) (lf 136904298930377) (lf 132507192090799)) (node (node (lf 127005338443943) (lf 117659019165736) (lf 127005338443943) (lf 127005338443943)) (lf 55531042021443) (lf 140202833862815) (lf 8523833451)))) (node (node (node (node (lf 1597587) (lf 141304358969585) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 1474612) (lf 101716168335497) (lf 101716168335497)) (lf 56630687883331) (lf 12986944728738332016672)) (node (node (lf 30238650327059) (lf 3244321) (lf 30238650327059) (lf 30238650327059)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (lf 6376005711) (lf 1908841)) (node (node (lf 10805813397) (lf 3260747) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 12617996333166656798742) (lf 130857723322538)) (node (node (lf 11476967587) (lf 3424627) (lf 11476967587) (lf 11476967587)) (lf 17114325175) (lf 14698504347) (lf 62129856946281))) (node (node (node (lf 1417373) (lf 3195139) (lf 1417373) (lf 1417373)) (node (lf 15772000427) (lf 117660629778496) (lf 15772000427) (lf 15772000427)) (lf 1646665) (lf 7181475939)) (node (node (lf 963857191877664914) (lf 3522857) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3557187619) (lf 136355146301546) (lf 3557187619) (lf 3557187619)) (lf 16040714439) (lf 57731139051561)) (node (node (lf 6375858207) (lf 3473751) (lf 6375858207) (lf 6375858207)) (lf 136901614297241) (lf 66526963769431) (lf 130307900350637)) (node (node (lf 95119098552483) (lf 3359103) (lf 95119098552483) (lf 95119098552483)) (lf 106115691389105) (lf 123160135106716) (lf 141303419347121))) (node (node (node (lf 10403094675) (lf 3178765) (lf 10403094675) (lf 10403094675)) (node (lf 1450157) (lf 128656283091016) (lf 1450157) (lf 1450157)) (lf 128106595131529) (lf 13134550210374361710628)) (node (node (lf 101715094446217) (lf 3408183) (lf 101715094446217) (lf 101715094446217)) (lf 1499191) (lf 132506252353743) (lf 136905372803301)) (node (node (lf 53330676293663) (lf 3539297) (lf 53330676293663) (lf 53330676293663)) (lf 1400987) (lf 123709622509769) (lf 69826438324327)) (node (node (lf 56628003282983) (lf 125354526933016) (lf 56628003282983) (lf 56628003282983)) (lf 11880144576919061954627) (lf 69825364418639) (lf 1693419987324829752))) (node (node (node (lf 10182981046451145187346) (lf 3162391) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11879702699) (lf 126458199326806) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 61029808365607)) (node (node (lf 14698127515) (lf 3195205) (lf 14698127515) (lf 14698127515)) (lf 855785096552431766) (lf 48933972254741) (lf 67627415085163)) (node (node (lf 864779649745649816) (lf 3457387) (lf 864779649745649816) (lf 864779649745649816)) (lf 69823216672815) (lf 9150593986187843240136) (lf 140203907735759)) (node (node (lf 127005875298467) (lf 128654135607336) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 140202699612367) (lf 2089087)))) (node (node (node (node (lf 40134926082057) (lf 141304358904001) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 116560447045686) (lf 128105521160357) (lf 128105521160357)) (lf 12027736550504854511682) (lf 123709890961617)) (node (node (lf 10256632915856673923090) (lf 3178789) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11216124826914795126824) (lf 126459138850916) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 7449731147) (lf 57731273498665)) (node (node (lf 14832345237) (lf 3211601) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 14564384919) (lf 1941613)) (node (node (lf 29139809902627) (lf 3252619) (lf 29139809902627) (lf 29139809902627)) (lf 140200551833759) (lf 53332555817037) (lf 13577312605488510992432))) (node (node (node (lf 1695903) (lf 3326211) (lf 1695903) (lf 1695903)) (node (lf 15771984035) (lf 126456722931776) (lf 15771984035) (lf 15771984035)) (lf 99135754527523827993837576) (lf 6913024067)) (node (node (lf 18143619768341) (lf 3309867) (lf 18143619768341) (lf 18143619768341)) (node (lf 11289650596080848748562) (lf 1966192) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 53331750412361) (lf 66527500509225)) (node (node (lf 12819112095) (lf 3391835) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 66526426882073) (lf 130307833233580)) (node (node (lf 125906229436579) (lf 3473791) (lf 125906229436579) (lf 125906229436579)) (lf 12953526433) (lf 69825498701915) (lf 8892402629997261095088))) (node (node (node (lf 1269907) (lf 3293453) (lf 1269907) (lf 1269907)) (node (lf 1941677) (lf 139651399532616) (lf 1941677) (lf 1941677)) (lf 7969930299079227113608) (lf 130307766132901)) (node (node (lf 7969714099905612644488) (lf 3522871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 30239992635415) (lf 131956429430990) (lf 136904835899561)) (node (node (lf 53330676293657) (lf 3457381) (lf 53330676293657) (lf 53330676293657)) (lf 1581213) (lf 119311441666201) (lf 69826438324271)) (node (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (lf 13624729795) (lf 105785658228184424395685918) (lf 141303956054201))) (node (node (node (lf 117108525703317) (lf 3375385) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 1753174) (lf 11745452199) (lf 11745452199)) (lf 5436448843) (lf 13208364209916567371814)) (node (node (lf 981871590655615122) (lf 3162439) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 1531272257522401300) (lf 67627415068715)) (node (node (lf 1008911880453062808) (lf 3211631) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 11732696719070564040734) (lf 1794139) (lf 131407411994799)) (node (node (lf 1035927981531660455) (lf 139649252048936) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 125907571876035) (lf 8265145767599913156766) (lf 1720444884832075838)))) (node (node (node (node (lf 110512261243017) (lf 141303956119745) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 126456051843126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486189767) (lf 141302345375905)) (node (node (lf 100615985504407) (lf 3211559) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751766697) (lf 1867876) (lf 106114751766697) (lf 106114751766697)) (lf 14027448523) (lf 66527500755017)) (node (node (lf 2214846487) (lf 3391829) (lf 2214846487) (lf 2214846487)) (lf 101717107974313) (lf 122609976533143) (lf 59930565189709)) (node (node (lf 55528894275619) (lf 3449251) (lf 55528894275619) (lf 55528894275619)) (lf 35738356162593) (lf 53332555767885) (lf 13577312604388730732592))) (node (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 1572928) (lf 3020251173) (lf 3020251173)) (lf 119310502125765) (lf 1876069)) (node (node (lf 84628054252200188107210772) (lf 3277107) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 29140480991253) (lf 2080894) (lf 29140480991253) (lf 29140480991253)) (lf 62127843418185) (lf 128108608659657)) (node (node (lf 14966579355) (lf 3318163) (lf 14966579355) (lf 14966579355)) (lf 136902151184537) (lf 66526426865737) (lf 69826572574827)) (node (node (lf 810742502202319010) (lf 98966247473176) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115288670369) (lf 53332690001951) (lf 1007715))) (node (node (node (lf 29139004465171) (lf 3244303) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 126458065109076) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443753096) (lf 129757943210148)) (node (node (lf 7969822190145161560200) (lf 3408193) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437233557518980268054) (lf 1745043) (lf 132506789159081)) (node (node (lf 123705863954589) (lf 3408231) (lf 123705863954589) (lf 123705863954589)) (lf 12953493661) (lf 123709622493337) (lf 110621361574202983892762670)) (node (node (lf 96218610196643) (lf 100066832859176) (lf 96218610196643) (lf 96218610196643)) (lf 46734143692867) (lf 123710025162959) (lf 140754200232120))) (node (node (node (lf 954848893111279762) (lf 3522841) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452263) (lf 126458467762266) (lf 16040452263) (lf 16040452263)) (lf 6241787981) (lf 13208364209366475784230)) (node (node (lf 6241361947) (lf 3375433) (lf 6241361947) (lf 6241361947)) (lf 35737953558553) (lf 119311307415701) (lf 109412288176133265261412394)) (node (node (lf 3422855203) (lf 3408241) (lf 3422855203) (lf 3422855203)) (lf 17114341567) (lf 12765570287955624935450) (lf 140203773452463)) (node (node (lf 57727112224777) (lf 116560312827956) (lf 57727112224777) (lf 57727112224777)) (lf 125357748953282) (lf 53332690051153) (lf 141304358887647))))) (node (node (node (node (node (lf 548899) (lf 140754602934462) (lf 548899) (lf 548899)) (node (lf 101716168335525) (lf 128654940913716) (lf 101716168335525) (lf 101716168335525)) (lf 47834058006599) (lf 106389051217826615441096736)) (node (node (lf 30238650343447) (lf 3522847) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688745) (lf 125359358771296) (lf 62125695688745) (lf 62125695688745)) (lf 1695823) (lf 127558852591782)) (node (node (lf 10537361557) (lf 3539273) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 1540282755513507910) (lf 130307900137643)) (node (node (lf 3422904355) (lf 3539313) (lf 3422904355) (lf 3422904355)) (lf 140200686117023) (lf 14832853147) (lf 9372026984762097385646))) (node (node (node (lf 630813) (lf 1157561459784024256) (lf 630813) (lf 630813)) (node (lf 1342097980676988962) (lf 139650191573046) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 963883583378350274) (lf 9445746397715736690848)) (node (node (lf 118209782145171) (lf 3424553) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961229026328744) (lf 1884262) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14966972619) (lf 62129454227497)) (node (node (lf 6375596059) (lf 3359063) (lf 6375596059) (lf 6375596059)) (lf 136902151184567) (lf 66526426882133) (lf 13429720636300764741676)) (node (node (lf 10773132750418941878306) (lf 3219847) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 12953575609) (lf 121510733455517) (lf 141303419363537))) (node (node (node (lf 3422773267) (lf 3211529) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 123158724870216) (lf 11611234469) (lf 11611234469)) (lf 119311039013061) (lf 59930162274341)) (node (node (lf 101715631349911) (lf 3506485) (lf 101715631349911) (lf 101715631349911)) (lf 12416622757) (lf 12396716473473078771788) (lf 136904835915977)) (node (node (lf 1318945) (lf 3473761) (lf 1318945) (lf 1318945)) (lf 9150449853405299277976) (lf 66526963769369) (lf 62129856897071)) (node (node (lf 30239321546787) (lf 117657945423896) (lf 30239321546787) (lf 30239321546787)) (lf 6644342851) (lf 52232909938719) (lf 206716307046488))) (node (node (node (lf 46732801155093) (lf 3522835) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 139652204838996) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 61029942616103)) (node (node (lf 10671595675) (lf 3547567) (lf 10671595675) (lf 10671595675)) (lf 104465954168998) (lf 1794195) (lf 9150634525732254580904)) (node (node (lf 123705863938201) (lf 3309929) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956087) (lf 123709622395033) (lf 140203907735783)) (node (node (lf 127005875314855) (lf 119858042454056) (lf 127005875314855) (lf 127005875314855)) (lf 46734412161093) (lf 122610245099727) (lf 8523833435)))) (node (node (node (node (lf 1597603) (lf 141304358969569) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 139650057355316) (lf 128105521160359) (lf 128105521160359)) (lf 56630687948871) (lf 12986944727638820388896)) (node (node (lf 47830836371475) (lf 3277089) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446957) (lf 136354475212896) (lf 62126769446957) (lf 62126769446957)) (lf 7449747535) (lf 62129454243941)) (node (node (lf 1319069) (lf 3293515) (lf 1319069) (lf 1319069)) (lf 66524279119913) (lf 1540282755446259734) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 3473779) (lf 11476983971) (lf 11476983971)) (lf 17114325167) (lf 999920078253801626) (lf 62129856946257))) (node (node (node (lf 1409180) (lf 3219847) (lf 1409180) (lf 1409180)) (node (lf 11745452195) (lf 119859653066816) (lf 11745452195) (lf 11745452195)) (lf 44535120453701) (lf 6778806339)) (node (node (lf 963870386017198226) (lf 3162411) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3557187603) (lf 1917034) (lf 3557187603) (lf 3557187603)) (lf 16040845519) (lf 66528037642313)) (node (node (lf 86441664369572614550798358) (lf 3490135) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288703129) (lf 53332287348761) (lf 132507057823917)) (node (node (lf 125905424130211) (lf 3383707) (lf 125905424130211) (lf 125905424130211)) (lf 141300197744817) (lf 1826911) (lf 141303419314385))) (node (node (node (lf 1220755) (lf 3195149) (lf 1220755) (lf 1220755)) (node (lf 15906250925) (lf 131954818023496) (lf 15906250925) (lf 15906250925)) (lf 128107668971721) (lf 13134568224772871192612)) (node (node (lf 101715631349897) (lf 3424567) (lf 101715631349897) (lf 101715631349897)) (lf 31339772796951) (lf 132506252353737) (lf 132506789388489)) (node (node (lf 35736342732825) (lf 3375461) (lf 35736342732825) (lf 35736342732825)) (lf 12752076954) (lf 136904298930391) (lf 61030076833871)) (node (node (lf 56628540153895) (lf 126454038577176) (lf 56628540153895) (lf 56628540153895)) (lf 13356277955) (lf 69825364418591) (lf 1693419987324829752))) (node (node (node (lf 10182981059645553156114) (lf 3211543) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11879702695) (lf 128657222615126) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 56631493189671)) (node (node (lf 10671579283) (lf 3227973) (lf 10671579283) (lf 10671579283)) (lf 104465886920854) (lf 51132995510293) (lf 61030211084363)) (node (node (lf 1008894837821505688) (lf 3178861) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 69823216672799) (lf 8265118743802991411352) (lf 140203907735727)) (node (node (lf 127005875364007) (lf 131952670539816) (lf 127005875364007) (lf 127005875364007)) (lf 11953868503918762827842) (lf 140202699612319) (lf 69827243532351)))) (node (node (node (node (lf 145138219417609) (lf 141304358772929) (lf 145138219417609) (lf 145138219417609)) (node (lf 6789194545579406164104) (lf 119858981978166) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118210990497987) (lf 123709890961569)) (node (node (lf 10256777031044749778962) (lf 3195173) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 106114751783081) (lf 128658162139236) (lf 106114751783081) (lf 106114751783081)) (lf 6375989319) (lf 66528037642343)) (node (node (lf 1810589) (lf 3244369) (lf 1810589) (lf 1810589)) (lf 66524816023577) (lf 14967038151) (lf 62129722712165)) (node (node (lf 55528088969251) (lf 3375481) (lf 55528088969251) (lf 55528088969251)) (lf 9371810785588483047582) (lf 53332555816989) (lf 111225344864161882050265136))) (node (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 128655746220096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 99135754527527676485877768) (lf 6913024035)) (node (node (lf 13745439023113) (lf 3457327) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 139654083887216) (lf 1482805) (lf 1482805)) (lf 62127843434569) (lf 108807751488355205353373736)) (node (node (lf 14966595743) (lf 3277149) (lf 14966595743) (lf 14966595743)) (lf 136901614280857) (lf 53332287332425) (lf 131957302001836)) (node (node (lf 125905692598437) (lf 3506559) (lf 125905692598437) (lf 125905692598437)) (lf 17248559289) (lf 53332690034719) (lf 9445818464107209818288))) (node (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 117661971955796) (lf 1433647) (lf 1433647)) (lf 8560226109437932765320) (lf 128108474179749)) (node (node (lf 7969822190145161576596) (lf 3277119) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307581975) (lf 1761493) (lf 128108474212521)) (node (node (lf 10625612834976808796184) (lf 3506533) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1482925) (lf 136903762043033) (lf 69826438291535)) (node (node (lf 10846928735012546469922) (lf 1245208) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1630403) (lf 123710025195727) (lf 136904835801273))) (node (node (node (lf 117110136316053) (lf 3408153) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 139652339056726) (lf 12819226795) (lf 12819226795)) (lf 5167996997) (lf 108202919607636519910162470)) (node (node (lf 1286173) (lf 3211591) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 1531274456545656852) (lf 109412288176133265261609034)) (node (node (lf 1335331) (lf 3285391) (lf 1335331) (lf 1335331)) (lf 12953575607) (lf 52233044189259) (lf 140203773485263)) (node (node (lf 1035927981531652258) (lf 100067638165556) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 125908377182403) (lf 9371954918370892693662) (lf 1720444884831944766)))) (node (node (node (node (lf 11275534473) (lf 141303419248833) (lf 11275534473) (lf 11275534473)) (node (lf 8560118009301034123400) (lf 128655075131446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023060679) (lf 9445746397716005191888)) (node (node (lf 118208171548823) (lf 3227943) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 139653278580836) (lf 132503030833321) (lf 132503030833321)) (lf 14027448519) (lf 66527500754985)) (node (node (lf 4228128799) (lf 3424597) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 999917878962077846) (lf 59930565189677)) (node (node (lf 29140078370853) (lf 3473785) (lf 29140078370853) (lf 29140078370853)) (lf 1441187619047669808) (lf 53332555767837) (lf 132507192107241))) (node (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 139650862661696) (lf 3288703013) (lf 3288703013)) (lf 128106595147973) (lf 57731139264549)) (node (node (lf 84628054252196339615170568) (lf 3375413) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1387139475112869924) (lf 62128917192781) (lf 128108608659625)) (node (node (lf 12819095703) (lf 3342687) (lf 12819095703) (lf 12819095703)) (lf 136901614182553) (lf 48933972287513) (lf 62129856929871)) (node (node (lf 1026915284316102818) (lf 100065759117336) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9445602264933327044768) (lf 69825498701903) (lf 1007667))) (node (node (node (lf 46731190509587) (lf 3260687) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 128657088397396) (lf 7449485359) (lf 7449485359)) (lf 1663051) (lf 1062977070777794724)) (node (node (lf 1269787) (lf 3440961) (lf 1269787) (lf 1269787)) (lf 11437260579666835849238) (lf 1794263) (lf 136904835670185)) (node (node (lf 106113677910169) (lf 3424615) (lf 106113677910169) (lf 106113677910169)) (lf 105565197271196) (lf 136903762026697) (lf 132507192090855)) (node (node (lf 100616656707747) (lf 105564391079976) (lf 100616656707747) (lf 100616656707747)) (lf 55530236715075) (lf 140202833862871) (lf 136904768684216))) (node (node (node (lf 954862087519248530) (lf 3162395) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040583343) (lf 128657491050586) (lf 16040583343) (lf 16040583343)) (lf 7315529805) (lf 131407277777095)) (node (node (lf 2214830101) (lf 3408201) (lf 2214830101) (lf 2214830101)) (lf 66524816023607) (lf 990910679573102740) (lf 109412288167125515646877738)) (node (node (lf 6644080675) (lf 3441009) (lf 6644080675) (lf 6644080675)) (lf 106115691372719) (lf 12765696389844770185242) (lf 9372026984762366017742)) (node (node (lf 89464347826477860678582308) (lf 119858847760436) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125358554259650) (lf 53332690051105) (lf 141304358887615))))) (node (node (node (node (node (lf 141841429446674) (lf 1153061708313116862) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104447402149) (lf 131953475846196) (lf 128104447402149) (lf 128104447402149)) (lf 56630151028807) (lf 12986944728738600517664)) (node (node (lf 47830836387863) (lf 3178785) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446959) (lf 126458870415456) (lf 62126769446959) (lf 62126769446959)) (lf 5436465227) (lf 1071984270166769830)) (node (node (lf 1286299) (lf 3195211) (lf 1286299) (lf 1286299)) (lf 35737953542169) (lf 1540282755513507862) (lf 131407411765419)) (node (node (lf 87650737709102135901454371) (lf 3359091) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819292335) (lf 14967070923) (lf 9372022478413690945710))) (node (node (node (lf 630829) (lf 3162371) (lf 630829) (lf 630829)) (node (lf 1342130966160048171) (lf 109964048269376) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 1035941177416278210) (lf 9445746396616225063072)) (node (node (lf 118209782210711) (lf 3457321) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080969475564880044) (lf 139653412798566) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 16040714443) (lf 66527500738633)) (node (node (lf 4228112407) (lf 3408215) (lf 4228112407) (lf 4228112407)) (lf 101717107875993) (lf 48934106603545) (lf 132507057873125)) (node (node (lf 10773348923201055662114) (lf 3342715) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 12953575601) (lf 123709890928797) (lf 141303419347177))) (node (node (node (lf 10109040946669330530323) (lf 3227913) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 1417387) (lf 125357748158536) (lf 1417387) (lf 1417387)) (lf 128107132035269) (lf 13134568226422340206660)) (node (node (lf 101715094462601) (lf 3522869) (lf 101715094462601) (lf 101715094462601)) (lf 101716973625493) (lf 123709085573321) (lf 136904835915945)) (node (node (lf 35736342749209) (lf 3490145) (lf 35736342749209) (lf 35736342749209)) (lf 1564843) (lf 66526426767385) (lf 69826572574799)) (node (node (lf 56627600613411) (lf 119856968712216) (lf 56627600613411) (lf 56627600613411)) (lf 5033746499) (lf 69825364451407) (lf 206716307046456))) (node (node (node (lf 46732801187861) (lf 3195157) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 119861129461846) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 57731273252903)) (node (node (lf 120407194837147) (lf 3391811) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168982) (lf 981902380739608722) (lf 9150666052578913616040)) (node (node (lf 123708011454621) (lf 3391851) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956079) (lf 136904298930329) (lf 132507192058063)) (node (node (lf 100617059360931) (lf 125355600674856) (lf 100617059360931) (lf 100617059360931)) (lf 55530505183301) (lf 140202699612375) (lf 8255266907)))) (node (node (node (node (lf 13020446866) (lf 141304358969537) (lf 13020446866) (lf 13020446866)) (node (lf 97318121808009) (lf 105565330604086) (lf 97318121808009) (lf 97318121808009)) (lf 12027664488512367419458) (lf 141302345490653)) (node (node (lf 47832446984211) (lf 3359011) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446953) (lf 1835104) (lf 62126769446953) (lf 62126769446953)) (lf 5302214727) (lf 66527500755045)) (node (node (lf 14832378013) (lf 3342667) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 14967054551) (lf 129758144315562)) (node (node (lf 93469629776035) (lf 3506547) (lf 93469629776035) (lf 93469629776035)) (lf 17114325151) (lf 1810525) (lf 62129856716849))) (node (node (node (lf 148439304618014) (lf 3227907) (lf 148439304618014) (lf 148439304618014)) (node (lf 129204361715875) (lf 123158187999296) (lf 129204361715875) (lf 129204361715875)) (lf 40136939708425) (lf 6778806307)) (node (node (lf 963870386419851410) (lf 3195179) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3691405347) (lf 139653681234026) (lf 3691405347) (lf 3691405347)) (lf 8781650092566125297862) (lf 66528037642281)) (node (node (lf 10805829787) (lf 3539287) (lf 10805829787) (lf 10805829787)) (lf 136902151184565) (lf 66526426882121) (lf 131957302051044)) (node (node (lf 99517413499043) (lf 3408255) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744801) (lf 53332690034775) (lf 9445818464107210014928))) (node (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (node (lf 1417381) (lf 136352864600136) (lf 1417381) (lf 1417381)) (lf 128107668906121) (lf 13134568226422339960868)) (node (node (lf 119309428072601) (lf 3473719) (lf 119309428072601) (lf 119309428072601)) (lf 34638307680295) (lf 123159329751240) (lf 132506789388457)) (node (node (lf 53328528777241) (lf 3391845) (lf 53328528777241) (lf 53328528777241)) (lf 1581237) (lf 123709622509721) (lf 61030076833839)) (node (node (lf 56628003266595) (lf 128653061865496) (lf 56628003266595) (lf 56628003266595)) (lf 13624713411) (lf 105784551419033653416149022) (lf 141303956185305))) (node (node (node (lf 117108257235091) (lf 3227927) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 131955757547606) (lf 12819243183) (lf 12819243183)) (lf 119860593516738) (lf 61029808136231)) (node (node (lf 14698143899) (lf 3293509) (lf 14698143899) (lf 14698143899)) (lf 1515577) (lf 1531274456747122756) (lf 59930565173323)) (node (node (lf 1008911880453079196) (lf 3309933) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 11732417495893667069982) (lf 9150593986187843240088) (lf 140203773485287)) (node (node (lf 819750800968704162) (lf 136350717116456) (lf 819750800968704162) (lf 819750800968704162)) (lf 11953940561512800755778) (lf 140202699579599) (lf 69826438225983)))) (node (node (node (node (lf 145140366901257) (lf 141303956250849) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118009301034123428) (lf 123157516910646) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007083520195) (lf 141302345474257)) (node (node (lf 87421443301523) (lf 3227941) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849705) (lf 131956697071716) (lf 132503030849705) (lf 132503030849705)) (lf 7449731143) (lf 62129454243913)) (node (node (lf 1302559) (lf 3342673) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 14967038103) (lf 62129722712141)) (node (node (lf 29140078338083) (lf 3408249) (lf 29140078338083) (lf 29140078338083)) (lf 1581121) (lf 51133398294605) (lf 13577312605488510795824))) (node (node (node (lf 13825851550) (lf 3416479) (lf 13825851550) (lf 13825851550)) (node (lf 1417261) (lf 131954281152576) (lf 1417261) (lf 1417261)) (lf 99135754527527676485861384) (lf 7181459523)) (node (node (lf 31337759301653) (lf 3211569) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638579237) (lf 2031736) (lf 31339638579237) (lf 31339638579237)) (lf 62128917192783) (lf 132506789404901)) (node (node (lf 10671579287) (lf 3342685) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 66526963769429) (lf 1957999)) (node (node (lf 125906229469349) (lf 3539327) (lf 125906229469349) (lf 125906229469349)) (lf 17248559281) (lf 53332690001999) (lf 9445818464106941382832))) (node (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 119860995244116) (lf 3288719403) (lf 3288719403)) (lf 8560262138234951729288) (lf 130307497435301)) (node (node (lf 7969822186296669536392) (lf 3350935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437260579666835947558) (lf 1794261) (lf 136905372803273)) (node (node (lf 10625756950164884652056) (lf 3539301) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1482909) (lf 123709622493385) (lf 69826438291503)) (node (node (lf 10847144907794660253730) (lf 139648178307096) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1663171) (lf 140202833862875) (lf 140754200363224))) (node (node (node (lf 117110136348821) (lf 3424537) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 123159932829786) (lf 16040452267) (lf 16040452267)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 2214830107) (lf 3227975) (lf 2214830107) (lf 2214830107)) (lf 66524279136309) (lf 12544200349672429617172) (lf 109412288176133265261609002)) (node (node (lf 2617548835) (lf 3342703) (lf 2617548835) (lf 2617548835)) (lf 12953575599) (lf 67626341212251) (lf 140203773485231)) (node (node (lf 1384489) (lf 105565196386356) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 1843297) (lf 1720444884026638398)))) (node (node (node (node (lf 13423018121) (lf 1157564758855909568) (lf 13423018121) (lf 13423018121)) (node (lf 8560118009301034107016) (lf 131953610063926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007486173379) (lf 8302034753247350751392)) (node (node (lf 118209782161559) (lf 3309863) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607917) (lf 128658296356966) (lf 132504104607917) (lf 132504104607917)) (lf 14966989007) (lf 57731273269289)) (node (node (lf 6375612447) (lf 3473749) (lf 6375612447) (lf 6375612447)) (lf 136901614297269) (lf 1777753) (lf 62129722662989)) (node (node (lf 55528357437477) (lf 3506553) (lf 55528357437477) (lf 55528357437477)) (lf 1441187619047669792) (lf 12839366271999406604316) (lf 141303419363565))) (node (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 116561655005256) (lf 7315267629) (lf 7315267629)) (lf 110514274869385) (lf 59930162520101)) (node (node (lf 84628054252200188107210760) (lf 3391797) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1387139475112869908) (lf 62128917192777) (lf 136905372803303)) (node (node (lf 14966579351) (lf 3375457) (lf 14966579351) (lf 14966579351)) (lf 7084382990303170461848) (lf 66526426865689) (lf 62129856929839)) (node (node (lf 1026919682631049378) (lf 105563317338136) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1597507) (lf 69825498701855) (lf 811059))) (node (node (node (lf 46732801122323) (lf 3293455) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 131955623329876) (lf 3154468903) (lf 3154468903)) (lf 58829979623499) (lf 127558718357668)) (node (node (lf 50029859659795) (lf 3473729) (lf 50029859659795) (lf 50029859659795)) (lf 105015777091751) (lf 1761475) (lf 9150666052579048063176)) (node (node (lf 123705863954585) (lf 3457383) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 119311307448473) (lf 140203907735787)) (node (node (lf 127004935774371) (lf 109962437656616) (lf 127004935774371) (lf 127004935774371)) (lf 46734412128323) (lf 123710025162911) (lf 1153058409375531192))) (node (node (node (lf 1237015) (lf 3195163) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 131956025983066) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755205) (lf 131407277777063)) (node (node (lf 6241394717) (lf 3424585) (lf 6241394717) (lf 6241394717)) (lf 31339772715033) (lf 1761367) (lf 109412288176132714901618730)) (node (node (lf 2886000675) (lf 3457393) (lf 2886000675) (lf 2886000675)) (lf 106115691372703) (lf 12765696388745191309338) (lf 9372026984762366017710)) (node (node (lf 89464347826474012186542088) (lf 123157382692916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1630279) (lf 53332689952801) (lf 141304358756543))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x330658e864895af1f0456b87ca997f07ac34448e383d61a1241fc83f11c532f63a586709977054c18883a2997312fc3c84cb7897e1e6a65ac68f0f8932ce204867699631d2c3394caf87ce191a656c3dd080210ca655c62b0e360fac3234ca9919226b44394b4f85ae2d3c4664ca78c561c543508646994b053403080ba905726944154ca382a22bd657a802e99430ffc2844c9f8112142264ec23d0745326e156805d057d326615482d8992f1bfc37b847708c932560a583630741324e03284f29923256442089950f89323e1c58802991b1b24340484b909600a2645c5ad0c4532260f28c66990f01942784c858d4e320e1f4864699030c3c3e44c7f855a20a2576cb7f0c8d20a64148aec98fb10242824c7b933e2e0c2784c7980ca0afa63bc3e918eb191c4a984ee98e70f3c1fe4c71864231be0f2821c98db07a43424c6b89ba13542d44c698ed207a43414c6786420b92632c801100a0e145934c4188463102631c0a7006d318634086850ed207ba62dcc5b18be277c3528a4698bf1ac435189e698b7316c54b4c5d8616004c0604c5b949a1aac4f64c5998b2292435589e898b31a4434989de98af106c3404c23984622fa62ac2d5073d314e360868298a30c243e44c4f963a1f12626c7e5183d20de41b89410c0d312e4cb87c4989307741744c47936231165df87c4920326044804c438bb6106428e4c418ece1a0261fc7130cb130f60e18688987707ac1744c398b5e181a61bcc330f9930d60e182d698672ddc4cb4c31907a267a617c3650fe530b60e1868298570cd43ec4c2983860ba2613c841124a1412612c75f1649308e4d488a2984316e460fc3650fe930762048c1b8b722fa460ccb510a0924a64cd8928982f2c142824c15935a2492609c3350fb530461478202981f2d044a6436f805e0dbc606c85d12ea2352605c1c30cf130263188695180f10243384c058f922d7c4cb4bd589162f52430c93d106b00bc41a886098070e843c7860a980312fc3054bdb97b613da5ffc91b135225025fec921107a23141614bfb85520b025fcc31f0fb922ae41f88aa97ef1d543f848a5933622925fac3f70cb12e3e1c08b8e97e71d045f8c6290ce12fbe314867697db0dd41734beb83ca1a0a5f4c5b90fe92f9e2f78be58ef220025f1c41d0d012f863f88bdf96da24fa5eec279006d2f6e48e860d107320e44a14b01960226aa5ecc6bf0fad2f5e18f87da91b72f3c46d4bd5891a1fc25e9c35306a30d440164bd1865e1f6a5e7c9a9117d2ef65de87f0979b23f44a7c9a9129d2f2e57088a090f3252443c4bc9959e1d045b84b4f969e1fca5e3c6d70fad2f1620e851c97871d2c33d4bc1919226b446c4bbf907226625decb6f159d21f64d1887c97770e7c4cc899b11b92ee636e8b74976f1fd424c87f290ff269443f4bb58a0a125c3f84bb38e8e1fc25d8c32905cd2ebe4ce8b150ce52eb618f82e6914f230c0ff883b9076229a5d5c6c717530ce43ec4ba78eca200a5d2c54d1747206c3eb4ba18a921f725cfc5490fb52e762a487d69737203c5ccc32f0fb12e5e2a887d6972b2b8445e4b93906e256a5c8c5b30fe92e3e18c82e696af2d5c0ff4b8d908226543e44b8b86520ba2463c83f118d2e2619c82a104392e1e42089ab0fe52e164cb89a9117e0b025c1c83d12412e063258b7f89e6254e4a98981123d2df61608b7b924225244624b7991fa2dde4d4891a96eb0ccc3ee4b739616230a5accb5908652dc63f98b6f932a2db64d689aa96d719c45b4cb4113292d9e4cc899b12f92d962038670913b264c44e4b63864a1f625b0c8a316bf20dc45f82c296af2d5c4534b5d864a1f6a42cc903115120b60178859105a21fc0704b5b8d721f5a481c83d12052d664808b57907626743e64b558aba1f5a5a9c40d0a0a12643384b5192522d3e4cd89b0969b0cbc40c87d89697107434248f7932623da5a4c5c1081a141258dcb1b117d2d1e18f82e8968b1afc5a1c8170fad2d064d68958967f04540164b3d87d2192a59dc6290c912ce640685670fb52cde15489ab1362210441c88bd11b2233415f839f01660b6259ac25704492cce32d872d8e5a00b2598c3f90cbd2c9e2558b26965f1dec2558036965b08cc3884b2b8c561c5437b4b2983be1b1c3424b2784fa00da592c80b10012c8e31586fe964308b41a64b1f83fa25644d688a0963b253c58dc9a9132d2c66048808f16252c5e4678b159302257a589c1d103a62c4656d8006961f06443304b0d871e17c44044b0b9076254a584c08905b12c1e0e682d6960b2c044924b03906e246c2784b019082246257fc6610cb21b4c0dd4ae7800e068c5734afd8e162bee129802c95f309e40c74af7838606440c74af590b22bce014884d905a2132578c7390ce52bbe414805f15db209c0034aeb80ce2ba60038ae78052209c4d1884a95cb0b5c571c99515c326b44644adf8d42192256ec3e914892b6e017882b134a216256cc859005d2b5e4c389ad13292b561e7870895a70c9c06c4ad183be1a12567c6950f8d2b360f2868495971a843e34ac98d2a1f12563c309141d2b165628a690a822902562c52b0a5e2912561cac1141e0c244fa4ac185ee0bf44fb4abf957e2a64551868d15612afe55f8a930d2a2a5a55fc68f0d422a8255ecabd157e29542958a58957f14dc2928a68957b298453885211519) (ReplayFast.packedGroup 6 0x25d4485482f932620ba44bc993112d21be4c9886e90d3264c43448479326211a42fc9a510bd23964d28906915f26944574895934a2252433c9a510cd22b64d188ac90d7268c435488593362212023c99b008d22ee4d48988879726a41e541879352061a45cc9a9126521964d6886490bb26b442e48b5935a24c2096c8e502592156472885490f7239443d4891929224b2134c98104d11fa64d387e88f8326443e0488f931e1f02442c98b0f8121964c387c090c726343e043cb91ce0f2a159c8bb0565217e45c82b284d322d413441879122061a42ec88f030d04b6442812c808f218c023485590ca011a017c85f005d214642e802e80532154014484f909e00a2419c8510051001e4198006906320c4003482f905e001a464c30311912cde17a8b3686e31d041b84d8d8c52363263bc69118ed36a63148da8994b0c1c6524c098e7230225e1c6311785378619e8de09b8b1a346e24dbd8d7636f25d4c6d31751376619e8dd89bbb0c8c6d34d098d263422628c52b18a132863688d00966b09146ee423984722cd2492c6d30fb9232629980890f9226544d688c9124a0b740e18ca10d0d209e31486330c6a001c0d388271346224a709c53319ad384612182a68b5704542d54e0f80360362706c4230d11382e4d587f29c1311ac3844e07895a127c3db4e058f6212843dc4e038e221c24115873492d726044b54e018036036a6ffc1c307fe1a126fec2bd1183266c46049679352259a6fdc7290059215e42b802e9bf317744024d11881234426fbc241057937d6133826505ad37ce1b68df18b7e1fd2429c0291276214a6f7c5c30a0937b61ec84309bd70aa404482f505b6339c2854de980fe0b6a6f3c845105720ac00348ef927623ba426c2910052213445b48ed932623b26f2c25b04b20b5a6f1c7370f2523ae4d288ea9bc31b742b487de9bbf012c082807c9bbb062c0df4ddb93561e4a6ecc01b0ad203626ebc01b08b530360e886350ce50dc63a18745005e30341b84dd58e961fc26b0c5b31ac1374e2f388089ba30f641ff8dcc9b9f03bc0a14dcd8962114a68dc6d30fb1256668d89589b971b743ef4dc9903a13343db4dc7869a041c57e48f3934623ca6e2c6290e8219ca6e1c1e505c925764cd895d0ce537063528cd29b7f07ac1764dbd88361a126ddc36d1b7317343fa4d1f811214c4284495f8cf225744af899b130226c44678d1f0fe536de1c48b269b6b1ef43e48db396360af26d8c5b70c1636be244850487530ed41d44dad90161f5a6d5c52109dd36a634787c716d219da03dc2c9022201ea6d3c37f01360b9a63bc62918ed369636c8cc498eb14d463a498993121f026d1c1ad0cb536865e684329b0b07346c286709b3f1db41c688029b3b0a5c3b687b69b3714d46684d998aa22f1a6cbc3930be220126cac58d07ae11c26c9c6290c562a7a42bc9a310ad36465b982bc9b1f0f3c2384d8d8ce2303c323491b8f82246c2824d8b901220041bd88249b1300bc049885d12ea21c24a9c4ef12a6192a6c3c38b05d9361658b82d696f31a341f4843116f213ba6c1c0b309e136061548b089aff1c4c6bec28f0f350b1e163865e923b266c48e49519336254243bc99b10ed35ce6b989b29af7203c3ed4d7990322f626bbc33f0fb935d640c8bd091ff266c47f48d391ca234a6b9cb150ce135c63f187f2917f1f144cb89a9117e0aa463c4d6f8e6e1c2a6b6c7bd0fe535ae1af83a09ad3099c4164d618fca35826b3c4091acb14143388d63962a24aa6b0c7c51abf2dbc3f84cf78a5233da6aeccf30fe1356e0ef86829ab31cdc38443a987520b926abc35f05c9355635c86829aa726cc6a8c79912ff26044bf4d4f8a5235362048d4b897e10c26a4c6ad0a76351e3e28c3309dd3516237870e9a8706dc35e865e9a831c5469b4d3f8e82102469ecc190fe134ee04482fb19ae0d9467382d89a73002400684e69a6f18ac3244d3585aa19e2699c6770f7e0b5a698c2d916320b5a42dc85b005d34be204850896d72dac3e24d2d81f20382695c38b10092b6e00381c915b534a61bd880497bf2f7c303483982a6181c41c87cc971b249417e8b8c9a4f18344a3c949128d34963dd86769a470c941de4d21982a24fa68fc7bd05ad347646382bc935726ac68dc9ad12f1346603a80da9a2f1f7419288229a2b0cac06c4d138e72344631886709a0b15043568d05097e15043014d0b9a160e82687c35f1005343615482bc9a170d7c39b8802933315144cc4d0983422cea683c5370f89332e3f18cca9a0b20e43e24d03883a1b142a884589a0315443ee4cff8a6e2b2266dc53919b533f603282c099f707343394cf98a6a33de25f8602972707343e086731726262267ac9b1119b266c4664cf3936233c64cd895c99df08cc3874ced936a2e0c2774ceb813e0362674c53f062a1f22673c92d12922342672c37b1005246e49389a9131120de41b891a99c710241f48ce18a0a2c142774999862a054c3e48607107320e44cc4cdf982e13c266ec1a1058524861478200908302240a98507124a210449f8606907b248441e88c5057d336e0a9860699b330544ca4cd78112141a618c92d18621f2a66ac841124a141a666cccd057d334e147879299a30fa42774ccf8b5e180a666cc151179332e39d87f099931cdc3f84cc78d4e313c59e4cc586661f62661cc4f0c91)) (q (ReplayFast.packedGroup 6 0x97c0bf82249f1f06dc32d4f8d851e1abc3cc4f8b9b823e264a7897a9a8318ac7988d409f0f0b647b6836310ad3e163248f838f7e0af209ac13502d53e0623a83ec9eff3cc43234f7d8c5e0aac4424ae783362b9a6abc1c31aad3dee31782ab11753de618f82e49eef2bcc7b74f758bde1de44044f73902a37e27b8c13701513dbe24a812b15b13db616c826305b53dae0f2832904353da602b82ad057d3b5640c8ed49ecf1b547b2c01b08ad2bc63188af09ec71aa43e34f618b8e2fda7afc3f90cb93d763ae86829eb7151c2988a709eb315645ae4f578b8e1fc27aac4d514e53d4e29f806519022c6e58d82be9ea314942834d3d8e8e101469e4f4f903638ea7a6c0bf1e9721ec4974f4990362d727a3c24b05493d162798f439706223a7a0c1690c4131e61838c789e773cec56c4f3f81fe056279ec6a51a81173e43085ce9e773b044324f3987a6128c2124f378c42189c24f84d09a8306846a04b7b96f613ca79ac91109813cce2ef85db006d3cc658588629e5f1d243f94f2d87ca10c2795c843002d3ca631888ba9e4f00a448b4f2585822bbc4254f2387d61c7c748493990a22b6449c85cf15e60f94790c59709dd39f62a18e7c9e3f0a2c3cd4d83925224746c185069e3b0c440a983a086fb0dfc1be4c0b87fe302a78dc7210f253c6631a81c70ce53c5e35d8bf49e2b211c4274f13907e252a77ecefd08613c46301811f0c193c3e25e84810f213c3620085049e17054408086069e13096c1004f079dca055a782c56912653c0e32d86611e031b441fc4eff89aa135c5334d738eaa101c6b98bf69dfb305447d4efb82aa182a77cc6b90fb9104e00984129def1b145f149758ad225d268ac09f0aaa345277ac3c90821104e74c843507b6104a779c60b0972052457a4ef1893a134a777c7270cb13bb6498870e9dd714a425f8cf701fe182a774c4bb0e2e1e42773c013086505560aa8ee590a22232771c60b08f6181a082c1ed0d1101e60f382e48097041402580789cfb004c21a8e7d086d3b8635d8be29dbf3a1c56c4edd802a10d2722c7491c8912ce259840508690df61be80369db704ac2db8ad89db318a4349864a90d721ac0494ed78076141a76ac6cb16c52316462887901793b4e0c98ae8808301042834ed180be13c2767cb1510c52ed62e58bb49d9b125c2824ecb8b9630645fb4eaf8b7a3aba761c8571d862b62764ca070e82280a763c06301813b163608be29d87212c1ef882a9d8318bc316882a9d7f16e42834ebd9d0e3a0a668c8c510f22e0c461890100ca14e400983e919a2317430084369d77392c2108b309d73215c56c885b105e212c74383de9d4b15a47524eb7907a13c275ac865129a1922759c423006d097612e826503f93ac629b87c9132e2ddc42b885b15b2212c74383df105e017c63d43df87be13ba757cbd50c053ab629b87c89d570fa43274ea98aa238e2753ca970e762a52752c6d10fad3a2619d8e889d4715a471c4ea18aa2116a74fc63711093a760a5839e9d37019c15f4e99802610da74bc6b70cb53a5638f84bd0f213a4e315871b0ded390e31587531c853a460d0864e9d1f093c0dd4c7b98f61f22746c63516213a2e3ae86809d1315543ed4e878b3a166c5794b7d80ca2df47414e85897e150c3014e838a72321a740c25910ad39fe391802912e139f61e084129cf71acc5234e798c6e22ea73bc1cb038e2c4273acd5f0f8d12e62c984b90c0539ce32f865904a206ea738c28f073939be04f82e69cdb080c100817703b139ae47988e89cd30a3c65d4e67839a2f02732c28f0f31398e253846e9c6b14844d889b5123a24a471a88849cc32ffc2774e5f984e265272ec74117c233e272dc3d90322197a72cc1ef1caf00340c48b309cab395452c8523148939562908529147d394e5a887f09ca31b2c32d47e186761f82727c6310e9622ec4d787f09c9b12ac2124e4b8d721a02724c19d1095391e24e84ce9c8b0a143cc4e438c922b6438d8af29c831afc3ec4e3f8ac238f619587da9c7715847184e398d8a1f5a71bc48510ad38d64a38505085a180a719c3ef1c5b001c478442d8792122427884ef00be10b423c8e2c9c630cec3ed40f78236010407b80e09c5f0cac3ec4e2d87de23a447988290c6a1042715c8bb135d38a600388f89c4f166c1f584ee9c4b21fc56c4e239c460c4c18489d89c47277418689f694ef29dc180830d13e929de4ec82f713b5299e7118a6714ee170c5344a678b6616e45334e23952229d42d78a829c4317bc70fc5f1006d387624f84a908b1386e1198dc69c3312f425b8af49c2f04ec0794e15862e004c1014e1184ee09ec0c74ce383d21a22658c2331bf61c2a5f9c6c10d012f063188cb0935b1ce437a49a98c56191a4d3c4bf002610d24d2c13f0155268e3de898f8a0e339c16d498d931e26324cdc99b13b60bec4dc499b86220be44de4993938e022450a498f931e29a429989c8932311bc388498f8a5615144e2498d951a29c429689d2931718a445d4931831624c24c4c6af0f8d261e164824f037926062ae89758d8a1f724a4c1a1057924ee2ae89338da21f72498c245037524b65e0839c921b067c59d490b8a46338a46bc68d17e509ae1358e108053235c014400791ae001a424c8d7109100be49d802e920f24ec486485192ea2142419c975106520c64ba883091cf) (q (ReplayFast.packedGroup 6 0x234c4d98d6d1f9d44660d08db29c171cec7058dc092bb07344ae4c4d8b66313288bc3d3084d445649489b11841444e2e18c7ca2231fd4887c1270a0d0a0e141839ca21b408c57a510b86561f72884c2fd05b942661439098a20f0e2c17351058386428a881c3811009440635c87d8a1ff0e54766c18d06992ed604385cd0a0d126624c8ecc90c330545b68bb48ba321842e8412d86d204b287ec6b11823004c1888c10987f0f6461f448b891612643c850fb86ca2c2287cc6ad0f892b3635e8acc99932db466450f78d5e334a87acb6d15c21fd43de8b08a1e71c5466150f18592012403d50ef862a0e7a876c23f073943ae176820d05cd32463e28b1d0c9530262978c91181143a60a3839e9e4f3c9c26150e7907e39a2641c6a31905439625f83e90f223e2432350e399e61fca870c8bb11962c2286fce2b2091101660a8404856720c415950dd81b6036402480aea1b7192c3df82c0a1b311647ca845aa1af0f4c38450af8d7a42ba86ac6d921a70ca43ec50d18e2a1bd22e8c7ed0ba1235617488d505cd432e86582c886ab0d54867c35700594336164865b2197044457d4977906a25da57cc70104a22be46e350c98d8e2dd2863c333066a0072862c2ad15d1321e2938c86a1872d9c3c950c18a62359a641c715190542fe2728d6989c6003a416c10301e5124e45c87e50af215f43fa8493024600f407c8d6881f716042bc812301f620b285ec53b15ad42ee26685570c3942e636190b783c61a0a85ac0370be20e1440250b38ef60e0c40150b1901e2eaa857c6c30e6942b6266881d0c4d42ae3418681082e07ac00750a9a05e0abc41750a78c7e3e0a852c52100ce427c5ff84f091cf119c4738882934b01444d250a385520bc416b50a1897a166c845509f82a21674303509d85ca0ba409e80aa9f37116c7cd8456a13711241fc425b873e0e8c12d9099851a2bd284bc3c10a093af6032815320ca030475e8845003142563f285c30fe1424e2af80d2a12320fc1d1508f84960a9a846c5cd06d21fda845c5b90c052b9e1f583e315cd421e3149085032a097484350898a1212542834195967624340ca50879cee2b640fe823f15e509760e5825d0ce5322e2838c8b017542160cf8195832a2ba2841c32106ea370a840c089017541fe36b8ffca0fb158c71c507b8e6e323a619cc3309e541e60329066a0ef1b643ef4f5990363d6283ac7731fa141ce252846ea0e31dbc401506f8d521f32836c137015541ae2e18ccaa0d31b0c5f550678d560fa45bf8b7aa0cb068c1615063881241862d78504a0bf01fc176505d810e1714283505b8512067c0fe505983422d7a82bc0650585415605382eca02707c413d901296f706845bd87bf1679414e3a58d70a0a30f74316864a9f0b2f3c7c2504f89621152614c07f185141362e18506a097054c05d504780fe411a824c7e50b861fd2823c35f05cd41162d78506a087158c22b4f6b8d8e3daa820c11d023e1fd2137c26f054d40fe1c588090f42201281ac323206940f629287c8a077358c28448d584f207c21b9c8d506e540e615688baa067204c819503782560dba81ac09f17d940ce1c08802a063098c818502583024092818c259073940be15888ba99170514645502d8a4e335a815c28f205312fc3cc5027833a0af26f2cde5073940960bb82bca0470af4810c23d0739215602f8854a03f1d7c412501d8d861a0a80dc2310699406678a8014a02f125433850158a761f22809c2730e15060e0c1889d03ad40461188710a01f09f41ca500d84620e341a6500b85520bc41b1809105b13b4e0ce8ed297772eec3e444058b9610142825009828a034a803c73b1ae1401619e90038d8e1f72800c27706993ffe36c833e907b0194293883d190d33460328cd09ffb158c3eb4ffb90321b5c3ef4b7b83422dea7fcc75110ad36ce17b82a91b661f1a7fbc36d05b204a43fa4ff5807a0382447ccd90a11190e44787c111762e0c463899709e60b0432187ca972b0b6415fcb95057d3fce1e184649fe3234c16d4fef8122141a7f6ccd91c253fae1c288150bc620126a0c6a51a813fa658a899d159d2ebe4328994931307341808baf13113f9e39c863117253f961af85ad10113f8e41f839c9fc311e423d84ee9fbf0e7c07f80fd09e13f764cf8947133a25fc3cc839b0c193f6e1438df50f2534f62e58d3c9fb3175c4024fd78b5e33da7eac1a305793f4e1b58df50fe53f46118870a9f9f0d9416b4fcd89da0b027e5c6a9034233043e34bd190362f427e4c90311c13f1e316862f105133460d08cd105812dee1f48b7b05813f1619e87da9f870a3c0fe4fc18c461f3c30f48c5918a0b02692c1cd1a493efe2048d12999b149c0328ccd19ad3ef646e839c9f77036c06b813102dd3ee663e8d2119f13bc622b8ef108b53ede2908fb582a620dc6434fb387d206844a94fb18d061a2436284249f5f0dec40788049f5b1b743ee4fab80ce3ea61f583e315d12c162908cd7160a3a0a789cf13073d34de0d18d369f4f1cac0164fa5839a18cc16d808f105d1cce01587329f4714247d0cd630ced3e7e0e6808908121a7c0098d1f125624bc41d887b11a6080405f839b05b93e7636b845a9f370f5424e84289f33102c2068b109f270d341278f929f2f149c6494f95879a10a27c9c10706b93e46123834c84bf1e445b387c682ff) (ReplayFast.packedGroup 6 0x1dec01b526987162022933c763052e1eca932c33702d203527fccbe10c110a9613682a48ea71d4c7fc4f2d9fc23cb2931c32317d9223e292888f244537766cf88030ed600da1adc56522ca027c7378ddd18862f721acc35b06b200b2930c1110059497e466888524bb18cc69848db873a236c15e525b86560ca400e52598dba157419487dca4af495c4df82fd1379495e18a8303141d04d631381350c39427684e81dd001d49562ae86d71b5939862c883e91cc2333a929c1ad0cbd49463a58d5d1781493e35c8e4b0d0646dc0c687109e3b0a3c78e4e4d8d063934342524d8e2632e2117c22f006d492e4008803028217841c18036a43f18c490f52498ef6200a3d6c7ad0c41491e35d8c56a48b117c57a52438e164906129873495ef2bdc16b523f8ef220242548688a47b10242e18a42838b0be415781c51f9d48ee3b092398ec600da91bd23713ce1a7454952378d1e1aa44f4523595361aa44f85233956627545288a3b13e215a483b4baf975e40f2918c69d039a2b943e3522f8d821d9c916c41b0d0d48ae54090491575314e3b28c530d02106c5ee52298c521a3c3234ceb864e33aa2d2c5a50059489e18a85330f9948961848acea44714943e252218a5e34ba90fcbaf159d487612781bea4370d3490cc10701e5485e1838f68a42b17ac909c5ed006d3e3e0db90cb1f1d48465a08ae123e21efc16d520f89a21892906c5dd1bf220041c78b270a3a482e27080a89113219c44452098c063c2c79352078d8a115422885690039463e1748685231e1a0a902c803230e0bb26c8c2f30d2618a40d08d910c95480e13d81ee9dfb3bf428452018b4e00b2854c7bd215147fe2948c7ca3fb0d943fb51fba17e47e269dc7bd0b7234ea8fccabb23ef1f945404f1b851a3c6a8fac2fd1a6147ce4b088910a5216e463e51f1839a1a7c33b50778672206483b4d63881214c47df8d630a1547be363868296971b245a551ed814a0bb28f5c1ad1c2147a600580aaa3cf1dec40451e58c421ea430f51e38c5232128f0c6b70d05477e35d8682a3bb09f48edc141006d47663a28792a3af07340e881a48353225c0d451d58afe15e40928ff4a3a71dac40051d18db61ee28e7c62b15ad028e051800ea39b07a401b51cb826e04f41a64097812e003a8e4c4d10c39471e1c78804a38b090c15151c383be086a8e0c1ed0d0546fe2e687f5024e143257cc46d01d603c40168af9001d46f612981bea3770fa48dcc4090d223632667c521199d46de25183d308dd352e35183e90a6a352a8dac6910d1a29328d9c6290ce21a4c34689eca363126c2694ecf9d9e344a7dac5391f6946be086816ea0970194183904a82e305bc0b8810b0036035a8d6c2311b8d46ae088835ca353066c15e51a786520d340c681f0a34b335c4ea51a38a42246c3e0840d0816234c69851a182763b328cfc391233146762f7919b8eea20028ccc7771005465e1c78036a32b1484346840907d212fc77e8c7c995309f43c040bb85e21484154808900ca054c5848ca90175322e154808900ca149c17a8b09119623445bb8879112213c42c78c8a857f0afc58451938bc205041c68036a3230ff422b518f827a2c9a8c6c39323170e4401b518987b2115a8c3c27b006d43ee45a857d01ba0d327f3c6991fcd33461858cd09f3f14c47cf4f53861e3d4a75dc2fb21f533361548ccc9b031ae475d48398a8a20e269bc2f51b011dfe38e8d368efb1df401a877ea1531efc85444138a7a104a872c6a321c9461629f8c9296f71aac5bd4cd18d5633424c4c69d13113e7e17c8f9e9b07149c6c14e4f8fc6393a604c69b1811331e29d8cc69f970c347e54ccd85ea333275dcee11d7520e618a8838a1a318ac86851838a4e4172813c305204d3c8e3528f22896714a4259490d8d26243270ac7e71cf11ace3598e14997b18c465e4fbf8d2e3efa641c62b190542e63b490b8a30314942784f618fca3d828bfc76f0d113e061e18f80a22f128c88b4f71809e3dc28bec457093a116a62bcc57006d45ee3bc8b2f17ba1a12836c04f20d945e65318abb1d7e29ca8bbc87b124545d61958f04a2e71eec3f8505fa0be14228b8c009036601ea614c877114a02fc61481fe9a1b0bc4686516f86ca07348514ca38296328a8b6cb670f9943e62a090f8988b31143c8516b8aaa0cd43ee51698b72332a622cc4512f9459e2858b5117d1459604f831d05d1229e00988a719f93b7e3a28edea1e301ec878800911a9458e2a087c4a2c316f45d9515f8d962d328aec6d322ad456e2de8bf6a2b30cc416451578ac2455619e87dca2a70d9485151519fe2258a8a7c8190fc145364078e3aa29714ac82241bd831606f28a4c2330e15451e5bb84eea28b07741724b1b96361f1a8a1c00900f945064cb8f85929e3e1289fc363073d44f62a287c4a2771d7c4098ce48c8b19141615139801a0ff289bc2a905b544d631781770c9144ce4bb875aa2630e2c172512f8f2642444c250f38d4218ac8794c538eca314a896c41d0d823a2a895c8bd05792f2e16d8bcb03fd44a65ae8e890151449e35580130622054c14784bf0c16250c4a288a511fe25fc1018e990c8a32da892c1a116be249a891c23f07454486241847d0c19447e3148672a23b0cac0554ebf8a423afa7b1c3131ec5446e390884a9adb0be41b286290d2607343398963162a)))) (q (q (ReplayFast.packedGroup 6 0x4fc9bf5381848e063a9bfc1370b194df600f8343042929ae5358cd713994dee01b9371001d4de64048d8f0b1908fe3cc823f0f214dde4e189e11cd228a299ed33d14e2298429389d2a67b4cf452a853313854dd64ce8b1523e14dce20491f09423284463e8a1aa6e3079c176536f9c2242fa945d28b03494db697a81011a8d4dae01b8ce3001d4da60e99367811e3e629b2c1db031d4d8e5318a0b192627529b0c1ab031d4c5e0f082e505da0c9c98b535f8ef6078c3444d8f894e363a9aec08914450126024800ea5730bb417292b9001d4d6e5398aa518fa29429acc2ed05ca0c744d252f785ca003c0f380368ff333cc3fc49c5938a14bc4e047698ed20a6497b4a8d951a274c29c8a6095832b0451c89f4a6af068450543af89c60eba9aad3550e821cec54f535595421d2c5544d859b0a28329a9ccf9144d0ebe1d7935125c136165538a53156a289453a8aaf13e618c42048739055236129a8c65509ae3c0a1d7c4e3075d4d3e115870e875f135c1d75347933a2c5499552fb944a283415492faa68729cc5058a231a6e27521d7c3af07b21a2c1fe83f90d761b5436693470b56168c016934325fe08ac9a6c70b0e1e11ac3c253438b1e0d54977835f06ea137455b8e230f8e26545b6934326974ce45395347875e0ff41fc86cd0daa1aec9a385ab0b4600b49a4c22b0b061c3a9a3c38b25dd48c61809230a68b168c016534394ba29948298a5aa6830c6c164533f955a29445398aa51f7e2aca99ec53f0a4a271299dcc3709dd4ce62928d46a66f0c741645335951e14ac539533387e6003a998c5eb006d4cbe17e87c6a65b33cc8294c4789ca003a562cac5188d4cae5568a23154a399c4f84d8585e63612994d311264f28fc2978a54a64b14bc2928a3ea63f4c7c5325323879e0fe2990cb6915e14c7e529852314e94a5655c8aab149e29c45519053081233cc65e4c73a52a2942623cc4718e52f365e68e98a63b2ab45118a0b14e62a944ea874b1a6e33d43fc4d8d8812363298dc81916b94c661e68424a62f013c0555315955a1d2c5524a698a6a29a2989c0f1001d2b1e0e68af0875f0ebc85f4a39958e28841788a38958f2b045635311a44614ec5205303a6062a6a987ca631a0e2a3a986ca63244629ca985ca4b0a762972984d22314b90ebe26b83aea5fb26c45df92fc9ac729445568aa514e62acc4ea8a230112358a980ca51155a2a945398c09156544e69808a9a875f0ebc00691390caa4c1413c803701de05042c68d8f04660fe438586bb0d9a1e1213cc279260f08b40c75305871a465a981c64726032ab438a8ab298e71fd43f98a6f0e8231ca97fc27d04ea1c2a97eca770f8d4bee4f98ab9141a0c344f98aa7157248c451252f9a5c62aea97bc81d0f692b165628a4f14e214a45464cb394ea2a9c6598a52a4a32aec556925115494bd661987c4a5e7035c06c810b00f94bc63188672a5df2adc5598aad13e2288c55287390c622622976c5eb0b190ebe26b83aea5c71f8c55652df932a2db48b4caad20a62a921d7c3af001a44e436683f8875f135c1d74f0195362a944f88a23141636461548d909b272aec53985b9151d31ce54385b914d529be55a8a6f0b722a2a1d7c3af001a3c0489c45e59b262a543188a92875f135c639868b075e179425285d519de45a2224ca23199a27521d7d2ed18e61a2c26e92e3089210f422386bb0efa11ac1d79169957a2acc55d8ab714e62ab454787c516de45a23beccef0efa12ba1d7c61d0c3e0ebc96f52ed89ae44e2975c62b19214b9e97392eb138614b452c52eb8a42149c4e452e794d2295429c89c498e7135c9738c72a5d30aa416b52e78caa0e2c01a92e30d761b540f98347031d4b961549230a5c700341fc4c738bd60d242c684d718e54b8626b83fca5bf003496ec4d707fa1b4440f4445888a0fe264fcc9f00d14b6e13c8394a5b304dc02780aea5af036c4928020a5ab068418281fea5a71a3c88f92d196d21f1a967c6cd17e94b36187869b0f953b3e0e5874f0ce531ae3188ece8213042463552cb8b5e14ac28252c98ede202294bc1df252d4b1e34086890d7a07ba962c6bd258706b45984c3f92fe24043c88c3f086140660a8815320314b062bc88b513294afe35e86829ce30c4c73852bd84f207ba95dc681161a3aca95cc09906894ade1c985e310114ad679e87151f154ace09d92b1869a091c11a529593e2146e4ea8ab3134e2a3a0f6d2b10bde4acc3ff87fb1c3e07b417692950a36338a959cc8f256217bc3bd8e1ea56313849598809254636fc95852b387220e4c94292b189be003a957c09f0a9e14746fc880107262c9a956c5911d054aae0f082eca5531b2491652a78d4e1f32916c77924594a9604d82eaa03b1d9480e52a3814e49aa94ad05523da49ac94a800ea54314fc29d89c0a0ab0e4c82a529f870e00da94ec42325370e1c1c48036a533461c34252978d7a1a1294ac4210d114a4e8c78c88a3bb12b48ee4ec7829a3b1a948c7730ee200da947c7670ed200da946c7b70f5e0934151528b912e213a944c4df09c2003a943c31b1b854a160f580370ef23832941c10d02d54a064128804a4ff007422c527d806e0e448c38808a4f7087410d8249054d49e63ba8808a4ef042c9395275821a0454939c4d10c3d49c634181ed18ad49be1c891e6a4db1274212526b8ef2) (q (ReplayFast.packedGroup 6 0x34ba02bc0571ced278e0c690128fdf0c3418b89ba8fdb072c78447b5825639da02ec68b00ba1c4c3da87ef1f4e0d545e987ed0daa2adc9ab8abb133a25fc55289f114762acc14787410f251fb65e984dd022a2adc1aa8abb103e2a945288a0b14762acc5398741244a14bc20489951fa2309c2d687ed01d61634380870508d604346e384d10c460d7c56247ef80ba1ed412987308f6b017439386cf0d9a1cb45e9868b0f6a0d542d684dd09ae4be49888aba8f6b0d54345811509ae13743f791688b4b278c9c58aa527424e7a14cc35506a219842d286cf00ba24c4127829910264eec075834d06be0e2c97242a3855227e49b989d8853306ec4988299071a0dec1a4930505464bb43b5849b0f690a660c4834d01d603bc9dd8299006e17ac97d42998eda0a6413f53ab8bd6474a9d0ca51081229ca9cfc99d162a2a944f88a51144618c48f852fb8ed6201a2d2c3510cc24bec12785a4a5f7093c9a24e6792621c2a0dcc1cd1cce0aa458b8fce80bb01740dc90bf19de08cc97d846b0e1606c4016878501d64bfc9c945a58b4a16aa97dccef0466063c235870b04f61e120dccabb06aa06e497d81ad217d4d1e5568d13156506e6345805d268e4d5497c81b9156d4d1e97d824f12620d3497ec10700594bee1a8866083730d7c65987f306ea4bf202ec3510d9e01740dc934715461d8c01b80ef25f64e4c7478660a5f70d7c1c492faa72b265460a935aa70b1d8c01b41b983722ada9a3c661219f06cc85f41b986a24d1c33081b9219d4d1e02e876315461b3436783510d16137433084d713c624c438587371fa20d7c9904fd1932a2db44ce8b150fe61eec9d547638ec63f42994cf9100592a8e23587610e11017655d805d0b5a4be4366868b09ba2a8c97c84d70b5a2a949a39385132a4ca2551caa3149e2aac538874b1aba34429c2c7c5132a2db460a87f10e96292c63e8a6ca6234e844f18995268e2a924f1c7c513c61f1c988830d13f54d1e5b68c150fe21d2c9c2405d89ae017298fc1930556071c42e52df849e00b294ad39f0a6e4e5202ec68b0d9a017426e9169957a3d6a659d2df26ad01765e9805c95730bcc15481cd114d017602e84e50d9a1b3c1a884dd0fde198427181b3001d1fbe3458ab906be1fba55cd29526ae26545b6916915751fbe55c87ef156d2ae63458ab9263e32cc0e193bc8fdf1a2c9ab899516da267458a9169268e4ef40e18aa5178229b49c587ef275d4ef617282ed068a032406287aca68f4d1c9ab52e5954a27c455b8a3b1446282c18992e4a777093c1ae405d97a6168c01682370b1e17dc97c86cd0d9e1a2c5318aa5155a27c455b8abb14a228ec318874b27120c4c3e3853b132e26744ca8f5b16ee2c545b684ff197a3b3c78c90530806101c7b78369105624e402e8c7a86a3135c1a884e307f94ee6098920ea76f16dc58c53b58b0a3e429d8ca59097e28fa32ad3b114d90d4632a84d706a2138c781435189ae0d442c783d90d1613749a553b389c60fe29d8caab267229729d7d2f10cf2102452553ad8c52301a9d5ca7314a2301c5524ad58ebe2b529d4cbd3250135466a88944a6974d2c55b53a784520d321a8c4e306a14e96195937ea73744e45598aad14a2298c54d939b151d4e8e3b680368f5b1eb430f53a195562a8c5278a6114e218c43a5939ca73f28fc2a08a58a73b10242918d64a73718ac39d90e4a70b4e14525539983c209fa9cbd3110f894e5629d8a44a717292c52e8a6d270a33649115385953e29b49858c7ca6f3202c6cf5251a5f249429abce230f8d4d469aa87f0a64300dc975c0ef06994b863be92eaa2332aac54a8a0513d6446450e4ddb99961cec6ed52dd895212b434451cda39a4c1a1a8c35125c1426e1548a1f1e7a276a1a8d35106a1363e55389f314a629d45128a3d1f3e275a6c5c2a91fcd31ae708878096430aa4635435189ae0d441fe477da6ae27c221ec2a91a810d4626b909b06a10ee6559873b15750d4626b938b09ae0d441fc43af92ce1bda1a8c4d70caa0ebc345843d088e1b5436683b909ca003c26e8abd06a22aec5528b2119de4be49778ab70efa1f142d693848efb16343be80ef271d2c8626e8abd157611742c58d8f069a386c11092f9156e4d543e28997155a259c31886fe86a30d442c3858919de4de41a64351900a362c4128d8f0b1a03ac1a843b989ca003c3668655075e1a2c99083b90baa17642c48b21006d0ee6223861f0c3a0ee496e532189ba175c4048d8f19de1634075802d0452063c0e18ab714c62a945598a73155a14949908ac89b1f363c2c5939384660d327adcab715762a945398aad14a21f143188f5aa72300dc0ed9306a7132adc4f88aa514761d2c9c4538f806e079c9835379869608b49bc92ed24254e364d88cf1267d4e2e35d83f8a60f4c1c01b5389862639d29c3ccef001d4dfe9bf80aa9adb2a9454d8ab313e228ec51187411ad939564ec8cfb13e904d63e8832b026929a672a8a4114d229527ecc80d1fb135365528a7315662a3c6a68a50a6974d2c53149e393c6488c4f053758026055a55ccab9155e2a9c4f98a53144a29d431883010a5e10249ba87caa06f125481b40c385ca030c1764f5b8e962da460349c5938a3d6c2998a40a70b26545b693150fe14e0e272937a809f013c0074cb395722abc55387c50c62267458a8cb2a6ff) (ReplayFast.packedGroup 6 0x205488140e79f4e1c042d180e69d270d7c7384e098eea3822073c0e70b193776319863510563e6476d8504935b18c44d64cc7900a09f49eb4c4788162c62536d2b723151e76099813d01b119564ce92248b4b0e0c1c2c385006d0a665318a73190e282a02ecab70caa1b3c366805d0d160a642d685eb0bda179c26b879d188e1bac1aa85a48f3b29b401b42998caa01746638c4705321e749828806998f017432a93ab188f1e9c14c4ac18e4e138c3858233188d29b63b187a71b3d195655b8bd30ca9262e531852514e51bae1c58ddc8cab0d5402e86eb0caa17b42f593a32791195602e93850bca1a2c32a86db155a40fc4c5465589ae13749c285e50d1615cc56085f70caa29b454d4a9f8e6e49a2536ca51264e265c9a5894f14c64e2c749853b07d21c749b689368cab179454a8a9f140a29749858a4b14da3c2466383e90812265c4ce81a30caa4db45bb89011e5a24da560c68b09ae45a44ca8c15133a2c544cb894f09ba4e142f28aad27aa29ca375c3550dd5243638e890c8dd7017437585e70b5a20449c285e50f121a2c26b8abd0f8a265c4ce8995133e253c5e78b15182a251c560842b0db6388c5568aa5153628ec5318a8f141629cc74989f125c233743bf8b5309da4822560d3950f891bae1aa8a9b00ba4e143d08ac10db61a2c93491190bca4d5c4ce8b150dd6265a4c5d357133a2c544cb8a9b0dd72a945058a2313e20aa467d8fcb0dd6262a560c35515814f569ea8a8e85a719dc1698864958301743d09269270a17943458ac1155a137454d8a0b0f8e265c5528a5114e6288c15493d911754d2e5318a5107d24d2a9e9ca3b151e288c53993d313a94f664ce8b15081219dc9d6874d132a30544cb894f0dd6488432383dd16314f5e1c98036a7ab2a94531853716a62a6c6558a5127164d6c2048c0707d21c742dd867704ca4db457a53d382a642029e8c33707794e1602e93850f4e367c3af921510014f3e1c693cd9c36003a9e5cc7d15494f2640193c5871a4f129c2d3c900ba00b407590bf270a0e3c9c953c980ba1d7c9e3c22b0e154f161c793c3a75600da9e0c5e71001096658a897f0e8a447c12c87929e231d143c68f1115b12b9e02f8ae6a77f18a459d8ae70c8d4ef642488f08a8b151429f8a58a73f01fc06c4f6f89ba3dba84ec565066201c40b28e0080bb017455d4937805224dc2cf4f6f89c6139484e405d97a60172792c2f719310c5e119818e80bb135c552805d15360d5418b8ab70d1618a453184e509ba29cc9118997133a253c5e78b151ede1ef455992e311ae37142718a3b1d26282c20581c3001e0c240ba8233031e3f5474d81911e493dbe3149223133a2c544cb899516da22ec5598a3b14161d0446b8f7b055a1fcc3f8840b10560d9c7b7534d979e343218bc31715753d6e46982dc992f05fc64b4dd58fc63752627c845272d0c5e55b868b062e1b6c62784dd14a229cc2978f5a989f135c55b805d062e0d545528a9b0dd21b6c3c4868b0c5229445318c4f141614ec1f48cc703464d342418723273e25ba9d7c2bb09e5478e88f82630fe5313e5288a6323c614ec627538595464e129cfd36d10a54e5e00a8436a7172a6c8f1caa514a2478c5315389a68a04343115373822600b29a6ca5114c614ec1f48d46a64f4e5c99387c4862f0c5c55b532b8eaa1034338531182020b0a18bc4d7062d4c2626e8d9280df01bc0074317954a017454d831713e14bee48884c2a5db28ec4b6c35914150c5e18b868b12da4a865e98a3a92db1e244b68a62a06f0d54505496d8c521ba41aa896d1415047e08f839e9d3b072c3ab911e9d27298c1f5934b10bf120c323474b95e63a7456c41bd848a06f218bcaad062e2a9238dc1510c191b962488ff2862f1c6c02e86e50d1640dc4f885e51d26217c189874b0fc61fc44d88cf1177e4cac18b8a3a90bf0c4c51d885f12b6265c95087c490bf0c4c1808a3b056a17942b9885f14460c5e26b8316a54332f42808a732656135418b485f933a265458a8b6d178232f4829849512ce071c0e681cb0e96217a749c7c7132a2db4829899d162a32f44cb874b25a6071c0e681cb0fc639d415a8573092a259c42fc7e31ede22bc45d885f004e0894749485f91ca22bc42f503780ba2a6a4b6c1a1061a1f1c4cb894f0c960f8c7e58481133a2c5441d825d134220fc4ca8b6d179e4a843aa896d06d243b481b87230f7a25bc74d885292db0c3442b896d0e46008c7ea82ad210d40de876872312da40dc42b52a183420c343e38997129e192c1f18bcf25421ef415e52a1861a1f1c4ce8b150ce219cc4ca8b6d132e39d43f98495025640e473b5037a0820e7a591c12f0207040c0b5485f90be000c23286f50dfe1c740bf471b80ba1a2c97c871b072e2a9454d8aad13e24c54505830d0f8e39d4969899d132a072c0e68b1516da2c8c65e4cb391e20fb2591d03720a51c6e97c805d0bca1a2c2b98cb326ae265c4ce894f12ce2c545528a9b155a28ec4f89389262a282c5e08cbd0efa0d9c3bf8fcb092a3dbc325871b115e23941e0817f08ca2c8a1adc1a109da0b0a18cd2a11386151c51f4317863227c4987930d062e0d6c4ea5169a52a1f12865c0330bb236527e8c099001d3c269848a6c8ca7194c8654edd8c6619c24f1d01313c6079c9a64b0f8e262c3a69ac8471db92b1629784091a6a))) (q (ReplayFast.packedGroup 6 0x468e0779393217d45562b490c58dba45527bec77704624f3c23687109e3711ac3ba8b2d217d2e5631485210d1a3594206894312fa26c4850940f211a215c78d884a8ec31a3431487f11362254448e8f7d110a4c7471390c48deb282c5ca944d15762a6c37a92e308d61d8459691fa8deb28ec5318a8f14e6364c8528aa50c52148455d84850ae6468c9ec859b09ca469c98a8aad0fe2393c4d889af05560ab449489670de9469e235876109c62cb4007510d85ce469c1764b95941651345398abb151e2a945318a3b1536364ca2987bd25c62e5451184e309ca003c94d8e1b24724e4a5cad0a50a421e241b282f12876166c27284e3001e05d49b488dd1362503c3fb8755172a0e7ca1e814b117a44329b4c2f1119a24a480590a305b24da4282543b85e20d94290890b2876250c4d886032832503c3fb875510ae24442618fe112322b84a1e80031a6150ee48e88cd12523b4480590a30a0a074ca1d545394c62a3c51d8a731b26429455286291576468c9ec84e528a626c4a058aad28a235a2a29ca630b3618a45398521123a23044948f7d110a45e428282ad00fe102c414884b25360b9c177832b20ca13b49b153d99b262a3c53993d912160caca278a50a47303bc91c54518fea1fc41af87371c35513e2b486d70fb951369bc880b2756484c4059379232f465c40246f58a0a102c4178909109e119438e86f4a34729cc5478aa514c628ec5118d9306ca0bc415491a2a89711b4119800e9267158c49954498f321c7c2605447836e4fec10f821b04da07d2a22c69913e1510e4ad91f0a8830e44a18543f8d1a37044ac8cfaa87b2b8460a900b21461414a1dc1d11f31372e19c8dcaa8732d44a1154378d2e301a9f1c33927c5509e14b9426a86b1eec55d8ab31a7e2942716c3ef010638b28ccc38323313fee19d85691ff550ce1c1943190161db4401542f8e724392a16c33d1a3550ae36e90d2a8531b5c2b48daca84f1b643d854258b1e4d142788ed1046e2baaa0dc0670b3a13c29e0ce27263a2bcc74393a380ce13c298ec72103462cea0cac693032949f6971931c9f4b18d47d24ac58d362b12730c0a724f9382e2908e608fab1c5470541358faa04d286fc7e521bd449e2a19126857f0aa415f52b380124e8a8cac14125652b1e34c8ac690ab0ab442a50878f12465213ac76f278241c45f388010be22f74344803704ea46dc3884ebd8d26421a721c3071d791d463a88e429c171f8c705492d85e224b260ec52918390a8e3df82a2a71300ac9c44135864a04d2796c5231e59229e18588a69f7314d47dc4ecb881a3b2aa0ac52128350966346825883730c140dc531780624c5a99dc5252675490e1199242a56700c49595277822649da96bcf0525ad2be63828af8a423073490850a58b3a4292850c52121414e0e31a941481cf17640734e9d8d263a72966c4e3270541e629e9078a58b00349624ecf8c623b3a2a3c54725992e463f28b90a09714e48254ccf8b22333a629c6c118a534ee2968d3aa847148c63e53cf8eee4f3a8cac66323294c7e31a931ea7e7205492552af8d1e1f2a831c5dd255d3fce294906294730e5c9f946e588ea1b924e2c2b5147126963e189c4905b11d47f9412f825e20b228bc51713490f3e1e7846e967f094c59f542195e6212c56c94151051507e78783eea83b019c2ce9180a837019c2ce8eb6a7bb052c2ff93dca83316eca0bc14b0c0d50563a281cf0ce5504e3a290310ce550463a18ad8a81f0d9c3ab87f6a81b1d3c0e992f0a81716e46ea4aa38e4e2a8aa04c4e509c6501c0d6800ea80f138c598504f87fe413a535c9ff137627d40448ebe943729ac50d540589461162a01c5550fb9439638a90e4a8031ee470284ce962f2c5c33c53ff8d3e27c29fed3fd0d3e1a5c4f653fd949a1a644ef53fb836643329fcc80f0fb10afe03282f5057d4fd62b393f49eb728cc5158a0f137e289c7ad89dc99270194293891d1182324c72d82c2a7ef159c88541038c46040c2c64eed8e4e196432d93231dd94fd619e87dea7e74f8417d89baa7e320ec0fe53ef9b5a202c717856ca7db06cc59853eb866a3c129f4c33d1e091f8640d85670fc14f9e18f87d8a7cb0ffc2588450a0f30c2c83c53e38542087410f818924394f8617882f5137d4f7e5528ab30d1a15542b48b78a7bb3e6428253db801a06fa9ecca731b2628ec9ebcfb713a94f5631483e927354f266c9935aa75b280438a8a04a1e30c7c87853a3814a235271ec5691c794e6e7a184eea72b2abc38a8dc11f122cea9c5c28f11b54e16179830b137924b649690a29f932acc1478a8f13aa146c7e48cba9b1b2acc54d8a5114e64d046c6534ba7362aea9a0cab30e822aea14cc29913a94c9e1978d7aa32b4d5439c8aae9eb710240e68f5aa3172d1c5d681c306be4cb45784edf866a159c038816525ad012602489869b1b0fa429193ad1b1a256c390871f23152de65478a730a4218a45598a5107d2102425f91951a9a2de42db85bb11fa23ec4a78b41167a191c9d682411dbd4c2e40791029eb7347c04482ff1eb624ba970c5671c794ade2d1807ca4130624007518b96ee13bc8c584f2986f149461b9180a317040449b516985e62822573c06715cd2e56047805f172944660db9340942f285c50989f51d0626f242fc47f10bd40fe18e80aa9e1300cc01887809db7) (q (ReplayFast.packedGroup 6 0x7ec3c48d4d008e27fc50685210b723afc8ff850500fe27e41ff86d1016a1a644ec817114d6208ca1540b5925227fc2dc91ff13f21e2467888cd0c76038c4ec80b5137645d44fa8e5505f207343df8fce816b33c478c828f0a4224a42dc8505081610348ff8ebf114a24740a9831101062ed46a88e771c66080405a84f281c724a44ff85b923fe27e436885210a0a0ffc75f807f02e234c45354047951e07ec02386970d32298c6a68929119a21dc48e817f0c76148407189f30b721414206840b08ca1ad46848065060e054c1e2cc871f2e03042cd935c81c7298c494852103f6011c34b868b0f1235340bf83c501c613b42dc8ebf0a0a01fc1ff940902e30cf400d85691bb211640b8803309a513b652991751449038e29082a905e2038c9f48a52878b298c29081fb1a9a1e244948e2c81c724a446685b91f9e199c2824047951e33c44778a6303f63534494817f0c7615cc29084ed18ba34240238409284634bc33c85b70b7201fc0e18b1916f22892023c63b18ba3424290891d283633c447788a5008e1ad40718305051e3c642cd83c510e22bbc27948ef88163b72438c8431096005c0ce8202878b33c4460863b078a0fbc47788f1055a409c01440e399e21ad478c828f060a24a4290891d114a18ec2778ed1078a349c41488310296210c4388017012608048448e76808f148448e941b19e2233431d82a920163034845859b008e13cc02f93030552038c4f9508b8c7631746848521123a33c42778ed1078a23bc25e8f0f2606260c4f98947211531764948521123a33c443b8065060e054c643904b1f2e03042cd8083078a47eca118c5d0b7227ca8fdd35d1e3238ca684c9d7137216e468444ed82fe298c6a6852123f64942071c5b906ca4da2023ccf1181a0f1427683ef1c6623a4047804710fa038a928c1f70a4233c44948877123a18ec9288065060e054c6438f97210203042cd83c526ba508c2dc8d3114494d7600c93bd07dd49462908929119a275c2dc8505081a102c2328e439a6226f2716c823279227548bc942b26b935366a68a0a934f10244d34d27905223a4719941f097a349c4c14d4d82fe07ec3c4887714c62a3c2908d4d0d321a5c4f88a5127d225926a6ca8f0a42233431d8d4d13e20c147168e4314464c0c0e68f6f811e44da721c92907160cac8ba82e714a201fc6974e2d99e23c642908877123a275414c936300ca054c825859b078a31747164d4d951e1484678892911fe21dc4b2833d27d229449ad8d4d081234bc2db83c50cf22c64545c1c32262288a4b2ca8f13aa0194183904b27a601fc1c58bb091df18ec7198f19181a1ad64ef917513b50f1620583c50ce107ee5058e4315162a3c0bf8a630d6a1a7c29091fb0c7624a4290891d060a230443b91791b26275414c93630106425c03281530b360fbc06088e903f620a41558cfc8d6b2a3c29091fb0c761f0c2908929123a364c14c936323fe425c2cd86b507de23bc4b24e439516298c0bf8f6f1c863bb63458ab313e24de4405869f27561f645288037285217b419f8cc71649287e8838a1e9517282c5478a63151605fc29091fb1dd93e2e3658eee9ddb298c2908a8b1f1605fc494891d156645e46c989d526c627c436580870106141484b83d9081a39dc777925095173dbc0bf8f8b19e22a2c55986cb28523bb45288d119a222ab2981ccf11e3223340e6900b0cf2428c91cc3611f31324e075834c951705fc53192e724722a2c4e486cb192548e643b8ab313aa4de44058065060e412c9d593d300fe00dc1c591c781de44327c5ca0b1f1605fc53191c7151e14848fdc929119a2aec6c993c90a0a45d4206840b08ca288a8e3ca631f1605fc36991c71392324e1838c92a38f4b9c3698929123a2acc8bc8d9313aa4d8c03f808907b2288c7778b8b038649427c5ca6302fe390c7b7d44d140d3d2e2f691c69c87390ca16880b1565390e43b92e7156627544058065060e43549e94e3d8b7247f26a8c4bd1aa23b8a698c3291edd34261478699060a4294290891d118224a467885051e32102c68489b3136a26dc4bf8947107e1e643c990a11a6243b4891902706ce0ab49ee4d3190a6212c4b788290e4a0ab47274d09881a1484846940f0fe23e6456c87bd1da2409c7434c0f829e181a1cdc9b112fa250c1cd860a972b0f04325439b8fee0e6c3cc4b7986560ba238dc71b15e52bb64a78b7727811d86290904b1e96141a12ec7410dea1c7c14783050d1a18a44a888a519e2192c12e88d726563c641e083ed11d2215c4148369055a236a37acf8b1a111196154836505e234c20bfca0b0dea05fc547882314e62a945318a3b26822a6c5598abb1b261484314868d214a2de46b28b95081a102c460892919e21d848bc8dc50f7a01fc58c81c3144638f4a1582e913aa1df41778cfc82ff1bd42b98a73151e2a945318a3b15362acc29086290d1a2de48fd8aad2272390c39c896912fa3a543c98791051a0a1c25b8aed0b7642946b288530052102c459890f08ca1be4112817f000219cc60793be95db12dc39c868d0c52148456c8e19115e239403390a528362bb437289190df22d040bf8af0a3f73c6c8d34e4399e2230443b891d12a210ac54d8aa515661a343148a8f0a422ab49818f3d1a260f644f88e4307fe1b744ea93df1ec9469e98291a3006e3df67be80f12019) (ReplayFast.packedGroup 6 0x377607790ca9ad700cc01887851ad6056c7d393c7005901f601980470ace057c6b58d7f004237743ce813d066a034c93b84e500f937760238dcf81de3e449a290ca9aff0cf44924d6b806600c43c284d10c3e168c9a28fa7278d359e0778031071244341a68f9109ca026c9a2937f2896432a6a8c02b0e6935365058a230552282c51189d505ea33f269ac33910321b643ec4d318aa23eb20f0c29703c20872684caa5153618a46844d2f8db23252668caa5141628ec4f8916f144528c65528a3b13e2294498a8aad14461a7c67d8365265906e65528a3b13e2294434f81b8944f283c51389bf13ba28c44fb82a919a1349e53189d514162a6c4f8907914a1346e5318a9b14a20fa47804d098d222cf265dc065018128fe65d8a3f0a72270265dc5350a86270a64cc15313a9325619e9402990f134c22c4c5d8da60ccca234c4986523eb24f4d3fd154227a43588a4883732ab45058aa513e206e45114c238652346a5bcc6dd0fad2bbe5568a0b14762acc95a89f0814b02940074ac186ca2a8a553caa7147a2a7455a89f3155e421c34692b5272a28340c890f095474cb465e4a8b85e20be44ec4a6fa75a281a535c2f11931287e11989e319de1c2c172846b04fa1e124bbc25103812586138821c91fb094c1ae48c3813e31223fbc24f0381011e26e804682db04340b647e99e863a0a224c4491415011e5e980468ec303ac7d3475986763c1235ad3ab0c033d2c01b45ff901636922feca3b155a288c4f88739287d1676158882e89db35b455d439b80561cc20bfc1b3062d011e1aa804681771b4c1998f8e808f011c53940b58d2e40a2023caa5151e28ec0bf804714c602ec05a41fb8c0612340b8c9770eb102ee39b80bb15664de44058b252756484a05dca0b0fd6148439b85730e721d143a18aad03f6288c15482f101762334494900b106a1fa492f88850cd2377404785088177282c55681fb144602ec4ea82f11efa1fac290857311ba250c4be84ed2832216c41a88470fd205c435a89f1051e0e6c2d6880906be0e3c1d080370bfe35fc704439b8a423ee43fb860282e302ec17882a90a4207dc0b8839b002a102434b84bf0b5a10d440488fd11f60d7c45d8ae124b913b646e8a0b0176275417882a90b361674276839b0d6a27c414781cd192a2b647439027033a4fc4461439b928607dc0b88697097e0e6a276c5ad0b7617f440490991ad50e6e20485212846182c495814b120234d442d40bb811202ec7f2876083f70e2c27280cf89c64f3205ac17f008e1cdc9a08abb15824c52023ca3b151e282c0bf81fb016a011c4be8a63073613b435a82f1055210244f88f9f039a40ac4ea8679156625844b186cb1b5a4de4405889111a64eac3ec942305ae00dc06480cf0b5a0d7c6e744ed885613b4345869f27fa4fbc4ed44ed885627c4511902b09da2aca1cdc17f03f602d40238a6307361ad416589f114a21b443008ab3101650a441ec33f0fb1180617882a912fa2374669828f192a1e64300883d0fef12dc25e82f1051e32541549415073a0d8442b8a1f1c3118062ce86012246199c70c439b82fe07ec05a804711ba0e6a35ad4451dd913b636593ee873727c45118965071627547348ab3101620142f686ea83f7282c05a8a63008e26c40fd8abb27fe29aa0fdca63016a011c4d8817f03f626c44b28abb09da27c434c839a89db16e43f887f725c62acc51189d506be1c9c55187630ec200dc03f91c6873726c44be894311ba13b435a85211362250c46e85b9211a42841cd90a513e2275425b909919751ad64f98e6913ad13b631d80b10d6a13b41828cd3051e16e4a05908d0fe2503c8508799214a1ef425b802f10ae25bc3928a1fa04e308c438466786c20a1c1d040b5941605fc05a842b01c71b4ca0440b5816a298c0bf81710cce038c4ea46679a62288a071c153060e0194290808921021d844398ae1182a14243338503226d02d60bf86d314c6011c4d8897d016a10ac50f856d18ba36b449283290da614840718a6f1445287e20486d30a420cf462e942d1016287c48c8b41182a309c477867915de2a2a50fc4090a42506c50f8a6f12c2258c481889111a63cb4a11900b0b6e0f145594a6f88121484477867916f214844958a6f1565287e290941b08122a2c4b0890311223cb4a1185090b6e16ec03f8a1f078b12fc1e24a8b88122a2c33c4c5d94d62aea5bcd42315df4edc2844a6f897e30fa535c5210b7245cc6b340b582fe298c023894312fa26c40b880b492cb288c8ba8a50878b42643cc41fb9576364c8fe4171a7d2294205ac1f70a4202d40fd8065060e054c0b8891912462d0443d88c711de412c06080830032210c4148635055619cc0bb8cfc82e307ec0a9830700ca07dc290863b02e224ac4978b1510f623bc1e241fb93ae16e43fb83651c8505c629081f70c762754032830702a6321c7cb859b07b207ec6d8817112c221e4060801926ba211484b8e870bf608fc537417182a60c1c03281f70a4218ec477935d07de03044788875179e05c46988a250b722ed4a07883483f73e2c55d940b155905c61548c78816b148405a8171125d02d629080b5124605c643d8964816b148405a80e392c221e44b240b5a89a148431d88ef1a62275418381531f2e2acc4b28a231b62507c43982a9011223a45708f86808f28ec4948a6302fe))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c37a8aa685bf0e241c3803709c611ac30d84e5217e0b7c9c3823312ee063a3b0c04700fa1c142b18c49003a02641c3838906be1b4449982df0ec22a9455d8ab3155a00dc4f884c70d3211641ff8aa28ec3138c2728f9b006e003c2358233031e195c677470580fa011c2b18c4901320e1c1c49175065600dc30d87048deb44e49aa85848c3711ac85f8b2d143e1cdc3898585954a2a6c5598a3b14161bd44f844ed855238aa078c5630dba006c9fa833d21b2186c86e409981e202641a4cabb144628ec1b2876081e302642c2807d09da011c2b190c481331614023807d0ac631241a4809901e22a9c9aa80f1008e158c62485d595de2a6a078c031006a08c4271834d01e2363a04cc32b05ce01e404c8d688693158c1a48d67006e175426384e5015644340758b2306ba4ed430f43498ac6312419582e505ce359c0f88099069203ac47e89e30e0b2a6c55d935515dd161603e86d114ea324c53a8787008e01f436887050b0a07cc2728d6a8b0b13946b38563015644349668b230b0a1624263861e8e0b1c140234a7580fa1b4453a8da309ca00c401a8ddd001e076c0d693069bbb0fcc6e7c6591b1a1cc26d1d0bf1b0b47ac70d4a7580fa011c36887050736368c85f439b873623f2382d1a3006e17543824787808e01f4368878714ea324e64980f11a19324e6c2822d069a324c07588fd0cb536169998e7294eb45d40f986d114ea00dc2ea84e51ad61c1623587050b462b049a24d6b9ad6197c32c839b277535ae1f9800f1926196c9c08730992724c464993ba94eb468c6e74787a2ea1b44023856300360cf43c3803109ca02bc9794787a4f607d40d6908f043d0eee40b829f268a188c1dd87d880fb2f4c03e4611902e1b649f193f5003d01f61aa807c836b41b41a6407d8c2206d468d804700fa06d4308881725c2349a399c73311f918565398a63154a2a6c8dd8a508c2301f402388170db24fd400f86150baa176401b82970f0e0ccc3ef821d0c2209ec3db478780fa011c40b90d50db24fd430a85d50bb200dc00f8787052e1b6440b87d70c2220f43db4615808e01f440b86d927ea007c30a829714ea0ccc10e81db217d29d603e8047102e1b649fa90d50f0e01f430a8d0d01d623f414b8047102e1b649fa801f14e934366b5834c94eb509c41ec031006a09dc8c3834d043203ac9dd461586aa011c03e88170db24fd430a8037099634342d19345053a23f47024615808e01f430a804700fa205c36c93f521aa1e1e1af8a230ec329cc5318a0b057e275230ac0ef102e1b649fa90d509ca468c05681430c2a1f5a0dac04700fa1d840da878706aa20f23c3c0470f0e01f2309c00d1ce506d603e80470ec206d42ec85d5102e1b2c9fa801f18ba00dc30985ad1b0a299453a8a25141a33344eb4d859476288c1b2927c8c271c9c3b141b580fa1b2c02388170c2606d426587871a1a168c9a2872d04963812686d2830c4506d6023807d0c261d840da83551a1935ae272822d1ad134363c3883d8d96205c41e47878d96205c2b387d6836b011c68686cb102e4fd400f8037036a168c0758d94836b0a5c365872d005a509c0da91870431184e3658047102e00cc01887d71a1a37743c385a30c261cb43d74d0da7663e2a3b0c07d008e205c9708761008e01f440b8c2325c21b2c6b38d0d006a132c94684a70206168c9a2872d0f7209245994d0d808e01f46b3881725c24a7c57fc4e501564b3203ecbd300f92b061158fa70e1d28c62b38fc50dc61f5a071c8bd1a1901f6023807d0bb216b40718ac11462358a560c0e3008e01f43b0c5d90baa145c94d92cc81c7011c03e876101c617642ea832b006e0e1c03c90be8ec3011c03e85d90ec228c627184e50b12161c0078b2d201e4e4a3b0c04700fa175427284e30b1235aa03ecbd300f91c1627184e5270e1d842c640e394e62a9455d8ab314a228ec5568ac1144501f602385f70ae601f40714349869a08b40c6910d223a0b92129c46b253501f603e835f0e0a4be49c68abb03734d543f9407d808e01f405dd3b5268901f6382807d01760d7c85f8253072a09e40d981ad13d206e46c24253808e42fc271929b06921634991849b04a600ac0d88f0306aa23f2129c02d0e6219640868fc08177138c272870500fa094c0078aff01d6138c05d93bb11fa3c0a05dc0bb15762a94556863114612bfe2c68f91069a4c8c0c587310cc1094e27184e515fe03ac6b4802d07f206c412986609b1f4bdc9bd832b20d92bfe27280470b1a0d3485f822d0316063401b910d280e0b9424d80ab018a3f02560c4090d2e2b02382c0470e0a168c9a28fa726911c1627284e30e0a03ac2c58fa7270d1c1602384e307f2139403e858d08d613446b5870506be4b6c1ca823125fe42fc0c78fa7035a043430f85671db91c169c983551f220d343828afe9ad74a6c6b54d8d8cbe094432c407d808e17dc2b9807d01c7038c5314c2fa6aa30ba0adc133006649ca071caa5153646d46c68aa480fb011c6b3807d02b6038c97c8eed06be38246c793551c593bb607784e5015a050c30ac6152195038e0238d6700fa038c8d1835f1dbb3d6c721ca73154a29444ea89f11f3e288a6b5d393001d056e0238d6700fa35ac97c8e091b1e4d540ad835f1c5b4e343f9415b9ace03bc27280ad0286056c9944e098da637749a281b5280d) (ReplayFast.packedGroup 6 0xe9685f807d019e056c1a881df03d606241a483550736196a1bccaff14bd03c61af80f08423254432682bb1109056e54590be819f01ec03e80cf0d7e205c85f8009001a31a401b80ef09ba1f643eb85630ace186c212868511c606341a683a514e9033e03d807d02b642fc00684dd019e206c5d582110d721b142128379239a0d3c3fb4379801a002401883790f062a9a108cd690fae158c21240cf89ba42fc006807d04221b14212815b0d721b1c06791cd00621e0c65f8348819f137485f800d00fa0844362842502b600240c48689019e352a108c07d00f6137485f800d02b635a421285630fba10ec1aa82ef001a35a4212800904221fdc8e680310f062bbc855835f0c2908460ef91ef0f0609c470880cf042220f221dc07b0ac60d541cd865b0cb206c49dd8439268a043430f43a79d4e2a721a4cabb144628ec1b280f082b701f485f8009001a0d2436284dd084a30bc03e807b217e0d2426e86c50d720e9c006800906aa056a1a4c07d00f642fc1d384dd19260e241bc843b0b060d5403e8c93026604f41af800d0012056c2b187dd05de0d2430acab3144627c45058a9b14761df4154938a869337641a4415b826604f403e861b0042349c2b3815b256e034a2c1c07d074e324c09984dd001a00244bb80e70ac633bc32d86590b06062430f84390d0910ee1d38c93026613740068b2d0d021a0c9218583084a062432f85630872187a1d3d1a3183101ee03e843b0d7e01ec85f800d18d21854019876718820d4462b868103d649b41ca8819074e1eda30ac07b087601f435f8c9301de18546c74da39b0a298a6c7c5ab1b29185685f843b00fa1afc03d835f06aa1d747458a8b0d060ffc649929b03860de426e86149b0b2a3c2908a728c2b29cc5478a630a42364c5118a0b1476141467390a2887710ec03d835f00fa42fc6c28a8b1b1e1ae430a4d8f80fa2a2c97c84dd006a00cc1a881df03120d3c6d1934b0836315c39b84a1240e0f646c78ddd867625d26d1d2f909ba01f4a03865f248e1d641ec87371b1f2aec97387f3136224749b14a8b88d62a2a6c2d0bf087600d4019807b00fa0e540f58a3d06a21ae4362934b15171dc45964a3d894e128c65f444986f20ddc01b443b80fa10ec35c86c5269601f421d86b90d8e42fc11992430cfe063c1278355038110ee03d90bf001a0d7c03e8c9306f2208c26e87d70892033c6b48683084a10ec0ef81890cbe03c2224c07d19260de4018929b06be423c411807d0fae147c26e800d06aa361492187371b1e0ffc2128569147a11245454d8f8d0a2ca40e18ab3144627c451d892d141536163ec87d7001a00244bb8ea5067e2ca40ef81ad08860862649c9e317ba2c9c34140cf84fa1e0a03dc4dd019e139403e86bf00f600cc01a876706a2315c340841f001e386c0f58bd307fe2aec97c8a6902e52aa65348a9b09e60fa452841739b262a3c5398a3b14464454282407b97a6139403e86bf217e00346348aef006e1d740778f91069a062c0c68685084a01ec08a8d9480f70d747bc807b066a02b40b9814280f7513c03d4a1f95122aa450f8a948c2b1b149a5443d95362acc51189f1087a282a067cbd3019d11266c9844914e5033e26e8c93006a00cc30a807d019e1b1420d8c57094242fc0068b2907fa481a496c28f1259033e30a807d1926033c9a54d6b94020aa450c4d6783d632fc6df82e5094e4e92067c4e50ee2033a649c4e5104601f46498d670d8a1f646b48417001e2bbc3c1936f1a1a03ac16293ba9ad31a14340827b0f05359e6b384e30849359e64984e509c6352e03e800f154e1e0c686936f01d64b7a649c4e500fa468c271800f1833306470d4c2fa6d630663b9803695ff1cec52e4aef8d0607a40c69320954f1a249b5818d25d5289e5138a2e947b28a45158a2f147a27dc50789bf0b723332545ca5514b2299450985b915152a8e1948dc29517306471e4a1f9a96292a4f1c685230e1a0230dc4251652003a30ac4dd00fa1ae441187d90c360d4430a841b1d4a42fc59481eb14e9185603e86b90c29186e03e86b910461f6427289e31d4a186c50f8a7586aa0cfa50fc4e50d722bfc855803123461e0a30dc5ab143e3654077861a943f13948d184e3006e361400749e380fa1ae42718977884a040c598472f894e128c340461589ca138c904940686a31a0c255868482074824342407d80fa011c2eb8fd9071e20344008b271f5e040c2b187d70fb61b4436b9305098e1dd430e86250e5e168c1a8816b019a114a081c07d289a011c03e8103101a3f6426e85d710021cdc982877522721852081c04700fa3f644068355278a011c03e85d71fb20e3c7d7880d100225dc2b393050eea129c2508103268a138c85f83f903620e6c33049778bae3f641c5838d101a20043eb86d303e64c14250861d268a42fc0d893808133205c36c93f480fb13745e9804700fa158c04c8817178d1f5609986248f0f18c437b47618d32334a16fd2f9154a2aec5598a3b13e2288c5568c2f19e62b1a078cabb15362acc51d89f10faa2ab204cc35505be02641af80f10e0b2a9455d8ab31476288c5058cd113e24d0454582a9119e1a640e68b150ce61eec5a740f1808e01f416f809901e20d2237ac031006a186e85f81ad272103c62b1801b067a1e741ca803501e10b7e04c804700fa158c62487050ec2)) (q (ReplayFast.packedGroup 6 0x1e24122c8250b122f940bb8600846b091411a4187a07a265460a85b70522265c5bb89a1107e267c4a38ae1133a2c545e78631055250745d785bb0de6061c0e882d520463ac20c3c2a90cee140c0c345b7881a16da2fdc7c5133a25fc39c8631132a305458a8b5311de2bc460489970522074c58c8ad91ea222542fd871521e62bb47e45213851a1c643c95207a1320e728fdc7930f223f8484c51d785522eba8e6c1d3223d471e0f292be9f831c6414587929f2b215c414808f211116de2db8504989722ec625428385061d2a7a5c1df06a1374e1f492f495332a645588a970d4e293254ccdd31532293a56eca5915ba2a120bbc4d702b605da6e9c6a11e9505de0bb838d1f2a1db46e98a729f2b16241c693a882ef05dc55b4f7d866227522ddc88f0cde0b6a0bbc589071a16ec8d18177154a1a54559417789ae16248d18f7d071a3fbc0bb863b09fe2af412a91c7151e3e545528ab30f8a265460a899d162a18c45a987391812344c4778fc0a38f16241c6839725013f063e28995182a267458a897f0bf63f04283417789fe2af412a8abf154a2a3c8e38397155a2acc3e2899d162a1ce457881771535471e1c692809fdf135c53145bb8eda2022148c5bb1fdd05de3e2899d12fe265c5bb894f21e61c5465581770f2607e411e8291109a22dca0e8895034940fe172903f05d917ee2dd883515b223c4a0f93390bf608fc7434ee99dd20f128ddc40b081a2c6428351a38b1205ba67fc6b913c5065e1578fe51c6505562908cff0d2a34144cb899d132a267c6a38b77162a30544a390971fca13c47a8850519ae3b5c3038091081a03f40aa8197270638ca0cbc08f081a102c0488b1319fe267458a899716ee1a5429086291c4e065c3a2911e8b13162490a51738d8e2c8a7e0c07f154a18c4578819903860bb20cccaa50332288a2c4c38d0b113e267e08a490d4e2a4a623cf89196d06665a98c4715e1065e2058091011e50847cc87210332330a0c3c40d16ee4294805808f1f322b640c381971d0e2bcc8b7cfe10c05449e34a8aa49a1b4ec452f45898b12343288ec031006a324c9645115a46e1f1a87fc1dd05d943c600d9092a1cb07949164f658abe3d92865c1e3216f006c10c50ab9c461f22850c39126e10a5e14b9398a1172a6c76c89f0a10f2a6c5f88aa494130d0c10b49c5938a2b0c504506d8daa494a814c3912555363635d8d8c82733c2409c88089c1f0cdc7074b85970a1f1a807c38f01de3e427cacbd314691bee7ca86fa9fcb11fc23c86029fb32ab43158a9a988b2acc5528a9b0e7231127e4c73915e21e4c11e91d69df73bac77d4f418ab63d020d8c1b10cb53f06347869b148d3e3e1c68804963b32d458e922886630cc47c74fb1962a4cfa7cfca9b14163f2c4f84f958f761be27add2570f913d2e3568a4695331a8c54c4f4395661a8454d4eed956627c46698a3a988b1c546224edd97a62092753c6a70d52277a720c1e3257d38f620b84509c5b202c7204e0995522a6a702c765164917ae2f586009bbf1cdc2ea4d8f9f2a321a6bbc3911011359e18289b892c300dc8c389609ac715745dc4d4b9a42182a4acc9592055338e2d68d6296f315745bc45eb8bd62f925aac6d116a930be2048d1e934f14b434c89a698330e0419282e696471dcc85b4aff884a278a577c3f91ce52a9e0f28329231e370a41ec7130cb244e22f6c7730e21056e03e80cf02b617b41c792c91fb2179e07785ed0066363a0adc0cf02b6202c9bc93c282b7033c03e85e702b642fc1c581eb24d644c434187d11005179e067807d101e0dec7d792492661056e067807d02b6179c2f5883d0d8a2a9c85f4aa9947627c45288a8f224e2752553c00d006e10943bd8ce2907b033c0ad85eb00fa20f485f4977866a25d241ec037260a1dec577461b871a49220adc0cf00fa05bc272815b0d8e1ae4362803717ca1f3c3e884dd015e0d5401089768b5718ac872416f871a479a0adc07d107a033c01b877906a2315c0c494070c3620f401b807d019e1de4340842318ae29a41ff83510312077c545816f0b560cd416480551536298c5598aa9123e2c2c480815b190629422d5cc5b0b55287e52c937714bd16ae51d89f11f9229420b7c83d006e01f406787790d02108c057835103be315c010872f17ca186c50f85ab01d6377c553816f0fa603422d5c5ab0b192a9e0758ddf02de034a50fc56d1aed25de9798d26907b033c03e800f0c9a324c8f380368c9b1de420f86808c37033c03e880d0bae3f6430acbe5260917a640c8b628b072334535443b80624ac21ddcc69006d033e5e9807b00fa033c35f826d217e31a401b85d90bd203bc0a0813f069a4e4c6df818d0d0a0ffc55d92f902e7368c0b943a594760d9451142719416454c51d426d895212b4340415b943e2972067c0cf00f601f427184dd0b1242fc0ad803102820d349c9818d0f063ec20adc037045a0d34649827d0d8a1094671413584e209b434140f184e609dc34140cf80f601f496e8035006642fc2c481eb21fd01ee03d807d019e03c435f88170ece132c39787b70f5e09349a286230c3a16342b383bb164503c65e9807d00f6033c0198035217e10ec1d286b90d8e13740ad8583147a163407580f103d600241728d67093a04d22c1c07d019e056c1d286b90d8e0d2221dd345276a0e5412781eb2701) (q (ReplayFast.packedGroup 6 0x2aec9a087f096971cdc4044b3b9f2246aa2c1cc1f06ca160c4d84b1f811214b48224aed8e3e446a56dcf8316792b0e04f92f2948b23ec60a8ff2939307945a549a98806101c588495990322f1a207c595181d08f61e0840e83f32cec3c99135047a07e4945491595022a3c2c88a62919328fc522853d1391225617b82a90d4e42f242ac639117520b636387d88f6b0ffc8c4474f8d8e2a9a238c72f08e11d2e09f85f28dfb20d447c85070a0a362400184108df3087410d829b037d1bd65f58acd06fe2c9a379c41707e6115235aca6314e62a042c88c388beb18a466145f38be601742fa467b82c63802332ccd91ea10a5633284f083c7078c14a821c8c0316bc30046658b222a02300c525132e26544cf8b77182a251c6d592cb0c060f6482745eb894212b431240db89b2136c007407780ee0cd42b0810d01b5175e17c81cd163e33ea2e8c91f16ee24044a084372032183208ec7750ede109a05dc11d02360b6202ec4d702b6017478d80ba89cb131c6eb4177851a09043c940dd8eee35da05dd1a700bb2adc26e80dd00ba1ad42f58bd302ed017606e805d1022205405d84dd02ef2acc5568aa50e7218c434a84d7261a267458a8673038628ec4bf9213132a3054570899716ee29cc531898b16d6102c980805d0bae17dc2b9817714460e2c934913109ca1e0478482ed094240fc0558a0b064e159406289f11dda187c78c8717284905de318867308161034a0691bb02ee1ef48fa83630ba105de4b388bb215222c44848c96817703740bb84dd017505de02e85d724d21de401b80ef201e4d146ca40bb81ba05dc3fe877900ba175c01b80ef017636520bbc4d700ba298c53988151476288c17e903d134220fc4ca8ae1132e2ddc4a7898b10222acc55680dd0bae17dc404835f071e3f7c01b848502ee1ef416c82d7161202440e1864d13e24aa495f86008c9b0a3c0e48f07074105de02e85d710120d7c26b8a6314e6205451d8a2305fa40f44ca8ae102ee09ec15490368c0329446418a9a84f730b416b417781ba01742eb8809071e00dc24284d714c629cc40a8a3b14460bf481e89971316268441f835f132a2b844a78811156605dc3df827b1ce227c213dc6bd0d9244e454d8c8514a105de55688bb02ee0b6416b86370c721af4048808f15b627c206ec0dd00ba175c7c740dd89ba03720ccc67116d24cba06ec05d0bae06646bb827b04ee1cdc1c891a3102a204401884e522620bb41a6903f05de01fc06e9317156e135c5318a73155a2a9451d8ab31316282c4f8903d0c621a544ce899513422dac58a8c15107e2154206840b034a141c3da8e7083332adc539805d0bee204440a84d72346180439b8a6303321bd49774199957e288c29287c5132e265460a8ae1133a2c544a785e5155a2a9451d8ab3153631148438c8311de2d4c17e8cab03321304488891521523e1a300c05d071a175c404415d82ba4f4202ec4d702b601722fdc3d30849179e4ac8cfa80bb137402e45bb8d6e1a022a2c545138614dc4e445b783be40722c4c809203e2012141c745239909160c681ee80bb017478d93050b12017440488050ebe3b720d2caad15661a54978419785ee475a02ecbd300b9061e427884b105e3e540478f6c82ef3f647a18c4a80bb2adc02e84d702ee1624934838b100a20943b5824480bb29cc51184d7157a16ec0d28ab300ba3fbc51d85fb15660bf481e899515c216242b98aad154a0a0c0c3869d13e2179c1af90bf02ea065c0e990a305ba282c0448f7c832f18ec17e903d132a3054547869b032e1a744f88631052216dc4cb8b77134220fc4cf887915c2259c56c8601115e239474393d309e620b487686f306621be450586652145065e31882fd207a265c5bb899f128e2654570899d162a31ec277860103a61d3c33d82dd05ae102c281808f032d180617e903d132e2ddc4d0883f1fbe265460a82910b6e2b845e78ad910ce18043de91f51612000c002806920463ae20c3c63105fa40f44ca8c15151e0a442db899716ee268441f899f10f2267458a89670b1215cca068ad9115e23942f3835f0c9a4f4c8c092f51d0e20b485f90ed02ea1bcc37c86fd030e1ef45059231066227c2379c2390739193617e903d132e2ddc4d0883f1fbe265460a85b70522267458a940d15b2219c3188ae10c021ef48fa8b09000623bc0c380688c0340f44cb8995182a2ebc81782af05523e6464f45fb9476288c17e903d132a30544cb8b77134220fc4ce8b15129e2a942f28ab30b122a3c5568a9b0b6e1a3c655940d05061dac404835f1fbe0e743a5823d0e3a330a2f3c76b10110a0e26b8177048b179c01b41a594e61624122876510120e3c1af84d702ee3fbc0d2868b006e1934300924723c217ec561903d132a2b841418a3a8c0305dc3b2858910120e3c01b868b246a3d2c85f41a589ae2af41228aad1476135c3e2899515c23fbc2c4876510120e3c1af8177034a1adc92391e1006e193414145fb89ae17ea141c1c31446232485189d514160cc49f681ee834b16243b28809071e05dc54787c5132e2ddc4d0883f132a3054570894f06be3f645118a9b006e0bf41488cab090a3f7c3008d47192226a41208e8715b237944298899055e0aa414181a48c030fa46298a508bf7433c59845bb8b76449c53984d7157a16ec5318aa5155a2a3c2fd8a228b77) (ReplayFast.packedGroup 6 0x30401d806c86a30d443428e4d2632184a945c00d0012482433f865aa0b30c1482c4c818a7e32044cb8bcf16ee4614032830f0c89476e2b18822a31300cc8c443e190560f84579435785520d5c50544a78e16129c3874e0d8ee238328acc4df09ba264281dc4ed183d406e40088031b3e476a4c9c5050a1216bc4c94ddb86422fb2484c387203522c614786a503f9123e2c88a82808b18a41f183eb19e21f946e2874111ae22143f88181135e22e44b3857d0af20114247882f1162242423387151bb608e45954fbf83021a3431485970b3207e44278fa9113a3efc32541f98d1a4c7439081f89f7f060494582a9056e504c0ea4a97952e39745234d0d9a1a296250cca97148e2a4c4e58a95143210247df8089207531fe80186a307d207dc31d881b101a28ec8fc8abb14e6275455287410c524ad44d8895119e22214323864b210e05ec390871f080645642cc8aed18fe4a2a8acc3e92552456450552b58fe60d7c1b28e6f144545664a8891d0c9613d40c8805522b14aae698801ea553254448e8885167a0aec27a51379542292489b8a9291cf1d0484a4837a832180c070848711cd13de0328153106e13da94fce8316ee25047da9352a5032f9c9828e1f97ce20149248e1e9e5712fc7954b6996d22a9293ec1f3062d49ee31988baa4ef49ec018896094e3136c26c800f07ee41b2121c1ab04864d82527c41707e211424e9c1e91c221a0a4d2c9a514e2274c2988a4ea4e704c430f4a8da7261e0a2a2c545151949b601b81ef25b9298613689e286330c644e98a610a7a293a929d1b724a51cd61288734a4bf16cc52c4a85953a2a142d98a789a1b3434301525d8b8629ca92bc68306a21e0a558c73b1561494e38086809c1f04340164cfd82d215947074b7b83ca1b0c7ae4b7380ca14f40d082f3055233f45b98b7aa4a3159c5a245718c4618842668570a487170c540523988362fca918c597109548be36181ee96c7203c5b1522d95361a944f850b78fba496c70e4a09a16e282290ac31d1cdd480e0e18b4ea3db1d94762500f8aca006c8074dd79bae18728f5c18903dd475e8248b512099439641583c109e50e461c8839321ca00da8e6d1c718c607945668b27027a0ba28b1c6a722c52c4e4ea8b13010a0d8c16c42678fe2099c3fa452b8a56181a8d7c6d327f146ae36a8bf4a33700dc2f0919aa34f170c9ce4dff8d6220ec48089211bfe10ca30bc81b0fbd0b1e368893b07ee2d54863845b0c2e0b1c27e51a3901a1f5a8c4c035072945de1f489c0908314b44205137a19e33e2893ce1d190d446e2c88e85219f2ffc6cd50bd9c9a0f5434250b59b963172795c1530a861832794c7bf05560ab44178e7710b61d5c33947618e721d82562c7e71e5107ee3a281fa8fdb265457081cd0602267458a869d0ce61efc16d82d7024e18cc33c8f19182a20ec5628089011e3e644148f2b0fd942a634d8c312441093612682a6a09f0d1c385503f982a2b84584808905620abc7cc85088487090c10c501f8b222df22a3c54700ca30ca807c4cd0db611627f7cb490d2a31f420492210b8a3a327f1d22119b2151a6e4c2a10db637227e4c8910a0d25760e687f3169e26c43df895c9f2b1fcc7f189b69f230b6c16e82b1055e48e2729d04d0b86394a69fc7e50b8634fa7c7c5af108133b66768c4c97131b645c44e098d7e3a2a617c1cd05e602246178ce799ce44da668c55d12b12b06560802c97bf01cc0b280d283f7267c4a386030c0e265c45c81fb15b212f443f88e501ee119c2bd4a759f221f6a040c081019f033c46eca8f122a2f7a040ca8f18c2288c7c78cd101021afc53a40818cc627c427f8a3b13aa0bec55d8365151e2acc4118f1d173a3aa45ad88dd0d1629447048543097e16f40404f8f9f1e0cf47e28f918fba1b644114f8f951e13546304cd1954a2a3c630854913aa288c51d8abb06ca27c40e6835514160cfc66887050fba233c34586d70d9620ec5288a9b00264b5253aca8f18c215243ee8a7509aa288c1998a0b055234d417789d514e63e3c2ac87d3151e318402e8a81163e24bc4698ba706be2c227c7c6bf1b5a2f646308817151d31862fb8a7313aa14b463046658cca40f2536c801100617845364bc58a962f12746c08f163219e433b87451d193df608a85a884d72cd413582149e9710741e891909e37311427744cf899e4a32783c305051e068446dc3650552236a76ec7191e3d124e3f284930fe13ae62d98cf8979b0fa43558539097e2f346414e87866a34547378133235d35a620e8d031dee12846b44e7d9c9638a690186849c03007422d4c63959a10840f286bd06a2471c8f6800f1b7e47ac6314d5f8e82357c5644de58c3a18946ebc10f02d5372e1948924948b206c2b18dca934f29144d34d95901e46648ce90b4816b0a3c34b84bf0026054c3068943128a229447f897f124210d433780b49aef392c2108ee10d7236040c4820515dd34ee55d85b3150132ae0ad8a80993f48bc01b4c6193aa28ec6308a22992f056c48a4c619576364c69d8c1f136224a466b40818026054c43b88cd11fe02fc0e284351d3239f404083c11c51314e1e68c6097bf275451d8a2314c62aec54081530a7216cc5ef8c4c95bb296456e88c909dd311652883e91535303e5ce8d991661302640b854d0fad2f968bb80c0978f1b645ba4b69a3f2)))) (q (q (ReplayFast.packedGroup 6 0xcc4e7410fa51205ac0f5874f04d61afc35c810f2536108c7068ddf197d043e35f928903d615346df82e50a32029c3e88cbf021e289e2f584a11bad21de08782e18266483a135c16b2512238c28c929d1b7d05ae2a6801f09aa4a240b5881705c20ca40ee8dcb04d6063c5318a0b032227540328a51188a14f45bf8d0885c3275426a899b13d22acc51d8a0b14c629444f8806505c206745b08c1085c31374081899b09aa2a045318a510a7a282c03289e9147627c40098875144e13c42cb8aa515762acc3a091f9109621dc0818abb14760d7c1b383691c6e0b82513cab3051e2a9455d8741150247e448c891f16da25fc41d8b690fe63d843cc8c110b920d9c42b84bb1c9121d67638599160621d2170c4e109be4a24213851d014e0b8497b499b870626fc6b389ba87070e0c185830713b90e0e4fb831113b10b8601b82e1271e08b47c9416b8a9a137c1c1851d014e266a087d20f021e05aa4cdc54d13364a0c310499b89aa13747be4383884e12740198de48207135426e83830206266c4ff854d0bba2004906918d0956147417087da93ff137426a83830206266c4ff8a132609285e3eb8fff0fb5284e2f791d293ff0e0c081838b09aa13741af89ff1425266e405880d122a266c406880b06be0e2c4ffc91d122a285c51389f7140e26ec4ff8f1313f1289e48e89150a1f27545478e8314c510be3f38a80849b1a2c34b93fd236a4b0c523410382060e0c26a84dd09c2143c12680330bde02a4402880924f2202c40684ab0a3a147c3e7842f142724544cdc94312c32acc51d89d5151e3cac528442f939a245448e842f147627545058a631e3628cc547442f94fa2a22126c50f02060e0c26a84dd09c2137c944842714262014404880b049a14740548f7127263c22126c737101a202c00f87d30f9e25843c0842f24ee48240c6821f049a3512217c915085e28a451789bf13ee27745078a2706160aa4598819116f910be4f48915085d25863e787d3101a245439b880b003e00c44b089e9147610be4cd842e942717c401b94310bba13541c184dd0b5a24544f0cab313aa282c547929f14c508be944822f22b1143e27084df0a1e17c42f7851726f5143e081838309aa137440288091016203439b89150a1e0b9417787d1065227a421747ff8eea1ddc01b442f956628ec4ea8a0b151e298c6938a510a720194217450f900a202c26a83830206137440689cd122a4a240ee8ab3147627545058a8f14c627c45288539060e02d2081d2890a1e387c7ba89e123ce00dc08181eb20a9040e3ff838309aa138426f833f1a4e1ae477c8b310a22040a4f0c4e109be14542f887fb26d51ffe2878e1f09aa202c1c1801f25121b1c9628b2903be090c28a91ef23ce2cbc1538219166a00b4072834c8a1f4a2494087fd0a1e46342118cbe8a1f4a043fe850f0ffe1384982838f139f108c054851c8a1f1f3c28886808707203c9758b2714be203c26a84dd25122a3c7d785ad0a1e17c42f787d71af600dc34582ef067246641c1943310061cdc13b8e110322284c4f08a5d139e281450e82a9203d284e4e38a7b14ae290c4fe8a15157227924f0ca0b0fce2d7450982a913c12d763f3859117fe4c0450b863105522d725ffd0fb123129f653e8a5c96bb22ec432895b123233ec72a89b9255a2792593c80f09c23fac7b9854d0bba4fcc8948b2694bf203c5ae850f2615123e2478a6493c3297c4f08a5d14b63f9c5094bdb970622a243bc28f060e3e52217c153097e3cac5ed8943128a21dc61f842f018128ce0a992ad00ca0c1c53f8a4309e61ce425f869707b21964389879112fa21dc67880c1085e344a4e6ca33139a29ec5508a5b150e2924980859117fd4aae02a911897ff2ffc7954a3994724f844fb4c5d8da6325462e8333255529f64e78a7d255a2812980c9cd14f62a1c9568a02a48b11849224fa188123e8463e4da79b4e00da5fec06517f9497e92f8a56a5df14d467652d5919e2c5441d88cb129e18a40e691f103424b542178ed899db164467652a3806e17cc3b68b24920f29ec5218c7714ad0286050800e9167154475486c5083a208c3fd87dd0a3a4a8c935809d067d1b964078ce48923124411288b3120e00bc2e486e4a39320342ee88010cfa1472087d20f021e4722975d0b317ce0e1470f4e2397a6388a881d1031fd64baa8bbc6351176060433b49c3a2ee270a714ce290d013c4e0a982fb1e254bae2f080369b2f46748cf8d97006d4b8e1ff92e29f7316bc7dc479d8a9a468a329c555066a1b4c35c809f22ca485432988d5031a1e742538bdca417449c643851d0066482a681c5510da2340c20e8ee10942321a973c00d27d94b8e39b8e4a998b1b4c6624439a0260bb21fcc43907f14ad62f092b4883f39cc3ec833f1d4639f4577841f26314b7694484df27da1544770841d0ef2321a815c6b120554b6e19a85671df1052603f8e5280af0c2c05f80bd0292015a578c97d19e244c40e18af0a59b20144018f09187312b42f94b27964e147250fc6cb27cd15d679581530aea182a470c9c3145229640a98a1f1046238402e894714ae245461c4b9990362e628b3c5b900fe459a728c7271ca14ade3638c949e273c4c7954c29832230a295ac5e3006d12a6254813f006d4a9619392a49c9b003472652a9820e4e4a309c7dd0fb61b5c411403b817e) (q (ReplayFast.packedGroup 6 0x1a1439b9202937b0cac04f8c3b251126e60a08c9292bb1b14483c41d11c7238c94448ad8b220fa43558c74847323a44568238905b01d47dd47ad8aba184a3c1c1510c150eb663783ad250d1be672686f88c3b46f4a00442f8d8e0ca4217461598c22a3a2edca39137a27d41838a0e8a33135c0ad404b80962cea247c561200910be7b58c6f049206fa209c68304121eda1d9c32920050de65328aaf156a2a444eb8a53153a2f344f9437788421a02153c11900ba4be2135c33d1059093630a88048487182c6908cd682d71ac41478715188e3cf208cc42f155904264be897f119a37a448f894509e2183402a900881ef02a407b80a9021204646978ab2823304640848a8f1566047460486cb02d506e604e85df0a3905ae26a86631a3504be01b809d0a3904760549289065606e44618020821302a4084811d004206e4511411da5120cf44618a228213046454787890cc602a42aa84d509ba137c944816b04d61f6c17781090bba2014400811d195217ac255812e823b17748ce811d241e04be062851c82134a2426f84d50f12093426e84e123f20a9c1548abb0e82090c4ee81cd1fce2d3c51a835f272604bc08381091c2e1882153c66313ee27645068ec906ca2572135c4dd101a4a2426f84d5015215540b58789157628ec121c2cb0cc60d94382416b9f8a0a9c40691f914162aec1548a3b0e820d943f989b1110a18a454d41198152155405884d509ba137c94484ff023234bc7e282a7256e0cf45498a8714f6296c5508c7f149104665478119141627c405480210372288c0548243156605ac5528a3b05e6135426f828f11b606440d08a9b0d722cc20b5caa502d62aea121d251154906e62aa84d509c20cac561416ba4a215548d185dd101a2ce48e48be7018a483a0a7d18922b1046605480f79d12206c54740a981522a3c26a8a3f020603dc532928909be13740dc83771506275c9568b771282123c5298ab5097e34ec30140f7a512137426a81b9147e02a407b81190e6e0de448a8a570fca497c6868941117215e422e8b2c8233295c3f2925f147e24545f08d0c81ef4a2426f84dd09aa040c0dc8377147e090c05480f7138e245426e8a4314fe12fc26a84df251213fc7418919123e2ddc5a0897f1282180c30685bf0b7a053c08c89e506720a9c2118a8514f6241c8da87411b8a2bb47408798823312fc7418b77128218340a786030b7a16fc48f890112fe24645a086b1061641e400984351d3229e41e083d907ca046447c84130e823ca43c88b0f16f9046601488350e9208fa07bd28909be137426a810303720ddc121816b0b6616443f28a3f02ea0ecc07b89d1137233e425f89431282251448e88b912fe506c2778ed10af20f6c1f280071052243c135884a81ef16cc2c887e500ca4ab448c892316ee2db445a887b128215e42be86030c0e33e4243811913da0c2c00980bd04ce389407b43b38fca16cc4e092ad12322db45268ccb28a2292a0b5c5b30b221f9426a8a3f09be4a2419c82a702d624645b688b50af2117421185b30b221f9489b8a970fe20ecc3a08a4c88474a24594851120050ece2d985910fca44dc63b87f126a21c4c6ac4377947e05d450389bb13fa27ec4fc8a0d097e1f942c885b31d0a446c4a18941128a280448e88b912fe13bc278857907b60f940318059000e20a4487884b04d62764153c6d3258509ae3588edd047e1d1c233424389ba135408180a90372090c48a8d3b13c1090e0548a8e837302a408184d509ba06e45478a631416245451d89d503b734ec7da41b9941620640dc86cb0fb20bbc26f8c0f03223b5405484dd09aa24544ea8a8f14c6288c1548b7c8373135469a8d2682d728fc74184ef1386272a054c4dd09c2137c944854d021e2e9440d80a90d7e05ac21381db0bbe06e20edc81b174a153426a84dd09c2147489481311efa1eb20b5c4d509ba176c26586250c3a059c2d440a98a9a043c40d82430fb63d2426e84e1251202a40ed84e109ba4a240b581b8848700cc0b085df241d02a627084df0152090c28e8427093a0ecc312424389ba138494481db8bb606e601b822d06ee486a087c54d09c2137c08785150a2e177c2ed81db181229843ee8519065206e20edc10f0bb6177c01b85172512090c36386d903b62e2c0dc4243821e176c2ef85170a9a138426f8243102e0a9c50b4243821e176c2ef8243021e176c2ef80370a2e145427084df251233fc9b591dd0ee636fc21142438206145c26a84e109be1b8c13582430a330cfc153d29b26f509ae26e84e1251208bc8ee92192725090e28c920905d20b7a087c54d0206135427084df2512043c121826b054e0cfc3ed88170dc6273c28e9117084e00d4255918903e62cb43c18f93031d273e0548f71027a472c9c98783926214661cd8f02854f09ac121810f0db206e60818abb1446275450584dd23f206e2135c103021e090c26e8c0923f22aec50589d5144606e651d8365166e4a240dc87f304661cdc8ac91891b8d090e087854d02061384944816b04d630243ee833f03be47bc12187830a32274a121d289021e153413587dd067e077c00f8243181213840b59173054e086428cd275277509ae270854d021e05ac94486bf0d721b1c135867d084608cc8ac442382060d22135c1030d7e13840b592890a3a02a47b88031027a2a34766868882d7) (ReplayFast.packedGroup 6 0x1d1442d8857108e221c0ab89cd13d2223c3378f9093d330545a485031d1a18cc62a8676939b0bf45528695261a265460a899d1076262c53180b114e63d44a11935b0a0a01fc00b856507fe46ec49089f100363d9c06983d900aa4bd24e0c5c501223d423e9c07b1f4e1c9c1aa80af0e0a096c3e9897923f2282c5528a8114c629cc55d93410b8642544d88929284629442b18a451b9628ec0818a230b06139c03f81651bb125e6393807b06aa02bc382825b09a21f4a470ca0b14c629cc5118c8b13a91f4e53187d311a32a0454785af14e51f4e3e98ab3122a282c4708a8f14e628ec9f493d68fa70ce48d789150fa62acc53188e11e0a27523e9ca67122a02c414c8b0116d1096e38280af0da60d5403d8fa701ea1c9c64a87d3122a2acc5058a8114c62a3c4ea8539255a24644918b7716da21ec41f89411192365451d8a61060e412c7da860d025216c425e825a919334ec5b447d3815e1b4c64a835500f61c9c3ce8ba50a9a47e46e58abb14162a945119341147627540818b370fe51cae2d784bf14c2182a382c0af14e21b4c39384d509b613648ae800f035a197c1ec84f91b961c148d18ab3154a288c5288a8f13aa29cc25f84090d2e150c0448efc8e0b02bc8ae84d514e201ec393858795662aec5528a8114a2275453985311a7d02be2c3807b015e47e47d387270e262acc5528a8113e24d0434c8bd31dda25e45b690950fe629cc1af92a92511195e1b490988b0f02bc55d44e79502288c531934313aa29cc46880890a4e170c7e443a582ce3cda0c9c70502070e9455d40af8206161c03d84d1015e0d5439387130326139c6ca86d10d16245432b8ab30042282c5528a63144627c45478a5114760bcc53e4657922a266c4e68657156627c45478a51147602d44ea4657947e232452c44e7832602bc268807b0e4e1b4452e41938206161c05784d106aa01ec39387130fba1f5c177880f15661f4c32b865f07b20fcc39584e7007228ec4e0891514162a945318a81144627c45478da314e60aa434c819309de246448f8ae1182a25fc80590611fb63e624e0c91514c628ec4e09445154927065528a2313e2368c0e6828f09de2f6c0fe472b89c24a249e7927c8caf01ec3958fa70e4e195c0dd8d3913821dd420c8b2d236211424e0c009001a4f3c01b930513811f4e39383550b0e040c3ee87d7101e0cfc55982ef00f6134405789150e2627a43e98d3901ee298c51d802114162a9451189f114a229f615481cd051e14d425f8109196d1f4e57783d11ce5040e1aa87d314fa1554081427f846209fa541ce21232d29f63e980af09a201ec3938a5d94c62acc48a88e1954a2a045478a731f7229423e9cbd30fa50e164079199100220143ba83848fa702bc2a885690da2147c2c3807b09a224541aa8727067e29cc3ec8d391ce60f6447084ef16ee2a3c4a08a610d69161e03d80af06aa161c52e86d10aa234e473983f3001e014446a87d3233e07c46c34a5d86aa04742c382cb015e134403d872714e62acc547856d122a2a945318a7d1501161e165807b09a202bc48a872714ba161c5598aa514c62a045478a7314fb3ee44b24a7980aa01fc06b458789a22974393807b003a29cc2c386d114ba02bc268835500f61c9c1c58d391ce6363c85b927894bb3e9c52e928894c32a3c64c8a3a815f02bc7d384db09b2003c52eca5d14bf0e2c70d4a5d8eee1dd48c68037138303949c9458795662a9454089f1151e29444d389d4815f0d547d38587101e02bc49d855d07ee0cfc0398392815f13547d38587101e296c0108a5d13824b6426d84d9001e02bc09e939294bb04347d34a5b9c8628ea50dc52d1f1d161e26884d50b0e20144018703142330e409d834c938301cc2b080d2903f286c508850718fa02244e04587a60a1dd440084a50ad72cb406d4393967e13f213cd19f0726466a0f9c1b302fe386c13c81f289a32034227838f071a466a0c7c1b3031d113e406880510061ddc95a444d8d3235f2222cabb15664d045b88ac888873a8c6ee882288831d045478d9314e62944a1a91f3286d09c60d693648417149472f903c80f701ec7d380eb0b0e034685f939323ba2cb203dc3551f4e03ac02e872709ae01ec85f939304660d7c5e98115022204342c684dd08d61c0494d8271144628ec5318a73156e364c17e866500fe082c06842719f4e03ac85f9393022a1634235929b0e02017439384d700f62f4c40f810d06be138c1aa93890c4213442208445089a41b434092e481a3185406a80d10ad6113c221801b0d021c12105c2ef06820d0c0d6818f0386082c069851f04e21f2455b4271932a2b8451182711575295e2928860949b0fcc71e4a4b806e1dc462b4a498a96310a523c6a9239d290e94b92c694730c044ce89950fda2c545708c15242247c404887bf1f4a1264519cdf510b528a639b86e4942f027c195802125663a1c97949fd8b8650e482449fb881218c456294428c4f188431385e109a127e603b802c93db01d419a802100ee4b7c16449e580ea4cda4f0d1310716203440288030bc617848c349d3865615a404f921507164a6c621861293a31f9481d40e38552068443280e2939f0aa40d08eb4883f1ae47178b5b285a1ae475285611856107c72b8350938f15a436287de884300342108e7c91671b145f191a31165270e362841d17c6))) (q (ReplayFast.packedGroup 6 0x1ec5408fa701ea1c4c0b3854b0aa62a3c48a882513aa298441c860d0b5a16d42d884bd100242646f141678e4e2acc55b869514c6147c3e2899f128e26744bf8a3b00f62a047d380f50e2629440b1820102ce16b42ee8a8f122a33e2100c7370eee1dd43c88793006e12d408b909882cf2adc03d8a810e4e2acc34a851f14a2058c3e289a1107e26744bf8a3b1f4e03d43898801101220941af854f13aa0c540b3825f0f2612d4874909882cf28ec55b89d5062a0d7c4d0883f21d21c9c559874306be268441f8a3b1f4e03d490341638b2e0f946a3411f90120d7c27f8fa701ea047c49c415589aa01a208dc59708f2351a034c0d514e61f4c55b806913aa14cc03d8a810e4e2acc55286951f4e1c4c0aa8997133a26545bb897f16da2b844738abb182a2d2408d8a230606384c04490a90b5a17142848a5102c628ec40a81670e6e1d14403835f207d059e0b3899d12fe1a543898791096207ee59f862282c70ffc4ea808901ea058c7c88a630cde47ea08dc72715662a9403d8a810fa62adc5398fa700d205544ca8b6d11ce2aec4ce897f132e2ddc06a89d50a661a5407a87131692046c28392210a1216b42e28a5107fe3b6c51d816313d2298a0b1c3f714e2155c4f8801d1b9a113208dca7300d21f4c03d8aa50e4e2acc0aa899516da046c1af838b245505565398ab713aa14cc564411b94e61f4c55b806913aa14cc3938ab3154a2b24539806913aa020c043807f0fa62adc299807b15022a945a480d50bee1c9c55986951f4e03d43898997133a265445c897f162a2db44738abb02aa1e443c988ef02c62b644158635180e19c4281811a82c7095414392b51db628ea08dcad9106a21fc48b811a82ab2a945a485f70e6e1d145a58a6d15b220d42d692b5102a21fc48b8c7d1476046c226902913e1046e260847308f603842bd40d594e61f4c55b806913aa14cc03d8a810e4e2acc55286951f4e03d43898a8f11a203544128a3b14c20c549138839133a26544d0859312fe2db460a883f11922d2482280872132342c3c940d580f6234454787270fa629cc55b806913aa14cc5408ab3154a1a5438980d5133a26544bf8b6d182a232483090451c2601fc043808314460e0406e8ddb13e20bb40f881751f320a148ec40d595922ada034ca730e4e2acc3e98ab7154a01ec5408fa700d22a3c4689335023607ec1cb816302aa2b245398aa5132a30548308b49208a4d6c205807f163203520aaca8f14c624540aa40d5933e251c4ce883b0d2a01cc2af83f721e2424c06a84fd13e20044177858f0fda08043c7860283f7046c3e98ab700d24cd403d88d1151e1c9c5408a7315662a9434a8fa701ea1c4c3748a3b05fa1f344ca8b6d182a3134822935b052207ec039855f07ee0e4a0fdca8f1502265460a906108162d244ce897f132e2ddc531891503f647ea08dc7d3156e01a499a807b11a22a3c39380b1150229cc5598aa50d2a18ec511811b14760cb4531930f122a265c4ca899f1a8e34145bb8c15128e3f9484b83ef052a411476b941910d623a2196c0690fa61c9c08d88250e263e9c03d88d1156e4cd4196807320f628ec5398ab3156e2a9434a83712232282c3e28309132a097c60a8c2709624d6c1ff855f07ee1b542284371947627c4776831322d90cb65598ab7154a47e46af8aba82371f4c55b8069266a1c9c539807b15022a945598fa702c60c8c08d8073065a47e455d93411ca6110403f855f01a90cb61c080dd06e249e4196437181ba0e04191832d0eea129426c871105ca136c0c6800e865b0c8c6d340dd806a00c42f980dc82370c8c99a8a8f14e62acc552869515024c3c4ca8b6d182a2324822838100fe0b9a034ca7300f62a0455287d3156e1c9c5598fa700d2273408d832d0ab615945288371144634fc55d88150c4d0dc65318ab3154a1a549868a73154a29442048695132e26744ca8b77162a30547f7935b0c660f6c169857709dd0cb603f839702ca2acc34a83a519fa27c408880d505de0c8c19687cb1446282c4ca8091039a0aa43f68ae106e20b5a1d2c16515661a545288a3924ca044c1d288151a7e2aea51cca51081227c401080d905de0c8c3e58a3914452736539851f131614bc3288a50823729cc3938ab3156e1a5408d855b0aca298c5288409111d189e8cf910282373e9c0b28a730e4e2acc55b869500f62a0408d8651261a26545b68c1511ce141c55d85ad102a189a328c0730b4e0fdc27e4627967e188208dc16514e62adc52892211122267c5288a7315661a5469f930d1576169c40a862680d305945398ab3154a1a5407a8713147601a403985a70ab613f426d84d90ca20fdc0078a510a5e102408d807f21520bbc18493fb1415046e039855b0b4e13f41ec816517be035400882ef16b101a651d85f7016229cc5598aa50d2a18ec531898b261a265c4ce899513422ddc4bf8b6d182a20fc5a488e7157627345118a3f1ea2508c9ad850500fe15942058a7d13e23bb422687451fc2130452e8913024e046c046806894fb006c5694a678b2e351c23a857a80d323ac4338af307de0a3497a83a1061201a252ecf5115b236244758ed725ea13c42cb83ee947f288c5a48b770d2a16b42e289e9953e47ea4e6ca7313162a9434a930d132a30545a489a1107e2b844ce8b1512fe265c5bb8a630bee02c417e89c123f6) (q (ReplayFast.packedGroup 6 0x2b5e2978ad696e31d945b5c8111b3e4ad4400429385260e82343c6c303ca1a1a5b4c38905cd2d8614f920090ab0abc42a4ad195a24a225aec56521592d662e69110968b017455d4b43922a242a59cc6c109921eba597c8130eca3392027c04f026e0022027c04f026e002a38dc7430f1a1c6c788464f90962bb40d1864e96532fdc3aa90169627463c1724b0f804e120c23d85d31d22313a581c2f705523fda580cb6f20912b8e2e483690fe92b4e3208fcc958746042778ed11f552ae61958974956b1b1468b8e38955f0ca48e64617864a185a211c5511d52107440d920b003a0ce42114aa18ab22d12269cf2b14fa251222bc6b90aba0fdc22b845b0836134a54fc55917452a7632d81b301b52a5e1b1814707412a4618f81eb15212a4e188892095230b945a38a8d827a02aa544c6b11af92a1e2ae8e38950b06240dd4a7d8622004c41d8dff1cb643f253ac5671825172e2e58bb294db1a6458387bf19f5136e2aa84da94cf4aac2784a3f89e2015451f4a5d8b223ee251fc33525ae04347dd4a3980fe1432518c6cb1685285e40590d493d324a428249cd8a5230746ab8546927b0ca453a49398b66164434688e71362247402284ee921f203451848ed8ac21f7246dc16906460ef243ac6db1b3921ae29a86a307d21c84146914712f632da41cc6a30e42067c755481f8aa22ee400e86c5083a115c26a8f4a8f9b177c04e8bc48deb1c840d18f8315bd19ae1b48db88caf1d24326c3670fe516fe2df90410c0d189e35e86f51911188e0c6870a8bfb01fc82245f1855a017c16045efa56a20122e9cec10c92191c0cd83e08af72b8c792457783d6036a2a3c6291f41140e5f284f089ef2a3c25f8ab289cb0be432641f9804e07e2270c52f1fdd136e4de8a1682e71fac0b944a78c5217f2220c441157511e6031887488e71efc7d2446789fe207a228c5211835090e2968242889b0bc446d443b8a7213da1f7c53f0a8d0f7e314943e874b1aac96a432d8a5e42a2181c00d18a504e609d8138850718aca1741638a76058a117c00d258508062a08c0081db03b421d417f8d1a4c72079c68d050503a63b78708801f03a400740ed81da003a029c053001d0136026800e80a3014400740398072003a005c00b01e502b600580ac8013002407940ab801202aa0b3c3111f8502d618880b482ab2acc4f88a3b1822294208dc11b220d04a620c85530a3904967d384a682374a24270805d014e0e2c898818d2435021629f806525e901a628e85f10bde08ba00ac7d300f63e9c393871315662adc552869500d22f4c51d815514c6059c03880150f8e14dc29f853b133a26544d08a8f13aa29444bf8b6d15c220fc08d89f11dda3a4c042411b82ca28ec84e801b141633ac511811b023e1ffc2ee880906be29ac03f8a49045d047e8fc8abb2682040c3f9411b82ca006c04e811101a500567d387d3156e2f4c51d8071154a01a40aa816700f62a04531872709fe2acc34a87130f8a265c4ce899f16ee25fc4a380150b2e0f7c08d81631a8e13c4226879b0f2229441ec89f1050e1cdc9a087430e821b54042811f100220942fb8125025208bc08b8835127a174a094c4c708321142092c7c5133e251c2cb8d47023e0d7c23a83d902c629444ca8ae1132e22e42bc8a670f7a00f45869269071a288c01b82d709ca2c4a08fc5ad0bba3f945474085a6821cdc08f40158e4e2acc3e98ab7154a1a540aa8a6317a61f144ca8b6d133a25fc0348167147601ec7d380f50e260c0c00a87930e6e02141af811f9696200c2ee8824810b1f4c55b8bd3134220fc7d38a3b073a01c6189831505fa0c244f889d51446282c0389118802b1c4c3938fa701ea01ec55b8a3b15661a543e2899d12fe26545b6830315c22404540828f051a213c423811f0e6e1d0c3c7909902fe16b42da812b02522d2c5478015010a19bc092417f8e4e2acc3c7873714760a3c34a87c5133e251c4ca8ae1133a240403d8a8106e22a3c2ee8b4b06be005404283ff0cde147403f8125a4d2442451140858e4e2acc5a5835f14761a5439b899515c2267458a899724d2288c17e8d33038619ac45d82a9141605fc944401586be177408b87370f7a49a41c68a23006e0bf416c82d700fe02143378a49002a10d4528411f94761c9c559828f13e22adc34a87c5133a2c5408f87bb0ce6070c94481ad062d047e3938ab31f4e03d451d863b0e262adc03d8a81051a213c19690990d2a1f144ce897f0f2212c40148917121e26545b68303134220fc4cb88b916ee1ba41f785ad0b6a049454784c10402047c0b2861f0b1e351c1d2857e823f16b43938ab3051a0a1c4ea8315023d0fbe3938ab31f4e03d451d863b0e262adc03d8a81051a213c19690990d2a1f144ce897f0f2212c40148917121e26545b68303134220fc4cf89470dd20dc454784c10bba0804404835f07de163c30f814502ca43bc4ea43ef8f8a265c45c8d470af20e961ed846686e31644a0b432d8d2a1f144ce897f0f2223b44cb88b9096a122c243848916d61eec31a86330b020fbc417803d25e90c0e5598695150247e455d9341088a3d8432b879282cf298c51d8727156e2acc34a807b15023e9c07a87130a3e1f144ce899512fe2db40b391f915764d042228f610f221e4c1b4811b2131059e3938ab3156e1a5428f87c5133e251c4ce897f1476) (ReplayFast.packedGroup 6 0x12fc3c285f90e6e004c18886b10d021a0c1ff81c310b1275e19588ec8a23197c0c48e72874f0cec4764379921e1cdc3728aba865f17e428889db065e0ed45ce432f865e1e1428889db067617e4192842313b20ce448787370dca0de2197c7850a22276c19d85f9064a108c19c832f13b2243c0668a9f074e294c4eb8a65144a28345b989f293b717e4288890f13b527662fc8511121e27645ce880f1575276639b85f90f0a1444341890f13b2276e9fc8aba93b30cbc6bb49cf922a298c4ec8f1a8a231e142fc8737139e1a0428887dc939f1e1455985f90e6e2ab439f89cf0f46017406684d5122a4a243418ef703be06244ff8d8118b6067c56e89d996ee25044b04859886a216449049cf921e2aec51d80cd0e6e1e1477b833d066a2ab42fc8ab3151e294450589f102d62a6c34184d51aed07a6944868103d21a0a487cab30e762ab2456c66b16a22ed243bc3ff1bdd20b67a6904c8bf317e402e87a28bf32ab42fc87370dca0ee2403c5430b5e3bac7794049a29a27540668a8f13e22a6c4a889291e7a282c993854914e6012458f8a2280930cbc4078381171e2a44403813f23d20122406c55917a117e62fc80cd0f470ee455645f9955a1e1435c86c70f462acc2fc8a8f0fab27c451d8a9b14a205ac50545f98f0a1ae43d186c70d161cfc547819f93e244e40108a8115363f645288a3b115a12fc5448a6312fa260c4c28077114a23fc4a3883f1552275487e89611e3a17e40cf85950b263ddc6394077866a158403b882c8f471b143c2479d8702203c4014785954a2acc39c8aac8cfb4d045524129813e39bc46a8233253604a48ee84a50e21108635c84208ca71ae432c462587c6192a30dc7e30e7643422f7c6c918dd17ae40a90b30bdd175e57188570ea63d5a268d2450afe15e407085c71c49114e4738cf31b890f7e1fb86d10aba3bc21a4c6c917d50b863f287470b8e39d216fc0f1238a1eca13ece730cbe19640c4879f1aa90936517805d145a28dc25f854313ba004c058842b0042392c1ff8435120225143958a2b13fe1ae426a92dc83e71c8456f41e983d23aca0dcc80110060e34710414fa56a465a092c4bf048503de26a80f70a9a09340a78d7f1dbe008496d854d1afe45ac3458ab3019a049404f865315762a948c58aac824b0b7c94481b3046607cc70881250f09053e07b916b049a033413e86c7137a0d244de916b0a9a03340a787730ee219f40dc8036829f4a24119814f1c3509f60ad80f722d615346098335156602c43718a6314a2153427f8a9b18fe2a02126c81b1d1106d68fc858281ef17dc07b40cd8bee203412680cd23461b440da8a7501ee2034066824d16b62a940da880d14ea282c066827d14e620340da92e1049a13441538a311566468c36986d10d160b844ef89db08122c82170c27d049a03344068a73036a4b848d186d100ba29445118a81055227ea13ec4d1155906d65e9827d049a20340da920c84fb033412691a30da61b444068b5b036a296a099c7452821033606689e1049a203409987650ef61de430d92b5006e00cc170413393c2093440691a30266201413e83df0ed61e8c3ea803687bf203412687db234603344f0890f0dc60ce443b8033144d04ce06689e1256a1db44878133101a09343ed91a30dc60ca43bb8ce2819b0d544f080cd256a1dec0da845317fe2f4c3bb876d0e6e2a6c4fa89f71406281c4ec8a6f07bd114e54d85eb034209348d1868b17a6278406692b50eee1dec2f2876d0e6e01742298a7b14fe28b414785d7036a2852229c5eb08a625a415a880d049a1f6c17791a30d162ffc5e989e1019a4ad43bb877b0bca0a9c3b6842b0e6e2a6c0da833f01622acc89c81a1139e19245078a1d12ae0a3c6a090d11156080c15682ab08c6379c00b45eb97fe27c2229ca9b17fe278406692b50eee1dec2f282a70eda06d44a8888521360aa450e40cd901a34a41268bff101a38e43ed862513c20e2c982838f098e17ac2558de5019a29d422983d91e011896406880482672784126880d0bba1f6c09986250066131c52485eb018a2c9c6f246258bba203498288048267203412689e10f3a04cc2ee86250ef61de48e493b9006d1896406824d13c21e7409987db0bee1b8c19980f6826717743b6876b0f4600dc31281331bf1278640689e09433244c26249e19006464c40048e185de1f6a2f0c1cd22a233ea0dac80d0716278469588031bf20cac2f192b50bc209dc0da44679fb2275417a90e0889f1ae43b2901d1c96081498c865e849b13441268467089e0e3c1c68037101a4ad4400876b0e6e0e2c2ac85630ace147c6008a1914c62a945289139188a46e2233c80d089e0e3495a8801071e00dc250838b06f609341af854d0ab2158c2b388e1198a296a227c54d0ac6159c28f880d089e30041268803181e201478492b50bc209dc0da88050b5a119c7d8892a836b06d490249bba70a26ec17f89f4982339641a8461b901a186a607c80d26f217ba600c54d14e5186e92485ee849b2034126861b25692ffe2b186dd23452fde3638bea947b41d406d8cef046628f494d8037239636fa5f3ccd3135726ac84a4be586ea0b925f0c3691be1099633b82650ce12f363ab864c9767202c9bc8a1394262a0a5d1c06f01ad0b3e16788ba96ff20741508b7e9717480485d4b7f899a47425bed2011e81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1672534cc151ea2023c5b68a570fea099c1688f3a94ab44942824a41a64a290429d8a5494a70bb41738327202518468db8e02876f184430e421f876e087410f81df243925d653586c70ede0cf471691732162294c247805d019a1a041ff897514d246dc074871314f72acc5398a3b11a2294427b83310a0929d632f83cd166129be534891514e623445318c4519c129ae363876f22e642c45fb868303be294c066805d13aa29cc5478a811476288c50d80db122929962d7852d1bd529665478a811476288c4ea8a1b14e5294e3b792ba946f282c6b18a5085373c5400c41fb86be4ba20aec6db099a367495a8dc916fe1dac01b816103f5053e4088b6b1b3e1dac0a7413d80360cdc0b48cfd21ba04fc09e8b7d0536057251ace21187128be18f90cc86f31aec54383790f3e3c5a516c1c31eb9276639389d89457029c9484a27950237bc5394a2595764c548434a1d933a32d250ac53f00ca31ea507c65b035a036a506c5591461187619c881905421b645c48da5043e062430e4a0787b213f2501c8150ede492a4dcc75f0e1509b613689b893ff200c60c87750e9527ee58381cd162d249619c892493ef14dc683899716ee3b446a3941b1f5127ce25b85b10c051e6e3e28b670f3527862088e6b07d90dc62da837093370034434490f849e49823dac4d114c627545118a730112149c7298caa8ee33a743ab836721c51a6669d8a8e898f24544d8891d09e2298a257c81b20f9110e4f88ab314162ab46c58a2281cf2f4c026c6d1009a0d542218ca1067e039c48389f681cf110c4ed88230bee0d54026855113360074368842b15760a9c48780e700fa282c4f88a811566298c51d89d5155a2a9414780650d3227842638cf1095e4d1c76785990b2e0ffc42584590bae12c46a944c7956627c434c8a3b051e25f44d889f31dd912be48e8cf109ea1ed49a34443809a0d5400e86d11576110c0ad8a811566298c53989d5155a41ac29389b1123a24a414c93631bde24541ec83ff2085110e0ad8443009a0d543688d3913ea39cc3e98fa707b20fcc00780511212292c1c4834d0e060434725814307fe16b45318a0b14e627542938c171f2d110e0ad8355009a0cfc49988dc81cf1b446b4404d86aa095436889fb08860134263826d0e5e106c3b884ae809b27ec8ba89ff04aa1b440268d550a22056c69c83cf202207ba026c9fb0da245d412a89ff0886039c20b85690ee600dc0af815b1a7201347398097087e034a073ce7d0d0a392c67f928b01ce34e24ffc2550da2276c4118ef7083a1f343b8929893f709544fbc6d1015e01f44fac65b0cb224c41f9886893e71e647b086570bae11f479a49e19f8206744be88c1058527766d5852107b2180c9f2850493b71b445cb45fd8bfa2fb24ecc75d0e1526fe0a98311017d26ae34f8da11db1255e26c80db046621a63858e630e1d216648b84c0907b490c53947e193561e623eac81720fd1e8e2b18a3089a3056c8fc425589a213a412a8caa89a345d42b486d109a21e8c3f08a63058e24ec19e819307363c5a3d1c78b14b113462fb878b14c5095655d842b04aa17dc2d987a3088625945568aa50552393a12ad3eb15762ab409291750da210ac1538965151e282c3f082a91476040c1788d71169e26c44d789b7038623044668e9f110a22e4562883f20463a6c5358639154a270c92b8a7304aa402c0478829246213423d1d3eb14151e2e5aa878b0eb2208a3cecbf923b64f9a3c5cb551276208c19c801d07bd1cae2948d648bf3021c0418b10865f25dc4f64125921e04940668aba824b0cbc0928a7287230e44551437986f2477a126c035006217cc0b74125824a0cbc3c28ab3121e17e439b8b45049a1e8c556879d14762ae453086f11302157492c82ef063e496c4f88a0b07be2a6c79e81a112ae22ac934838b116242dc0e1874b05d91bc65478ab913aa14b44688a63122a1ad47db894b141620fc73489f107224a1a126c7370bf21e14197812508560a9c5568a2315022344126863b1c96477c1ff83791b46298c48a850519be249c5bb88b909de15f42bc8475007a118c3788e33055e246a1bcc3f701b6062432f424d95662ab419788d115022a3c4878abb0bf21e1409282a71fb209344c0855d150e203c1bc852d13aa431419a843c86f3288c1bc82b5055210f445d9155124e46921bcca3b13020bbc5478a0b12ee358c4ea8a6113e22c7c1479091125d09365408a23151e298c48a824d141625dc5cd89d5143628ea126ca23056a2c1421e819fa2aa2752092c32f14e60de439b85f915661e1419787a3033e0174153812514762a3c5568a511502234427b8529049a1cac72583ff0a0a24ac19889010f1637b441e472b953610f4705848f14c50cc65408a8f125624a44bf894315123f5c4f8848f122909365408a51151e0cd44768a63049a382c1988a9a824b0de4559832f0f46067c02e8a8f14a2288c46889d514c20492036c08905f6213c425886910ae3e1c0a382b100da4202376c5290e55067e39b8785065e0de40cf8bf70f4601745598a8f049b28ec1538a51155a24544f884bf14e62a044688fd71282251445c897f0af21bb4544419f94a22a3c39b85f90f0a275c5fb819f10b227520cfc379137e2acc1bc89dd0d6228d439f87a300ba1e1439b824d033e1f5242cc7370f0a2fdc4f88ab30a86) (ReplayFast.packedGroup 6 0x7dc35880bd1fae180c53985ad137a092c54d8f1b188a247c585897f1202320c6be902b08622ab4389873707fe45fc96486232579092e5118a51019a13dc5478ab300ba24545318535017a180c2d6860d02a22a047eb8a7306e227cc35881f70d720d54630842114162ab40928aef05523ba40ba897d123a230427884ef204e0f941ed88e8817b29443588943128a24744bf84ef1e3635f41ec87130ca502d6559811b13e229440668a8f00ba27542a180bd147602d435c82fb122a134a05ac0cd151e29442a18ab300ba2a0455280b5134e3d5448a40bd92da03345478a5113aa150c08d89f100262acc02e8a8104da2a944d38a731b2a135415389f106160ad440780cd151e0174540891514c64ab403284431246140c1c0832510f6051405e83bd00fe092c15282ea84db203c13642fb823627c45288ab30d62033427b835514161ae4547805d1502135453983510a52070c28883d905f62754009830b1d3223ec4828c1511562c7c4908a2306632d8c51d42fb8d72135408d835506a214441fa8aff038603345478a5114e614a402e8a8111a227c455986b109ee282c8a688ed13ae28ec1778a2323d60a3c32d8713196e29ec198897d1306100482288a5128e023c0fe8eeb09723b4a08dd0370da6104c64a89d5185e28ec08d8aaf14460bec02e870514c629440668a8f0a6a245403282a91d6d046e3698413192a27543828a63019a017448a8c2f151e2a0408d8a0b255a2ddc4a08bb312c1104e02e870514c629440668a8f0a6a24544688a7308264d6c493892916ee250c67b8ab30bfe202ca168298882729cc066805d15021c145318a51151e2454369841312ea2acc7eb8943123a36ac1ec8dce8e0b1b4c637805d1502135453980cd11a22a3c52886d322ae27542a18c2f26b62a94493892912861cc46118cc51446282c1548705158a2ab2398c0cd151e0174540880b0dda2aca333c05d1502298c066891513e210ac5478a0b0eb225942b48a3b05520bcc45988d114e6368c852866707b213bc9cd8ce11232248c1e4863915c2305445a88c7201615e422f9027030d199e02e8d391ce514e678b83f71b1a1cc2183c30703ee10ac0668a8f00ba2a0448a8a630a723ed403292ad11a216c42da8503124634c400c883f0652210c511866710ad31be06d92c509aa2fda632c031071e4ac2630c6b90ede44746aa924f24d207ba1b9c85106e52e8e4578ad895d7041c027497992f2196a474c05f15d519ee26b807c84b30174540408d996a267c4a3899d163a09647f283ed011a23a2039c0730cf52e1619081e52525281e02a8a06935b1efc15582ad0c96001c65943f1861a0fc233dc3370cf51ce620d84c908b10fc635481a1170908e63f38739135a1e1c3c982391f01092600d8327005a45f41f8821d03ba3f445d1421d8436092410e4c5b820e24223d8c6bf0eba1ec262ac74715b11136147844c93bb247449489dc98a72bcc099436b86d63cba627d0e712451c1636989750e0a283a26dd1750aaa372c26a84da9753205c02686d10aba135417149ff8d960de460040af815e255a375c38b28821bac09f813b221913e66ca80cd070227fa136cd290d7209b435c8b6317362d6c5d490b31c3e313c60884f90a21313e35c83510d0a38846324c479a9647fa134c035006217ca0c2c181030a09a2621c85b113a0752434c15f012e034a123c02d048e21a261fce611ef130ee723928c985f0ce48d74a1f9016287a0aac15513a927e62ac881717ad029605288d4899f0e1c03c42e387ee3e6a098c80b164a133c24f928c821b04c4086835d00124e0417193a688970cd4476844b13f125be429896f0e49032e1fb893b0da23e6c27e8a71019515d625f857497cf1d045f34c1b839a127260cc7130e1e44e2548ca9101b52bfe01a803115fd305e0448ce7163d303e84c912e9803036c26a81eb21792ffe5fb80da8197032c00e449d989a33d47e7444f8fae205c6d68080882738b44058765089e16ec24e841297ef077c7264b9789fa373c5c7cbf502223e9a27dc1b721920ccc6a184fb05912e265288a8f0a8215cc53988d126b64b2c3b28b7d87fe16ea558d13d13a92aae0a59098811b215c04688288ff304943fc4a77806e0e2495847f995622aaa174c2e905ce070c3fc4a2194ee27bc8b48a20946730347cc8bf088e70aa44b643018f7e265457083010fda11cc51942d3932a30544ce8b1505a614224eec94713b92d767c58aac91071e2c07348319062220a3fcc35f0ff12d3e34f8b4e96ab02241b291d694db3efc6e2495f8e82073417c895f247a47f44d888cd19e229b24fecaa514e6040c5408a5113fa298a5a8d31513f52c9e59389f0969f10240e680890a620bfc68f8fa3125e1efc7f84b2794e629444ea8c2f14151fe63fc911e964347e4552883d0cfa4e846ae908685bb022417f82dc962f10242918cde93f727c45118aa514a24e8434f89fa93cf3a9c73d89e6960f2a6c5318fd9188a192a546c2e9151a0b92508ca1110052b7e3ec87db0aa21b8a47cc8f908212b762c8853718f52b460b48b5c956b1ab465c4a89a51e49c253fc5dd178a49bc94480a72509230e364841d15a11f4e9a688a288471b146ee8ab508451ebe19388c282373174199811a8997205c3e98f8b0f5e132c1e7870894d71aec20e86850cbe0624944459d855e)) (q (ReplayFast.packedGroup 6 0x13c27c8384809f0e0440780cd2599012600886c5154a1b4436b8ab30dba27c43458a3b00921f440278aad22722bc43b0404f80221b1408480490fa21b7436886d7019a037402780cd01ba01741c5913103e234e49c98957020e23f2027c05d02320b24088838b22622eb40f8804f272504660de81191ef21ff439a870a823306240f841098212004436b8a3b0d8a2a943688ab30dba27c40668a8f155a44e405a8761130a20fc73489d313a9042602487d102124a2452f87fb0ffa1dd461f82e68213042439b838b1c364a22084ca3b00221b744f88a0b060a1b4454d877d00921f443e786d715661b14552868b051e18a40949131003a070c45888a3114222944a78b4112fa192c33a8dd10f31012600886d70dba1b44024855117ae365c05ac1250ba9012600886c50dae1b74066838b1a56200c9668a11095a1c0c119874b087100460668a8f14a20124539852900ba2344008880b016a042408d85ff15360464552935b27421a4431487d9142e24bc6b2833d11a61cdc68793428233004408485ff1416046c0248a7310162e9c4ba835f054e285c1358a230552119a084c0b50022202c08481191c0a2e9c71685a50756381a08ccb9b009200444058aa50fb217a419d8b27144504264f880b5019a2a3c528804914e614a402e88d1002228ec0848aa526b61a7c493892b12022c5408c8a5b288204c439b875f1a2104665e78b77009229cc008880b0fae29444f8869f2742017406688d11856282c71785611446245453182a31a4a45dc813927b162e3cb44744109819a1d947028269026102d60668a8f14a20124539852900ba2344008880b0d161b6436586bf13e22a6c55286292742151c6b281cd0e6e288c3758b2480ef004c4df40498022202c024876b0eda2a0a024c011101606e2008ca51019a2a3c02e801113aa02d42a18a9b0092198c03b880f0212365489c8119122a31dc5314119973e2e7419c86e2821301dc00880b5153601243148ab314a21a8c06689d500ba23445398a29218101de02480cd151e294400889d50a8613dc02e8a6100ee01740668011016a13545478a5113aa150c4e740bd89aa298a03bca8f11a2311c539404980ba2a9402481190ede1b9405e404982122a9403b8ab314a2004405a8a9b0d46033454789d50a8613dc02e8a81009228ec05e8aad024a44e43c8897b1306259c4a3857521a102f65528077002202d454d8ab3019a01744ba8aa909aa2342024c9d5019a2a3c02e8a81101e0124556876f017a24ac0b5404993aa42c44f88013019a2a3c02e8a810b2616545598a9b0d4613dc3748715024a0514595896912ce23fc024897b0ef21dec26a8795006e29cc145828502d9051654d871513aa42c44f88013019a2a3c02e8a810b261654351814521a225a44b388ff009225ec3bc877b09aa1e5401b8a730516095c0b6c11709662bd20a2c24b12561c5440780cd151e017454085950d4627542a18145129e25ec3ca82810516095c26a924514e6045c1488a23070205b4691424b9616051679e896c82132a945598a51002202d454d86a3019a2a3c0848125227205144bf8cb8828b2a9403b80cd151e294400889d50a8613dc02e8a81125625144b0880f21621b943bc877b0b4a13544688a730c0a2c7c0a28a231e8e348a0b5d0b3100620041c08e2114462c7c5394109802202d44ea8a51019a1dbc05e89450dca258205ec97513e2004c5598a9b0d460334547854309ee20ec480843507fe45fc0e180bd069e2a4c51d40bd93e2282c3be830b03fd01de5598a51002202d454d86a3019a2a3c4ea854309ee017448a8a631e36311448f8b0b1202320c74c8aad12ea27c2008cab314a20334547805d002228ec407914d06762454531853500ee2a948808a9b1e36247c5858c83155a1dbc372407780ba2a040088a3b229a298c52880cd151e203c5598e8914ba29ca008cab314a20334547805d017a2a94008891514c614d403b810915363c6c63b886b16ee1c7c4a0871a821301dc39b816b017a2a9452880cd151e2acc02e8a810022298c52e8a730aaa14d448a8697072e046c26d825b13e20084511870b0e120a3c17c81cd264619840c8893103fa2f6c51f4077817a2a9452880cd151e2acc02e8a810022298c52e8a730aaa14d448a839709ee092c08d84db00ee27c40108a230f7e40ac17c81cd0211092e52885350d2e2a6c78d8c4518ee21ac48f871f12fe40ac2e8407794a21a5c1cb80cd00ee2a3a0b5c0bd154a29440668a8f15660174540801114c629745398697072e2ab40928631050601dc54d401194a22acc05e8aa50d2e0334547805d00222ab4092863109aa234453993a10e5501de08d84db13e2179c511401189aa294455980bd154a1a5c0668a8f072e13dc02e8a8111a229cc9d08529188e3fcc0a8814b124e24ac494894f12fe240458a89431a9e10d425c83d9002201dc505816b0236035433089f1126235bc815416b954a2a6c843817f18a502f60668a8f15660e5c52884f700ba02f424782fb13e2008454d8c5f00ee282c3be816b155a1dbc1258d7d0e261c2c3b7805d0c221a240c680da84972acc547830512fa229449488b103861a241ff84d511a229cc2948504817b03345478ab314a2298c05e89f1023625d454d8aad024a16aa05eca51019a2a3c531853500ba245455984f71502) (q (ReplayFast.packedGroup 6 0x2022031c059009200440668a8f00ba2a048ba8b6313aa28ec0318ab300da3404194925b063e27c450583df14c6313c956406d802201648ba8131009201b42ae9259003a0b8a036c0cd151e004402c917513aa29cc296813100ba23440248b6314c228ec48a8a630d6a3ed44a18a0b123a24a418f82950a0e45c402a807f22322352031c04916c628ec008805922ea27540668a8f00ba202c92a8d99143e245453188d11f6a282a02cc0490022033402e814500b2202ca1492551b3230943af880313aa245453188d114e609a40a0811b2546288c2648b63142e4a3202cc14500920044066805d00b21cdc0368b6300c634042a8925b063e297c9348e211c3a449c118900d082a003c47e846f0e19018e0088049026201b40de80590e6e0334031855d24b2007493484d91c3a10a48934063819a2a3c0088049026201b40de89d514e614b4552805d150223445b18a6114762acc02c87431536298c35a894312962474494883f052a389c283918300c6426405b83a280db0044066805d144602fc4ea806d0aa21574468816714e501b605f89d515660164024801100ba2a0406687d70fba203c1778a3b14c201b45ba8a0b060e13545308a3b13aa288c54788d114e62c7c121892f0f1e4242036c13100921f5c4078a3b0fba02fc4ea8aa514462a6c559868d00220334547805d150227c400e806d039a482c1ff810917dd02fe09880490222004202cc1310092004402c80bf13aa04462b491550fae1f744078335023102fe02c8a9b02622a94559868d028a012400880cd151e02c405f8d011b2a04441998a3b14c2282c26a8306817f288c54d8131154a1a3431480cd151e017454088d114e62c7c044852d124e24ac4978929129e25fc58a887b12863a5467d840f017e059e48a811b14c502fe4f880b1153604c45528011085603345bc8d63101e282c2ed8a6102fe0a6c05f4059953604c45528ab30d1a0514314804900220334547805d15022d8c51d81670e421c7c0b688d114e606f44ea80590a5a157492c8d65003a0ffc6439127071649e202cca7311a22a3c48a8a631b463594206840b19b6250c48e892919e20a548c1806300b250820dec569221505b60248a9b0022033402e8d0105de0cac194831f13aa282c3be84d5122a298c5fe850e82cf01240988b6314762a6c5528ab30d1a18a4008816d0aa2059a0b6c04902622d8c0088c4917f216120b3c131154a29cc066805d11a200445478a810a3e15742b48d65122a298c4ea840d19b6250c4a2891d125225fc14a918300c647ea0a2c131154a2a6c0248011019a2a3c02e8a81028a27540b3851f0aa215744688a73122a298c08d8a2316c628ec5308cdb1f6a250c505891d12524f9c14a8e270a0e460c5a4880b1566018c05b812522721a346074167828a275455682a7153604c45528049002210ac066805d150236b43eb87dd1566049489c880f147629840b383330652282c5118307055213a434686291176218c7bf895b12f625ac606823882cf04c402487d7101e36b489c812515662a6c55285d517f2129a0a2c049002215a4a1491550fae1f74092880f066a1752098c011028a25dc098880f1016012455c915502da0a9c55680b502ce199a0b6c05d0ede1a0c340841b082e26440b5c2730489059e008814512ee04c4407880b0a7202d20a2c131101e28ec4058ab3009200440668a8f00ba2a044ea814502ce29cc0b58d630aba27c45fc8a23163e439c497416b819a00440248131101605140b38a73101e298451d8ab300ba24543788a5882cf207c68090c71a050516098880f019a29844ea8a3b10162acc0088a0b028a154426a8307116505164ea80cd00ba29cc0a2891502d61dbc0b3416b8022033402e8145122a26045408a7314162754098880f151e0a9c0b58a23067e2c7c1548a71124e3f6445d416b80222604098880f10160124066839124b6115c05a4167941601240668a8f00ba2a04341868103860ffc5328577144505160668a8f13aa29cc296805d11a204c44078a611476202c55980490022181c52c894307221bc445289f1003a0f7c54d80b5245a1df43b78c2d02cd04c60248011019a2a3c02e8a871d52245453188d114e604c44ea811b14464f9c5058fb7066104c67518010823701240668a8f00ba2a0450d8b0514762e6c505404f80ba2a040248011019a2a3c0e687d70fb2147c2a8855d0ad20bbc4688a73122a298c4ea8b05163e02245058927125e24a44d18b9b16ee22e446989431476298414a84ef0afa15e416e82db0c0a00fc09183c306c20abc2438b108093004436886d7009e44e43628aa515361b744f88ab30092288c5568ac712b6253c79e8a0b069e129a027c0110dba1b5c02780490d8a1b441aa811993e2288c51d82f915662a940e68a9b14161df43e988b0822327544f88a3b14462a9454d862919f60426873896280db29cc46889f1144628ec17c81cd151e275419f8a6114b22c7c29682b5048616442ca847b125624bc25b883b162a21ec469905b01e601b2027c0110dba27c43628aa50092288c0e680cd151e0174540880f1b2a2344539804f1af64c9c470833b1416305c4ea404f80221b744f886c5154a012451181cd0da22a6c314851f0aba15a453189d5205a022417f8927134611cc45d404980221b1436b86dd0da20124407832515be) (ReplayFast.packedGroup 6 0x9f40e18303093a2bfc54084d71821046650582a917a628ec17c81f700222aec1b282cb008e012433180a913f62d4439b80d51cce3942088c943127e24a45b68def019b4b8c84a40a994e62944547852908822aca027c04714e601245288a8f0a52004436586b915661104552404780920d54054804f008e0d5402480cd0d9630245478a5100222aec2aa89bd17b235e4511827d14760f6426e8a8125de02f2023c0cd13e2013c3658c09151e004455d8aa5008e15548b59403229e282c177832b1476288c1548c1b0213137454040478092294406689f1154a1a7c008804f0d96302454789d5008e3b5440c8b4d14462e7450581cd14c6134403e89150552229c0c887e91ca218c4556404793aa013c3658c0914762984067810909aa011a084c04914a203344f88aa50d3e135402786cb18122a3c0088d3b019a27c4188804914a2004c2a18a63122a336c7da8943141628bc18f8c28819b013c3658c09151e012452880111a5e34d44ea8a3b0a86033406783291742298c03e89151a76336c7da89431416247453340cf98120044227854900fa2372066c011009e1b2c6048d351a5e2abc2278549019d013e26a815b0092294455984d5009e039c35c80cd192a27545578011151e298c540806d11ba250c1ac891d255a282a073ca8f002213445318abb154a01f448a8d3b1cb9033602780110d7203342aa940316b60cec41140cd9566012452889f10d621354531804f151e14d427b89d5002603344bf89010a3610dc1ff83d91c96194c39b924c819b2acc26a804f0022012452880bf928a056c036ca8f14c6245469d8cf8809f004426a84d114c62acc0248a51157603dc2a689d50a7a013c35c84df1df22e9459882ef1476064403689f10d62004c1478a7d21fa233c46f89b31152240c05f8bf925ce288c0818e290072071454b8bb707fe195c56c843307b620aa05fc049015101b60248059a58a4a22027c04901ee275400f854d00221354552807d009e372c49290b51446040c08f8a3b166e282a027c4d514c6004403e8a8100922944552867d01ee275429e854d0c7627c4009804f056a2f4451d831108f201644f88ab314760a3c5288697136226cc4528cf112fe055478c8eed0f32090423e81a9109d01662a68bd10022135403e8aa5009203dc08f831f22e24a22027c04901ee02a2024c04909aa0044024855100b2013c51d86d11a020bbc31d8a6309a2039c0fb93e906520ccc511810314160aa426e8a81017e16642cb806d11b222f48118d4d109e225c0d38175251102fe36880491a02013c00880e706520ccc5058a6327d22754032855100b213440368919117a13d472d8d4c80db2aec0818b6d023e1fcc552873717c5013e00880490aa2016451d86d11a023024547804f22ea0c7c4ea8a0b00da298c05f83d909ba245469d843a817f004403684d10092154402c86d11812013c8ba8a611a02496c5478abb14d63e2c750807d262a12c448a8d3b1ff101b626a8048809f01243688c090022154402c8a230206113c26a93eb14160aa48aa89f100222aec54780490aa2016451d86d11a020bbc268815b1502306c026c9c31549012602787a3009e0d54505804914c601345118a730c7600445478d9300da3fec4ea8c97160901b60088d93151e288c50582a909a2298c55d8a731476308464b8e34809f0044024804d144629cc36880e727d22754044806d009e2a3c8bc892716ee0d3c0ad8915053101b64ea8a6314460044539810306aa0afc5054049809a012436880110aba0de44c083f714e201643c58d8d058e480419f84fd171e0952026c0490da20044026855d06f20fdc3c58d8d24022e5a026c0cd063e282c1948011009201b451d917513aa29cc531804d0faa2a3c6c980be819b0044024806d147645d44ea8a73130224cc5318a8f1b260d54065ca0b017f325c7db406d864a3b54313898101cd01260088abb14e61b44024917513aa01b41928ed5009e016449d867d151e364c28f807d14c613443f880cb136226d46c189470d6901b602486d1002201b449985630652496c5d487d680db28ec024917513aa2a9453986d100222aec5478d9314c214b4036855d00fa298c35a80cb1f6a250c49f8a0b123a2db43ce84ef28160f645ae406d8022364c5478a3b009245d44ea8a730da2184c5fc925b14160b8c03e8a6301963eda024caa500222aec511804922aa4fac3ac8f0513e2064c5058a3b05de07343ea82a9151e127454084d7008d018e39692ce8093288c53986d1002227540448049009e2a3c6c980590aba01f4531917901962c144948a0b1362457c46440598da2013c4ac89251105013e40d8ffc8093288c53989d50112004455d8a3b0c2a158c518867d0f6a0b1c26b8a0b107a06d2008c05d019a2a3c008813100b2018c511806d11a229cc065804927d230bc4ea88411475012602e80cd002204c402c806d01962a940318a23009227c4027880b101e29649f580bf01aa27d2065c58f122a1574065406d89aa016400889db101e28ec4058ab30aa2018c09880cd00da431462e89d514c20c1c505406d80b200444ed880b0262012402e806d27d602fc12d89f4817f018c0988aa5054e110a036c0590022276c407880b00c603340248d010aa2007419f920b0832145402c81310022276c4058049251206cc982897918d6)))) (q (q (ReplayFast.packedGroup 6 0x1f0c0088abb14e602d43fc8ab30e8e1d2439b804913aa2a3c296804715362a040668a23064a260452884f70bfa1a94495892912fe250c40387211e3d03365398011150201244ea8a8f0a5a2aec04491d706be032e70d80da816b01244ea8a8f0a5a004455d80b51446022426b8a8123f2394a05acab3008e2a6c352804913aa2a3c0088abb01520c944c08a5109ee135c2968a8123f242543f08d3d136a0a2c1428947100d02a6559804913aa011c54d801115762a9433e86290d1a135c54091f9016a27c405484d514e6239c22989b1039607340e38cf114464cac4778f590bf22a3c2968e528153135c0248011019610ac05440cb816a27c4008804715362aec55284d723f228ec3b88ab3051e2a0434686290cfa01244ea80cb1e321354539883d11ce1f845f3932b11de26dc23e85f91ca614b4260891110ae20a406f81470259032e55d8aa523f21dc4559828f0d1a19f458a8cf1136625f44648f6115c637043cc88570e3e3cd205ac01109ae47e40238a9b154a18a405a80cb0856496451b8a2309da047a065c4d70092004405440b58022135c024833900ea02a626a858680eb15747d640498092123c55291570db24554008807509aa02a203ac0110092123c8ab86d90d1645540238abb01ee135c590404989ae011c54d80750efa282c05a8bd31476012471f832b13ae13a426a801123f22a04552868b13e2011c54d8abb14e620f40658a510dc6205c4e68a8e8197011c54d8011157610ac36b8ab311ce09744d84075816a2a940088bd300920cac2b080471576135c03a89e5130e06bc0c49165168e3de4539883d00fe0d7c91589b1125214349d087ad0896480427e40b597a6012471f832b13ae158402380110d8a1afc0108823009e01d468c861909b20fec27e404f808e02d451e8d5111f901264f880471536004455d8a23009e2a940e680491e9e38ec54788191566371458a89b309ae2322024c04f0092011c0088abb019627b436b8d6c819728ec4f88a23154a07340088abb008e2a6c505819322a61b5c1d28a50809f01240088abb144627c40238a9b065e1afc505877d1566013c02486bf065e011c0088abb1446135c8fc843d155a135441e8a7301b62acc3628a510d1627c405883971e9e2a3c27b85291a7a51444d889b3136a24a44bf89470522391477d404f889a28ea024cf55144623b419a8a0b0552011c2b087d705de00441d38103147627c455d80491566205c547804f015f135c540404f9836437c24e8aa5145a3f62024ca231416011c54d877d002228ec55d844d13e1011e0088049008e2f4c51d804f015e1ae40658a0d1566033496d93f722ba282c1a88a23020603564f881c31259033605780cb0d72012460080af009e032c5068ab3008e29cc0248a5113aa14c45e98a3b0d7203544f88a7d1366156477c80111576040c19f922b200e033454e40d5808e29cc0248a5113aa14c4057804f0196156477c8bd3141a2acc35c80111576283c19484fb1446040c9a18089119a475c4d88a81200e033603d8aac8197056c0668bd3009229440238a7314c6148c05786b9009e28ec0088abb107a48ac4d888cd125214141ff86851c96070c39b80cb14461ed485192db1415032e0248a51008e29cc531852300222aec41e8bd30196033491589b1125214141ff89b3156602bc35c804f14764fdc56689d514fa27c2066cbd301962acc0248a51008e29cc5318523015e1ae40278a3b00222aec1af8103154614649fb89f1150220f44ea8a7d125626cc066850481970124528804714e6298c29180af0d72013c5e9801115760d5492880cb06be040c551851906a22a040f5851115de0f641e6813126c5032e0ad804f015e49441aa8817009229440238a7314c6148c00884d10d722aec2738c2306a207ac2888aef07b20f349b18e4b12321cdc5c340af80222f4c0578abb008e0124065807d13f9032e26b804914a22a940278a0d15661a5c5e98011015e040c5118a3b008e29cc55d858712be45744f840af954a013c0238a73009229440088abb0cf62a04065851f0a46372c5188a631566239c057938c8197011c008867b157620f40248047154a4e84027801114e6294406589b10a0a24ac58a80d527ee1a2c365867d286a301a06acaa500222aec6ea8aad009e011c02480d509a201f43f885870e6e1b2c26540d5809e011c0248011141a135c2c340cb954a011c539804914a224a463e404f809e135c0088a81009e2f4c08c80470c2a29cc0248a51151e14a455d80cb02221bb44ff8ab28197004455d804714e62a3c027804914a214a46c98aa526b624a44d8940b155a03544ab404f80222f4c02381190c2a27540278d93151e28ec539804914c615b45fc80ca8233011c539804914a22a3c294801117a6013c55d8119144638bc4eb882314c6046c1aa8aa704fa0d441ec81eb02b62bbc5408915079a13bc098ce4b12321cdc5b6909482370044268804714c629cc0248a51151e14a45e98d9314762aec552807d279630747658a81122a249c494836906ce2c5c45c894315b215f443f8f0b1fe904660088bd3009e011c6c98a8f14762aec539804914a20b2c1b28355141604644f8915709a2307c0b98c1d13620ffc55288cd220a1a1208ccbd314760be40fb82cb009e2a3c023804900222aec50582a902322a9420f83511046) (q (ReplayFast.packedGroup 6 0x29cc6c98057154a01f45a140578092159c2aa802714e62a3c28f804714c631145288a9b00ae13dc7058caa80af1b1c01380111576288c268835514160aa402b8d351d160ffc0b940578022009c2688a63008e14647ec8915273501260248057010240144f8408180ae004455d8a23008e009c5318c4514a2134454d86ab206e0aa40d0815b1502020451d92ef151e02a40438f071565021e40b86bf1eba070c04340a99fb23cc45834087808e2a6c0d082f30552004455d802709a23f3c46588cf129e22ec41d8e911fb207f438982810f61020602b80490676020440c86bf0fbd0206013815b00922acc0088a51004e011c54d806d103638c2036ca63151e2454867806c80af01245118047004e298c6228a5115362a9402b85350a462a3c539808113e236445058c13102e03da040ca51004e298c02b852314e614d45478049013203da02bc0491446294404389f10152282c5e38ab300ae0202054c02714c6004403e8a81008e2a6c55286291576311452884d1055201dc45d93d510ca256c48a8597129a02646848ab30346066c46b840311d1021e0138a63008e01245118c4503ee3c04008802700fa2a040238a63188a2aec19a8c130fba1b8c40c8817147633b45474081804e298c008807d1502011c54d8aa50c5228ec55d8a2309a22acc33e811f136226bc4d989b712a224746788885205e25fc41f8a6d1e35013e0138a6300222a0451d8a5113aa14f45aa8aba809340dc013815b004e288c4ea82b50092004408180811576043c273404994a201245598057009d01de008802709a2298c0238a9b154a18a47a240578672009c80187db1036039a027ca51008e2a6c0248ab30d46009c531853d188a00444f8801316e6282c5e884f7086e240405f4049804e298c0238a9b20ee35d44f88b731415009e0138057009e01242ae8cd10dae113a013ca5109aa015c5118027154a01244ea8a7300ee2d3c4f8407780ae013c02480111a6a1b6422785590c29015e0238a9b004e2a943148011009e1e2402489d51576037c02b8a8f102e27e483f90d514161df45288c5913e2004c26a8a73274214c44d583dd07ce135c41e8c271236430447d82ab055a1d5421a882b143101d66ea8aac80af004455d80df0092275402b852d1ea9015e7aa80471536009c55286290022013c02489d5157613fc2dc80750aba29449d086911ae601dc51d8d35064a27c40098c2710e623ec65689e913622fa41af82e700fe142c4958b1517de070c02b8f79141501de0138aa5008e2a6c03a855d14a21a440088abb0b7218a46b984ff2742012400f804f13aa01dc4f886d90152070c04340a9865213fc546821d043606fc5a38f7906be459a043c027154a011c54d80750aba29443488011157616e42a3407782a61a442dc83110026309c49f88a110e623ec7718077018232b404180871e1639dc84281fe80eb004455d85b909fe17dc0238a9b004e2a94314804f0f1201244ea931b1476298449e89f10d261dc418880750152250c49f88a519e22db4613932b281619ac3f893a10cde2ab456c86d720b622bc5fc8a0b16da514426c8039044e4c7c7cc40a980922754027931b147617dc008893d13e20c440138aa5008e2a6c3498a61157616e427f86070c16163c25880a914a24e840098c2710e623ec0608a071dcd02a6024801d13e2009c552804f008e2a6c36b8f9d17f20f643be8ed880eb16e44a6895516da309c4a3866b08120442013c04f009227540238a9b00222aec35f8aa1151e01d44f8801d004e1aac528855d19a21ce422784d514e614b406f84d701b62a040f5929b0d0636fc39b814880eb013c69a874f0151009e26a8011157601d4511804f009227545508a8f0d7e17a451d80df14c21e245398d930a5a02d42158027129a25545b6894704ce2f84088c60b1dc6033206fc4d723ed009e0238a9b009227540278aa1151e07dc00e86bf00ea288c2f48a3b00222aec530835514160e0c3be8d9314e614b405a855d09d2037c8958b6d08561e243f88be10222009c0128751155a0466a2880da82232f8413380cd0c1637f44a140cd97aa033206fc42b0a5a1e243de87bf115a037c325864907b212047ce89ad0962352c84b40df929a25545b68861128e099c3058ee3019b215c97d40b5809e01d451186bf180101d602786bf059602a45a68075141502a60278aa10d7e0124008844f0a92185203ac04715360684154804913aa0bfc02786bf103233445ce8a5114e6004c0448bcb03863d741538fd90f82275415482ff1a390186552867d0c521782027c4d501522acc02489d5008e2a6c0088abb14e601d42fb80b513e248b40278397095e3d644068a511446282c3be89bb002614c404482a9118a2f2c03081c909ae2a048fc91d7105a34f41b68ee502b1013e05a80a900920334548804e819b02d44f88ab314760a3c0088103144601244ea89f114760c445398abb09ae20f487a88d9073902d603a855914e602a402489d500221b1c86483b3153e282c51181031a6e23344d884d7245501d60088a73015201244ea8047151e364c29680b513e21b1c0668bab067201d400f8bf701be288c044834f14161be415482f50386263a06fc3390d8e0eb421740cd8092004441190d30c2902d60088d9301522acc0248047153607dc05a8823150e2aa205ac4d70152) (ReplayFast.packedGroup 6 0x17dc2a8842b09a22aec552867d0102253c7bd908b02fe3c8c1f188e920b23d2451d40818c52256c4bd89af16523a743f887f30b920dbc42b8dc1051e2444a244005804e056c0024057936a251c4d88049004e298c03686070ad2360c4ea400580222aec5398027156601242688a63008e2a6c540883d000a015c36e8a45151e24546c28939154a1d3c5118061144e40b41ff89d5010e15a403687f080c3249c4948b771362124c2784057800a004455d883d150229cc559802709a2298c0238a9b13e20d549168a0b00ae2754293806506160204552867d00c2288c19282e900fe449482640618616022415480608103009c024801106aa282c531805713aa01944f88047153629cc2938abb107a0c2c52a83ff000a1b140438a73004e298c2938011157620f4540804909a21fc472984c70112158c30b8a2280db26c44ee89b480af015c00280111566011c55d8a8114e62a6c0368453154901b66ee804880af001419d8027009200445408abb14e62acc2688a63008e2a6c0e1805710362a3c6c28be51272288c55286c50d0a1a0c1ff873708a20b54729405783860124002833b13e2271c55281cd17ca288a002c01115762a045398ab30092009c5318047153628ec03689b1135e00144a88cf10a3e149c4ea8057154a114c46b81c307fe02044f883550efa282c76c84eb20b1020636e8bb900360cf410d821d27b6464202bc011157620f451d8a7300da26c44668929004e298c002852713aa02044528057009225dc50586c51476004455d8ab3008e2a6c4f8877d1e0e0c1451188b10656070c589408180222aec53980490e6e19f43628977010e1a0c50583ff0386454c2868a2300fe0cac8e082e70712315a036c01115022aec0248047212a1cdc33e81250d8a18440434005947629cc5598011008e2aec4d889b3125225fc51380050e8e10342448aa500ae27c49168e6480af0124013801115761d3c8aa87b4800b011c54d802714c629cc0088a811362247403b84d1157620f40368929144e0ffc4da8947136625fc4a88a3b15660124215805715e61c841468081154a1b14002841111e624440438dc10f2e27c426085f70b22181c4118de114c1021e39b8680800b004455d8929144e24744a880270092134453180471536000c00283e30c5a021c8724057808e2a6c0138a6314e6004454089b1123a01dc2688abb107a01b44948a27136625fc4a88ab3009210ac47a80570e42020420883e30c5a13cc043c4ef0c8e084448a922d1416158c5dc408195662aec9a081f908a501de1f58f2080db26bc45c89b1123a166427880f90af9015e47a8a7300222a0455d89b11252413403f8a27136e20fc4d98a3b107a009c55984d114c6011c54d884b00da275402b8a230206023c0488fc721322214166839c80db212c48e88ad0106426456c8fc70e920d9c44281851f5213cc05b80b30741015e4a88011004e2acc024842b09a2298c0238a9b065615a402b8aa508220ecc4bb83e30c5a1df4916864a80af2acc55d93410d1a0ba2027cae304ce2b62024c355141601240238a9b010200843be806d023a013c28c8047004e298c6228a511536004455d8a73107a148c02b89151216338455283ff1c11015e528802714c6148c02480770656004428c8a81008e311455d8567102e015c3ef86bf1a1101b60238a9b14a227c43558021009201dc195802714c6004428c8a81188a2aec559806d0ace021c4de8a730a46015c791864b20a220e431788e920ce13cc1828919147630540b4939f2099015e4a6805712a9021e03b8011008e2a6c0138a510a3201b402486e327ed02060248077002214645408a51004e298c0238a9b15761d3c55286290d22020433e806d234e03dc539408180ee1464528802714c6011c54d801101322a3c48a8d3b121634bc5394077804e298c0088049008e31145288a9b1576275400f853d06aa282c693907900ca13cc48c891f12462d04585883f0e9e2a9403b8d090c521a4415582ad0322068c15b8081038637145f786731566100c3ab83b7105626a451d88b7028e0da4149408186520b9410a8be506be0a041ce8a3a809f009c023804f01020d546934081804e298c0238fd9002214645408a9b14a2013c4f886ab01022a9455d9315234e29cc01080490656155404f8d1511aa035c08583552285020602780270092011c1aa8d27010226f4539408194a2009c531852300920cac0238a9b009e27c435580211fb2004428c8a81188a2aec505877d1f662c1c48a894d12aa159c02bcc151706413453c84f2809f01243a783550092011c7ec80110a322a04528802714c62a6c55d8aa5262a1a448d3811d14e50126013815b0092015c2b380110aaa364c0138a73008e2a6c528804f13e21aac51184d114c62454537890b07fe2a9403683550d7e282c3be8e8b055202a202bc047153629440138a631446013c4f889d516e640da027ca51004e011c54d801100ae007c027851911ba1874036c06d1565013e02780570092147c023802714c631142a68cab13aa288c53980890d8e009c0088abb209a249c5bb93631732040c8eb404f80ae012428f8a23008e009c5288a9b00222aec552807d0c521a44040854d14e64e8441e804f1aca34d49a04081804e01f400888dd01ce34d45594057809229440138a63008e2a6c00885670aaa))) (q (ReplayFast.packedGroup 6 0xd54068824b217e2cb412993928497017408190bf0466135c12540d181a211ac3838701069a4bfc1af844906aa00dc26b8389049700144e287bd09ba42fc55b8a0b14c629cc4c58a23207a26546da8ae115ed0346068858d049642fa12ac53714c5092e1198b3f0e1d09165c68a228447001455b8a73266a364c28281cf99b232d2041c231070e0a5a01dc005156e07dc3c489d514760c54539853300ba2a040a78a8f14c223443e48999132a267c4d085950b26164460a8879128e20fc82e85071b624b2c305808307fe09145528c7d08163c9c2618c9d1222244c48b88571052219c4248635039e088c42e8019055600ea122c7650d0d090e1aa8344847305445554235831608d2112cba30449089e118907524a617b210dc3e115b108561e18475106d01f69c9810700f9084625684a10c3d07fe57592b0822b04541ae407d91fa01f20fec18d029107e643e884a83b73d8402741cb88c6117c57441c786123f520e2c6030f06217c42541bfa0723e620dec64125e906d67f283ec836709044cb8bcf132a3a6c4b7862910c906be156882e83530dec964419f9f4e091a004c1070011064e09d8c6481ff14ec18487c7134220fc4cb8bcf00463a6c0338c0505560ab497a8c7b07d20f6c07f88290746224c14781a6810b14ec1f4808525ea352402f8b0f126d06160e192d282e7049c0958f5082db4db4033864482d309e44024167a5ea0aec325415b8a4a460483284f308fe0f8c4258c9b105d05663fb831682ab4094621414995d60d320a3c2a91fa5051683786a903423302098c36315b104b695a882481bf0e2c3b58c390e9604ec06f412987c619042ce88648247265460a899d12fe12642458daf04bd047e35d811f071e45ea08fce41071e491a08ed28f23c1046e1fb86bb17ea047c1c9811d14e20fdc6c686bb0cbe046c54286850aba28842af85570a3e0ffc26b8ab71eaa1f244ca8a8f182a264a08ec11f14e20fdc35d811b17ea047409183790726157c092cbd30689048e08e811f0d7629c41fb8d8d0cbe046c5428dbd1262135406d8123003a04942ae834506fa0bb48e580aa824b0fdc6c686bb09fa48047784123823e0fdc35d8bf50abe0e4a08fc3f70d76243c32f411d8d7615dc589411b87ee036c0d9865e822306b435e91c2821f04fc939410b8036086486581df006e01bc43440f789321cfc56c40e78c522fbc1328c4281bf465476682ec81b3074c1b082d68093268441f899515c2012206bc9d90eba0b7a067c157074502fe20e86c111c502ee3bb8e20816f16bc29540b58d9a0fdc2ab84cd14e23802059c45f0b2e15e2054c7af251102664cf8947132a2db42df40878d1e43b481085f48103099c1b7407d8466266a036cae31ec2215a030d0511e51015e39785fa809b057c04d80d8809302ec89f40479b3e284a022c5210a0a10b46674027807a34b2008c83101c1001602480050faa009c5478011261234ea013c04900ae27542b4804d00222aec5478a3b000a009c02286630dae1344531804714e6056c540891500c1011e02b89d5009a004455d8a3b000a009c0228355141601242688047225a26f47ec903b14450186215852100c201b484a826716b2307c24c86fc80af01340088a8f1476009c1aa8a0b14c6056c48a81da809b00440028027008a0d54505804914c6011c54d8ffb10322754754806514e61f545478d93009a27c43be830b199a288c1928bed16be01fc4939178809b34d40024045809200143ea802714c6004403e8a810092001436b84d115762a3c48a8d3b008a29cc6c2804d14162d34030805722f22fa403f835f175a040a026c02714c601146c28a7300fa00445478d3b122a2a040238a9b154a18a402480050dae134455d82b5009a27c43be869312a60f8c0408ffb147627440308057144645e45f4832b208d02065478a6313aa143c03287e91232337c5a08c15081a2ed4794404d83ee009c53180451b0a29cc03e8011151e34ec48a8a81008e2a6c55286290092001436b87890856134455d806100ae45e45f4807f009a288c4e8902d246501361af8bb0808b009c03e8011151e34ec48a8a63000a01242a8804d008a41dc51d8fb5033d01164f8804d004e01f40088a8f1a762454531804715362a9431480050092134455d8045110a1fa472789b113aa2ab43fa8ffb02060cac0944045808e2a6c02681a1154a1a4c013807d00222a3c69d891514c62a042688abb008a246448f8b6d168222d4585915b0fea15f476c812307c63ca2026c0490aa2001436b8a0b17f235d48b580ce808b012400286d7004e143c15481bd14450016024802714c6011c54d801115762acc0028551009a2a3c0438aa500fa232434c80810d1a2a0448a89b113e20d543be8951008a3b62043c42310463aa2040c049000a15445dc8a0b0102288c1548011009a2a3c01384d1008e2a6c552807d119218a47154081809200142a88c48809b012400285510102312402480050aa202045dc8a0b148a28ec013801109ba13440238a9b1576288c08182a905e201343148e2b023d02060138011000a2acc2688047153627c41aa922d1416020451182f30552021c552867d0c522e4a043ca230092004401384d115763aa44e1881b02050206002804912ba0b2c013804900220d54505804715361df4559922d13e2298c00284dd1502) (q (ReplayFast.packedGroup 6 0x1403d91f900e201f43b78a23154a2adc3af8ab30d2a1cdc3dd8a3b0332137c9d0407d80f647e4038876f0ffe0e3c02a8a9b002a1ddc03e9393012e02b45119289014502b617682e703e20834102865a8147001403d8a7323f201c43ff838f00fa4e4c01c876f154a2adc3af8ab30d2a045c39b80d901462c544ce87cb01b6262a051c7bb0ce619c460681d31f31025e03d91f900e21ffc1c7807d2726014203ec07b23f201c43ff8055153603940cf40558c7601ec8fc80710ebe4904063805517a6001403d91f900e21dbc5528ab70ebe2acc34a816f0ffe0e3c04b813f239608ac09b80d50f7a0d54505811516762c6c2c484df000a025c165807b23f201c43af876f0c761b7c3ff80ad0146159402f810f14c6111c27e4055818e2f4c002816f01aa01ec8fc80710ebe1dbc5528ab715661a5439b87bb1476066403e835500a901f603d91f900e21dbc55280bb14e6102c0a64055800a1ef403d91f900e21dbc5528ab70ebe2acc34a816f14162c6c3ff838f00fa2b2c4ce8b15132e2f3c06a873725a6074c31d86e10dbe045c2c4805514664a24539405580aa3da402f89d514c6057c87840c782de031c03d91f900e21ffc06a80f301ca091a079c07b23f201c43ff838f272600e494480a3800a01ec8fc80710ede2a9455b875f15661a543ff81170e6e29cc96880f2812f001403d91f900e21dbc5528ab70ebe2acc34a87ff022e1cdc8e5823302de00e404b80a301aa27545398533255e267458a80f381e628ca063c3d70e1e4d3c1a5816f01aa0614002807b156e1eec8fc80710ede2a9439b875f156626244f88777001a0b2c0fa863b17a6423c1aa8b351412085c10c80c726f906161df807b23f201c43ff838f09be05347078142829b001403d8a7323f201c43b78aa5156e1d7c55986950ffe1cdc3dd85ad0bc64cd49578d6525a626542068b1919a9035603d91f900e21dbc55287ff071e288c068800500f647e451180710ede2a9455b875f15661a543ff81170eea1cdc8fb87bb027e026c0538cc713aa29cc06a853325a6265c4ce89951342070c4a78b15182a20fc1d48b531476504c42b802f06e6227c5dd8e7103aa0534576913482df001403d91f900e21dbc5528ab70ebe2acc34a87ff071e1cdc17780d9144644c417381c30136029c88f89d514e62c542998a1c81b300141258ab681a3001439b8ab705ce0bb4177818481071df415e407180e2020c1eb8708810701c4384807b20e601ec041880923f1020e002807b00e21c24385823123f20e3c01b926914462adc1bd8a3b05fa128c242835f01a211740418a9b0f7a1eec400928914e603544cb899515c20b5c16c81c3012245fc55280d923ea07449b380db07960f8c53140d5800a2adc8fc8acb0f922acc4089334810701ec8fc8083101201c4827408380f647e4038870b0462388495a8709094a17cc1c783cf17a640dc0028a8114e62adc99a8a8f147647e41848c511b6a26540c88c150cba04b43668b8880e3020c7d38353000a01ec8fc8083002a1c9c55980d104ba035403881b9161a20942ee816f1d664b1a06ac005156e1a2c35686af044e29444f8811f025901c6002807b14e647e40418727002a09747d38ab7147601c407a80d101aa0e348d640d5800a2a0455b87c7134220fc4ca8c1515c2288c51d91f915661ef409692c706be0e3c1ff80d505b22c2401b92cb0386024424292bf09ca27c212ec38b04b746b4096408381064902125c2fd05ee4bb2096c005100604b44044171800a41c409692c88107001403d8a8115361c4c55b91f90f7605c41c5926920662dac547825b154a086c0418e21266a00ec65a8327132a0b9c60a807f0495086e002821b156d096e0028ab70f7641a410d4171800a1ca403d8a9b156e47e4511817116e22cbc5478a3b05fa096c4f8901d215e42e474583ff04ba26543e49163266a3b14528425d800a070c03d8a81156e47e43de8ae1182a0b5c965835f14e63884964425b800a1c4c55b87bb03ee086e1aa8f9e82e3288c54d8aa50436001403d8ab70d1e37ec3c491f70dd20d4c51d82fd265e0d841b18995182a096c6d492d3092e05c212dc07b23f20d7c0a78a8f1502070c16a825d0497001455b8a73266a411210dc00500f62adc552868f144637ec07a871301a247e43de87bb04960d4c51d82fd265e03544cb899d132a26840e981d1129e2c545708c15107e192432382d92042096c1c6838f006e12149448a730122023c10d425b80f647e40a7825b04bb011c40487ab04fe388212dc005156e29cc4689335212e001455b87bb14e64cd45a98b1881ab1ef406a424b800a01ec5118ab723f21ef40e1913b1476035617e8ae5265d0346002807b156e47e43de87bb0466297c8a48e1b14461c4c1af837b14760bf457e83551416034454d8d511f3e16dc552868f265e36cc4ca819115c230d418b40d180f600341198991165a47e470d837b22920d545058a3b09460e341af8a5f14461c9c00a8ab3148603548bf407b80ba034407784e3262608cc03d87111b8e452457c846b08924a6c1ca407b81a2138c989824b00f6162c677424b81a203bc91d825309c64c4c119858b1832092a129c005156d092e26e84d715360344077923b1566138c98987bb0d422d14986898b133a330c58a8191062e38440e180371b8a2a2c55240d197a6) (ReplayFast.packedGroup 6 0x1748db8bf280af015c340407b810e011c3d3875f1bf601ec586825300e2014402e8a9b144602b404b8aa4815b015481b82fd0d1e1f1c4cb862901470aa445d408784a6053c99a8dfb01ea1c4c038805100aa017454080a3015a2a3c54d8a7311a2288c5528b1d05fa18a43478cb505a617d46258995133e2684205817b056230544a3883f105241147f282d1010e212a056c0a304a6053c028805d150202f40388397029e1c4c12993350ebe49a452f80dd015a323c3d487a700a22a6c5528b1d0c524e841ec821b08aa006c01d40bda66a2a3c54d8a73154a073c96540ad871612a417682e703e20c9c01d40a384a6053c99a871300e20e5c028875f049a028c34083ff015a4c1401b8809027e16b405e8b7b05ce0d5417790ab132e2a6c91a8a0b0efa3e1205ed335048a141453940ad8ebe01740a7824d01461a041ff825300a22a0491c80ab951e29cc52892cb1122267c8b18a9a81471d7c36187a7191e200480d880302821294596926c812f089c620803680f749a462d8e2080e344ec51d40538db6006c2b290d880a301441a3875f0e4e45240298eef0cc21b3c1aa8e8e80a71d7c393870900ba0f3c252927880a31c9c4dc404b8186012a006c005156e16b471093350a0e29ca004c38b00ba0024018800d05da4284139809706990036004838b00ba052411692890012003402e838b029209dc9348269029e014c40a8273226208b402883d50a2e4d6408283270f0a1752029c031006a0e2c02e8c8f240a09dc0a440098012014c6478d2b027e4ad451a4053800a2adc02e838b001207fc0fe9131076a0bbc0388053044201fc0068a8101460c7428b92690e6e02ac01b80a71a723d5454d89f11476275491a8f630a66265403d8c15227241140a78a8e81571cdc91f876b246e44e403d40a3800a01741c5800903fe07f489883b505de01c40298221031601fc00683450136027c9838d391eaa48fc88a80a3132a49a460a85ad256a4cd428340a3800a003402a87370ed644e455b85e5222a265c4b386f713d62a547e58a0480a70e2c8a283270a2e34ac934873706360bbc02e81fd18ce01c4110818b04520034086811500a6029c129803b22723d0c03dc0550f8e265c5568fd9075d014e00293070156144c3b58211104900261c5805d05da00240f281dd2562014c09c809680a70e2c00682e70636376c17681dd0e660824875814f00a6465471080df00f617ca029c38b05da0794006926915360344552400b9f3e094a004c00507160b9c17782ed0386003402e800b03e20634004834d027649a439b8ab70bca445491b899d162a19cc552400b871636fc958928901b6014c1e892fd000a0e2c6df82ed001a0174015800b032649a439b87650cfe0d542ea85eb24c615bc00e8ef11a4d01ee24f87b280e3472c004400d800a0e2c02e8a81156e0034038926900f60024116818d256a38841769131151e4cd453980ab00fe0c8c18e8327208a3364855407b871601ec17680a3256209cc1a640a3801a017404bc1070016014a03ec05d1502015448a857c80f70e2c02e81ff000a01c402e838b029209cc89882ef00fe49a42d68ab70a2e3f4404f84d914e619945314071801a0e2c038807b00fa4004958407d80ba2baa03dc0050e6e2adc1c582ed05ce070c8c382ef0ed61de45598aa51fd20692038c00d07160174004818d00e20bb2004c009069901c6002805d071607f4898800d24d62a9439b8aad044208a413b8235006e1dac2568d2b00e201ec0558323063a03240628825022a084203dc005156e2acc34a805d071607f48988a81013e275403d8815069e2a3c5058ab1132e2ddc95680bc80f700144ea8ab715661a54177863102ea0b2c02e8a8100aa0d1426a82b514c62b3c29f921f132e259c3c386ff0e26118c33082b307b200fc97a4071800a2adc559869500ba0e2c0fe913105de18c403f81751502015418d83270642282c4ea80ab14762b3c26a8997133a267c531896712fe21e429f86ff2426329490f82ad039500361c5805d006600c4038813f026e052404d80a724d2331c53b8235001a07f489883a900f63c24847807d252e1af49438219084a0e6c21f865c80fb0014121407b8f3e1e8432d407187160bb4038926923424652038c00507160b9c17782ed03862adc556873700e203b40ee8dbf13e22a9434e92d125e101c61c582ed001a319407280710cfe0f4457d865880e300cc0068193198e0e2c17382ed00621e040f88813064e137c01d4055854e00143dd807b23f22adc03887370ffe1ddc3b7875f071e2a94559869500aa2a6c00a807d001a025c0518a0b015a0bb417381c303e20c843398a3b162a1952056c00500f647e403887ff0ede0e3c02a8a9b002a01f404b80a314162adc00680c713aa0c3c552807f014e29cc056832d07e62942063c09b14a502b6002807b23f201c43ff876f071e015454d801500fa025c0518a0b001a2a94056865d018e404c176913101360492063c005156e43ac36a807f0136029c52889d51fc629ca056c07b23f201c43b780551536005403e80970146003412781bb0cb2081c1099130814700341e88661036e404c1629130812f001403d8a2323f201c43bb807d001a1dbc0fa805515362a9455b875f15661a5439b87bb06aa282c04b8bd3211e26246d989f103221b54504409797a6))))) (q (q (q (ReplayFast.packedGroup 6 0xc47c4245960240f20becf7b02f908763f1884b126e170c10e417387c61494156810b1f52216c0b98fde82b71a849118997129e2f3c0c9899516da2ddc3a487471ef619ac0d2885b10ae056c033805f0ba5090e4a78b7711764ebc59e41559292055211fc3e9080a4db442b823995da47ea048c5cd01221992118c1e50d1108567a9820187b6042a0d7c7e70f92268441f8995182a2b844cb8bcf0552270442a8e152046061a0b6c16d126d05f666590070e76122c095821480af1dbc38580e900ae3ce435e917f0aee05aa085c2ab035d001e0be8827000e20ac147897102661e4c0858724836b18a42a082010e8a12fc11c823119461834305859515e608aa0cdc19b1921052e3e48995182a141420589a1107e267c4a38997129e06d4117814b180508e638f8cae816f05442ca80b681f70ffc073400380060f1c07d41cb839603bc91d41438712050a10ac215165508d63de857e80af03a43b7805684672b445b088da846318a43a18b64845f04ac887422d8fca16cc73a422b8b6a2b62098c3610261076e4198934839703ac0e58cb103b5072e0e58708827b230c364801b0279077e11887770e1506b60d681df062d073e0e78cef037506963a48c54827b069409e422996da295c6dd8ad8844f43e45b38ab4844b08bc0dd42218d2a1d048618ac8843f2f4c00241e7856a0c3403e41e185520024511418f80aa094c5528ab301be2ef203cd289045a4dc40f38079013e063a015c02b03c10876133819e843714741ea8426831f063c138808683a30744016421988b212ac86c42178c6e18e44744213806e0eec0788212842b0984112421383b60d32108c7190e2e212a106ca7304a6082c5314209964605c20e2c07f013a0b6c9358c3c836b1d143a1868f0266215c47581b524521c843c681c482832f4c06f40b58c621d345b24063816a0504031416982d2467c95a4201897e15047c687910f320a1c1008407041216d442d8847041a08e40a98f0f272d083630691210b2a4262100c4bf0f320a1c11f8f8d0a8210d42188f0f2032080430685b50b62165457a4209897e182c25c8238840f023c4154205932a18cc60a8b4109c107fe0488300823b2f7408e41fd83d62c4a0d5c7c5132e2ddc7f0410b8f2611f43cc406fa01e106c00d84cd149e0a74085825103561ecc0378869251d07e63538dd283eb05940e8861e800319dc1328c4300023622022c5af008906de02a81b683e30aac8d440d78d6e035a0f7c7bf15a503fe35680fe81671f9c05941e18ae616a20eec57308dd076e9898a8081d703ac54040ef81de2a020e9c5d9150107462d18a80839f11ac54041cb88da2a020ddd0bf150101162c88044837311fc58741b7888a094a0a3c2f7028d035e39380d6809f1f94027413d8abe04f20d2c3b5043d067e3f185d683331f940ed406d8fca01b20cac55f0491064e18486f483230694129418d878227820c5c7e515c506163f28e5282f74c341294175a61e094a039c55f00e505be26a8bfe82bb1b245c2414d902605720a4c767167105062af865082771aec52641398ece48e209bc6bb0de5049e2ad8bde824b16446cd4121a66a094a087cf4304a504364c58252820b48d412940e5879a0fe203ece2300f9013600d8565009a039207ad28f20d103960f2801b01c903ce2c68a8081cb1b2407281e1193d03960f285ef043a09bc6e140df9416094c1848a3a81bb1a5433940d980aa2acc1298d5f1549001600289c481ab00142b840c7800a2a62062c0051349030e0028318817b00142a240ad800a4b92055c0052679025e00292b8810f00141a2407d800a27ba03dc005068501c6002834080bb00144104051800a209201dc0050dcd00e60028abe801b0014028814f00e20034043803900f62adc0028abd00ba24541cb8a81151e2a6c5398aa514c602ac01d8cb50db6006c300407b800a2adc0028abd00ba2a0491b87c5132e26744ca899f129e2ddc45c883b162a30544a38a8f153629cc4688aa514c601f44f8837120c22d2403b909f00820c4c2058ebc80730034043807b029e01c4028875f0dd200e456a870908ba0f4c12980ad00ba29cc99a839715021e2454d8aa501561a3c04b803b0db63d92056d33500aa01745408a9b11a22a949608cb480730014043800d00f6053c03880510ebe1e245528355015a2adc02a805d15021ba499a9237017a265c4cf894f1172251c8a4803901862a3c54d8a7311a21df429586290af215f432581510429030e99a805d15021ba404b8a72815b01440a78071001a021c5528397015a094c002898d007629ca056c005015a2ada05ec7c9196a0c2450040ad80ba2a04028814f001a021c552807b0ebe02ac36d801b0abe1c24237849b280902ae9d080aa8077017454d88d10076275465a8fed1445025e3e28995182a2d244d0883f133a2c5441d8997129e01545478a9b13e216542c99061208a18a4189840b1896010c75e8195024e43b473f40878ebe01ec8a49288801b01ec3af805d229241d40068b0d1c423acc04b9269245e45fa006c005156e1d7c03d80e9010e3ce48bf90752292015c36181ef24d2070c345845d029e01c402a805100ba2a0499a8a8f153629cc4688a5113e21f141898997133a26544cf88b9107630544a385790b02416c00684b90b2a048402081f901c1021e03d875f01d2) (ReplayFast.packedGroup 6 0x19411d84f3055a0f8c415889b11ea08f45f7826519ba0602060cabb00aa02ac4ea8aa514e60c3c032868f0c524abc11d8c37132e26744ca899f05560ab45bb8b1516da305443c936326562ed41f18f29021620ac445885b108a2f3400c8f3f018101f61298b7114c601f406a853b028a043406aca0b01aa01f407b8089026205844f387cb132e05ce5e7894f153605cc52841618eba05820b9c77d15b503de02a8a0b01aa04c403e80b1157629cc54d817314460aa407b8a51188a1a9c0d7933b132e26744a78b77179e3dec45d890109e618b4033805f037223a40d18f8281ef04c450580d5157605cc511807d016210ac3608565099a03dc02a82a9153604144f8877d0f96265c4ca8bcf117617c47e38ec11086005c5ab81c9045105ce54d8b7b020a1df43e58997132a253c5e78c1502e62b6c52841738eba05cc43b8bf282e71b047ae81eb037504c603e81310a7604340a2c08914a104c603e8a0b01aa04c402a8aad15363f640a280a91186288c44a8a50828b2a6c08289f103420422098ca0b00fa29cc5568fd90262035606f821f01aa079a098c055153602fc0a28c4514a21a9c09881ae828b01540cb8a23009b0c9c02640bf80aa2a6c08289f10efa1f2c0a28a47132e1c74155894f16ee2f3c561835b0c9502263e686c1251e07a2026c15d009901f65b8825314c6282c044807d139635ac7a9407d80fa02fc5058089225a1d7451189d514a22dcc4f881618d86356c94440bf9536282c044821f00aa0584511408980fa02fc0618a0b14c602fc54d89d5188a29441878065186606ba03ec25314c62a6c505807d02e61d740558a7314462754044821d020615ec7ad421d93aa019415483f103f227c46e48a5082e7282c531821f00aa288c54d81619fb227540a4c2a9047501f62fb807d04a6298c0b08a0b16f602ac06f87c9132e2f3c0a440a181422da20a4c149153505865058abb14c6015405580df0f92265c54d89a1107e265460a8b6d179e2ddc5398aad1fb2275451d829926c6295c45d80651ef641941f58173043a0d9c7ef414993aa1df482b407d80fa094a06ac81d05420c8411580f480fb01f45bd8d270eba207436084cd02722fcc7ae91c10f6e0df420b81eb149602841d882e680fb01f400f8d2705421b0c638407d9416298c0ae807d155a057406a8a9b015618ac0a289f081ab1334360881d01561c4c0a487690f722a6c08289f1006e0a7c0d081d302c2074406a42618b223ae211dc53f00ca190a105c5b9041640f41ff899519921a02115c16106fe0ef2113c4bf05521a84113879b1bea3f544264129959626545708b6d16060aa41b58997179e2ddc4a786a10b8e01dc0d98128834f2db46f98a6882fb265c4a787150efe05f203ec7ef00f905e639d87e321e6329c30d900719962cac0bc8261047504a66258ad910ae216c760864f025217c2040c7e505960e5c2e18b5901024122098c243132d024615480910d422ebc1b58f7b0c5a216c47b882f1dea023c447409595e6214c0988ad911320b5c0e481a6808b0aac3df8b49037e216c1b98677113a39c40c0402785520dc42c88b77255a1f9c70a8855117620ac417804510da220404a8f6d0456009a108c7c9132a2b844ce897f132e2ddc091826d23f502ee0ea8df712dd00463e4899710aa0aa470a88bb16ee06cc4ca8c15117202ec356801081770aa43e489971c2a2ddc0d9899515c226744bf826f105202ec108812284df0aa402f8b1a817720bc414885b04223f6a034c069017614720b3c7c9132e2ddc0d9894f037a3dec62582ad1f52059a136cdf5226506f63df87c9132e2f3c5bb8077038e3dec31688e9058218f40de422b8b6208aa135cb771da22ddc27783e31ef620c401342698c521a3c3e4899516da267458a8997129e2ca47bd826910b63ac408581a30c4909a6314868f189509762cd916e833316442d987e5172206640c5887f004e25044cb860707321f22013cb77004d054e39b8b7c804f22e427880270af9010e5f088bb019a010c30581531b11024e75f8baf0086024a12bc2cf06dd09462cd84bd1fb908ee11d8490849f253c5e7819316ee195c5f091611ef6506c758417d932a2db44ce897f132e259c3f1817c834306843f3862b0f96291c4cb82ab055a253c5bb877f0c963ea40d9c5992745061683481e50e6e4a3c17692a500fe02ac0c241af8a764a9a07bc01b201e116c20b83fc81671a540d940038fca149481e85c31abe265c4ca820b11722db452b866b0fea195c001401181ee02cc0d784610b8242242c0808f002106be1b0824f026102ce81e8997179e0aa474d87e710aa265460a89c1134220fc570899d12fe259c45c8b770a4a3c940d79023011e1c5c22f80b30b2e3f8437d85c11d86095c3cb40f78e7e126407b824f90b620ac47b808f1dea1422126c7e503163d8432b8c428493091c12487731e65092e20e86888493091c5158bc4848f107465f9288847318a484690950fe2195c2e5885710b6091c4ad897b17e223bc280810b10ca246445e8e9b0471091e56c88e510b618a44a78f7b117606fc08583e30796191c23b846883ab120424184ee836714943e4899d162a23bc4ca8b6d211a25fc4cb8bcf16ee295c32b8ad910b6042c6258e9b0c6a47ec41585f11da2120c0d94181830207520aacacb132e2f3c0aa4003906a)) (q (ReplayFast.packedGroup 6 0x13426a8120809b015428f86c3118629cc2e1853313aa013400d806f1446160c03f8127005900f655989951eaa30545b685c3212a412439b835f0206079434382ed07fe28e2012c0251535008e011819d0512409c16183a3055a055c444806a804b2aec0128a0b020a1df48a087c6804b01545e98a0b000213a4559810513e21df451d87c7132e26744ca899f1342253c5e788b910762db44a3883f0316009401e8083007e054498885b30c12181c1338541019900f651d90ed010a040a012c055004a120424184770c96436c317862d23aa15fc440803d105d021651d89f1020a1c4c11b871d21da416c0e08aad06be070c18b875d0d12435c04b403f80aa1f1c4ca8b6d0316268441f899711722f3c4a780770106429c66e82bd0c9600fc07c80fd055608d41cf857d07860d9c2e38b10810701540c58e7f10961d4c326819e80ef4c4403b408183e2076203bc1db0b4100e626686c105bd00061298a63153601540008085141601dc01c8a8f156605d45528537132e2654314894f16ee2db40bf8081043e079c18789d5015229cca0e8f7b11760ab47d480c0810301545478537156600e404082591576093c048407794c62a6c505807701be079c17b813080ef01540008085021e05d44ca8b6d132e2a3c29b8ab31416020412c8abb00ee093c51d408180aa3dec5e7894f0a6e164456e8d4713ee2b9c7c181f280ef020400080851416042455d810f02ea265c5bb8a8f0a6e04946b0807714a21cdc1234081800202140878175132a2a3c29b8a0b01020534041408594c62a6c0008bd30bee021401c80d51416037c02a87c7132e253c4ca825915662a9451d862902fe21940b382a90a7e043451189d50bba0e2c04f80d124d1035602a80391416037c3e38997129e26545b6899d162a3dec33e8ab315762a94048818f25a61fcc0be8629179a2ca41b283690472173c0aa824d03ee0352042cbd30002021450580df00aa09640878ab314761f1c4cb8995129e2f3c570819302ce14fc29d810d13aa29442ee841d14fe2f1451182a90389021602a8bd31416037c3318001021e2acc55d8a3b0f8e265c4ca894f179e3dec5b68ae10326195c0428a2302060aa48a98b03176e3a6c42b802f1096227c79181d6810b01540008bd301be043c5598a3b0f8e05f45568997129e2f3c0c9899d120217dc07b80fb0492294429d80ff190a06f404240fb80aa1f1c4ca8b6d0cae26744bf899716ee29cc086815b14ae19ac11f825f106a06ac42c40f780022f4c06f810f0f8e265c4a78a3b15662f3c0c985f719021c7c4ea80f7049202a40b940f780aa1f1c4cb8f7b179e2ddc539810d02ce05b456140f582d20022048c05500721f1c4cb899516da267458a867d15762a9496987f3210e1fc431480bf0256125412b40838002031c3e38997026205ca03bc0550f92265c5bb81b300ee26545708b6d179e253c0878ab31576288c09482e1028e2c0c154826b10ae312c0f7864e810300043e4842b0cc6020402a8997132a2db45598abb14e6288c52b809081031f244cb8967129e265402a8c1516da00045598abb14e605e452b8aad02ba02040dd81eb02b100061298a6315360004041821f01be282c18781e713aa03d418789d5206a03ea07ac1e501ea0dfc952400195360004041929514162f4c02a87c9132e2f3c5bb8a51188a2a3c51d86a71ef607e471380f70f7e18b40e388e88293288c1548148829b01545478abb16da37cc6c98a6914e5020e0a08a63153600040418537151d020e02a8a0b0f92265c041800d1fb205160f088ba810700045e98a0b010601543e4899516da265c5bb8abb154a2a3c51d8bcd17c2506c13440838cc600045e98a0b085628ec0a68083118605120a6ca8f0d821f244cf8947132e2ddc4ca842b0f121efc1548e271446241c02a8a8f157630545b68d9314e645e41338a57008505267a989d4828b01545478abb0f92265460a8b6d132e364c5399179041a099c7bd88bb034e295c5ac83c90bf21bf2041c7c9132e2f3c0414131a106288a060c2b705722e02000c00104a502fe02a875723c502d665e8bc120a6098c7cc40018002298a03ec029109623c441483ed0335000654d807d018202fc505800d102201547c485e504b229446228aa5155a14ec44a83ef01ee288c4ea892712b6265c831935b016a4abc53993a10b8a0c340009220817f0304408807d154a1a3c0238055018204c40068aad099a01f42f288111416043453987cb017e265c43a88bb256a0aa46958a228263282c06f814d03cd03060608a9a81d703ac6fd81ca818301f450580c11f1229446228aa50c5214ec3e280f7132d03ee7c48a4114a23114552862901ee265c0bd40f780aa090a060c07d1416030407d8abb154a0154314868f02621f1c4cb899d132a253c7bd8b1516da22ec02a862916520aa407b8a23206a28ec0c5810881f7030450580fb0263037c0f38ad1167e2dfa07dc05500fa2a94314868f14e6043455d80c114164abc4cb899d132a253c7bd88bb162a2db460a932b16b203de15480d503ee03ec80740d58c5227c43be86251e5103062158a0b00fa17dc06080d5043e01544ea8aa5144618a40a440d59576275402a853f154a0c3c957899516da267458a86290d1e0b2c27f842b1652015429f830f255e267458a868f132e3dec5e78b770c52) (q (ReplayFast.packedGroup 6 0x28ec05c807f01822ddc5398d9322f200fc282942300760974334804280ff1f244ca8b6d14760664084407584a62aec26a93350f9226545b6807501b63bfc03f4075954a364c03a40e78f4a187a071c00b04a5015602a820a808b0154022401180aa0042021c0550085024e02a809281670154059409980aa026206ac05510a9034602a85ca819b01545e440c980aa2c0a063c0551651030602a915a817f01545f040b980aa2f3205bc05515ad028e02a866a812f015432b409180aa49ea046c05522ed021602a8e78810301540cb407f80aa514203ec055243d01de02a8bae80df01542be406b80aa3b2a030c0551d5d012e02a8884808f0154432404180aa22ea01fc055184100ee02a87f0804b01543f9402380aa15fa005ca9b004a2a9402a802314160964005800109d21a3c314803b0f8e265c4ce8995133e253c4bf8901162a30544a38a8f156605fc01f8a3b036a13545399335016e4b2c2d7840b1176052c1568e9500f900fe02a803b1566002c547868f0f8e265c4a78995182a18a40118a0b04b2000427484d514e64cd48a592cb1fe62d242d7807f081622ec7bd808d05521c7c51189ad1bb61df201dc023001a18a43478a0b007a1f1a011c025154a002c0008abb14161a3c3e3899516da267458a80bf182a265c26a80550c5222ec7bd82ad00aa2aec539933504462d647cc400b800200940118a0b154a1a3c01f80410f8e265c4a7899d1076002c26a805503ee1a3c3e3899714762acc4d0883f133a2c543148a73117600f47bd82a914460e2c02392b5025a2d2c3ff80dd210e045c20690310075011e1c593172019002e5598a3b0c5200044f8877d001622c48459139038607341ec8a2302d20e2c898804b05da021c064809b09fa1ffc30788088083008c01f8025154a282c40a804700822aca023c2a901ea288a020c0550c5222ec4cb8aca807f2f4c0118811000200945058aa5007e011c408800d0c5229cc01e92af0a3e14bc2998a5113aa133436d801b10ea08643db92b5053a2e2a01fc05513e228ec0068629141600240718a22804700945528abb004607dc0008bd314761a3c3e38997179e282c0f88f5500aa18a434787c7132a2db44ce8b15165202fc335803b80aa1a3c3e3899d162a265c31481bf0146039a011c055004a2a943148abb0efa27c450592370bee000427491150016265c4ce89951342253c5e7883b162a2db460a883f1db202fc594803b00462acc33e91b3179237144c48e75078204ac7948154804701543748aa513e21df476c84810c522ca405f8a0b0bee13a43c4803f1476008c3358f54804720d44b887230512448c83280230172080a01fca0b13e22a943be8ed909020af41548a2306ea135402a8aa50c522ca44f88ed914e600fc9d08a51237e018201fca730552288c40e84e9085608cc4d689d5078214cc6f780ae80770154552894f1db212043148abb165202fc98a8a25155a39d43f98cfb1e32243438a812b06de06fc01f85ce804b2a6c035802514160004037803b00ee010426a876f03ee2a3c565899f128e265460a8ae1132e2f3c3c4825914e604842d792cb07fe45fc646807303ca2944511839709723bac11340419596265460a89970f121c4c020827500a241d471081a88083015438980e908ba2a3c12c8a7300824b2c31f83ff117645fc15481e5144501de03b8aca807701bc03586a11596265c4a78995182a00945058259000213a44f88f3d155a1dbc0408e9109aa2a3c4cf8947132a30543c4866314e604842d792cb02463f941ff818d0d0210ac01d4081929e282c4f88f3d155a1dbc3be878904b21c4c074870b08ba01040f6816b0d06092c01d404180aa2a3c45c894f0d4229cc09085af25963dec2bc85810b2a01045768fc7172a20a2037c06b1596265c4a7899515c2267441d8789004a282c000806f00ee280c039808109aa020e3b78f390ad502063b78a030d920d241048a2306be0aa413d40779fb200f602a803c80e745fc9af81c303ca05c40fd8a2280df1e2450589f10efa3cf45568a030ede28ec45881c322fe1a0c01d841b260a46b40b8406b80aa00945058001156600347ec8b7109aa04843e4803d828a265a012cabb000202bc01e80250f12000454d810f151e2b2c116899507722db45568055151e16cc08c403d804a1e2401e80c70f8e26540008a5100de01ac7aa8c1516da170c29790952092141439b810307fe08c2035c0250f1200f406387c714a22a6c4ca8c1516da265c1708a0b00023d541cb85c30a5e3c34035406f80aa00f45288a9b004a1e2406387c7132a30545b6899d1076265c5e7894f177e0b845058663000227c43be905100de28ec1478657031622c47de885b06ca2274040406f872e3d54035c0550b8614bc84a90491ef608bc133904d034a081c1b7403d80d600040128a9b159626545b6803d1eaa425482487370692040a01ec001004a2a6c5658995182a01ac364803d13aa05745118f550b86384a035ca9b004a48b43e38997129e282c4f88f3d155a1df445c8bcf000213a47c28055085617dc38f8721057a01dc3df82a9135a192c51183c3049249742bc404d82064d0a012c025015e000201cc75d00721c2a012ca9b004a2aea01ec001066e01cc67e801b027a078c04d8195006d00960128a0b00022acc5e98a3b007a1f1c3e486a714a2) (ReplayFast.packedGroup 6 0x25fc41d8ad910ae506c8158032806b003455d80a9266a003a019c87105162bca018c2a9010a18e441581d71edd00be4618058805b1aec9448ee1083a154c63687791c4204ba015c41d0d76238a013c1cd132e26543f6804115c21d0c0ff82da80371a54297801b040a1f2a010c785169600540ef8e20803b2a940668ab2801f364c06c400d8282094c007814f001e0964071801d0eca16ec1ff800d266a1f244ca8c1514e64b2c547400d81c6007400791ed17a6282c00682590c7628ec5568a8f14a215043e48997132a267c5708c15128e002451184d514c62b7402f8026803b003c505800d003a4cd43e4801f955a2a94318803c803b003c505800d155a2a3c552863109aa298c01e8eac80371a6c05b400f9576094c5e9801b003e003c0178a7314c6040c122401b803e003c00d802f0086038c5e9802114e600ac043801d005a1adc0fe84cd151204dc050402b8d6e2fac5668db7030a2aea010cbd30036007c00780e30d6e00bc0218021005600b655d825301c62904855899516da3054539909502a637ba015c6b7004213342b280d702762a2404d83891b7e03b2010cbeb159a0c9c6db8dc2803f003c071801b0086046c5e9802b006201c4016811b0042007a018c0e30036046c35b816e805b094c0628f5b132a2b84026401f805a057c00f402d8d6e156c86e81650e5a00b40d880da8057038c00d86b70236300200fc03102361adc010801f23d60d4200fc55b0d6e2ccc015813f024d003e12980e30086006c5e984d5001e00cc00f80870d6e137c0278035018600c43e4899516da2b8455d80390e6e1a0c0e180370e5a28ec51183571f9d00e60818024806f1adc8f58f5e803f038c021801b17a6135400780330d6e00d400f803700f6044494440378712318a01ac4cd0a961074461927e8067177c35b80890a9e057c04e92890a3a4b1453a80210312034c8f091430226039c310400f81c61adc620928f006e278c64983bb06ee04d407880330e5a003c1a640338d6e1ecc072865880571adc74b805323c9006e129802f003600ac01a8aba8057006c5e9802f0086038c5058abb00c62a9451d8a73021a298c2e1824500d6083401d836706d2102c334885b021601da00dcabb14162a9426a801b0072045c5e9802f008628ec5288a63202a265c4ca89a1179e2db441f8f61017201b442d8887005627542a78047006601d2015c3ef040231e200dc04301c6018c266803917a600bc505801b0056015403a401b94c6006c025814880ab021c027c0a716d100ae2a58063099a177c0af861f00560452025c0a7071243fc944401b8a96177c0af809d0036187c015937301a500e655d8a0b154a012c01c8bd3005e010c2fb804f26ae28ec52889f1132e26744ca89a116ee20ec5b6883f0172062c036888709aa298c29d81630366212c144819d07461acc0ab404b954a00e45e9802f008628ec528869b0f8e265c4ca89a1179e2db441f8f610172062c036885b110e011c4ea84d514c608541f74047947617dc05880a909aa040c5118a63073e0aa474d81568073282c021854b01c61b342668bd3005e012c5528039010e007422c8419082a00dc03a84cf014900e601c81f700c610ac31d8a3b14c627545568ce90a7e01943188997133a265450a804716ee2c545b6859705560ab415484f301723d840c58e3318860f045e140398a961b342668727007248ec93387090f6600dc251820f08b1012e071804317a6012c03a809f149200dc1c3807880971b3426680a9201e106401b8055154a040c5118aad20a60aa4318804b136101563939266807740f45b7803a806700cc2ef80a70435014e2d38b3280731b34393865a806b2a945398a510d3614bc6189112805f094c071802f0086042401a805300aa038c5e98109023602ac3e4899716ee00e42c78298807303bc0e986b701e606ec1eb84710e4e06b401c40538212014c02ac6b7037602bc634805480a71adc09c8060806b042435b80af006a00c40298055844a0172029c15f03a61adc266856503ea187c39681d1036206ea01ac0af0d6e014c02a803500c30eec0dd403582121adc01a805d837642f40f58c1080ab1adc1124053899a159409d81390d6e0474109402f84a62aec50580af17a6014c0848aa51476298c539810d155a40f40358631133a26540408077162a2db415582ad0172028c05a8f99005e1a745e1889f0301014e552804301c61c9c0e78763006e045c5e9810901d602bc2fb87891476298c539810d207a01ac4cb899d132a267c5bb8901162a2db45708c1510f202e4428883510ae24d448b884300a629449d0869b2442023479684c508620f6c23285f9144601544ea4053821a28ec02180e30e4e073c07586cd00a601d402a936307b21962029c42b021a298c2fb81f700a600644ea829926c63b1c23f859e80ab242401b81d302be026c0a14053899a014a027c69d0d36277a021c253151e2f4c02a8043157616cc5058a3b14c63ab429b8add0b22265c4ca899f0132019c02f88b916da251c037806101c221fc02740439576038c021811b00aa2f4c02e86b70b6628ec52885410f9226545b68c4d0076288c39b91c7238230ec2dd4055957602bc07180430d6e298c084805514e501d608180ac8087094c55d8a8f00ea2f4c12a8a63154a1e243e48997132a2db460a899f128e)))) (q (q (ReplayFast.packedGroup 5 0x2274047805b242e00c48a5801c80331c5c12086ef030e040407c8022802b13545398bd301be002c000811b001a2acc52886ad0f8e26545b68ae10012003c55d852f1476288c80582a9133a25fc33186e900ae020c3898073024609b4776400f94e6288c5e98a3b06ca4124057400997a6037c0068ab30016000408d8a510d5a1f1c4ca8b6d09aa29cc004800f157500260068ab3015e4254824906b0e6e0d7c0658aac800f0e2c004876f004100168e38acd1b6e318a000c25317a60064002800b154a0034559800114c64a8450592250c76288c154807d132e02440208635244a26744bf82a90d2a36cc0248b1b00be20ac003813302ed00069508bd3003200140058001141609640068aa51566288c91282a909aa29cc00f801b002a009c52891ab13e100865e9800d04b50066129800d15664a840008a0b154a48944cb8b7704b200645318021021a06cc5398995182a2d2434a802917a6037c00580150dd2268441f899d162a25fc5e7863b05961fac1c581df025a1cdc3ff811723f602ec3df9413008900860008bd3001a2acc55286952542282c912801914c600a46cb80510bba267458a80df00160e2c93480210ffe415405381c301ba19e43df83ff1ea601a42a789d48053267458a8aa50002282c0068785268e0644336803c803b0a3c067401997a6000406f800b001f00241c5825909b2036c52f93930eea041c0ee8ac08003094c55d8bd30002001400c40019576003c0068bd3003a000431d80df141628ec5528ab30cfa298c34a9225019a063c4ce812b06ce2c54014810d14e601ac05988ef10b6042c03e402997a6037c0068ab3019a28ec5059225133a2c542d6835f0d2a17dc27f802913aa027c2a782ed18161472014cbd31476282c0068ab3244a26545b6899d162a25fc4cb8bcf16ee037c066836702561a5429f8065006600d4014828d0442090416140358a7e06ac12f8481230900ce74d81b30f7e031c2e74029825600a45798f7712e22b646898725091500760068bd30cfa063c26a8a730b8602ba007c25315762f4c06f800f00332f4c00681030039003e007803317a6037c0068abb09aa02f43e48997133a26544d08b7712fe2db441f8019141628ec5478a61156619f453180bf012e3e3487b941b2246386200cc0bd17a6037c00687c9133e21e44ca8b6d133a25fc4cb8b771576282c51d8a8f154a2984559867d14c6275405f8097018206dc65d86952836215c1288843078a0062019c033001f4cd4006800f157500ce01a80b117a6037c0068abb09aa282c51d8a8f154a2acc33e8a6313e23ab434a80cd031e14dc4cb899d04a20d9c1b485bd16ee) (q (ReplayFast.packedGroup 4 0x7945668db707fe417a002c00d1566000400a800914c6003c55d8259000a288c154800d15662f4c51d80df001618ec3e38997133a26545e7804112fe2b8474d801914a2058c00d90271096007431b80d5042e20a45fd801f0e7a12d47c6401f909602540458f86803b2bcc4b981f7001a2acc5e98a3b0002198c4b78fdb1dda35f4246875a803700045e980df001627c4004802e80332f4c06f800914c60014511800f15760004005802d13aa14fc45f400f801a2acc000800f002b1abc35689f111862942007c00514462f4c51d8365055200040048a63001a2acc06f800b0f8e265c4ce899513422f3c4808b6d15c220fc74d9023019200948a98737034a070c7708af30d1229441f284bb07fe14ec2184005801a2acc000800f000a07b455d400f8d5e1ab44f889c914a100165e980df001a1f1c4cb8b7702120024531899516da28ec0c58ab3012e0b8442b884305960004005800513e20a3c4ce883b0cc6216c44e8e6d001e06cc44389a1107e267c4a383a3005629441309374801f14ec29f8016801313545398bd301be002c000811b001a2acc52886ad0f8e26545b68ae10012003c55d8259132e288c00a8aad01aa0aa404280b70a5e28ec80589a1107e30544ce897f11722f3c3318db3163600640918fdb10ae2b6442d88871056) (ReplayFast.packedGroup 3 0x402c5bb810d1566002c31d80010cc62aec12c801101760842003d00b0002198c068809722a6060c42d40038002000c0038aba8027265460a810d14e6003e007800080070b2c0048a6317a6037c006800514e640f44ca8c1516da267441d897f132e2ddc0868ab31476002c00086630146034404b885b10a22b64437889d111a003c4f8828f1cda000c07f8013002a2bcc0ea84bb1af9005681e899516da028c4d0883f182a265c5e7819d07463e0c0498156800700045e980df001600240028a73021a298c006903d132a30545b6800f156628ec04b80a301a2216c4238a510006005c35d80b1010e07f40dd400fa38e))) (q (ReplayFast.packedGroup 2 0x14539903d132a30545708b6d021a28ec005800f1446001c04040038012298c5e980df001a0014539903d134220fc4ca8ae116da265c5e78ab31476000c51182a90102402c74d801501a20d9475d803f22a61394003401597a6037c0048a63147600340028a73207a265c5e7800314460aa474d899515c2) (q (ReplayFast.packedGroup 1 0x14539810d207a265457080030d161abc35689f114a2001c55d82590026047c5118209201600445564007801a2acc00186af13e200245318bd301be) (ReplayFast.packedGroup 0 0x6aa094c50580010cc600345e980df001628ec559800914c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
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
  intro h58 h59 h62 h64 h93 h94 h102 h105 h123 h125 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3258 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,Z4056,Z976,Z976⟩,Z1748,Z2450⟩,⟨⟨Z477,Z3445,Z477,Z477⟩,⟨Z1163,(R (R Z4138 u62 62) u126 126),Z1163,Z1163⟩,(R u6 Z1924 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3656,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1384,Z2175,Z2729⟩,⟨⟨(R u1 Z806 1),Z3830,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1567,(R Z2302 u41 41),Z2855⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z3313 u126 126),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1004,Z4074,Z1004,Z1004⟩,Z1786,Z2484⟩,⟨⟨Z512,Z3508,Z512,Z512⟩,⟨Z1207,Z4154,Z1207,Z1207⟩,(R u71 Z1994 71),Z2658⟩,⟨⟨(R u7 Z697 7),Z3713,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1406,Z2224,Z2766⟩,⟨⟨Z860,Z3864,Z860,Z860⟩,(R Z1612 u64 64),(R Z2355 u62 62),Z2890⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3341,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4103,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1830,Z2551⟩,⟨⟨Z553,Z3566,Z553,Z553⟩,(R Z1293 u58 58),(R Z2033 u8 8),Z2679⟩,⟨⟨(R u71 Z732 71),Z3759,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1423,Z2240,Z2811⟩,⟨⟨(R Z897 u66 66),Z4020,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u1 Z1644 1),Z2393,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z433,Z3390,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4120,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1866,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3618,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1354,(R u121 (R u105 Z2106 105) 121),Z2695⟩,⟨⟨Z775,Z3791,Z775,Z775⟩,Z1539,Z2265,Z2835⟩,⟨⟨Z929,Z4037,Z929,Z929⟩,Z1699,Z2416,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3263 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z4060,Z982,Z982⟩,Z1754,(R Z2459 u64 64)⟩,⟨⟨Z484,Z3470,Z484,Z484⟩,⟨Z1174,Z4142,Z1174,Z1174⟩,(R u7 Z1965 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3665,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,(R (R Z2194 u41 41) u59 59),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3835,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u93 Z1572 93),(R u105 Z2315 105),Z2859⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3318,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u93 Z1035 93),Z4091,(R u93 Z1035 93),(R u93 Z1035 93)⟩,(R Z1798 u67 67),(R u57 Z2490 57)⟩,⟨⟨(R Z521 u67 67),Z3514,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u57 Z1220 57),Z4158,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z2002 71),Z2662⟩,⟨⟨(R u7 Z704 7),Z3719,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1410,Z2228,Z2783⟩,⟨⟨(R Z870 u2 2),Z3875,(R Z870 u2 2),(R Z870 u2 2)⟩,(R u94 Z1617 94),(R (R Z2380 u102 102) u126 126),Z2899⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3359,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4107,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1839,(R Z2563 u58 58)⟩,⟨⟨Z563,Z3572,Z563,Z563⟩,(R (R Z1319 u89 89) u122 122),Z2043,Z2683⟩,⟨⟨Z746,Z3763,Z746,Z746⟩,(R u94 (R u93 Z1457 93) 94),Z2252,Z2815⟩,⟨⟨Z903,Z4024,Z903,Z903⟩,(R u1 Z1656 1),Z2398,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3415,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1132,Z4124,Z1132,Z1132⟩,(R Z1876 u5 5),Z2606⟩,⟨⟨(R u93 Z612 93),Z3632,(R u93 Z612 93),(R u93 Z612 93)⟩,(R (R Z1372 u89 89) u123 123),Z2117,Z2700⟩,⟨⟨Z784,Z3805,Z784,Z784⟩,Z1544,Z2269,Z2839⟩,⟨⟨Z937,Z4042,Z937,Z937⟩,Z1707,Z2421,(R (R Z3129 u29 29) u62 62)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3298,Z141,Z141⟩,⟨Z991,Z4065,Z991,Z991⟩,(R Z1769 u3 3),Z2466⟩,⟨⟨Z493,Z3479,Z493,Z493⟩,⟨(R Z1184 u8 8),Z4146,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u7 Z1973 7),Z2650⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3689,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1392,(R u105 Z2198 105),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z845,Z3841,Z845,Z845⟩,Z1578,Z2330,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3323,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u93 Z1045 93),Z4095,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1820,(R u57 Z2499 57)⟩,⟨⟨Z527,Z3521,Z527,Z527⟩,⟨(R u57 Z1232 57),Z4162,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2011,Z2666⟩,⟨⟨(R u71 Z717 71),Z3733,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,Z2232,(R (R Z2803 u102 102) u126 126)⟩,⟨⟨Z878,Z3883,Z878,Z878⟩,(R u94 Z1624 94),Z2384,Z2907⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3376,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1102 70),(R (R Z4111 u62 62) u126 126),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1846,Z2579⟩,⟨⟨Z574,Z3578,Z574,Z574⟩,Z1334,(R (R Z2060 u72 72) u102 102),Z2687⟩,⟨⟨Z755,Z3778,Z755,Z755⟩,(R u94 (R u93 Z1509 93) 94),Z2257,Z2820⟩,⟨⟨Z913,Z4028,Z913,Z913⟩,(R u105 (R u65 Z1675 65) 105),Z2406,Z3096⟩⟩,⟨⟨⟨Z459,Z3427,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4129,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1901 u69 69) u102 102),(R Z2615 u59 59)⟩,⟨⟨(R u93 Z625 93),Z3641,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1376,(R (R Z2140 u41 41) u58 58),Z2712⟩,⟨⟨(R Z790 u72 72),Z3817,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1558 u29 29),Z2273,Z2844⟩,⟨⟨(R Z947 u67 67),(R (R Z4046 u62 62) u126 126),(R Z947 u67 67),(R Z947 u67 67)⟩,Z1721,Z2427,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3308,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1000,Z4070,Z1000,Z1000⟩,Z1777,Z2477⟩,⟨⟨Z503,Z3495,Z503,Z503⟩,⟨Z1198,Z4150,Z1198,Z1198⟩,(R u7 Z1978 7),Z2654⟩,⟨⟨(R u7 Z688 7),Z3707,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1402,(R u105 Z2211 105),Z2757⟩,⟨⟨Z852,Z3860,Z852,Z852⟩,Z1593,Z2336,(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z368,Z3333,Z368,Z368⟩,⟨(R u6 Z1060 6),Z4099,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1826,(R u57 Z2506 57)⟩,⟨⟨Z538,Z3555,Z538,Z538⟩,⟨Z1272,Z4166,Z1272,Z1272⟩,Z2022,Z2675⟩,⟨⟨(R u71 Z726 71),Z3754,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1419,Z2236,Z2807⟩,⟨⟨Z889,Z4015,Z889,Z889⟩,(R u94 Z1629 94),Z2388,Z2911⟩⟩,⟨⟨⟨Z425,Z3384,Z425,Z425⟩,⟨(R u7 Z1116 7),Z4115,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1850,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z578,Z3614,Z578,Z578⟩,(R Z1345 u59 59),(R u121 (R u105 Z2098 105) 121),Z2691⟩,⟨⟨(R Z763 u8 8),Z3784,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u94 Z1518 94),Z2261,Z2830⟩,⟨⟨(R Z924 u3 3),Z4032,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1693,Z2412,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3437,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1153 71),Z4133,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1918 6),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3651,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1380,(R u105 Z2145 105),Z2723⟩,⟨⟨(R u1 Z798 1),Z3826,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u93 Z1563 93),(R Z2297 u41 41),Z2849⟩,⟨⟨Z952,Z4051,Z952,Z952⟩,(R (R Z1741 u66 66) u102 102),Z2436,(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3259 u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z977,Z4057,Z977,Z977⟩,Z1749,(R Z2456 u64 64)⟩,⟨⟨Z478,Z3446,Z478,Z478⟩,⟨Z1168,Z4139,Z1168,Z1168⟩,(R u6 Z1925 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3658,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1385,Z2188,Z2730⟩,⟨⟨(R u1 Z808 1),Z3831,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1569,(R u105 Z2307 105),Z2856⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3314 u126 126),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1005,(R (R Z4075 u62 62) u126 126),Z1005,Z1005⟩,Z1789,Z2485⟩,⟨⟨Z513,Z3509,Z513,Z513⟩,⟨(R Z1210 u72 72),Z4155,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u71 Z1997 71),Z2659⟩,⟨⟨(R u7 Z700 7),Z3715,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1407,Z2225,(R Z2777 u62 62)⟩,⟨⟨Z863,Z3866,Z863,Z863⟩,(R (R Z1613 u30 30) u64 64),Z2359,Z2891⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3351,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z4104,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1834,Z2557⟩,⟨⟨Z556,Z3568,Z556,Z556⟩,(R (R Z1295 u30 30) u58 58),(R Z2034 u8 8),Z2680⟩,⟨⟨Z735,Z3760,Z735,Z735⟩,Z1424,Z2241,Z2812⟩,⟨⟨Z898,Z4021,Z898,Z898⟩,(R u1 Z1647 1),Z2394,Z3052⟩⟩,⟨⟨⟨Z434,Z3405,Z434,Z434⟩,⟨(R u7 Z1127 7),(R (R Z4121 u62 62) u126 126),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,Z2594⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3619,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,Z1365,(R u121 (R u105 Z2107 105) 121),Z2696⟩,⟨⟨Z777,Z3792,Z777,Z777⟩,Z1540,Z2266,Z2836⟩,⟨⟨Z931,Z4038,Z931,Z931⟩,Z1701,Z2418,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3295,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R (R Z4061 u62 62) u126 126),Z985,Z985⟩,Z1760,(R Z2460 u64 64)⟩,⟨⟨Z486,Z3471,Z486,Z486⟩,⟨Z1176,Z4143,Z1176,Z1176⟩,(R u7 Z1967 7),Z2647⟩,⟨⟨(R u70 Z670 70),Z3666,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R Z2195 u59 59),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3837,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u93 Z1573 93),(R u105 Z2320 105),Z2860⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3319,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u93 Z1039 93),Z4092,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1799,(R u57 Z2493 57)⟩,⟨⟨(R Z522 u67 67),Z3515,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u57 Z1225 57),Z4159,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z2003 71),Z2663⟩,⟨⟨(R u7 Z706 7),Z3721,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1411,Z2229,Z2786⟩,⟨⟨Z872,Z3880,Z872,Z872⟩,Z1618,(R (R Z2381 u102 102) u126 126),Z2900⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3372,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4108,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1841,(R Z2565 u58 58)⟩,⟨⟨Z567,Z3574,Z567,Z567⟩,Z1322,Z2045,Z2684⟩,⟨⟨Z749,Z3764,Z749,Z749⟩,(R u94 (R u93 Z1462 93) 94),Z2254,Z2817⟩,⟨⟨Z905,Z4025,Z905,Z905⟩,(R Z1661 u41 41),Z2399,(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3422,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u71 Z1139 71),Z4126,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,Z2607⟩,⟨⟨(R u93 Z616 93),Z3633,(R u93 Z616 93),(R u93 Z616 93)⟩,(R Z1373 u123 123),Z2132,Z2702⟩,⟨⟨(R Z786 u72 72),Z3806,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1552,Z2270,Z2840⟩,⟨⟨Z939,Z4043,Z939,Z939⟩,Z1710,Z2422,Z3211⟩⟩⟩,⟨⟨⟨⟨Z161,Z3299,Z161,Z161⟩,⟨Z992,Z4066,Z992,Z992⟩,(R Z1772 u3 3),Z2472⟩,⟨⟨(R Z495 u3 3),Z3488,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R Z1186 u8 8),Z4147,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u7 Z1974 7),Z2651⟩,⟨⟨(R u70 Z677 70),Z3690,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,(R u105 Z2200 105),Z2753⟩,⟨⟨Z847,Z3854,Z847,Z847⟩,Z1579,Z2331,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3327,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u93 Z1048 93),Z4096,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1823,(R u57 Z2502 57)⟩,⟨⟨Z528,Z3524,Z528,Z528⟩,⟨(R Z1237 u29 29),(R (R Z4163 u62 62) u126 126),(R Z1237 u29 29),(R Z1237 u29 29)⟩,Z2016,Z2667⟩,⟨⟨(R u71 Z720 71),Z3735,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,Z2233,(R (R Z2804 u102 102) u126 126)⟩,⟨⟨Z880,Z3884,Z880,Z880⟩,(R u94 Z1625 94),Z2385,Z2908⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3378,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4112,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1847,Z2580⟩,⟨⟨Z575,Z3579,Z575,Z575⟩,Z1336,(R (R Z2061 u72 72) u102 102),Z2688⟩,⟨⟨Z758,Z3780,Z758,Z758⟩,(R u94 (R u93 Z1510 93) 94),Z2258,Z2821⟩,⟨⟨Z916,Z4029,Z916,Z916⟩,(R u65 Z1679 65),Z2407,Z3097⟩⟩,⟨⟨⟨Z460,Z3432,Z460,Z460⟩,⟨(R u71 Z1148 71),(R (R Z4130 u62 62) u126 126),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1909 6),(R Z2616 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3642,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1377,(R (R Z2141 u41 41) u58 58),Z2715⟩,⟨⟨(R Z791 u72 72),Z3820,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1560 u29 29),Z2276,Z2845⟩,⟨⟨(R Z949 u67 67),Z4047,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1722,Z2430,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3309,Z187,Z187⟩,⟨Z1001,Z4071,Z1001,Z1001⟩,Z1778,Z2481⟩,⟨⟨Z506,Z3500,Z506,Z506⟩,⟨Z1200,(R (R Z4151 u62 62) u126 126),Z1200,Z1200⟩,(R u71 Z1988 71),Z2655⟩,⟨⟨(R u7 Z691 7),Z3708,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1403,Z2214,Z2759⟩,⟨⟨Z854,Z3861,Z854,Z854⟩,Z1595,Z2340,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3335,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),(R (R Z4100 u62 62) u126 126),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1827,Z2541⟩,⟨⟨Z550,Z3559,Z550,Z550⟩,⟨Z1277,(R (R Z4167 u62 62) u126 126),Z1277,Z1277⟩,Z2023,Z2676⟩,⟨⟨(R u71 Z727 71),Z3756,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1420,Z2237,Z2808⟩,⟨⟨(R Z892 u66 66),Z4016,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1630,Z2389,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z427,Z3385,Z427,Z427⟩,⟨(R u7 Z1118 7),Z4117,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1851,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z579,Z3615,Z579,Z579⟩,(R Z1346 u59 59),(R u121 (R u105 Z2100 105) 121),Z2692⟩,⟨⟨Z769,Z3786,Z769,Z769⟩,(R u94 Z1519 94),Z2262,Z2832⟩,⟨⟨Z925,Z4033,Z925,Z925⟩,Z1695,Z2413,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3439,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1155 71),Z4134,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1920 6),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3652,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1381,Z2158,Z2724⟩,⟨⟨(R u1 Z800 1),Z3827,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u93 Z1564 93),(R Z2298 u41 41),Z2850⟩,⟨⟨Z967,Z4052,Z967,Z967⟩,(R (R Z1742 u66 66) u102 102),Z2437,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3260 u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z979,Z4058,Z979,Z979⟩,Z1751,Z2457⟩,⟨⟨Z480,Z3467,Z480,Z480⟩,⟨Z1170,Z4140,Z1170,Z1170⟩,Z1958,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3660,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,(R (R Z2191 u41 41) u59 59),Z2736⟩,⟨⟨(R u1 Z809 1),Z3832,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1570,(R u105 Z2309 105),Z2857⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3316 u126 126),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4076,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R Z1794 u67 67),Z2486⟩,⟨⟨Z516,Z3510,Z516,Z516⟩,⟨(R Z1212 u72 72),(R (R Z4156 u62 62) u126 126),(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u71 Z1999 71),Z2660⟩,⟨⟨(R u7 Z701 7),Z3716,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1408,Z2226,(R Z2778 u62 62)⟩,⟨⟨(R Z866 u2 2),Z3868,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u94 Z1614 94),Z2362,Z2893⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3352,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z4105,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1836,Z2560⟩,⟨⟨Z559,Z3569,Z559,Z559⟩,(R u94 Z1306 94),(R Z2035 u8 8),Z2681⟩,⟨⟨Z739,Z3761,Z739,Z739⟩,Z1427,Z2242,Z2813⟩,⟨⟨Z900,Z4022,Z900,Z900⟩,(R u1 Z1650 1),Z2395,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z437,Z3410,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4122,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),Z2601⟩,⟨⟨(R u93 Z609 93),Z3620,(R u93 Z609 93),(R u93 Z609 93)⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2109 105) 121),Z2697⟩,⟨⟨Z778,Z3799,Z778,Z778⟩,Z1541,Z2267,Z2837⟩,⟨⟨Z933,Z4039,Z933,Z933⟩,Z1704,Z2419,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3296,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4062,Z986,Z986⟩,Z1763,(R Z2461 u64 64)⟩,⟨⟨Z487,Z3472,Z487,Z487⟩,⟨Z1178,Z4144,Z1178,Z1178⟩,(R u7 Z1968 7),Z2648⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3668,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1390,(R (R Z2196 u41 41) u59 59),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3839,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u93 Z1575 93),(R Z2326 u125 125),Z2862⟩⟩,⟨⟨⟨(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),Z3320,(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102),(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u102 102)⟩,⟨(R u93 Z1041 93),Z4093,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1800,(R u57 Z2496 57)⟩,⟨⟨(R Z524 u67 67),Z3517,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u57 Z1226 57),(R (R Z4160 u62 62) u126 126),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z2004 71),Z2664⟩,⟨⟨Z709,Z3722,Z709,Z709⟩,Z1413,Z2230,Z2792⟩,⟨⟨Z875,Z3881,Z875,Z875⟩,Z1622,Z2382,Z2902⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3373,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1099 70),Z4109,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1842,(R Z2566 u58 58)⟩,⟨⟨Z570,Z3575,Z570,Z570⟩,Z1325,Z2054,Z2685⟩,⟨⟨Z751,Z3775,Z751,Z751⟩,(R (R u93 (R Z1480 u89 89) 93) u125 125),Z2255,Z2818⟩,⟨⟨Z907,Z4026,Z907,Z907⟩,(R u65 Z1670 65),Z2401,(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3424,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u71 Z1142 71),Z4127,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,Z2610⟩,⟨⟨(R u93 Z618 93),Z3635,(R u93 Z618 93),(R u93 Z618 93)⟩,(R (R Z1374 u89 89) u123 123),Z2135,Z2703⟩,⟨⟨(R Z787 u72 72),Z3810,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1553,Z2271,Z2841⟩,⟨⟨Z942,Z4044,Z942,Z942⟩,(R Z1715 u2 2),Z2424,Z3227⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3300,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z998,Z4068,Z998,Z998⟩,Z1774,Z2474⟩,⟨⟨(R Z496 u3 3),Z3489,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1194,Z4148,Z1194,Z1194⟩,(R u7 Z1976 7),Z2652⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3691,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1394,(R u105 Z2207 105),Z2754⟩,⟨⟨Z849,Z3858,Z849,Z849⟩,Z1585,Z2333,Z2882⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3328,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4097,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1824,(R u57 Z2503 57)⟩,⟨⟨Z529,Z3540,Z529,Z529⟩,⟨Z1269,Z4164,Z1269,Z1269⟩,Z2017,Z2673⟩,⟨⟨(R u71 Z721 71),Z3746,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1417,Z2234,(R (R Z2805 u102 102) u126 126)⟩,⟨⟨Z884,Z3885,Z884,Z884⟩,(R u94 Z1626 94),Z2386,Z2909⟩⟩,⟨⟨⟨Z421,Z3380,Z421,Z421⟩,⟨Z1110,Z4113,Z1110,Z1110⟩,Z1848,Z2583⟩,⟨⟨Z576,Z3610,Z576,Z576⟩,Z1339,(R u121 (R u105 Z2093 105) 121),Z2689⟩,⟨⟨(R Z760 u8 8),Z3782,(R Z760 u8 8),(R Z760 u8 8)⟩,(R u94 (R u93 Z1512 93) 94),Z2259,Z2823⟩,⟨⟨(R Z919 u3 3),(R (R Z4030 u62 62) u126 126),(R Z919 u3 3),(R Z919 u3 3)⟩,(R u105 (R u65 Z1681 65) 105),Z2410,Z3098⟩⟩,⟨⟨⟨Z463,Z3433,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4131,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1912 6),Z2617⟩,⟨⟨Z633,Z3644,Z633,Z633⟩,Z1378,(R (R Z2142 u41 41) u58 58),Z2721⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,(R u93 Z1561 93),Z2278,Z2846⟩,⟨⟨(R Z950 u67 67),Z4048,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1727,Z2433,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3310,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z4072,Z1002,Z1002⟩,Z1780,Z2482⟩,⟨⟨Z507,Z3501,Z507,Z507⟩,⟨Z1202,Z4152,Z1202,Z1202⟩,(R u71 Z1991 71),Z2656⟩,⟨⟨(R u7 Z694 7),Z3710,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,(R Z2221 u123 123),Z2760⟩,⟨⟨Z856,Z3862,Z856,Z856⟩,(R (R Z1609 u30 30) u64 64),Z2342,Z2886⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3337,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4101,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1828,Z2545⟩,⟨⟨Z551,Z3563,Z551,Z551⟩,(R (R Z1291 u30 30) u58 58),Z2025,Z2677⟩,⟨⟨(R u71 Z729 71),Z3757,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1421,Z2238,Z2809⟩,⟨⟨(R Z894 u66 66),Z4017,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1638,Z2390,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z428,Z3386,Z428,Z428⟩,⟨(R u7 Z1120 7),Z4118,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1852,(R Z2590 u113 113)⟩,⟨⟨Z580,Z3616,Z580,Z580⟩,(R Z1347 u59 59),(R u121 (R u105 Z2102 105) 121),Z2693⟩,⟨⟨Z771,Z3787,Z771,Z771⟩,(R (R u94 Z1533 94) u126 126),Z2263,Z2833⟩,⟨⟨Z926,Z4035,Z926,Z926⟩,Z1696,Z2414,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3441,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1156 71),Z4135,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1921 6),Z2626⟩,⟨⟨(R u6 Z644 6),Z3653,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1382,(R Z2169 u122 122),Z2725⟩,⟨⟨(R u1 Z802 1),Z3828,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1565,(R Z2299 u41 41),Z2853⟩,⟨⟨Z973,Z4054,Z973,Z973⟩,(R (R Z1744 u66 66) u102 102),Z2439,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z3262 u123 123),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z981,Z4059,Z981,Z981⟩,Z1752,(R Z2458 u64 64)⟩,⟨⟨Z481,Z3469,Z481,Z481⟩,⟨Z1172,Z4141,Z1172,Z1172⟩,(R u7 Z1962 7),(R Z2645 u123 123)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3663,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1387,(R (R Z2193 u41 41) u59 59),Z2742⟩,⟨⟨Z814,Z3833,Z814,Z814⟩,(R u93 Z1571 93),(R u105 Z2313 105),Z2858⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3317,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z1028 u5 5) u29 29),Z4090,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,(R Z1795 u67 67),Z2487⟩,⟨⟨Z519,Z3512,Z519,Z519⟩,⟨(R Z1213 u72 72),Z4157,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u71 Z2000 71),Z2661⟩,⟨⟨(R u7 Z703 7),Z3718,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1409,Z2227,Z2780⟩,⟨⟨(R Z868 u2 2),Z3872,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u94 Z1615 94),Z2368,Z2896⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3353,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4106,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1837,(R Z2562 u58 58)⟩,⟨⟨Z561,Z3570,Z561,Z561⟩,Z1309,Z2042,Z2682⟩,⟨⟨Z745,Z3762,Z745,Z745⟩,(R u94 (R u93 Z1456 93) 94),Z2243,Z2814⟩,⟨⟨Z902,Z4023,Z902,Z902⟩,(R u1 Z1653 1),Z2396,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z440,Z3413,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4123,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),Z2604⟩,⟨⟨Z610,Z3623,Z610,Z610⟩,(R (R Z1371 u89 89) u123 123),(R u105 Z2112 105),Z2699⟩,⟨⟨Z781,Z3803,Z781,Z781⟩,Z1543,Z2268,Z2838⟩,⟨⟨Z935,Z4041,Z935,Z935⟩,Z1705,Z2420,(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3297,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z989,Z4064,Z989,Z989⟩,(R Z1768 u3 3),Z2464⟩,⟨⟨Z490,Z3477,Z490,Z490⟩,⟨Z1181,(R (R Z4145 u62 62) u126 126),Z1181,Z1181⟩,(R u7 Z1971 7),Z2649⟩,⟨⟨(R u70 Z674 70),Z3670,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u105 Z2197 105),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3840,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u93 Z1576 93),Z2329,Z2869⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3321,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1043,Z4094,Z1043,Z1043⟩,Z1803,(R u57 Z2497 57)⟩,⟨⟨(R Z526 u67 67),Z3519,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u57 Z1231 57),Z4161,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2005,Z2665⟩,⟨⟨(R u71 Z714 71),Z3724,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1414,Z2231,(R (R Z2800 u102 102) u126 126)⟩,⟨⟨Z876,Z3882,Z876,Z876⟩,Z1623,Z2383,Z2906⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4110,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z1845,(R Z2567 u58 58)⟩,⟨⟨Z572,Z3577,Z572,Z572⟩,Z1333,(R (R Z2059 u72 72) u102 102),Z2686⟩,⟨⟨Z752,Z3776,Z752,Z752⟩,(R u94 (R u93 Z1508 93) 94),Z2256,Z2819⟩,⟨⟨Z911,Z4027,Z911,Z911⟩,(R u65 Z1673 65),Z2404,Z3095⟩⟩,⟨⟨⟨Z451,Z3425,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4128,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1900 u69 69) u102 102),Z2613⟩,⟨⟨(R u93 Z622 93),Z3639,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1375,(R (R Z2138 u41 41) u58 58),Z2706⟩,⟨⟨(R Z789 u72 72),Z3816,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1555 u29 29),Z2272,Z2843⟩,⟨⟨(R Z945 u67 67),Z4045,(R Z945 u67 67),(R Z945 u67 67)⟩,(R Z1716 u2 2),Z2425,Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3307,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z999,Z4069,Z999,Z999⟩,Z1775,Z2475⟩,⟨⟨Z501,Z3491,Z501,Z501⟩,⟨Z1196,Z4149,Z1196,Z1196⟩,(R u7 Z1977 7),Z2653⟩,⟨⟨Z686,Z3696,Z686,Z686⟩,Z1395,(R u105 Z2209 105),Z2756⟩,⟨⟨Z850,Z3859,Z850,Z850⟩,Z1587,Z2334,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3331,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1057,Z4098,Z1057,Z1057⟩,Z1825,(R u57 Z2505 57)⟩,⟨⟨Z530,Z3546,Z530,Z530⟩,⟨Z1271,(R (R Z4165 u62 62) u126 126),Z1271,Z1271⟩,Z2019,Z2674⟩,⟨⟨(R u71 Z723 71),Z3749,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1418,Z2235,Z2806⟩,⟨⟨Z886,Z3886,Z886,Z886⟩,(R u94 Z1628 94),Z2387,Z2910⟩⟩,⟨⟨⟨Z424,Z3382,Z424,Z424⟩,⟨(R u7 Z1113 7),Z4114,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1849,Z2586⟩,⟨⟨Z577,Z3613,Z577,Z577⟩,(R Z1344 u59 59),(R u121 (R u105 Z2096 105) 121),Z2690⟩,⟨⟨(R Z761 u8 8),Z3783,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u94 (R u93 Z1513 93) 94),Z2260,Z2824⟩,⟨⟨(R Z921 u3 3),Z4031,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u105 (R u65 Z1684 65) 105),Z2411,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z466,Z3434,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4132,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z635 6),Z3645,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1379,(R Z2143 u58 58),Z2722⟩,⟨⟨(R u1 Z795 1),Z3825,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u93 Z1562 93),Z2279,Z2847⟩,⟨⟨Z951,Z4050,Z951,Z951⟩,Z1733,Z2435,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z3312 u126 126),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z4073,Z1003,Z1003⟩,Z1784,Z2483⟩,⟨⟨Z510,Z3505,Z510,Z510⟩,⟨Z1204,Z4153,Z1204,Z1204⟩,(R u71 Z1993 71),Z2657⟩,⟨⟨(R u7 Z695 7),Z3712,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1405,Z2223,Z2765⟩,⟨⟨Z858,Z3863,Z858,Z858⟩,(R (R Z1610 u30 30) u64 64),(R Z2353 u62 62),Z2887⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3339,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4102,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1829,Z2548⟩,⟨⟨Z552,Z3564,Z552,Z552⟩,(R (R Z1292 u30 30) u58 58),Z2028,Z2678⟩,⟨⟨(R u71 Z730 71),Z3758,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1422,Z2239,Z2810⟩,⟨⟨(R Z896 u66 66),Z4019,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1640,Z2392,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z431,Z3388,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4119,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1860,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z593,Z3617,Z593,Z593⟩,Z1353,(R u121 (R u105 Z2104 105) 121),Z2694⟩,⟨⟨Z772,Z3789,Z772,Z772⟩,Z1534,Z2264,Z2834⟩,⟨⟨Z928,Z4036,Z928,Z928⟩,Z1698,Z2415,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z474,Z3443,Z474,Z474⟩,⟨Z1158,Z4136,Z1158,Z1158⟩,(R u6 Z1923 6),Z2627⟩,⟨⟨(R u6 Z648 6),Z3654,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1383,Z2170,Z2726⟩,⟨⟨(R u1 Z804 1),Z3829,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1566,(R Z2301 u41 41),Z2854⟩,⟨⟨Z975,Z4055,Z975,Z975⟩,Z1746,Z2444,Z3247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
