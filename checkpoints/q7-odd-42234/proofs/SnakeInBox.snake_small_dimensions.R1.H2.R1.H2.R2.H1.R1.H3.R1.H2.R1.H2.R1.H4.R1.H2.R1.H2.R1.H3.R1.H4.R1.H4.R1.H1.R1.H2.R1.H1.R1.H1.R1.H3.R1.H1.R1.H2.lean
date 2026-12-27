import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2455142 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136905708339384) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 12886007872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738221977645) (lf 53332555817045)) (node (node (lf 1433759) (lf 3244301) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (lf 11806208975238779502624) (lf 7181492323)) (node (node (lf 18143619768341) (lf 3408193) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840787) (lf 704584) (lf 3959840787) (lf 3959840787)) (lf 129206375243971) (lf 66527500738633)) (node (node (lf 10805829783) (lf 3473785) (lf 10805829783) (lf 10805829783)) (lf 66524816023605) (lf 14295916739) (lf 139104127590573))) (node (node (node (lf 73733) (lf 14020088513050138345532) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 16643981319) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021021) (lf 121510733455565)) (node (node (lf 5570207763) (lf 3424537) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 12080185396) (lf 12685025453) (lf 12685025453)) (lf 14161584323) (lf 1876069)) (node (node (lf 50029725442067) (lf 3211601) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363446580124630417428) (lf 138552693194836) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315628109) (lf 61030211084387)) (node (node (lf 123705863954589) (lf 3473791) (lf 123705863954589) (lf 123705863954589)) (lf 101717107875993) (lf 120960574849172) (lf 16040911055))) (node (node (node (lf 40134926082057) (lf 140203773386943) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347790445215167578120) (lf 14227767313) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823350956087) (lf 69825498701903)) (node (node (lf 29139004497941) (lf 3457321) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 119858981978166) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 1044961022799544484)) (node (node (lf 981871590655615122) (lf 3490145) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947542) (lf 125359358771296) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5302214727) (lf 131407411765419)) (node (node (lf 12013838499) (lf 12885991488) (lf 12013838499) (lf 12013838499)) (lf 9150449853405299277976) (lf 8120967253) (lf 1941713))) (node (node (node (lf 1417373) (lf 1843393) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 100065759117336) (lf 58827831861283) (lf 58827831861283)) (lf 105015911309471) (lf 1144037465621381278)) (node (node (lf 7822230220957683957892) (lf 3424567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702697) (lf 128655343566906) (lf 11879702697) (lf 11879702697)) (lf 126457193447558) (lf 135805324288167)) (node (node (lf 12684894365) (lf 3178861) (lf 12684894365) (lf 12684894365)) (node (lf 9076626847213796245654) (lf 138554169589866) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12396576851988690042896) (lf 13429788191944845393964)) (node (node (lf 55528894341157) (lf 15704563818) (lf 55528894341157) (lf 55528894341157)) (lf 105015911276699) (lf 104576584825608357357895706) (lf 1859763)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389615675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 14228185172) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311901) (lf 68725718605853)) (node (node (lf 139273) (lf 3162383) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 11274993704) (lf 7315234859) (lf 7315234859)) (lf 12953575609) (lf 7181459491)) (node (node (lf 88520954929301) (lf 3547567) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170899) (lf 15435874376) (lf 12148170899) (lf 12148170899)) (lf 129207314800843) (lf 15638257893)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (lf 35737953443865) (lf 1744981) (lf 61030076833871))) (node (node (node (lf 1122437) (lf 139104060407996) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 17046757502) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472861) (lf 139103053766813)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 123157382692916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235342531) (lf 13134568226422340206660)) (node (node (lf 10404368998033204142098) (lf 3408215) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 15301640278) (lf 103916265447589) (lf 103916265447589)) (lf 15906480331) (lf 61030076801099)) (node (node (lf 7084274890716363292816) (lf 1089543) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115288703129) (lf 12617996332616565440534) (lf 131407411994831))) (node (node (node (lf 237585) (lf 2089209) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 14630469649) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705583) (lf 69825364451359)) (node (node (lf 83418980732527781374738436) (lf 3260715) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 128655075131446) (lf 12819226795) (lf 12819226795)) (lf 1026932878448541828) (lf 61029942616103)) (node (node (lf 4093878299) (lf 3391845) (lf 4093878299) (lf 4093878299)) (node (lf 101717107957927) (lf 138553498501216) (lf 101717107957927) (lf 101717107957927)) (lf 7449731143) (lf 1071986469458493610)) (node (node (lf 15235080355) (lf 14228168788) (lf 15235080355) (lf 15235080355)) (lf 94905178124558541550665770) (lf 8120868889) (lf 1712305))) (node (node (node (lf 253969) (lf 3195139) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 116558433779736) (lf 129204361732267) (lf 129204361732267)) (lf 140200551833759) (lf 6510321697)) (node (node (lf 47832446984211) (lf 3277113) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953460909) (lf 12885491776) (lf 12953460909) (lf 12953460909)) (lf 99135754491495030974873608) (lf 9076870068535266394278)) (node (node (lf 14832607389) (lf 3285391) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558581) (lf 139654889193596) (lf 35737953558581) (lf 35737953558581)) (lf 1008921229322190992) (lf 15906726061)) (node (node (lf 99517145063587) (lf 16912523388) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844221082) (lf 122610379350219) (lf 16712130791)))) (node (node (node (node (lf 1204359) (lf 8255266907) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 15033171975) (lf 56628540203047) (lf 56628540203047)) (lf 95509714830349899919622172) (lf 68725718556749)) (node (node (lf 1187977) (lf 3293455) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 126455112319016) (lf 4094009381) (lf 4094009381)) (lf 7121298999747529801888) (lf 15369789635)) (node (node (lf 6789122479188201341064) (lf 3227973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824099) (lf 17046683720) (lf 12550824099) (lf 12550824099)) (lf 1053962173398221003) (lf 15638257833)) (node (node (lf 14966841503) (lf 3441021) (lf 14966841503) (lf 14966841503)) (lf 94300641436780481776779288) (lf 12544200348022960848916) (lf 69826438291535))) (node (node (node (lf 1105927) (lf 1720444884832075838) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 12080021521) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9298023808194401697964) (lf 139103053717709)) (node (node (lf 12013723795) (lf 3178789) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 136351522422836) (lf 7449485359) (lf 7449485359)) (lf 55530236715075) (lf 13134568226422339960868)) (node (node (lf 102814874558611) (lf 3440987) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571348) (lf 16912449622) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738501) (lf 109412288167125515646877738)) (node (node (lf 2885984291) (lf 11275378728) (lf 2885984291) (lf 2885984291)) (lf 136901614280857) (lf 5839167513) (lf 140203773452495))) (node (node (node (lf 630789) (lf 2089153) (lf 630789) (lf 630789)) (node (lf 6789194545579406164104) (lf 15435874321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96111964126363120197550110) (lf 123710025195727)) (node (node (lf 117108525670547) (lf 3309873) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (lf 1630279) (lf 61029808136231)) (node (node (lf 4093878293) (lf 3359079) (lf 4093878293) (lf 4093878293)) (node (lf 135802102669479) (lf 136354743648356) (lf 135802102669479) (lf 135802102669479)) (lf 13893198023) (lf 68726792478821)) (node (node (lf 1351717) (lf 14630821978) (lf 1351717) (lf 1351717)) (lf 94905178124557991190806554) (lf 8120770585) (lf 811091))) (node (node (node (lf 647199) (lf 3293443) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 125354526933016) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751483038) (lf 15101321377)) (node (node (lf 100615582834835) (lf 3522875) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (lf 58829979639883) (lf 9076870067985174806694)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (lf 35737953558569) (lf 5704933443) (lf 139104127639757)) (node (node (lf 125906229436579) (lf 10201653272) (lf 125906229436579) (lf 125906229436579)) (lf 1548349) (lf 122610245066907) (lf 16577781943)))) (node (node (node (node (lf 1597587) (lf 68726792364093) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 15435874311) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665325) (lf 123709890978005)) (node (node (lf 1204243) (lf 3227925) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 139649252048936) (lf 11611234469) (lf 11611234469)) (lf 5033746499) (lf 15504007331)) (node (node (lf 828750302635278472) (lf 3195211) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538661834789) (lf 125358553464916) (lf 33538661834789) (lf 33538661834789)) (lf 6241755211) (lf 136904835899561)) (node (node (lf 53330676293661) (lf 3359103) (lf 53330676293661) (lf 53330676293661)) (lf 136901614297269) (lf 990909030104334484) (lf 17114718443))) (node (node (node (lf 1122439) (lf 17114783967) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 12482723857) (lf 26940786663461) (lf 26940786663461)) (lf 1564735) (lf 1826911)) (node (node (lf 7748434236364146507923) (lf 3227943) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 105565330604086) (lf 4228243495) (lf 4228243495)) (lf 55531042086981) (lf 130307766132933)) (node (node (lf 120407194820755) (lf 3342685) (lf 120407194820755) (lf 120407194820755)) (node (lf 1499191) (lf 128657491050586) (lf 1499191) (lf 1499191)) (lf 1695823) (lf 130307900334251)) (node (node (lf 3422904355) (lf 12214902838) (lf 3422904355) (lf 3422904355)) (lf 7084382990303170461848) (lf 8120885321) (lf 16040927409))) (node (node (node (lf 9887797121271134814212) (lf 2072769) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 16912449553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117051) (lf 140202699612367)) (node (node (lf 117110136316053) (lf 3473717) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 119859250413626) (lf 35737416605737) (lf 35737416605737)) (lf 56630687883331) (lf 13208364209916567142438)) (node (node (lf 10537361557) (lf 3539303) (lf 10537361557) (lf 10537361557)) (node (lf 135801968320663) (lf 136354877866086) (lf 135801968320663) (lf 135801968320663)) (lf 16040714439) (lf 68726792478765)) (node (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (lf 103916399648939) (lf 51133398278171) (lf 2023651))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 138548666662936) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738356260913) (lf 6913040483)) (node (node (lf 819738705199775878) (lf 3309885) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3959873587) (lf 136352327729216) (lf 3959873587) (lf 3959873587)) (lf 12175328519692063703115) (lf 57731273498665)) (node (node (lf 4228112407) (lf 3375481) (lf 4228112407) (lf 4228112407)) (lf 66524279136297) (lf 5839151123) (lf 15906676909)) (node (node (lf 125906229502117) (lf 12214919222) (lf 125906229502117) (lf 125906229502117)) (lf 33539064504349) (lf 999920078253801626) (lf 16712130793))))) (node (node (node (node (node (lf 286739) (lf 8523849851) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 589831) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738221977629) (lf 68725987057755)) (node (node (lf 1695903) (lf 3260685) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 105564391079976) (lf 3288703019) (lf 3288703019)) (lf 11806208975238511067168) (lf 6913024067)) (node (node (lf 2214797333) (lf 3440961) (lf 2214797333) (lf 2214797333)) (node (lf 12282405043) (lf 14630469704) (lf 12282405043) (lf 12282405043)) (lf 129207314784459) (lf 66527500738601)) (node (node (lf 12819112095) (lf 3506553) (lf 12819112095) (lf 12819112095)) (lf 31339638497305) (lf 14295916691) (lf 9298226494919463764140))) (node (node (node (lf 172037) (lf 1711436585126035516) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 16644104312) (lf 127005875314855) (lf 127005875314855)) (lf 106115557138605) (lf 139103053766869)) (node (node (lf 1812127763) (lf 3162395) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 116560312827956) (lf 12684992677) (lf 12684992677)) (lf 15235326147) (lf 59930430972003)) (node (node (lf 50031738724379) (lf 3391829) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 139652204838996) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432139) (lf 61030211084363)) (node (node (lf 123705863954585) (lf 3506559) (lf 123705863954585) (lf 123705863954585)) (lf 136901614297257) (lf 6376054855) (lf 16040911023))) (node (node (node (lf 6198790635083801870468) (lf 1148553160883421374) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 14228267092) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823350956079) (lf 69825498701855)) (node (node (lf 46732801155093) (lf 3522857) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 123157516910646) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 1062975421309026468)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (node (lf 11437233557518980268054) (lf 126458870415456) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6375989323) (lf 129207851638955)) (node (node (lf 15235063971) (lf 589829) (lf 15235063971) (lf 15235063971)) (lf 1531963) (lf 6510256153) (lf 1908945))) (node (node (node (lf 1679517) (lf 1144052860462039232) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 102264782405656) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551866551) (lf 1144036915530023070)) (node (node (lf 1237015) (lf 3473719) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 136351925076026) (lf 12953460911) (lf 12953460911)) (lf 126457663250566) (lf 128108608413863)) (node (node (lf 14832378013) (lf 3195245) (lf 14832378013) (lf 14832378013)) (node (lf 9076653869361651826838) (lf 139653681234026) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14027448525) (lf 15906726117)) (node (node (lf 88253503491431971867082756) (lf 16643981317) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911211163) (lf 104576584816600607743361050) (lf 1728691)))) (node (node (node (node (lf 1204357) (lf 8523833451) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 704519) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810925) (lf 68725987057749)) (node (node (lf 270353) (lf 3211535) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 119858042454056) (lf 3288703013) (lf 3288703013)) (lf 12953575601) (lf 106993846205060452603936802)) (node (node (lf 84122774184073) (lf 3391811) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550856883) (lf 15704342600) (lf 12550856883) (lf 12550856883)) (lf 129207314768067) (lf 136904835916005)) (node (node (lf 14966579355) (lf 3375485) (lf 14966579355) (lf 14966579355)) (lf 66524816023593) (lf 51132995624981) (lf 61030076833839))) (node (node (node (lf 1220741) (lf 2089087) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 10200743953) (lf 127005875364007) (lf 127005875364007)) (lf 139100905971885) (lf 123709890928845)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 125356405981236) (lf 3288719403) (lf 3288719403)) (lf 15235375299) (lf 13134568226422340206628)) (node (node (lf 87421711769747) (lf 3424599) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 15435874390) (lf 103916265447573) (lf 103916265447573)) (lf 14027432133) (lf 61030076801067)) (node (node (lf 8265006124671624773776) (lf 1089553) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 136902151184565) (lf 6510272597) (lf 131407411994799))) (node (node (node (lf 368657) (lf 17114800353) (lf 368657) (lf 368657)) (node (lf 128104447402149) (lf 15033171985) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705567) (lf 69825364418639)) (node (node (lf 99516071190675) (lf 3309867) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 136351656640566) (lf 16040452267) (lf 16040452267)) (lf 1026937276495052932) (lf 61029808365639)) (node (node (lf 6241361947) (lf 3424613) (lf 6241361947) (lf 6241361947)) (node (lf 105015777091735) (lf 139653010145376) (lf 105015777091735) (lf 105015777091735)) (lf 7449862223) (lf 1062978719843958954)) (node (node (lf 12013887651) (lf 704517) (lf 12013887651) (lf 12013887651)) (lf 94905178124558541550665754) (lf 8120967241) (lf 1071986469257216176))) (node (node (node (lf 385041) (lf 3219847) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 10201251864) (lf 102815948431523) (lf 102815948431523)) (lf 7084410014100092207262) (lf 12986944728738600452128)) (node (node (lf 47832447049751) (lf 3359035) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460905) (lf 116561118134336) (lf 12953460905) (lf 12953460905)) (lf 1663051) (lf 8781695141208057757862)) (node (node (lf 8117414157133615939732) (lf 3309935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772813353) (lf 1728595) (lf 139104127639781)) (node (node (lf 125905424130211) (lf 17046683653) (lf 125905424130211) (lf 125905424130211)) (lf 855787295844155546) (lf 122610379350171) (lf 16712130743)))) (node (node (node (node (lf 1335431) (lf 8255266875) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 15033491552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557187765) (lf 68725718556701)) (node (node (lf 1319057) (lf 3326223) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 128654135607336) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 15369789603)) (node (node (lf 720660063086346376) (lf 3342661) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824083) (lf 14227783764) (lf 12550824083) (lf 12550824083)) (lf 1679437) (lf 136904835915945)) (node (node (lf 8191210140627843104918) (lf 3473789) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719541) (lf 121510330785989) (lf 69826438291503))) (node (node (node (lf 188423) (lf 1720444884831944766) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 12080783412) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9298023808194401697948) (lf 139103053717661)) (node (node (lf 14161207443) (lf 3227941) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 138550545711156) (lf 3154468903) (lf 3154468903)) (lf 55531042021443) (lf 128108474425541)) (node (node (lf 120407060603027) (lf 3490139) (lf 120407060603027) (lf 120407060603027)) (node (lf 828761849185206420) (lf 17046683734) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480325) (lf 109412288176132714901618730)) (node (node (lf 6644080675) (lf 12080021509) (lf 6644080675) (lf 6644080675)) (lf 136902151184553) (lf 6510272585) (lf 1958125))) (node (node (node (lf 368669) (lf 2072825) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 15704342545) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405495) (lf 140202833862875)) (node (node (lf 117110136283283) (lf 3375413) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 12482838586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56629748359235) (lf 13208364209916567371846)) (node (node (lf 6241361941) (lf 3408231) (lf 6241361941) (lf 6241361941)) (node (lf 135802102669463) (lf 138553766936676) (lf 135802102669463) (lf 135802102669463)) (lf 14966972619) (lf 59930565189709)) (node (node (lf 29139809902627) (lf 15033171973) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559987) (lf 1794139) (lf 811059))) (node (node (node (lf 647215) (lf 3350935) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 126454038577176) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588483047582) (lf 15101305041)) (node (node (lf 100615985504407) (lf 3178813) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 125357211287616) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 1908841)) (node (node (lf 6375612447) (lf 3424627) (lf 6375612447) (lf 6375612447)) (lf 35737953558553) (lf 5704933395) (lf 139104127639725)) (node (node (lf 99517413531813) (lf 11275395112) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026805) (lf 122610245001371) (lf 1144050661371723958)))) (node (node (node (node (lf 1597603) (lf 1711436586065690716) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 15436144742) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665309) (lf 123709890977997)) (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 100067638165556) (lf 12684992683) (lf 12684992683)) (lf 97322144410151951708749891) (lf 15772442819)) (node (node (lf 828750302635262088) (lf 3293515) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33538930286629) (lf 126458065109076) (lf 33538930286629) (lf 33538930286629)) (lf 7315497035) (lf 16712016041)) (node (node (lf 53330676293657) (lf 3383707) (lf 53330676293657) (lf 53330676293657)) (lf 106115288719529) (lf 120960574963860) (lf 16040943823))) (node (node (node (lf 1237127) (lf 17114718431) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 12885426193) (lf 57727649128485) (lf 57727649128485)) (lf 35738356244535) (lf 53332690034775)) (node (node (lf 1220629) (lf 3309863) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 12214403126) (lf 7449468967) (lf 7449468967)) (lf 97926090784102505085681668) (lf 128108474179749)) (node (node (lf 120409073901723) (lf 3277151) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307680295) (lf 136354072559706) (lf 34638307680295) (lf 34638307680295)) (lf 5436465227) (lf 130307900137643)) (node (node (lf 6644129827) (lf 12482723845) (lf 6644129827) (lf 6644129827)) (lf 9150449853405433594024) (lf 5839069209) (lf 1958097))) (node (node (node (lf 1417361) (lf 2040033) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 17046683665) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691372719) (lf 140202699612319)) (node (node (lf 117110136348821) (lf 3522869) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215841098488869093392) (lf 123157785346106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 56630687948871) (lf 13208364209366475784230)) (node (node (lf 12684861595) (lf 3359083) (lf 12684861595) (lf 12684861595)) (node (lf 7010591510958326464662) (lf 138553901154406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040845519) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 15435874309) (lf 29140078370853) (lf 29140078370853)) (lf 103916399648923) (lf 52232909905995) (lf 2023635))) (node (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 139648178307096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738221944865) (lf 7181475939)) (node (node (lf 819742003801809030) (lf 3277119) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3691405347) (lf 138551351017536) (lf 3691405347) (lf 3691405347)) (lf 120410416455883) (lf 66527500755017)) (node (node (lf 6375596055) (lf 3408249) (lf 6375596055) (lf 6375596055)) (lf 66524279136281) (lf 6107586627) (lf 16980484301)) (node (node (lf 6641602578041397330052) (lf 12482723847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860085) (lf 990912328639266970) (lf 16712130745))))) (node (node (node (node (node (lf 548883) (lf 8389615723) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1105992) (lf 1368103) (lf 1368103)) (lf 68723839311925) (lf 68725718605909)) (node (node (lf 1695919) (lf 3293453) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 11274879016) (lf 3020251173) (lf 3020251173)) (lf 11806208974138999439392) (lf 6913024035)) (node (node (lf 3825410069) (lf 3473729) (lf 3825410069) (lf 3825410069)) (node (lf 12550840499) (lf 15033172040) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 57731139051561)) (node (node (lf 14966595743) (lf 3539321) (lf 14966595743) (lf 14966595743)) (lf 66524279119913) (lf 14698569923) (lf 1957999))) (node (node (node (lf 303109) (lf 16980484285) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 16912449543) (lf 100617059360931) (lf 100617059360931)) (lf 106115557138589) (lf 121510733455517)) (node (node (lf 5570224147) (lf 3195163) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 12080300084) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 59930162520101)) (node (node (lf 50031738707987) (lf 3424597) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 14630469718) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13758980293) (lf 61030211084331)) (node (node (lf 123705863938201) (lf 3539327) (lf 123705863938201) (lf 123705863938201)) (lf 136901614297241) (lf 6376054807) (lf 17114718415))) (node (node (node (lf 684626317392527492) (lf 17114833145) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826477860678582280) (lf 704529) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823350956063) (lf 69825364451415)) (node (node (lf 46732801187861) (lf 3162411) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 125356540198966) (lf 16040468655) (lf 16040468655)) (lf 125908377247941) (lf 1062977070777794724)) (node (node (lf 2214830107) (lf 3260771) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835849238) (lf 128657893703776) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731147) (lf 1071986469458690250)) (node (node (lf 11476983971) (lf 1089608) (lf 11476983971) (lf 11476983971)) (lf 34638710399019) (lf 8120868937) (lf 1908913))) (node (node (node (lf 1679533) (lf 3162371) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 105563317338136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866543) (lf 1843297)) (node (node (lf 30238650343447) (lf 3522871) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751766697) (lf 138550948364346) (lf 106114751766697) (lf 106114751766697)) (lf 4899528773) (lf 131407143297191)) (node (node (lf 12684861589) (lf 3309933) (lf 12684861589) (lf 12684861589)) (node (lf 9076653868811560468630) (lf 138555109113976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101206735) (lf 16980484331)) (node (node (lf 88255274378863047984037892) (lf 16644087928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 102816351084699) (lf 104576584825607806998102042) (lf 135255098540210)))) (node (node (node (node (lf 1335429) (lf 8523833435) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 1106006) (lf 56628540153895) (lf 56628540153895)) (lf 68723570810909) (lf 68725987057741)) (node (node (lf 401425) (lf 3244303) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 123156577386536) (lf 4094042157) (lf 4094042157)) (lf 12953559225) (lf 15504023779)) (node (node (lf 101715631349911) (lf 3457347) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282388643) (lf 16643981384) (lf 12282388643) (lf 12282388643)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 12819095703) (lf 3391869) (lf 12819095703) (lf 12819095703)) (lf 66524816023577) (lf 6241820741) (lf 69826438324303))) (node (node (node (lf 1351813) (lf 69826438225983) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 11274616849) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100905971869) (lf 139103322218709)) (node (node (lf 14161191059) (lf 3211553) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (lf 8338874188302428700867) (lf 13134550210374361710628)) (node (node (lf 102815008792731) (lf 3359067) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 15704342614) (lf 103915996881045) (lf 103915996881045)) (lf 14832771277) (lf 109412288176133265261609034)) (node (node (lf 1335331) (lf 10201636888) (lf 1335331) (lf 1335331)) (lf 101716973658265) (lf 5839167561) (lf 140203773485263))) (node (node (node (lf 630801) (lf 17114800321) (lf 630801) (lf 630801)) (node (lf 101716705222823) (lf 15033573472) (lf 101716705222823) (lf 101716705222823)) (lf 69823216672815) (lf 69825364418591)) (node (node (lf 117108257235091) (lf 3178801) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 138550679928886) (lf 12819226791) (lf 12819226791)) (lf 8412670172895966150788) (lf 61029808365607)) (node (node (lf 2214830101) (lf 3457381) (lf 2214830101) (lf 2214830101)) (node (lf 135802505339063) (lf 126459138850916) (lf 135802505339063) (lf 135802505339063)) (lf 14027448523) (lf 1071985919098699946)) (node (node (lf 15235113123) (lf 1089622) (lf 15235113123) (lf 15235113123)) (lf 94905178124558541550600218) (lf 6510157849) (lf 1007715))) (node (node (node (lf 647185) (lf 3227907) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 119856968712216) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548590) (lf 15101321437)) (node (node (lf 84023517438318590189256710) (lf 3391803) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7084346957107568115856) (lf 12885606464) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979623499) (lf 9076843046387410583718)) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (lf 31339772813337) (lf 5839167571) (lf 130307900350669)) (node (node (lf 99517413499043) (lf 17046741118) (lf 99517413499043) (lf 99517413499043)) (lf 846779546229620890) (lf 121510733439131) (lf 17114783975)))) (node (node (node (node (lf 1597575) (lf 8255135803) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 15301640199) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557187757) (lf 105180088500219139439820828)) (node (node (lf 1450129) (lf 3178773) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 136350717116456) (lf 7315365933) (lf 7315365933)) (lf 5033730115) (lf 15772475619)) (node (node (lf 828750302635278484) (lf 3424585) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6863008549520194945170) (lf 119860995244116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5436448843) (lf 16712016101)) (node (node (lf 35736342749209) (lf 3506557) (lf 35736342749209) (lf 35736342749209)) (lf 101717107974313) (lf 121510330671253) (lf 13503516619794991923246))) (node (node (node (lf 319495) (lf 1720444884026638398) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 12214255633) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808194401632412) (lf 9298167940976811278492)) (node (node (lf 12013756563) (lf 3309861) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 139650057355316) (lf 4228243499) (lf 4228243499)) (lf 55530505183301) (lf 130307497681093)) (node (node (lf 120409073885339) (lf 3178845) (lf 120409073885339) (lf 120409073885339)) (node (lf 846776247694688404) (lf 123159932829786) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906611405) (lf 131407546245323)) (node (node (lf 2886000675) (lf 12080685108) (lf 2886000675) (lf 2886000675)) (lf 136902151184537) (lf 8120967255) (lf 1958121))) (node (node (node (lf 630813) (lf 16980582593) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 16643981329) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405487) (lf 123710025195679)) (node (node (lf 99516339658901) (lf 3391797) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (lf 56630151028807) (lf 13208364209916567371814)) (node (node (lf 6241624093) (lf 3424615) (lf 6241624093) (lf 6241624093)) (node (lf 135802505322663) (lf 139653278580836) (lf 135802505322663) (lf 135802505322663)) (lf 16040714443) (lf 59930565189677)) (node (node (lf 55528088969251) (lf 15033475168) (lf 55528088969251) (lf 55528088969251)) (lf 105016045559979) (lf 52233044189259) (lf 679987))) (node (node (node (lf 9961593105864873607174) (lf 3449251) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 128653061865496) (lf 129205167055019) (lf 129205167055019)) (lf 9371806279240076607646) (lf 1013431976714698912)) (node (node (lf 100615985488019) (lf 3195197) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187619) (lf 126456722931776) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 66527500755045)) (node (node (lf 4228112411) (lf 3473779) (lf 4228112411) (lf 4228112411)) (lf 66524816023607) (lf 6107619411) (lf 16980484325)) (node (node (lf 125905692598437) (lf 12080701492) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311931) (lf 999920078253867210) (lf 2039929)))) (node (node (node (node (lf 873787397950718084) (lf 1711436586065690684) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 15704342535) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021045) (lf 139103322218715)) (node (node (lf 1812111379) (lf 3293461) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 102266661453876) (lf 15906218155) (lf 15906218155)) (lf 13356277955) (lf 15772442787)) (node (node (lf 1269787) (lf 3342667) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 128657088397396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755205) (lf 1117020816129425576)) (node (node (lf 87046200935750735069642768) (lf 3408255) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288719513) (lf 117112082825364) (lf 16040943791))) (node (node (node (lf 1368199) (lf 17114587327) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 589841) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356244511) (lf 69825498701915)) (node (node (lf 29138736029715) (lf 3408169) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 116560447045686) (lf 7449600047) (lf 7449600047)) (lf 97926681079912863791333380) (lf 1062977070778040516)) (node (node (lf 120409073868947) (lf 3318163) (lf 120409073868947) (lf 120409073868947)) (node (lf 30239992635415) (lf 138553095848026) (lf 30239992635415) (lf 30239992635415)) (lf 6376005711) (lf 131407411962059)) (node (node (lf 11208532131) (lf 12483338298) (lf 11208532131) (lf 11208532131)) (lf 9150449853405433594008) (lf 8120885273) (lf 1958065))) (node (node (node (lf 1286277) (lf 2040001) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (lf 106115691372703) (lf 1144037465621479630)) (node (node (lf 6641530511650192507012) (lf 3359031) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11215908654132681342992) (lf 125356808634426) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127007486173379) (lf 135805726957799)) (node (node (lf 14832345243) (lf 3391851) (lf 14832345243) (lf 14832345243)) (node (lf 9076653869361651925158) (lf 139653412798566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8781650092566125297862) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 15436128358) (lf 55528357437477) (lf 55528357437477)) (lf 103916399583387) (lf 104576584825608357357961290) (lf 2023603))) (node (node (node (lf 1433735) (lf 3178765) (lf 1433735) (lf 1433735)) (node (lf 1053944578930204834) (lf 98967321215016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11806208975238779568176) (lf 6778806339)) (node (node (lf 819742003734659206) (lf 3350935) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691405331) (lf 139650862661696) (lf 3691405331) (lf 3691405331)) (lf 129206509478091) (lf 66527500754985)) (node (node (lf 6375858207) (lf 3424633) (lf 6375858207) (lf 6375858207)) (lf 35737953542185) (lf 6107586579) (lf 16980484269)) (node (node (lf 8412490009117514285188) (lf 12483354682) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570860077) (lf 999919527894007962) (lf 136905775456441))))) (node (node (node (node (node (lf 548899) (lf 8389615707) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 14227767303) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311917) (lf 68725718605901)) (node (node (lf 927837191354318982) (lf 3326221) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 116559507521576) (lf 4094009387) (lf 4094009387)) (lf 12953575613) (lf 7181459523)) (node (node (lf 84626873552489231146975240) (lf 3522881) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12148170915) (lf 15301640264) (lf 12148170915) (lf 12148170915)) (lf 129206509461699) (lf 66527500509225)) (node (node (lf 10671579287) (lf 3187075) (lf 10671579287) (lf 10671579287)) (lf 66524279119897) (lf 14698569875) (lf 69826438324327))) (node (node (node (lf 565253) (lf 16980353213) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 16912539772) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472877) (lf 139103053766861)) (node (node (lf 5570256915) (lf 3244315) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 119858847760436) (lf 15906349229) (lf 15906349229)) (lf 14161600707) (lf 59930430971941)) (node (node (lf 10404224882845128286226) (lf 3359063) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 99517816152213) (lf 15033172054) (lf 99517816152213) (lf 99517816152213)) (lf 14832738507) (lf 59930565173291)) (node (node (lf 123708011454617) (lf 1105925) (lf 123708011454617) (lf 123708011454617)) (lf 106115288703145) (lf 52232641470487) (lf 17114718383))) (node (node (node (lf 756683911430455428) (lf 2089213) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 89464347826477860678565896) (lf 1187926) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216705591) (lf 69825364451407)) (node (node (lf 83417800140907063963435012) (lf 3195179) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 126456051843126) (lf 11745452199) (lf 11745452199)) (lf 954875284410613892) (lf 1892455)) (node (node (lf 1946378261) (lf 3375461) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579116744491030) (lf 136354475212896) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6375989319) (lf 1071986469458690218)) (node (node (lf 12013854883) (lf 14227767301) (lf 12013854883) (lf 12013854883)) (lf 34638576115755) (lf 5704851481) (lf 15638077617))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 10201137176) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866527) (lf 6510338141)) (node (node (lf 47832447000599) (lf 3211577) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686313) (lf 139650460008506) (lf 11879686313) (lf 11879686313)) (lf 5436416069) (lf 9076870068535266394310)) (node (node (lf 14832345237) (lf 3342701) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 139654620758136) (lf 1515577) (lf 1515577)) (lf 15101206733) (lf 15906726093)) (node (node (lf 95119098552483) (lf 16912449541) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844221098) (lf 122610379350227) (lf 17114800375)))) (node (node (node (node (lf 1597573) (lf 8523833403) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 14630838362) (lf 56628540137507) (lf 56628540137507)) (lf 95507501207548606221221916) (lf 68725987057693)) (node (node (lf 663569) (lf 3260687) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 125355600674856) (lf 7315267629) (lf 7315267629)) (lf 12953559201) (lf 15772459235)) (node (node (lf 88520954912905) (lf 3195205) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388627) (lf 16912449608) (lf 12282388627) (lf 12282388627)) (lf 1053955576194228418) (lf 16712016103)) (node (node (lf 14966579351) (lf 3416479) (lf 14966579351) (lf 14966579351)) (lf 66524279021593) (lf 6241820693) (lf 69826438324271))) (node (node (node (lf 1613957) (lf 1720444884832075870) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 11275477032) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7084401006900703232156) (lf 123709890928797)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 128654940913716) (lf 4228259887) (lf 4228259887)) (lf 1613893) (lf 13134568224772871192612)) (node (node (lf 120407194837147) (lf 3391835) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571364) (lf 16643981398) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906513101) (lf 109412288176133265261609002)) (node (node (lf 2617548835) (lf 11274616837) (lf 2617548835) (lf 2617548835)) (lf 136901614280873) (lf 8120885333) (lf 140203773485231))) (node (node (node (lf 368645) (lf 2089185) (lf 368645) (lf 368645)) (node (lf 128104447385737) (lf 15301640209) (lf 128104447385737) (lf 128104447385737)) (lf 69823216672799) (lf 105784551419033653416149022)) (node (node (lf 99516339626131) (lf 3260721) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 139650191573046) (lf 16040452263) (lf 16040452263)) (lf 1026937276964839556) (lf 56631493189671)) (node (node (lf 6241394717) (lf 3539301) (lf 6241394717) (lf 6241394717)) (node (lf 101717107859607) (lf 128658162139236) (lf 101717107859607) (lf 101717107859607)) (lf 14027448519) (lf 1941613)) (node (node (lf 8338730055520019054755) (lf 14630469637) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 94905178115550791936065562) (lf 8120967193) (lf 1007667))) (node (node (node (lf 385055) (lf 3260675) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 123155503644696) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751548574) (lf 15101321425)) (node (node (lf 87421443301523) (lf 3440955) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466419) (lf 119859653066816) (lf 1466419) (lf 1466419)) (lf 50033081278531) (lf 9076870068535266164902)) (node (node (lf 2214846491) (lf 3359091) (lf 2214846491) (lf 2214846491)) (lf 66524279136309) (lf 6107603027) (lf 130307900350637)) (node (node (lf 125905692565667) (lf 1105937) (lf 125905692565667) (lf 125905692565667)) (lf 855786745484361882) (lf 121510733373595) (lf 17114783927)))) (node (node (node (node (lf 1335443) (lf 2072701) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 15301927012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115557187741) (lf 105181121531399715324264476)) (node (node (lf 1712273) (lf 3195157) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 138549740404776) (lf 11879686315) (lf 11879686315)) (lf 5570601027) (lf 15504007363)) (node (node (lf 828746454143238280) (lf 3162443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482805) (lf 123159530176596) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 15638241449)) (node (node (lf 53330676293663) (lf 3539325) (lf 53330676293663) (lf 53330676293663)) (lf 101717107974297) (lf 120960574963908) (lf 16040943847))) (node (node (node (lf 581639) (lf 14093884496544365527102) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 12215001142) (lf 1384489) (lf 1384489)) (lf 9298023808193998979228) (lf 9298167940976408625308)) (node (node (lf 14161240211) (lf 3162407) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 102266795671606) (lf 7449468971) (lf 7449468971)) (lf 55531042054213) (lf 125909316706469)) (node (node (lf 102815008776339) (lf 3277149) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 125358956118106) (lf 846777897163456660) (lf 846777897163456660)) (lf 8707854109071898132676) (lf 131407546245291)) (node (node (lf 3422871587) (lf 12214255621) (lf 3422871587) (lf 3422871587)) (lf 136901614182553) (lf 6510272537) (lf 16040927441))) (node (node (node (lf 630829) (lf 2072801) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 16644186232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405471) (lf 140202833862863)) (node (node (lf 117108525703317) (lf 3424565) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622121) (lf 12482953274) (lf 35737416622121) (lf 35737416622121)) (lf 56630687899719) (lf 13208337187768711561254)) (node (node (lf 10805813403) (lf 3457383) (lf 10805813403) (lf 10805813403)) (node (lf 135802505322647) (lf 128658296356966) (lf 135802505322647) (lf 135802505322647)) (lf 14966972615) (lf 68726792478797)) (node (node (lf 29140078338083) (lf 15301640197) (lf 29140078338083) (lf 29140078338083)) (lf 105016045559963) (lf 52233044189211) (lf 1666398938913718322))) (node (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 136349643374616) (lf 129205167022243) (lf 129205167022243)) (lf 1581121) (lf 1859683)) (node (node (lf 711652314142883974) (lf 3277117) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187603) (lf 128655746220096) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 57731273498697)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (lf 31339772715033) (lf 5839151171) (lf 15906676941)) (node (node (lf 125906229469349) (lf 12214255623) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504365) (lf 999920078253867162) (lf 206716307046456)))) (node (node (node (node (lf 1089541) (lf 1711436586065559612) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 15704580202) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021037) (lf 123709890977949)) (node (node (lf 3422724115) (lf 3227927) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 105565196386356) (lf 11879686309) (lf 11879686309)) (lf 13624713411) (lf 8634112179769926238370)) (node (node (lf 32437673631771) (lf 3178833) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608782356) (lf 136353669906516) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497029) (lf 1925227)) (node (node (lf 88521357631641) (lf 3441023) (lf 88521357631641) (lf 88521357631641)) (lf 136902151184567) (lf 990909030104334484) (lf 17114718439))) (node (node (node (lf 1630343) (lf 140204310257855) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 1187912) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823350956091) (lf 69825498701911)) (node (node (lf 46732801122323) (lf 3424553) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 12214517814) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 1062977070778040484)) (node (node (lf 837756402579759250) (lf 3342687) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947558) (lf 139652607492186) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449747535) (lf 131407411962027)) (node (node (lf 11476967587) (lf 12885426181) (lf 11476967587) (lf 11476967587)) (lf 9150449853405433495704) (lf 6510256201) (lf 1941737))) (node (node (node (lf 1679493) (lf 16711950529) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 98966247473176) (lf 58827831894059) (lf 58827831894059)) (lf 105015911309487) (lf 1144037465621479582)) (node (node (lf 7822122132367603810436) (lf 3408183) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702701) (lf 126456320278586) (lf 11879702701) (lf 11879702701)) (lf 113263053914246) (lf 131407277777095)) (node (node (lf 10805813397) (lf 3457387) (lf 10805813397) (lf 10805813397)) (node (lf 9076653869361651925142) (lf 136355146301546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1712209) (lf 13429720636300764741676)) (node (node (lf 55528894308389) (lf 15704342533) (lf 55528894308389) (lf 55528894308389)) (lf 105015911276715) (lf 104576584825608357357961242) (lf 1859795))) (node (node (node (lf 1695879) (lf 3195149) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 100066832859176) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11806208975238779568160) (lf 6778806307)) (node (node (lf 1253401) (lf 3375425) (lf 1253401) (lf 1253401)) (node (lf 3959840803) (lf 14227767368) (lf 3959840803) (lf 3959840803)) (lf 120410282221763) (lf 57731273269289)) (node (node (lf 10805829787) (lf 3449251) (lf 10805829787) (lf 10805829787)) (lf 35737953542169) (lf 14698586323) (lf 139104127590605)) (node (node (lf 8412526037914533249156) (lf 12885426183) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570860061) (lf 1810525) (lf 16712016057))))))
set_option maxRecDepth 524288 in
private def p2455142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x114c6154c3f84461ba261ec63f106530ee4a488bc98730b340434c3791aa240261ac591138d14fe29f882e91e723cc20848d5931e23524a4c98f129130ce24e859692fb1e1c36d48dd91ba266c47f487590ea25f2451c987114530c6419854b106130be03a8129111622964c488a4985b3004419499990f626644194c2b86160d7a614c4c500cd309e3f5830307320d7a612c3f5103d230646c824310ef21dc4604c23897e165a610c78100cd307e1758490983b207c60dc97b131b263c4c64c1997fe234a60bc71b1809305631e883297e72fcc4604c138f0a1ba2607c57f181d304628585fc981f18642fb4c0d8642302e43c88da884f109c0334c0992f6263c46a8320980f0c0c1ca83609247263c4914c05875e2002601c94d11b130064bc8bff933626625fec2eb04a52fee4a8897897f3180c40f4bf789aa1b4a5fac6790d592fce4b68980917325dc45c4bf1879223ae43d88ea97df0094011832097db1a043eb4bb3976623525f5c56f138d2fa618187eb07320d825f3c4db0d021e2436948c992d223225f2c2f307f60c725f1c2f106d6083419086d711a625464cd895097c312dc3564bdf8cf21aaa5eec1690c6a149c29a874a97b7108c033410185e226644cf887b10ea234c47f88e1063e11fc080834097b31b0435f85330ef2019a5ebc6c10d7e14cc2634bbb8ab22eea5eac2770e992f4e3f487e497a319ec3a8872c979f19ec3a88b990e5a2f364c58bc19336256a5ddc2d1010d2e763f183db0bed189e3138b45100a2e745a44bb592922ece4c7897a97630cfc36a8b9591c6255e4b689568423083c1088773972a0022313c62717762d2a313c7731692189c5d8827504ee09bc5268a1313aa20345da8b350a1614242818bb3003a021c033813d062618a45d74bbb97761dce3138bb104ea09dc1378a4d14262754401880716962cd428585090a062ecc00e808700ce1dcc09e831308ce2efe0b483e8975f0fa40c885f68ee7189c5d8827504ee293450989d51006201c5a58b350a162f3400e8765827a17da313cbb104ee284c4ea86270fbe2ecc59a880716921dcc3b2494d90ee25325d4c0e7068120ee106833e8ee727545098bb104ee189c5d9883a8c4f2ec413a826f149a284c4ea8773175e2d2c401880d16922cd409d813d026a021c5d4877100ce1d14313855b0be92ebe3b98bb104ea09bc5268a1313aa211c5a48807166a04ec09e8135179a2ebc5d480670bea2ede29a87448ee71dcc2fe8bb690772cd4406879916951dce3b98bb104ea09dc1378bbf166a20344038b4b16922f0441d87658eca1d125e0c7e1107a0fa25dfca4d142627542fd8bcd1696200c5a48bbf0c52019a3b9cbb104ea09dc5268a1313aa0f745e08b4b0ee62d244038b35176617f45e6c65b0cb2021a3b9cbc10ee52f2636186bd0e3207ea5e0cbb107ba09dc1378a4d14262754401880d16922cd42108067177f189c2fd8bb38b0e161400e4bb1949a27545d88bb30fbe1f841f68bbf17822d2c401880d16922cd4210841f0bf62f1e313806697832efc5d88bb30fc20fb41f787df149a284c4ea846708ca2ebc043874917962d244038b350cb217f25dfcbb117661f841f683ef149a284c4ea8bb51696119c232808709fa14245e34bb39762293450989d517662d2c5e68baf0e9a2efc1f683eb06220c4c5e0801c977f284c5268bb316962f345d7874d0e8e2ec44ea8bcb17922d244038b350a12021c2328bbf07dd2f365d98b4b1762293450989d508ce0fac1f787e306220c4c00e8bc90e962f2c5a48807166a196c2fe4bcb88421dc25e4ca4d13aa142c2808bc7966a201c5a48421083e019a5d9cbb1149a284c4ea8803101a2d2459a8bb30a162ed41f68bbf86220c4c00e4bb590062d242108bb497671d2c3b884210c520fb43f185fa9763293450989d51762056c5db813b027a2ea45de8baf1696200c5da8b490ee22eca5dec7470e9a0a9c294806697632ec409e8bb69777211c5a44bb1949a284c4ea8ba9177604ec09a8bb1003a0c441f38bbd0e8e1d343b885091692021c4018bbe97772eec0a0815d166a201c5a48bc58eca20a25ddcb35100e2d244068b4b13aa284c5d48a4d025a1dc45dd4bb1949a284c4ea813b026a2eac28587710e9a2d244018bb097870b340e74bc1949a284c2858507166a021c4068bbf88ca2d2a5dec189149a284c4ea82d1010e1eb42aa8b4b1766200c4068b49166a04d43b84bbb8f321d1a5dcc20503a2073a5dbcb35100e2d244068772976b29344ea8803101a2d2459a841f0a06019a5d9ca4d142627543a587490d361a7400e813d026e2cd44068bb196962ebe3d787ad010d2eb6445886b80b221ac43f486590ca00225d5c69b0a161d2a5d4c69b0d3a00725d3c00900b221944c3887c974b0cfc5d1c9791743266c46e4b9f8efa019a5cec80b0ee7211c5a547718ee61dc40334b9b888e20c25ccc40510392e5e28284ac972b01d4434898911152e4e4458074972321d44c84b8f8946127c3a24b8d843a1bb25c5c2230dd92e260f48332970f03642ce4b8587022ae25c1cab917030e2c53f4b7f96f62c9c5bec5cb16012dee2da85b916092de655d85b9157d2dde5ba8ab907022a6a5bac36f06ea2a7a5b9cb6d16e32dbc58985b5162d2dbe2e085af164d2db658f8b2f0b562d1a5b5c02b0156056409f807700cd) (ReplayFast.packedGroup 6 0x12ee01384ba8ac3023c2b040c78046031a5e3c80317312eee40188308ad320145e844e387563162270c02f18f5137e0178bc6899700fc26f42ed807e13820d4c03f09c5011e01784ca807300e40234097812e15a206ec02b01b9037e01580de81c300ac0704095812a0bb2049c0930351010e01c8042808b00e402244c7807e2eea07bc03b01ed03ee01d80fa81f300ec07c4233807a08ca116c03d045903f601d80fc840700bc263402d805a080a0d5c093035508c601e8230846b00f411a422f807a08ba266c02f0999132601784c8899f00bc2674201805a08020fec02d03f907fe01681fe83f700b40fd4d178a4a345a219c02f086535fe38c88009afb0c2c69d4d7b83360dfc23f4d7980ca10da5f6c5090be925c64c7897117d935de1b68ba892bf25b44af4d638cce20ba4aec31d11af25fc46b488b931e257243fc8031ace1e3403a888b131221fc6b187590eae01626bac26705a535ce0c583e89ae31d9c3b480669adf09bc1f34889911201d26b6c4fd0e8935ae57f85b9162535a629886c29997135c6654d678c1e3596206881e9ac7207440d840d0816183402c4d61857a0aec19f4d5f889e357632188329ab70304206831e9ab3054c18f488580b224f44424d578c062c526a9cd5314d13556401881c90d321a40044d538b7a2c4a62acc5507cd24464bb89109aa309d41f34d4f87e20f9a487c989121d35360e381c507cd352e40386031035352614c83e69a8f1e144214d458f0e20ba6a1c27707cd35062ba8b149a7f0fbc1f3815b1779312e3bc8c4a9a7b1aac358867d097534ee111835c9a730be422383ca9a6f2e6c418846f887e2ae2236c22906c90d8e237808108d90d6e1b187dd06b530fe3f88c3e9a6b19344194ca38d321fc46514d3389be153c2ac87ca9a632ecc18e46318c6618c40334d2f891a121c1ae442f80c601942174d2d8dea1fdc5fd86d69a570ccc197816501bd34a657083f515ed2f5e5eb802f0d81349e1b88d2585f210ec19f4d2392e21f5a5d8c681176134860f586be9a1f083468786d2987300f461c4d1f8b7e2ba268ec7150d89330617982f1156d300e0ef8c031981346e5118086862b006400d83149a3319e433d8b569113261c4444c0398060c7268bc49f0a1d31963698c650d513456015802f0b3d344e0b2859a9a230bcc18e4d0f972a0cfa686c8050ea2206a685c80319393426401881a9a0f1e5c373492592fe2492682c30b0fc9252e4bf894a914325fc4504cfd99fa2682681c715100124564bf89149a031a043c38cb899ff2644470834091cb24244724cfd92ae1b4a67dc80b106133e63a183ee99ef1a3467ac3030fc933ce3e7883099e330044174ce599ca20ca18ac3150fc933be659882e99db08743744ceb98361fda674c43906b9339e34787e494af1c2c374466394ae198c5234a5790b6295a672cc010fed338e18487e499c31a340fb870d0d81337e21f883099bb19ec355488d911a01d266dc7090d7925064a18940979b2f343974cd98fc6142c5d583e50bf91b7e26186bd0dbe12b2612c80907f6207a03cc079148e19b44248a4d0b6a295a521c8091849198e2dc8a3e80f3290c03c80770cc218643314cd7932e302c18e4cd5860a0fa2669c0d902353346636881e999f206c666cc6d105d332e34086d299930bc418e4cc7823a177a655c4d11955330e05d8cc2998b034c19a43bf877603641df4cc3895e1672660c1df17bd32fe39f83ee997b1d3c3544cbb81860c8265cc20d0da932de19f8cb5933e23864bf88e09967267c4aac97f12a92f860ef831d18062f82658c6950e8932be3ba86be995b077c1924a439486291c2d68a3e99571e143694ca987460d82653cbb50d55329611486f0994708a43764907934a11fc43cc879120d328626b8c9f8f0e1b4a64ec63f105d2e465c8894a99370e64181832e9933135c36b4c978f0e1b5225ac4b50d5132562bb88649927039c21d8340992320143a8881c90d326244344bad975a01d2647c2f1068131c6405878718e132361f9847e99170e0417983f3063921f643e805890cf1c0425b86a890cb219c4324c89880a207a643c0c3063d321603a8795112224f44b54c8398061aaa48bc987122d10ce24f8525099910c6219806108610d3e0de834f066532062bf85f68853088c12c44278852109a63fc7a3044e1ba263ec39b06b931ee29884c6978f14c4266495b8d1a1b0243dc82116121c1454848218dee1be454246298c522f1a2edc821131621ec4ad896f0e5a176c3eb4c5b93021fda46dc8db18b61fda63cc80d18d131de2d789c685cb0b9412d4c758e221ba2639c79f0dd131c6220883098df206c636cbff1315319e63389e298d718fc634c441106500860128021041a1bfc121492b92fe24aa493c99b124d319e4e5885b13a616cc4e14c6592a2251a5cfc9db173e275a631c07508a2223c4b488fa98c31f6462fc1f70e2e1afa47ac98911e9317626b86d28a7f07dc38b868f0ec61afa29ec53d0a7d316e43c898498b30c14209832e983f0e9c60f4893927e21ce03a88731125315e1fd83ca98ab1f843a34c538f2220ba628c2f10641313e1cc8800989b04f41f74c4b8eee019a461c879118522fe4bf88be98932ffc4a34c478746311638d880097eb310c40f4b9f804e00945fa477b8ef62e7a621cb9111ad310633c86d69857)) (q (ReplayFast.packedGroup 6 0x1b0a712c68d1c471c2435f4e21987a2cc2709c2f3087e0fcc70948db83be1c0c46d8d109c3f077c3584e1d933e386e46b8e19863e385e05d859a9bc7269443c899d11da267c46b82f3087e0fcc6f14e15856e30ba709c31f079611f46bd847f013a051416b80c9113222326f0c09d1bc138462a98d169c1f15fc311859a923f247c2b04e0d91e22692705c38507ef0bcc1fb4e098ae215cc4324e078afa21b2672c43f071633923b0c76100b2259a464c2651192226a702ca5114322eb2661c1df1985380e3838b069c03173453d4cc3929223543568cc3064137f635f8dfd15e137fe343857b125937f60e88c8a99e333c43fb4dfb991608ec23e4df98d821af415281fa87ef0fdc6fbc1db063937d648b887c9be708b400d81bd17ad37c66f78b170b5a2c126f7c5ab0b662bfa6f6cb491b822cc26f5c879134937a65a58b330b662c426f3caa91b7e2a926f2c7150d7d378e18f83cb1af611fc0a2809d02de378609480c91bbf22644534ddd888e0d026edc6810f0e24b44ce882e8ab315642654dd98d1a1c2c3f486e69baf2d9c5a585b516652dee5bd8dd596fe2cba5bdcdd316f62d1a6e9c5b50b662c326e8c0d70b41373e2c084c30959373638486e69b971a3435e4dc996ca371e2da8b309b8b112c2248bac9b871f841af4dc18b662c3a6dfc5b3154136f60928ba69b7722644404db59b6a2c626dccb21169236de2d58b309b5f36bc0934db5968216ac594489f913e22326d9ca231b6324b44ce4c19887e26e460c88329b5f22945c94dad9b5a0e2c1c08a7c9b5b2a0c1c28a9e9b5736ac1bc8385153536ae53e836f14fd26e61f989b89b53203c237463b8c7636a459a8645164d36a631e863f164918ee5a58b330c762cfa6d3c2f9067d369613487489b4709dc69f4da181b610941984d9f9b3e29fc1c78a609b3f0dec1bc8a5c9b3b2b243a88ac49b372a346ccc5cb1509365e0c581409b2b0e3c02082469b272d543818a989b23312c03384c50d85363e16582cf039d363613b8d710e8d362e6b887449b1302142a98d878e9a26ac13c4d85901220145704d83831e03ea6c0c19b0cd5325e3408c9694532d143018b3888df11bc5144d7d887e111c55c446f9066288c2374c03980634ee5b1875116a9348e0c5813e98072d8c5138b5497bf346456cc7510d5128a65688c69156d289e33d86a89447111c4194a1f95be2b1c17c84470791286e04086608cbf1a7418387e48cbb197c041865c942f01fc03d866094271ed43df8744941f20244018ae693e3160434d87e493db27c44f64a0d831e03f2504c6970dcd024618387e503860cba014c091005128165028a7f06e62972502c38906e22982500cb410c062cda4fac603164d27c64f88b270b7a29ba4d3c9f3134e27d440d49fd93f218d42cb49f98b3a059c2cb49d18612160c3f2407980f218844e849f5903a0fec5548603154d27ce403880915b127c62da85cf14d527be4ba85b50039272600b8309139127b65a38b2f0b6e29da4f4c063027d278601f803d0de1277636189a9837e26a24ecca5f074a2a6a4eac1df17c927462f486251356019a4e4c0d313830ccc19882a303f926f62bf850b0a0617a42648596934f269c56c8807103526e6179837d136b077c18e49ad8a1612b24d5c745053a1d324d4c29903f5269e56d860315b1266e0ee8bde931f1be4601401d939a00724c4c9c9134d261e4e0899a92ff26e44c7497793d226224bac9d5130d25ce4f2897e92df27b44bb496d93c225d24b4c9c512e5258e4da896e928b26b44b6494393ba25a249ec9d912c524ce4d8894491fb26f44a1446d93a224f2043c7f108d900e64d58932806326a4018401f803e23f2014c0290071010e0148042808b00a40224015802a021a009c013010d00460088086803b283400e49a7941200724cdca010039263e4fc801c9313289c00e4987942600724bfca23003925de514801c92eb287c00e4973940a00724b7c9f5003925b64f8801c92d3286c00e4963942e00724a2c9f30039250e4fe801c927b283c00e493393de007203ec07d003901ee03d801c807f00fc00e403d807a0072018c031003923f64d3801c80ff01fc00e403b8076007202cc8fd00b101d649e8074801324f4004491b927a246a44ec93d11391a2e4b4868a910725a4441487192d221c2437c96910dd233e4b488ce90db25dc43648b392ee22ca44fc977113d22664bb8898925f26244b1491993122462463c989118d225e4c48896918b261c46248b7930e22da3ebc97f0fad24b64c78d22910f263c443490d931e24ba476c98f11d922464cd88909213266c49648f1921223c2485c9431265126e4b6849a8faf25cc3eb489192de1f5a447c9750fad1a2e4a2868a8937243424d48879216126a03ac89100e9220e447807480b3221c02c488191020162438c88300b10026438800890df21bc004486d90da00225eac69d17a9176e40285da82030db40804be18e0a2f8236fc6970dbd319633c8c64842300d41084d33807e34ca5e7c805179d34b633c8d2c869f0c341a7497d8d0225f2236c30d08d933de3f88d7c98ff1fc469d4c7b8fe233da5e8c69918fd03b601980ec85bb023416e42db811a0b6a0cec08b0339032601180c89737203c5cd41e3804a078a0f2c02503c9085601a8214842700d41094217806a085a25ec0270979) (ReplayFast.packedGroup 6 0x1bcc38186fd16822d0c346877510b237f2039cb7300b61624039863d0b9e2a547578b6480e7016c5b585cf152a2d9459d8dc91d2e2d6474e880f14aa28845b28589134a21e44ce88ed133e255446b82f307ee216457c843f07e638cc70983cb079211f4688831f00e6048c09281d3047608e40648c9711913a5e54a899f11ae203c42c8af907e60df460c8d1116a20744657c7090d1a32ba6fdcb5f0cf62d426e4c9a510f23a646e3c43f113b0fcc6bd45cf9b8e016c5b585cf0b12372454589a510f22674476899f11ae203c1798859150636b421f83f319160f2c1e4847d063e0a2c091812505560b6c064889d11a1372602d899f10ea269443c88d7070a1fdc2da83851d2e3a8c1f98dfa96d737242e9858900b62dac54a8eaf9d323666407837d1bc52dae6cc85d30b12203c1c28de30b962daa02dc05b16fe2d1a752c30d1d371a743f2405b901e016c419843f1d4a3a6a756c90d0bc93a967528dc69d57062c05c4ea9831617ea457c883115d3a96407805b1d4a20ca753c15901560372752c5b51d45016e02d8e6c9a2b05642cf4b6b90b22ba202dc63f16e6016c598477b888e01de37e820d0fee2e8c6d3405b8c7e2a2431c880f070a3a8c31d82f3078615fc31180771a2a32042fa85970b36234c08e852502b223ac1e58b6b07e2016c3bd88289d4710fc74b40778afe188c68a85970b3632042fa80bb02b202ac09f849f0a4a0c7c041807707e2143c3b8882887f30bcc1fc477d8efa20a25b7cb4716de2c5a70ac2f3063e0f2c1e480bf02ee3852750c76b10510fe61fc8d589d3f14844354e9d86fa3a6274dcb651d33216457c4e9790b22bb274ac3fd103a0a241e44e93889611245c9499b8eba266a6eec2f91bb93a4621f8e82879b0f241e6830102512e9637e820d174a1fda04bc523012d3a0e1fa8e65833611fa519ca330022005400989629aaf182c6ab49a7966a292c4e98a1105e60fec1e18a0f134e30943a785210c12220431d8b27106615d44cf899d0fae23b433b83cb0d7e0494385886d0d062d0a2ebcb3505e60fec1e18a0f168e236c5a08b731d06309473288d311d6175a741c98b17fe18ec4194e6587f60bcc18f80bb1a2207441e189a7184a1d3c2ff89350fee1bcc2cd87df0d7d24d64bd897911da175e5ff83cb0bae20ca345cb47126a2d1c34583fb1a22074c0e882f3063e0fdc5a388db16822cd4224844b1496274c50883c3134e30943a785210c1221ac4428b93119625943238e911d0639946ff875e9d2325ec4ce87f7105e1bcc727ce4f0d7d3a0e4768e8296fb16d45be4e8f8c0618f46128e8d98da20ca745c5ff0b353a262d98b329d0f19e437c86ac9c330bcc70c4e83813a02841e7892d056a39aa617ca4b13a6284417983fb1d062d1c5f889911316235c4758bff063e0f2c41888331862051c04e8e5f02ee30ba5f8c2f307f6309440e852117e23a040a5815307960c7c742c8d711dd3a0e58b8a4b13a60bcc1fd8e7f1d06262c4758bff079605dc4194e8385e60fec612881d0bfe14845f88e1b1d0223bc0a583ca9d03185443889369cff39fc345c99110ea1a2a73fcb1707f6236c52589d305e6309440e85ff1c3623bc0028153063e24d660589850d171fdc3838b04800b148417983fb0c2a24d449c8937114601641fb82890eb2234c60583cf130a04a43fb8003000a029c37e868b112139f600989329cf7004c4b94e1d85e60fec61285ff1cf638744194e2b85e60fec7154e7b8cce3092715cd671322262c46b88eb1c5539e661e8b129ab7359c6218d5a9cef190432182f307f639dc4c8898b11ae23ac5ff831f07960f2441880bd1c2939de320864305e60fec612881d0c1a2fc443588851726259473b8831133e267446b88ed1cc20f2a73bc2f307f61e3c15b83c90ebe23bc46b89d497e30bcc5f84dbb9b76032273acabf0b662aea6f7cdef162539ce5c8881c9ce3385c1914e6f8f0e2d62736c63f165d39ae39382649cd32c7c733c57f0b3537562e58a3c9ba7374c6ea4e659a220fdc0e98ba69cc7130c2cb4e6185e60fdc18f8871013a22a40944e5f85e60fec3c78793056e2d145a183c90d2a1c3c47788f111ae265c68889d5103a07445a0874f0d7d076e17989911316235c3eb88eb07960f240dd872b04ca014c0ed8129017e0c8a72cc2f307f6220c44488a91cb2309440e86110c2621f45f8c3f705122fc44694e5985e626444c588d711d639641e54e5d8e56099272dc0c5064539661798e2f063e02fc0944e579be22c9a72ac957111d1a1e1c282f307f625ec4bc898d11aa23b4612881d1c163444717831f0a42074c05f858b10fa2204436889111462314343812904ca0f3a729c7e90de1394633d8aae9c9f1a343478b431c9b1e1c5a2493f86fa0fcc21f880f05e6234c46a88eb17fe24041e583c9106220cc23f8177056e152c0a2888910e622ac49f819d0b62193a2b8c5710ae621a2725c68f0d7d39260e282789c8f15b45994e4595fa10ec5674e43811202341234e41823a17da44fc2b1057608fa076c3411ac2227c0764e3f8e2a2bca71ec67b165938ee21f8aec9c7330dc18f4e378d3a38d613687469c670fcc0cb847e9c63039c52e48cf813a04a445488cf05b538be17983f9018a0c7a716c015002200f2715c31f028e0f2a714c72f0a361cca711c68d0ec6388a713c68f0ede))) (q (q (ReplayFast.packedGroup 6 0x3b9e1ec82789dcb0784200831c9dc711346b088309dc309d43a34edf88820cfa66fc80f19bd3b764018c889db71e843744ca78e06077c65387f69db306440c583ea9daf16bc00e4ed58dce1bb43d1822c9da719f433f8864939b16b44e64ed18236045c0c081aa9d9f12e42598ba69d9b22444c54ecb8aa617ea66ec18503551dbe0f08cdc8edb1dbc3b680669d930ec4763c0d906613b1603180610f053b0e26c84db0ee510b6215842d00cd3af61518ebc9d8304d42fd4ebf94f616ec5884ebd82b610da159c3e905360fba0dac2b3036a098a75dc1f70d7d3ae6202837d03be3ada67fc44105e233fc5e34eb79296235c75ac6ab1d671f4c18e4eb18c4e2b6a757ca4d002600444ba4ea98cfe0bd43eb4d078d2a341a751c40b0eba207274ec67f05ea24b274cc39906b93a5e01b886b1d113a461d48c589d171a5c34c896c9d13151c0be8b929cf3088c1d182569cb302f417b831e9853166c2ce816918512f6e6d08bda9b0f1f846c34e358e061fda70ec013002a00ea390c64718a50016002843f11921c8446dc86115f11c8621f88c90b8a21845744687870a236a1fbc7970dd1001671a83fb087e112c40788c90cca39e46f08a3b13fe2be44df88db15e62ba473b870712f625e44c688d511da2ffc612881d17ca0fdc1fc80051c3a1d3c39081d10d0e33f472c4e7f8ba22ba273cc861119139de38387f69c5700ac01785a08e43148440788851c56259441787210ebd39ae2e885bb165d39962de8b009cc31c5435e4e5f898a336a72dc647105d39667128af49c9f17142d78b009c7f19145984e3b92f61fda71ac8c9087e215c4308afa9c5f215c5984bb397660c7a142c1b1050a09920d9c1b303c938ae74086471b89388640788ef133e0f2439288308d0f25ec4c68c25101e0fec40e852111aa0e141fc88ed11b6112c2248dc50c8e1a1c0024e1d8c0e18246e24e13931624242ee48f191e2265a6fec57f0c32166a449c8930c9d379e25285510995308658585c516391dfe3bf8c209bc7390c0ef8a4e8487091c12182ad05b937861c2837d15f123264648de69b6f1fa438788008cd319a423f4d6987123a42643c60f07fe207a617c20d1b4d082634282090da930662cb8bf1893e28be29284c893631f6471a49a79d4e167a49fc43f1cc9232602d8de88ae73a245a541db8d1e35a434786c30d7e1ed45c7820280e704741e7405b85e6203c02d80731422274c5258a8d10a62d241fd885d15e210fc1be8573162e23244198c311062397c0ed893f1322262c4cb88d711d621e471783cb08fe05dc457c8af033924fe407843f13a6292c464883106fa0fec5088c25103a18143a7893f13722f945a081d10e2a393a464c37d07f60bcc4cf899d134a235c4c688ed10f238bc61283cb08fe1814308816f1cc115ce1be843f101e16242b98d99185e174c31d45738b120df421f8a4b13a6203c4198c19133e26745a088d7131a2f941fb8bf103a2074c2e989a683b70fec1798383190e234c60588eb132e0f2c61281770c0a39620ddc1bb1cd5049646b831e80e7016c407812503b62324543860b184a262c5ff857300e523260ed8125102e016c40783c311923a3c42e843100e621745418a8b0afe16244d88a2f07f6203c179899f133a378c46b898d11da0d9c1bf8369184a20741e583c914ba29fc2ff874f023a09743f5859b0b2e200405d80d70f8a0c8c0e882a900ce347e29285fa9193016c0ed8573887e217454141db824a0fec02d880f05e6232468f8e8f10ba15cc3058c25131623ac5ff83cb106630f4618883102ee282c52281da8ae7203c7478aeb06fa378c73c41db85e6262c47583c9056e0f2c4c888d71b6e01d44418b93119622a40ed85730ae204a40e98e5a9ba7310c6124d1f887e217468f8aea990f0e0c6434d5b98860c7a464c12507f6016c40782f30b12374c464863d0c8618fc71d8d991ab637f47158e1d1322262c46b88eb063e37841e54dfd86fa2bb26adc80f0706356c70e4d998afe18ea6adc80f05e60e0c6ad863d07f626444cb88d710f236dc7418a3b13fe39da464c58907f6203c1798dfd11923a3c419899f133a366446b898d15de30942bf85ff1c3a166c1b3836b01762ae419187eb03be38fc40048c987f6203c179844b089210fc6be89bf147627fc53287eb074a200437987150e1e2bcc57a8ae903be19e467e8889119226444a588d70fae1ab419184af017615ac2ce4cfd8f22135467e8c529bfb162440783831bfa3a3c419899d1b322634577857f1c3937f621f8dc98b6e2bb26e3c0bb1d1536de011802506452df63018c2491930fec6128d67103a18343ae887c824b049402d8853152d049602d812510a636dc5904125901e0bcc2c488c916fa28944f38b3d0c7a374c57d843f07e60df4419899f133a269446b88ed10f2344418f83f707920f2c6e3847d03a6048c09282d71b91374e42e805a9b93032444a88c510ca37fc1324b6b887e20ca464c05b0b12174c4648b7d1b9236645b54dc9901e38825bec85300b52dbe69185fa9193016c21f88c896d7217457d48c990ba214c57d468b9d5217d22ebc7630d79016e02d85cf9ba62d1a02dc05b16fa2a341c285d70b9e2dba2ebc80f0d16175a2e7c589070a203c2e9857f185e112c73f4073987a2a2202dc05b133e235c43a807316922a345a383850fee) (ReplayFast.packedGroup 6 0xda467f4ca7870a329a702c9db1c0936a61e18da89a6f203c69b4b6b901e2daa795c37d1e5537de1be8df6990f20246434e5f8eee397a6ffc8111bfd36262ad8d889b2b1c1c6ca4c9f8d02327a36fc5810dbd3e164048fda93371be44cd4f598f463d62390c80d0e413a2601b8e889447203c5114d39901e34e27b8c69d1ee106ee14481ba9b9f1a446e74e49858e392235ac6b51f093b9e0e58ee69e7706fc79d4e8b8d2a3a2a7f7c6630026004400a89429fdb198c0098011002a261a799c0af1e6538b654a822316b130e63318c389b4f004c7164a3f888e369a331c663147d3fae2028fe986d233227f3c3110fc932ee00b80dc918301044608cba9fcb200c63546cb8d96342a7f1c80907f63bda7f0c64118a53f7e06c83ad06652e362658b8c9fbb17fc2cb4fdb87f620727ecc4411e913f5e38486e8838f071c1164fd5837e07f220ec41d10513f4e13b874698b7253462d4fd184360d7275ac94911aa3ad27e7c47f090a0abc16d4fcd85e20d0a7e5c71104b129364448a478f262eec15c8fbc8cc7198c5238a4c9aef0bc46bb4fc9803203727e3ccd110613f163058d089f870a3c14a84849f830a3416d4fbf8fd6313a7dec6790da93a661818e989f770e646db4cf38ea219ec64886ab07e207441974959871638d2472c371088219e437c820d0daa25644ab88e5134233cc76f4fb98c0631e46368d0898f318f463c4fb7829e11fa7dac40505e20c7a7d9c4091f63184c40f4faf874a20027d6c37506893eae2c287e48ecb161c3b24fa983e20cd27d3c79317753e96401882e9f4720241fa881c9f43037c19a4ba988822ea27cfc50b0be92e2e3868b8a9f3b300467d4f9b91560672695c333015234aa7ccc28f08f93e5e0ca847e9f2b04f41f64f938ea21aaa7c8c5dd0e4620ba7c7c9571342342a78bcf1708fd3e3625184cc9f1704f42fd4f89996620c27c3c4a309913e162518f429f0724b446f8ba89f0315d46d88f1e816302cc05887e49eff046c08c80a901f91bbe3ec86ee9efb1fc43f24f7b81b2166a7bcc6ad0fa60c827bbc4a50e89320e38281df190626e2517cb8f145d3dd655b8ae71a022b8278dc3611e360d7a7b9c16709c2006406f4f7184ee1d2a7b4c333065e05947b44f6f860a0cbc7b6c4190836019a7b5c3070d260ccc19786bf0d8205942998f69854e019a5e1c69d0e6a0a945e18d3e9ecf0c44189897e9ecb1f741f483ef02d20a6c0334f63875e0ec402149a39216268a7b0c5870b0a25fa703c53502d2019a2bdc57b1c0d3d7e1828ec69ebb055c0a04daf8bca17740ba814b1b5d3d6e4a588d71d661ab27acc7111eaf088437444b58eb612d251bca370026004400a897e9eab1a44349897e9ea720c4618817105622e4a4f0c3090d2a1f7418389e106060c146c384a50dce1bc4388822c9ea3009c01286b09e9f01644b3875e9e9b1a947594f4b81a6036c0a04ecb8afe3b2c6404f4985e20da419f4f478fc61f6c1ae8361031a03da617cbdb067e0d0410680e714e52f6e5958c2f15ad002e0058bda885b002c2164e1d801638723bfc00b0efd1db6005876c9853002c6144e2d801638b26c8c00b1b2136360058d8c9b47002c6d1407d801601f250bc00b142d362e0058d8a80f3002c03c407b801601ea01dc00b007501fe005807e807b002c01e403f801600fa4f0c00b13c118c600586309897002c6254d3f801634fa6b8c00b1ae134ae0058d2a884f002c2134629801618a25ecc00b17b12f260058bc880cf002c0334bbd80162ef23b8c00b0ee12f2e0058bca948f16cc5234f4582d205741f54f438a6613227a0c80d0c8a20ba79fc5250a193b9e14d8ee69e7b056c09f4f3b853209e2715c15d028134c61b782f113cb34c43fb49cd8d2a1fc4378482386620cd41d781fc83bb101441141d58d2a1e5c375402f8416227c36a402b83ba07545d3400f83b20bd4190400d805e25ca005c02b001e003400589cd12d127162d6801c8057002c007800d131200ac4e2885b12e616e400e402b805638ac007800d001627926e9cdd317c9279631689ef10a6279279cc6950f563b8279bc8150c8a339279ac81d0f9a1aaa799c18701ed3cc60c381409e5f1c4461f4401880207841924f2d85b2077411f4f2b87e60bcc4c74f298c9220ca060c40d01820c92793c64b18a53c963c38cfa9e4712c433e86ac9e4311145d64f1f901a19144194e798e2639e20b9c5f50ab61d120b8c17102e620ca78ec7b510853c6e166822e9e33207478bc98d12013c56404881c9e27201440f4f118b7225a2156c2b9055906de0db81af06390ab6156847c9e1f026c5d34971900a25c2017c02f12893c363028807103d37de2008df68517100418e828b08f93c2e13a83ee9e13151c3694f0785a211ca782c27508ca0fba781c40508820bc41b4899f134a3c0646b88e110f20c7419f82391df93bfe40186050c8a3a3476e4efd880a11f2646c3690876323277dc8cd05b53be60c080fc80bf1c4c400405d906630c4449402f8b7a0072015c05d005e00ac02f859d1c5615fc31a4ef79ab6207277ac78d11113bce2a285e49de3113c1a0817b1065387e3ad8e1f0a3a206a777c09d024d039622780e506813bb62bf859e9dd718f440688330bbe10e408e83e89c2b38547404ee9892a13d247bc87111ee103a719c43d1c653576407844b1ab9)) (q (ReplayFast.packedGroup 6 0x742bf87e30fb61f7c03180651cbe364459581d1037a06fc0f8906320da2a941f88d31157e118c1b28f3107dd41c619a8f49154941be030826b20db0f9c1f68467028141a613b87471ee21eb42864f5d882e105403345938fbe1b0c2628593105238be2108e2b883e019a6a7cd4f166615fc592880d1c5e3d7c4bc8bff1302255c4bd888b131a291450589cb0b061f8c3ef8fdb166229341f88e2b07da0f9c0c4843902823d744188c311066050c3c286391b3219248348b2d0cf61d44686878f0c0e17544448731050e21f2834c7df20561d1a526c80d148a282c4e58c91103a207c596874f0eba1d6c304874710fa1e143cb8831105e2cac0be86470dea29327edcb330afe2c9440685830b0200743f187df10b2215c5768b270c7631a460a882f157e10e43c283e707de368c2108b2d02821e1c0c380871655353e6a788471661353e7178f5f12f626342c18581003a15fc59288070fc641a43d287a71fb6004c40e84671a9d41a659287df20de2cb43a3874f20d938be7af897b131a160c2c0801d0afe2c9413b8b2d1c5e2ccc8348b3120df1d44836cd4b20d7213c59350699c5e211c5994f4b865e0efc19a4e2f8b06160400e8277165a19ec2bf8b25102207141358f5f12f22ffc4bd888b121a26344a483c3148a282c3ed856b0fbe20ac4488e2f0f0a1e343c3878f16561ba43888a891e962cc431888570f7e2c9c31d841d182a2a9465382f70e4636ba7a5c7df0f0a160c2c0801d038a1f6c13b8b2d0f0e2cac37886e90996020c580871115121bcc3c6857f164a20440df8a451416272c3f185891f26324481381df07e220cc552843919aa3d2c19a4e2f9056160c2c0801d04ee2cb433d857f164a204412e872f105e1d447178d989ebf16043ed87df1ebe419e3799063165641942ac4bcd8cf632443a88bcca0cb418c59585830b02007410e8a890e0e2c022acc6e90ab21bb2831c6fb16013d7e3fb8c5998b22afc1b78f5f154931661b385830b0200743f187db18b22a941c2838115122bb410d904f88a60d7262cc3670b06160400e87e30fb631641b0835d1e8e114c06c8aed209e0e2c5444c5986ce06f410d8c5920c32a241c58aec9ebf0d9c1ba837b15da29ac2098f5e990b20c46188c849f330a547cc505f86e20bec1038edea0bb09ac1f3505b8f361e740084bf997f21a6c34e893297f31d143a582cb0f3615224f9c5d313e62fe282cd059151e1bf45a650598dea1c0c5484e0796a61c0c54b46638cc6381a7b1c6631ec53d963318f649edf198c7b74f6b8cc63daa005c663001510b6331842c8eff198c3bf476d8cc61db2614c663185136463318d909b1b198c6c64da38cc6368a6c5c6631b15004e33180128023198c00840158cc60052318c6630c61312e3318c4a9a7f198c69f4d718cc635c2213c663084d18a6331862897b3198c5ec40438cc6010a022c6630089131e33184c680cf198c0334bbd8cc62ef23b8c6630ee12f2e3318bcaa0af0a5447b4e2b87da0f9c0c48e2aa0ab198c6d38011002a004c01f86eaa0a719e437a86a8a0a3198c312862100cd413e3f185810b060ccc0f4803aa09b03640b081631d8e1f8c2cd411f9102047c4464f938cf63e4a825c37f1cb14126348869312e53fce15283349cf7198c00a8e7a9a37198c32c865b1a3537de434886b05ea37da7b6c7df1ed314cc29a859e9cfb198c0fb8ebb0d8214cc7b44d7392a22e8481c87d30685302e3318f6c91e70a8c0b4843491870a9c15283368a93198c00a8e7c88f3198c3f883610dda3fcc374428d83ee0cca0bcc1911ae500be1b5820d0df219e40ef86ad128e253c4a88ba11186302c7de86d7067e0d0c017823f063a0c842a48179051a11e40a8888911e5411e331862b0c5e019a41ac441106941168218b69100e2cfa821c803101a2cf2820c74b0e8a0b2c13c503f8cc6004c008801511f940f63a287490d3a40ee164827880bf1fa402f5039841a1bfc36b4eab8fc21f7c0c78eaaa06f006c283827aa06b198c28180670c3e04bc2fb50338fd21c4c374503181020214817c4cb205b006407b5001830e4002815c7c10ce940a63028d08a04f19ec64887511a1a1e3c35584b502aa0a44438886b126e2e4c32186490c29409609a83eca0472a842dc8aa4916f1e1c55748b1916e22c2777c5e30bba05dc77740978a9a025a077c0ef00f5333e4018ccea043200c6848c6d18d1407e66f8c6d1f45402e25b900aa03b08ac3744ccd900a3334686501b8c9a20cc0bc85a8a033135c3c38c649787198c2858503026a04f40338bc300f9405e7d1901598da2daa809c78711c940465ff8909106620bc2ee82bd0a8a321256cc67b15b1403e26b875118c9403625b84d720171bdc6325009953a0be454d50078a4e143a802cecd1035400e1b4837d14fd4006057813e9fff2a7c54d8a5f153a3ff61b9843b1d05387633180111c39355e6ab8b170c0a2cd27fdc21f06b93fe60b284369fef0e8c1f781c5045d3fd63318013002a00444bb4ff3831a131a7f8c2cf1b4d170e2e18a6a9b4f198c6d34fdb8ea21e645964005862e001202dc31700b52ea61b98ba897bf1c7c5ef476f8eaa1dba377c66302b2019a375c6ef0dd5001611b8004926b203c49a402b804a00aa761c0371d853a564048e9483b71d8c0ed4e8f90123a3a02dc82b00b5376e4058dda99ff) (q (ReplayFast.packedGroup 6 0x7cc19b4dbd8d1a1c343744123824636f283dc6990d2e25fa83cc0f1078141de0c5830b07de05e414d827a91e30fec7c288f1079503762ce89f901b941d6079835a98eb1e7c63a50738a161d12838c40508fd41be1d08029022541ae833906a97171a345c5506d88a60fa2835c1910ab60b44834c011002a25ba833c55b03220b4400950658f421e8c70e50639166220281acc4b0f953fae181839518fd3fa600a8011002600727edc303072a34ba720ca43079617fc7204f5f80ce3d1e26285969e632c1c5878c9116153c3e34c86970075153e2a784ca9deb02546994e9fa08e166a747c1f10665306e60d8a429b2f00a408b4d6f8caa40d26a7c78f1de930ae1ce8c2a9a8f03541984d2f84461fc41b04cc98b5e2ca263ec7c50f7e0aa2211c4250846019a458c8b10bed31ce2bf8c81116317d409a850300cd08e620282ad08fa0c741458239042a22c40f2481590061104366868310290a3e2028803120626444cf8efd08fe2f1c644828f1ea6053c74f4c158b0a161c4a14a4d986e0c724fac41f1add24d61d1880086f70dec532837514c10dee1c6837b15712056202836905e220c44cf899d134a235c470898d10f20cfc1a08c8917320a2c18f81b702a6148478746578f0e33bc64b459383e21b0a1a7c57f164a164c56b89f5166231cc5998d2f102a195c664834f15da2afc21c8c7d126a351c55248159a5e261443c897917fe26044ab897b131a31cc59989f51662164c56b87f50b06160400e857f164a291450589cb0fc61f7c6cb8aed1a9e07140de8815088e2afc10d8a89000a2a941c9832f1b420fc42118a4d1b222ca240ac9cb141629142bf8b250b262b5c4fa8b3118e62ccc697897b131a25e45ff898510f2365c57688151829365e40a83f5087e290c7d1847f08fa181c3048f9910d63d4a6a7cd2f12f22e845ff897b18e62ccc2bf8b250b262b5c40a8a4514161f8c3ed856b0fbe353c3c28c7d157e0be42238ef1067e358449686cd16563214374867b0e122ca263ecd2f12f22ffc6398b3313ea2cc42bf8b250b262b5c40a87f50fc61f6c63e8439182924d64bd898d07f60bcc49a8c2498fb25ec4c68b3306ba31f41c98a89154a0fec1798c25000a24d26a7cb330fea20c45cd8439157e0d7463e8393151200145524d2f8b021f6c3ef8d2f20ce1fda60acc151a9d34be32b8aed069e10e46398b3313ea2cc42c98ad70afe2c946978aa51d1e353e4308b269a5f332455f865715da160c1b387e30fb6351c7a38d2f1d8d351e6648abf06ce160c2c0801d0fc606f410d8333151203641c78a6a869f332455f83670b06160400e87e30fb60d741af821b15120e141c78aa514d603641a74cc986ce160c2c0801d0fc60dbc1bd8379154a29ac54480d9171131ce428884f15da195c4fa8b310b262b5c1fa857f164a2c9c4f98ceb0fb61f7c379906320ca31cc59546578b06160400e838107162a9454481e90cad316613980128caf1f8c32b49f590ae2dfa32bc367071a0ccc06c8a6a8b2715fc5928a451416272c3ef8f5f12f625e44c688d5121a2ffc6a78b290cae2ccc406859307e227d421c83d5106230c44198fdb0f0a1924598881d103e1d3c29086090e8e2cb43ac878f175927d67af897b11aa24344bc8bff1a9e2ca432b8b330b260fc42bf8b25101a26044ab898d0b06160400e8a4513961f8c3ef89f5028610840ad8b3107de207440f8277037e1d3c2908b2d0d7e38943ac86f30e2e2cac4358a890f0e325c64f8f25105e082c74449f59ebe25ec46a890d12f22ffc6a78b290cae2ccc2c983f10afe2c94406898d18b2160c2c0801d0fc61f6c4fa83ef1fb605046cb8b31030e05fc40f85ff0c062c9c6a381d1037a07c41b28aa519922afa6a3c7df17b22ee63e1867493eb1f7c5dc45939666160c2c0801d0afe1f8c3ed87df0b2627d41f38bb9837e09ac6c849f5964a203421c88310f0a27d41f681890281164e2bf8b25166620342c18581003a1f8c3ed87df00c2164c21c883110661e1431c8d9910ae411c59889f507da06240ab8bb903a207c45528d470026117c22a8abf1fd62bb25dcc7e30fbe073c1668d47002527d613b81c5165a3c9483545938afe2c9440685830b0200743f187db0fbe0f9c1f48d4d04e209dc0df815d025a055c59680130b262cc44fa8b271a8e156c5dc45938eea164a6a3c5650ce92ee631c8557105e1bc43c38b2a93eb1f8c2b586031dd5195e6a78b291ebe25ec48685830b0200742bf8b250fc61f6c2b58f31177241bc0338d4707ce0fa41388277023a04b459688470026204459887a5108618e432b89f50bbd351e6a78b291e621f8c2bf85830b0200745dc906f00ce3d7c4bd88d512f210e4231846708b2119455f801315da1e946a381d103e22a944238fe9080a2cc26a3cba10b06160400e857f164a1f8c3ed856b0fbe351c13b81c5165a20448348aa505e22244340906b9fae2caa834c7e301b60cd26a3c3ed039e056410290709773353c5948f311ebe25e45d0897b11aa160c2c0801d0fc61f7c1f88c0b154a351c21c846307aa116455f8aed1fd22ee47a44d4787e2353c5948f311ebe26044ab897b131a160c2c0857f164a1f8c3ed87df1a8e10845988807103e180c8354d47803a312c033906903de0a6c59686bf1c4a073c1f786f3165608146cb86811a8e1b52798c5830b02) (ReplayFast.packedGroup 6 0x16bc7f45109802a011a86fc489086643740488439010a1154232845f220a17ec2fa813d07c201f488690de970b2e14565836915f12e165ba8b84a1c3238443a87f7191e2b2a86fc4a3095e266631c86f30ff2218c3388ad913321c448708cc99c9e2bac1ba8abc99431714580499986ce00a47bf8a0513322be256cd0b121be375c419899f10ea1fdc56c47f98ff21f92244c091221210cc86e8ca108ea11c466484330bf61f6c3f185850b0e00ec01e8488994310cc88889e91941444632c85f5221f16142c3807e994332842fc80150022194c4c4801d0b563aba4f4c015002227a4266448989120d82409c813101e202c570481395ce204c5b1510d90ae1982884c4330122441488485fa82b302ac0ac510b9b0a2b944098b60a213020466451058b0a161c03e50f196462c442d68b32a1b72c842e08b48a19f2c842d78b309baf300c5b44cc9808e133c00c89e89633332458c4c2d8b5e2c721aac06300ca10d2048c3551bae43e400990cf185a436c0484c2d8d261aec8784091a19e0d546eb90f90026119484483d7105215fc68b85f50c720c441e1845f08aa10e42578c2d216e0244379871b2209441e579840515554416858802f220620cc872899f12964312881cb55156a2b3c54c8b5d15fa34ec178836b080a263a876c1ed055102463ff87f9012130b68678dd721120f5c414857f06aa345c2fa863921f2004c22f846508aa10e425786f3220643844cc8f7b0de612bc87090b10c7243cc419899f16f221d45ba87f6933342c44cc8c2d16d126661bd90ed21be25e44cc8c02a207433c1aa8dd721f2004c34c90f108ca42241eb88290afe345c2fa845f08aa006c25784c900ca074431c857f08721bcc388802d21f7166c06c90fb22032d9487fcb0f21fb16e459850fba16231248648c2d985a43b2624cb5116ce2d7c4198c491f25433e1aa8dd721f2433c00950f98322062464050cfa1b6375c04090cea1ef252c35650cf8afe005c8679088a1eb37ac6b450d5a1c242cc879883321aa267a879cb110b722cca86dc69d21d1375e1aa801b21b6375c34986bb21e2004c09d81910bf2345c2818202a1e30c4416690ef84e2073a876c37b0fed43265b48b55219243b2872ca8f169a2d3c5628f2519663402858d0b121c943b654c895915f9436e1aa90daa1d7283c4078ae4a1d30b441648746a1cf2a645b38ab5070a2a645ae8b67174a2b3a872d0d116d1438e5ff8833211f423c59150e1a1962d9a86fc947129a2ffc4c088330fee2d9a86dc01b008e080c34986bb00c6149486d90dd832206242fc50db802e004c61c813f059217ec3f181ce82b3056409f50d98e2a2dea86bcb2f0b662d1a64ccb3316ba326458844fb96d22d8432b8b5a86ab13ec2bf83550106005c76590cf827e05642cd4c5785e6315a371c7e5039e1fbc11944fb80361b8c27d82028dab1a0436a46e39bae1c5437150c188460e4c19746e381060d5400d80170406018c09f86e29baf006c0234ca18cb217e2371d0bf0bf10d5604283110dc63b2c2bf83e319421a4c35d87170e12073c3f28355046532863718ecb07ae20a42bf8311003610e425786f31bae1c6c38784c900ca14947b890c10bea18e465081d1038600b43f28ec90fd635cc86890cf216643564a589550d5a42ba6b9cb1115322d8c5b48b5516662d745678a7b09ae2f7c10680e706ee35cc4a34ca18afe17d432886391ee23b2c1eb882906223282867c99f106543364a58955218a42ba650c70f21661c6c21c86f30ffe0cbc6f490d11066267c4a58955215e43145878b3116c232845ad50c5a166428a857cb4f16522d3458384d7193d428e3568bdf155e077c5494dd78dc63b2c1eb8829087212bc37990c52146154c3288f711bae42bc3888b7f219542be3718ecb07ae20a485185531ee21bcc86286511bae434431c83110872433c22984891066267c43a90af03a243344f68ec721a736ac3fb4ad996be2d4456c8b64a1a3200c4058b60a15f15fc38e8699215d433e4148862a19b2d7c5a88b65165e2d1c4058f93189230f2851c6e30afe006c85185f4a1972d7c5a88b5916ca3c946248bdea1932ed46014e6f9cde2d7a863cb4f0f0e2d32862c01b2182428e27d84c88dc7006c3718715008d1b8e85f90a30f6a1b8a851d0bf003610cc85145b5966216d45a450c3a16220c2860c659214542fe3288b72a17b083432b4a25875e0cba017cb53144a29645ad8a97159a2acc178802ea1772da4598863f1691429e8538b28a1732d0c31f8b2aa16f1a645e950b59016195a859cd19169e1a045a650b1900620145b150af86221f942fd86e107c6073a856cb2f0c7e2d1a855c83318921aa2854c21b039d429e31f8b40a14b1fcc3f245c38b86429453485b7162d42962d585b114dd170e59385c316251b8e35d86930622006c10185250a5617e42ae83e305da1b8c0e750a38bea42862bf8046a13f14ac101509d826a05941f6421184220cfa84dc0670a06362a84cc3050e8e1d9c6b890259816409284bc18d030e0fba84ac2cd08e5424e0c380af01f9424637a8fbd17f61fda847c5af16653e7e2c28f9ea11b07dc1d38336a117082c3c5c78b0da941a600990689f970bac7e550898afe3b2c843cd170bf542161f8881e9a8f019c2118d46a1071c5c73e5081895e3f7283fc7e106652f5e0f58bd6a0fb))))) (q (q (q (ReplayFast.packedGroup 6 0x43e45f6914122a12fb66398c8104de0f5c3a387b98f720aa2232c4650322118c08584210d6643a48a0809117b640ec2ad80151f191196231810b17b61192420cc0b066910862318bed0afe2104414841f08420f5c68f8066908321045f6846321ba455408580910de643e48a086390afe10e45f8903b0bf61e142ad906b07c600547fa88030e9625a433b86951fde20dc4cf895518ba3fa2420c46321ba042c4209152a2ab118c08582d122a72fc481d510990063c0c63450f7966616f453d50dd97da15fc5f885f4a07b0dd43fb4bed88c6042c048843321ba3e2c2328bed2076156c884503b8e8a1d243ef83e30bf52fb61688b8f00f911962fa85f90fbe0f8c3a5446388c61194261809121f2042c35990e90d7613145f68d8900223e364b487151a5700448a74bed8afe43a421c8c810bea2fb408e813f0a1223f4030815b207620a43a389770f0a20243cc847108ea25bc0058a3318ae23b44ce8bba88cb042c23186b321d2024469581911b1200542324d2b8216118c35980911f3e11925f6c58717da0042266c18900f6161c2fb446597b61194101446388c6024408584cd21f215fc695801122563b2a695c0910216133487c857f17e217ec09f806300c23e1c8204a2f8ca627ba4f4c57f225617da231c10b05a228bc23144cd8866437423184cd221e17d46c4855b1f1a019481e44cd886627a400a85fb099a1f7c232c0652081118e1688da52079042e04884630d76042c69590f708ca130c844813d22a325a438a914f80fe25cc2dc8fe888cb118c38a8464a22732cc79244658122118c35d810b1a5643dc2329113228244e48888585098217ec1f183d7026a019c17482a8a2771d9489c85f488cb119487b913b08e534ae04282c90586441468b8f8b0bf601f41eb8135098234aa89dd11321ee117c89d51418022154c7c5513ba2822f6c8a18f8b8b0e3e2a788cf110039444e3b291390bea1614888c9731daf3b5c4c44465a276119487b87652272444400a9112847306dc11c512f96ce44bc3fb4cc586123312005c3030726002c1974e219e4a2b7c17983fb1c423e128a6c7250791452e5b08acd16b6340454b514985e623c28a3cb1f161a16b45975145866e05642fd4f7595be3dd4540410b88c61c540855143803a3c444b95141a17e0052085d13f021535ae7278d6aa27f21845bd4e0f8b5e2bfa5edc525093e080a234cabf17b62a22217c4230669042e87b84630d761acc048846906c611c404291051a2e042c41485fb02b6056409f8019061e1f941a691371c1e10bc1014db19b5a1fda085d0f708d211c4048910505860b2423186bb0216130c262807d0b36034c06884311a570aa4033410ba1ee11a423880851a2e024488283631026118c35d84390de6042c3f587f1069a17ec08e8159226e42ac4fd8d2b1b61438e7278aea8217118c38a913f0c7243dc2348471059a0b44042881308c61acc21c86f30216447437890ab1b6220cc4cf88750fee34ae38b8dac821711a489f90f708e20b0c16682d1010a0d8c40984630d761acc21c86f3060644743788d2b072e44dc1b0810b04a244f4672c639211e393c56a8aeb19ca2a1a695c6b321ee11c416882cd010a4474378836310261aec21c86f31a560d9c31c913d0fee438c4bc4d2b860634ac1b0513fa1ee11a423880851a2e024488285f4a27b2d9c5af8b0d165e2d6479284d7107f32cc64f446988c61acc04884690afe20f441f87ef016911a6231871508d244ee3298b72a22b2b5c87dc5bd14c543de0418d1721b927ee88590ab1b621fdc4bd897910ea23b45ff883108d622dc86a89bb13f628e41478ae4a1ab0bcc1f983ca9b632c7c5718b5f165e2d6455882f30ada1a046d88f24a1572c8c59985af16cd11ae57b8f2515e911a60488469107e16142c3910500f611aa41fc5f70bea062468b808508d511a623186b3012211a43f780b50b0a161c89c85f9091304fc0318202816b1f942fb85f5016a44e2231c09108721bcc244857f21f24454844813d07ae0f8441491390bea118c22a8459107e217c68dca1709461fe241fd0b10c7212bc8558b7a88c712242bf91150122422409e91390bea18e41eb882907c204d41f190f9087212bc3798463107e11cc7839095058601f424e84bf0946019c1548d1b1ca6074485886f30e3607fc7648d73216620cc87290f7133d346e0e886390de6435431c86f30e22346a86ad0b121a9346e0e890fb03fd20fe2bf85f508ca4444329883f002a1f9434f89ef0e1e346a231c639087212bc22f8463216244ec855c65120d20054855513b8afe2dec3f587e50946285a89ccd17093e01fa89bc303066544d62bf85f4916f22dc556513396a22d7c5b28b0d165e2d6480cc751203144c65868e6b14ed44be567836f156944b65998b110b722d9a893c57f224d44ae0ac859aa1573fd449e896d0cf61d448554c6589ae3192894c5cb1681449e2cd8159211144960ac8dfca2472bb42dc8ae8a2432c2c5a285cd14e9447e56e8af316aa2a3c5a08a7121eb43d45b5511d893a132a88dcb6122331e1c5ad5117875a0cc288ac489211206240ac8e668c4f2ffc419862710162c2c2d98b2ca1bf16fc5934d058fd63412244c0910912437c88a8433008e161425185fb07c21fe288ac43321ba445485f9108a22b10cc3b285f50b0a443c889c98912e6) (ReplayFast.packedGroup 6 0x416c51b80131fde40fc8348549174a25ca600cc9d09be1acc8e48d1f0e2e3002134c4df0d6647242bf8173098a347c38b86bb193a456443190c11c361d1c8d082690cc232028acc8611801386e3c2879d20b6004c81f90691fea1524519897310120bcc1c283fb000a386c4cf8830980315fc0b98c012342166c8cd8d2b802234ac4b4426984f23644134915898031e143ce905b1fda004c81f90690a9239ec4b48cdf0716300264ec4df239213148cb8b7a9027327466f8ae510262b6a8cbc65519021ed48cb51c989be1acc5ed8a12a38f035c74f41738a1205ca5d2c2f906f22e928e2c303072a0cba8e1c5090ca217d28dccb4318ba2c128afc7e30fb60d946d391b9007945768ae8d53a2be354a8e0c3cf07960ad413251bf825e019a6cfc8091b3d46f62028ad082230eec08851bb89ae40e2234cad7157e2bb421d8468a3731f8c3ed822506c909e6030813300fa09e28dbd06303c546d617c8aca97672ecc3fb51b3815200ea8d8c60b168546be1d38332a33746b428191a10e8e09a48cd51ad8e8a0b2c3a551ab95be288c56351a983ce073a8d3c13900f5464e0f9832e93d327a484491930b35469614d8334891b0ccc19a848d06a9468e5688441156d137e85084de9b3f0fec1e7477b8b36466428491a1233609a414c801120d23fbc81f8861126625cc46490c11ef625fc6cf877a974b111c5d251a18d3a31643a344dfa076137a8cfc69d04da1d2a26fc4df21ce1494023919da332166a8cbc12f0272465c033507986ca0d7483c803a89bf32c426f4c9d95fa2bb457890eb19392ed65da8e86a337019c13c80d100f946662fa91930bf532c65f8871d0f2e32c28cbce3700f540260ac83349983330480444dfa142137a8cacb2d168a45fc61e519383160562892cb310b7a29e226fd18516f6137c8928046906f32cc41b519194d616e453351258ca2345c32a91250bf52dd65ba8b8515353be657284471599272608d89c91df2045a8c7c5a7125946365aa8b6316d2375c5c88d0ca3172b945ad8b61159a1e1c5cd5189958a2b246ce8a26a30f2b7421f8af2a30b2fc426485310be9460e572843f15f545fe570843f15ed45ee0ef8ab2a2b3004409f44df8c32137a03bcae516ca2a5c5668afb06f210ec03b49e98bea27a40418d16a1bb1a7c0e6801303921e9c3e282d29fff194c5bd4d1f909e2dea685c43b15e5042e86e881f1a1a34a2048cfff1551002e68587150016342c8bf85850946024468f8d0520a216548ac8f8d00361c6c424918308e61054085884103fe346e1d583308217024468f90510016342c8bf8585094634148ac8f8d093e212430c918308e60ba400d80190216346c8bd51838e360b0c3fc884102154606328855ca2ff342c048853122a545f63f587e490830c1442051538e2a1322685d1530d76002c685849f012214c45bd861f00ce19b48bdc5850bfa0f8c1eb8c7ca2b3128c24f85850e9643a45c783e30bfa06448ac51799576172c561516b958a0dbc555516386163df28b0c26f0e95187630e8b72a1f3157400a50e78e2e1322842cb2d0c7e2d127c6c1911f1938f671e8b28a0d72b3c55a82f121cd342e048915122c1210618881fe907b1d2c3a385090f0a2eec834462996622acc5668d7714f111d6182884087a70f8c2fe410b87be0f4c154400b812241ac359800b21d2042c38a847489172b6c56985b315ad042e00d810b1b12064400a4475812211d42bf84e088eb02448b08619107a002c83586b321d21aec04884e10b2a188c2458475031a060c38b8029022627b2245c48b0e2e18a2409cd0b15ad18a621c88c915ca2b6c5718a8115ce2a745698a0f070a39dc4bc8bff187a2b5a245ccf5069a44da213c61909c1042e2c2810a88430de45d2410b8032142c085400ba0d61c54005436391922b9a005c83d20d6002c261801b0842064404886bb0a6245ac1b186290c3a1984042847104fe109c24582a886c7204c00c84390de61c5c1b190850cda458a1b1c19106c643e48bbc8610cc142162ff830322ce42128bac61f00cd45ce5218aec801741ac38a883d01224584311906b0c3210840c886bb0a6210e48b58661010a43e4238800b0e2e458a8b5c70920d520f641e8420a1b32c748b58b2281bf0cd4197839701bd108686c8585093e108404851698b5a2c32842d13d22d2037c1cb832f22de42148b8cb21161e16b4598516f93162ffc878916d9842393c8b5cf25163545a689b833506ce1fdc4bd8979131a2ffc8428b6116b63c945b4516782ce05a419a50f9810643e28b2c395226d458e88588c915c22b7c5718a8115ce2a745698787070a20c4600cc011ced4366048906b22c2186486c516189c20242860c3032181457e2e485af14d5457658f8b2f0b6229da8adc397226d45662ad8014a2af0fec1fa8a9e80ef2b945668b5b16ca01dc54b50dd95ba290c579506b8122347c30c90dd20d606448a98661010a2174238515588460cc2232d10b11922b8456e8ae50ea211928a9c0911a3e454630c8b7aa1f3021423a50dd907a41ae68f857f012241ac00c849f021541ae048903b8a6213227c6c0830312345c2fe4d1f81222fb629884ce88cb42cc40d89911316252c5ff8dd70d52431c418446396422cc42d78b6488430064085c5fd02ba062409f40918122042c23184210d661aec87484650986)) (q (ReplayFast.packedGroup 6 0x3fb2084c1c30e1202d48c28bf10d161bcc00687111f16089c2648065005a0c4408489c58ca22dea4c4c7510cb1089e257897312c624f44b689330cf6077c1c28c5b0d59042634c8109044e004a3fec26b039d070e2bf80470e2a070a125c24b05a5070e0e190a08cb345ec54b4433999610ca271caf508822b1a219cb0915d231c455d41c38e121aec2c3857f09c6070c2198989138a25a2219c0b50afe2f6c101852b00ca018c176800d001610cc4308436886710cc3f187df1a9a04243da91808ca7222c39744e390ae070e2bf8b72812709dc1f7400d816a002c1828093001a14c42ca90511816352423a400d801a1c3c049857f0b36034c3fe80b5001a194c0058bf1230a196450b800d095e02d4049841d0afe194c3fe8f7b0016166c8c2863917e219647b8871b2162034c18286f31802309c6b990dd039a070c1f384e307e243948909127152e2d6c85e8acca1cb2b14579844121c9437618287f88cb315fc345859b01a63dec18287e70cb21f9486e896912ea17344a250dd9ee243723fec85b0019194e18286b30d7613143f287fd1edd17c63c28cf089c3131423a400d812615fc7bd800d13d9094682e8066801b024c2bf859b01a63dec05a841d001613841288bf1230a1a2c00686510f8a17c2128c57f0b3613840698f7b17e21c7402291850d1619448a1830503d2004c138821905c20f9c195825089c3034c06d857f060a1bcc35d84c51ede302c033836707ce09bc135897312ee25b489d88050c72194c4b78cf10f0e1c244a1409389c2024a5fdc68117f5024e04980468be30c1434c8013044e09c416983ef0dba17c43f2512797be2e4464850ef96a22a3c57990c723b14326009822502113e865958a8915da2cb48098abe993343245b34433827619542fc433b963616bc59540938e2a1aec712809284d311044bf4109a1de004a049cb73016a0c140058433083a3e2c35d820300c63e8429587170d66284c04986510caa450c009827107de073c2f882252149024e85882ed1f163a4437985f50bf219d42b5813b01261ed48c08c990212449c8af912d23b62de48ee82690d0226044bc889112ae2ffc64b833b1e4932662b5915b225a476c64c8c2116f225ec4c0897912ae2ffc8ee8c971e4a0cec4b8914aa3bb2c242dc8b2aa3b72b2c57c8441227947661c58cf09f43213c5b94e91860a104c7488fa0a3af1e6484d512798422d7a219c3050a4a10cc60586bb07ce335423a813d0dde09bc13591389803300407b40b5816a449c86f91d69437021450d51d7a2a614c45f8919ca3a7474c409919508de1e1c85c519d8afe46728e8c7dd0ffa47441518330a3a723ec4cf89a51296255443c8f750c9e2f7c8e951d584560d728e9cac5088e43928e8c7dd0ffa0cca75fcebf166546c62bf91992112345c0418158a3232d345488af513722ab28c5c303073244dc3f281c31381449e02390df8e2a02d26f8cdf11602437c589505ba3622d6a81fcc9716bd405680a8a429cab283c40f4d53948631b466f4d27941e207c8ab8ae7153a3b745684c1b98363392687cad50b5e2b5a672c7f70716137a64cc7f709be354c1bc838b22b62ae205ac0b516f527ee1068d269277207c8ab8a9d19122b42213d157237a2a7205ac4270169223e0798e1c89bf2a242d78a86816b02d45bd448d95c22b4c56f89810f0e1a044ab8c5d15ad02d642b80b484d340f487140b59a3e137c37982690e121c5c24680b50afe223a47dd14b1966462a447d12d111e2b8c5af8b0d152a2d645658b2f09ae1e1c340844705f2343c1b5837715623dec53b488fa25a39947bd90d312f626044bc8875131a255c5ff8f752296223c5ab8ac7155a111c710488f89123c942238b788ef7039c6ee448995c22a4c5d28ac8816b2dec37982692216137c38487171a3e12343bd848917b602d4430910b0ef61224869898112ae3dd46d58ce51afa17e408e89fa89132b8c5af8a9516b22c7c5658b2f05f23404340856d1ca902d63798d1f04d2442c26f87090e2e12343bd905b10c2080c5ed910b0d761acc379835519ca02d42fc858709111dee5738b6316ba2a64567877b05f208343408c99111d193e5708b61168a2bdc5498d6914e9123682d8269224e1232228d03f16cd00de3c38681193e325c41780370572151c0be8883127623ec327845118ba2a140028aa097f71e1c5fd8c5c9ccb46447358e64a39f2b4c21f8ae8a397053c242448d96f6137c1018bdb1a3e1c2438b905b04d21aec379848d10c2472a8e6cae3152a44f40028ab09e23004478851cba1e22f6c88586f3207e36b43fb897917fe472c31c8cf122ff20cc804d00922fd472e2fc84890b0e17d2246c48d02b217e487888612395369e6d38e1d06b5472e885914599ca40fa804c7871c8d1236181848c816b45141b387f712f22ffc23786390bf202d480451c988460e9c19740b58fba0c1c05a519b99e20e04871515f8b0e457a057c0af0075416e68f82690106345c8cd905a9c8b3914573519b8afe1a2a81fcae3207e44f264cc9571931416e0418d17040614ac89f905aa2b31f6c345505b90c619542fc817f0ce940fe21f8af89c8f2b7c21f8af49803063c6004e1b88822b4264ed0ad16cd30060c385f88ef7391c59142699a3e137c35987090e2e47242628269193a30042bf81731c361dec3a34e1b8f3a) (q (ReplayFast.packedGroup 6 0x3dfc8ae424ba1a625ec4a48db5184219ec51389890d59073600d81ff00ce0aa4070c267138a0052023c7c50f6a04d431c800b095e1bcc12583f107b60f7407090c9039a302c25f89c5002a30841698961040a449c02341cd8de612bc1f890ef0f8a1ed400581cd1eba12fc4e28838839b43bc86490b10c72218c85181cd0ca200541acc21f05a503863e287b50b0a006c00c84c30e2e130405a89c51816005407082d304620d441ac8d9722b9092e00584af0de61b84125830507ce1ee45b38dd7129a26043fb908f06ce12fc197829900cd1ee618283e704ba1b8485990b1095e1bcc3dc8b6516be2d645a88bdf0ea21e1c4a38bc10e5d1ee618283e70dc212bc37987b9097e30844b08e4f16422c4c57f90191635258658385b916511ee6182806704ce0a6400a865110c6472438e424b8dc21f143da800b095e1bcc3dc89c5002a092c03384bf215620e6858863922ee44cc610883912c225d4417919b133e2acc4a58bde92eb22dc3c38b5b080a2bd24b0caab218e466a41cc8392336431c4a7d127223120e65558ab3224e2aba125c26704960aa23dcc71d0dc31aec26089c500ce00541338c7c89f7326427d865797060dd41bc8a8289f742c456c87f712f625e44c68bff1e6213ec57d8c69159913ee3fb897b1292462422085b915d9089e16986e10fc9073687790c921622dd43fb8ad919e225e4271878717fe070e57b8c69159104262c2868b02e646b400a400d8212070c32b810910a6003205ac6b30fc9011e85884fa801b089c05a800d038604240238e110bf604d48a9806510ba10da023c2270212070c05a800d001620a4023913b22120c4482e4047909242c4708868b0c720f0c25786f30e2a1c6c38780470f720c441f38271039a004c6828651005e166c05d883915222ab45a690c5158e077c4a782f106d6303241cc83915562ad45508aaf154a22dc8074839a16237a48668839133e35145494839a16643344cf882f218e1e1c0ef8b0b15922cb426b8be28f731c3c38d87151f161bcc34f896d12de250c4998d05217a25fa32bc5f50a4a454a113c2270212070c05a871517e21ee2113c00b016a210408488291092042438a80b517e23e2c49e871b12661c3c4a184af001a258c0ef8e87128e2ffc4bb807f00fa00ec01e81c3230a18e4345915300ca018c00589610fb21f841b2885d044d042605a86570386042441c90e70a4a1ee62fd83dd0f6a1d2232dc7e10be633e2084c65b0f7218e432b8109038602d4006800b095e1bcc420883921ce018c03285130a4a3e2c345882912e6258c01e803b00fa250c4b48977127a01fc65886790fee25ec4c08979129226344ab8bff17421aa43ae89610fb21f841b2897f12ea3ffc4b7497585e219e401c801f0062200c67e8a471de231a4444898710fa359c430897492c3475c84d90690f0a3e92420c3111a8520e6084871d0cb71c5c35d86b30f72195c0e180b5001a002c379865b1d4220e418882771a9a073a41ccfff0c7220e42f983e907d60c4c13a807b229e25a241ccf8b0d161d145fc897312c625bc4bb87851801196e35987b90cae070c05a800d00161bcc32d88390a4a17cc5ed80931c5e18e442085f186260c2c1ec897312de25dc6d58747100617c2420c8390be60fbc137883d9a26019a41cc5fb07ba1d2a32dc1c30d6605cc05a87990cb620f43a391a100fa3b9c41c8ce681270c44049483d8cb60c4c09e8f0522811ee60e185f50a4a439c41e800d0cae02d40e188b104de17dc09d85f50a12042400584af0de625841f38c5510821ee24b0c765173a105415189610d3a368c6c7801292c325cc4b1893d128624cc6d881df176920f638b80b50cae070c458826f0d661d1c35d87b90cae02d40e185f50a1217dc09d88b104de1acc3a38ff10d7600346a482810eca04243798b9d082a1ff44c3897312ee36c44bd8979131a2ffc4a1807d007200c400689630d661d1c3c286a10e3e1e644b7883d0886200c76e8bc7105e05f4290875f12c22224793801c8caf1b8c32b421984320b4a517ca910f0e2a4a32bc1c3016a195c708868b145e0c44005912107ce09c44e28012a24344848738065001a02d40e186571c2217ec09a9143a27e10da877cb5516c6449c5b446578cae070c8c250a39b6225ec4a490b321de428c32c86aca18b2d6c8628b4ca243195c084871ca1932d7c5b2912716a1195e32b86e390ae2dea32bc1090d661aec51787170dc602d40e183110fca003400586f30cae384434583110fe627148644657a1620c440d683c30bea44242758d17050209ac3fe853907ce081420a914321e6448432b915f965a16e458546578cae47728a1ca2114aa2d7c5b38af916b244f434084450886325c3c3807512a6232c44582630e6544866d687f7130221d44ab90f322422abc5298a1d16ae277c5968b6116162bdc26b828f105a1b62890cdad0fee26044ab8c9723b91b8e05a81c306221f9441c83110bea442468b826b010a1b8a884c5f50bee149409a8066a1432b242208af6945f04240e180b5001a002c379913b0c7238447c5897312c6250c4b68cb1145e25bc3c3880b19e128be5178972996300ec01e836706de0d6c4bf410982121c246584fed82760fba658c711196135260e180b51162107c4144c01900615261c28cf0844f18e48a08a3320d228dc7fa85492212) (ReplayFast.packedGroup 6 0x1b0c1b386910d2646cc0e6826b087244f43fb897917fe43642d78b3316562cb43c390c284d70c1466a8365027a44b476b91da816b037c2ff90b10f8e09ac4c8899f103e09f41f88267061602d421c84ce84cf09ac4c8827d2162207c4cf912d0d6625d4228843309c502d605a85ff05660f9c09e85ef02760a641338691095909ae43a861d1b622d6426b8b0c84cf0f9c1358267039a25b44a1807f12d224cc83c868109ae28dc35990388c3b255443a8db1083e2d9a2f6c2a307d5037e2ff87d90fba1b0c0fc89a905460f9c21c85ed16b62d845b28b6901be36c22f6c439216244f48b78db1103e09f44bc8bff099f114455a8c8915f911464ba8cfa883f2d6464f8b5e801b002c387800c805f161400a813b0bf900364a7802f17da0032017c70900170034298802f0016133a13fcaf9080a2ac2005c00b001a14c4017866c839b0734117400b805e003430e800a83b735f472241118052044206fc7871f39002e00590df093e09fc06f85850bfa00340ae802f0a62213c31b413f95122cac5968abf041a1b5206fc00b21be127c2c2827f001a00bc35d86f30e2e076c2fe815d0a6218dc2ff886108c611446878c1b21c502d63f185ed0565002e017827f001a14c400587150e2e02d45ed82031e3a006c24e87ef1eca1e94118815d0276005403387a705be35d205ac6bb005e09fc006853117b6080c00c8585093a17f40ae813b00ce02d409f841f0f861ed43708c7c816b1aec605830501be1fcc05a46b392a6255c4c689811b6244bc5588edd15f119c6543820d157909f65b18aaf1dba2bda09fc02f0d662f6c006853104fe080c2c285fd02ba019c8b087170d761bcc231813f04fa1e143e3867116b216bc58d46718ce2255c4c08db122d22c7a3e3cb2f19422c4a338c6711996383c5864671985a2d7a232c6d50db2135c585427da16200bc006853104fe16142fe815d0c6e019c09d849d0bfe002c379827d08ca005413382d3055208141f8881f1322255443a8db116b240fc5b344658aca460213ec7c705be43e209fc53110c218da017c27f0016253c01787e71e3900be4a7827f001a14c438a915300321c6c0148f8717e2186431190510b2a18942bf85ff001612bc37985fd13d242c40179001027e05fc089885d04fa474c6138465201224ea017c0290786341409d909310ba06ac08980e1005e35ca070c475060a0a64070402fa1ca3e8401790cd0ce2264431f8d0d168927a64a7871517e200342988f871425271633c8c5c92771ee41b18a0f127631b4409499996622c3c62e8b5a8f4b1e943e1855c93132c2c2e58b44906f1d44579422b8456070a370c26721f10ba61748f5d055119b638a84ce8bd30a6c3a544919eba0faa13fc66d1092003433687150a62133c30c862320a2165431291530036006438d80291f0e1c3c2f585e70c72002c25786f3143617a44c4827f092247448c58a0d10ba33740898836892312440ff88c905d20aa43dc83f10dc1262631c85ff078634141598305231a217433845e9801a19b438a85311f0e17a450941cd858e0732336c94f16e619b4006494fa2a2003241cceb91321011e188826b07dd00360068047093e16142fa44fba16613ea3e2c7eb1d311bc618287e489f7252c4aa86a9215d011e006849f09f6011c38a858500321f143784837a21609f48e98c2709211f160068585093e128c08484fb13d11ee64648ae4892309f48858491219a267c17146f1899e018c5b746e195c2449c56e44fb808e214c27d8df1001a127c2c284a3008e341442481090e1e1c6c38a84af0de621743708b691ae63dec88146e187861c3c38d87150c721bcc86e8671a1ca434401790cd133e20bc0e18975129d13ee42d804689232d845878b5b1662460c3c388371995113e5448b2b1a022afa1eecaeb15da16b45744351905e1e1c0e14047801a127c2c280470be9089e67290e2808f003424f85850032011c11385fb0d163cf441442279ffe089a1a4cd0b15b9089e005800d008e161424f84a3021217ec00c8d23044e018c4f484ce84fb2b9c5b490ef07ea2bf2113c4c30036006424f85850bf6348c030827d02ae1a2c79e86f30e121c5c4e28015044e442c8a290f085c745fc41742278e2e1c2417184910f6a0b4c1188351069202d2023c047108e089a1edc829097e38aa113c00d093e1614023868b044e12fc85f910c84571fdc4bc8bff101633c4419878709c5089e006849f0b0a17ec09a80471c5620a2023cfff008d073616082a881c3302c1f34047801a127c25181090b0a1a2c2fd8639001612bc37987b50f8a011c384871101c20fc41ed83dd039a302c20984bf10c63264328801505a608ac4cc84fb0981073624f85850bf61f143da8135039a01948a141cd893e16142fd83dd07b61a2c2518f5d10c61944113801481c3011c38887090f8a1ed409a8639094612742c2801b0032002c25786f3039a0c141f380e100ca12fc0fe827b058e1bc43f8832f1d2244b41b38999089e1306565844115f1113e89690b10fee25ec4bc894917fe092c0e18a270ea243fa125caf318d22b12070c0e100cd073685886390946161425781cd0a2612fc85591630496278c5108a5515622d945af8b51161a2c7c54a8acb03be0bc433d836b1f2631245f08947089e102c2068bff10fa353c417424b8052092c43086710776)))) (q (q (ReplayFast.packedGroup 6 0x2e467a88fd06a645548e748fd8d1e1d8c820850300ce1acc28588fb019e04cc1818cf511fa02e41a98331084a218a47dc07b11f523f6181850300ce142c6b788fb0266033c05c8353066216e42128aec91f7261c03e83931b4d1ee6820850b0f721fcc47d88fd174a24cc2c38ce291fb3054671894286b715fc1ad48fb9ec2338c4bf435b81b60d6a3f7c1330bed1ee647e858706124292267c0b50e2e0d8c2678b0d15c6232459785ad0cda2c7a267c0b5006e1d8c38b83630de6133a2f7c61901bd133e1e2848d099e1a3c2f7878513ba1d1a282c3fb05e60f22267c505099d17be338800520450f1656985b915ad00de8968037220108ae2bf86191ef500de01b80b522160d8c37985ef13c6288452a8b5916be2c3457187870d0244f45978ccb12a6255c4c6888b134220bc7938639215a0f145718a551442278c72a8d550bfe1d3c29087591b8a184c58f857f181e167c2fa80d304550f161fe83ff078a38a46e245ef86c617ba244ca93150a1e1c6658a8886c71ae400540378de602d438b85d3006e296c4f58b5d16ce2b9c1b18b6916c62a6455a82f307f619941c28bb30fee25ec4c688d512e230947c28e0b0b160fe42908e80806f442c2e9848914b22d6c5b28ae516c22a5c55987b911f61e1c1c28665067200dc3fb4489a39a12248114037930225e44ab8bff006d122624487f7070a123654285b91511122624483392216174c4bd898112f221d44c688d511da255c5ff848d119230947c286650a421fbc4a78a2d15261e1c01bccdf006d253e1fd82f3000a382c1c28f25177620cc6188bef07f2294c50e8e148913434c4bd898112f221d44c6895717fe3dd42448aaf155a2a6c6808a7c891312243f7ca910fde2d5a244c4890f0e38845cd800514fd24ee4a98ccb165d23062b68b2e8fdf001471047cd87da1cec7c585fb0fc616142bf83ed04ee444205ac7bf01691ede185906c898313045b347a7a0a2320231bc2f1154246ec53e462788c2117c00945f188720aca05ac6e3016917b65ff862721723c9484245e786263e522a4cc6f10610d6e828859e82f317fc27585f4822304f43b282b307d217f482886bb02d2149c31b410d918e3a2205ac00d0e2e02d434786b30dc2043483485f10d1e1acc370906902221a3c35986e120d204ec0bc809304d61b0a0bcc43908c241aa086c0b50d1e1b84359810d02f22c343e3865521ad09ae4d485ed03f505e608680b50d1e1b8438b800d0de609ac18286c303f207c411785490322063c0bc841b18160ca484d850306b61edc29b87f30bce1f922a4c68f0dc21acc2a4426b8d1e09ac2f8c65516f509ae35986e104d609dc2a4c0151a5509ae31c8bab0e8e1d2c3c285f304d6064476c80930be20fba135c63900263fd40088a3310061524499410d816a1a3c37086b30e2e0034379826b0f8e0434088c3050d8607e40f887a6821b1a3c35986e10f8e1b0c09d868f03a226a45d5874b0f9a140c0fd80670fde0c44049909d18e6425c23084570306044408647ef93521f340fd8067062205a41f647cd854607bc1f6831312e51f1e0088e7a84d702d4347800d04d61b0c0fc81f1060a1a3c37086b30f4a1e9e3d385850b0e01ea3d3c13b19ce22c42fe87f30a0611847b2426b816a1a3c37086b30e2e0034379826a8f4b004c00a8f1084d71a3c3618505099e26044ab89a917561d1c3a587850ce210e43d2826b02761f8c1f7467192f22ffc4c0895710622eec3e6899884d7140c4d487a5027619c42fb826b1e8a18da3d2c9a91fde004c0088fe903f624cc4b484d705461b641f3820d06163d9a370c79d1dc11b568748d508d77186c8ba46b38a121e6c3a24671827617b46b740b5a25a02d431c90b1001a1bcc2f78b59161a2d7c597878719de332a336c6190c3b15fc2cb45ef9ad614162bf826716fd133e26f87f71c9e0e1455140b5816a2dea232c62108e9114658485cb168510ce15990508783222446682dc84d732041f582698546414205ac0b50afe0034133c6190b2d08ae82486c303f207c437784ff12e502d605a8b6d016a2dc2113c505002907365468b451a022b0a05ac861016900de01b8f24821b2d6458f8a95161a2ac45658a7706d60bc410688c081bf069c5dc40b5816a1d9438b800d0de6037c0868305225a1bcc38b800d0456089c4bc8bff039a10e48b6422ba0921f94361858503e225ca0e6c6f30e2e089c4c08957001a0734115835d06ca0e5c07b8181177107360e691dd18421e1c792899f12aa325c09f85af0ce107360e687e50d8616140f88269130d073634886931eaa11044c3410da1621bcc1338439021a0c2c89681cd23b5099e8588266821b42c489691470de636c44c08957039a0434115c20523ba325c610410d86ba0d941e0810d177107366d8897917fe36b443a81cd1302255c8a5822b09c620b409f846518ee10cc01a8a5316162b2457b8aaf102a317206fc7650fb21f6c3ee86c30bea17dc09a80df03f207c403384ff130e25bc4b9801d128625a44b68bfb19c9037e85889a901be0f9c21c8267a27a36b43fb897910ea2ffc87881cd88d620c445b81cd1e4a294450c89db051e2d6a0e6ca53143a277c1478b6081bf0a8c21b40b590c2118c379800d0e2e186c30f806701be17fc0e687c7016a099c176830b0b0a12a43f241cd98160c140fc8f6f066a) (ReplayFast.packedGroup 6 0xa3c87087d70b4e2cba1abc3530afe18e401b835720a23e7c2fa91850a062e921abc71d0c720d4c272876905d200341ab45378c1a1d6c68444e582f22f821a9c01f228d0aa67de82b9106105e63b4893e81bf09bc2f381e712e5007e01b896121fe35ac00f90b10c7200dc38e817901be41441548267001614cc3c142a9a0a215fc31c91090b2d037e01b90b30c721c7406f800b13ba2fc43a7894d132634242ff913481bf1bcc3fb863901be4544133c10d0afe16645bd8c8117723a9c0d18158821b15fc133835681bf0a041b386390de60f0c15480df1286254c4ce83531a1a26444c9894b12be2f7c0868b09155a172c2e88381168629cc2f78af4821b1d443c38c97193e3c94523872f09ca06d451e810c86a7174c33391dd193e3c9452385470b4605f41a940df96162abc4c485d10702186453a80df15ed0aa620c81f3060a0cba0bcc57f216242cc31c86f312f625244c689dd02f21d3c68485ff05521e0c29485f4855325ec3a789490d560744154894310590aa6032897b0a6e11d406c89430ddd05e64bd894913ba1bcc0bc897b0de6250c4bd898d15c20aa41fec75d07fa3552154c6f3055114de140897b12860aa64bc8bff1302255c4bd898d14a628744ef8b5715c227a4523866d0a6e19043218c87175905e64bc8bff1302255c4bd898d0ba6250c5298a1d13be2d5c58589e9148e05e48288963155e3a8c45889df143a294c4bd898d0b120aa24b1ceed01b21bba0bcc97b12860b9c0bc882c928726344a4857f0b1218e43a888fd1ea21e1c3c68a511432409c584482d850225e45ff898112ae25ec4c68a53143a277c5ab8b0b155e27a4523882d116314dc3208643173920b655789df143a294c14085890ba60aa6332882d10c22bda0bcc06512f6222c4c6857f0c7210640f984750552036412e86ef0ea234340bc87308ddf2c2c2e88a748a6f2d0c5a289d3149625ba00fc7bf003e003431c85370afe41443d385f50a061bbc2cc47ef9d4621f2359c69d0d6622c40094537803e2dc400686390a6e1aec03389430b0e1fba4a1c6390d763e7c006853700ce3b5c3da869d0d6646840d08bb891631e748d044518d36142c2568cab1b15007e31c801f1ad62dec174c57f00ca18646078f9f232e44aa0f3c1e704da0aa210dc69b0a1626aa01ccad314862ba200fc7bf0c7200dc00f8b07007244a45f080650afe2fec30c91970eca470c5f6893c807300dc00f8b188063140c7b8401f8e3a35ac00f84510c722f8449f826f00ca00c434e81e7062238dc8d482e9043500c631c8be104de2fec4f785e7082a218a00fc57f0b1218e45fd86f30ba6199430c8c0f23861d94458813b050224fc5f689430062007c4b18969007225dc4308987070233ac416c8030cf22f1c1c08c890eb61fdc740898113da255c416817d08861b4c62e85471125300621c83ee97f71a6c28586b30dc200ba5bac305204a019a10dc785040a086c5ba909097db1a7437080128a6f159c29b493f88320b9c13781f305511f361828c0b0f9924861c4893e832f24840cb441f96b22d7c3c3880314aa278c2a0882f1966107a1e9c30b0afe0f4c0888bed0f361e743e3813b17f30acc3d34bed97c625cc34d907287a7118422f87c70a121e6c1e9874897c71a741888da282230c4c08849998886266226dc79109b61b4a2b0c46108be1f1a0cbcb930ac2065c335499b93362e44519471d806e1c725f0d05118e52ed613690ec974b0d6c0334b9d9ace2eb25c1c305181628325b7c6ef0b352db6045808d090510b6216882895b32904551c5af148928361f483e7026a283244fc80f1d610abe44f8bbb055e0ae411f4a378ece003429b4a338eba101c6aa49ad8d3626b2105c20b0f263ef2509c5210d51283613780668a6f1d9c281861b0a6d27b64c2887912f626342048fb7103d27a64c689490eb6414c28e8d0893cb10347d849dd8de612bc65e800a934f0a647ea49999f663c8225cc4b90eb61aa24bac27914e515a62a18ee88a83202c417899d111626344cf894b199a3e4c5ef8c910ad2147414881550a8237d4774496f92f626044bc8949131a255c5ff8f9317be34346488c9f148e3c94148851d02aa3a5a4b6c949131a33ca4a7c2f11259251600685969267077c7c948fd9116263468681790ad123ee1c5838d14b91ee656f878715c119c60698eec89bf301c34891b2899f257c4d040378dc600da1b1c0f100750d5e13c89ec86a72914505889284f315fc5c340cf8f4e41444d340b595420dbc55d4037816a0d8c01b868f0ec6033c5b382790d8607e40f890410a06019c1ad908e84f32da457387170ec61a3c1b18ab505e60fec3618b6715322ad41c286f303a22792067c0370ec61a3c05a8363099e1b0c0fc81f12082140c285806706b609e44b98587061204cc06787e501721fcc078915c84f30d8c26780370ec61a3c36181f9016a07c4820850300ce0d6c38b86f30f72343c26f81f10d1e07e43b190410a06142c181827906ce0e2c1c783530b0e1a3c3b190410a06019c0678133060633d405c835701e223f45334353930e351c4a242798d1e0c0c0fc876303e2410428180670a1643ac3fb897917fe23ec33888330f0a18e43a38f3b04f2441403e85f719ea033c0b480b906a60cc247dc3030d1e1d8c820850300ce142c3598439087e23ec09980cf0b0e)) (q (ReplayFast.packedGroup 6 0x82a070c06501c132962ca91b0899b06442664ca18d02422a5e6c805179932668378114992b0bcc7f1461d8c4a18720bec06102f9324e3f891d499070bcc6cf4c579012315a63ac7ed18e931f634c8ca498ef1a746c641db8786076a5c1c4771705250e34989428ad3145c2b44b85862e2e12639c7f51cc92e2e3f88b8a98df0c1c7474c65810a40da624c5171dd130b62ca8f72984b1a3472f4c21905643aa60dc49f1e7d198e1538662982b022c0468484981f1dac7254c0d8c7e053a603c09d23812fee21f8cdf1c1a43525f6caa5155223762db8a5e913b227446e8d76977307dc8e24bb78af232525d2c68f19e91b3e0f88f6a868f1b3c1a34b9d8f0e25c44ce8cfa846b07dc1d78f6b04b6095c1708234972b1de435e40c3887e030a5c1ca6906e6297a5bad1ad1e761d2a5b8c7eb1001030e1fa82f301852c6617c8373192529a61b4836d14c928de3eb828e81870dfc0618125824a0a3a509c2a300cd27761db880093ab2d045a58a8d15e22d148098ac2910f1bfc547415982b2214c00544b785da1572245c2cd04690a8614f82a10669056600587150e3600a425b884909162b7c5488b5d110e15fc0ac90b9119227bc56389c92356111c17c8a73133e0ddc4708c2e910f122c5848b1b0b5a2caa245c00b1092122c588888702b215ca443c00b109243c4245c48b161e221c0ac89d4910f002c42d8db9091712dc00588490e3600a438a89dd0afe0564509848b15ba429c464911f13de2722245c57f0e361c542458029119227bc4e48a37110e2a145748b05006e43d45334a37964e2a245768abf14d635a446e89fa910f221c52e85b71519221e26b86790b76221a4e4c0d907622722509c85d001528362e68a6a93df1fac40949dd801625d642d8df0910f29944438a60928b16b42dd8a6890270e6432f830323161f9478d869b236512de005871b0e2a1bcc859894510ba1efc42d800d10262b7c5488b4d16862d745ab8b0916b62bd43a883f519063e8c8938aad132e12dc43c8b1b1ad225d2409c00b10ba251438a90b30de6204c5728b69161e446c57d8cdf133e255462e8b3090271efc006800b10b621744a287150e3637c42bf85970bfe204c54c8b1115ce2d5469d8b4b15fa3cac55a82791c01204e885810b13162ffc8ca8787102527565a485b3166126b64c88d5482b315fc30c8c0f177205642cd498996661e1c5964977916e2ad24b7cb0b0f0e2c424b1d0c716a92516424800a92871e040f786c2927f07dc8b2493b95ee0dd456449078a3a284a478c62520a21db471382990e8d236e28489aa91872ef414d84348233060c0c6811891830e9c8aa48b18a062eda449c809229120b64168b58910f27ec5ca90388223161c088415982fe056241fc84f16fd14164048504905b27ec56547fd8b722c1a3e6c38513a91f1e0758ec2886717ac219433d8dae0cf444840a9815203da3c1d1571e291c762bf85f702b2167a005cd1f0015042634d850b02110d6e030835a8ddf16144d6403980722c3a371cb2716622b5c7418aec8d672bc45218ada8c3b035c73345efa3323bb22dfc9071e49168e75390888b330b1c0e282348a83255464b44e58a0638ba228c8c320a1107e1b78c8e87a709dc0e7435794c629945218a7886a70284064400b801644b2018c76700610ba618887fc8593136444342b986220fb2133c2c907d108ae8448eec84330054757417d9ae21e746d24179918a06d20a7c80b1a89037e46087d680171b8c00540b587e60e0423e4037960218fc582401f9496224a005c0370de6174c00f800b016a2d4420f8b64816b002c00f80370de6174c85890ff016a431c67790ae816b477485880df0b7202d2086c14f1f9d02d659689cb148a02d206fc9c3147a2c2c05ac787105e150441f400b80162dea00ec30d1fa1002e00e801f16b200dc5a8867902fa002c57180b5133e252c10c40b596d6236a00ec03712c205f405a80df021a267c4ce894b131a16e45bd857f0c3247747328b3115ae19e411589dd154a099c2cc8f850caa4664066874f0d66142c00e410d96f6037c00f80b50b722b5c5b5886115d9037e5bd800b82fa00dc2bf86190c3a002c5f88ec11ae102d60be801f161e02d45bd80df15422b4c4018b090cf228f44e1857f0b121bcc2e986650c32470c086899f133a252c4aa8875131a27a44ee87f71f0a30941fe8267070e1d3c74086550b32299c0a187a50d660334228807c821b20cc43091ce81bf200c584867901be267c419913f239d037e4a589dd021902d638e817d02f22dec58486790de6037c05a87f712f6252410cc9dd0cd902d65508381016a2ba418584531eba28320bcc57f02f2414410c8767128908668288b8316ea019c1f1835b0f9a002a0becd6b228d037e2b38a36803f00dc37985d3003e2d4458680df16be05f410c8b1e84e71dbc5c88ea284332d643c38b65161a250c49d417d96b22d7c3c38b5116ca1d4452a8a21096e16fc80590cb17be31942a3817d128e224c4a882b9192d037e00f8b65100600dc5a88b590cf218e438e83530afe0d5c55880df15c60bcc17490510f4e3e7c2fa811d0a061424033812f02661f1c4b9879d05c209cc10c86b308721d3c47842e98c721da41748c9c81bf2ac45b2880314aa28844f186390de62f843b482e707a62fec06f8acb082a0bc457c84c1170a) (q (ReplayFast.packedGroup 6 0x52482b503d957629842e68ac29c732bf455a8acf1f6a2da2646ce39191940e613384729a6f34dc8d18830a06f2aa45788ac30882323a813d19300cd11462c18450a04b07e40334d57837a156259ec4d309aa1dca590c34f0b2d18066ab8b3d16921804590501990ca100c43e4125880a0492809c7131d0540466fa850ea01f063c330500b8fc21f8c25646619a3e1982804c56f0ada2c92803c42320fa019a800c01901f91dbe4a48f9303b21dbc4c6867b1a1a32444838319081a24b4440857b1d013afe80090071d7d40063ec87dd1a92400475f50079afe40060148fff81b60ec4826811a9ffb025415f82c307cd3fee18283311ede036c15280669af72ad47158a7b11c2240c6bd4c6d88de31b46934f01880a110476e828f1e02265a5d4c37f08822ea47fbc8e1051d3e762208f9d20793fd613187309fe70dcc53b48af83f21afa0a2c16f028a22ba7f8c7570eb222021c7ca83071e29927f7c1f10d7d129625284ca9bbf377c0634fe78276367a7f1c7790f9537363468dcc98eb087463a4fd7875a094a7eac12903620f3a7e8c1c504593f1e09483ce9f7b1a644e04fb7853209ea79ec3031e793ec61118dbc9e7b03cc79e4e4187ea39027d5c68d1fad3e9668b8dd69f432f640fa806697030dd45c04f959e3a2c243808b4c8d0f0fcc3434ee79dce2b6a7c0d0590fed15462a885fc85a73e2c8ce4225844a0b4a6f1ca311bc628b21acc2e106b13dd68df87a686930d245554f738cc63fca5bbcb8516ee2ac22a8c551094a367a443c8050cf6221c7c58313027a097427583e90e620fc44af899319213dae18284329aef2d8433d8b5286932b141a48d769ecf1a5c34c807c9ecb38a45f04f619e764692713c1f91c4d3d5e3478b949eab2c9c4e28b409ea72edc4964f3f9e3a1bec37e868f0ec63aec5424f3d872e0d7a795c2e703e6096a790c69303de1afa78ec6f50df62c1a78ac2e704b60a943e54a9396ae2cb458591bb15253c465a98ab3194e2a5a782c1391b3d2e367768b8d00f53bb634b869900f53ba66d68bb28d731ae40064eaf9d5e1baa773cac31a4a2bc268fc8491a3d2e5e34b8b9700293b8634684c31b563b843f247b18fda1a5c3d84ee1862600f276bcb5f16a21d445b24eb98e021c0c5424eb1860a11d420c829907d93abe34b84ca9d430c4485b4e9b83563dfa74cc30d216d36d61be8a5c819f15fc0674d5b880a36d20eec40503ba0bc41b48d5a92d317fc68641ab8356057c0b1859a88a303342ce42798afe3dec06c83b108a20ec413c800d100122765728afb16922b3453c8ab3113a2cc235acbf10d6a1d2210cc9690b66086235acbf10d6a1d32748d19115bd3a3e35a800c9d130c245e947ab8f563d5a70ac4cb1c293a0e11183a308f231fa73dc7ab0e991ec63d884dd0dcd39962398d449cbf020403d83131a8939565e8801299a3200c668882e9c9f1d3c7124e4b95f611045664e378aae156c3734d459a8a0fba162c2c505821ba26bbcb29158a35dc5384e2b96662ad45678d7714f538a613787690e8d35e60318d789c4315542a88210898f385461c84c70dd1133e405872d099e33ea01ec03d007e1bb25cbc4dd172d38761828bd2844f02140418585044e17d270dcaab05e22b1270ac6ed1fe21b9a6fac5550aa21b9a677cb8319dd365e6cb8df492df25bc5844df59c3a37d26cbc3a31b2d3136340872e8bcf099c2f3831100f9221e1898c4c90f721ec58388871699383e401883318da35526cec7dd0fb209d469f48379b3a428422088369c1b200c7e34e0b81ce2992700c01b1bf11db6347826f0eda1d2a6fac30b0fd60e8c6548c3906bd37a6022825a9baf2e5435e852900cd152640185489b7305c423f4db585e20da46ba402f8102020c0174d7f876e35fa50ec9df143a294c5d6425993ae28545278bac843f0b8410f82589b6732d42374dab8d263f9a133c26707d907365a18a8d0dfe07326d3c2e104b136961888e9a86a30d442718832820310140804da38682377470d42358e3208d26cfc5fd200e17da6cbc30b08be3fea6c7d113193d36361b4837114f9323e1b48c8e9b0b2bd45418af7041a42d26bec2a7086d32de65b88309aeb356c40f4d738a12443c2fd4d6f85fa21b2018c3050d3a09dc6b790990f36004c09d83ed0062302a41ac82f100620d26b7c79d04ea426241acafb106a2b320fec9a703fa0a8c2f34d698d1e0c140f883d29aa301840fc8bd89a931c641d78e7c9a8f1b0c00686be9a8b0acc13d4d438fd60c2c1ae483596d242ec41a45d78e2a175a40ac2f106d2205451b4ca98fd60c2c654402f8a1600ba69ec50b0e9934ae3f5830b06be3fdc1b24d2386be0d941d1822e9a2720cc41784390f0a2f8a51bc80305e211041b48a369a171a6c7d54d0190a62d6a67cc809101e2da25d2c80f05f236ca2ebc68f0bad27be5d289ee99eb3ff45354815902a3b7a679c99d16d525a60088015002625a2677c37f14c133964ba914690ff1e3c43f4ce3901a3e02655c66500b531f60c88caa938b1bdc4e242118fe231f2075c34101d603a41084cdd901a40424ccc8031331205601a8814997b02347a94cb19ea234f231bc7d30c6d042e6c2810a800b20ac0024bfb901e2fea00fca11003d0f0604683c09957020483b4bc38e762f0a523c6f5148d09ce402827291e31a3c478420b8df2) (ReplayFast.packedGroup 6 0x1d34294850c9dcf14c42ce4ec588be3c2a75fc0d702d2166a08bc3b101b2045a238c083010a11c2745c3ed07ce06242394e898c7a333a73fc62512e939f6670859b1cc60346068807a8ecb3e7c3b2807a9c8b1fac18183991e3602040c6822f0f8930462c28c10857309dc15c4e1d8f2611244184e138c06384c6a54de996ca2d9c57c8d5315c53536639913099c3411c7af4bfd830219d24f0c6bf0d7a07e426280669183036c317859a8f573d444eb442388ae0f9a193c45700210b962c3858500f500f601e82e50a6614d421183a7064e08740f4871117f9108e06985830b3d0c9e03d803d05ca14cc29a85810b2d0b961d38da10846409a01ec3a70fc21f7418383090e2200f417288591182130c2998ec5200e036419387aa91831c443f183a705d6230429a859f01b20c9c6f448c190b21c441728ce11d8a0e9c803806701b212b60228f2a85cb230419383070fba036c06c80d30d2a0e9c01e87ab095a0b923d5c53305cb019c02282e4895b1f7434a87ab0fc614a44f084ad0dca011412b48c18d2a1c4470e88c10fba1eac7b48d4c91830e9c19888c10cc614cc2cf4e1d8fb61f8c2c18581235e07a401e4d4d91821e5c4f0412f825e17ea589c7f104461c441fb4a9d8f461e84008494595362a74660880f1a9a22421fbc69507ed171e5358b010b8e2c4a2d8c9450b6137ae5b28cd116cd36ee06d80669ac325e45ff897b121a3e426a6cbff1742288c2d38ddc9a0f006406e4cc59cfe299259bc1bd04592a2e7bd859d0a6205a431a49f783b2000c007831d02a236ea2f7cd1f15f900d682885ee806700cc01a8fcd13ed0af641782bd106501fe5778a8b13722cda03ec08508e501ee03f807d00f60042253c559094e1bb22d8ca670b622bfa60ec63d16d52ea638189328db318443ab8d088a8f314c3c885470db12c862f1851b103529b61c0828e942f1dc441441d58e2207524b9c8311bd63bf23d2c2f117510866220836905e20492009c0d7034a044a008c013002a00447f487a512e6216c10c49ad8b722c824c3c3af1b6d25fe7448b48927b0edc622489f860639f2443c34f0b3513c627887890e5920de60e87f68bd3198c0b4869b0a62127c2f480668dc71604261859f0cc61b0a359cd1f14b519c631f8d1f159d11b6406882e88cb3e3c62e43738a6218d2085ceb71359007e42d801f021621245a5410b803e042c4248b328217007c6db83b10b6e212453d403f80c218d201ccdc914c9007e6db83af073220ac4ba8803113e216c2e1870f0fd2217400f8039007e2bc45a08ac31d7e262c5ff863b18d100fe38787e910ba170c44f8db707320ebc4ba801f00720ec442d803f02162f4434c801b060a20ac3f48e1d1b3215640e283730106132c37387851c8a0fc46684373838a0c142398d4d07de106c0a0403f8b0600fc34a8e1c807f35841b98a6514da298401f8a7486e70dcc2e68aba86e735841b985cd16050dce1b98c791b910dce4ce898d1a1a1734585410b8e1e1fa442e85c3113e36dc1cc83af12ea007c01c810b007a1604387885d0b86227c6db83af073225d400f8039021638720fec5b714e9042e34b8e8b20f611b449e8987007f1d447dc4039860a200c2bf8e1d216e1a5c01f8039133a263440f83f102163a2c686893c821707f4662403f8afe387434b8305216e25fc50b80d303fa119201cc57f1c3a1a5418290b71006205c01c8439088220dc8508af306e604447b5888680731a5c2bf8833106218e43c291851dce034c0fe84650ce1007e6db83af073225d440183b106ce227c42d85c30e1e1fa442e80390ba615fc00f86b3113e170c38787e910ba206c085874f1a0e1a543cb8f77007d1ace4158d491006262c4cb8bff10f230f4535882b1a92205c371401f96821acc56d8a6f1322007c4708f66807336dc1cc885d07620d9c44f885b1056352440188170c7611bc4ce89a5131a21e41ab80390b761b8a7b3caf1158629bc58c8ada9dcf1a647768f6700fe415244fc70f0fd2313c44f4c05964e2cc43018b24913f1c3c3f48c05113d2f4e3ef85850b0e00f410e8558942f15fc1828bd320f619c45f88f8a913f21244298db70762227c50b8e8994f216dc5984a178bfe25d444f8603142d358653885b71651285e44f8db707621c3c3f4885b1ac215fc2cd85971d12034c072803f142e44ec65240e58d2e0392744c57f060e42da6b0cb250b6e29b244fc70f20b90dce1828bd3216e1a5c4c340e5893a3b5201fc70f0fd2341c34a865f1d1200fa00fcac305f22bc41b9889f1d7e40546a989910a9623840728d61003d3afe359881b1a1a1d3c5a286950f2e3ce43748fd10e8d39161f683e703123c1a6a0cd4120122c4a6a4ce4503b6468a69dcd3b16d12486560844115dd170e42d906903e238943bb87630eea1d3c38786cf07620e641b3868d17b20c1c3f4885d10921ecc8588fab040a459c3468d490b86036c75f859b066a11d46cc83f108de267c4ce89a511c2263443c8ee71aaa2482834d06912e935068048d40a0d341a4346870f1aa23094261858120db27e4033506b95f61814575506990b61c3c34687e9007a27446f8492194f22a5c57d892115c941763f4885b10020ec482bca6f20a72c9c826c5bb160940ee81d859c991b0bc41f98c8ca09332548de8ef69ff30acc7fc83e8a07f200c684881f0a36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e2804c71104461baa7fbd0071fee216c40b900898732a7461c86ea9b3f25d42bf8d9ea02701147e547238e4617727fbd0130b663fda813c8c91cc5404e8098b40a0331d643a88258a0271d445a250099dae16e47fb5007965a1d445944ff796161d44583445b88b611740084ed196821194594418781b23ffc42d8ed0803300640c38016803302bc0c380189e131f6c2cb4dc38fb2370a629cc530f223c227f4c47906b93df6386800a9e930dbc1788ef09ab30bc41b7840d1ab220da782c71105d61f2c430809694db11045364ef981761682774c649088a20ca762c4051e19076e02281da967327840fc81f116713abe32f807a9d13127c2cb4e7d837a07ea65cc83b0fa632e244fc89f127e1b3c73cc69100f5398e56b885b1cc62b6a739c26912e9398e2d98ad2907320e45cc4e5f90ae347c2284a638a960ac444445c98b92298a726c0bb01711b667d986d910fa26646a788309c9717fc2d04e418f2638e25d6c9e9148e2eb269ac4451a6938e62218830842b22ec10a4e1d8b360c340664d6182821f923cac0230f2934ce4048e408f8f0da43e34cd7862e335a683c80b1ac120d6415883499f3034c83c4cef862e3ba201ac57f006932361b48c8c99b31fd400240e58036039259cc14116712e0e00d8b829987203c70e44f18d0213c2636c1371cbd2fd6172913a97130c1c5c44b978b0a2e5a5e9cd1f211d160e66c8256861f0c2c762430d8b02398a0a0c581061d034e186814080f7034c03d4131826201ea095c12b00f504de09b807a819b033403d40cb819601ea09ec13d00f502de05b807a815b02b403d430f8b0601ea055c0ab00f50506187807a816702cc03d4099813201ea00cc019028103e600c80f8802f005c0a040f7802e03da07ec01701f92e9e12b8ce6971b05840ab82b89537392c5b440f581ea2a6a058c0b101f12d2e06b8112967318bc73e4a05940a29945418377157127464e889f100f529a63228abf141f110457646299df218a2099c13300f5114667c8a0f15c90c26049906717a9095e188825683031f643f0836103923c6a08bc0d9076200a47ff8cd3022e060422880fd13920c242628ec714260cca228c1170762334c0c0845101f9298606c915a928b180c744454785e219e41b586f919850f0637c820d117a237c4a9899d047e3bc4105854707811f1e7fb8f48868b19e478f8ce3133e0bec17e88e112aa0d143e38c408ce30dc417886708f2b177c2ee8147092a2e9a038c06f00e21e52338c1df0b0d168e5fa831c8b0f0a3c202895c898f064426343b381b23b421a4cb431c9a2d2a169c05f0f0e0b4c42d8b4285a7017c3c382d316550c562db8a7285a7347c02f85b312dd09a61d7857f04f203647bd87dd222e09a4199427d93a6292c5088b2723722aa43b78952849b39cc3584201953a1baa0edc71307460802088ca6914c22a6c1bf8ab881eb2a7c2208ab481232b0c3388abe80bf25d4048805f0f461e8407a405f81221e144ba87130fd2017c1d183b3130e153c2bf88531e1e216c4bf87a1153a076c37681110ab1076e68f857f03b618e40c5827d049a17fc09c427d93162ffc41a8a7b166616dc5a5424d9036207c13e8d3b199a441a0edc21d03b603762bf85870bfa44e406e41db82760c5209cd0890b2d03d64c3854f002204e42bf8dfd0cda1864753908681231c4c5c689750e261fa402f83a307660d9c42989870a9e15fc68f8f0f0b4625fc07a87e10d2e3df409c847301222fc4264862105a502462cb859d0bfe02ec7538ff91a4e33044c8898b132e235c4708bff10f238e41a4919501221d4482441399efa1a643f088531a3e017c1d983a30a9e25fc4c3857f1e1e04e42c3863903222ce46a28ca50b2e17fc63681db15cd03d61b3857f0dd21b9c10e824d01ea020c2658111a23a341a07acd1f0afe004484a8e371bea137403d8d3302221d3c7a18cc1226a16742ff80bb1a4e41244c58ab501ea251455245a39bfa19b430c85a2971b02141108eaf20650c565e980830b0e3df418a8b8c840339e4214829f0401161e2c3801901063c1266bcb99080a33bc66b4f7d8d2e1a6403d4b89875e2e22787cd1f10a642c2166c2cd04653c061788eed86fa3c026dac7e30fbe404a52fceed14ca36d452f4eed9dda0e0c1bf8a829ddb2a7c1c48a7c8f5f18146e947ad8f5a1ebc0084bd7825a0fba5c1c69317ad29a65c18a69153d3aae59590b516592cfe2e68b268b8f2ccc2ba8b3e8b6316c42e34e518fb6166a05cc0b900f52ce67558eec81eb3944555403b81ea00ea4dacac915ee2d1463c8b3892370ebc198456995362b144da8a7e8a87150c13188cb123601d432485689b37366c4308dac88031e14706400f801e100480c83249bcb1a547be4d7b954a18fc68f8ab499b706443304c7f853e0252457c68d19b51e06183830900f5179e3c088ae86271a3c3b18de48397179c13381cb04af0c4c03d41db90ba2bf40ed8987156a216c1f982570a9f0edc6db4257969635ec57e40f184461c4463f8d2f031a11e48328f0f0d321bac078854f008a3c5410082569f9b0e8483a4f9180361a642ac49358e361fac49a4f8f8d1e36946738df90626130c03d4f8b9dc237e2700cedb0dda156488e8e009ed71e6c3ce80109ed3060c0c0836480fb020c03e4f67860a0fb27afc7df0e8e15543a54f0b8e8e) (ReplayFast.packedGroup 6 0xa1428249e3836624b2344c481131a20241fd8f85103e18243448ff0937326341fd8809103e17fc70c46898a421204476880907f60bcc3448a5112591a2640486890eb226e23b9ca2113c61dca4b8c97116b12a8e38b82eb0736096a4dec0bb137926e64768dff0e4e26e2528c5d90af606c464149bd8ad6166a4dcc123079d06ce14990630365131e71b84c680e709740e28ce9079100ce855885b006601cc359c85d15e101ce4ba8033090223b44c6880907f6205c1798d671f0a207c3a785210bfe1acc35089b903a200941498d1d0626221445a805b046e21740f28a51036201cc84449b9931a20241fd881f0bfe0f0c4f989750066235417983230176399c4dc46b380661acc42e8af28d6726341fd83c313e600cc35989b990ba2bba359c98d1f0a3fdc40483fb103e17fc4ba88d505e615fc738898d1f0a1d3c40483fb103e17fc08489750afe3a8c38f85211ace0f0c4f98033090223b4179802503b21a944428871119622a48e0811d0bee18e435989b90fd63a9404c812900de112c13285048d67111c5d28505014e1aca4dcc85d15711ace142807f80de04a2019c975087e23b44c68bc70d661a847fb803305e615fc6998c57023a3b742ff85fb0d4226f2019c98d1dba2f1c3a788ed087e141412e86b30d423fdc4dc85ff18ae11dc03f80330fb21f6c3a3874b0f36306c2cb407f8d42235440482f3062e0f0c03f90cd1d2100ce42d871b131a3b7441588170c7630146238b6b133e2384359898d1dba23b421f8c5702962f1c290850505e63a5424088d510120fec400836717de2f947a6803310fa06c47a949b98d2a2eba49cc85b16691ace863898d178e0bcc476843f1d2a3b74290848118ae052c46a86b317de22144b2875f17ca141439388b50362079411b8059127218564c68edd11da10fc62b814b178e148440482f300b624b433285d90c291ace1b3837d0d66400c54787eb1a051ace4c68edd178e1d3c863836906ce17fc17988d507f60f0c38d885b16e22af45628ac310022df43ed90cb1581120635990d314762a8c52090c914aa023404588d5131a20241fd8bc7087e1d3c24088ff17fe26e45168c3d0176323449a8a34987b291461e8f1f149637f452449b9887e01b40358069009a022c024804b07f626e41be8a4f17ca07441898e25143a16fc70250d3a192434642e8a549bab375452550cd8cf2176449650cb8b36329605d832303a2351c362868f1949386646a8e18a19328f42dc8a4495471624551897514a9431e2c4897483671a940d94e4b9c963222862c609106d33ae675881a895b1c6c13484aca1870e8c44f8974a17f0e8479950bd8e0e2c4285bc3f5106d42b609e83eca157347c2b950a58ae62d9a5fac2e517ea38442fd50a38e22002a7c4c68f1f12351a448c68b0cc217d217fc67f05fe2242850c59b0b3a17a4264412f85ca05a40b2812f0a1602e2447c7f11926223c1af50998c3204ec32a8c80a12b03342ce509380361a7483c4c9f8eae327a848c0d322f93e260f581f500ce04cc3d344e585ca04f42fd84e512e528662208f1e924320bc49088308417082c3c984431f1112e63ad8a19097129a63028645202924865348920a11f095c3f2508b83de019a1edc5810b36165c06b877107b515ce588885b0ae50cc606c8330a10f03342cd50778fd6341418589f1028209dc83c8f5f20ed42160c48016a0f70c144e88277177a0ae283cc7470e96155428650779af241d61f3846120e7117c008506f90560ce45568aa5154e03d453e8f1f196a20ea834c0cb01710db65938ac3166a2aa41b68a6e9bf31b040de8df8a0cb0ed44004fff888a0654838436d8aea0db41788f8294a32bbc3018afa87670ec47ff83b294332e4468444cd8fd60c2c68584cc8cb72bd450c8a5113b62b1c2718670899b15fc3f58d051d4a1d9409e830f0bf63b2c00884cd0cb5372e3858dca975f1e5c3a3497392e6099c2fb85fb0aa600424b9c13b175d0b5e1be82d708861e3c4b94e5b9dd222246a78e5a9cf33a9c7fc4c298b7a2992198c63303f230a42ce833109861e02319c3330c660cda2f7c63f0bdd301e0648003180d250e4ba87e90afe1f92371cdf90d821af40de87b314ad18ce3f086e30f0110ae318842b0c651dfe3498e788c6718cc318877f03f2250c19a87e10f02417626186c2928718c40fc86330efe165436189431cf10d1637c820d04160d1214ec29d07d53b4630488809c4344744ad4df39be63802709c713187d021e34a830b1a0a3ce40a08f7104ee38843138011212e021a394c6030aea384c3949004960f42cc5a68963160e3b445aa49d99cea2b0a232c489158a03fc7878ff7157611941da83b707622ae453f89d920ab1c1441c446589122aec5628ac90cf636dc56386f71092216c5678ac3157e1e1c23244899e1e3fdc3f583a510ba36dc400884910b642cc379871b0052061c824905509122bd457b8af115fa1e1c2328aeca0ab1fac1d288010de625dc5548aad156a119455244898fd60e9440086f31e1e3fdc5cc899112aa12248578b5489133c3c5cc899112aa1fac1d288010de620e45488489153141265838a8515d220e455042bb8dae0aec3694db9888a36e278bc3971d8d3a5e78b881e8a8f0bc40ef83c1125a15ac2a34c9f8eb2053c7928e97193d35963048d648027063c0095033827a)) (q (ReplayFast.packedGroup 6 0x26a45d7444990a62954381884710b2296c51d83f987160f3c046808901161fdc4c0898510ee21e41228483040a11041fb87f114690f3e864870f14a90e462e285b9069e29021c3c07f070a38ea1b9c07b0b350d4e2b9912c864741445e9428988ae3fb2134c26f07d9079e0f386090c0e22120f3c81f103610243ad88848377251c4c586ab103a07441f88a2483670edc06c8ec71ef609a42ce8ebf06e506c642e885304d2187406684311ae2019c17381e6820b142c12b40bd902e1fa43468ee11b96175c360874f2162074466b40a798961de48e3407f9a3e0014019912c80e712bc2d04005931a2024002823700e627940534005817a263440483fb000a207c46a8317195636b402d807f020901ce05e898d10120fec0198005103e3e143a7807311da235417983c3046e029c307814b07f218241e58c8307022bbc0d88aeb13fe2bc48518aed05120c8c8c340a7931a00147c2880907f6207c29080730526009424088ed05e621c40d988a9125a0d4c225843f13fe06ec05380031fa90d4e4c6880907f6207c03988ed0a0a315c0d885d9014d02f64c68033000a3e1440483fb103e14840398293004a120447682f314422be421f850518ae06c40a5888510e221f44b28937017a24b42ec8e09014e08dc30a40bd85261a94393875e800b00cc1428a2100e6009424088ed131a20241fd8f85103e0a4c2908387000a14140d880bd046e077c7a7872700e600944c68f8510120fec40f85210526120443e8d1f05e60c5c344892d1192382456040bd931a3e1440483fb103e14840398293004a1204440803314420bcc0d989e3014e24b2002c073004a26347c2880907f6207c2908293090202f4142838710e223a444d803301fe11dc46a82f3088e00140d98391063e24b42c58352870f00cc3078861168d0a164308b7e814f01cc4c68f85052620241fd881f0a4212040128885119622044598871115223b417981e519224704053812900de05d41424323994a37f2144c293004a23b44c6880919221a948e0892d119615e42bb8008820b0fe440482f3090201cc012898d07f6207c7c28521036624b42b582930cca235418f858b1d0206ec4dc8a0680ff01cc4c68f85052620241fd881f0a42009424088ed11aa0bcc3e68cd9070a315c18f83f91e9e04142c5807e837701cc4c68f85052620241fd881f0a42009424089e31da102f60198d4c8143050474f407f8bb23a02039c8d505e60fec19180231a221204476898d10123e1440f852102a601fc35080a100e621c47a788a9113602f41c3892d0e4e0f241e78175013a2dc409440bd8902263440483fb103e3e1429088d505e60c8c011807f0d42054c0398f4f0142347c01988ed16ce06ec565892d088e02f20ddc2f300660284240898d10120fec40f8f850a422354191802300fe1a840a980731e9e25c43638d1106ce0a2457c81bb14ee0e0c54a8e2d20250a2668f803316ce2884240898d10120fec40f8f850a4223541798323004601fc350815300e63d3c43e80a11a2223b421f837d0a0a315c5ce8a9504c202745ac8e2d0e2e21943f8868d092615620ddc0ff0672347c0198b67131a20241fd881f1f0a148446a82f30646008c0a9848100e621ac473807f0d423d3c0508d11072204164c68f85006623b440482f3125a001405ec7270a0901ce46a82f307f60c8c4c68809103e163c46a82f307f60c8c40488ed131a3e1414483cf013a047474a8175014201fc40f81530e9e02ec6888367102e0c5c1e180bd070a322c1b78387125a366c0648677112a228c09485d313e601cc5618861157101ce0398aeb10c21802039c71700e61afc35e81eb0986034c05c836314de218453240bd91aa0bcc1fd8323101223b44c68f8505120f3c04e8e95103e054c6888d1f00662d9c58f8447087e02f4064889711ce00141c840bd931a3e143a7807f00661d645af868f05e623b474a8d1f16ce10fc57c84471596112446a83fb0646202414483cf013a04740ba80a1017634441b3848101fe0e0c0228a9515461c5c589807303d61af410f8b59098624b4342868301a61dcc05c853900760042050c8d505e60fec191898d1012207c0a985ff1f0a02ec6888033090223b42c580a1017a0a2474a83cf02ea176409488a7113203241c38e69167502f6050858b0ad6054c2ff85210176008c438889b01920e1c2cd8b1e80ff235417983fb06462634404881f02a6008c688807f0b16028405e8105019102f64c6880907f6207c7c285211a3e120447682f3112a226c45188711d460a2474a8b55079e112c2ec812880ff235417983fb06462634404881f02a63e1429080231a2200cc240892d00fe0e1c05e8a2116a23b4c3f7407f90120bcc496898d1f0a3fdc38f88d507f60c8c40f81530a42008c6888d1f00661204476831700fe2d4450a8b551e9e0e148b582891d2a366c58983cf169a0274342868310de0024454889b119606ec5b8cf0d019101fe4c6880907f6207c0a98f850a42008c24088ed05e63a8c74e8871110a22a444d88cb180e4704302807e80e71f7c3ed87e3028207ac03990a8958319947404a518d1e351a03fc98d101227941fd881f1f0a23b4179858b017e24b4094817500fd06ee224844b03763f1a03fc50518ae01fc0dd49e3931a20241fd881f0c123e14290848111da0bcc52889e2850b) (q (ReplayFast.packedGroup 6 0x1fac3ed885d06a2267c4ce84fb131a12bc7ee881a89ef006c7a144e98fd612f642d89d8894f1f743ed8f8903ea07ac80785f300ce034405c448b8e2a312c4f044818dfe3172224c0490722272c5528a8915da2cc47808abe885701241c88aa1161e270c5428ae91e022aea212c04907222aac5628e1b13ae2bcc5478eed16a5107675c8e03151d0fe67b8852721250e9e8238dbb0b350a1e8da8ae2814b1d342a98f0a814701241c888ed05f22e6c51184471bba3b8c778854b01da01d405280a3119624b469c83d1050e3972095c0d1025605aa175c43919f5043e0fb83a705d61c5c367825b04a60fe484691c5091601140878c1e87f30e9c38b81f705d6096c367842517b21a4483f80cb00890f3e5de827711850e4650583cf072228821e7c85b142216cc50143918b72280a1bcc2fb1add0cce24a890f123212f43a884f6854b0b9409980b884b335ec554424584ee09bc09b812d0a02019a120c081010641d4745423d9cc6022c4cf899d11c200cc314408b9736024441740498092291404585b71495022e864885b14a901268648a550092216c5254049948a28ac2408a45219229540248a5b1096292c2d98a3c8093432452a8049145a0edc11e871b10ba216c4008a3b0fb61f743f581b3146a28c411e8a59080a200c0458369088209046e38e96848308f452c840506d2305461b8fb4847b432415241ff8fbe129a0e0c5ff1485069e3bf859e830f04c403341078fb63a7c06b8ce0811f0d7485f8364811b088c7e5406980d601a2044c80b106501b638b889e80d73f7c0f4814080d303647ef81f31d3d0136185904e80971bf43fb40498b86141430e823708ee023c518804906ce0e245158a3d0052061c0e04049811e28c40d38237009230545b683f107ea10e451c804b146a11044248a5a80970c1464d87c5037a08bc04282c720e901260478a3100d201ac025806d009201340d38e05011a022448188ff117e2ffc08386f30df2293c4248a5b03fe3efc0e88a35041a08f20ffc06900d6012c0368049009a069c7028313143a3efc6388a34820f22fc4508a3100d201ac025806d009201340d38e05011a02240458e43048a0744102820d146a0c0c1cc8be90666038c05d81071456036451e81c1948216b4522408f80d201ac025806d009201340d38e05046e0c5c1be8405182a240c45f808f04b21be46f1408f811e294c202837d182a240c45f806900d6012c0368049009a069c702831303a2390c37f8a3c811f10141be8c151206245445f806900d6012c0368049009a069c7028089011e2014224874f203228f437f8e4303a2347425784e909ae29120d3c06d00d601a402680490096069c50e839105de0de41208a3103fe28ec0e08a551e1e214c52c8405089230541e7890303a225720e0c241146207fc51d8379009601b4026806b009201a40d38a1d03820fe42bc8e2514b21d3c402840508390fe61208a3103fe28ec1bc839105de07441fc8a59080a293460a43f990ae37520e0c24114620e44025806d009a01ac0248069034e287411b81c083ff09045188391009601b4026806b009201a40d38a1d046e217452a83f9038309642c78a590af207040ff43f990ba29542158709048228c442e8a5506f20e443ee87e30fc208dc2f3877514b20e1c1fc8a3903a2458c12b80e512b5179e42e8a5506f238940e883f886f30e441bc8a5506ce36da1bcc38506f228c41818a3487230e442e1d0c914a90e460d3804b009a01a4035806d00920e4450e885314b240644298a59034e3c3c42e801f147611245184391a192295442d90c914aa1a0c1c881d11092170c518868d0bce1852341c5c314620df430ec85d14751856525884914b6069c78787e90d1a0234044823d040a295c3c285c31462214c52c885d1476101460a890111fe26345ff8d631db9179e5258a5b10a6296445e898d128621745248a3b0b17180c76e44818b5629021c8c04b00da0134035804900d2069c50e82411462120452a858b14b2163c1c88a4e8b1f0e140ef8703175230ec72143919c4a120452a8a3d0ba228ac2e285cb072229040538a4a8b170904518848114aa15e61c2804b00da0134035804900d232bc12c81df0e060fe2240c4810a0b214c52c448184821c3c0d38f0f1462012c036804d00d601240348a1d079e112451d885b149629143f490650b6e28aa224c40506fa107678c8c14879f01b40358069009a01243a790190d1a1c2c35f42a590a62952120d0c914aa214c22441a7883a296411b8241054a007c52a8dd514aa28f401485c50ba2290451583a9034e334a152ca3b054a29541c583cf149e1d8c71281d107f210ae3838a3c87f310ac3fb43cf811a28ec1528a550716022438183cf12b2260443b8245040a0fdc1fc87ed14b5112600f8a58854b107452c801f04830a941208e23149d090651882370d4209043f48a550e060e142248bf31bc5090620e8a59079e0fdc10282410a0a28ec20284808a0b0f3c1fb8205048221dc4c0844921a1120643b890506fa3052224c3851c6909060ef808d011209043828a3c854b1a5411b89a9089200b41528bae889308dc4d4842d8d2a1d8c5d7442b97e6390a20ec449149e1a541e7876b10a62954240842d083a10ac56c442d981e179c3b586bd16ea14945ed86310859120611b83cf0892293c34a876b181e) (ReplayFast.packedGroup 6 0x1fa406389d3166a2d0c578857508821fac1a3862915511fae42d8e57018f217406388470b5716cc57440c7908e1f9c4298035208a13a42b98fe5133a263406383470b56180c6448dbe8b570d1c3f38853006a411427485730fb6273c5538c891b8e08621a3c81510a6216c3f587dd0fb606cc08b40c789d21f9c2b988471fca26744c6885b10a600d4822863b0c024054810881f1912101c20487fb10b61f9c429885d006a41144ce898d0c02207c1f88e631a8224344cf8925102a03fc31d87eb0fba177c2ee811d0a360fa4133847302da0d1c09388a7115222640f680c7004e30d21a3c85b006a214c3008d41133a211c3f3904509d21fa417e80e9125a16ac1a38b1a902b205442d88470af229ba40ac815108d21662db8b40908f216c59386cb10a62cc43f38035208a2174576885b180a18ec2b984e918d226744c68c89154a1f743ed89751d92036454546cb94d6173458043478aea1f9c01a885b0c7615cc1a38929133a1b2c2d443478aea1f9c01a8853208a216c31d84e90ae61f744c6890d103e177c1f8811d1dd60fa44cf843911c224ac1a3426d84da019a40ac85b0b6e41323fdc5ab16291fe614d82888fdf152c5804347868e16a23e6c951174232e2383c9311322267c2ef85dd14461c1a314c369051e23843144391853205ca1bcc9cb1662086455241e787220de2024c04903cd1dce02487728f8f01247a747c58722012453647a58092327a02ec391009201721a2c04906891e761c880491cb5151e1c885468f2b01241c88a6287830e441e0478387220124631477980920e445d64775872201243ca467180920e44338476f872201243e3458780920e442c346d98722012436c4543872201242a1476b809227da007c0490722003a3b0c39100922cf2393c39100923b3a10cc39100920862092c39100920492383c049207d1c0e02483910edd1bbe02483910f4905161c8804902891a960248ff081d70124075468987222eda342c0490ec11a0e0248391146d18a61c880491029030e1c880490185187602488f6832f0e4402481968c2b0e4402489988be701241c88c8482470e440248122851f01241c8828e8bdf0e4476945e7872201246a7411f80920e4408f45c38722012466e459980920e446fb458f872201246d7457b872215ea2b8c391197900ae1c88049005514160248ec289f70e442b844f78722012474944a780920e446e243ab80923a02076c391009203b2004c39100110a961c8886885370e4443642998722219214bc39100922e4a144c3910092223213ec04907222222129c391009221ca11ec3910092220a03ac391009201d20f6c04910e106ee024888480b3012402c41b1809222020d4c04910d505ce024887c826701241c8887e806b216c01a407995e217bc5764035806a04cc3bc80350fb239840b98133006a1f646a381f5005207bc0fc807912ea1fac3ee87db098616540d480b90ff606c46c180dd01f506c63f587db01de217474d41a992ea00d426181330fb2351c0fa81ef03f21f9c09e902682e704cc01a87d91a8e07bc03c89750fb63c2484484c30156166a099c079006a25d43ed90511e1242242628b6e80f300d44ba87dd0fb61f643b18a5100f2414408481731122140c03381a901b607c41528133201e1e9a0d4c975006a1f6c3b187d900f241440b988910a06042452884a700ce1f9c0fd902717c204d466d809280f300d43b18a510fce1f740fa81f9053207bc1518bab215a409a01ac7e912ea1f9c3f587dd0fb61f640dd80350f3606a403c8769036222448b0874b233e398c5ba859905360a5c0f680291192272419a8c2d0dde01ea0f6c71b0ff6094a0d8c1bb006a3dac3c288530fce15cc3f587e90fba1f6c3a081b102760a241f783ed087206441f885f70bfe38345ad8b3121762d4c5878835039f32cc4e241b1837600d43a08bf10a1601e4032879d0f0a214c4ba84e90fce15cc3f587db1cc6111c5cd899d131a165c2ce85ff039e232442e81b11a4e22720e7c7e912ea1fac3ee87d900f607b40e78233075e12b203cc1bb006a3dac3c288530fd225d427487e70ae61fac3ee905122b2140c5f887411ca2019c7ba835b01ae427431c8e6308a208f45118aa515422ab4282899e806b06ec4ba87db0fb201e413e9051075622442fa8745006a13dc6c443ab8fb206ec13e909b12ea1f6c5f889f884fb1f743ed87d90ed226ac3a38097052e1fe43e5407992ea1f743ed87d91eca38a403c909b026a25cc0b28e508377214c3f489750b1213a43f385730fba3c3c85981bb09f62d245a18b0516820d245a284d70dee27146c7827d12a611044b683ab15e106ee42987e909d21f9c2b987db16562cb45948b31131206ec31c88fd133a33ec42e8a0e83771fa45958b2916021bdc4298b31200e1f9c4c48b2d21663c3c27485730fd61f743ed8eab029e08344ce8bff1512263444588fd10ba06ec6488c4d14360fc4213825d1d1513ee4298dc100920e443f385730c7e1fa48598f0f12ea13a43f587dd0fb63fdc27d86f310f608dc42e8351133e26744a5898d0af239cc1db87831036355473185ff0c1e18341f891070b2e12bc5f886af112207440128291010a21f4745859904a60b9c13d81ad236e2edc4a745798b66152e2db8a668a0b25542dd89c514e113ee7fb87e70ae618fc3f48f0f12ea)))) (q (q (ReplayFast.packedGroup 6 0x25d42bf80bd1a0a031c03c8d1f0ae6200c018800b0202089c3ff87bf001a1c3c38a859d0302122405442279a3e031c03c8573100625d401880bd020215fc6828faf044e066e1b3839904b2101410a889d1a3e15cc401803711421a3445e85f10c7e066c5354227818e2002080c9750afe3414185889d0016347c2b980c70c721c6c1d188831b2e01140808f33195234bc1af81c908720f5c1f1813d0bda1fac113898b12d2429a080c57f0bfa1e9c2a68f14817b031c03c8d1f0ae6200c4ba80310afe024408090b90e1e007c12c82f10b06220c05e805e8b070964387857300f2031c10a85831dc215422c1c36905e210142208803214e3fdc33880231ded040668f857300f2024422080c7100625d4018889d0afe002c31c87871e4a267447e90a70e2a36ac0808869060a1bc407d86910efe40ca080c09100f2031c12c81011e0620041db8214806315fc005863917c23dac6d280650ed209bc10d87650b061d24018813d0bfe142412c82b31912004421c8991061e23840488c8f1ab6038c72648bd8afe347c0638639217223242df8e6308720c2c3f28dab11731a4409e8bf88be3347c2b980370afe08540638639164e2324731830b0fca36ac346869121721ae409e84d70f4e17c46c748a1a14e3fdc82a4101812201e4220899f11c2039c31f8d7b020229aa44fcb430c7e2caa10aca8d0c7e2a22004c009042922765a28b2d0c7f18fc8554347960a3d545a141058afe188c50b81351d8204141a34073817601ca1c2c38503be302471a48958fbe166a1b0c3a106c60d82448c1410b3522360dd88d0911310141928eb3063a02ec35687cf095e392a1e7c69d079d0f060ef82f106d60c744c788d50eba0f0243ec93910fa2c0a442c71b1105076e6da8e9903b5220e06389dc9103031c60b487f8d1a1c542c9909090fb16cc5924873a016095a438c08501021982089c2891172084a077c1a301de044a437c68d1aae1afa436c79502e521ae063830504ee3582434c3b10661219601483b2908f036431888270ef920560a0859e8ff709f448f403f80ca00fa3ecc3031e2d1df61d6907c8e330814692433181b21c64198477781b231ec1cb871998de0502371c085010238520e3c0850fca071c76d43b98772200236ec8dd1549039e5378b271586039c81b45cd8fc601aa2c9c7f1028208a40ff453b81b20eb40fb86328a2b1f6c2c981408273131409c41979b02145429d85cd0352065a35cc6b916091b0658086ff16551ae637f8b428d1731e465a8ede8b2708747c8429f80c23f8c14f8bd88aa31a3406386e28a534094860406d872a01b2287c14508fd10ce3ef859302810efe37e8a8482d7035c0b5429d8d3a1d2a13dc6910d26032a0eec7f11f6106161858433002104e63bb86c4823327ac4ed878713bd00d66058266805f05541d5400b8afe020409d90990232006c017800b060a35140c885fd09561f940638b7a801700bc08c801b027615fc00586230d1632045fa84ff04f638bc3be400b805e04e408c801b0016426409d80810afe347c1df803503ba18e40c88185031e31f46a287e105de14a44ce898d053a045685885ff025e25fc2878595022604541db80288a53347c2b980352162070c1a8883505a608b43878c1283bb04ec01783bf1a3e00d409c90990016046400d80830afe32042fe85510bfe345c2558d051ac20bbc2878d1f216204bc4c58bff1fee15cc2bf859d017614a4048807906f231ac0ee8aa88a53347c2b9803506a2017c3878ed48a1f15cc5b090bb156625fc54d8afb159a2d4c0448369133e167446b80bb064224f432c402f823215fc017850b0d361a2c828826f22c20a9c76c443388c235121dfd09916f50a765fa85968273426442e8b7a825f3fdc40d4119827604bc64086232132095c3d382b308ae347c431813b025e320431187a71a3e095c1598457023209bc120841907e24264230818d087217fc2bf80350ae6369405c80bb019a25fc401881f13162ffc419809100f20de46ad8c6b155104be08c82570afe06440c78433025e1a2a08cc57f04ae020c7f38191086604ec09c40dd96ca32445a8400b8276020c2bf80dd0016046412b829d05660fbc3ec90510f4e1a2c0c7812f0a1e31b429481bf1a8d04be09d83e90566140c049812f00cd046608c87631756042413790508233130c348801b01ba002c09d80811a8a0c1408c827b0f4d04665ca8f7d023109ee00d80810afe414413d868b0b3e3b6427f8e2f02ca3d7421b40dd827602042bf80351b56037482887a70d160644135859f053a13fc285806704f6059476c429d9b562e9c636426b8afe130c5d3908881bb00d409d857f01ba130c12b8ba71f1a0aca06ec57f006a36ac09d80dd05661f841828b950e32046613586c3054e0a7206ec57f03221c54360400b8afe002c2ce813b03221e9c0c6857f0d723e34261876304ae3c8405c400b8276118422b819119021e9c1df857f0b2a1b0400580dd1efa00a41dd811881bb15fc09d87a719021654360862519763f2406e8ba70dba23c2360c083172a3d5c3488fe6877f188475881f91ede0efc2ca877f1efa1b023f5c6910d2642b23f4c2e5027a17ea018c031181609bc09e8f668fcf1d643ab817289d3347c64e43478afe25ca063c853018e216c5a48dc1108d031e423885d10b600d427487e70ae6) (ReplayFast.packedGroup 6 0xdf42ff8e3502b225ec5ad894900e62c6c2e08857168501ce41483f11d660c9403986ac82b30df471a897b11aa25240ef85ff13b610143ae831d1d660c9417a82f70d5a02ec0a98727095e168458d412986fa2d342ff847713b6031c42d885316862d6c82d86030c1a183c58d887d1a3e15fc5ae865b042a056446988d511ae23ac480899117323a8c3a78ff703da04242668ea511522b7c723809921aa38cc0944159969a214c5ad885b1686180c43e905b163615fc20281df06fa17fc70b8324823317fc5a681df06fa08dc18b847702323adc4c8819711b223544a6897b1e6a36c40ac419783be0df418e8eb30f9e329c41c81599a022d6208ccb4d07e210145ad885316b2329c5e290b281ab1a4c3f089a903f61fac01f40a381aa09ec5ec404792f22e845ff897b147e081c05140338a8e15cc76e899111ae216c40b8803105e31a418b80331192398c0238a5f080a21f40ac811906910566419843914be039c177830b0b0615a208cc5731dba265c43c8995128226444a58803105e1e144198445057a101486381190bae09f4466800300a601540a181991f9e19ac242855f02b2139c16a81970e2a40d20cbc9631fee42cc0ef86ae8007200c10f8897114a3b744ca8941131624244c888d71066111415e84050b16000c17a8127063e0c742f080c903ae065a2ebcfe10f1a2d5a2c5cedd131624244018833088a0af4202821f051222942bd85df058e162a073ce790b36175c2ce4047862e297c2b9880310b6205c2a384050ad61f8c2bf814110fa232473180e7106620bc7748d1308720d243018edd131624242ee8eeb0bbe151408e821f008e229421b82c70286162e6ba82f7024d039e18b885b102e2324731857f10fa1f7c2b98547133e26744708955131a3b745e38c050c061d3c5a180e7151a41dc51483490d02120458240338ae6200c42d8547062e031c62385f10fbe1f8c4ba8d610afe366443e80331cc618fc4cf899d11c226342c580e68c7f344c1a845f190b6031c6228c4706ce00dc42d85470ae625d418b85f1133e267446b88e1131a3b742ff859b01ce02ec7da8e748be3216c2a38573100631a481e45d78a6218d40ae8bbe806715cc4018317018e0f0c4648033188e2674237454795d2216c578853d8b662bb20cdc30b001615fc0638da51ed613344f88e7f033641421e0c85b15ea15cc02d8e6310062a0c8638aeb062e151c2c18af30782102c29e4583818e1c547c745478ae6216c01b8d848a7b0dac33c8546895b09dc4208d792125129646b828e832b065422285be886b10144018991133e3b7440e835b0c121f9a135c0c70c3219b42bf826b061a36ac09e4429888208644de8628874711043b7435b9dd21c8413e434188822af2183cdf50949032e34c869701963ef2166c09b068108ce13a8c00846308c411982cd059e2f8a146c02700461642021c0431ec60a3205bc30b018e20cc41784390f0a22dc5f187630bae1a3c6738747171e02dc13a80b31a550b4e5ff8909106620bc15e85dd0bbe05d42a28782858f02740a3812684b704a4452829684b30564335422f90a6033a113c13707d1087e77482bd052d08560638f0f1842410c18584cd001615fc6858e7f20a23dac752819b9ae209bc09e8749061e142400841598a7a1fea080d0470b41033e42d8dec817f0b1c7e840bd837a08ba04bc691093e1af2048c3071f51022e75080c70d1a1c2c7c540798fc222e201bc85d001b0034424863a8033056c00c4031817e03141c8400d80f2031c68f8573100600347318031012200dc38d8097003e096401988df133a3f6404582050f0a0fdc6de82d31139025e68f80370e3600c4048800d1cc615cc03c8883012e096401988df1202039c31f8cf4812f00dc38d8975110615fc018800d1cc601e40638639075e12b40229051046a025c32f8f9f0f4e46148d3871c812f347c2b9889d1fee0b4c80f4037801a398c018809105f2347c03c8573042a232400f8975217227ec46f898d11da15fc21f86391a6500c668f8573001a398c0188037113a025c68f88c9015325d42bf80c713dd00de018821500f2347c2b9800d1cc610fc1fa80c70c7202a40ac90b91f5e1a043c38f25133e26744aa898d00fe324412c90a707320c0c36780371e36391437f8481205a363c1048ca113962c9c04c86430ec102a60188d1f0ae6003473180979f76016c12c40319be20e8c40b8d1f0e3601e42b9800d1cc610fc1fa80c70c7215fc4418045043e00c475280a90fc21a3c34d9185012e0964795835b00f610d441140978e36220c0228e631a3e15cc40183170066033c4ce876905ce20c412d87851e763c5404b87488153031c7528e631a3e15cc31c87e521220c0c608850b04b204746c3878517f500c638d8883008a15fc68f8573113a02a405e90b91e4a26744c6807f192200c205ec3a30e3610a43de8e128153227468f8573015242e4346805e81531c6c68f85730c721e1c792899d00fe23f4018c2592186429a006cd1f0ae6200c03c80c70c7225d4005857f0062227405e830b1a0a00343da8a9d1f5e02a40808ca90746365c0e4835f0aaa10e42fe85f50bda04f42ff898b0d22343485341018c72031c03c8d1f0ae6200c4ba8031001a02f43da8faf0152002c54e857f1a0a066c0c040a992ea15fc0058f33205a17f42aa8d9e801b)) (q (ReplayFast.packedGroup 6 0x1d247b68c0a81ab1eb478340c18e863d9c60585270a4a167a03cc0c70afe369403c857f063e35cc284862120a217f47ae826f08aa0fb43f088da80f3002c68f8439000601f42398f0700f2320442d800b0cc101e668f8573018e15fc6d28105019e200c2ff861920a2086c0e583f1103e262c5ff80e6800725d4001819b000625d4185885301820e641cf83a500f239e406a82b320a208aa06ac00310a60c2c4ba80c70afe1f94060839f074a0e6403c8e791e660d940e4813d0946167203cc0c10732000c42980cf00f20e9478789750afe347c2b9800b0872117c00880d51d4e37f401b81db0b35035642980cf1e1e347c2b98ecb0bfe186401b818080f3000c1858975018e15fc3f2826b01aa1a44349813d1a8a21c403c40d58006347c42980cf12ea09ac18580c70afe1f94346893501820e643488693027a3c3c2b9800b0872117c1a585ed002202e44c58ecb0b2a03442ff8c4b103e34741f880d481cf00dc41940c192ea000c18580c70afe1f940738d030181039e063866d1d1e2002060c00310a6033c01b8f0f061625d4063857f0fca347c2b9800b01821a6434b813d01ce10e422f80111d96076e2ff81819d1a04ba073c30b19263512060c9350006214c067830b12ea031c2bf87e50016060406084391a86072434f8489205903060018853019e347c49a887b160e3fdc787830b12ea031c2bf87e50cee15cc2f6894713161aa4840812e816f05a421b40af9afa12b2001c849000608ba01dc141210d00ce5a28b43164e1a048dc40198d3a0c42001c85d0066216c0018975067200642328ff7048a00ec4cf899d12aa26346a58349068d00ee0068573048a2034417834912de16cc50640198066000c42d881712ea0c2c06389f1003200ec83b869d016e35e40738bf10a56197417680c107ce0fa413a80af018e348a060c46108be0302073c0b712ea006440b803b20ee1a743ef80c7061627c4001885b212a165c073852d0a4e118422f865d05da03067b5855d002102de4ba8019102e00ec83b87df10b627f44ba80c7061627c401984c88077006442d8573048a20343a78d710242262c5ff8975018e0c2c4f88573001a344c4198d61026210e439c83ee803300cc4ba8399007600643b38c0b1ff500ee4ba80c7061627c4001885b0fbe1a747578813123619741768c0b016e00ec6cb8f6b09fa158c2ae40b78616309c1eb80b8803325d418580c71ac21f944358f5f0c4e00646134033902e25d418580c700661d8c34790771ac207c4189403390b6000c12280c70e2a3ebc0198349168a2d0c340857314de2c1457889d3101a031c6278c4714be2aa4546840505ae1ae40ca843511ae255482582090c4500ce2b982450c06031c38a8faf101a313c019899d131a021e36e8c890a8d00ce38a80c7189e15cc122863d0c0625d47d78003101a00cc05b400392ea0c2c06380030e161a347418fbb1c0237e4261887e800721744ba830b018e1c3c00183f70d2a08a46b04003848a15cc406885b010e3eec090898b12122ffc4c888d7129625d4063870f1f5e076c52f858906720f0c006846d00062aa44e98b41151a2bc45378b27168a10140ef8e590aea3c7c3c6867b0f1e0b5435780c1043e163c30384950b31000e4848bff14be2034301800315da15d416940038dba180c202866705aa0a945478b29169e15d400142a583be074e52e85b7151104866a5881d15521014578408792ea1d3c0438ff68007201c76e840506fa262c6688bff12121e3400185df0bba0b5410f812109e6074c1524185810602040c2471d9ada019a36ac0c718891ade390821e8ccf008c01283248ae3398c57144ed89e613b41c845558daa1d2c3a38e8b0aaa41d223dc3811dc90f3634e8fd2859b027c1664283887e15c423d88a503520a0c1e64119887e04643338b6a89c31dfc35b84e08e371a6463a46d78d224172367c2f7053519be0ef82ae811b0e6c046466b889a3e9a334c30519cd196e42080930316056c00b463f9dc617ca311c7610da50cb660584c50d8607c419688148be30e5c19845d78ec21b5a09bc1371ed5028604880a08b830b843a7858b8cde1f2a00cc30b20ea00641f74239880a1dbc17882388b070e74185888e8ad3019403190470cea148c6708f710281115616883d38322156c008432785e23b8a122cb0310fa0f4c59d418784ea09bc122801109fa31940c3431f88aa0c9a18dc75b03510aae0a08c2306e5096e33c8c530ef108ee355831b103905de1f982f31206240446b88ed063e0f2486a82b702ee02740a3825a82df0fcc1798381133e26744d288d710ea23b443c8c8b063e1fdc1e490d508fe0a2c23e823b029a0aac0b788ce87a716e4592431186220f4a2afc991131623845ff88331c5514466fa851089cf063c5fe437382820dca077c0cd01dd1396005810904ae04f41f78ecb04ea0042082c623020a095c27244cd8df6332a242c78113a10e3e33c8c410576044a0fdc60703f504163118105104a042216ac80d1912310c20285a31ba60c943ea82f50bbe177466881470a8a162a13dc3031bc9085647d838e83f7201c49889911641075e5f5857a832f0e2c37e820d0fee2e8c7d641598812472a094c27b20fd04664d288790cd101ce039812916b101ce11b831708ee416403988d512f636c2039c23720b204643a78b4d03be) (q (ReplayFast.packedGroup 6 0x3dc4406892109d63ab44ce4017814a00ec03c8141012615fc420815b023a09142b580630f0a033c4038037002e021c42685731ae23dc427580ad0bc9005e01d807902822104049815b1ae200ec03c8141012615fc7b8884102b6005c0418c1b007e018c06385a1065602da052c03b00f20504049857f1082056c00b817f007e196c429867510be021c605852f0a463dc2043c0931082056c057407980c6031c6d28087026e021c01d80c713e21a6c1f280a50e96127c03c8f451a2901e604380c713e20f9434d80a50e96127c28084eb1b4a01e408e885b0b2e091403187850bfe18d442285730c7620342f080ad934620ba052cd7100c6021c0968f6a810f031c031803b014a021c39b83eb054e198c2cb84bf1079021e063803b00c602944f880ad0162167425f808700cd02e62cd859d097e18d2058c0c71b4a00ec03180a500f2091405689f1060a0bbc34d8493000602ec7e4885b01a2033c01b80b901aa09bc3a080670a2612fc4398597179217fc3cc84d10f0a031c0588573097a15d406788070fea20d44cf899d199e334449587d7121a0a5488385a90bbe19fc63380e902920e4206ac69b07d61d2c5ee8e8880f301e45d540b9807603440318799017103461ed88270c6209bc1f540b98ae6000c06389f1060a018c25e837915da02c63da9064815b031c01d8063014a1a6c6d28003015a059c06b815f09ca02c442d80b881833b7c1a18e0b15d902b6063803b00c60294056849f0e823d142cf40ad818e369401d8063014a1a6c3a5807900c2166c2ff8631208e058c05680b98f3219740c98f6a815b031c4f8830500c6000c07180f90f32033c01b8785018e02b405bc7b5100102b62b983b5076e20d42158449133e23842d99036814b095c65f908e810f1f8412b849f22c1018e031808704ae1f8401d8be304de050405280ab8e8a2e3c280906c814b214c04382570156127401d8be30282165c04382570156127403187e1018e00ec5f1807904de050482380a48157018c13a80ad00221cec3a7885d010e0f941ec8257060a0bbc3f080c700762f8c03c826f0282000c6e7900b097e019c42980cf015617fc0b3904702c600dc05b80b10326212432e40b7828212f40638885045a00a47298b4b023621ec0c78367108615cc81083c120dd02ae055819f02d502ae06380b110b6166c424815f015502b605b874f10ba021c12b806304de00ec5f18141000612f406380ad093a155c2cf88430bfe18c48238573019e00dc8108546815b02dc031873b018e00ec5f1807904de050474f80ac816f018c39d808704ae031c01d8be300f205043f08d8b02ce30cc42d80ad90921f0432e855c814b165c4fe85350a4e1d12043c0c700762f8c031807904ea05044f88d6119ce1a543a1808707d202941b985970b363e1c29591b305da214c6bc884d091e039c2ae81930021029601d808707d22f8c0a0806304de05a403385310b3a018c13a80a50022031c01d8be300f209bc318808707d2411c0a089f11d5e46cc7fc884d091e02ae32e8192814b031c01d8be300c601e41378631010e0fa40b48067208e35843a18695028227c40018083014a3abc7fc884d0cba0302052c14101f602e2043c063018e00ec5f1814113e209bc09880ab00ce3b9c063803b17c635844f880ab112901e613a826f00162f8482880110aa63b2c3f483e51a15018e01d8be3018e018c03c87e11a7a095a03cc9f1027a0fba031c03b17c6031c031807913e202ac1f7407980f200ec5f181410fc2095c744874c80f3018c01d8f45010e35c45f18c550e8e302c7178f5d0fc21a6c0558ff880c701e403180878a6a149c3a44063807601e47a2806280f300ec5f1889080c7019c714803b00ce1f844fa889510b618d201dc85d000600ec1f180c707c227c40318141027a02ac098818901aa35c43a480790a1a306c293859e80c7031c01d83e113e20f8c6d2869d0afe421403190790f66031c6d2808708b215fc42a90450ae600ec84283e1063e05745c682450ad61a744f883e3023a2f5405284eb0a9a19d431d85e5121a2674689408780760f8c0638da50afe0f844f8869d0312000c06a8f0b00f3212403e403b818e01e4056803b1b4a09dc15c808721263d7c18f88531af1021e01d82b9010e105c6b8408780760ae45e5874f07e210e40438849019e00dc7078572810f00ec03c82770d3a006c001884b00fa1ecc785403f84ee198c1fc403b90a6031c01d89f107be1a6c01f874d0f661d2a01fc03b028201e4280849f10b627f201dc8531092034400180c70282423c33b80ad00f210e4067885b007609142b9880d006e0db42af8603010d00ee12b81410006033401d80b9007e063405b903881a3041424380d0820b0c7c06389f10d36141c1ef879b0e990346001845900f2215422b831f0282031c12b8ba7211e0fb434a826f0e861cfc06880b901f6217c26489fc81f7050407d8ee70075034606880670182039e42f865c8183158c25b40ad818e0c144f880c10826346c15c80ad1d5d030603c824510a6033c40380c70872000c06087df0ad6050443582b91816106c83d878520ce03540c184670ae620c44cf899d12aa24346b883f91ee20cb427585230cea00dc2ee8603003e0d1a060c0c7060a27c40018da50de219a475780b9031a030406a80e704de0f5441140e79ece) (ReplayFast.packedGroup 6 0xfbc87480110016000c68f8463100643c2031cd1f08a2018c2fe85f905ca09dc14e86630571018e0018d1f08a2095c03187850c720c243f485ff0d7611541f483f116fe37aa031c26f05660fb416882a70e961f7c1e985fc8087347c228850b0b0a30442fd803f002b005410d403f80062d9435d905121b500562ad869b04de458415383eb1db20b4400a403782763daa019c27508be0d6200fce6b0007217442980cf109215cc0198885126a007c031885b0006398c01b86dd00d636a201cc07f19e500ce42d8849003e000c813401f80c6021c00f83b110b6031c1d9880101b209e4014824f1712022c01f833702821e0475f80b8803f22044248853019e216c00f803700723c3c001857300660b8c0488303133e26744d2895510f2193c7df86f30e2a25b4857403390b600dc0018e63101200ca01cc853019e2124021803901221b5201cc0cf10b600dc00f85730006398c404804300c600cc0548245014a307401c40a5819e018c12286030006398c4ce898d148637241ab40338ae6000c6a48a05006502462b980031cc6202400f885b06ce0ebc1cc8d49006e00ce6d980328087216c00180c70762010c04883b31002036443488450052093c5c4833702820d54850409180c6021e8638dee8087021c021408b81b22e2442381411ef5021e06383b11889010e2b9801f10b6021c054863b10a6216c0018e63019e010c30090c7202a2baa043c11712e901e63f080ca80c7216c829806280d701fc4ce406390b629bc8638b1700c6010c0018e6310922322031c85b110a29ba021c85b10c900ee82b85790d9500ce0018e63097a0be46178ddd1c6211a2001c85d0006151a00bcaf10b562bb2006c1bf1f6d000e4ba80330d42005c78780030076214c0678ff710b60034593804315121be441c8aa51602045c5064043801a2c04006888514d6216c59f400d90b6005c019803b000612f4006888500861bdc26b88490ae611046c781fd1689010e006888510b615e4582400d90b600cc01d8477001a214c06780170d423fdc787800310422c1482481170af1003668f803b09ae00cc37b885b002e003468c86a108ee3c3c00184bd0ae627542208c6b1b1e267c4aa8a92807f01ac0d9403b90b6005c0068b570066214c06787511656000c25e80c7113e2d0c424857308823ee470785b7048a10145398279155900ce3fa8087045e000c25e844108ee005c7878079133e26744d288d711c225544c68879007625d4019803f05e232241b48bef047217fc214403f802e3fdc00184bd088200340638aad154a216c55486dd1afe29f46c68637107500ce001801700763fdc006897510d2011411a885b008611dc0018079133e2554006803b12ea005c7fb885b039a21a40198315165500ce4aa800d10b6000c00b81cd10d220ac01f85b3131200ca021c7ef160900fe4aa86ff03a6073201dc477007601e2019c00d0006005c182886900c6010c11a813f006616dc2a5803f199629ca03cc00d0006005c787835110b600da01fcb4f10d229d201dc975133a26346aa84071a1205541f885ff002e3c3c5cc888b133e255400184bd088200ec01f406381b61dfc245405f8d822a2201fc82b001a005c78783c312ee2ab45578aa513661a0462684cf1542146426b817302f225f201dc3051d9200ec18683730d26024406d848a80772ca4538885b10b1003600180c712ea003400f803b0e9e00fc3858dcb09861a344378e010dc608b201fc03b002e3fdc117403b807600fc00f800d12ea15fc045403f92ea00ec385800d003e000c42e85510986091442980cf109200a4346885b018e38043718205017e08b459b886f17b21ecc6ec84cb010601f407e803f1696055c0b083ea807f00dc00b8f0f007e048201dc03b048a000c4ba800d003e216c42e800b0afe12f4424857310a6033c3878017018e06ac02f869701ca40044a180370b2e0bbc2ff8115084a4084215899115062bdc54f8705129624ca02fc003001a21744ba800b018e005c38788490afe3a8402f8011027a286c6cf405f810a071c3f08697027a399201dc85d0006007c01d870f001a031c1dc403b802e3c3c00f8853019e00ec40d898b17fe174c387885b001a000c25e80c720ca21242b989b5084a017c5788a9f0c7a251417887290891017e2208c7913a62aa43388a8c8077174c42980cf0e1e216c00f800d000612f40638a010c06274c5548a8d05e2077c1b5803b20ca212457885730882161a01dc5d310b6214c0678a01003e180c554800d151a077c00184bd05e2005c7878cd70d65007e429801f019d00364c3885d10b61c4c4ba8017018e00342bf800b00be3b843468f5912862e5c12b400d8a9e00ec5f68003097a153c42980cf002e3c3c1228ff70242018c102898b17fe26440068713018e1fd417880790aea1f5c33b86e90f0a20d4043c849214901e600b8f0f000612f442980cf048a3fdc1788b27180a2bb471e90051f7221242e34063802e3c3c06782451fee04840068849007f264447080030222005c78784bd0ae6157c06082f101e900ee12289750a9e000c25e8713002e031c3468c25109214442b9803b040a415c08887ef0dba0bc4345853c80771a347d585590f661b7a00bc85b1be2000c01d80630f0a01e42b5857f048a0504420809302b60474052801710aa21143b885731b32))))) (q (q (q (ReplayFast.packedGroup 6 0xe7e4c8899f073d0f4e2ff81050626038c7a0899d131a3b7404585f101a1047607e881101aa0eec0828099023a039a1bcc3d319c904762b68c670c8a40542b8815d07ae03441bc83f108121f9c1ec899d121a177c08e8cd487b30af413543798c8a0f541bc8f1287af19142028edd07aa0de61bc898a87a717fc1dd8099007e1d3c189862d02be039c07183d3011617c409b83c907ab191466843d38f0a0f0400183c9909e42921e0c7f1115e44746e64315862a0c8c03343bd8b5a035212fc48101c50956226827c834f069c06a41e5813a16420d7c0e3034f16b4072409981ca026408fc0d50b5a038a04cc03f0e9e0ee40d780990d1a1c2459c8e24813306bc1dd83b9007e1d3c04c82ef02d6047c0fc81f1208e0c341b9411f873204b46058419083618ac2628d910866069a04cc0fd018e1a040d7874f007e03d41dc83bb10ae039c3ab8759001604140728c67077a15c41fa843b07821c5c29d81f7074a04e41d780cf008a02440f28099023e081412a82e700ce050c07187e70d123e0a08fc43b0d02349446f88e311da255c1e583c90e4a097c36d84d509a6047a1e0c0f50876031c088835702ae1bfc10688df176223b48a643bd818e041407280f5073204441ab86ff041a213c06380f501fa429409f800317610e6638b839883cb10ec0d6820f04c201ec1e4863311de0d9c4708d24835f03f401f83b90776215c073810501a204dc0bf81af1a3e42920d7c0f505e21d643508c670e9e11041d182190b0e0a3c0e881af11c2389406385bf107605340f288b30d490eee430803e877300fc42b815e876f061c1a1852720210ed6386868d0f46088417086eb0f96066c35e43b385ce3f8a1d8c6ff01c90ebe3498d20874b1a4426186bc873f1854792439983ee317c27086c4872304f4122438d872636847a3852886f713ac1a3437992121c8a1b8c081001a086a08fc29b023d073e07e80c70006073c606436f818e000c4e280e4826303441b38131022e03c4088436d81160dae2f88d6a86d313746e640798d321a5c181839706c634bc03c43618d020ab43c5435b8d021e245fb43598ade3b347864357970203d41b8811080f31a3403c434b8fe21a641148fe881571a6c0554049900e0122000c2f5000100561e6801480c301843b643498ba61432122c5fb04890d1e2fa8244868717dc122413d827a091219ec62104890cde3128244826b04d4122413b82760912199c4ff04890cae32a8244864f194412243238c3e091218ac61b04890c4e30c82448623142412243098a160912183c50304890b96172824485db15fc12242e3902e002c6b342d5902e002c40f42d3902e002c64442a7900a1c0a055c58101550a962208628800300043b542878d1a380213fc951067909e61b78326843f203410f4275803621ba135c80b0f39093e40686b6848320341ad423986fe3ffa11acf1101cd08be40490b6845b1c5c7d04031804600c2115c0d306c1089e28f83328437108c1204209901a3ba20ffc0651d6107f622d858283b71f6c0ff41d3861641d20e6c7f12039072e40884f083931bcc79f41c78d2a39ea0dfcd1f06a506ce49d80fc8357381c073419f9b2642920cdc49d213d064e6cd811083132a7407841878bfa0912078c71104461fc48048dbd187e12a43f080f083072acc073838115f506064078832800b288c002899c8007000c737417f80062dda0bcc00309d1037600180dc82d7000c143416980061dca0b3c0031bf5058e0018de882c3000c6f5415f80063b5a0aec0030ac1055e001882c81bf000c06f413f8006130209bc00304fd04c60018b8480ef000c03b412d80063d2a090c00319f1046e0018e2c822f000c6f04115800639b2088c003152904260018b46820b000c57c40fd80062d7a07dc003077903e600183ba81eb000c56540e98006218a073c00316c903960018b0c81c7000c59740d580062c7a068c0031561033e0018a768197000c3f940c780062d62060c00316a102e60a0807b20760dca05bc00316ca2b945a98687152d02c618386e6815f15d480240ad9f46352c56d40a9800647745ac40a580062de4565409180060dec5658ff315f1022e0018d4c810f000c2e7406b80062d945af8b5104fe449a031c00316ca2d7c5e68b5080871a4425086c2807f000c5bd400b8016347c858403784ae089a00ac747030e1d12005c0030016091440391008017347c228800b0276005412b813d04ee1a7401b874d1a7e0f345e18509063e189c23940379a3e114401b800a802b347c228800b027600547b5821a802b1614285869b1a3e1144005813b026a019c00a85f51ed622c200acd1f08a2002c09a85eb1ae20422005cd1f08a2002c2858585008617ec40190a50646304428580148017000c68f845104ae002c1f682b904de0b944b986bb20a22dca005cd1f0016200c1a9400b8006002c68f845104ae2d940458afb007e0e341c0837514f22acc566806b010e0b94834403f9a3e022c005845100c61064605841b0a060f3c01f408b8016347c22884151eba140c5ea803f807e1fa2043c0031a3e1144005806b16ca0d8c892406b97aa024c284862680c7002c68f845104ae018c0018b65219e37f42da406380062acc5b283f10f9e02ec0b28ff9176635f41ea87470d2a1a3c78e8b5a8017347c228825700c6142439e87410e6a) (ReplayFast.packedGroup 6 0xd1c0c581bc83d70c4418f41c58d1a07140cd834717b61af204cc31100c23dc404c40379e721a541e6874506220c24183831f00223d7401b40b38d2a1ea405941c78e8a38a41838066838b0bb41d283af025505fe01f886102fd02be05780e2837b004462c81c6835f25244c6823a82f305e4707419b97060b9208ec861021102ce188874481330c54172809786220c9c1a34095826a0912006c74f007e025408e800d0772025c0d780d50792038c06380e50c7203f43408003029e267c4aa84811996044437983af074a057a04bc11d01fa1d3c01f80990776025400683b910ae039c3ab87590016031c082884f214a000c04b8111037a15c418580b303360352059c57101c6039426b86ff1b1e02cc21c808b0b2e166c18684c501ae0944066419b8222429407180e70eae1d6400580c70d02319c0e2819a83a71a4c7f741c592ae25544d08f27073d06f607180c70d02337c0d0c99f12aa066a04bd0a50e9e038c073810501ca135c0d085710e2e038c07383af037a04dc0e283a5012e03540c88346838b038c095819102be03520dec717075e3aec0368bb90d2203541f881910255068638b8cdf133e26744aa807f12fa03441028ebb127e31841d784de8337120407241918c0a0f520afd087011504ae09e8342816715c43408c670da6363c4a9895712aa110c222888b13423c9c7a0839f052e0d1c1a180d5118e13ac0ad873304c606b409e833314261b5a021cf7b011500c62dd80ce801b00fc42b815f01fa1d3c01f885701ce1d5c3ac811d0132213c8528003077600340d08042801b1d3c1dd803f0132213c07e885701ce1d5c3ac811d214a000c3ef80c70d020414059800d0d7e1c5c072811100620bb405ec0e31e8232cc240403181ca14e463380d503360e7a006c74f007e02641dd811d01fa215c07387590eae02cc042884f214a000c405856b018e0414006803102820b9406a860501c60f5c0b183d50c8a3d0406883f1133a3d9c4868cc68063074442790a510161a040828c67035a07ac0f8811101a204dc08b82d70062035417680e501c610d44aa8480806314e43408c67073e235c4aa83250da600c426c80e28167213c42b80e7214a000c07e880b0fbe031c37986bd094202f405983af032102f63ef86f30d7e021442790a50fc61f6c0638105025602f40de80e30492317c0a082e506be034406a84391dfd04ae3ef86f30d7e213c85287e30fb604141b28439106226744c6812b03230ec4088412b8fbe317c0f580d102820b9476280d480871d3c01f8099109e42943f187db0fbe047406380fd0256010a0c7c2c305a2162a095c639002206440c7835f06ca081485a86f30d7e092405e4043823a00fc04c884f214a000c07e880b0fc61f6c0638681012a0eec0828c670e9e215c07387590eae0684008820303a61bcc3e1871701ca04440958571038a034416b8043212e0fbc1b2813b040a150421a41c58fc61f6c3ef8f3d0436010e0068043044a071463642258fc61f6c7b486748437086c19685b083a7039c42790a50fc61f6c3ef80fd0d021afc00681d30ae20dc484b82a307b60f7a0e9c1d30209080e42790a5020a057410141a190ae039c42790a5018e1a0408281a108be080e2b881d3825603920d0c85701ce213c852880b018e1a040828c6701ca04ac2b880e309ae074c37981a10da5074e42b87e30fb61f7c35f820305960b3c12f81d284071f7c35e84a110ae0b042b387c904060504138822485831f7c35f87e30fb61f2c14f82e1057e0b047fe825f87de0d741948ebc8343255c4aa89a11e823c9c176839f01a904ae3ef812b19bd066e4aa83d88257267c4ce807f12aa034462f825f022104763a781dd02be0f4c095806503de04740a088af0942080a08ec1dd02be1d3c04c811d0d1a0f94457411d83ba057c1e9868d0e121d3c01f809907760f8404180e70fe237343cf90a5033603540d0811d065506863a7803f01320eec04a81dd02be1c241e9868d07c204ac6a881f501ce0de4040800d010622bc68b819b01aa0444068811703a2074c1a387af0ae1066e34687f1074a034a095c3d30e9e00fc04c83bb03ba057c346870907c20de404a88af033630942c9806707ca0684651812a83371d3c0ee815f007e02641dd868d0e120f4c1f083c10f3e22bc1f190a50fe202541f587e307da1b947b4819b098e19d21f6c0d50e9e00fc04c83bb03ba057c346870907a60f8404180e71946047417243eb8e9e02640ee815f0d1a1c241e988af0fe20f945c586ed18f639f21f2c7f1093a034a1f1c74f007e02641dd81dd02be0f4c3dd83c082570e9409543c18d1a1c241f0808307810f8654e8f2f039a00442b28c7f0f950f4e0ee8e4f02bd047608e80e286f307740af874f06f238920cdc7f103361b94273836486f307740af809907761d3c151837907a622ba1bcc74f01320eec0ee815f01c60a8c1bc80d501ce020c040800d07be31ec0f88d1f05ca429408ec60502390f7e0418431086e0c2c0ae8bd687b70ca41af43d38e121a343f88a9d1e5e37340e6911d09ba3bd21bcc7090d1a1fc41d2859301a7034c3f241dd90ae00fa04ac03f012a18b46724095807e0de42b283bb01321d3c0af83d3010a1e84346870903ba1f2c14f809487a700fc04c83bb1a3e057c852800307a50f6666580e287a7039c85283d319c9)) (q (ReplayFast.packedGroup 6 0x7741ec8313204606ac54b8659001e08d419487d30059003e0ee8afb204602dc1ec83130e9e00dc00740b3959a2a6c1788c69231e107a01bc7970166086c79c83cd06f204aa007c1dd0cb206ac3fb897b12922c3c7918afb11aa279c1ec8d7716c21ab43a984af0b4202ec19082f7001d00963a780371fed00064b08353050a00943fb8701082a00048118b0113862ba404585750c8a10140a690171c1e2b4c21c8441014a0e8467b414d9fee1a8c58986830149009620a8001204625ec43a828516fe07744c680250e02270c5748147080a2c4c79840258cca23544c6894907b2162401282a7029a2c4c57b8ff7178d05360a385b907b5051e57487c5157504864bc85750c8a341c2e1400180022582003c99110ea10743fb400183ba002c81183d9000e2da454c819f03be00046538ceb06521f4c2ff802d895e3be41c2400183ba2da454c8e3512f626344a488d503be000400cc88915f9000600581dd16d22a6471a897b129224cc5b186950f2e1d3c3a284eb131a387c75189eb1aca06ec468898110ee077c2c4847704862c440058e3512f625244c68e1f1d4635940f688a90362243446a838703be3c8c020835f00020e1418e857b10323bba003d02307b20064016841d000d0406104826b0bce110c5dd40078d8e1624246800b19d618243fb897b12923d44303898d1d4606c448881bb11a222ec0b981a9173225e45d08bff130221dc48688d503be329c00382af0fa217bc7a48c51052e02743238ef319e100b60ee801920460f642c489e703562a5c32c82350fee0ca43e887d30cf619fc33e897b095e0e144a488d5121a3ad40a88121005a2bec23d81b1122243f4658402d83ba02ec0d587f712f22ffc4bd88ed152e11dc080802c8243002c0ee851d0a2e104a080c3d90502040404fc1dd1bd900b60ee800b02a2279c0dd8173119623e414c8411013a33641e88831056e099200cd02307b2162410b8019083a002c3ad875d0d8e1fdc4bd8979130a21d44a4898d11aa243403f8bff10f2359401281bb035205cc46888ad114600b4202828f05a608242218603052e191c6788545013e3f3c0ce8e59024e17942ba8a88813f002c0ef8cad063a0b1c3ea85e4805b002c3ae875b0fee25ec4c68d65036224440dd88d1117625e45d08bff130221dc46a89491506001c13c820680330774005821720460f642c489e703562a5c32c8afb0fee02dc4bd898112f2260c4c283c312922354486887717fe250443c8209005a0064131809f0332103431e82588033077457d8f9900322a6a016c00b00aa147c290851b0d5a3de43e8867f0cfa3bbc2f188a7013a0a6a00cc1dd0fe22bec54b81ab0e9e0a043aa8f991e5a00b45b08439040a006434a8797139a3ddc090409f83ba002c3fb897917fe08244c2887912f6243446a894913ce08fc13184031e9a32b418e86ad013e051c0a687d505ea0b8423f85df092a110c32387f884c70774005820913ce1a140b985e71c7209aa11fc1dd13ce10341314217a0461b1c1ec858908ee10743fb821712f626044bc894911aa21dc5ff8ba1004a10541ef848d040f002c3ae87f712f626346b2875b0376234416e81b1122222ec0d4875112f22e845ff898110ee23544a481df000e08fc6988f49040e206414b857b0c8e170a10bc00b067211dc81186c707b216243fb897b130225e44a4898d11aa21dc5ff8025082a35943ae875b037606c445d88d112221234003c1df055e0b7411f8217000e000433f8d9509761ab220ac1dd21fd104e71f85dc881b054c0aa832484c7098c30b41e780161cbc39681b509e6079c76f440b819a168212cc2bd0b9609621cdc1550d56241c14883aa84b7002c6dc41898016096a046c39b011a0114111818908ba3f3201bc797006d0fe630884b8818b002c2068613018a35d21f6c40b03c2042a154c00b0f260aa21f5c00b1d3a291c4c68ea313d201fc48686451aca3c7c0b987790b1e0a6424c901a87cb002c206883702a62eca11dc1351ae208ea1f1c1dd22e10bae0ee80f5214a039c633813f0ce20412078c3a1044606240788fcd0f0a0baa1efc00b04f219bc53f43db95da1f1455f400b83ba002a1eccd6b19c90f5e80680e487a72b7456a886715a5009e3228b00804b009c01180251ef226ca107c13f19f5012e1c5804a83af20345ff8ba1079234dc61882091c82368c19f8289041e1b4436686c903ae09fa1e4cbff1742082431f43c182760cac1a143b986ea2b3a1d8c4f302d10e7e0ce8fc2873b120c7e0847e87030dd4692430f861e00421bcc32b002101763328e5f00b904ae172812a86e323140b9435f85ea1b3a004c2ad00110d766f38bd486af202c2c7878d0e590cd61838245047708ec09d8f6a843b1c4410e86ea863f167c5f8824482cb0e04891415b85da05940ad831f0b3d0cce57e8a7b159e2b9c58c8b328653316c358431f848a38441a142e18f9e1f542f142d78b42166c2508f4285a327c47578334859f04242d980e485570aac03342cb86ea45e2161c3570cae0412160c003138a031a138cd3b17322da2131c1ed126d03de00d825708a61fc4114835d06ca0e7407b425f8e621cbc3c684f484a30c1c3a5424991da37fc303857d0bb206c414d826107a108ee09a821b18ee04f2112cf050e89086e184869b0e89080e34c8cec837b02cc1839041048a) (q (ReplayFast.packedGroup 6 0x34407380051192023407a40579a12352c2ff8056838f084c09981ed03d6190412a41759212170c0ba81c6873b252c25a86ab0d5206c40ec84b10af60d7c11a400b80160f220d7c00b035d0926005824884bf002c12f40af801602ba1acc00b1ac907760058358830707740c1406b83ba01aa031c1dd00c5011e0058046872307741e7438780161c1a06ec1dd01b904be005812e85ff002c17f4385801633aa1bcc00b1dc50d560058fe08417002c105435383ba23ca1a8c00b1c810936005824c866b002c2d14329801634d2190c00b0ee90c7600588388637002c36c416383ba058a0b0c1dd02c10c460058836857b002c15e42e183ba41aa16ec1dd1ff109fe005827e85b7002c69b42c78016313215dc00b06a10ade0058cb6855f002c68940df8016037a125c00b04950aa600589ec8387002c0e1429b83ba42ea14cc1dd223501de0ee80768523002c8e0428b83ba460a141c1dd06a90a0600585f284fb002c777427980164012138c00b0b1d09ae0058fb284cb002c778426380163c9a12cc00b1d51090e0058b98847f002c67e4237801630c211ac00b0fad08ce005892c843f002c50f4217801611ba109c00b1abd081e0058c6a83db002c41741eb801620c20e3c00b0bbd06d600585dc8357002c2f1419f80160f2a0cec1dd16c10666005883281d30774074417b83ba2b32073c1dd01cd05de0ee8afa82e3077453c416f83ba2d6a0acc1dd16d1054e0ee8b0e829b077421b414583ba2d4a095c00b10350436005872e8207002c39640ed80162072069c1dd15c902de005814f216a26740da8652816b1d7418d407385da0c4c1a34071819a2252029c00b131a0b4c5e3852112f226145ff88791e4e34d4720829704fa24bc455875f00a63f0c2de819c800300044b0405785da08ec01981eb048900ce00c823b1eba12441f4826f04ae019c18483370489006619e8767066900065bf8d1f03ba002c20a80190cca00041ec858910c201c437a86790fee25ec4a4898d11aa2e7c04f8057156a2bf403f827117320b4c573875b0bfe01cc176823b07560f041a18d591ed60c9c5678033002101ce00586f50fee25ec4c68b990eb619e44a4809f046e359402481b1117601cc59940b39ed600ca039c00b0dea1fdc4c0895712f619e42ba8e9d125a0bc41af84d91a5a0aec109405780161bd43fb897917fe25ec11b86650b12015c176831300e62a7c03f82a715a22bdc1e0823b0686091431c8327061220cc0088257046501ce00586f50fee25e45ff898112ae0aa44bd89e90cf225244c6809f130a21e40398171088a27b4446839c80e7002c37a867918a60aa40c4807508122344086883680af002c37a87f712f22ffc4c089570cf2314c154897b13d225244c6809f124e00dc54f805715d901c6430841500022d74039800b00022ab457a840513b619941ec8589131a01fc6488ea3178e3b7456f8b570e9e1d6c2ff807105da0eac1e0823b066a050c0a98f6b0686071c0338219064e1f841599073158d01c60008aad15ea276c1ec85891656002c4c68ea3178e1d6c6b281ed113622a4024896b036206a446a84051e9a324403f890d0c8a15d449682f706be01c435383250b7a0322038c00b0fee33c44bc807117fe049c10f84ef0bc9027e005875d103a0a44355409b80161bd43fb897917fe26044ab897b01360ffc862409b801626341fe86f50cf2314c4f48779094e3ca2039c97b1f2a1fda00cd023082a000482c83d91f0225ec4a4898d11aa01cc54c81df10c20062039c415204600047c0897b131a41644a48b9f130a21e44bc892717fe26044ab83d910c201cc005867918a60aa404d800b131a3a8c5448a831a6a3b743bc827d1df6056204dc8d5131a25240ef8e87111212bc04d8aec80e72bd454880731db9026e02b831305da165a02bc00b0cf215d449682f707d500de00587f712f22ffc120817308124312011c00b02e613b44628ff48003347c000400783ba2cc2000c1bf12c2001c142800100462dfc38883d905da408c189805707822a74007809b0d2a00dc6b88095062202c46f380111872367204dcff70016029404582f101fe448c2028b9919fe3bdc4c8898b013623845ff800b088231a44188c3102f61694076400f85da0c4c1e08a9d001d015e332871107b2408c213805716261e5c6a4809f0c720cac1938e0f0b82004204fc31305da30641a3405780163fdc40e89911316265c43a8bff10f21fdc3808ad315d2473c5858c951126337c8388c310f1e040c0a240238046027a016d0311a89008e0ee902300020a140038237005a0f64176831307822a7458787010fee25ec4bc8bff174207740058afb0d8e2cc400780231a6a2b3454d867b04f217ca016c1dd00162bec4f38ae523060bcc1f9816f19be2dac6188177016a096c23f82b10f2a233416d805300ae0a2c7428282804707740058afb166202cc007c7110fe23cbc80482030d2e379c1c8400783ba002c142800120460f640078b5315e6008c0038b988047077407481dd16a63fdc3a78a8f062600dc20e838715b9003e000828516fe199481183d90b12003c011841d00161fdc675897b129226347a88bc71d4620745418e1f005d008e00583d90626199417685890e9e3fdc3ae875b0d2a1e5c01b821b084e00b4660841d106e33bc1f28023075500b63f880d2801f) (ReplayFast.packedGroup 6 0x214067809901ea07340228095002102663bd80e2812b039c068807f11be0004384868d064e038c3bd80f50fe202c41a3408581d603940298001007e026408f400f81ee1c2454e8045001e0c4c191831501e2312c042814d0021011638487db05ca0bb45e88124801f011454e88610e121a340858011017e073407d813b001e04f40958135012a056c05887dd04cd04f61a18347026a3e9209dc2211b4d042e384868d0aca0c9c0858343184a04d414f806681ef1c243468099027a0204195813b024a0f040c3832301ed04960cd8124827b02643848a9d01e20214008813d017e0c8c18a8c4b029b0b7c33987ca827b1f6c72a82e4817f2a743468709002207340788861021604ac09a80950162379c3ee86eb187202fc1f7412b8e121a34625858b031e0b1416f82bf0fba05341f340858e121a340428565064e0494085829f0629049634687db05ca076c1148df282171a341a18347026a03de5ed8dd681e32a74384819b01e2004411083b50402312c6f38323012903c63848565064e03c41d9831481e31c240e28343026a312a075c03f00a600040458d6b013330941768313014e166c7128e1d01ae422a049c30b0d1e1d8c11d80990dc2057400882b301260c5417283c0816b2634445812b020617fc1bd405380a633940298d6a810f2b4456f804b1501014e01f80010776014c07380d1214a031c0728105026e021c05d80e301fa003400184d70d0203b44c8898b132e235c4aa8bff10f225f4240825b03d6098c15681b70882044a043c0e7020a0344633831305da15c4179843f1c2e0492029d0f3077600fc0008087016a02244c08957017603ac0298aad154a2a8445b84cd155d03ae0b78153000e0a64266819c80a702ec05a831305da014c04540c98dfa1bec54240538112199435080a71c3a1a4c6d581071e4207bc37982e9040a26044ab897b224602a464b8053165902ee18982ed078201ac34787631ed6032c10d908e816b0c4c05a4087877600fc00086650d4202ec0449023082a021c38f897b00fe2b4456f805315ad02ee1898001016b0bb4059c08b015f029c70e80ab8e2e0eba044c7f700bf017c05485b9077d021e4bd898100fe255c56f8ad315ae1ee42668ae0805b1f9c0b986070255006e3f8813b030a006c1db400f885a26a47114009866e0cf403340018002213c0434001811200243798001214a021c06880c101ce0f6407b8137005a003c055402d98ce039c06090a5020a04f42b880f5027e0bc405a828f001a059c11a8cff1c1e169c071400f8002319c07380c101a203dc0828137027a15c40438b13001e003407182430c8a262c7078bff087207b43c2802c81130024000808880c717fc057400981ee00040738137020a4294043866501a2030463383d90b1204f42b880630d8e02cc07a813f05d60bc41d18219051e04442c3894b11c21c440ec82cd016a003407e81670d520a9c3418901092e002205acc6701ce086405d83a3040a1a543cb83f71c521f6c74f40b380c6000463380e70182034485280f7020a04dc09e8571010e0f6418580b302220c743a7800d0d2a1e5c3a28e29002a2fc482385a101760b746568439094902ce00083d9010e03dc63380e7018203448528105026e04f42b8806301c619942c48b13001a03f40b3824302160a9c4c8899313160764480899d11ae257c484825b01e2033c825800f0c8a15d478f8f41057a1e341d88356801f003c1ec4063800203dc08290a501a203040738c67018e19e4071806301ea04fc17882a5051e15dc470895509b603aa031c001214a03dc63380e7018203440828137027a018c07180c70cf215c404383d90b1201ac3228575028602cc08881df063a082c4cd875b02da182405a81b1049e22644cf89a511ae255411a8879195a136c17b80c904720a5a0a1c571214a039c2ff904705aa05843b4826f1322262c3c287910f261d2411a8bff121213ac17b8271033102ce04583d9010e000463380e7018203440828137027a15c4031806b018e19e407280710e9e35c412183ed02860e744c8407187420c2c1ec807108c203cc0d18dc319320b740c580150f7619d2038cf6b01660f3400880710e8a05d45f88dd080e31a6c03841759c521c720b6c2d5066a26444c582f505ee235c7ad890906420c9206ec69b069101ae176831302d9018e00080c701ce04dc08280870cca03440608c6707b2162400680fd000601ac1f6810b054e2f3c03181d91202254c4ce836101b905b61e0823b012e0c3a09ec2f300fe10fc480899d03023bf40f5858704b61e5415881df03c23bea099c95306dd03de4308086811f19240c040878002021a016c30b0fe21bcc61f82232012080c34b808f06ca08ac01640dd8a86053a055c1110e0a0392044c0c1018e1bdc07240578182034407383d901c61b1c012803301fa09cc0b38c6701ba14dc171817300ae267c4ce894b1f26076418c86890465015e07380c10a6e03441ec80e30d8e009401980fd04e6319c1718173122e352c06e83f102ce02240f681c7087204cc07a816d011a0c2c3db80f702220f9c09e893304ba124c4a38bc104bd00ce38f805713162ffc0cc82af0872050401986030aea05d2012c0e70e9e003401286950f2e180c2ba8e29002a1d1427581b5121a242c4ce899503320b5421c83f107d202ac12b4005a14a)))) (q (q (ReplayFast.packedGroup 6 0xe2028c071050a26ec56a8087150218142b7897b12f221d437e8311070a248c5ff840708121c841048351006e08f40fd851f11520794093404f8002001438f80710d4207243fb897b12f226345ff8721010208241a8825312ce0f140308fa3009e01443af4081850a448a03fc43d1f2d01ce5ff8ba105b63c9423586c90f720e0456440719ad601ae00082ed16fe0c4c0214061887e013202dc00107260c0c1768da10a520cf41c6400f80020ea41984005850a00140b780d302b205140bb86f50fee25e45ff8b6b19be003c31c829b0f0a0a641f1805780020bb4189807306120c1c1d3859b0ed23abc4d8807a800b43cc1428005169a2bcc56e89d7230e3e54026c7f7045e25ec4bc898500ba26345ff88791f463c9401ccf99002714843e34005850a00144ed8adf15ea391c5958f9507ea1fdc117803912f625e402e8119131a2ffc1fe8fa31e3e1d6c1d54005850a19e437a87f712f626044bc8985129226344ab8bff10f22e7c04f8a4700ae343c04d801300b600140c4804d00ba2baa02bc001050a1bd43fb897917fe19e44c08957148e25ec4a4898d013e2e7c4c2887900ae026c00982ed00b600140c483ff062217fc7bd8c2900bb10fc154405b95da2c9c1fa843f04b6017202bc001050a1bd43fb897917fe19e44c08957148e25ec4a4898d013e2e7c4f48ad715a20ca401b818905da102418885ff1ef643ea017c02f01d9014e4308df0809b184c1ff82d480730fd43fb822f12f625e44c282a90c2226345ff887907fa2dac66f825b10da11f2019c00103e607a482382aa80530c5c00040258c0e18240b98123118a0a4200ec6390169006e225808e80230f0404b8010800b19342258180800300040bf801d0d8e00140c1801b01a20414098811706fe1e143cb879f153a044408d80cf001a42947e68461203e15c2002c861003a1b1c000817f000a2dfc0c18105026e04c4068837d06fe1e5c3cf8a9d0222046c067800d214a3f3421c8178800b21445bf8001003a05fc046819301a20e0c06787f106ce001438480250ae20c2c0fe8c2b06961e841b48362804b2dfc000801d02fe0234068805b214900165bf90a5000200740bf808d032603441c180cf0212039c3f886c706ce0f64060811503be00142b881fd009a30ac07187a104520d8c012869709ba00cc37380fd0de63e4c5c88056803b347c045801b01c6429406880e7007e00041dd8117020a04dc088801d01ca0ef4014809305da0c4c05740298e2e1d8c34783a501561afc0a080cd03ea3a7a00ec01b01a2038c06390a518ce039c01f866507b203042c480e50dee007407e82c1054e254a00ec01b018e038c000817f007e03441dd811702220f6407284d701821bdc33c80e7026e04148528339003a15c403585750c8a050c11f80710e9e2f1c0d78e0f1322254c221844504b2044c620401d8cf210fc179807f0072338c4a986390c9a192c1898073071e2fc418481ad0815006e811803f000221840b24013931a321c6ae81888003347c00083d8801f0a2c78f80068003006c1dd8001001e00fc00e802901f2022c02981a30025014e61287090d1a2a747bf81a51896019c790829f028219cc70e401d8002003c61287090d1a00fc28a822d0c5e02ca00dc001001e005601f83bb01161c242c987f10d1a029c1d28e2504ea0d8c1f080cd03463262009c0810e1200a40098b3703b60a1c0538107074a3c8407740138e121a345ec80130e121a3471280532055003e007803f0002006c00e80e701a2429406383bb020a04dc049868f0ec6038c3228575002a035430281911d8a1e144c58745121213ac0da401598ce041407380d1214a038c2ba82a501ea19143b1809501161184041830b0d1e039c09b81a301e6326406b82dd031600542b4878500ce058403085ff061a0d2204ac68f0ec61b8404a8f6b0022411c1e687450282141c0af4093818e319c07380fd001a000c34082431326262c4af8bff058e072c0818209029e3c9415a84f30baa0a241af85da81131a044bd8979131a222c5ff8d09020617540a7401d801e00fc00083bb082a408c6b590f30152448c332808b01fe007404c8088803b448c202866501fe02643fb86fb160219140588093015e0e8400e40b18bfe18ac31783d5045a1a3c4b7401d8fb60504055801d0e9e10e47074099880a25ec4bc8985131a23545ff887906b20b4c121866704120d44120860711560e7c0b940958d1e3dac714409393862aec2208405028e21d421483a30fee17fc3648e0c810b00dc14b851f0a36229413e85908037003c00d80e701a242942b8807f133a0eec082843f1e3e038a029c62f17b1011656f86fb15a5009e3fb8385062226044bc83ff12ae2ffc66187a48037003c01f902321e610541e2807f015225ec4ce87f710c2448c5b586fb004d003e01f800100a61a3438480eb01ce319c06890a5010a218407b800f01c60414067832b0dde03d404980450035021602980eb01ce03442b8807f11be429404280cf007e0254071877b01ea1fc40008083133a0bcc63387090d1a2184082843f19be161c3c281d11c421b9a04ac0eb01ce03442b8807f133a24041fd82f3214a319c01f8665012a17fc18980d510c204140b180c5087e096c77e8b6b018641c43ca8f9a812b014c54e80eb01ce034403f88df214a0004384868d007e) (ReplayFast.packedGroup 6 0xde000803501b20a140028f7b0b42221c0a084af17e212847a186451ee2092c0e18ff7144d00d6000831305da3dea019cb7f005a35ac0008397083a001418280d914c21f644e081d1134e0a8c1f88c0b208e168444384af17e214cc14e8ff7049a1ff200bc029052a00141e18aeb15ea2ae430e856f0cd61c841c38151029219242c881ab044e0a5a008c001060a08ec00b8010805b2dfc0008005060a00ca008c2e5048a00441838034802f000411d827705721a74605876704a1001668f8005050a00dc0168d490072005c32b8091007a1c44664800100d203642e68f7b0fba1e0474f859d0bfe1df424e83f10802282200bc037050a005a01bc005050a0d9c016803700020c0c38882231fd63f6c2388479031a30e403c902e805b0014142802d1a92005c0208cc900090106000803d0072024432b80690b9a14ec06c87811ef63a7c7ca859d0bfe1df425783f10bd238340d9912712c500f60bb837502f5005e00282cb002d00e61dc8afc805b0a14002802d006f085400590610b5e0f741c58a86801700043ec8a610be20d4c005403380d235aa016cd6b16fe000418180690115008600082ed01b218cc0fc80090b350016002841480371c240138c2505da019c19b8032800b20fc6b5800100d60a1400d80050e12009c612806701b600e40108991131621d45ff87f7011614ec3bb802d1a923c7c1a780368043000401080ed07e2028201cc001000a006c6128709004e019c3a78e2503e2050401bc00111822dfa019c043000100b685e8a98803700b420e8033005a1074142801b1fee1fdc1c2897b0bfe25244c680ed1a5200e47d18ae9006e2bca01cc01b050a3fdc20e87f712f626340768d2912920e142ff8ad315ba00de51384af135900b60168d6a80670a1400d87f7006625ea016c001000a00b438d87110f3e1fb428a80b90f622824045911d170d00b60168d6a80673fdc4a4898d01da34a401983f515d22bcc575867b10cd00ce56e867b07a500b6000828500363fdc002802d0de6107401b80390a2a3e8c4c88b7f0116238446080d9075a01a40198e9f226e0bbc1738d49014a0cfc1028fd6805b01ac142801b1fee1fdc1c2897b12f218244a4898d17fe1eac0768d29005a3e8c891402d95ce2b440808407005900e6574870115e500de569870115b9006e6b58d1f21e60a1468f8037007a10743fb89790e3e001436383c5003601046a4803880371fdc4bc8bff003625ec4c68385024245ca020c5ff0016022a01ec0011a3e1c7c0028b130e2206fc28a8d490072262c891808b078a07047bd4039800a1b1c5ff8ba11e3e2b5c0208abe806f35ac0008037007a10743fb897917422ffc00287971a3e0bb401c8b7f0626015c7bd8639042e0cca01ec0051ad600043cb82ed007a35c43b480db066e167c7a186b5093a39240ea403d80021e5c34a87450e8e086c6f38781043a075403d82211ec2392201bc0051ad600043cb803d006e35c406d833705ad00de0008695006e1d1c10d89a70f0210bc06d826d00f500f600087970d2a00f4112404185f2111c1bc8265050100e613d8000806f0bb434a8065067a06f2013c0010d1a3542010c0ad1a962bc2005c00101b21f647bd85a1050612842644007a1060002002cd1f00160f8c000800b02b20a140698005004205ec03b853f0a760a640b882db133e23843bd800680430db4000400b800201c4142800500162d745738afd07ea00845678d4905f2108454c853f16c61a040ee8b230a7643da010cafd00422c8c302822f0de61bf40418a98804300041fa89eb0d4201b454c86fd009608bc4bd8981130a181c304898d10ee255c43c8fa30be229ec588804100fe00843e381a906c20d6c14b402185b20a4c123400b80e20a1400280271a92008456f8af5158e0fd417c80371636181478681dd1aa6262c475800b0e56087a01bc001161216e42e88a730a762a440238e7680430a140138d4900e200140108037008a0fd401c805d0fee01cc4c588ff1e1a3e8c52189c7157a2c7486c8f990c120be44ce8249173900e6000803707ea1a8438f853f0072012c53f8a8705f23c340eb898a808b0004002828500e2009c6a48021006e2adc028853f0f722b840228f9c806f00045688ab915d60be42b78421173a2a0c29f8af68043000414280271a9201c4002804f006e008402e87f70de601cc4c58fa314861d3c2ff83a503a60dca010c0010d4214fc02f87f7009a26044db89c3135e21dc01040378002013c0028061006e14ec88a40618002009c55b89bb009e0a146a48071000a14fc0438a8100be2b4c4bc8421032e1f345ff87d30faa0bec17e827f0f2608243b0404f80020a140138d49000a2b4455c82f908422a0c29d8cc4804f01c41428005004e2b7c19d800115ea01b4548805f1e6e2caa013c071050a00140278061004e020402e87f700961bcc0418a2f150e18146a94083800207dc49f80a30b6102060008005050a01c40278061004e2b5402881f7127e1c5c05185c8804f2b444df8af705c2009c37d8ae880c300040278071000a01b4040803700ba03243fb405d887e25ec4bc898500ba26345ff88791f46290c3908f250036330c7cc8521143900de038828513761ee457080871502260404486fd12ae1d643ab8ca1006d00e621f83f512f6261402e898d10f23c347d18a43138e)) (q (ReplayFast.packedGroup 6 0x3a2004c00500123392008c005008e015c1fa86a10e3e025c08880e509021f4c5218fa31d2a067c0a58012801300240748035011500260028019018e004407e90a5000600342b880090239006600290a50022000c0038085022215c4063805b01ea05ac223820d056e00141b383770042033a008c053000e1d8c347805b05da032c026809b09860c2404490408013001402b80470d0203543058fc50a92264c4c5895f17fe04341aa8261078e13dc27d8278800f00146728005008e015c07190a5001219142ba802b07860eec08280c7018219e42c4800701fa00340018067029e376c3048607133e26744a58955131a222c1608a33009204340818059116a232c0dc84f3122602dc25d86f900521aba003c00501c6429406086790022044400381a11e81001e00880070f0a022c00bc041008a005c823862b007a01b4714826f00be01fc03b4017808a01742d0814104ee1ad2003c005008e0304852811101c6010408486030076001c00b804f0f0a0fc41ea4017800a044402080c1008a001c027804b00720e42003c00500ae04148528367000e03d409f820719660d12008c041007e01a40454009800a031c01580090022003407180c101aa429400183d6802300446f84009808e001402b802b01c60f0c1dd8105018e030433c90a50b12002406780170222006437c899b04160e2407e800d000601e40308639029e00bc4cf819512960e6c0334061808e0014001800d01fa0bb40638679016a04ca017c14f016e267c465895517ce01d200bc005008e015c2c480e3005601041dd8105018e030433c90a500fa199400880fd001a000c00b813f041e1524267899d0a322634519802e802f0014023801701ca1bdc4e2806112a501f600290a50056038c01d8009800a030401a804502120024072823b039d01e6002804700ae031c0608679214a03f4006800300f211140ca86430a92055405b860d06e101e60028047214a000c00680fd018e030433c8079025e019c4c889930c82252c4af829717be040c48c8c4880f3011c02b860f0c1a06ec0d488cb052e190405b40778e9201f406e402b811600140238077022200fc33285710776041406090a501fe01e4071800b01aa29a40238057000a038c2b680c70df219e485283f9020a082c2b8806b0e3e00ac0b1901514861e4432689911326262c12980df05fe2474180850502d213e4259849a805700140238057018e1be433c90a507f2038c105899b0c2606a4015864d0c960a5a015c057008e001406386f90cf242941fc899b0c2605cc48b80e30ada01ac38f8b6b133e26742c6894b12aa037c74384db060200ac27c82c880f3011c0028105018e0444105843f07ea03d4161815711ca237c470879111da240c2878d3880ef00146728005077604142b8806b007e022c039c045010601a402e8e9f00f216742f4808680d7001402390a5001a000c80f4067800a011c85280fd0006333202bc00518cd011e00280e6805b011c0408c4b00ed00060168717000204e4625804700ad019600880e880ab0bb402d80cb013e025404080670b3d0046008803d008208ec13480108087010434a87f101320d74108401d803a053a00cc04105da006411d805100e60fa44d3805500860d3404e4005800a31ca01bc04500d6019401b805680d70244823809280cf0cf419b8057006e019a004c06b00120bb418f407188c201c204fc04105da1f92000c39900010276168800081371214000409993a2000204bc53f00010256270800081270cb4000409181420002047c5f10001023629d80008113389c00040878efa0002042c10f000101a603480008107173400040818efe000203fc7d9000101ee530800080f31e04000407793c20002039cf67000101c679e800080db3dcc000406b83fe0002030c96d0001017e070800080bb3dec000405788ea000202ac12d000101466058000809f3b1c000404d8cbe0002025c9c10001011e06d8000808b03640004043865e0002014c02903c501061828000807b106400040398836000201bc1f9000100b60fb8000802f0e540004007872e0002002c83f082a43cc0008005060a00b40038017006e017a00bc005005a005c01bcb7f1ad600ce000868d0e12354406c8c251816028200bc001006e0014182802d000e1a8414280390cae1fdc4c0897912ae2ffc00b80cb0066457c15d8645089d00ce00083050d1e08c46b489d0802f0a1432b87f712f22e845ff898112ae005c57589c7150e2bfc55e8b1b00660824335820d20be20ec3e982fd0bad005e2e28016807300041b5802c806f2dfc01a8d6a80670d04575400780020eb40fb8129000d005e01487f712f22ffc4bd890d131a248c43a828501fe00141e1856f0c0a0a348148f0d052a005c104826b006608dc18d87c703f6147c28d859104fa02746ef40338fee25ec4c6826b12f22ffc10490291e1a0a542b7860512460a3448680050786110c27187210109005e014897b131a40a478682950ade1814491828d12f22ffc4868875000a0f0c55c8af5002e0e1c335872100aa192414b88f5081d004618a8010805b10546b58001050a00b420e80330cae1fdc4bc8bff12f626344a48b7f000a036401c8f7b0b4200dc0a084af17e212847a18f71180500e600083050bfe411c09784191ee60a841378bb51d16155405c84ab02f9) (q (ReplayFast.packedGroup 4 0x23474f80330586076c38c85708013000c00a8000800f000c00d80008007022c68f8005008e015c1dd8105018242940038111000600d400483c3001603d409f82c301c628644cf899d11c22634445905f14660124465800f01fa00340b3812f19c6182430382fd036205cc01181e700de179a007c009000600d41dd80010f2e005a005c005008e011400087f100fe01ec03880e507e201440e88a9d0e0a18ac02185a1001a12bc1264009800a011c02b8003006a0eec8528105018215c41fa843f001203d40b580e30c8a338c50c9015202e19ec33e867f133a1d74476802480130eec0054007800a011c0418003006a01cc034805d001a059c177806280070eec07440019a3e00146728005001e002400390a5018e0004088801101fa000c34080bd01c90046002800f000e1a3c3b180e501c600442dd8037019d004600282ce801f001407181a7000a15c400390a5018e004c0078105087e337c4cf899d12aa2634476806b0022038a009c0050ae2002400390a50006025c088800f020a10fc0718f1f133e022c470808f02ad003e002800701c60014072800f006100261ec8005008e00240718007214a031c17680010222004c00c80fd001a1a04072848112a6255c4d0801c8033001c004805500c9004e00280070012015485280030176) (ReplayFast.packedGroup 1 0x14672803f109e001400180010e12009c01f80e3000e0eec08280e5005a429400480f51432267c470801f019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455142 : (runProg 6 (evenMask 217) (s2455142,get4 s2455142 0) p2455142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h100 h107 h120 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455142 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3102 u108 108) u122 122),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z3954,Z896,Z896⟩,Z1492,Z2330⟩,⟨⟨(R u71 Z311 71),Z3375,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4034,Z1057,Z1057⟩,(R Z1611 u64 64),(R u57 Z2499 57)⟩,⟨⟨Z528,Z3615,Z528,Z528⟩,⟨(R u57 Z1235 57),(R (R Z4103 u100 100) u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1884,Z2661⟩,⟨⟨(R u71 Z717 71),Z3862,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1388,(R u121 Z2098 121),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3183 u58 58),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3973,Z931,Z931⟩,Z1517,Z2360⟩,⟨⟨(R u1 Z377 1),Z3434,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),(R Z4051 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1675 65),Z2541⟩,⟨⟨Z587,Z3690,Z587,Z587⟩,⟨(R Z1293 u58 58),Z4121,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1925 6),Z2701⟩,⟨⟨Z769,Z3884,Z769,Z769⟩,Z1409,(R (R Z2169 u108 108) u122 122),(R u120 Z2838 120)⟩⟩,⟨⟨⟨Z161,Z3257,Z161,Z161⟩,⟨Z974,Z3993,Z974,Z974⟩,Z1541,Z2390⟩,⟨⟨Z433,Z3512,Z433,Z433⟩,⟨(R u71 Z1142 71),Z4068,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,(R Z2591 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3762,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1345 u59 59),Z4140,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1971 7),Z2742⟩,⟨⟨(R u65 Z826 65),Z3914,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1427,(R u44 Z2235 44),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 (R u120 Z3310 120) 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4017,Z1022,Z1022⟩,Z1572,(R Z2433 u107 107)⟩,⟨⟨Z472,Z3575,Z472,Z472⟩,⟨(R u120 Z1196 120),Z4085,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R (R Z1796 u100 100) u107 107),Z2629⟩,⟨⟨(R u70 Z673 70),Z3810,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1372,Z4160,Z1372,Z1372⟩,(R Z2034 u56 56),(R Z2777 u56 56)⟩,⟨⟨Z863,Z3930,Z863,Z863⟩,Z1466,Z2300,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3112 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3958,Z902,Z902⟩,Z1497,Z2339⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3382,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),(R Z4038 u107 107),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u128 Z1620 128),(R u57 Z2506 57)⟩,⟨⟨Z554,Z3620,Z554,Z554⟩,⟨(R u121 Z1252 121),(R Z4107 u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1892,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z726 71),Z3868,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1392,Z2117,Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z3978,Z939,Z939⟩,Z1523,Z2365⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z4055,Z1105,Z1105⟩,(R u65 Z1682 65),(R Z2562 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3718,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1306,(R Z4125 u107 107),Z1306,Z1306⟩,(R u70 Z1941 70),Z2712⟩,⟨⟨Z786,Z3897,Z786,Z786⟩,Z1413,(R Z2196 u59 59),Z2844⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 (R u120 Z3295 120) 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z3997,Z979,Z979⟩,Z1549,Z2398⟩,⟨⟨Z443,Z3522,Z443,Z443⟩,⟨(R u71 Z1150 71),Z4072,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1742 u100 100),Z2601⟩,⟨⟨(R u6 Z641 6),Z3776,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1350,Z4145,Z1350,Z1350⟩,(R u7 Z1977 7),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3918,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1450,(R u44 Z2239 44),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3319,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,Z4021,Z1034,Z1034⟩,Z1579,(R u44 Z2448 44)⟩,⟨⟨Z490,Z3585,Z490,Z490⟩,⟨(R u120 Z1204 120),(R Z4090 u100 100),(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1822,Z2642⟩,⟨⟨(R u70 Z679 70),Z3823,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1376,Z4167,Z1376,Z1376⟩,(R Z2059 u100 100),(R u120 Z2783 120)⟩,⟨⟨Z873,Z3936,Z873,Z873⟩,(R Z1477 u125 125),Z2304,(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3122 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z3963,Z916,Z916⟩,Z1505,Z2346⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3388,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z4042,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1634,(R u121 Z2522 121)⟩,⟨⟨Z574,Z3635,Z574,Z574⟩,⟨(R u121 Z1260 121),(R Z4112 u100 100),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1902 u69 69),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z732 71),Z3876,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1400,(R Z2142 u58 58),Z2823⟩⟩,⟨⟨⟨Z88,(R (R Z3233 u59 59) u64 64),Z88,Z88⟩,⟨Z948,Z3983,Z948,Z948⟩,Z1529,Z2372⟩,⟨⟨(R u65 Z408 65),Z3488,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),Z4060,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1696,(R Z2567 u58 58)⟩,⟨⟨Z612,Z3737,Z612,Z612⟩,⟨(R Z1318 u122 122),(R Z4130 u107 107),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1949 70),Z2725⟩,⟨⟨(R u1 Z798 1),Z3906,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1417,(R u44 Z2227 44),Z2849⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u128 (R u120 Z3299 120) 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z998,Z4003,Z998,Z998⟩,Z1555,Z2410⟩,⟨⟨Z454,Z3550,Z454,Z454⟩,⟨(R u71 Z1156 71),Z4077,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1746,Z2613⟩,⟨⟨(R u6 Z650 6),Z3784,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1357,Z4150,Z1357,Z1357⟩,(R u71 Z1997 71),Z2758⟩,⟨⟨Z845,Z3922,Z845,Z845⟩,Z1454,(R u44 Z2243 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3325,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z4025,Z1041,Z1041⟩,Z1584,(R u128 Z2471 128)⟩,⟨⟨Z503,Z3596,Z503,Z503⟩,⟨(R u57 Z1220 57),Z4094,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1866,Z2646⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1380,(R u57 Z2072 57),Z2787⟩,⟨⟨Z880,Z3944,Z880,Z880⟩,Z1481,Z2315,(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3178,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3967,Z925,Z925⟩,Z1512,Z2356⟩,⟨⟨Z368,Z3415,Z368,Z368⟩,⟨(R u70 Z1089 70),Z4047,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1653 1),(R u121 Z2529 121)⟩,⟨⟨(R Z578 u108 108),Z3663,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1274,Z4116,Z1274,Z1274⟩,(R u6 Z1914 6),Z2688⟩,⟨⟨Z755,Z3880,Z755,Z755⟩,Z1405,(R Z2165 u108 108),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3243 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3987,Z952,Z952⟩,Z1534,Z2382⟩,⟨⟨Z417,Z3501,Z417,Z417⟩,⟨(R u7 Z1127 7),Z4064,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1710,Z2579⟩,⟨⟨Z619,Z3749,Z619,Z619⟩,⟨Z1322,Z4135,Z1322,Z1322⟩,Z1958,Z2733⟩,⟨⟨(R u1 Z809 1),Z3910,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1422,(R u44 Z2231 44),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 (R u120 Z3305 120) 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4011,Z1002,Z1002⟩,Z1564,Z2422⟩,⟨⟨Z463,Z3568,Z463,Z463⟩,⟨Z1174,Z4081,Z1174,Z1174⟩,Z1760,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3792,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1368,Z4155,Z1368,Z1368⟩,(R u71 Z2003 71),Z2762⟩,⟨⟨Z854,Z3926,Z854,Z854⟩,Z1459,Z2283,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3339,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4030,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1589,(R u57 Z2490 57)⟩,⟨⟨(R Z524 u107 107),Z3603,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u57 Z1229 57),Z4099,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1876 u5 5),Z2651⟩,⟨⟨(R u7 Z703 7),Z3858,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1384,(R u57 Z2080 57),(R u120 Z2792 120)⟩,⟨⟨Z889,Z3950,Z889,Z889⟩,Z1487,(R Z2326 u125 125),(R u128 Z3083 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3106 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R Z3955 u100 100),Z897,Z897⟩,Z1493,Z2332⟩,⟨⟨(R u71 Z312 71),Z3376,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z4035,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1612 u64 64),(R u57 Z2502 57)⟩,⟨⟨(R u44 Z540 44),Z3616,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1246 121),(R Z4104 u100 100),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1886,Z2662⟩,⟨⟨(R u71 Z720 71),Z3863,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1389,(R u121 Z2100 121),Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z3974,Z933,Z933⟩,Z1518,Z2361⟩,⟨⟨(R u1 Z379 1),Z3441,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4052,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1676 65),Z2542⟩,⟨⟨Z590,Z3708,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4122,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1935 70),Z2703⟩,⟨⟨Z772,Z3885,Z772,Z772⟩,Z1410,(R u44 Z2175 44),(R u120 Z2839 120)⟩⟩,⟨⟨⟨Z188,(R Z3263 u125 125),Z188,Z188⟩,⟨Z975,Z3994,Z975,Z975⟩,Z1543,Z2392⟩,⟨⟨Z437,Z3515,Z437,Z437⟩,⟨(R u71 Z1144 71),Z4069,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,(R Z2592 u122 122)⟩,⟨⟨Z633,Z3763,Z633,Z633⟩,⟨(R Z1346 u59 59),Z4141,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1973 7),Z2745⟩,⟨⟨(R u65 Z828 65),(R Z3915 u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1428,(R u44 Z2236 44),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3313 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4018,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1573,(R Z2434 u107 107)⟩,⟨⟨Z474,Z3577,Z474,Z474⟩,⟨(R u120 Z1198 120),Z4087,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R (R Z1797 u100 100) u107 107),Z2630⟩,⟨⟨(R u70 Z674 70),Z3811,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1373,Z4161,Z1373,Z1373⟩,(R u120 Z2040 120),(R u120 Z2780 120)⟩,⟨⟨Z866,Z3933,Z866,Z866⟩,Z1468,Z2301,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3116 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,(R Z3959 u107 107),Z905,Z905⟩,Z1499,Z2341⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3384,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z4039,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u128 Z1622 128),Z2511⟩,⟨⟨Z555,Z3623,Z555,Z555⟩,⟨(R u121 Z1255 121),(R Z4108 u100 100),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1895,Z2675⟩,⟨⟨(R u71 Z727 71),Z3873,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1393,Z2124,Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3211,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z3979,Z942,Z942⟩,Z1525,Z2366⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4056,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1685 65),(R Z2563 u58 58)⟩,⟨⟨Z607,Z3719,Z607,Z607⟩,⟨Z1307,(R Z4126 u107 107),Z1307,Z1307⟩,(R u70 Z1944 70),Z2713⟩,⟨⟨Z789,Z3901,Z789,Z789⟩,Z1414,(R u44 Z2224 44),Z2845⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 Z3296 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z981,Z3999,Z981,Z981⟩,Z1550,Z2399⟩,⟨⟨Z450,Z3524,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4074,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1743 u100 100),Z2606⟩,⟨⟨(R u6 Z642 6),Z3778,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1354,Z4146,Z1354,Z1354⟩,(R u7 Z1978 7),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z835 65),(R Z3919 u107 107),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1451,(R u44 Z2240 44),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3320,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,(R Z4022 u107 107),Z1035,Z1035⟩,Z1581,(R Z2459 u64 64)⟩,⟨⟨Z493,Z3589,Z493,Z493⟩,⟨(R u120 Z1207 120),Z4091,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1852,Z2643⟩,⟨⟨Z682,Z3824,Z682,Z682⟩,Z1377,Z2064,Z2784⟩,⟨⟨Z875,Z3937,Z875,Z875⟩,(R Z1478 u125 125),Z2306,(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3123 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z3964,Z919,Z919⟩,Z1508,Z2348⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3390,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z4043,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,(R u121 Z2523 121)⟩,⟨⟨(R Z575 u108 108),Z3641,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1261 121),(R Z4113 u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1905,Z2682⟩,⟨⟨Z735,Z3877,Z735,Z735⟩,Z1402,Z2148,Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3234 u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z949,Z3984,Z949,Z949⟩,Z1530,Z2374⟩,⟨⟨(R u65 Z409 65),Z3491,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1122 7),Z4061,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1701,Z2570⟩,⟨⟨Z613,Z3739,Z613,Z613⟩,⟨(R Z1319 u122 122),(R Z4131 u107 107),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1950 70),Z2726⟩,⟨⟨(R u1 Z802 1),Z3907,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1419,(R u44 Z2228 44),(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 (R u120 Z3301 120) 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z4005,Z999,Z999⟩,Z1561,Z2411⟩,⟨⟨Z457,Z3563,Z457,Z457⟩,⟨Z1158,(R Z4078 u100 100),Z1158,Z1158⟩,Z1749,(R Z2615 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3786,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1358,Z4151,Z1358,Z1358⟩,(R u71 Z1999 71),Z2759⟩,⟨⟨Z847,Z3923,Z847,Z847⟩,Z1455,Z2276,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3328,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z4026,Z1043,Z1043⟩,Z1585,(R u128 Z2475 128)⟩,⟨⟨Z506,Z3598,Z506,Z506⟩,⟨(R u57 Z1223 57),Z4095,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,Z2647⟩,⟨⟨(R u7 Z695 7),Z3837,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1381,(R u57 Z2074 57),Z2788⟩,⟨⟨Z882,Z3946,Z882,Z882⟩,Z1482,Z2317,(R Z3050 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3179 u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3968,Z926,Z926⟩,Z1513,Z2357⟩,⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4048,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1661,(R u121 Z2531 121)⟩,⟨⟨(R Z579 u108 108),Z3668,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1280,Z4117,Z1280,Z1280⟩,(R u6 Z1915 6),(R u120 Z2691 120)⟩,⟨⟨Z758,Z3881,Z758,Z758⟩,Z1406,(R (R Z2166 u108 108) u122 122),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3245 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z964,Z3989,Z964,Z964⟩,Z1535,Z2383⟩,⟨⟨Z421,Z3505,Z421,Z421⟩,⟨(R u7 Z1129 7),(R Z4065 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1715,Z2583⟩,⟨⟨Z622,Z3754,Z622,Z622⟩,⟨Z1333,Z4137,Z1333,Z1333⟩,(R u7 Z1962 7),Z2736⟩,⟨⟨(R u1 Z811 1),Z3911,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1423,(R u44 Z2232 44),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 (R u120 Z3307 120) 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,Z4013,Z1003,Z1003⟩,Z1565,Z2424⟩,⟨⟨Z466,Z3570,Z466,Z466⟩,⟨(R Z1186 u56 56),Z4082,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1763,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3801,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1369,Z4156,Z1369,Z1369⟩,(R u71 Z2004 71),Z2770⟩,⟨⟨Z856,Z3927,Z856,Z856⟩,Z1460,Z2287,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3341,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z4031,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1601,(R u57 Z2493 57)⟩,⟨⟨(R Z525 u107 107),Z3610,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1231 57),Z4100,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1880,Z2655⟩,⟨⟨(R u7 Z704 7),Z3859,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1385,(R u57 Z2081 57),(R u120 Z2793 120)⟩,⟨⟨Z892,Z3951,Z892,Z892⟩,Z1488,(R Z2327 u125 125),(R u128 Z3085 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3110 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,(R Z3956 u100 100),Z898,Z898⟩,Z1494,Z2335⟩,⟨⟨(R u71 Z313 71),Z3378,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),(R Z4036 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1613 u64 64),(R u57 Z2503 57)⟩,⟨⟨(R u44 Z543 44),Z3617,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u121 Z1249 121),(R Z4105 u100 100),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,Z2663⟩,⟨⟨(R u71 Z721 71),Z3864,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1390,(R u121 Z2107 121),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3199 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3975,Z935,Z935⟩,Z1519,Z2362⟩,⟨⟨(R u1 Z383 1),Z3443,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),(R Z4053 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),Z2548⟩,⟨⟨Z599,Z3710,Z599,Z599⟩,⟨(R Z1295 u58 58),(R Z4123 u107 107),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1938 70),Z2704⟩,⟨⟨Z778,Z3886,Z778,Z778⟩,Z1411,(R u44 Z2177 44),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u128 Z3291 128),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z976,(R Z3995 u107 107),Z976,Z976⟩,Z1544,Z2394⟩,⟨⟨Z440,Z3517,Z440,Z440⟩,⟨(R u71 Z1146 71),Z4070,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1736,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3771,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1347 u59 59),Z4142,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1974 7),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z830 65),(R Z3916 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1430,(R u44 Z2237 44),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3317,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4019,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1575,Z2435⟩,⟨⟨Z480,Z3579,Z480,Z480⟩,⟨Z1200,Z4088,Z1200,Z1200⟩,(R u44 Z1801 44),Z2639⟩,⟨⟨(R u70 Z676 70),Z3816,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1374,Z4165,Z1374,Z1374⟩,(R u120 Z2045 120),(R u120 Z2781 120)⟩,⟨⟨Z868,Z3934,Z868,Z868⟩,Z1471,Z2302,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3117 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R Z3960 u107 107),Z907,Z907⟩,Z1500,Z2343⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3385,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z4040,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u128 Z1626 128),(R u121 Z2516 121)⟩,⟨⟨Z559,Z3627,Z559,Z559⟩,⟨(R u121 Z1257 121),(R Z4110 u100 100),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨(R u71 Z729 71),Z3874,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1394,(R u44 Z2128 44),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3231,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z3981,Z945,Z945⟩,Z1526,Z2367⟩,⟨⟨(R u65 Z403 65),Z3470,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z4057,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1687,(R Z2565 u58 58)⟩,⟨⟨Z609,Z3733,Z609,Z609⟩,⟨Z1312,(R Z4127 u107 107),Z1312,Z1312⟩,(R u70 Z1946 70),Z2721⟩,⟨⟨Z792,Z3904,Z792,Z792⟩,Z1415,(R u44 Z2225 44),Z2846⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z3297 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z982,Z4000,Z982,Z982⟩,Z1552,Z2401⟩,⟨⟨Z451,Z3545,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4075,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1744,Z2607⟩,⟨⟨(R u6 Z644 6),Z3780,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1355,Z4147,Z1355,Z1355⟩,(R u71 Z1988 71),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z837 65),(R Z3920 u107 107),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1452,(R u44 Z2241 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3321,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,Z4023,Z1037,Z1037⟩,Z1582,(R u128 Z2464 128)⟩,⟨⟨Z496,Z3591,Z496,Z496⟩,⟨Z1210,(R Z4092 u107 107),Z1210,Z1210⟩,Z1860,Z2644⟩,⟨⟨Z686,Z3830,Z686,Z686⟩,Z1378,(R u57 Z2067 57),Z2785⟩,⟨⟨Z876,Z3938,Z876,Z876⟩,(R Z1479 u125 125),Z2309,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3124 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z3965,Z921,Z921⟩,Z1509,Z2351⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3412,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z4045,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1647 1),(R u121 Z2525 121)⟩,⟨⟨(R Z576 u108 108),Z3654,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1263,Z4114,Z1263,Z1263⟩,(R u6 Z1909 6),(R u120 Z2684 120)⟩,⟨⟨Z745,Z3878,Z745,Z745⟩,Z1403,Z2161,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z3985,Z950,Z950⟩,Z1531,Z2379⟩,⟨⟨(R u65 Z411 65),Z3495,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1124 7),Z4062,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1705,Z2573⟩,⟨⟨Z616,Z3742,Z616,Z616⟩,⟨(R Z1320 u122 122),Z4132,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1951 70),Z2729⟩,⟨⟨(R u1 Z804 1),Z3908,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1420,(R u44 Z2229 44),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3303 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z4009,Z1000,Z1000⟩,Z1562,Z2412⟩,⟨⟨Z459,Z3564,Z459,Z459⟩,⟨Z1163,Z4079,Z1163,Z1163⟩,Z1752,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3787,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1366,Z4152,Z1366,Z1366⟩,(R u71 Z2000 71),Z2760⟩,⟨⟨Z849,Z3924,Z849,Z849⟩,Z1456,Z2278,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3333,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z4027,Z1045,Z1045⟩,Z1586,(R Z2483 u108 108)⟩,⟨⟨Z512,Z3599,Z512,Z512⟩,⟨(R u57 Z1225 57),Z4096,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),Z2649⟩,⟨⟨(R u7 Z700 7),Z3839,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1382,(R u57 Z2076 57),(R u120 Z2790 120)⟩,⟨⟨Z884,Z3948,Z884,Z884⟩,Z1485,(R Z2323 u125 125),Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3180 u58 58) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3969,Z928,Z928⟩,Z1514,Z2358⟩,⟨⟨(R u1 Z373 1),Z3418,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z4049,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1670 65),(R u121 Z2532 121)⟩,⟨⟨Z580,Z3670,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4118,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1923 6),(R Z2697 u100 100)⟩,⟨⟨Z761,Z3882,Z761,Z761⟩,Z1407,(R (R Z2167 u108 108) u122 122),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z3247 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,(R Z3991 u100 100),Z972,Z972⟩,Z1537,Z2385⟩,⟨⟨Z424,Z3509,Z424,Z424⟩,⟨(R u7 Z1130 7),Z4066,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1716,(R Z2588 u122 122)⟩,⟨⟨Z625,Z3756,Z625,Z625⟩,⟨Z1336,Z4138,Z1336,Z1336⟩,(R u7 Z1967 7),Z2738⟩,⟨⟨(R u65 Z821 65),Z3912,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1424,(R u44 Z2233 44),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u128 (R u120 Z3308 120) 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z4015,Z1004,Z1004⟩,Z1566,(R Z2429 u107 107)⟩,⟨⟨Z468,Z3572,Z468,Z468⟩,⟨(R Z1187 u56 56),Z4083,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1784,Z2625⟩,⟨⟨(R u70 Z668 70),Z3803,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1370,Z4157,Z1370,Z1370⟩,Z2005,Z2771⟩,⟨⟨Z858,Z3928,Z858,Z858⟩,Z1462,Z2297,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3372,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1055 u69 69),Z4032,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1609 u64 64),(R u57 Z2496 57)⟩,⟨⟨(R Z526 u107 107),Z3613,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1232 57),Z4101,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1881,Z2656⟩,⟨⟨(R u7 Z706 7),Z3860,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1386,(R u57 Z2083 57),(R u120 Z2794 120)⟩,⟨⟨Z894,Z3952,Z894,Z894⟩,Z1490,(R Z2328 u125 125),Z3087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3111 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z900,Z3957,Z900,Z900⟩,Z1496,Z2337⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3380,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z4037,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u128 Z1617 128),(R u57 Z2505 57)⟩,⟨⟨Z548,Z3619,Z548,Z548⟩,⟨(R u121 Z1251 121),(R Z4106 u100 100),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1890,Z2667⟩,⟨⟨(R u71 Z723 71),Z3866,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1391,(R u121 Z2109 121),Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3200 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3976,Z937,Z937⟩,Z1522,Z2363⟩,⟨⟨(R u1 Z386 1),Z3445,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4054,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1681 65),Z2554⟩,⟨⟨(R Z601 u5 5),Z3716,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1303,(R Z4124 u107 107),Z1303,Z1303⟩,(R u70 Z1940 70),Z2707⟩,⟨⟨Z784,Z3896,Z784,Z784⟩,Z1412,Z2183,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u128 (R u120 Z3292 120) 128),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z977,(R Z3996 u107 107),Z977,Z977⟩,Z1547,Z2396⟩,⟨⟨Z442,Z3519,Z442,Z442⟩,⟨(R u71 Z1148 71),Z4071,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1741 u100 100),Z2594⟩,⟨⟨(R u6 Z638 6),Z3775,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1348 u59 59),Z4144,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1976 7),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3917,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1439,(R u44 Z2238 44),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3318,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,(R Z4020 u100 100),Z1032,Z1032⟩,Z1576,(R u44 Z2436 44)⟩,⟨⟨Z484,Z3582,Z484,Z484⟩,⟨(R u120 Z1202 120),Z4089,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u44 Z1810 44),Z2641⟩,⟨⟨(R u70 Z677 70),Z3817,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,Z4166,Z1375,Z1375⟩,(R u120 Z2051 120),(R u120 Z2782 120)⟩,⟨⟨Z872,Z3935,Z872,Z872⟩,(R Z1476 u125 125),Z2303,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3118 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z3962,Z913,Z913⟩,Z1502,Z2345⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3386,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),Z4041,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1629 128),(R u121 Z2519 121)⟩,⟨⟨Z564,Z3633,Z564,Z564⟩,⟨(R u121 Z1258 121),(R Z4111 u100 100),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1901 u69 69),(R u120 Z2678 120)⟩,⟨⟨(R u71 Z730 71),Z3875,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1395,(R u44 Z2130 44),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3232 u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z3982,Z947,Z947⟩,Z1528,Z2368⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4058,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1693,(R Z2566 u58 58)⟩,⟨⟨Z610,Z3735,Z610,Z610⟩,⟨(R Z1317 u122 122),(R Z4129 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1947 70),Z2722⟩,⟨⟨(R u1 Z795 1),Z3905,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1416,(R u44 Z2226 44),Z2847⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u128 (R u120 Z3298 120) 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z993,Z4001,Z993,Z993⟩,Z1553,Z2404⟩,⟨⟨Z453,Z3548,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4076,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1745 u100 100),Z2610⟩,⟨⟨(R u6 Z648 6),Z3783,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1356,Z4148,Z1356,Z1356⟩,(R u71 Z1991 71),Z2753⟩,⟨⟨Z840,Z3921,Z840,Z840⟩,Z1453,(R u44 Z2242 44),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3323,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4024,Z1039,Z1039⟩,Z1583,(R u128 Z2469 128)⟩,⟨⟨Z501,Z3593,Z501,Z501⟩,⟨Z1216,Z4093,Z1216,Z1216⟩,Z1863,Z2645⟩,⟨⟨(R u7 Z688 7),Z3833,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1379,(R u57 Z2070 57),Z2786⟩,⟨⟨Z878,Z3941,Z878,Z878⟩,(R Z1480 u125 125),Z2311,(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3158,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z3966,Z924,Z924⟩,Z1510,Z2355⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3413,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z4046,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1649 1),(R u121 Z2528 121)⟩,⟨⟨(R Z577 u108 108),Z3661,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1269,Z4115,Z1269,Z1269⟩,(R u6 Z1912 6),(R u120 Z2686 120)⟩,⟨⟨Z749,Z3879,Z749,Z749⟩,Z1404,(R (R Z2164 u108 108) u122 122),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3237 u59 59),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3986,Z951,Z951⟩,Z1533,Z2381⟩,⟨⟨(R u65 Z412 65),Z3498,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1126 7),Z4063,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1707,Z2577⟩,⟨⟨Z618,Z3746,Z618,Z618⟩,⟨(R Z1321 u122 122),Z4133,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1952,Z2730⟩,⟨⟨(R u1 Z806 1),Z3909,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1421,(R u44 Z2230 44),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 (R u120 Z3304 120) 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4010,Z1001,Z1001⟩,Z1563,Z2416⟩,⟨⟨Z460,Z3566,Z460,Z460⟩,⟨Z1168,(R Z4080 u107 107),Z1168,Z1168⟩,Z1754,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3789,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1367,Z4153,Z1367,Z1367⟩,(R u71 Z2002 71),Z2761⟩,⟨⟨Z850,Z3925,Z850,Z850⟩,Z1457,Z2280,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3335,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z4029,Z1048,Z1048⟩,Z1587,Z2488⟩,⟨⟨(R Z522 u107 107),Z3602,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1226 57),Z4097,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),Z2650⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1383,(R u57 Z2078 57),(R u120 Z2791 120)⟩,⟨⟨Z886,Z3949,Z886,Z886⟩,Z1486,(R Z2325 u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3181 u58 58) u64 64),Z35,Z35⟩,⟨Z929,Z3970,Z929,Z929⟩,Z1516,Z2359⟩,⟨⟨(R u1 Z376 1),Z3425,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4050,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1673 65),Z2537⟩,⟨⟨Z583,Z3689,Z583,Z583⟩,⟨(R Z1292 u58 58),Z4120,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1924 6),Z2700⟩,⟨⟨Z766,Z3883,Z766,Z766⟩,Z1408,(R Z2168 u122 122),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3256,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R Z3992 u100 100),Z973,Z973⟩,Z1538,Z2388⟩,⟨⟨Z431,Z3510,Z431,Z431⟩,⟨(R u71 Z1139 71),(R Z4067 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,(R Z2589 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3757,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1344 u59 59),Z4139,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1968 7),Z2739⟩,⟨⟨(R u65 Z824 65),Z3913,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1426,(R u44 Z2234 44),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u128 Z3309 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,Z4016,Z1019,Z1019⟩,Z1571,(R Z2431 u107 107)⟩,⟨⟨Z469,Z3574,Z469,Z469⟩,⟨(R u120 Z1193 120),Z4084,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R (R Z1794 u100 100) u107 107),Z2626⟩,⟨⟨(R u70 Z670 70),Z3806,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1371,Z4159,Z1371,Z1371⟩,Z2011,(R Z2776 u56 56)⟩,⟨⟨Z860,Z3929,Z860,Z860⟩,Z1465,Z2299,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3373,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z4033,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1610 u64 64),(R u57 Z2497 57)⟩,⟨⟨Z527,Z3614,Z527,Z527⟩,⟨(R u57 Z1234 57),(R Z4102 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1883,Z2657⟩,⟨⟨(R u71 Z714 71),Z3861,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1387,(R u121 Z2096 121),Z2796⟩,⟨⟨Z895,Z3953,Z895,Z895⟩,Z1491,Z2329,(R u128 Z3096 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455142 ok2455142)
