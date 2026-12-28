import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1866923 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 125908377247941) (lf 140203773386943) (lf 9518817198302440767492)) (node (lf 981871590655615122) (lf 5704851481) (lf 3424627) (lf 981871590655615122)) (node (lf 11879686315) (lf 128108474179749) (lf 15033171992) (lf 11879686315)) (node (lf 31339772715033) (lf 139104127590573) (lf 128657088397396) (lf 31339772715033))) (node (node (lf 1613957) (lf 981897982156300482) (lf 8389599329) (lf 1613957)) (node (lf 14966579355) (lf 139103053766869) (lf 12483338298) (lf 14966579355)) (node (lf 16040452263) (lf 1908841) (lf 128654135607336) (lf 16040452263)) (node (lf 105015911276715) (lf 131407411994831) (lf 138553095848026) (lf 105015911276715))) (node (node (lf 1433759) (lf 16040714443) (lf 3490067) (lf 1433759)) (node (lf 125905692598437) (lf 140202833862815) (lf 11275395112) (lf 125905692598437)) (node (lf 12148170899) (lf 132506789388457) (lf 116560447045686) (lf 12148170899)) (node (lf 139100906021037) (lf 1085498367919390896) (lf 139653412798566) (lf 139100906021037))) (node (node (lf 83418980732527781374738436) (lf 14295793812) (lf 3514795) (lf 83418980732527781374738436)) (node (lf 1384489) (lf 15504023779) (lf 16912539772) (lf 1384489)) (node (lf 846776247694688404) (lf 68727060930667) (lf 14227767368) (lf 846776247694688404)) (node (lf 140200551833759) (lf 7986798679) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 1204359) (lf 8412670172895966150788) (lf 140203706269886) (lf 1204359)) (node (lf 14832345243) (lf 122610379350219) (lf 3187075) (lf 14832345243)) (node (lf 12684992677) (lf 1062975421309026468) (lf 16107044888) (lf 12684992677)) (node (lf 3825541145) (lf 9298240007368015970476) (lf 139652204838996) (lf 3825541145))) (node (node (lf 1368199) (lf 14832738507) (lf 1024097) (lf 1368199)) (node (lf 11476967587) (lf 123709890928845) (lf 1089622) (lf 11476967587)) (node (lf 97318524526761) (lf 62129454243881) (lf 100067638165556) (lf 97318524526761)) (node (lf 855787295844221098) (lf 140203773452495) (lf 131956428636256) (lf 855787295844221098))) (node (node (lf 1319057) (lf 1008921229322190992) (lf 3375413) (lf 1319057)) (node (lf 8412490009117514285188) (lf 123710025212113) (lf 1105992) (lf 8412490009117514285188)) (node (lf 12550824099) (lf 1080992019110461608) (lf 126456051843126) (lf 12550824099)) (node (lf 851282596235411612) (lf 679987) (lf 136355548954736) (lf 851282596235411612))) (node (node (lf 810733704834072708) (lf 5839167561) (lf 3457381) (lf 810733704834072708)) (node (lf 128105521160357) (lf 15772475619) (lf 1187912) (lf 128105521160357)) (node (lf 93696104703966975552176150) (lf 132507057873125) (lf 15301640264) (lf 93696104703966975552176150)) (node (lf 1144019321196232862) (lf 16712007864) (lf 1144019321196232862) (lf 1144019321196232862)))) (node (node (node (lf 1597587) (lf 40136939708425) (lf 8523849825) (lf 1597587)) (node (lf 12684861589) (lf 999920078253801626) (lf 3383707) (lf 12684861589)) (node (lf 11879702699) (lf 108203214755541699262988326) (lf 98967321215016) (lf 11879702699)) (node (lf 101717040857256) (lf 69826572574823) (lf 15435874390) (lf 101717040857256))) (node (node (lf 9887797121271134814212) (lf 15906513101) (lf 925793) (lf 9887797121271134814212)) (node (lf 8338730055520019054755) (lf 139103322218653) (lf 15436128358) (lf 8338730055520019054755)) (node (lf 1466419) (lf 57731139051561) (lf 12080300084) (lf 1466419)) (node (lf 855786745484361882) (lf 9372026984762097385646) (lf 126459138850916) (lf 855786745484361882))) (node (node (lf 10134659219) (lf 6107619411) (lf 3522869) (lf 10134659219)) (node (lf 88859811120685952352403462) (lf 123709957996704) (lf 1106006) (lf 88859811120685952352403462)) (node (lf 93091568025198314593337380) (lf 131407411765419) (lf 139650191573046) (lf 93091568025198314593337380)) (node (lf 1564735) (lf 8389566565) (lf 139654620758136) (lf 1564735))) (node (node (lf 86871553228934) (lf 8120967255) (lf 3457383) (lf 86871553228934)) (node (lf 102816082665643) (lf 15772442787) (lf 11274616856) (lf 102816082665643)) (node (lf 828762948696850582) (lf 139104127639781) (lf 16643981384) (lf 828762948696850582)) (node (lf 15235326147) (lf 14020088509751603462204) (lf 15235326147) (lf 15235326147)))) (node (node (node (lf 303109) (lf 129207314784459) (lf 1040505) (lf 303109)) (node (lf 12819112095) (lf 123709890978005) (lf 1089560) (lf 12819112095)) (node (lf 11745452199) (lf 1071984270166999206) (lf 119858042454056) (lf 11745452199)) (node (lf 105016045559963) (lf 140203907735783) (lf 16912449622) (lf 105016045559963))) (node (node (lf 918828892453732484) (lf 14966989007) (lf 3416479) (lf 918828892453732484)) (node (lf 55528894308389) (lf 123710025195727) (lf 16912523388) (lf 55528894308389)) (node (lf 3959873587) (lf 136905372803303) (lf 131953475846196) (lf 3959873587)) (node (lf 68723570860085) (lf 132507057856721) (lf 139653278580836) (lf 68723570860085))) (node (node (lf 12013756563) (lf 6107586579) (lf 3473719) (lf 12013756563)) (node (lf 127005875364007) (lf 7181475939) (lf 15436144742) (lf 127005875364007)) (node (lf 103916265447573) (lf 1062978719843958954) (lf 125356808634426) (lf 103916265447573)) (node (lf 140200551866551) (lf 7852564533) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 120409073885339) (lf 8120885273) (lf 3285391) (lf 120409073885339)) (node (lf 129205167055019) (lf 107598678058756990325784612) (lf 589848) (lf 129205167055019)) (node (lf 31339772813353) (lf 139104127639725) (lf 119860995244116) (lf 31339772813353)) (node (lf 55530505183301) (lf 139104060407996) (lf 55530505183301) (lf 55530505183301))))) (node (node (node (node (lf 1204357) (lf 954875284410613892) (lf 17114710238) (lf 1204357)) (node (lf 1286173) (lf 8120967241) (lf 3473779) (lf 1286173)) (node (lf 11611234469) (lf 1062977070778040516) (lf 15301640216) (lf 11611234469)) (node (lf 3825639465) (lf 9298240007368016167116) (lf 131955623329876) (lf 3825639465))) (node (node (lf 319495) (lf 1053955576194228418) (lf 1024121) (lf 319495)) (node (lf 14966579351) (lf 121510733455517) (lf 1089608) (lf 14966579351)) (node (lf 16040583343) (lf 57731273498697) (lf 131952670539816) (lf 16040583343)) (node (lf 105015911276699) (lf 131407411994799) (lf 125359358771296) (lf 105015911276699))) (node (node (lf 1695903) (lf 14966972615) (lf 3277077) (lf 1695903)) (node (lf 125906229469349) (lf 140202699612367) (lf 12080701492) (lf 125906229469349)) (node (lf 12550856883) (lf 136904835899561) (lf 12214517814) (lf 12550856883)) (node (lf 139100906021021) (lf 1085498367650955440) (lf 131957099724906) (lf 139100906021021))) (node (node (lf 117108525670547) (lf 120960574849172) (lf 3375461) (lf 117108525670547)) (node (lf 89464347826474012186542088) (lf 15772459235) (lf 17046757502) (lf 89464347826474012186542088)) (node (lf 1499191) (lf 68726792478821) (lf 704584) (lf 1499191)) (node (lf 860289795624386718) (lf 7986798647) (lf 860289795624386718) (lf 860289795624386718)))) (node (node (node (lf 1335431) (lf 1026937276964839556) (lf 140203706269886) (lf 1335431)) (node (lf 10805813397) (lf 122610245001371) (lf 3219847) (lf 10805813397)) (node (lf 15906218149) (lf 1892455) (lf 16643981336) (lf 15906218149)) (node (lf 136901614297269) (lf 1957999) (lf 14630469718) (lf 136901614297269))) (node (node (lf 1630343) (lf 15906480331) (lf 8121098337) (lf 1630343)) (node (lf 12013838499) (lf 139103322218709) (lf 15033475168) (lf 12013838499)) (node (lf 132503030849705) (lf 57731273269289) (lf 102266661453876) (lf 132503030849705)) (node (lf 855787295844221082) (lf 140203773452463) (lf 136354475212896) (lf 855787295844221082))) (node (node (lf 1450129) (lf 1080978823360118928) (lf 3424565) (lf 1450129)) (node (lf 8412526037914533249156) (lf 123709958095056) (lf 14227767303) (lf 8412526037914533249156)) (node (lf 12550824083) (lf 1117020816129425576) (lf 128655075131446) (lf 12550824083)) (node (lf 1135011022429913260) (lf 13651122103079349665842) (lf 138554572243056) (lf 1135011022429913260))) (node (node (lf 954848892909928580) (lf 8120885333) (lf 3359079) (lf 954848892909928580)) (node (lf 6789194545579406164104) (lf 15504007363) (lf 704529) (lf 6789194545579406164104)) (node (lf 105015777091763) (lf 139104396091627) (lf 15435874376) (lf 105015777091763)) (node (lf 1144019320927797406) (lf 2039992) (lf 1144019320927797406) (lf 1144019320927797406)))) (node (node (node (lf 1597603) (lf 1663051) (lf 1040509) (lf 1597603)) (node (lf 14832345237) (lf 120960977551514) (lf 3408255) (lf 14832345237)) (node (lf 11879702695) (lf 108203214782563847118569510) (lf 11274879016) (lf 11879702695)) (node (lf 1531963) (lf 69826438324327) (lf 15704342614) (lf 1531963))) (node (node (lf 1417373) (lf 14832738501) (lf 3162371) (lf 1417373)) (node (lf 55528088969251) (lf 139103053717709) (lf 15704563818) (lf 55528088969251)) (node (lf 3691421747) (lf 132506789404901) (lf 125356405981236) (lf 3691421747)) (node (lf 1548349) (lf 1974385) (lf 128658162139236) (lf 1548349))) (node (node (lf 10403094675) (lf 5839151171) (lf 3359031) (lf 10403094675)) (node (lf 96218610196643) (lf 123709823778976) (lf 15033491552) (lf 96218610196643)) (node (lf 93091568025198314593337364) (lf 1071986469458690250) (lf 12482838586) (lf 93091568025198314593337364)) (node (lf 4228341815) (lf 8389566549) (lf 139654889193596) (lf 4228341815))) (node (node (lf 100066162565254) (lf 6510272537) (lf 3539303) (lf 100066162565254)) (node (lf 129204361732267) (lf 8634112179769926238370) (lf 12080021528) (lf 129204361732267)) (node (lf 855784546461073558) (lf 130307900350669) (lf 16912449608) (lf 855784546461073558)) (node (lf 13624729795) (lf 16980476124) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 1122437) (lf 120410416439491) (lf 1040497) (lf 1122437)) (node (lf 14966595743) (lf 139103322218715) (lf 11275378728) (lf 14966595743)) (node (lf 12819226795) (lf 1044962122311188646) (lf 123156577386536) (lf 12819226795)) (node (lf 103916399648939) (lf 140203907735759) (lf 17046683734) (lf 103916399648939))) (node (node (lf 1302663) (lf 16040730831) (lf 3482023) (lf 1302663)) (node (lf 99517145063587) (lf 140202833862875) (lf 17046741118) (lf 99517145063587)) (node (lf 12282405043) (lf 132506789404841) (lf 138550545711156) (lf 12282405043)) (node (lf 103916399665325) (lf 132506789224625) (lf 128658296356966) (lf 103916399665325))) (node (node (lf 1220629) (lf 121510330671253) (lf 3522871) (lf 1220629)) (node (lf 6715398561535624495238) (lf 6778806339) (lf 15704580202) (lf 6715398561535624495238)) (node (lf 846777897163571364) (lf 1071985919098699946) (lf 128655343566906) (lf 846777897163571364)) (node (lf 140200551866543) (lf 7852433461) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 120409073901723) (lf 8120967253) (lf 3482023) (lf 120409073901723)) (node (lf 129205167022243) (lf 128108474425541) (lf 14227767320) (lf 129205167022243)) (node (lf 31339772813337) (lf 139104396091597) (lf 123159530176596) (lf 31339772813337)) (node (lf 55531042054213) (lf 139104060407996) (lf 55531042054213) (lf 55531042054213))))) (node (node (node (node (lf 1335429) (lf 1026932878448541828) (lf 17114710206) (lf 1335429)) (node (lf 10537361557) (lf 6510157849) (lf 3539315) (lf 10537361557)) (node (lf 12684992683) (lf 1062977070778040484) (lf 15435874328) (lf 12684992683)) (node (lf 3825639449) (lf 9298240007368016167084) (lf 136353669906516) (lf 3825639449))) (node (node (lf 1122439) (lf 14027432139) (lf 8389533793) (lf 1122439)) (node (lf 14966841503) (lf 139103053766861) (lf 14227767301) (lf 14966841503)) (node (lf 8781505959783715651750) (lf 57731273498665) (lf 138549740404776) (lf 8781505959783715651750)) (node (lf 105015911211163) (lf 140203773485263) (lf 126458870415456) (lf 105015911211163))) (node (node (lf 1695919) (lf 16040845519) (lf 3211559) (lf 1695919)) (node (lf 125906229502117) (lf 140202699612319) (lf 12214919222) (lf 125906229502117)) (node (lf 12282388643) (lf 136905372803241) (lf 119858981978166) (lf 12282388643)) (node (lf 139100905971885) (lf 811091) (lf 138554169589866) (lf 139100905971885))) (node (node (lf 117110136283283) (lf 120960574849172) (lf 3391845) (lf 117110136283283)) (node (lf 89464347826477860678565896) (lf 15369789635) (lf 1187864) (lf 89464347826477860678565896)) (node (lf 93696104730989123407855654) (lf 68727060930661) (lf 14630469704) (lf 93696104730989123407855654)) (node (lf 1144019321196298414) (lf 7986667575) (lf 1144019321196298414) (lf 1144019321196298414)))) (node (node (node (lf 1597575) (lf 56630687899719) (lf 8523849849) (lf 1597575)) (node (lf 12684894365) (lf 122060556427466) (lf 3416479) (lf 12684894365)) (node (lf 15906349229) (lf 108203214782563847118798918) (lf 16912449560) (lf 15906349229)) (node (lf 136901614297257) (lf 62129856929895) (lf 15033172054) (lf 136901614297257))) (node (node (lf 40134926082057) (lf 14027432133) (lf 991345) (lf 40134926082057)) (node (lf 12013854883) (lf 123709890928797) (lf 15301910628) (lf 12013854883)) (node (lf 797232803100295312) (lf 62129454227529) (lf 12080185396) (lf 797232803100295312)) (node (lf 855787295844155546) (lf 8855513644349823500462) (lf 138553498501216) (lf 855787295844155546))) (node (node (lf 1712273) (lf 5839167571) (lf 3473717) (lf 1712273)) (node (lf 8412526040113757855876) (lf 123709958095008) (lf 14228185172) (lf 8412526040113757855876)) (node (lf 6863008549520194945170) (lf 1925227) (lf 131953610063926) (lf 6863008549520194945170)) (node (lf 1135011022429913244) (lf 1859763) (lf 139654083887216) (lf 1135011022429913244))) (node (node (lf 47830433718291) (lf 5839167513) (lf 3408231) (lf 47830433718291)) (node (lf 8560118005452542083208) (lf 15504007331) (lf 1187926) (lf 8560118005452542083208)) (node (lf 855785096552530086) (lf 132507057873101) (lf 15704342600) (lf 855785096552530086)) (node (lf 13356277955) (lf 16712007864) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 873787397950718084) (lf 120410416455883) (lf 8523817073) (lf 873787397950718084)) (node (lf 14832607389) (lf 122060489179290) (lf 3441023) (lf 14832607389)) (node (lf 12819243183) (lf 128108608643239) (lf 116559507521576) (lf 12819243183)) (node (lf 11584834534455804051482) (lf 132507192090855) (lf 16107044950) (lf 11584834534455804051482))) (node (node (lf 1679517) (lf 15906480325) (lf 3195139) (lf 1679517)) (node (lf 55528894275619) (lf 139103053717661) (lf 16107217008) (lf 55528894275619)) (node (lf 3959857203) (lf 136904835916005) (lf 126455917625396) (lf 3959857203)) (node (lf 4094124085) (lf 132507192107241) (lf 131956697071716) (lf 4094124085))) (node (node (lf 12013707411) (lf 5839151123) (lf 3408183) (lf 12013707411)) (node (lf 127004935774371) (lf 1859683) (lf 15301927012) (lf 127004935774371)) (node (lf 93091568007182266614972436) (lf 1071986469458690218) (lf 116560715481146) (lf 93091568007182266614972436)) (node (lf 8523341883) (lf 8389566517) (lf 8523341883) (lf 8523341883))) (node (node (lf 50031738724379) (lf 8120885321) (lf 3391851) (lf 50031738724379)) (node (lf 102816082649251) (lf 107598678076773038304280644) (lf 12214255640) (lf 102816082649251)) (node (lf 1515577) (lf 130307900350637) (lf 17046683720) (lf 1515577)) (node (lf 15235375299) (lf 16980476092) (lf 15235375299) (lf 15235375299)))) (node (node (node (lf 1220741) (lf 129207314800843) (lf 1040481) (lf 1220741)) (node (lf 10671579287) (lf 123709890977949) (lf 12080685108) (lf 10671579287)) (node (lf 16040452267) (lf 1071984270166769830) (lf 125355600674856) (lf 16040452267)) (node (lf 103916399648923) (lf 140203907735727) (lf 126458467762266) (lf 103916399648923))) (node (node (lf 1433735) (lf 13893198023) (lf 3547567) (lf 1433735)) (node (lf 125905424130211) (lf 123710025195679) (lf 1187975) (lf 125905424130211)) (node (lf 12550840499) (lf 136904835915945) (lf 102266795671606) (lf 12550840499)) (node (lf 103916399665309) (lf 1085498367919587536) (lf 131956831289446) (lf 103916399665309))) (node (node (lf 29138736029715) (lf 14765695172) (lf 3391803) (lf 29138736029715)) (node (lf 8486322021408760414342) (lf 6778806307) (lf 16107233392) (lf 8486322021408760414342)) (node (lf 846777897163571348) (lf 1941613) (lf 131953878499386) (lf 846777897163571348)) (node (lf 140200551866527) (lf 8523800679) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 120409073868947) (lf 6510256153) (lf 3359091) (lf 120409073868947)) (node (lf 837765199746654370) (lf 130307497681093) (lf 704536) (lf 837765199746654370)) (node (lf 3825655849) (lf 139104396091565) (lf 125358553464916) (lf 3825655849)) (node (lf 117111747289283) (lf 2089087) (lf 117111747289283) (lf 117111747289283))))) (node (node (node (node (lf 1597573) (lf 1026937276495052932) (lf 17114579134) (lf 1597573)) (node (lf 12684861595) (lf 8120770585) (lf 3449251) (lf 12684861595)) (node (lf 15906218155) (lf 1044961022799544484) (lf 15704342552) (lf 15906218155)) (node (lf 31339638497305) (lf 8855504637150434525356) (lf 138552693194836) (lf 31339638497305))) (node (node (lf 1237127) (lf 13758980293) (lf 1024113) (lf 1237127)) (node (lf 88521290514576) (lf 139103053766813) (lf 14228168788) (lf 88521290514576)) (node (lf 3288719401) (lf 62129454243913) (lf 139649252048936) (lf 3288719401)) (node (lf 102816351084699) (lf 140203773485231) (lf 128657893703776) (lf 102816351084699))) (node (node (lf 927837191354318982) (lf 8781650092566125297862) (lf 3457321) (lf 927837191354318982)) (node (lf 6641602578041397330052) (lf 1144037465621381278) (lf 12483354682) (lf 6641602578041397330052)) (node (lf 12282388627) (lf 1117024664621465828) (lf 125356540198966) (lf 12282388627)) (node (lf 139100905971869) (lf 811059) (lf 139653681234026) (lf 139100905971869))) (node (node (lf 117110136348821) (lf 6510272597) (lf 3424613) (lf 117110136348821)) (node (lf 101716168335525) (lf 15369789603) (lf 12215001142) (lf 101716168335525)) (node (lf 93696104730989123407855638) (lf 68726792429645) (lf 15033172040) (lf 93696104730989123407855638)) (node (lf 1144019321196298398) (lf 2040040) (lf 1144019321196298398) (lf 1144019321196298398)))) (node (node (node (lf 1335443) (lf 113263053914246) (lf 8523849841) (lf 1335443)) (node (lf 14832378013) (lf 122060556427418) (lf 3441021) (lf 14832378013)) (node (lf 8707709976289488486564) (lf 108203214782563847118798886) (lf 17046683672) (lf 8707709976289488486564)) (node (lf 136901614280873) (lf 69826572574827) (lf 15301640278) (lf 136901614280873))) (node (node (lf 79174032212100) (lf 14832771277) (lf 991329) (lf 79174032212100)) (node (lf 12013887651) (lf 139103322218701) (lf 15435874309) (lf 12013887651)) (node (lf 1080961229026295952) (lf 62129454227497) (lf 116560312827956) (lf 1080961229026295952)) (node (lf 846779546229620890) (lf 9372026984762365821102) (lf 139653010145376) (lf 846779546229620890))) (node (node (lf 82814444134824463330082835) (lf 6107603027) (lf 3506485) (lf 82814444134824463330082835)) (node (lf 56628540153895) (lf 1013431976714698912) (lf 704519) (lf 56628540153895)) (node (lf 1482805) (lf 13355938164705535475786) (lf 138550679928886) (lf 1482805)) (node (lf 1135011022027194524) (lf 1851570) (lf 138555109113976) (lf 1135011022027194524))) (node (node (lf 47832447000599) (lf 6510272585) (lf 3424615) (lf 47832447000599)) (node (lf 8560118009301034107016) (lf 15772442819) (lf 15033573472) (lf 8560118009301034107016)) (node (lf 855785096552530070) (lf 132507057873069) (lf 16107044936) (lf 855785096552530070)) (node (lf 13624713411) (lf 2072701) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 172037) (lf 120410282221763) (lf 8523817057) (lf 172037)) (node (lf 10805829787) (lf 1810525) (lf 1187973) (lf 10805829787)) (node (lf 16040468655) (lf 1071984270166999238) (lf 11274993704) (lf 16040468655)) (node (lf 105016045559987) (lf 140203907735787) (lf 16643981398) (lf 105016045559987))) (node (node (lf 1679533) (lf 15906611405) (lf 3260675) (lf 1679533)) (node (lf 55528357437477) (lf 1826911) (lf 16644087928) (lf 55528357437477)) (node (lf 3557187603) (lf 128108608659625) (lf 128654940913716) (lf 3557187603)) (node (lf 8389107771) (lf 132507192074449) (lf 138553766936676) (lf 8389107771))) (node (node (lf 10403111059) (lf 6107586627) (lf 3424567) (lf 10403111059)) (node (lf 127005338427555) (lf 6913040483) (lf 15435874311) (lf 127005338427555)) (node (lf 101716973740197) (lf 1071986469458493610) (lf 12482953274) (lf 101716973740197)) (node (lf 105015911309487) (lf 7852564565) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 50031738707987) (lf 5839069209) (lf 3441003) (lf 50031738707987)) (node (lf 129204361715875) (lf 107598678076773038304280612) (lf 12482723864) (lf 129204361715875)) (node (lf 3825655861) (lf 139104127639757) (lf 14227783764) (lf 3825655861)) (node (lf 1613893) (lf 16980345020) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1351813) (lf 129207314768067) (lf 8389599345) (lf 1351813)) (node (lf 12819095707) (lf 121510733455565) (lf 12214902838) (lf 12819095707)) (node (lf 12819226791) (lf 1071983720075411622) (lf 126455112319016) (lf 12819226791)) (node (lf 103916399583387) (lf 140203773485287) (lf 131956025983066) (lf 103916399583387))) (node (node (lf 1695879) (lf 14966972619) (lf 3178765) (lf 1695879)) (node (lf 125906229436579) (lf 140202833862863) (lf 1105944) (lf 125906229436579)) (node (lf 12148170915) (lf 136905372803301) (lf 12214403126) (lf 12148170915)) (node (lf 139100906021045) (lf 1085498367919587504) (lf 138553901154406) (lf 139100906021045))) (node (node (lf 46732801155093) (lf 14765695124) (lf 3547567) (lf 46732801155093)) (node (lf 8486322024707295297670) (lf 7181492323) (lf 16644104312) (lf 8486322024707295297670)) (node (lf 828761849185206420) (lf 62129722712165) (lf 138550948364346) (lf 828761849185206420)) (node (lf 140200551833775) (lf 8523800663) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 837756402579759250) (lf 8120868937) (lf 3391859) (lf 837756402579759250)) (node (lf 1053937981860438178) (lf 130307766132933) (lf 14630469656) (lf 1053937981860438178)) (node (lf 3825655833) (lf 139104127590605) (lf 126458065109076) (lf 3825655833)) (node (lf 125908377182403) (lf 14093884494345342271550) (lf 125908377182403) (lf 125908377182403))))))
set_option maxRecDepth 524288 in
private def p1866923 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcbc05c82f68cb311a412445f986fe17e232bc0cf0985191e0f78641844e081231ac5af050a143a311c5010ace09dc2c64309819a0c2230bc1870411185619a83ec89c7138c146410382060d622f8c147079d17b60a2857b85e20f3a271c0a10525138606c831e864b0214029801c844b089405342f985ae0c9417c445d8016117226fc00b090d13760c384f489b707fc12e44d988e2092221ac3f707ea0e0424442db85ba0b6c21a44d5849a166a269c00d001200a20f3c3f703ce0fca268c37707e9133611f861089930a841fb83f3021a18d432384c7012200e42f3829300a612e2263c2a104bd031e18383030216031a13ec5ad04fa1662221c33507cd005e1708335062d000600b80010885131619c83e884fb09bc2b9426784ce195c2bd426784ce163413e84fc84cf09b4133850082a306d40a844c382720592079c0f306ad0e1607d83848983152c1b18546897f035c18f436d86da0d4a25ec045047e12ee1ad849d01f912e6050807e896f18ec1b182f486c30d842e183630b6912d6178813f079d12ce01f803b058d12b6051807085070a0c256436186c20d942d944b184c2024c12e44a189d20a7c2504271891a09c424d44ad8b56165c139850a895700d403f44a7805600a418f41038152040a030c0b900c1128614482a3093a00e224fc21f04320a24102825c82a304d40c180b902a112761a9810706b5040e08180c6841f0c941074015896a005224dc4a90989126625384c2892f127c2604491897212fa246c4ab0979121e25b8490890b12ec24644838966121a240c4a3090911fe24e848288fb12642404479896211fa230c4ad08f9117624d8478808f12842304025892e117200dc01b0049003600680468017002c02340098012011a00ac4dd0029131626880148987133400a44c1898a005225fc4e1002912f626980148923137c00a448d89c60052243c4db0029121626480148907130c00a4481897e005223fc4d9002911f626a801488f3130400a4461898e005222ec4bd002900f601e8014807700ec00a402b80560052014c029002900fe01f8014804f009c00a400188f20002186c48706191106246847e886f123422e424b8922092a027c461009d0f2e24283ca861b12041e5424b88fa0f2a124c4830795013e220804e800310dc000420f87b217b2103c2d70619034602c862280c30f542f84017802e0182011c02301a1035617680d4809b013432040218042185a101c0210c2904be015820e825b008410340a7809a0922034c04d0495007600e806880d70074035404b809604b2024c04b025d00be02480a6804b00940174071804e01c2039c02700e5036e01480da819b0084101401f803e033206ec02901b9037e01480de840b0084102420b8042082a064c01f0191032e00f80ca818f007c0634611844e18420e6c0210399073e01b81ce8743087417483a106a5195e2b0826f0aed112e243844a88eb123423a465581e204921b6c36d06de00e2329c10701fd194613b84fa886b10d4000464f820606a2326c0fb0351192e2bb84fb04ee1582324c57704ea158221fc2510af10e160d881a9010e10fa1c1c383006e0e121efc5c107be1642323c2a107ee079e147828d021a021c2f3803883cb079c02081e4856b0ad415980388c8b0abc15880388c8700d401b81c88c8308c4124417d82fa04e40e981648c430d14310447f88fe0f2a302c0290c0918fe1ce81db080914f609a81330a7918e61ed83d90af917ae0fd85eb05ea11a424145ed817218e42f6463d89be011a31dc2d705b216ea31cc5f702a118460f78222861b0c3430882f48c6f007404885fc8c6b0074010826288cf07640b9445f890e119a22dc45f08b518ce02c807e8c6305341e7462f82820f3a17bc35f05b20bda276c15300b60982274c4ed09ca09dc274462d827a06aa315c38d05be0c32314c13302a1188e31183ce8bdb0f6405c85ec8c4f0cd41d84439819e0f2c187843908fd115e243845688df121c237462585d20d4a311c00f00220bca310c18f07d1187e14d83f68c3b088c14a448b87260c320fcc1f905e910d624584348c3707ec17a420980be054a0e6c1ef044e08220e5c1cd0066072a30cc3f707ea0ad42fe46178466080a30ac23304110cc630a856b0662147a30ac323064a144a244c2a70911184e1cb84028c2311ac231460f841a0c32306c2e3079d182e0c583ec8c1301f40d845fd86f617f2303c3a90805181608f80468c070cfc1f3460186720f9a2ffc18b07d5119624684648bfb0df401c44478276062c0b7443b8876111a2fdc3cb0892124423e45f9870200e221cc43908d9114614c828e887b10f422845f788d211322fac37107e917ce09d818b02e117c609a81b902a111ae248846a8bdf0f5c0fd82f88bdb0b5c17b45eb849e0f2a2f3c2290bcd035606a833d063517a616c8363069d179e11583f28bcb03c40d645e385ce0f3a2f0c39b080511ee22c847188f611c22efc07d051d11a621d84688bbb01bc0b345db85d20f3a244c2a50071114e0e18376887f0d541ad810d045600e2219c30d041a159a018c001006210cc244843e86f31244229437786f20ddc01c45d987c20c322ebc1f103de0d4a2eac1ff04c10a0e2ea858d0506158a2eac27104ea159a13dc5d504f615dc138857a84f709ec135858c8bab16142cb82670b55) (q (ReplayFast.packedGroup 6 0xb4a347c2df0d1d0df60e2837d07e90ef6272861105250d06150843507e60dc42fc80870122044627282930c22098a080c3c1077a0444080834100951af621184130ba11aee1cf840a8d730e7420246b783be078400646b584c212c400e46b3850a1632355c2bf08050c661cc83188d4f1a9c35546b180d20b4a357c41f0b991ab608a83c08d57029412281230d53002400684848d4f0914052812300151a9600680090016126a2fbc039040209720b6c0d903be05b21bdc28f051a01e410c803885ef18641bd83f507e60acc322406185ee17dc03046a387ee0fcc1bdc37b0c891a860a883d905ae17ea34fc4fd050a158a07bc0f700151a761d584048ceb070c0e080388cd30f441ea853289d313a433a466789d219a20adc4e902b5000e27480028cc713a4331464589d2199a2fcc4e90bf10dce274837289a313a4268423989d208e20f3c4e903cd10d62748434899313a4264438589d20e12005c4e9001500262748008801b13a4006463d89d2191231bc4e90c6d186627486188bfb13a42fe448989d2122200dc4e9003500e6274803886ef13a41bb445389d2114a0aec1af0352027c0ae431d89d20ca4004800d001600ac18e462b89d20a8c14f803889bf13a433383f5021605821e3c4e9001a137a1bcc4e905860b1431e416987c611ac1bc8221078e05a2117c2cd05a208bc034416787c618ac23d816682bf13a40af445d89d2003422e40578112015a20cc419083e10842d444198b5610942e442a989d20aa4156803881fb0d641a9811d01f9011e274800b00120034023436786a60d9c1ab436d89d20e5c1b68357080a0d9e178811b01f90c46274836707e508f620c85ce8443033c195831083e708f40f9822080af027402b408b811600ba34cc6990a5d1a6e03482ca8d3314c4134852c8d2f0d8c103469583f6083419182068d2714ac09c85288d2308a4111405780ae01fa285c4e90012142a347c4d90c55185e0ef86168d030e942014617874e10122ecc4e900160034004849089a7166425bc50d04ee15ca245c121065313a42694031865200c21a6c34d096d0bde1ec82f688730f74245403187c610e200cc019006112de1e884b6841f060c10744bf87b6185a25ec2450979122e16f848a864f0c9c2ec432d85b20cb217ec2ed097d05461ec815083770bc40dd40c9873e0322082c2fd0d0102be05781048d1b13a40058009001a11e233ec0570cf918a62748009001a002c253460589d21812269c00b09a506260bb862882f705241e740e5805a0624072405f80be05ec0a940db815a036a33bc67708e51a2e0df83fa888b063c1f54023888a008a344c36b07e501ae03581608c37087c146432d87ae0cb430d468780fa0a4a342c1f104091a0e0c783488d0307c434145dd888211542ee4641868a06341f441bd8bae19020ddc0fb06b1057e0dd81bd0071056e09f82e702be056c1828307012208d40868038892f05240a584968c370d7c30d46758cd20ac432285fd03820fd2334c3f707e6070c2fe436786ee071c1fb41f987a20d9c0fc44e789ce002c004800d092d106621184190ba51396334828e88fb1394005800d001211f2330c09100390ad627482b482cb195c1f2816502ce033c03785048caf16442ab83e30cad000e00186608cc7000c33146678006199a285c0030a1517e600185f886e7000c1b944d18006134211cc0030471079e00181e6886b000c21a44d38006134a1c2c003070900f6001803c86db000c1b644a18006128201dc0030075009e0018026807f000c01f4029800600a2015c0030055129e00184a6856b000c15a46458006191230cc0030c3117f600185fc8913000c2444039800600e21bbc00306ed114e0018452804b0094340867504ba1a0e11a8204804b000c33a80250bf21a0412f809107ed1a0624082ab091a09bc24d4675893612041f982ab04de12320cdc48d0cea126a082c105033512ce00184b28cdf021c03f415d81120202064c2e9063d02de0ae8161031e0322059c481093609dc23e4031816e02cc018427984f2121a1d1c2e9074619ba33fc39f080919f604e8070841f06d409a820e8cf7103c00a44a9851a09141a9427984f211f218cc33b0631128e09181ea800f03e40ed81b0800b0fac1f383430321000e0038005000611f425482770945196606786588cf3036c18f4287850e11f213cc279093519de22d81688ceb09cc23e467388f6130a21cc38d05be10e20cdc19b01f919c615d84068cdf03e41aa466d857e17822ecc20d05be1762335c3e50bb919a611f82928bb30e342ec437386ea0dcc01c4667838a071c01c46638382070c331466588b60f2a331c2b5007208d41f9466189920a841fb83f30382070c11a80388cbf166c28782770ae91966236830e8ca706ac08281b08bd718b40d7811b0ca5127e1978299064a0a3c24f829284730aac1f983f7021a08e401c823101370b2c169809b005d08e604680910471165e1eb85ea8ae3196417a44ef89de002c004848c826f017409b815289770f3425d450b8016003401342758ae213e4285827509f915c62b8828704ee165a2b8c57104f2158a32ec58704ff1434140857284d707dc12e415582aa17dc17c42658ae20a04285420984fe09ac2b14185830a082211cc2ab04ca0b4c1668239045a01a232dc24d0a290cbe14c825e85ef) (ReplayFast.packedGroup 6 0x1140f446a782461ab20f2c5ff03c91a0e209841d0b5919ee02581990c930a6414143798096066415082990466189c052840105861ba430286e106f2192400682048c930fac08a81df07820814008801303e20f3c18f8683029918be1e786490c5e0642324c03d027e06421bcc2c308020294324827186f20034005800904e1192608a83c10831189e0258367076300440f780cc86cf012c1198204850f05140a3803e83af06f43088009019b033414a41bd8086027c30882948333012c079c23304150336044809f00fd012e0258199019a0a1c17d86c501e607fc36b8627037a08fc01f848103ae0cfc19a83b106cd189e0de840106cf0d540d083ce837b0a3c0d1860c81e70d9c05280cd03320a1c17d86c5047e189c025865701e609140068481037a075a313c28705f603340cc836708020d540d0860c86cf195c14642d582be0582143c287019a1b7c1b3819900960c8436b823f056e074432380f305260e2c12286a7034a00341ac848105aa0ba434683dd07fe1254237860f0d490a1e06686df033210041434367819a066409182878c8e03ce1ab81a50525033607986d703320bec36280cd03d1075e0048286819b033436b819901e60bec362804b03fe075c25e800909020aec24d826f09dd075e373828e837b0cfc31340cd833203cc17d86c5009606f405284bd001a03320dec19901e60bec025861b019b195c0eb80cc81e703cc0cc86d70dbe0d9c0088009048a06f21b3c04b03321b5c323829300fe00d4019868501f906f60de8367040903ce0cc8123037a03ca1b3c03706cd075e01b80fc81e7048c0798366833306640eb82fb0d9e0ef22c2c4910cf6121211fc009047e1a1a29bc5df0dde0a32295c52b0b0e0f6c29d452b87aa0f4c29740318a6214e429585290a6e14bc28880310a69099613285848957085415c86a9001a002425585d8875f0ebc3144209841219222e8c5d10ba6173c20a85ca8caf089c0f780cc8683150c32b851683af1bc40cc82fb03ae07940f480450c220d041fd8293010e17c403f434183ae06641a086f3867e1b1a1e3c56d04d2164a1a0c23d03af066417d804b078e07fc1de81d705760d041e78059092210a424643c783320f1c15d83f30de60cfc37bc6e509a51bd62ab855309ef09dc27b46f3878e0aec13d46f1808618442e346c18c22128e02281e2878f066417d804b03af0f3c147828d00b21bba0ccc3c700960ef403e86ef051a06641fd81a30dae07dc0eb86f103d6128c360803d03da07c411e831f0d8e0c841a281690826134a378c28d03b61b6c15d800d091a0f3c179827106f20ce4218801483af075c0ec86f105721aa420985d88de30f3c0f884b28ddf18440f7803e8cd319a437742858b1a0a1427e46ef8b6e0f6429d46ed808a0b1a375c61105191ba60f6812e878f0f1c1de809f0dcf105c12f46e5884e10a42d446e38ad2163c13b85028dc308b405346df8c8e0a3233cc33d0cf11b7600480148da3050c1e743c7878e073409681f105261b3e0d183ce8957103424343c7878e027c25543c78d9e073414880a5025a0f1c00646cf839a0104357c4ab0525174635785d1081e172220bc053082d1b262138550806304e412680308b7316242ba82690b3512ae096820b002212aa215c22d0415012e02586d7001610ac36486d10b711b2617383010d9d16e6215804b0dae002c0ed83bd03320fec08a8123002616e4363c6c70ba6106c2e546c78d92109c2e645b9878208b4102442b809616e436b800b0236048c36382e706aa10aa357c40d0d5d1b5e052809f051d10ae007842b07790d8607483ea86bf0d841af85b68d8f1b1c368c2f10d891b1e0208013001e0ef403f8035040916e602580130b721b1c17383010d9e002c03d80a50522184410c80cc8d9f052408f80b181ea02c2365c1db03ba002a364c40f0d950d7e2e2835f0b951b16091811b06a9178e36285b707ae161a2dcc013019a00d411385b90b8f029404f82908b73003c03f829289cb07840ef800a882f021403f434d867e09f6367827c842b105c2e8834d0ba5012e10a804b0086003c272842b80fe021412f43278a6a14c429b83270a5902b618f80ad079d0856009842b042a0332187c2df061d15462c1824d0b29149e2c082df0afd10ae363830105ce012c0218013001e0c2401a807f078f1b5c148434d884216ba025c1490bc610ac00983c7040a00dc113822d009505a62ba85270b8e174c2dc859b0b821544287820d069a033c037818102d2118a025c28d048a0d14022804b078110e62d9858f0b6215a4106843887bf1b241ef859a878f0f1c35ec2b90505105e20b86d10b9d105e20684170b5908f635e823c8db70b0c14646d1882216aa215c1490bc6052436c84e503320fec21581f7078e08fc15c81bb06421b3613e86cd06c217342de85c30b6a165436883df07260f4410346d985da0f3a36bc2b904cd1b562cc826f0b591b4e13b850c8da316f4106856e87bf0f741ef463b8c7616cc16f85b08d9f1b342e684110b511b3620784250b5d1b2e20985cc8d930f841ef46c7802604b2362c3d107a615f2361c6c307ca0f8c2c846c38a860f842a4442b8292178c36144198832172c2e7842b0b591b0e16183c7851a004c10a8204850f00fc14383c68d83047c0f541838172060c07146a980161aa235fc22d0466))) (q (ReplayFast.packedGroup 6 0x8400f80b107e602bc11e40b181620fe406985df090e124420680250909034e05880d30d0e138c2438491007a108425582bb0919034e058828b035606b40a580f906a200ec20284aa80cb06ec14580648163052432640af85f60d9c0108397058a02741aa80f7007a02bc30640658292019204ec2c5029601f4003823e804b0e5c205401f8042027400f83f90cc604b200fc23d004a027400f802100920d4c03d80b10696191c36d800b073a03d4069812b024902c604e801f068d027601082fb02f600960108537099a1a1c271803d01ae0fcc255401f8042012400f83a1074602740588025029203ec005807b036102c619d81e8804b007c04e82e9004202c40af80250259057e0a583ce8177008405d837a8163007c2e880490cfd02761f9801f00420e8c17486d103ae0ccc2e8401f813a00840af81a10c8e138c025833b025a1a1c02481970332081401b801f02921af40584199807a12ac33183f8832f191c34386710db60e64374819705fa00f20afc02100920ef403d807d0332066c0af41cb8486091418f419b85da05ea0ccc2f305861ba406b82ed00160eac1a640d7857600f40cb40b185da02c406b800a82bf121c00a84150909027601082fb066602741de40bb83820fea04ec07d079e06740a483fb090e005420f8490813706642924071807a00fc01d83ae80cb03ec0d8404b8042012409e8201009608cc12d862b02be193c0e5404b81360084100813d04be019402586d90335012e100825f00ca026c010809d0092191c0d0804b096602ec0fb802104021a2c04e809b0092097c0d08647009606ec13e834500ca0c84038844702d31a0c0b44159827a0f3a025c4e304be019409e82c3079e066c34581bb00961bda075c0150836121204dc201065e019c010809d040a08b404d40bb8506080412f80650042012405d820304f102ee12f809d00ca0c04323834b0036068427182b904f204f405d800b01ea034c09581a902b203aa180c09d068d0806100812c840704f436c40b18162002a100c021013b04f4048c2fb079d0086048802108610246096802185f6027401082a107f608041e7864504be024402a801c821307ac1de86110086105a04ec27502121bca038c09d00e1008618082fb00420c220bec2030b05008632b802105f605f2101c56f04d216520bec03502fa0f3a084c38f09920fcc1fa82330406122408482fb06110e3e1c783b10863191c1028233048d05462d8851f02a214d2217c5a5084709bc2c8441d8a5a14c4207c27709e50ec613a833f00920e5633886f6872313dc2ab438f809219c4133417d8526138c31940a3819e05f204ec0a3013a0a421bcc4d50b110406080835486cf08742544359810e18ca1a9c28f05260b0c308428988661692132c2890add08261048264869b18a417e84a6866f0d4c08e835885e7102c179828c81431b7c1de80a104bd0bce120861085ab1b7c1de825f058a105a138c64709c5091e0f5825e81ef0bc407b835483d70a34050829283d3191c1a583950c49069629e86928143028420b40d981b205ca0d0c647040a08cc1464199817214ea0cbc2c3058a09c20b5c00900fd012e17986b900150126025823302d6065c02481ef03e206940de8199060207fc19f86d1048e06840f481ea85930a74207865c853b15bc2ca828984ee1422143c28707220e3c2dd42878b7a0e4c2e141e98512070436341a180720a74133419982d601240d281bd03e207bc025819905320a840d0824704f906860b58197009207c402581990da218ac0d281bd03da07bc0f481eb068a04541e780cb034107a60ed81e9050e100c11d800c8093012c119819704f605ac1b382fb06020d0c184862b00920a841e7814b02921612024c1db009206841e740cb827a032a13dc33f0409065e1a6867b03fe0c040b581a5037a07c40f7804b046609ec14e8039079e068c0cb829505120ae40064289823604540874247850e091a0d2c1f103de0d6436285d7034a0a540528626850f076c161800c848f1b3c14a41e983b6077400682c30736091a0dec0a50379032e0a480ca83cb07942d6842f0b9d079621184290b55072e09e82d4834306840cb810e82d7012c119837905f60c040b586c5039607941a6833f06120a64150827c83cb004c06684bd014a00320e5c16b06f20bec3628301009608cc0f480cd03ca0cfc184829905420f3c14380050396078a143c1e1050e1b942ec41e9851210041a941e582d6012c0668283053200820ebc2fb07420cdc2ed839f0dd2036c18f41cb879e12d40a0803a819b004410f80cc82d70de4180804b0466075c052816b076207a435482b9053a0a6c00680390236045408781e50395085610a841d083616a210ac5af086217320f4c3b102d6075c052804b042a0a6c0f442158ba2029410a82b905921a9c00643b186f205ac0ff81d70576099a1a6c04b0c9217220b5c04b0b920de414c81d705f60a0c1a183eb079e05ac052862f03c5075e02583b103ad05862aa855304d2155a04ac093012a05820ebc3790096172414c82a103ae0d3432441d780961724151837905f606f40eb83cf0c661b0414a4327864e14e20b3c06f02cd075e0ef81d68b930084025442d885a108c21385c8885b173c21685ca83af075c14383ce8c4f091400643798096066414c83790c4e1aa605281e9858e) (q (ReplayFast.packedGroup 6 0x2423042c98716109c15242a787c21a52152c2d70aba16542a8856f0a720f8405d813509b10a8e2138582812f09f404b80f50517034c144c04b0ded025e04b844504e9015e09d83cf00fe07d435b8057088d0a0e13b850683cb15742e1858305be0f4c0f2427d84fa197211fc23f0b1d09f6025827b884e0a720f4c04b0d8d0796291854d03d2196204dc00903c9025e1a4804b8096184c04d85c10b7e09ec04b84110b4909ee04d823d8ad615fc13485908137012c309809b0aea08f404b8634847b012c30985b90137104c2b9809b012e1b5204dc4130b0e09d419f85e30b6e0b5c2b9855f07ba0d141908599049a026c2ff81aa813714ec04d8135047909e613b84f0847f09b4281423d8496118c2f7423584d21942116c65b0a2d05ae2d284230ad5012e116816b009508b61168299059609741dc801e8467170420985be845b05ac10ac1f104fe08542098574842b07c413484130b3507c62c384130b11025e14c8451059a025c12f41ef8b360e4c2c94091812215820e7c56d072615d20ddc581072616220b5c275068a0cfc190840701e6100c1c5839d076a007c0e781f103de0a7c151816b03c2027c36182950426089c10a85570b3206ec05042278b4a10a42df42158c7608540d5c55f0ae614940d5854e842b18ec10a846d037611d42ad85e90ab108562148288837711b4239847508b608542f481ba83e3099c0e7c403076a007c0f8827508060e741c580f3080e0cfc19085e3044e073c0f084e50d6e1a34352800907c212042308483093208340fd8696844f0edc1ce81e3044b026416841e78542079a101c37f054a0fca0f8c203076e07c2101c2030811015e14680570529086e09a83db0d1d08661208222842b16ec2a580a30a41082e02184a280ff010c008821b00fe0a52103c1d30cd5080e14c81ee839b101c09181cc83d315440f4854c83db1b7c0f642018abe161c2cc854f049a04e412541fd846e0a320d5c20d0203028c23d8220814f0b8c1cb83690356029c08041f18532114413182cf012f025c20b41ef851e098c04f841683db0a3c20b826281f7087407d41e9827211020f2c00b001a11820b5c16b001a18720e7c0f3039d075e0ef8404839f100c203839d039b07842ec41bb8a3a028c2a3411383b6044c01e40a78c260b0c05341ab806a00dc0d58038835b0774365800d001212620d5c21906d9069e15083f707e606fc3228235045607ac131419f86ee0a9c22983f6833301f401f4197843e00f207dc49d01f505ee1e0822506ad04961dc81250bf905a608d81aa82230a8430c868907e617f431b8087022104b600684ee82530a8412e4125811a0b3a089c2f102920e1207dc62b06f503de004845c804b115c23780250c1e028207ac2ff003d03ce16185e081e309dc23e40dd8382122206bc143092d034e14c825c80f318b40d7811b01fd0126006807b0529007e03c804901e6007a050c5170b22164c2a180cf061d01260508049080e034c03c801f0d8e0a6c13340d3867e082403cc0a10092101c03c40bb85ae183a050c0bb009219c40508266817709d400f8233014202ec10a80cb85361b1a05dc33f0415028600f8299054209d4119804900f21bdc05d827a80f3007c14c82a1009500962a985130ad6028c29f40218382179200fc01f002207bc0f8802500420a32012c3fb0526138c1e7819d0cdd008600f81ef03e20084008804900f200940508353097200d416a820a814319c40ff8266804b01e4012801f03de07c401080a0816318ec05840a1814202be16485b8814307fc05040798196007c0f7829300f2138c012827501a60b0c006826703e207b40ff81fd079e00e40ce81a7015e04a41b0810e81a7032c00f81ef09c600940f8802104ea1bb40f784e3001a091413381f103da004c0fb832103fe1b4433c86cc8197009402486710d8d02c622f846f05ea10e2057c0f106920f3c0ce80cb021e045c089831e804b007c0f7802504ea0cfc00880b1015d02ee16182c5080a0e7400640b184ea007c0f781f10042009419f80a0815f082c01a84b9052500961f9802480971a0c2e984290b5d009600f81ef03e209d436884e3009600840128339068a0cfc0fb832102d1012e161863f0019009600f8275004a0af419f81ef00961abc045825e80970cfc123804a80cb019404ec269012309b427c40658ac60a0427e4025803e0af413a81ef052601e4024802f03de0a4c03c82bd0572003419f8025009710ac169402586720d140f8801303fa1b44169803901ba0eec1db86548043138c1b383370019007e024801f07e600841468407044e09ec36340218042007c1f9804b009207dc03284cd0d0e0a4c2718079013a19c416180250292002c04880f5016206a2012c48308fe1244246849b07aa10940128014813b0fcc3638021003e012c1f980af00cb01240108065017619c404e8405091a12441cb8425002902ee024802100ca007c02586c7067e191c096868709221214208849f091902c60e78204815f133414980790d0e0cfc096801d04bd0096190833f067211842408479080a0d8c10683e10716081a00fc01f004a02bc05d842c815f0fcc2e882bb0831009600f8049015e02ec012823c815f0124010801f0162019405780d30d0e0a4c271803d033e0d5c1f983970955034e0e68663047a0aec0f240af8092) (ReplayFast.packedGroup 6 0xea038c0010c02099c01582b9000201141e6807100fa00240b486c7053619d42f3868680e30bb417580ea8077010401d814b0095011600086010002066c363802b008a01c415e826680e30494000802b02be0f3c03882c70536187c33a80c5042e0a4a04dc119023a0c7a025c0f9036101160158001008a072c1218245062e0cf41e786d101b500ae0008601030900a6014802b063500fe18d848b062d005619e812f01aa04bc014831a8003099c00082bb01ea02f4201838b0ce207740ed803f002a03040798613021a054c365800d0136002434685d909060d8c081401584ce000415d80f5017a00fc201838b0ce200541d2835f02fa02ba00ac1dd03b6054c365804b001a026c004868d0bb21a9400a8365020500fe0008267057603d433881dd03b6100c0618241052a01f40d1803f079d03c60ee80cb83b61b2c00680090bb2109c00a403f85ca0b9c01f401b82961822000c26700360002042c3310ad202142d8401b8036099c2748214815f16642c385bf0b6e040c2b9409d8a8602742a0401b84ce02bc000c0010035030e35280f102a502be13380cb0d8e02bc2dc80c307e60d74143864b0dc6067c0d68103083616f2057c125015d06b620d8594833f106c2b740c38d8e030c1fb41898a8614fc13b84f480bf04cc02f418584ce02f4363410b860e042c18140bd8536187c05e867504620b2a0b4c169035d05de0a4857a82c317cc302844682570a54348828e824b067c05e4027804e00a40b8410d8c7e03cc06e86a481ff00d4019838881af0ca4006850b09ce035c23340f98ca603fa076c5090c7e03cc23e80dd858a077420340d1886a030e1018674818318fc079804b016a0b1420340bd87e603741fa4007817a052c03e80068093087c02440bd874e03e407682ef043e0d6a025c1db0359006e07a82bb0d32012c092823301ea0aec00d82df0d8e03d415d833f0182037c2e2401b81ea0aec36380f505760cfc30580df0036030c041404b8d32012c14d83f70c8a179c18880f5057a0342025c0f50576062404e80f50576162405e804b0213106c2c140bd81ea0aec0f840b18c060b5c2db84290b4502360ef86b8810704ac2cc4001830a099c00082b9029e020c14d861f07e6043432181c9011a1ac430186890c75020e15d8233057607c40a782d705be1b1c11f833f017a0f1a000c23d02c2061413382bb05720adc084829b07e60fdc086814f0c86072404686b105360fdc0a783f3021a072404181b306ba04d41ef860306d618e400081770b36158c2c781ef03aa07ec19183ff016212520bbc24d0882124c1348575039e07541ff40018c7204d42bb84a5099616242be81bb041e075428a83ff0c8212542a0844b08ae0c340bb866b04a609540004109830a099c15d814f0a5607c408481898b36104c2cc410987be093409a81890a1a06d42fd81088313093409a81b90496112420981090a1d01361e1804d077d034614980d10cdd02d6004800d0169054e004800d0016120205ac00b093100060bb818902a602d400041e98852159a0d5c4290a010676214858c80bf0f6c02f418581ea082205dc323017505fe1cf840305760ba415f8405014a181418f862902360d6c362822b03e5056e1f0827082570f840d5410187c6040203cc13d00f102b617680ac806f00dc26f4113827a17aa084c3db0309040e1eb82a681770f8405d40fd84b60422077c3e3044103b61d38112819b033430d40a387c6028a062c19d06b1025e2bb84fb02fe1502043c29b012e187c1f9810d010e072205ec0bd0189037e209865e8187030c0c7815b01de03b409580de818b0b8c1b48303060a195c08140c185c60da418183050cae031405f80fc817b0b8c1b48303060a195c06080bd01f90796105840a837b101c01883e908060e6c309809f037a0a3c14a822904460b941e78157060d05fe09c817f040d03d601883e6810b0cac28e4031806203d4150825f051e0974042801f06ee04220bcc19107d505ae0088219052903d601880f504ce0a6c30f83f30bf2021e043828e82cf15841ed852c824b10d4101864481eb00c407a82670536187c1f98125021a190c0e48387010e023414882cf043a01a207ac03104ce025e14d861f07e6191411581fc80970df424486a28063012c01885bd0b7e09f404b80f501a610942d24097806209f40b582990dbe034a018c1ed01ea0a2c025827503da07a41a180970642099c33881d108060e2c14486c30062157c2b985250b3214ec2a7820d02f2033c33983128063012c13a81ed03d2025c1a1826705121b0c0d2867108060e2c0e8852b06420bc40f2822d00620a940b380a18d86028423d834082cf0a94190816704da0b2427c41678ac213ec2a08581041a059a152c17909b90a26295817d0abe172c2c385730b3214ec152813507c20b220bec42702f908b611685130a2e0a2429042c986420934136820d0d1e141a152c403074a0732144c2df04e3136430741ed854a0a2414c80d304e207b2152c65d00960b243618097034a07a43348321054a16d42be85690b1e0834126868f0b66099c178c6710416100c1d381e305ab026411742a583d2025c0258321084e19a4152838b08050b260f4809700960c841338671080619a432e81e103be0b242da857d0ab215a4299858f041a04d41f0824d0d1e16cc1d286b709ca)))) (q (q (ReplayFast.packedGroup 6 0x1bc2ce407f84a2159403ec27709fd01e61ec845908e210ec22a846505ae033c07780b90306084417c40778b1e155c298851700761642038c5690a5a154c289803b0ad500061f3833902220002036c3e7068a05e2025c04b0c3101ae278851504da145a031c6b900bb0154203405b880a02942014035845e00d4047869a802f005c27d401f8c960f5c02d856900b6192c134801e80b7016c325805d07a609fa02ec05904cd016e32583db09e6192c140816680b301640e281c70bf218f41f9405987ea0fdc1c0863c802b027c00a8055857e015202bc06f0aed015616080c280a7052c059405183fe02ca027c1390cca130a025c6750566199a024c04904be136c03180b280930aa42fb404185b20b5c283817f0a0900e61408576804f009c165403784a2056a019c0c3057e1a02014c0b907b20aac014825d00b607dc0aa402b802617e415881c307ed005e0fd84f8801f06fc1fb800f002e000c150802a801f06fc1fa83f7046e010409e800f0066134401c811300a600da019c033012602da00bc1bf07ea0fdc11b8041027a057408382b50072005c04980a9016d010609e81bf07ea0fdc2fa85f90702022404a80bf00f100fe0488562807b04d4128807700da017409b804f089d00ee09a86a080530aac12f4027811e00ba00fc58f07ae15da00dc3790006003600d800d0aed006e006843e80270fd41f981c10c790036127824d0b15002e11d824505a1001e1fa83f3055e1912001c00300160aec13a8001007619c4043803d003a01fc2018007039a109c0094007800609d400084430006002c15d8275000200f400382a30d9219c401d801d03c605fc043801f08060e2c2f1835f004e00342e1854d0b6a06dc09c82d900360c34109848f0b8e0a5c1f84027884e001a00fc55f084e1572003c00b04ea0aec0018001007605fc043803d0886153c2cc83e50b0e172c2e285e3000e16dc1008463065a15ca00ec3ab0805006e2a885c30b6a0f5c16c830d08ee0d3a006c00d0b29005e04a806a802b181c20381e10169004e0f084e50d6e1b72006c3e50a99002e0018266801304c409981730a91001e2e282d90b6d000e13a80130012000c174839f000e003416182c5001618a4374809b002e006c1aa400d873e0ba435d804b019a04bc0648317015a047c33c400b8006001c00985db073e0ba416182c50942002c314826303d601540cb40078026176c1cf82e902ee001c0a58085094e003402440038012004c1f5800305c20cd41e7801d003e07fc013804b02561ba401f80590636010400a80da804f0b0c162803e803f042c183862b02ae02ac13180550299007600982e1079e0cd40cd80d102b2052c01481ff02160c1c18180c70c56039c131831901fe0072001c0130c02009c1f3801f00060e0a013c0130c02034c013404b8752079201ec3990805009e09486f68013004c02b800905d20e7c2ed85f10da2129c10f8617097500260098057004e062c00482e1066a17c405e80288013009c00980090c8e00f402582c30dd2014414f824680a30814342800d07561382025c647034201c435b8406807b191c009805702c61b44175868503420a7c16182c50d0e00f406b40098316004c12e82610d6a0a7c192814700a2012c16182c50012077c06c404b82d6100a013c0130c2a004c025802701fa13141f684c700f9009e009804b004d027e0ef869c804f004c1f68261004e027c16182c5095a058435a4057828a1b62013c01307da12c4130809f0d6a04ec02b86d9004d027e0a385f100a20c540b8404b83b21b440a182ed02de05b433e804a801b0b0c162800c810b0b0c1d2821d01f60a54177819880f714142c8804d84ee15aa023c2770ad900c613784f88027004c023812500620e54026840305761bda026c3a501e1011e02382bb01e9011e26486f70063004c30982bb058a03cc018863f021a054c137812c8063004c1cb84050c260aec16280f30222011c0ef8030808f004c30982bb014e0e5c20280f3009a046c08a817b06de18ac12e801b8c8e04141ad401380260b0c079840304820a3414c81e70ded004e00d8013075a011c20140138036004c0128407008f0b14061402583c2030a009c3b30036004c06e810d00f603b2009c111003602bc02680250c42004c20382c5006304b421485d88027078c200809f052a04ac008801303ea18c2012c01b009a04440578025067e0fa40c88031080e0b1434680b1008d00c60f184010379009600d804d0716044436180af0c7602140418047058a101c01881d1013e0fa414a812b02ea084c0fa80a1044e0f3c012813108ee030426081e9035610a4037851a81830d3c21485a6808f1a3423e81530d4a139c02380f7027201ba026c403080a0b140f1401b815e006c31f808d073a1ae408a804d068a0cfc088863b010607a40ce82770355020e04185be815f0a6406982bb0dd5006e00d840503b602ba05ec1ff0d69006e091811d00361bdc15081a707ee000c33082628037006c057c4c90ded01fe161860680fb0e0c00f407b84ee054a037c20d07c2033c0c0806f0cee03ba01fc12f007d01c614a828d011201fa01dc02b01ba00ac000803b067218fc07983990639002e009800b025e0eac17e404583b61a7201dc2670056000415d86710c0e02f4065402b800200ac02282eb05da0ba4038807b014a) (q (ReplayFast.packedGroup 5 0x6428c84f10a2e094402e4019836e0f440e983e305ae0c2c09c80cf02ca013c22a845900de119421b843b0b16158c27584cf09fa07e40ca825704b200b403a8018803b00740248591003a00bc024c41d0dc60f9c02d805f003a00f40018061068a0124006800f00fe1654213859880931b0c37a829d03120b5c1ec83eb02ea074c024856300ba13e2024c1b507b20b5c1f5817500c613f42208049084e115404b800f0b31018e0e983d900ba08d4213800f0a1901861f5805b0321017e02f803d880a100c0ed8054803b007401e805f80b6069201ec03d00b71aac02d81d7018500f601e83eb02ea1804371805f003a1bd40bf85290a961534030854f001e027202fc3e70c020cf4291806b001e109c292403d8dc6017c1f383eb067a14440ba817f07ce0cf429082d9000614641ec851704a2018c0e8869d0079018e02e84f080bf03840b18178808f0b64023401b80aa009200ac3fd0036007c2c080150aee13ec2a085150afa0b6409c818100bb0f942ee4057803e15fc2b085790a4e14bc09a803680a70b7c028c2830ad9013e067804e809b18fc02e40458d3a017200ec01d008a015200cc01901c501261f181330bf6017a01ec055081100ce01980348023004404040318c461a7c1398030800b0dc400283690d8d001601e8267000a0dcc17183cf0bda12c40a38050807b00d400280338c2e07840194005800a0dd41b9837106d2183409f803d009a0ab4024404d82fa134a025c4270b2900f6306813f028202cc1b9826700ce175201dc03503ba076c0194035880e10141d38054805f013428240298292014a013c2cd05a60afc034401d880e181c00e81dd0185002e005823b004d009616a822f006a00ba011c4ff09f2165c281400f8472000600084e90096099a000c0570722015c000800f00fa162a007c057001e0f9c19c802307be0234012842f07c20a12011c05700ca003c0b1802907ce0ce41a283210c0601dc01d84af0b62135c28f850502a214d401680b9030e113421e83d9036a04d421d83cb007a060c07282dd05b6049c01140258cda0094031403b8c060f9c1a283390052015c032807704ee140c278803b09e501962ff800e80af003c01483e706720d14301856b0ac60f842ff8070801f0f9c19c807b00da0bdc036800f00ca0f9c1a286030afa158428a854109f6155416b813900ad01e628982790a2d013e0e9804e8053000400680790bfe00041f38339068a180c1f5817500fe0f242c785630a2e164427e853100521aca03cc04b00020f9c19c83450642180c037858f0ac6150c28b85910aae028c03c82f70a6101be1e483c504a2159428c84ff0a8a) (ReplayFast.packedGroup 4 0x1c0128043001500261f583e7000e0b0402a8401074e0e740908349031a01cc008800d083a0fac1f38349031a18ec190800707161b8c00e864b002a1bd400b80130011005e0fd801704da158a00ec3eb07ce0d240c6863b0642001c1c586e3001e0d7c135800987b21b0c17a857108c611ac004400d8006003412f825d01161afc0134011800e01541ce82c107d60f9c1a4818d00e603a41d3863b023a045c090840102ea0c841c586e3052e00441af83830cd2134c0be82a9021e06cc1f8848f08be112c23782f5064e07dc27680098266002429f80bb0a85004600383a7023a0e74371800307de003c158863d0092005437a81c1004206a40088028802b192c00f86c30c76064c0d2829d049211a401f832d078d004e1ae801306bd001e00e85ff03121b8c01e801d0bfe0f9c1f5818f000605d400c807b02fe1bd40e9802f000e158c27e8599001e0a0400a4007803a00bc024803d0dea074c2ff86e307ce0fac0c7800302ea006403d817f02720c841f284b7000e003c1ae801f002a00b402080228093000c006800f0b3209442d0402f807a00742ff86e307ce0fac0c7800302ea006403d860102fe1bd4025802f04a2011e213859e805f0f4401684270a1100b60e98139008e017200cc6f502720c8418582d7069200040e9808307a2))) (q (ReplayFast.packedGroup 3 0x1c301800b0dea00ac13d84d2801708340048051000e0f9c19086030006040400680490016103c02c84d28017014410681010006001c301844307ce0c84006800b071a0f840a7821b00ae003c369400b800e180c001859f0b96153402c800b026a14e2006c20d001a109c29c85ff0a99003609a83d5008e0f84128868f04c9002e1f38321001e016c00f838b006d0026003844300f60b7c0298592800f001c005800907d6063c0ba83e70bfe001c371800306920e741cd83b700aa030c1688099009a062400c807a8013001c004800b87320eac1d4801b0089002600383e70012101c091800b07360edc11280c28017) (q (ReplayFast.packedGroup 2 0xa0420d85088007001c3018003007600d4019800505c6082c362801a8007001c221807b000e0f9c1a18079000e180c0018595084e13f42b18599001e00e2001c009000e0f9c19084430c06000c1f080510016159427c856f04a20e3421385730056016400786f50a5a007c02b8135036a0f2c21e84be8017) (ReplayFast.packedGroup 1 0x2750062000c06f800309a6197c00380050006000400781090cbd001e000819e800b134c001865f0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866923 : (runProg 5 (evenMask 217) (s1866923,get4 s1866923 0) p1866923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h61 h64 h76 h100 h105 h107 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866923 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1736,Z3257,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z628 u69 69),(R u44 Z2238 44),Z3837,(R Z628 u69 69)⟩,⟨(R u70 Z1086 70),Z2583,(R Z4024 u76 76),(R u70 Z1086 70)⟩,⟨Z1383,Z2797,Z4118,Z1383⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1900 u69 69),(R u64 Z3276 64),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z727 71),Z2361,Z3912,(R u71 Z727 71)⟩,⟨(R u71 Z1155 71),Z2647,Z4043,(R u71 Z1155 71)⟩,⟨Z1465,Z2844,Z4138,Z1465⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z2000 71),Z3408,(R u71 Z311 71)⟩,⟨Z884,Z2418,Z3946,Z884⟩,⟨(R u121 Z1252 121),Z2686,Z4066,(R u121 Z1252 121)⟩,⟨Z1516,(R Z2909 u128 128),Z4157,Z1516⟩⟩,⟨⟨Z443,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3763,Z443⟩,⟨Z951,(R u121 Z2516 121),Z3976,Z951⟩,⟨(R Z1320 u122 122),Z2755,(R Z4102 u100 100),(R Z1320 u122 122)⟩,⟨Z1579,(R u57 Z3013 57),Z1579,Z1579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1744,(R (R Z3261 u125 125) u128 128),(R u65 Z25 65)⟩,⟨(R u70 Z668 70),Z2304,Z3866,(R u70 Z668 70)⟩,⟨(R u70 Z1100 70),(R Z2592 u122 122),(R Z4028 u76 76),(R u70 Z1100 70)⟩,⟨(R u32 Z1392 32),Z2803,Z4122,(R u32 Z1392 32)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u70 Z1940 70),(R u64 (R u32 Z3280 32) 64),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z824 65),Z2366,(R Z3920 u107 107),(R u65 Z824 65)⟩,⟨Z1190,Z2654,Z4048,Z1190⟩,⟨(R Z1476 u125 125),Z2849,Z4143,(R Z1476 u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2059 u100 100),Z3563,(R u71 (R u70 Z343 70) 71)⟩,⟨Z894,Z2463,(R Z3956 u100 100),Z894⟩,⟨(R u121 Z1260 121),(R Z2696 u100 100),Z4071,(R u121 Z1260 121)⟩,⟨(R Z1528 u96 96),(R u57 Z2928 57),Z4162,(R Z1528 u96 96)⟩⟩,⟨⟨(R Z468 u76 76),(R u44 Z2225 44),Z3780,(R Z468 u76 76)⟩,⟨Z992,(R u121 Z2525 121),(R Z3992 u100 100),Z992⟩,⟨Z1346,Z2780,(R Z4106 u100 100),Z1346⟩,⟨(R Z1584 u96 96),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z1584 u96 96),(R Z1584 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1803,(R u64 Z3267 64),(R u65 Z32 65)⟩,⟨(R u70 Z676 70),(R Z2326 u125 125),Z3881,(R u70 Z676 70)⟩,⟨(R u71 Z1139 71),Z2618,Z4032,(R u71 Z1139 71)⟩,⟨(R (R Z1422 u76 76) u96 96),Z2811,(R Z4126 u107 107),(R (R Z1422 u76 76) u96 96)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u70 Z1947 70),(R u64 (R u32 Z3284 32) 64),(R u6 (R Z264 u5 5) 6)⟩,⟨Z840,Z2371,Z3928,Z840⟩,⟨Z1216,Z2663,(R Z4053 u107 107),Z1216⟩,⟨(R Z1480 u125 125),Z2857,Z4147,(R Z1480 u125 125)⟩⟩,⟨⟨(R u65 Z396 65),(R u57 Z2076 57),Z3570,(R u65 Z396 65)⟩,⟨Z924,(R (R Z2486 u108 108) u128 128),(R Z3960 u107 107),Z924⟩,⟨Z1291,Z2742,Z4076,Z1291⟩,⟨Z1534,(R u57 Z2951 57),Z4166,Z1534⟩⟩,⟨⟨(R (R Z522 u76 76) u107 107),(R u44 Z2229 44),Z3789,(R (R Z522 u76 76) u107 107)⟩,⟨Z1032,(R u121 Z2532 121),(R Z4015 u76 76),Z1032⟩,⟨(R Z1372 u123 123),Z2784,(R Z4110 u100 100),(R Z1372 u123 123)⟩,⟨(R u65 Z1676 65),(R Z3183 u61 61),(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1886,(R u64 (R u32 Z3271 32) 64),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z720 71),Z2356,(R Z3904 u76 76),(R u71 Z720 71)⟩,⟨(R u71 Z1148 71),(R Z2642 u123 123),Z4039,(R u71 Z1148 71)⟩,⟨Z1457,Z2837,(R Z4130 u107 107),Z1457⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z1993 71),Z3331,(R u70 (R Z280 u69 69) 70)⟩,⟨Z860,Z2410,Z3936,Z860⟩,⟨(R u57 Z1229 57),Z2678,Z4059,(R u57 Z1229 57)⟩,⟨Z1488,Z2897,Z4152,Z1488⟩⟩,⟨⟨(R u65 Z411 65),(R u57 Z2083 57),Z3577,(R u65 Z411 65)⟩,⟨Z942,(R u57 Z2493 57),Z3968,Z942⟩,⟨Z1307,(R Z2751 u125 125),Z4083,Z1307⟩,⟨Z1573,(R u57 Z2955 57),Z1573,Z1573⟩⟩,⟨⟨Z616,(R u44 Z2233 44),Z3823,Z616⟩,⟨Z1045,Z2565,(R (R Z4020 u76 76) u100 100),Z1045⟩,⟨Z1377,Z2788,Z4114,Z1377⟩,⟨Z1705,(R (R Z3208 u125 125) u128 128),Z1705,Z1705⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1741 u100 100),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z21 65)⟩,⟨Z633,(R u44 Z2240 44),Z3839,Z633⟩,⟨(R u70 Z1089 70),(R Z2588 u122 122),(R Z4025 u76 76),(R u70 Z1089 70)⟩,⟨(R u32 Z1386 32),Z2800,Z4119,(R u32 Z1386 32)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1901 u69 69),(R u64 (R u32 Z3277 32) 64),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z730 71),Z2362,(R Z3916 u100 100),(R u71 Z730 71)⟩,⟨(R u71 Z1156 71),Z2650,Z4044,(R u71 Z1156 71)⟩,⟨Z1466,Z2845,Z4140,Z1466⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z2002 71),Z3417,(R u71 Z312 71)⟩,⟨Z886,Z2422,Z3948,Z886⟩,⟨(R u121 Z1255 121),Z2688,(R Z4067 u107 107),(R u121 Z1255 121)⟩,⟨Z1517,(R Z2910 u128 128),Z4158,Z1517⟩⟩,⟨⟨Z454,(R (R Z2168 u105 105) u122 122),Z3775,Z454⟩,⟨Z975,(R u121 Z2519 121),Z3978,Z975⟩,⟨Z1322,Z2758,(R (R Z4103 u100 100) u107 107),Z1322⟩,⟨(R Z1581 u96 96),(R u57 Z3014 57),(R Z1581 u96 96),(R Z1581 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1745 u100 100),(R (R Z3263 u123 123) u125 125),(R u65 Z26 65)⟩,⟨(R u70 Z670 70),Z2317,Z3868,(R u70 Z670 70)⟩,⟨(R u70 Z1102 70),Z2594,(R Z4029 u76 76),(R u70 Z1102 70)⟩,⟨Z1405,Z2806,(R Z4123 u107 107),Z1405⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u70 Z1941 70),(R u64 Z3281 64),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z826 65),Z2367,Z3924,(R u65 Z826 65)⟩,⟨Z1196,Z2657,Z4049,Z1196⟩,⟨(R Z1477 u125 125),Z2850,Z4144,(R Z1477 u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z2060 u100 100),Z3566,(R u71 (R u70 Z344 70) 71)⟩,⟨Z895,(R (R Z2482 u108 108) u128 128),Z3957,Z895⟩,⟨(R u121 Z1261 121),(R Z2697 u100 100),Z4072,(R u121 Z1261 121)⟩,⟨(R Z1529 u96 96),(R (R u57 Z2929 57) u61 61),Z4163,(R Z1529 u96 96)⟩⟩,⟨⟨(R Z469 u76 76),(R u44 Z2226 44),Z3784,(R Z469 u76 76)⟩,⟨Z998,(R u121 Z2528 121),(R Z3995 u107 107),Z998⟩,⟨Z1349,Z2781,(R Z4107 u100 100),Z1349⟩,⟨(R Z1585 u96 96),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),(R Z1585 u96 96),(R Z1585 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1852,(R u64 (R u32 Z3268 32) 64),(R u65 Z33 65)⟩,⟨(R u70 Z677 70),(R (R Z2327 u105 105) u125 125),Z3882,(R u70 Z677 70)⟩,⟨(R u71 Z1142 71),Z2619,(R Z4036 u100 100),(R u71 Z1142 71)⟩,⟨Z1428,Z2817,(R Z4127 u107 107),Z1428⟩⟩,⟨⟨(R u70 Z277 70),(R u70 Z1949 70),Z3317,(R u70 Z277 70)⟩,⟨Z849,Z2372,Z3930,Z849⟩,⟨(R u57 Z1220 57),Z2674,Z4056,(R u57 Z1220 57)⟩,⟨Z1481,Z2859,Z4148,Z1481⟩⟩,⟨⟨(R u65 Z399 65),(R u57 Z2078 57),Z3572,(R u65 Z399 65)⟩,⟨Z925,(R (R Z2487 u108 108) u128 128),Z3964,Z925⟩,⟨Z1292,(R Z2747 u125 125),(R Z4078 u100 100),Z1292⟩,⟨(R u32 Z1535 32),(R u57 Z2952 57),Z4167,(R u32 Z1535 32)⟩⟩,⟨⟨(R (R Z525 u76 76) u107 107),(R u44 Z2230 44),Z3792,(R (R Z525 u76 76) u107 107)⟩,⟨Z1034,Z2537,(R Z4016 u76 76),Z1034⟩,⟨(R Z1374 u123 123),Z2785,(R Z4111 u100 100),(R Z1374 u123 123)⟩,⟨(R u65 Z1679 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1889,(R u64 (R u32 Z3273 32) 64),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z721 71),Z2358,Z3906,(R u71 Z721 71)⟩,⟨(R u71 Z1150 71),(R Z2644 u123 123),Z4040,(R u71 Z1150 71)⟩,⟨Z1459,Z2840,(R Z4131 u107 107),Z1459⟩⟩,⟨⟨(R u71 Z308 71),(R u71 Z1994 71),Z3335,(R u71 Z308 71)⟩,⟨Z873,Z2411,Z3938,Z873⟩,⟨(R u121 Z1246 121),Z2680,Z4061,(R u121 Z1246 121)⟩,⟨Z1512,Z2904,Z4153,Z1512⟩⟩,⟨⟨Z421,Z2161,Z3579,Z421⟩,⟨Z945,(R u57 Z2496 57),Z3970,Z945⟩,⟨(R Z1317 u122 122),(R Z2752 u125 125),Z4085,(R Z1317 u122 122)⟩,⟨Z1575,(R u57 Z2956 57),Z1575,Z1575⟩⟩,⟨⟨Z622,(R u44 Z2235 44),Z3830,Z622⟩,⟨Z1048,Z2570,(R Z4021 u76 76),Z1048⟩,⟨Z1378,Z2793,Z4115,Z1378⟩,⟨Z1707,(R (R Z3209 u122 122) u125 125),Z1707,Z1707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1742 u100 100),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z22 65)⟩,⟨(R u70 Z664 70),(R u44 Z2241 44),Z3841,(R u70 Z664 70)⟩,⟨(R u70 Z1091 70),(R Z2589 u122 122),(R Z4026 u76 76),(R u70 Z1091 70)⟩,⟨(R u32 Z1387 32),Z2801,Z4120,(R u32 Z1387 32)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u70 Z1935 70),(R u64 Z3278 64),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z732 71),Z2363,Z3917,(R u71 Z732 71)⟩,⟨Z1158,Z2651,Z4046,Z1158⟩,⟨Z1468,Z2846,Z4141,Z1468⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z2004 71),Z3500,(R u71 Z313 71)⟩,⟨Z889,Z2424,Z3950,Z889⟩,⟨(R u121 Z1257 121),Z2691,Z4068,(R u121 Z1257 121)⟩,⟨Z1525,(R u57 Z2926 57),Z4160,Z1525⟩⟩,⟨⟨Z457,(R (R Z2169 u108 108) u122 122),Z3776,Z457⟩,⟨Z977,(R u121 Z2522 121),(R Z3980 u76 76),Z977⟩,⟨Z1344,Z2764,(R Z4104 u100 100),Z1344⟩,⟨(R Z1582 u96 96),(R u57 Z3015 57),(R Z1582 u96 96),(R Z1582 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1754,(R u64 Z3265 64),(R u65 Z27 65)⟩,⟨(R u70 Z673 70),(R (R Z2323 u105 105) u125 125),Z3875,(R u70 Z673 70)⟩,⟨(R u70 Z1103 70),Z2615,(R Z4030 u76 76),(R u70 Z1103 70)⟩,⟨Z1410,Z2807,(R Z4124 u107 107),Z1410⟩⟩,⟨⟨Z161,(R u70 Z1944 70),(R u64 (R u32 Z3282 32) 64),Z161⟩,⟨(R u65 Z832 65),Z2368,Z3926,(R u65 Z832 65)⟩,⟨(R Z1210 u96 96),Z2659,(R Z4051 u100 100),(R Z1210 u96 96)⟩,⟨(R Z1478 u125 125),Z2855,Z4145,(R Z1478 u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2067 57),Z3568,(R u71 (R u70 Z345 70) 71)⟩,⟨Z897,(R (R Z2484 u108 108) u128 128),Z3958,Z897⟩,⟨Z1263,Z2700,Z4073,Z1263⟩,⟨(R Z1530 u96 96),(R u121 Z2943 121),Z4164,(R Z1530 u96 96)⟩⟩,⟨⟨Z478,(R u44 Z2227 44),Z3786,Z478⟩,⟨Z1001,(R u121 Z2529 121),(R Z3996 u107 107),Z1001⟩,⟨(R Z1370 u123 123),Z2782,(R Z4108 u100 100),(R Z1370 u123 123)⟩,⟨(R u65 Z1670 65),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1880,(R u64 Z3269 64),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z679 70),(R (R Z2328 u105 105) u125 125),Z3883,(R u70 Z679 70)⟩,⟨(R u71 Z1144 71),Z2624,Z4037,(R u71 Z1144 71)⟩,⟨(R Z1451 u61 61),Z2833,(R Z4128 u107 107),(R Z1451 u61 61)⟩⟩,⟨⟨(R u70 Z278 70),(R u70 Z1950 70),Z3319,(R u70 Z278 70)⟩,⟨Z854,Z2374,Z3932,Z854⟩,⟨(R u57 Z1223 57),Z2675,Z4057,(R u57 Z1223 57)⟩,⟨(R u32 Z1482 32),Z2886,Z4149,(R u32 Z1482 32)⟩⟩,⟨⟨(R u65 Z402 65),(R u57 Z2080 57),Z3574,(R u65 Z402 65)⟩,⟨Z928,Z2488,Z3966,Z928⟩,⟨Z1293,(R Z2748 u125 125),Z4079,Z1293⟩,⟨(R u32 Z1538 32),(R u57 Z2953 57),(R u32 Z1538 32),(R u32 Z1538 32)⟩⟩,⟨⟨Z590,(R u44 Z2231 44),Z3803,Z590⟩,⟨Z1041,Z2562,(R Z4017 u76 76),Z1041⟩,⟨Z1375,Z2786,(R Z4112 u100 100),Z1375⟩,⟨(R u65 Z1685 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z1685 65),(R u65 Z1685 65)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1892,(R u64 (R u32 Z3274 32) 64),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z723 71),Z2359,Z3908,(R u71 Z723 71)⟩,⟨(R u71 Z1152 71),(R Z2645 u123 123),Z4041,(R u71 Z1152 71)⟩,⟨Z1460,Z2841,Z4134,Z1460⟩⟩,⟨⟨(R u71 Z309 71),(R u71 Z1997 71),Z3339,(R u71 Z309 71)⟩,⟨Z875,Z2412,Z3942,Z875⟩,⟨(R u121 Z1249 121),Z2682,Z4063,(R u121 Z1249 121)⟩,⟨Z1513,(R Z2906 u128 128),Z4154,Z1513⟩⟩,⟨⟨Z424,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3591,Z424⟩,⟨Z948,(R u57 Z2497 57),Z3972,Z948⟩,⟨(R Z1318 u122 122),Z2753,Z4086,(R Z1318 u122 122)⟩,⟨Z1576,(R u57 Z3010 57),Z1576,Z1576⟩⟩,⟨⟨Z625,(R u44 Z2236 44),Z3833,Z625⟩,⟨(R Z1051 u69 69),Z2573,(R (R Z4022 u76 76) u107 107),(R Z1051 u69 69)⟩,⟨(R u32 Z1380 32),Z2794,Z4116,(R u32 Z1380 32)⟩,⟨Z1724,Z3211,Z1724,Z1724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1743 u100 100),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z23 65)⟩,⟨(R u70 Z667 70),(R u44 Z2243 44),Z3861,(R u70 Z667 70)⟩,⟨(R u70 Z1093 70),(R Z2591 u122 122),(R Z4027 u76 76),(R u70 Z1093 70)⟩,⟨Z1389,Z2802,Z4121,Z1389⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u70 Z1938 70),(R u64 (R u32 Z3279 32) 64),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z786 u76 76) u96 96),Z2365,Z3918,(R (R Z786 u76 76) u96 96)⟩,⟨(R u32 Z1168 32),Z2653,Z4047,(R u32 Z1168 32)⟩,⟨Z1471,Z2847,Z4142,Z1471⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2005,Z3512,(R u71 (R Z314 u69 69) 71)⟩,⟨Z892,(R Z2433 u107 107),Z3952,Z892⟩,⟨(R u121 Z1258 121),(R Z2694 u100 100),Z4070,(R u121 Z1258 121)⟩,⟨Z1526,(R u57 Z2927 57),Z4161,Z1526⟩⟩,⟨⟨Z466,(R u44 Z2224 44),Z3778,Z466⟩,⟨Z979,(R u121 Z2523 121),Z3986,Z979⟩,⟨Z1345,Z2770,(R Z4105 u100 100),Z1345⟩,⟨(R Z1583 u96 96),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),(R Z1583 u96 96),(R Z1583 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1794 u100 100) u107 107),(R u64 Z3266 64),(R u65 Z31 65)⟩,⟨(R u70 Z674 70),(R (R Z2325 u105 105) u125 125),Z3876,(R u70 Z674 70)⟩,⟨Z1105,Z2616,(R Z4031 u76 76),Z1105⟩,⟨Z1416,Z2808,(R Z4125 u107 107),Z1416⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u70 Z1946 70),(R u64 (R u32 Z3283 32) 64),(R (R Z189 u76 76) u100 100)⟩,⟨(R u65 Z835 65),Z2369,Z3927,(R u65 Z835 65)⟩,⟨(R Z1214 u96 96),Z2660,Z4052,(R Z1214 u96 96)⟩,⟨(R Z1479 u125 125),Z2856,Z4146,(R Z1479 u125 125)⟩⟩,⟨⟨Z391,(R u57 Z2070 57),Z3569,Z391⟩,⟨Z907,(R Z2485 u128 128),(R Z3959 u107 107),Z907⟩,⟨Z1269,(R Z2721 u61 61),Z4075,Z1269⟩,⟨(R Z1533 u96 96),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4165,(R Z1533 u96 96)⟩⟩,⟨⟨Z484,(R u44 Z2228 44),Z3787,Z484⟩,⟨Z1003,(R u121 Z2531 121),Z4000,Z1003⟩,⟨(R Z1371 u123 123),Z2783,(R Z4109 u100 100),(R Z1371 u123 123)⟩,⟨(R u65 Z1673 65),Z3158,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1883,(R u64 Z3270 64),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u71 Z714 71),Z2329,Z3902,(R u71 Z714 71)⟩,⟨(R u71 Z1146 71),(R Z2641 u123 123),(R Z4038 u107 107),(R u71 Z1146 71)⟩,⟨Z1455,Z2834,(R Z4129 u107 107),Z1455⟩⟩,⟨⟨(R u70 Z279 70),(R u70 Z1951 70),Z3323,(R u70 Z279 70)⟩,⟨Z858,Z2382,Z3934,Z858⟩,⟨(R u57 Z1226 57),Z2677,Z4058,(R u57 Z1226 57)⟩,⟨(R u32 Z1485 32),Z2891,Z4151,(R u32 Z1485 32)⟩⟩,⟨⟨(R u65 Z405 65),(R u57 Z2081 57),Z3575,(R u65 Z405 65)⟩,⟨Z937,(R u57 Z2490 57),Z3967,Z937⟩,⟨Z1297,(R Z2750 u125 125),(R Z4080 u107 107),Z1297⟩,⟨Z1571,(R u57 Z2954 57),Z1571,Z1571⟩⟩,⟨⟨Z599,(R u44 Z2232 44),Z3805,Z599⟩,⟨Z1043,Z2563,(R Z4018 u76 76),Z1043⟩,⟨(R u32 Z1376 32),Z2787,(R Z4113 u107 107),(R u32 Z1376 32)⟩,⟨Z1693,(R (R (R Z3207 u122 122) u125 125) u128 128),Z1693,Z1693⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1895,(R u64 Z3275 64),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z726 71),Z2360,Z3910,(R u71 Z726 71)⟩,⟨(R u71 Z1153 71),(R Z2646 u123 123),Z4042,(R u71 Z1153 71)⟩,⟨Z1462,Z2843,Z4136,Z1462⟩⟩,⟨⟨(R u71 Z310 71),(R u71 Z1999 71),Z3372,(R u71 Z310 71)⟩,⟨Z880,Z2416,(R Z3944 u76 76),Z880⟩,⟨(R u121 Z1251 121),Z2684,(R Z4065 u100 100),(R u121 Z1251 121)⟩,⟨Z1514,(R Z2907 u128 128),Z4156,Z1514⟩⟩,⟨⟨Z437,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3620,Z437⟩,⟨Z950,(R u57 Z2499 57),Z3974,Z950⟩,⟨(R Z1319 u122 122),Z2754,Z4088,(R Z1319 u122 122)⟩,⟨Z1578,(R u57 Z3011 57),Z1578,Z1578⟩⟩,⟨⟨(R Z627 u69 69),(R u44 Z2237 44),Z3835,(R Z627 u69 69)⟩,⟨(R Z1053 u69 69),Z2579,(R Z4023 u76 76),(R Z1053 u69 69)⟩,⟨(R u32 Z1381 32),Z2796,Z4117,(R u32 Z1381 32)⟩,⟨Z1727,(R Z3237 u61 61),Z1727,Z1727⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1866923 ok1866923)
