import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 132507192090855) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 3285391) (lf 99517145063587) (lf 99517145063587)) (lf 855786745484361882) (lf 999917878962077846)) (node (node (lf 10403094675) (lf 16711884985) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 15301927012) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588483047582) (lf 9298167940976811278492)) (node (node (lf 84628054252196339615170568) (lf 3162383) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62125695672361) (lf 128654940913716) (lf 62125695672361) (lf 62125695672361)) (lf 127008023044291) (lf 107598678076773038304280612)) (node (node (lf 4228128799) (lf 3473723) (lf 4228128799) (lf 4228128799)) (node (lf 101717107859607) (lf 139652204838996) (lf 101717107859607) (lf 101717107859607)) (lf 7449731143) (lf 1117020816129425576))) (node (node (node (lf 1220741) (lf 9372026984762097385646) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 3187075) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665309) (lf 136904298930329)) (node (node (lf 83418980732527781374738436) (lf 14093884496544902529086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1053944578930204834) (lf 1835025) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12953526433) (lf 122610245099727)) (node (node (lf 7969822190145161576584) (lf 3408153) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 16644489270) (lf 3557187603) (lf 3557187603)) (lf 58829174317131) (lf 1062977070778040484)) (node (node (lf 14966579351) (lf 3375433) (lf 14966579351) (lf 14966579351)) (node (lf 35737953542185) (lf 139652607492186) (lf 35737953542185) (lf 35737953542185)) (lf 123709085573325) (lf 129207851638955))) (node (node (node (lf 630789) (lf 16175145137) (lf 630789) (lf 630789)) (node (lf 100617059360931) (lf 12885991488) (lf 100617059360931) (lf 100617059360931)) (lf 1564735) (lf 122610379350219)) (node (node (lf 17044108140563) (lf 16980582625) (lf 17044108140563) (lf 17044108140563)) (node (lf 11879686309) (lf 15033630744) (lf 11879686309) (lf 11879686309)) (lf 46734143692867) (lf 15101305049)) (node (node (lf 120407194820755) (lf 3309861) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 12885491776) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 131407143526599)) (node (node (lf 1335331) (lf 3359063) (lf 1335331) (lf 1335331)) (node (lf 106115288703129) (lf 16644882534) (lf 106115288703129) (lf 106115288703129)) (lf 64327672045589) (lf 132507057873069))) (node (node (node (lf 270353) (lf 679987) (lf 270353) (lf 270353)) (node (lf 128104447402149) (lf 139271) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405487) (lf 123709890977949)) (node (node (lf 118209782161559) (lf 3293443) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468967) (lf 125355600674856) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 6241361941) (lf 3375413) (lf 6241361941) (lf 6241361941)) (node (lf 103916265447573) (lf 15301640264) (lf 103916265447573) (lf 103916265447573)) (lf 15906480331) (lf 62129454227497)) (node (node (lf 15235080355) (lf 3391845) (lf 15235080355) (lf 15235080355)) (lf 94905178115550791936065562) (lf 990910679573102740) (lf 9298240007368015970476)))) (node (node (node (node (lf 1204359) (lf 132507192058031) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 3457393) (lf 125906229436579) (lf 125906229436579)) (lf 35738222026781) (lf 48934106603545)) (node (node (lf 12013756563) (lf 8523833435) (lf 12013756563) (lf 12013756563)) (node (lf 102816082665643) (lf 2031623) (lf 102816082665643) (lf 102816082665643)) (lf 35738356162593) (lf 52232909938719)) (node (node (lf 101715094462613) (lf 3293455) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318524526761) (lf 139650057355316) (lf 97318524526761) (lf 97318524526761)) (lf 1035945575395639430) (lf 107598678076773038304034852)) (node (node (lf 4228112407) (lf 3350935) (lf 4228112407) (lf 4228112407)) (node (lf 855785096552530086) (lf 126458199326806) (lf 855785096552530086) (lf 855785096552530086)) (lf 14966989007) (lf 109412288176133265261609034))) (node (node (node (lf 188423) (lf 62129722695761) (lf 188423) (lf 188423)) (node (lf 56628003266595) (lf 3383707) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138605) (lf 1117015867454570648)) (node (node (lf 117108525670547) (lf 115457101795695841518534718) (lf 117108525670547) (lf 117108525670547)) (node (lf 3020251173) (lf 2064401) (lf 3020251173) (lf 3020251173)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 32437539397651) (lf 3522841) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840803) (lf 12482838586) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 1892455)) (node (node (lf 35736342749213) (lf 3490121) (lf 35736342749213) (lf 35736342749213)) (node (lf 11511025036863824265240) (lf 16107962480) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1080987069898653840) (lf 1062978719843958954))) (node (node (node (lf 1679517) (lf 958563) (lf 1679517) (lf 1679517)) (node (lf 6715398561535624495238) (lf 14362386518) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956091) (lf 122060556427466)) (node (node (lf 47830836387863) (lf 16980385985) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218149) (lf 131951596797976) (lf 15906218149) (lf 15906218149)) (lf 46734412161093) (lf 15101272273)) (node (node (lf 981871590655615122) (lf 3309863) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339638464533) (lf 15033958464) (lf 31339638464533) (lf 31339638464533)) (lf 5436448843) (lf 1071984270166999206)) (node (node (lf 6644080675) (lf 3490135) (lf 6644080675) (lf 6644080675)) (node (lf 136901614280857) (lf 16644915306) (lf 136901614280857) (lf 136901614280857)) (lf 102762974726248130400632852) (lf 139104127639757))) (node (node (node (lf 1319057) (lf 7852564565) (lf 1319057) (lf 1319057)) (node (lf 128105521160357) (lf 12080021511) (lf 128105521160357) (lf 128105521160357)) (lf 106115691372703) (lf 139103053766861)) (node (node (lf 118209782210711) (lf 3449251) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819243183) (lf 16644374568) (lf 12819243183) (lf 12819243183)) (lf 47833655337027) (lf 15369789603)) (node (node (lf 12684861595) (lf 3506485) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163571348) (lf 2031688) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738501) (lf 136904835916005)) (node (node (lf 1351717) (lf 3539301) (lf 1351717) (lf 1351717)) (lf 105016045559963) (lf 103367511432038939215151174) (lf 69826572574827)))) (node (node (node (node (lf 1597587) (lf 131407411994799) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 3391859) (lf 125906229502117) (lf 125906229502117)) (lf 35738221977629) (lf 136903762043093)) (node (node (lf 46730922074131) (lf 8255135803) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167038635) (lf 17046757502) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779502624) (lf 69825364418591)) (node (node (lf 101715631349909) (lf 3522835) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855234388183685070992) (lf 116560447045686) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 40136939708425) (lf 130307497681093)) (node (node (lf 10805829787) (lf 3473729) (lf 10805829787) (lf 10805829787)) (node (lf 855784546461073558) (lf 16913186902) (lf 855784546461073558) (lf 855784546461073558)) (lf 14966972615) (lf 109412288176132714901618730))) (node (node (node (lf 1237127) (lf 13577312605488510795824) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 3506559) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472861) (lf 51133398212635)) (node (node (lf 117110136316053) (lf 17114833145) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315267629) (lf 98966247473176) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 9371954918371161194654)) (node (node (lf 10404224882845128286226) (lf 3490079) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170915) (lf 15033909306) (lf 12148170915) (lf 12148170915)) (lf 129206509478091) (lf 108203214755541699262988326)) (node (node (lf 10625612834976808796176) (lf 3178833) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 136901614297269) (lf 126459138850916) (lf 136901614297269) (lf 136901614297269)) (lf 5704933395) (lf 62129722712141))) (node (node (node (lf 1302663) (lf 974947) (lf 1302663) (lf 1302663)) (node (lf 8486322024707295297670) (lf 15436128358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823350956063) (lf 122060489179290)) (node (node (lf 47832447049751) (lf 1144052859925168320) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719403) (lf 98967321215016) (lf 3288719403) (lf 3288719403)) (lf 97926681079912863791333380) (lf 6913040483)) (node (node (lf 1286173) (lf 3457321) (lf 1286173) (lf 1286173)) (node (lf 93091568007182266614972436) (lf 131954281152576) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 6241787981) (lf 1908841)) (node (node (lf 3422904355) (lf 3490139) (lf 3422904355) (lf 3422904355)) (node (lf 7084382990303170461848) (lf 16913399920) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 121510599237829) (lf 132507057823917))) (node (node (node (lf 1543675923) (lf 8523800679) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123428) (lf 12885426183) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866551) (lf 123709890928797)) (node (node (lf 7896026205551489900678) (lf 3383707) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040452267) (lf 102266661453876) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 15772442819)) (node (node (lf 14832378013) (lf 3424567) (lf 14832378013) (lf 14832378013)) (node (lf 1499191) (lf 119860995244116) (lf 1499191) (lf 1499191)) (lf 1695823) (lf 136904835915945)) (node (node (lf 29140078370853) (lf 3457383) (lf 29140078370853) (lf 29140078370853)) (lf 105015911276715) (lf 103367511432038389123694614) (lf 62129856897071)))) (node (node (node (node (lf 172037) (lf 140203773452463) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 3539315) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187757) (lf 136903762043033)) (node (node (lf 46731190542357) (lf 139104060407996) (lf 46731190542357) (lf 46731190542357)) (node (lf 129205167022243) (lf 12080783412) (lf 129205167022243) (lf 129205167022243)) (lf 12953575609) (lf 140202833862875)) (node (node (lf 6789122479188201341064) (lf 3162391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466419) (lf 125356540198966) (lf 1466419) (lf 1466419)) (lf 99135754527527676485877828) (lf 130307766132901)) (node (node (lf 10671579287) (lf 3342661) (lf 10671579287) (lf 10671579287)) (node (lf 31339772813337) (lf 128657491050586) (lf 31339772813337) (lf 31339772813337)) (lf 1712209) (lf 130307900137643))) (node (node (node (lf 79790579942186610048679940) (lf 16175194345) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 11275378728) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697964) (lf 104576584825608357357961242)) (node (node (lf 7822230218758660702340) (lf 17114800369) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686315) (lf 10201137176) (lf 11879686315) (lf 11879686315)) (lf 15235342531) (lf 15101321433)) (node (node (lf 102814874558611) (lf 3277089) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (lf 120410416439491) (lf 128108608643239)) (node (node (lf 7084274890716363292816) (lf 3424597) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 101717107875993) (lf 16913301604) (lf 101717107875993) (lf 101717107875993)) (lf 6107586627) (lf 62129722662957))) (node (node (node (lf 1695903) (lf 1007699) (lf 1695903) (lf 1695903)) (node (lf 89464347826474012186542088) (lf 2031749) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823216705583) (lf 1567303803656044572)) (node (node (lf 100615582834835) (lf 3195139) (lf 100615582834835) (lf 100615582834835)) (node (lf 3154468903) (lf 11274879016) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 7181492323)) (node (node (lf 2214830101) (lf 3244331) (lf 2214830101) (lf 2214830101)) (node (lf 101716973740181) (lf 14227767368) (lf 101716973740181) (lf 101716973740181)) (lf 100344827939109294114947140) (lf 62129454243913)) (node (node (lf 12013838499) (lf 3318163) (lf 12013838499) (lf 12013838499)) (node (lf 1531963) (lf 17047715966) (lf 1531963) (lf 1531963)) (lf 120960776315076) (lf 139104127590573))) (node (node (node (lf 3422740499) (lf 7986798647) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034107016) (lf 14362001415) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551833759) (lf 139103053717661)) (node (node (lf 48930482233367) (lf 3244301) (lf 48930482233367) (lf 48930482233367)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98531217785703672605851654) (lf 59930162520101)) (node (node (lf 8117414157133615939732) (lf 3178809) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 93696104730989123407757334) (lf 128657088397396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449747535) (lf 136905372803241)) (node (node (lf 88253503491431971867082756) (lf 3391851) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295844221098) (lf 122609976533143) (lf 61030076833871))))) (node (node (node (node (node (lf 1204357) (lf 132507192090831) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 3375473) (lf 125905424130211) (lf 125905424130211)) (lf 1548349) (lf 122060220711062)) (node (node (lf 12013707411) (lf 136904835801273) (lf 12013707411) (lf 12013707411)) (node (lf 58827831861283) (lf 15436144742) (lf 58827831861283) (lf 58827831861283)) (lf 9371806279240076607646) (lf 9298167940976408625308)) (node (node (lf 84628054252200188107210760) (lf 3211535) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62126769446957) (lf 131953475846196) (lf 62126769446957) (lf 62126769446957)) (lf 127008023109831) (lf 107598382910851810972958756)) (node (node (lf 6375612447) (lf 3522875) (lf 6375612447) (lf 6375612447)) (node (lf 105015642841239) (lf 119861129461846) (lf 105015642841239) (lf 105015642841239)) (lf 7449862223) (lf 1117024664621465768))) (node (node (node (lf 1351813) (lf 1974385) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 3219847) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021045) (lf 1117015867454570708)) (node (node (lf 99516071190675) (lf 14093884496544902398014) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053944579064422562) (lf 1835153) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7121298999747529801888) (lf 140202699612375)) (node (node (lf 7969822190145161560200) (lf 3424537) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959873587) (lf 16912924726) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 1044961022799544484)) (node (node (lf 14966841503) (lf 3408201) (lf 14966841503) (lf 14966841503)) (node (lf 35737953542169) (lf 15302656100) (lf 35737953542169) (lf 35737953542169)) (lf 1008921229322190992) (lf 1071986469458690250))) (node (node (node (lf 630829) (lf 8892402629997261095088) (lf 630829) (lf 630829)) (node (lf 127005338427555) (lf 1089608) (lf 127005338427555) (lf 127005338427555)) (lf 35738356244535) (lf 122610379350171)) (node (node (lf 30238247673875) (lf 16980582593) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685025453) (lf 125354526933016) (lf 12685025453) (lf 12685025453)) (lf 55530236715075) (lf 15101305041)) (node (node (lf 120409073901723) (lf 3162407) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638579237) (lf 116561118134336) (lf 31339638579237) (lf 31339638579237)) (lf 1053955576194228418) (lf 127008828350631)) (node (node (lf 2617548835) (lf 3408215) (lf 2617548835) (lf 2617548835)) (node (lf 136902151184565) (lf 16913317990) (lf 136902151184565) (lf 136902151184565)) (lf 64327135043605) (lf 139104127639781))) (node (node (node (lf 401425) (lf 111830139851395718072385586) (lf 401425) (lf 401425)) (node (lf 128105521160359) (lf 10200743943) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405471) (lf 121510733455565)) (node (node (lf 100615985488019) (lf 3326211) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 126455112319016) (lf 7449600047) (lf 7449600047)) (lf 1026937276964839556) (lf 15504023779)) (node (node (lf 6241624093) (lf 3391797) (lf 6241624093) (lf 6241624093)) (node (lf 101716973625493) (lf 15435874376) (lf 101716973625493) (lf 101716973625493)) (lf 14027432133) (lf 57731139051561)) (node (node (lf 12013887651) (lf 3424613) (lf 12013887651) (lf 12013887651)) (lf 94905178124557991190806554) (lf 1761367) (lf 9298240007367613317292)))) (node (node (node (node (lf 1335431) (lf 140203907735727) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 3482023) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504365) (lf 48934106505241)) (node (node (lf 801725406134829203) (lf 8523833403) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129204361732267) (lf 2031751) (lf 129204361732267) (lf 129204361732267)) (lf 96716463925156082222497824) (lf 69825364451407)) (node (node (lf 119307280507029) (lf 3326223) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751783085) (lf 102266795671606) (lf 106114751783085) (lf 106114751783085)) (lf 1035945575865442438) (lf 130307766132963)) (node (node (lf 6375596055) (lf 3375425) (lf 6375596055) (lf 6375596055)) (node (lf 855785096552530070) (lf 128657222615126) (lf 855785096552530070) (lf 855785096552530070)) (lf 13893198023) (lf 109412288176133265261609002))) (node (node (node (lf 319495) (lf 62129722695729) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 3408255) (lf 56628540137507) (lf 56628540137507)) (lf 106115557138589) (lf 1117015867454554264)) (node (node (lf 117110136283283) (lf 17114718431) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009387) (lf 2064529) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 140202699579599)) (node (node (lf 50031738724379) (lf 3244315) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840787) (lf 116560715481146) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 56631493189671)) (node (node (lf 35736342749209) (lf 3244363) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719541) (lf 2031840) (lf 106115288719541) (lf 106115288719541)) (lf 5839167571) (lf 1071985919098699946))) (node (node (node (lf 1679533) (lf 958547) (lf 1679533) (lf 1679533)) (node (lf 8486285992611741450374) (lf 1835013) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356211743) (lf 122060556427418)) (node (node (lf 47832447000599) (lf 16712081633) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906349229) (lf 16644243480) (lf 15906349229) (lf 15906349229)) (lf 55530505183301) (lf 15101272225)) (node (node (lf 981886983952629915) (lf 3375401) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93089501971846011145191444) (lf 125357211287616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5167996997) (lf 1044962122311188646)) (node (node (lf 2886000675) (lf 3539287) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184553) (lf 16913350762) (lf 136902151184553) (lf 136902151184553)) (lf 102762974708232082422267924) (lf 139104127639725))) (node (node (node (lf 1450129) (lf 7852564533) (lf 1450129) (lf 1450129)) (node (lf 128104447385737) (lf 12080701492) (lf 128104447385737) (lf 128104447385737)) (lf 140200686117039) (lf 139103053766813)) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040468655) (lf 16912810024) (lf 16040468655) (lf 16040468655)) (lf 56629748359235) (lf 15772475619)) (node (node (lf 14832345243) (lf 3522869) (lf 14832345243) (lf 14832345243)) (node (lf 828761849185206420) (lf 2064456) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480325) (lf 128108608659625)) (node (node (lf 29139809902627) (lf 3359079) (lf 29139809902627) (lf 29139809902627)) (lf 103916399648939) (lf 103367511432038939215151126) (lf 62129856929839)))) (node (node (node (node (lf 1597603) (lf 140203773485263) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 3424627) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11658630518499585654812) (lf 119311441764505)) (node (node (lf 46731190509587) (lf 16980484317) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816082649251) (lf 10200743953) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238511067168) (lf 12913148743045081579550)) (node (node (lf 119307280490633) (lf 3178773) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855301943827497320592) (lf 117659958689846) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 48933703852103) (lf 130307497681061)) (node (node (lf 10805829783) (lf 3522881) (lf 10805829783) (lf 10805829783)) (node (lf 1515577) (lf 139652339056726) (lf 1515577) (lf 1515577)) (lf 16040714439) (lf 131407546245323))) (node (node (node (lf 1368199) (lf 13577312605488242360368) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 3539327) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100905971885) (lf 52232909905947)) (node (node (lf 117110136348821) (lf 17114833137) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009381) (lf 100065759117336) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 9371954918371161129118)) (node (node (lf 10404368998033204142098) (lf 3522847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170899) (lf 125356808634426) (lf 12148170899) (lf 12148170899)) (lf 120410282221763) (lf 108203214782563847118569510)) (node (node (lf 88521357631641) (lf 3342673) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115288719529) (lf 128658162139236) (lf 106115288719529) (lf 106115288719529)) (lf 6107619411) (lf 62129722712109))) (node (node (node (lf 1433735) (lf 974931) (lf 1433735) (lf 1433735)) (node (lf 1384489) (lf 15704563818) (lf 1384489) (lf 1384489)) (lf 34638576148527) (lf 1810525)) (node (node (lf 84022336846697872777953286) (lf 1144050660901912768) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288719399) (lf 100066832859176) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 2214830107) (lf 3506473) (lf 2214830107) (lf 2214830107)) (node (lf 93091568025196665124454420) (lf 16644571200) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 7315529805) (lf 62129454243941)) (node (node (lf 6644129827) (lf 3195229) (lf 6644129827) (lf 6644129827)) (node (lf 9150449853405433594008) (lf 139654083887216) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 121510599237781) (lf 139104396091597))) (node (node (node (lf 1812111379) (lf 8523800663) (lf 1812111379) (lf 1812111379)) (node (lf 8560081976655523119240) (lf 12886007872) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866543) (lf 139103322218701)) (node (node (lf 7896026205551422750854) (lf 3211529) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226791) (lf 105565196386356) (lf 12819226791) (lf 12819226791)) (lf 56630151012419) (lf 15772442787)) (node (node (lf 12684861589) (lf 3473719) (lf 12684861589) (lf 12684861589)) (node (lf 93696104730989123407855654) (lf 15034122324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5436465227) (lf 136905372803301)) (node (node (lf 55528357437477) (lf 3506535) (lf 55528357437477) (lf 55528357437477)) (lf 105015911276699) (lf 122610110881991) (lf 69826572574799)))) (node (node (node (node (lf 303109) (lf 9372026984762366017742) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 3228021) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187741) (lf 136904298930389)) (node (node (lf 46732801155093) (lf 2089087) (lf 46732801155093) (lf 46732801155093)) (node (lf 837765199746654370) (lf 12214255633) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953575601) (lf 123710025195679)) (node (node (lf 7969714099905612644488) (lf 3227927) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691421747) (lf 126456051843126) (lf 3691421747) (lf 3691421747)) (lf 99135754527523827993837576) (lf 128108474179749)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (node (lf 35737953558569) (lf 131956025983066) (lf 35737953558569) (lf 35737953558569)) (lf 62127843434569) (lf 131407411962059))) (node (node (node (lf 6198790635083801870468) (lf 132507192074417) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 12080685108) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401697948) (lf 104576584825608357357895706)) (node (node (lf 7822230220957683957892) (lf 17114800353) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11611234469) (lf 116558433779736) (lf 11611234469) (lf 11611234469)) (lf 15235375299) (lf 15101321425)) (node (node (lf 120407060603027) (lf 3178789) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824099) (lf 16644522042) (lf 12550824099) (lf 12550824099)) (lf 129206509461699) (lf 131407277777095)) (node (node (lf 8265006124671624773776) (lf 3473749) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136901614297257) (lf 139653278580836) (lf 136901614297257) (lf 136901614297257)) (lf 1744981) (lf 13429720636300764741676))) (node (node (node (lf 1695919) (lf 1007667) (lf 1695919) (lf 1695919)) (node (lf 89464347826477860678582280) (lf 2064389) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216672815) (lf 123709890978005)) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243499) (lf 116559507521576) (lf 4228243499) (lf 4228243499)) (lf 954875284410613892) (lf 6913024067)) (node (node (lf 4093911069) (lf 3309867) (lf 4093911069) (lf 4093911069)) (node (lf 103915996995749) (lf 14362001480) (lf 103915996995749) (lf 103915996995749)) (lf 14027432139) (lf 62129454243881)) (node (node (lf 15235063971) (lf 3342687) (lf 15235063971) (lf 15235063971)) (lf 94905178124558541550665770) (lf 120960776315028) (lf 9298240007368016167116))) (node (node (node (lf 3422773267) (lf 7986667575) (lf 3422773267) (lf 3422773267)) (node (lf 1400875) (lf 14362402902) (lf 1400875) (lf 1400875)) (lf 9371810785588751548590) (lf 9298167940976811344076)) (node (node (lf 48932092846103) (lf 3260685) (lf 48932092846103) (lf 48932092846103)) (node (lf 1450033) (lf 15033860148) (lf 1450033) (lf 1450033)) (lf 98531217821735768159698950) (lf 55531981545509)) (node (node (lf 1302559) (lf 3359035) (lf 1302559) (lf 1302559)) (node (lf 93696104730988573316399126) (lf 131955623329876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 5302214727) (lf 1117024664621465828)) (node (node (lf 88255274378863047984037892) (lf 3441003) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 855787295844221082) (lf 122060287959238) (lf 61030076833839))))) (node (node (node (node (node (lf 1335429) (lf 132507192090799) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 3408241) (lf 99517413499043) (lf 99517413499043)) (lf 35738222026805) (lf 1777753)) (node (node (lf 10403111059) (lf 136904768684216) (lf 10403111059) (lf 10403111059)) (node (lf 10994520702001000833058) (lf 15704580202) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1581121) (lf 1826911)) (node (node (lf 84628054252200188107194376) (lf 3244303) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62126769446953) (lf 16644472884) (lf 62126769446953) (lf 62126769446953)) (lf 963883583311200390) (lf 107598678058756990325784612)) (node (node (lf 2080595991) (lf 3178813) (lf 2080595991) (lf 2080595991)) (node (lf 100617327796375) (lf 15034138710) (lf 100617327796375) (lf 100617327796375)) (lf 14027448523) (lf 1117024664621449384))) (node (node (node (lf 1613957) (lf 62129856946225) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 3416479) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021037) (lf 1008925627905638552)) (node (node (lf 117108257235091) (lf 14093884496544365527102) (lf 117108257235091) (lf 117108257235091)) (node (lf 1417261) (lf 2031633) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 122610245099679)) (node (node (lf 1269787) (lf 3473689) (lf 1269787) (lf 1269787)) (node (lf 3691405347) (lf 139650191573046) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 1062975421309026468)) (node (node (lf 8191210140627843104918) (lf 3424585) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339638497305) (lf 15436873830) (lf 31339638497305) (lf 31339638497305)) (lf 1080978823360118928) (lf 1071986469458690218))) (node (node (node (lf 9887797121271134814212) (lf 974965) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875298467) (lf 14228168788) (lf 127005875298467) (lf 127005875298467)) (lf 35738356244527) (lf 121510733373595)) (node (node (lf 47830433718291) (lf 16980517089) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906250925) (lf 126454038577176) (lf 15906250925) (lf 15906250925)) (lf 55530505150531) (lf 123709890896033)) (node (node (lf 120409073868947) (lf 3211559) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661834789) (lf 117660629778496) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173263995074) (lf 131407143297191)) (node (node (lf 2885984291) (lf 3424599) (lf 2885984291) (lf 2885984291)) (node (lf 101716973658265) (lf 139653412798566) (lf 101716973658265) (lf 101716973658265)) (lf 102762974726248130400632900) (lf 130307900350669))) (node (node (node (lf 663569) (lf 1859763) (lf 663569) (lf 663569)) (node (lf 128104447402121) (lf 10201653272) (lf 128104447402121) (lf 128104447402121)) (lf 140200686117051) (lf 139103053766869)) (node (node (lf 118208171532435) (lf 3350935) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702699) (lf 128654135607336) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 15772459235)) (node (node (lf 10805813403) (lf 3424565) (lf 10805813403) (lf 10805813403)) (node (lf 103915996881045) (lf 15704342600) (lf 103915996881045) (lf 103915996881045)) (lf 14832771277) (lf 62129453998121)) (node (node (lf 15235113123) (lf 3457381) (lf 15235113123) (lf 15235113123)) (lf 105016045559987) (lf 48934106488855) (lf 1957999)))) (node (node (node (node (lf 1597575) (lf 140203773485287) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 3539313) (lf 125905692598437) (lf 125905692598437)) (lf 33539064504349) (lf 48933972287513)) (node (node (lf 1220629) (lf 8255266907) (lf 1220629) (lf 1220629)) (node (lf 102815948431523) (lf 2064391) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568176) (lf 69825364451359)) (node (node (lf 101715631349911) (lf 3391763) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849705) (lf 105565330604086) (lf 132503030849705) (lf 132503030849705)) (lf 44535120453701) (lf 128108474425541)) (node (node (lf 6375858207) (lf 3408193) (lf 6375858207) (lf 6375858207)) (node (lf 828762948696850582) (lf 131955757547606) (lf 828762948696850582) (lf 828762948696850582)) (lf 14966972619) (lf 109411845445267746617638954))) (node (node (node (lf 581639) (lf 13577312605488510992464) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 3441023) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472885) (lf 1794139)) (node (node (lf 99516339658901) (lf 17114587327) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703013) (lf 17046683665) (lf 3288703013) (lf 3288703013)) (lf 6644392003) (lf 140202699579551)) (node (node (lf 50031738740763) (lf 3277083) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282405043) (lf 117660227125306) (lf 12282405043) (lf 12282405043)) (lf 113813212455107) (lf 108203214782563847118798918)) (node (node (lf 35736342732825) (lf 3342667) (lf 35736342732825) (lf 35736342732825)) (node (lf 101717107974313) (lf 2064608) (lf 101717107974313) (lf 101717107974313)) (lf 6107603027) (lf 1941613))) (node (node (node (lf 918828892453732484) (lf 958515) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486322021408760414342) (lf 1835141) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823350956087) (lf 999920078253801626)) (node (node (lf 30238650327059) (lf 16712081601) (lf 30238650327059) (lf 30238650327059)) (node (lf 8707709976289488486564) (lf 16912678936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042054213) (lf 8302034753247350751392)) (node (node (lf 981886983818403986) (lf 3408169) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568025198314593337380) (lf 126456722931776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 3422871587) (lf 3359067) (lf 3422871587) (lf 3422871587)) (node (lf 136902151184537) (lf 139653681234026) (lf 136902151184537) (lf 136902151184537)) (lf 102762974726246480931749908) (lf 139104396091621))) (node (node (node (lf 1712273) (lf 7852433461) (lf 1712273) (lf 1712273)) (node (lf 128104984289417) (lf 12214255623) (lf 128104984289417) (lf 128104984289417)) (lf 105015911309487) (lf 123709890928845)) (node (node (lf 7895918115861830975622) (lf 3514795) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11745452199) (lf 139649252048936) (lf 11745452199) (lf 11745452199)) (lf 47834058006599) (lf 15504007363)) (node (node (lf 10805813397) (lf 3359031) (lf 10805813397) (lf 10805813397)) (node (lf 846776247694688404) (lf 17046683720) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906611405) (lf 136905372803303)) (node (node (lf 55528088969251) (lf 3408231) (lf 55528088969251) (lf 55528088969251)) (lf 103916399648923) (lf 103367511405016791359471638) (lf 69826572574823)))) (node (node (node (node (lf 873787397950718084) (lf 140203773485231) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 3473779) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11658617006051033448476) (lf 136904298930391)) (node (node (lf 46732801122323) (lf 16980484285) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204361715875) (lf 10201735192) (lf 129204361715875) (lf 129204361715875)) (lf 11806208974138999439392) (lf 123710025195735)) (node (node (lf 119309428007061) (lf 3227925) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497287824) (lf 119858981978166) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 44535120453641) (lf 125909316706469)) (node (node (lf 12819112095) (lf 3547567) (lf 12819112095) (lf 12819112095)) (node (lf 35737953558581) (lf 15034171482) (lf 35737953558581) (lf 35737953558581)) (lf 16040845519) (lf 131407546245291))) (node (node (node (lf 1630343) (lf 13577312604388730732592) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 10200743941) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971869) (lf 52232909840411)) (node (node (lf 6641530511650192507012) (lf 17114833121) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7315234853) (lf 102264782405656) (lf 7315234853) (lf 7315234853)) (lf 15235326147) (lf 9371954918370892693662)) (node (node (lf 102815008792731) (lf 3178785) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550856883) (lf 126456320278586) (lf 12550856883) (lf 12550856883)) (lf 129206375243971) (lf 108203214782563297027211302)) (node (node (lf 123705863938201) (lf 3375445) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115288719513) (lf 131956697071716) (lf 106115288719513) (lf 106115288719513)) (lf 5839151171) (lf 59930565189709))) (node (node (node (lf 1695879) (lf 974899) (lf 1695879) (lf 1695879)) (node (lf 26940786663461) (lf 16107217008) (lf 26940786663461) (lf 26940786663461)) (lf 34638576148511) (lf 51133398294605)) (node (node (lf 84023517438318590189256710) (lf 3162371) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 1946378261) (lf 3522857) (lf 1946378261) (lf 1946378261)) (node (lf 93091568025198314593222676) (lf 16913006656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241755205) (lf 57731273498697)) (node (node (lf 11208532131) (lf 3342685) (lf 11208532131) (lf 11208532131)) (node (lf 9150449853405433495704) (lf 2064632) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 119311307415701) (lf 139104396091565))) (node (node (node (lf 3422724115) (lf 8523800631) (lf 3422724115) (lf 3422724115)) (node (lf 8560118005452542083208) (lf 1105992) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866527) (lf 139103322218653)) (node (node (lf 1253401) (lf 3178765) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 12080185396) (lf 16040452263) (lf 16040452263)) (lf 56630687883331) (lf 8634112179769926238370)) (node (node (lf 14832345237) (lf 3506487) (lf 14832345237) (lf 14832345237)) (node (lf 93696104730989123407855638) (lf 125358553464916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5436465223) (lf 132506789388457)) (node (node (lf 55528894308389) (lf 3539303) (lf 55528894308389) (lf 55528894308389)) (lf 105015911211163) (lf 122610110881943) (lf 69826572574767)))) (node (node (node (node (lf 565253) (lf 9372026984762366017710) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (lf 139101174472891) (lf 123709622493337)) (node (node (lf 46732801187861) (lf 69827243532351) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053937981860438178) (lf 12215001142) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12953575585) (lf 123710025162959)) (node (node (lf 7969822190145161576596) (lf 3277079) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 128655075131446) (lf 3959857203) (lf 3959857203)) (lf 99135754527527676485861384) (lf 130307497435301)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (node (lf 35737953558553) (lf 16644784218) (lf 35737953558553) (lf 35737953558553)) (lf 62127843418185) (lf 131407411962027))) (node (node (node (lf 684626317392527492) (lf 16175177961) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338443943) (lf 12214902838) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401632412) (lf 104576584816600607743361050)) (node (node (lf 7822230220957885309060) (lf 17114800321) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992683) (lf 117657945423896) (lf 12684992683) (lf 12684992683)) (lf 1017924579749298371) (lf 15101321377)) (node (node (lf 120409073885339) (lf 3195173) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824083) (lf 16912957498) (lf 12550824083) (lf 12550824083)) (lf 129207314800843) (lf 131407277777063)) (node (node (lf 8265006124671624741008) (lf 3490133) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 136901614297241) (lf 128658296356966) (lf 136901614297241) (lf 136901614297241)) (lf 46734814781461) (lf 132507057873125))) (node (node (node (lf 927837191354318982) (lf 811091) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 89464347826477860678565896) (lf 2064517) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216672799) (lf 123709890977997)) (node (node (lf 100615985504407) (lf 3227907) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468971) (lf 117659019165736) (lf 7449468971) (lf 7449468971)) (lf 1026932878448541828) (lf 6913024035)) (node (node (lf 6241394717) (lf 3326251) (lf 6241394717) (lf 6241394717)) (node (lf 103915996995733) (lf 14630469704) (lf 103915996995733) (lf 103915996995733)) (lf 13758980293) (lf 57731273269289)) (node (node (lf 11476983971) (lf 3514795) (lf 11476983971) (lf 11476983971)) (lf 94905178124558541550665754) (lf 118761551593620) (lf 9298240007368016167084))) (node (node (node (lf 82814444134824463330082835) (lf 16712016089) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 32438747504683) (lf 1835015) (lf 32438747504683) (lf 32438747504683)) (lf 9371810785588751548574) (lf 8265136760400524181660)) (node (node (lf 18143619751945) (lf 3293453) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695688745) (lf 125356405981236) (lf 62125695688745) (lf 62125695688745)) (lf 118211393151171) (lf 59930162274341)) (node (node (lf 2214846491) (lf 3391803) (lf 2214846491) (lf 2214846491)) (node (lf 105015777091751) (lf 16644735060) (lf 105015777091751) (lf 105015777091751)) (lf 6375989323) (lf 9150666052579048063144)) (node (node (lf 88255274414894044026257412) (lf 3457387) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 855787295844155546) (lf 122060287959190) (lf 69826438291535))))) (node (node (node (node (node (lf 1597573) (lf 132507192058063) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 3441009) (lf 125905692565667) (lf 125905692565667)) (lf 35738222026797) (lf 48934106603593)) (node (node (lf 12013723795) (lf 8523833451) (lf 12013723795) (lf 12013723795)) (node (lf 10994736874783114616866) (lf 16107233392) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356260913) (lf 69825364451415)) (node (node (lf 84122774184073) (lf 3260687) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494582086001678942224) (lf 16912908340) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1035941177349128326) (lf 107598678076771388835266596)) (node (node (lf 6375596059) (lf 3277117) (lf 6375596059) (lf 6375596059)) (node (lf 105015642742935) (lf 125358687682646) (lf 105015642742935) (lf 105015642742935)) (lf 14027448519) (lf 1925227))) (node (node (node (lf 73735) (lf 62129856716849) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 3359103) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021021) (lf 1117012018962530456)) (node (node (lf 99516339626131) (lf 14093884494345342271550) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703019) (lf 2031761) (lf 3288703019) (lf 3288703019)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 32437673631771) (lf 3490073) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691405331) (lf 105565599039546) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 1062977070777794724)) (node (node (lf 1318945) (lf 3457353) (lf 1318945) (lf 1318945)) (node (lf 35737953443865) (lf 15705309290) (lf 35737953443865) (lf 35737953443865)) (lf 1080987069898670224) (lf 1071986469458493610))) (node (node (node (lf 1417373) (lf 1007733) (lf 1417373) (lf 1417373)) (node (lf 127005875364007) (lf 14362001413) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244511) (lf 122610245001371)) (node (node (lf 30238650343447) (lf 16980517057) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992677) (lf 128653061865496) (lf 12684992677) (lf 12684992677)) (lf 55531042021443) (lf 15101304993)) (node (node (lf 837756402579759250) (lf 3227943) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 29140480991253) (lf 119859653066816) (lf 29140480991253) (lf 29140480991253)) (lf 1679437) (lf 1071984270166999238)) (node (node (lf 3422855203) (lf 3473751) (lf 3422855203) (lf 3422855203)) (node (lf 136901614280873) (lf 131957099724906) (lf 136901614280873) (lf 136901614280873)) (lf 102762089264516544363790356) (lf 130307900350637))) (node (node (node (lf 1187977) (lf 1851570) (lf 1187977) (lf 1187977)) (node (lf 128104984289445) (lf 11275395112) (lf 128104984289445) (lf 128104984289445)) (lf 106115691372719) (lf 121510733455517)) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702695) (lf 131952670539816) (lf 11879702695) (lf 11879702695)) (lf 43435608825923) (lf 15369789635)) (node (node (lf 10537361557) (lf 3473717) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163571364) (lf 16107044936) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906513101) (lf 132506789404901)) (node (node (lf 8338730055520019054755) (lf 3506533) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105016045559979) (lf 52232641470535) (lf 62129856929895)))) (node (node (node (node (lf 1335443) (lf 131407411994831) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 3359091) (lf 125906229469349) (lf 125906229469349)) (lf 35738221977645) (lf 123709622509781)) (node (node (lf 29138736029715) (lf 8255266875) (lf 29138736029715) (lf 29138736029715)) (node (lf 129204227498147) (lf 2064519) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568160) (lf 69825364418639)) (node (node (lf 119307280507017) (lf 3490067) (lf 119307280507017) (lf 119307280507017)) (node (lf 7084346957107568115856) (lf 12214403126) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 57729259987013) (lf 128108474425509)) (node (node (lf 86441664369572614550798358) (lf 3440961) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 855785096552431766) (lf 16644751446) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040714443) (lf 109412288176133265261412394))) (node (node (node (lf 1122439) (lf 13577312605488510992432) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 3473791) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472877) (lf 52233044189259)) (node (node (lf 117108525703317) (lf 140203706269886) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094042157) (lf 92369177608216) (lf 4094042157) (lf 4094042157)) (lf 97322144410151951708749891) (lf 9371954918371161194702)) (node (node (lf 50031738707987) (lf 3408159) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (lf 120410416455883) (lf 108203214782563847118798886)) (node (node (lf 10625473221738958618640) (lf 3375437) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 101717107974297) (lf 17047486590) (lf 101717107974297) (lf 101717107974297)) (lf 5704933443) (lf 62129722712165))) (node (node (node (lf 9961593105864873607174) (lf 1007735) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8486322024707362447494) (lf 15301910628) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823350956079) (lf 120960977551514)) (node (node (lf 47832446984211) (lf 16711950529) (lf 47832446984211) (lf 47832446984211)) (node (lf 1433647) (lf 139648178307096) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 1859683)) (node (node (lf 981886983952621714) (lf 3424553) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93091568025198314593337364) (lf 128655746220096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 5436448837) (lf 1071983720075411622)) (node (node (lf 6644097059) (lf 3391835) (lf 6644097059) (lf 6644097059)) (node (lf 136901614182553) (lf 16644964464) (lf 136901614182553) (lf 136901614182553)) (lf 102762974726248130400518164) (lf 132507057823949))) (node (node (node (lf 1204243) (lf 1675403389523623988) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 12214919222) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309471) (lf 139103322218709)) (node (node (lf 7896026202252887867526) (lf 3547567) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226795) (lf 100067638165556) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 15504007331)) (node (node (lf 12684894365) (lf 3408183) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163456660) (lf 117661971955796) (lf 846777897163456660) (lf 846777897163456660)) (lf 8707854109071898132676) (lf 132506789404841)) (node (node (lf 55528894275619) (lf 3424615) (lf 55528894275619) (lf 55528894275619)) (lf 103916399583387) (lf 103367511432038939215052822) (lf 62129856897103)))) (node (node (node (node (lf 73733) (lf 140203773452495) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 3506547) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187765) (lf 123709622509721)) (node (node (lf 29139004497941) (lf 16980353213) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167055019) (lf 12080021521) (lf 129205167055019) (lf 129205167055019)) (lf 12953575613) (lf 123710025195727)) (node (node (lf 119309428007049) (lf 3277077) (lf 119309428007049) (lf 119309428007049)) (node (lf 8855301943827363070096) (lf 15033876534) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 44535120437257) (lf 130307766132933)) (node (node (lf 14966595743) (lf 3391811) (lf 14966595743) (lf 14966595743)) (node (lf 31339772813353) (lf 126458467762266) (lf 31339772813353) (lf 31339772813353)) (lf 8781650092566125297862) (lf 130307900334251))) (node (node (node (lf 40134926082057) (lf 16175194349) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 10201636888) (lf 100616656707747) (lf 100616656707747)) (lf 7084401006900703232156) (lf 104576584825608357357961290)) (node (node (lf 7822122132367603810436) (lf 17114833089) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7315365933) (lf 105563317338136) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 15101321437)) (node (node (lf 120407194837147) (lf 3211553) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388643) (lf 128655343566906) (lf 12282388643) (lf 12282388643)) (lf 129207314784459) (lf 128108608643271)) (node (node (lf 123708011454617) (lf 3391829) (lf 123708011454617) (lf 123708011454617)) (node (lf 136902151184567) (lf 16644866148) (lf 136902151184567) (lf 136902151184567)) (lf 5839151123) (lf 62129722662989))) (node (node (node (lf 1433759) (lf 1007715) (lf 1433759) (lf 1433759)) (node (lf 89464347826477860678582308) (lf 2031621) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216705591) (lf 51133398294557)) (node (node (lf 84023517546408279781031942) (lf 3187075) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449485359) (lf 105564391079976) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 4093878299) (lf 3195179) (lf 4093878299) (lf 4093878299)) (node (lf 101716973740197) (lf 139650862661696) (lf 101716973740197) (lf 101716973740197)) (lf 7315628109) (lf 57731273498665)) (node (node (lf 11476967587) (lf 3277151) (lf 11476967587) (lf 11476967587)) (node (lf 9150449853405299277976) (lf 17047683198) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 121510330671253) (lf 139104127590605))) (node (node (node (lf 1812127763) (lf 7986798679) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123400) (lf 14228185172) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833775) (lf 139103053717709)) (node (node (lf 18143619768341) (lf 3195149) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040583343) (lf 116560312827956) (lf 16040583343) (lf 16040583343)) (lf 56630687948871) (lf 1876069)) (node (node (lf 14832607389) (lf 3522871) (lf 14832607389) (lf 14832607389)) (node (lf 93696104703966975552176150) (lf 126458065109076) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6376005711) (lf 136904835899561)) (node (node (lf 55528894341157) (lf 3359083) (lf 55528894341157) (lf 55528894341157)) (lf 102816351084699) (lf 119311441649815) (lf 69826438324327)))) (node (node (node (node (lf 1122437) (lf 9372026984762365821102) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 3449251) (lf 30239321546787) (lf 30239321546787)) (lf 103916399665325) (lf 136903762026649)) (node (node (lf 83417800140907063963435012) (lf 14093884496544902529118) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1053944579064430763) (lf 14362001425) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12953559201) (lf 123710025162911)) (node (node (lf 7969822186296669536392) (lf 3375385) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 131953610063926) (lf 3557187619) (lf 3557187619)) (lf 1663051) (lf 1062977070778040516)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (node (lf 31339772715033) (lf 16913219674) (lf 31339772715033) (lf 31339772715033)) (lf 12396576851988690042896) (lf 131407411765419))) (node (node (node (lf 756683911430455428) (lf 16175145169) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005875314855) (lf 12885426181) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808193998979228) (lf 104576584825607806998102042)) (node (node (lf 1237015) (lf 16980582641) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 119856968712216) (lf 15906218155) (lf 15906218155)) (lf 1613893) (lf 123709890961617)) (node (node (lf 102815008776339) (lf 3227941) (lf 102815008776339) (lf 102815008776339)) (node (lf 6863008549520194945170) (lf 139650460008506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314768067) (lf 128108608413863)) (node (node (lf 8265006124671490523280) (lf 3539285) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288703145) (lf 131956831289446) (lf 106115288703145) (lf 106115288703145)) (lf 64327403610181) (lf 132507057873101))) (node (node (node (lf 139273) (lf 811059) (lf 139273) (lf 139273)) (node (lf 101716168335525) (lf 17046741118) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405495) (lf 139103322218715)) (node (node (lf 118208171548823) (lf 3260675) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243495) (lf 15033761832) (lf 4228243495) (lf 4228243495)) (lf 1026937276495052932) (lf 7181459523)) (node (node (lf 4093878293) (lf 3211569) (lf 4093878293) (lf 4093878293)) (node (lf 99517816152213) (lf 1835080) (lf 99517816152213) (lf 99517816152213)) (lf 14832738507) (lf 62129454227529)) (node (node (lf 12013854883) (lf 3375461) (lf 12013854883) (lf 12013854883)) (lf 94905178124558541550600218) (lf 120960574849172) (lf 8855504637150434525356))) (node (node (node (lf 10134659219) (lf 16712016057) (lf 10134659219) (lf 10134659219)) (node (lf 58827831877675) (lf 1835143) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751483038) (lf 9298167940976811344028)) (node (node (lf 84628054252200188107210772) (lf 3326221) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62126769446959) (lf 126455917625396) (lf 62126769446959) (lf 62126769446959)) (lf 127007486173379) (lf 107598678076773038304280644)) (node (node (lf 2214846487) (lf 3440955) (lf 2214846487) (lf 2214846487)) (node (lf 105015777091735) (lf 16913170516) (lf 105015777091735) (lf 105015777091735)) (lf 6375989319) (lf 1080992019110461608)) (node (node (lf 95119098552483) (lf 3309933) (lf 95119098552483) (lf 95119098552483)) (lf 846779546229620890) (lf 118761685827734) (lf 69826438291503))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202412187489a172edc3af8b689a131d945b44cf18a0633c2683c56909b534162808d050e8e180c404880701d20172682c0130a021d1c3a588090491340e5af861516b534062b484e099f333e46808ad90ec22d82680c7650ebe2b8267fcb870ea62e2267cccf9176933f6371872299f72e4c3088b8099f32d9c3b18ae6984f19ac6134cf7885a0da267ac6130bfd33ce11b838c934f282c4d34cf1900e1d1a677c245071933b635e812099d711344504ce98d9e08743a44ce78dd61d1a672c6191109338e35e85fc99c321d422688a299bf319c2f449c5943e27124e0ca29138133761e4888499b70c1412e4cd998c2277a66bc4f10e59276e37288668af315dc2bc490b865e105c1b348e593b6013c472890a99ab27ac51489a099a721943d24cd1828a1942667c4b10a0d33363a18866999721c43fe889e9993147c31e4cc787622212662c1450801330e3e7804c92ab23bc4aa494f943e253a660cc6d13bd32fe179847e995b31dc62f497b803a006c4bd47d38fa632b265ec7ed19771b4439647098da21cc2381c70310921c22651c45f194532e611f8748996f0cd423883fa996b27844a64cb385e601724c2c963131915e62bc889e882726142094963944a258a658c6950bf932be63688a093c328944f04cad8faa0132655cbff1295249e4ee892692db25b4514898a928f251c52b45cf9146160c45045c78b8e212c2e74ca98a7e193a653c7f3113d329621183fa99470cd41c54ca189b2177c1b28724993f007400c8c9a993b13640264c9b8b56172a64cc32d07620e2a4a8c96704b223ae4758950992f1a8429e8650992b1a543254c9389a61762648c7d90099323e37187690e8d32366368960991718444424c419882289a644c611190f1da44424c8597fe2582473c8e713d9320e34285fc99031a943014c7f8fca1d2263ec53f0ca125ae477896a885f10bc0264c7b865a0eb41c64c798b9623b647689bc98ef172c4f2c9e5141626ea63ac9bd18e727744b449a3934626de51289b698e30f1c4424c6f985a259a636ca29144d31ae432836698d313bc396497b8da21c124a3ca4b1182296a1aaca1d128d0d2e1a5884d06a923c6478897a935323b44d44c67938a287c516499d943a2672632c32d07620e32631c31b072e089c1a8873112c2318651489ea98bf21a4266870498bb1b443804c5b911a16b44314c598c2217f2474c31b144e28b447888e912c2262c4b8834f091e03dc1ba42d185a20a1262bc7230e4215ac3e8804c98ab1c8c390856b09b5312e2c98c4a98a720642c9805c98a30a643d54c4f8da61ebc3c54c4d84721dc43a549f7945227da625c2f700b931262b082bf0099311e3f38ba4988b15843274c4393d63106514894a987f0fb43254c3d85120ff261dc6ef10cd30e63748866986f03440678c0e983b2b0404d8afa982f25cc60aca0b13e1303e115822d17d72fac0004c05980a2e9c5d68887182d301660e8bad180a303c14b829905222a8c53f8a4d111230545ca853f0a7a14dc00a805d009a051419e866b186b0fec619c1a30c9530c60a2864a985f13942cb4c2d91d6279260dc0cb06e930461138372980b303c14b8291154629fc5268c1117fa2ebc4448bad172a050c0a2813d00ba30145fd804d0f4619a42ca86489823303c1488c1b154629343278bad182219ac0264c298dd6219a60fc8e7136e1722609c7250e3e1ddc1094c118cd2193a607caa3149a303c609886507fe307c6088baf11122eb45ca8427084a193c613c6690099304660f8c0f182621941ff8401154629fc5268475182230b43d34c1f981e304c43283ff08022a8c53f8a4d182a2ebc23a847300ba14c46134c13981e2a8c53f8a4d18262ebc6148c110f5630bc1ff83fd06760cf460f8014985f29fc5518c13175e30a460887a5149a30b2614cc13175e303c5518a7f149a11d41fe840106760cf400a8c290f5230b65d68c2b884e2fea614caa3149a14d4613cbad084e10940264c13981e2a8c53f8a4d11122eb45ca8c130a7e30541ff833b067a005260acbad084e3052609c7a917f619ac3274c0f954629fc5268c0f02d2306c0a18145180a30946088baf182a2eb45fd8c12984b1e943d582cb0ac20132607cc0f028a306a60ecbaf17fb2ff45d64c0f9756293453f8c1d067600546128aa3149a04f46078c06983b293453f8c0515460fe40cd8c1d0f4a1eac2b08c1f002a309409e853d009a017416482f303cd30965ca888918472ebc610c8b11759307e5518a7f0a7e14ec5ca805d111211cc5d74c1d83362a8c53f8a4d05ee0174409858f175e304c4448bad172a04f45fd4c1b972a30665d68889182f2ff45d74c15954629344448bad172a109429b804c98272a8c53f8a4d0f521e9c37886f3002a051409f8b9511122ebc608c8151026017247bc045035e23dc51189369207240c46dc04511b623da607cbfb175930363f3872e9817235c04a8c0991aa0002603c6f10a7e1ea2602c6f10de60052601c09d1803000402288d5144223d25ffca2912d92ff64588baa97f71f2c3e4804c97f31a9c3244bf7865e105c1fd4bf590ca2f8a5f9c87508ae22825f8c4cd16bd2fbe43b872c97db14e425e4beb809e2364511890297d3240c0274be7896a12cc3d14be581c217fa5f1c23f0e952f8626b85dc97bf08041b54bdd816217725edc20f0e45) (q (ReplayFast.packedGroup 6 0xd42824509806a1422283c0350a15137e01a8506807f009426f402f805e00fa18bc06d0b510c5603685a2816b01b42d24021804202d205cc021017102de01080b68177008405d431180d60c42187c06b061d0b460358314837301ac18b406980d206e20dec069037900ee017803a837f01a40df403d805e00f2153c2a705a1312e01a8c4a81d700c407540ed806203b2078c03101e103be01880ee849f00cc127424980660922079c03101e5136e01284da817b008405e431380d60c4a10dc023043506ee03481ba849b00cc126425180660942125c0330495138601284e089bb009426e44e3804a138a10cc023043108560118214842f008c10b42138046084a722c0211c8937ce2ae8df28877009421d4e778eee221273ac37906ea08744308d2f0e9939ce100820b0539235636886db0dba00040fd88d5144224ea738c85f064a07e43804e6f85720c4a736c3351c5539ae0bb86831cd3012c21f4e678a7a1922732c53d0f51398e281874e9cc3289c4504e5f8a7a1bac40787a2941712c43a549fd941627f272ec21d09ca1d2a72dc7990c9d259650f896493f328944fc4e59833a0fea72bc7bf0f82013272ac29107f12406480804e9ca70afc14e4d8b89e2362a728c2e305c20dca47ec04513b223f2727c6870b6617a2726c85d0dfd392e18d887b01960e641bb8d650bdd236646c800099a7334c1fc42d585aa0b4c1b94e49852e0fe2723c08d069d391604081670175390e0eb82189c83077c0ee83f89c7f0a741fc4e3d944e20ba71dcc671ab138e615d83f89c6f21e411586dd0e5d38d63fb889e9c670a641fc4dcf867a373a718c6850bf5365e35188ae9987330c39649eb9b2e27aa717c53b09792dc62d98b70998721742f647dd88020fe40b48c248fa31f4466147db8fb6012c3ee4e2d8da221c43f6872e9c5708fc1c44e298ec2355a713c32308ae0f72712cbf31142388e2248b0c9c43388443a887b1725388658988731649387e5e288731711387612283909c37012402387de9b6321344258845019636c470a447d833e068c62c447b88fa015c23d4e198d22228a70bcd9917e53856065860b0bd9367642d885f13e3378445049ef8e6627bc4f88a1f141628b44b98d9d1141384e56f8ba9175e2cc41828449091938462378c4a9c1f19e433b804c9c1b19cc33a804c9c17012402584369c13068c23f4e0786d60d9c0b980b698ab315401287229a371b4468d4e058736380e191844306e5284650888629c03080c39049a39346146a659c033196537fe18e831b161537f6436886b16e937ee30885da98b7133462d86ff185a28526fcc19f0c0537de00880131b8d37d636886d3177932d665a8258920328844804df38966150a66cc72d19b21bfa6f8c02102e61f4a6b0c8631ac217a248ec04f01a6241c500891c9bdf0c741a64ded8b8a27943824dcd90ee37326f5c31b183537a618288349bcf1d4c37f49b9943e26e26f2c33510cd278e50f89e29247287c4914de19bc228ba6f1c7a10ca1269650f89a492ef26544bb4de1982a1cb26efc011010a35026eec8871141376e3d084009bb302240a34dd78dc6374a6eac0110a0203ac3014dd3865a219a6e8c7e50f49373e04283fa9b9b17a43968dcb982a271a6e4c4b91b8f0cfc4334dc5941226426e1c75310e232f46b688a29b8335b444f4dbf8fca1e8a6dec7690e9128265058a089b770cbc4334db98666219a639c6e3041e1dac39149bd937a31cc1a74db7889222826d7c7af1b5d36d63f684f119bf337c44f4db381960e746ac844d1b6335941ba4daf8da61c026d6c76b0e3d2416482804e9b571d9c38f4da99ade0dd26d3c011028a35026d2c53f180e0fdc3284da389ae1c7c39d84bc9b4307a43804d9f87d61ea26cec85b06e5366e3f6889e9b3320b4513ca271b2f28a45014d9590421e8a6c9c32f07f5364605881229b1f0ef40904d8d8fce362e36c872c9b130c74202834c9b0f0c6c1a64d83811a360a6c2c0ab06d933d60708cf49b0712fc2ee4d819ac6219a6bfc79d080135364438d4c9afb1eb437f4d7b98c226d26bcc09b06a135de113872e9aeb208c3bf48e7844e218c39788e7142135ce2268ce11ae30dcc6b7ca2d12e3287c4b84d6d945a35ae50f89ee9ad321a40fa834d18de317a6b3c6eb0f4535964e489dd12e9358e00780110de935864e18a251421356643d8d589abf0c1412d4d5d8792048a6adc86d1a49356606585ea9aaf0c144174d55899a1712555caa311822aaa6a9c7e5108535462d585c49a9f0eec6884d4d8fd2227a6a5ccc10e0135261dd838c9a8f100c44c4d458b5617226a1c2450e9d35062a1865093271bd443348ef91de264a69fc5430c9d34f63fb872c9a770c8c1ba4d3987620cb41b34d378fee1cba69ac4cb0dfd34ce34286489a63110c1ba47b58da61ed426786fe81ff06b404b80fe91b3288c46c49039206013a697c4e50bd934b618d83749a57025c1a74c9b8136326a694c405091d349e11f839091eb23d40224d258b56026c2e44d23899a1bfa690c32111ad302663b86fe91af235c6044d1f89e217a268ec09b069d346e26686ff13ca171268cc27f050618e431b812b025e149c2918c009a2f1124452443b8966157427044398876011c21c4d1583aa0e041b54d13810e03aa688c23f04ed10be218842e9a1f159c2b1871e9a1b) (ReplayFast.packedGroup 6 0x1c0a776c7e917153bae3f68b4c9dd32ed43f48bb28817102c0f88dee9dcf16bc36f892e9dcb26141a74ee38de60a3c3d24ee18b5617aa76fc5ab125d3b7618e840d1db702741a74ed9801a00240194ed78dca1f1c3924ed5806e1472769c1f50e053b462c68df29d9f260c1ee4ecd858e084a4c1c98314653b2e3b487731d932e943f68ba88b7b0d4442e85bd0e093b1e2d785b111ad3b165a5876916993b0e34280bf18b1360e4f089630e0a360c1a84ec18c263afe07085fc8b731b7c2dc89c89d7b08941108bea9d7710141a74eb98c26176275bc7230e3e0b241094eb595d23a745e74eb3860a1232758c0e107153abe1138d049d5b2f3c3f48bc89d5712fc0f48cfc9d53004c0ea8c549d4f2dcc3038b5e9d4b319c44f4ea391de28ca750c4f11b993a7e3b987209d3b0c141d0848c9d37115c1ba4e998db21fdc74bc9c91d2b28ac44f4e938b261412748c4d70979245e371871e8143028446f89169d1f02fc1c54999825e30024b6c30512d91346268800113313a3618e89c89d1723744954e89970221cc5b74e87977621cc5c34e85899a2db25d0c88b11222e82741c91b12093a0619b824a9cff2a144cfc9c9145513e6016857b09f200044cf4a25880a289273ec88b11122cba73dc88b151539e65d78b950d0e2e12623c32306e52a2e6238a8a85170a2c3d34e718bba12c42ff4e6f8d561ab40064e439a3612e42ff47dd85321f72716c19d0291388e3e8804d1c3b13643924e1585e20bd40f34e1184861d3a6f6c05b0b1a34de3d58a1f0535346e01a80310bfd03c60d080f09a0b1b644388d36997b2a2c6238a8510e22c6a62dc44908ae2c32623c8a3150a388a55fca85163e353458e4a918fce1e22547c19d028d2a2e5938ce116152a1e36986fe950b21d422b88a295072cd458d832308ae0f6a540c6af0b2a1acc02b81a110421cec2ff4a7f80ae1ad253dc6f30d630cc443346af8d6201643574a7780aa014435a4a75907220f43d14a738de2219a537c1a101d929ae376874694cf311c5d340678662219c0ed8366803f019c00f4a6594be2b4c1ce8aae94bf0e9c1cd8ab294bb02bc2ed4a59957e032c58a4a558026078c2a087aa94a71bc4379801494a3293c34085d8949f17740ba85d89493039c1c54a458966134c51e4a39801e0ccc51c4a438092051a520c03500661d3a51ec7a3143e1f8a50ec1d7143928ee3a98ae2947302ac51bc36b06d20b1c10a4a298a7e14dc32084dd0bb1289618e83a103ea0d32511c44307361232510c53f0979287e3d182bf0f5525b643c896c943b0aec109496d8646110c1cd822706e625b42464a1b863637b250cc86918b5285e4348d1a942b1bb46824a138ea632f200aca55002928465248a1c941f291450d4a01948228624eeca3d142d276652e8a1493a7293450949d194b228424e7ca5f141d26265298a008b53290c4ee42e594762762035ca3713a5017e52889d080bb293c4e7403d94722622011c0230b5100be172806a803f007c017403b803e00ea013c01f0079005e02f8027002d0036006805c8017002c02e40098012017200aca870029287653d8014943729dc00a4a1994e6005250bca6f002928565478014942729fc00a4a1195160052507ca9100292806542801493bb29d400a49d994d600524e9ca65002927465418014939f2a0400a498994ce0052029c053002901460288014806b00d400a40338066005202ac055002900c60188014808b26240224001931200024aec98912b9013e4ec804e91c3276447048fb940223ea471ca0111c5237e50088de90df287443748dd943a237249fca1d127d246e50e891a922b287448a49cd9446274a4abca2312ad24f6511893c928728844a1491994422462497ca1f125d27265128a10895f2894257407d944a01f24d7ca25139d25f6512897c922328a44884995945227320c7c995031d241e4ca8906930726544c14929932a24a2486c9dd121923fe4ee88fe932f27744e8493393ba2722437ca1b10dd218e50c88629263285c431492f9426218a488ca0f10c5243e50a88628ab326bc2ac44af932e12ba0c7c933031d2436498818e921324bc0c7407d921a01f2483c91100f923fe487807c809f242402748fb920e013a022c8ff008923e647c804491c723ec022400191c60002470c8e10001237e46f800091bb23740004c518de631426f6c84d1ce134664478d1893df21e44f74c5b8da6316a631c87918c523a61cc88e8998721dc6614db390f636ca6b4c7631ad135ce43a8d729b471bb46d14dd590d237b266cc6d119b1346e3aa8d1a9a0b00346824c37805230da607c02b181d367642a8d9c9b0302246c04d17801a375246ac01b11a9345643d8e14997b21c465e40ff874603fa689c3371a2934364458d169a0f1d4c7164d01806a3842667c3371c3932961978ca498a71bbc68647b590d21ed2626c03518a5035601480d4860f018c18341b180c206c20d7c061035d028600c80a097e7222c5f941fd803607f20fcc01b03f107ee00d81fa81af00a406b40d38052034a118c02b046108be015822e846700ac11944fb805a13ea27cc02d09f1134600e84d08b3f01942cf40398dde313200bc0170071027e00c809e8b530aec72145a78786242a035c06b1cdd169601a8cce804b009468345a3804a3402285c0311a2501b603685a68a0b))) (q (q (ReplayFast.packedGroup 6 0x26f604d8609137a3492725c22709e2392a7c8c1f50ec63e422cfc2490e9d15e62bc859e88bb21d422e83750316228a81cc87508ba031c1ba50378cca177a4c3c8e3130d40d646189d89b5f0dd4526cc85069d001e4bb8376800b1d846d74003800e00140018a4d13a1239e3f386d911cd40ce2d685c8a0631fcc34788a682b7124c0ad848c8a9f153c2a88d5082c7058c247815d02b235120b1c16302be3512817c7ad1a8d40b63f288a6a0570fac14d4e5185fe39444174cdf8d1e337a814c2970f49409e22683729b6f222c6db5025834606741fe50239d8e24ec0fc50218e962024124501f934a147280ec0df0375406e36a86d711ad406613a827905ce0c4a7c8c4cd10da317c1a8885d1f21405e285805909bd29360038005000629344ec501590fa1b3278dcf1b06a1404e1828a22949b23045264bef89e21b645f750118c1236ca7ebc1f50ec20c147eb898f0919403e4448d72a01b21ec60d500b8246047c0c981baa01313340fa8dd4a00f14143a75005899e131c6005003837606447fe864aa003203c69b4fff8b1a193a7fec1970375347e43b8d1e97df1f9c5f74ffb8c1e176a7fcc7c70f8a01327fbc0b106d13fd643b85ed1b961cc2244c227019621dc278875d006e34544e389cb11d624a44bb825b020612241bc4ff389ea13dc5f54ff1886610d40264fef92ee218a7f6c5ab0c123dfa7f5c13d0c9d3fa62d5860901363f9e4de85ca9fcb0fec15e84009fc70b640e582849fc3364c1ff82ef1ca53f7e10787209fbb1d8436987e90dfe3f6e7148fd993c228126d7c86b0da6243c6d74fd793c625943808fd590be0d32514cf9b0cb63cb43258a290c9d3f4e1d88c65071201fc23780ec9fa321a426685ad1f9f243c37f4fcd841e1f1c3e2836706d605cc0264fcb980a2cc2551caa3001600244e94fc98dae0c7c4974fc787620e2263ac34f18ea17227e2c19901d53f0e37686ef13113f062bf8fbf831a2fa27dec37505be0dda7ddc23f077609d27dcc08f06420d3a64ec5db0bba05dc64e4c0d8db230327dbc7190e3615ba69bc8651a6d3ed6005800d00613ece34e85a49f6320043a44faf8bfe16442d24fad8c162e3a7d5c5930b4936ae26c8daa9f5316b431c4fa780fe00827d2c66f0cb62e7a7d1c3db038a0aa41434cdf8fe613b466f440b839207ea0c3c2dd0816061c4608aea9f43172c7cfc8ed12613e5617f848c9a3b0e8c68e41878816222c18e82dd1f2a233c4608a8d15522f445aa8449080a0e840c34f9d896213727cdc65b0bb523963b08dae8d2723943494f99933e22827cac40b05ba3e544608bd11de22d527cbc4b70b161412778c3a11de13dee6b589c50c163dea7cac40b1f27233c16e4daf83ea36ba7c8cc750b95102e2058ae89d671a7c34e8ed8830f061c759490f985a243a7c7c06500c620ca22cc88b08b21fd44504c918fae32427c6c4c90a313e2e33785da9f131b644e449b38b3e01144d94f878c7e18dc097812b0caa3002605cc0b11e93e1626787b71da53e0636987af0dfd102e445831d05ba3df475a8f8108162f3a4ebc8fb17d2275c34985ad11b613247c1c6550b893e0675a8bcf16a63bc644584491d663a8c4514eb587422d4a205cef115122a945a98eb5080a061e4c7898d131625944be8c6d081637bc1ee818707b53ace2028eb29eff026c2e54eb596a6101475a4f7d91922f527bdc4f10e5a21742f44f2f866e3cba16ec2dd15f53de63db883484431b74110872e9eef12cc7bac55d09b93dce79685de85bb0b745d74f718cca1762779c1e91de53dbe2d685c49edb1b8c3c14f358c26176a792c6650bb50b765d582dd1759384e79a81ae85bb2b7c5508a7d11160c741ec88c3117e2d245d48449080a0e84709898f131a262c4b2897d18da102c6f783dd07b6228c0c3c5cf114207ac0c382dd17d21fa47924f6b8aba193a7b4c3a51a3937863fe84ef1bc2332a7b3c9c113413d9608f812102da06ea7b1c5ab0bd1363e07086191b1d3d863d188930c9110361d2840d0816236a7afc4491ebb101474e4f5b8892228a7accbd11eaf1d945b54f559bf63cb43254f538a7e276279bcf370c913d463de871e9e9f1c947a6ca1d0f513d2e19c88669e931d9c37187cd0e413d1e5e486d3176d3d166848ae89e871fa45d44f418b3a1ec44164f3f866e3cf637988669e7700dc28d4f399e5a193a79bc19d0c9d3cd647d89389e67091c3a74f31817e0402797c24107113cb60b3808100413cae0b385de9e5325f44c64f278f862262792c957050d34ae3e18724881b0c742068d2a9d370f6c13d87a48ab70c8c74d43158ab60c5254cca990012003400582e494c305c409140018a5626b40228a61000104ce0c2807702653c8e36887570e093c86005803c9e3f002c4e845b780e216dc2f54f1d8fee2f0278dc969124e040278cc4d70bb13c5e30c8ebe9e2b16c404a85c89e2730544874f118dd61d3a787cb030fda2bfa786cb010fd22c0a785c09902093c2636b86d511b13c1e5d487e9174d3c162d785b111b13c0e37287209e03077414d4c8392de28ac1ba88a3017e320a77fc4db0e493bf62d58b929df72d5c2218b249df326f46a24ef79dea091430186a11db13bd612285031db10b86092864a85af0b5c17082569d07100c09283dc81ab0dd47288e8301a93bce25f87249de311245a94eef899a) (ReplayFast.packedGroup 6 0x12ac27c45b9911a16e26f6c5951bd934f636c8d3c97df1d645f74d238da6348a847c7f721c941c64399070a0eb21cc83a4fbf90d6423a032c0651f7d3c564368f149dbb21b476e4e118dde3842542c88b150928964358a249c4f222c71350dd8de64372788c80d1e2145ee3078f8a9d231b9c7484f0185da3c028bcc58b225543fe38890fea057078c815509b83ae426a7e2c0851f893f0e3758fc2a11302148445177954e0024006800b148145d6574823f178132ce5538cb29db3002c76c517384261c928b8c929137d45be1c48441114145b622b8c46a2d7003c1048e069b0f0e546c35169889a089c85b51678676219a66ec61919b9459601b83a704b9458e282874aa2c30cbc4ed515f866a11c41c4515d865a03841d7838ca2b7003c010495190da00dc4a88d78a2b30cb47039115001e439a8abc09b07320d3a8aac4b70c91454e0589151878a0daa1dfc3bf06cd453e6fd807f18b1453622690b6a297077c1244c7f843a31fa8a4c00713e9451e0eb8214930f108c44c4415930e10528a2c08d06dd450e14c87a49c9b26dc4f08e4ca28308dc1c44d3b888634ea726ce4d0b8944fe36b81c30e0144f60088020928b35b44534233928a08ca89dc6d10e5d44e61968fc6a26f075410a513590d60b72899c7b911e944c61cd8875089a1b443ab82270e5e27d460a8977145e409c42d88a0a25f1fa47308e28a25b09e413b81d5043144ae25b84dea25316cc3438d1e948b135c5224cc389e2330a893c8210f4944960078146a2470ef44424ff185fe3fc2740c38b1d020e3a890c0bf1931447e6328480a23b032434885eaa2370ecc7154cdb8eca160e01b83a719b515de2bb8583105944663f48db6a22f07a462e4c1b889a306a5f1c53f0c912aae3b58be284c71d3c3a382630f092a9e5558aa6a22b0dac03f8e06a22712e426f42b185621232888c7ad104a2264201848ca21f0e44131838aa21b1f9c3d78cd8a21705141ff4915922a027a884c4030695441e35985fc9a4721a43af8d22a20b051432751039ada2282880c4b509b943fe25a90a8a1fb27244b78c1aa1f716cc4cf9070a1f3390412450f7810e219a87ac123024201fc07950f38162176a878c04f129208ba877c7c509aa1e8c2c984bc97ef117c877816717ed43be1d58368a1db108c19783f8a1d71ebc3c44f7597ce3dd2874ca3311de1232873c38d20c60e2a872c8711bb9438e0ba802521c3004405b50df88860c8c5118f299e520f6a86ec2990f5143561b5836702e6435286dc32f06ce436620f84210099435e19886e906d60d9c390872302e615ac86ac2cb0099434e19d833d13b943462398815115d433e3b88c70a19b04f40bc4d5b8c12356a4cbc9971461348e3d78d22a1971ba439250c98c221762863c56d02ee0132862c32f1fed430e36681930c01430642488470f62148c3c44fd593c625947ea8704a17f08f43a44a9d953a002c004800d13b942f60d080eaa17714d43d450b9803a006c3814fff815602cc0a44a959ffe192a035ca9500160034004806aa16f0c6c1ca8372a16b067c07650b382e600827eac8491fa942c65688aff15de2c0c579896d15e142be139888304dd3fc618189028007000c7f84eb380063aca7dac0031f6932460018c909ff3000c7fc4fcd80063f3264ec00319393bd60018ef49db3000c76c4ef780063bda711c0031c451f7600187dc80a7000c0294a77800629da028c00300a100c6001803080ab000c02a4033800600ca68dc0031a3500d600180349483000c5204e438006390a707c0031c1d1f4600187d09c1b000c7064e578006395a703c0031c0d1f4e00187d2885f000c2174c278006309a624c0031891315e0018c569827000c609404d80060132612c00318492fee0018bfa9857000c61550ad82ee05ac1fe50ab89ba177a854c56b09b9429e4448687113d42962b08542a13f000c84f50a38aba1502815c2bd205542861618312a13f184468d509d82d2051a84dc2bb053542560019094a1331b4c6ea509782d605227dfc5771f7d424684889d0a12b1f943f68a4100bd424e1b4836d078e0852848c8c113a530063488451114d15fe2f6857f0bd50b5e11282d70e5d07b60f981ed1801423e0f7831f06a142361d9838ea117026c84250298dd620448145089833203b2843c6871a9942164358763099a31dc7c85083843a02fc1c8508197d2195c46d507d819241f283fc12d088e063a83ec6891dc141ce01b9072a0f703a41c84ccb8d1e332a83ac5b320e93e460fa8f9110be317a83cc4c30daa1c1283bc21d04e941d634385eaa0e713ac28d507191121a1c4514fbb8ee23eea837c23f1c5641a4137506d8c9216543d1506b90261a9c45741838302060c45147458e8a180a834c2e90625419e1da80e11945419647789bea0c70bcc125505f8d9e1cb216fc2df20bd41860e681c30699417e169848c9a571b94695505d864e16c44e44e7590f625c44e28e74a0b7108c1b650598c1235620f8c40f03e20d3282bc40f069a4156156848ca0a7046c7fe85fca0a3184c2ee504f852e1002826c93f03f5412e1aa8230a0930bdc2405047852e11cc2005045853a0ffa821c87b06360e5422580d106e93b6e43684111db5410634784ed0bd134a61ca84431a5140fe3f48ddca07b064c079503b8ee222127e0c8a30b9e1a4a692c8d91f81)) (q (ReplayFast.packedGroup 6 0x1ae435b85d89ca70794729525d8a0200d2915c0e92455490683d8391237648ac9179259006141ee23c907a9a03140c680846d08de490292dd11d0e952aae3718aaaa4b314043a7525788be0fea798cf3107214956073922e9e1706b4785525381ce180a928c811101e3ed2927c93f11f11d1635680e90e89493629f829aa34b46941fc524b865a0eb471552498a02140c0048034a48f05bc0345245801a00240058a10a4870cb41d69220a48347e48bb87370c0548fe1238ef50c0548f60ba80b6a47709dc13a82c1062548e619683ad230948de91b8175239e02da91bd231016e48d602684d90bb148c6024816d246148ce21e804902de05dc918c0b50d9948be37786ed0061381e70380b7008e0852916c61d239e176a915c81710323ed2365c21121aa1c92311c01f023e04643658622920f1a6c4835229900a0c34421493b83860b64154893aa44f077c0ec8272a44b0ccc19889ce9ac316ac4398d6086230b9c1884f8d8a9e3e32911c0ad06d1488611f838c8857210441e82cc885310ac214804ca43f37ec86481730ad6013290ec64b0c9204f429b804c927708c449d81faa43712344c2834ca43318442fd4e55884a395290bc3ad065a4352597c88f111a2cba90ac7f71b823412909c20106cd3a4e3a48e930e9548464618b90852b0a54005520f88660db2906c245046e1e0a905cc91113148261ff819b0291106e20d84190099481e44c9205884e4156212804c9c3b324470e4b5d88be0e2215bc4f10d0e2d72158c2b705610ace1599054a4070e6c192821f204d4806515897d1c4d47fe0a4804d033610948fec28d07f1431e401880500112a9e55390c6a1ab2a9c86a50db954e436a86bcaa721ad000e55380029d672a9c7594c91954e32427fccaa71ff13f365538fcc993b2a9c64e4ef5954e3bd277bcaa71ded388e5538e228fbb2a9c3ee400b954e002a004caa700110036553800c9cdf2a9c7374e0f954e383a3e8caa70fa134065538d009c1b2a9c7064e57954e395a6f8caa71be128565538a148fa72a9c3e9442f954e10ba613caa7184d31365538c4c98932a9c6244c57954e315a01dcaa70075009e553802698972a9c625404d954e0132612caa718492fee5538bfa98572a9c615509787fe0fe42d8c19b212d16be2d785b1181d47ee5cf907117b147e65538ed90012003400580350e9947de55386670cc601328fac0b123e705c42ed412791f2049c48251f1858e08628f7c3b91d6147b61d18fb8a3d71b9c37489d0a3d30b241b64f1f954e003478f51e78ad615b42ef51e5954e083c7ef87230ad643528f1cbd3089a2d428f0c5f901e1477e58b822717494776226837493e3212442288470fda1d644f851db90f2363460b8374a1b32a9c86c51d982ee10f28ebc2cb05920dba8eac6ed0dde00f28becaa717f61e92790caa7009a309c29986489cb32a9c0068f20996b2a9c1c6874b22fa1d222c0c16b231d104e2fe82d780fe03aa157c1a31cb1062665a8f2282bf0e5c11388790eae1b4443581f50e0a277c4f48c6117fe25544b5913b0e620dcc1bb82d704ae0d341a8858103120abc243815f1202104a8e9c8650e9629ac8e8c2f50491473e553866d0ce201328e6c339001e31941d8807f146d472e43888a71ada44ea4a2c8710fda251468351c98cc6193a8e3c44d114d47165ec8889173d0a6e3d487a305e20a6a8e1c7a30f4e1bcc177829aa383089c3ae87309b9713c4305887717de372c2f751bf8b1612dc2a051bd802614ec14e4907954e14dc0268661026e192a094c7710e91024e46d88d9012604a448351bb81ce0e428dcc2031c290b9619e833b05c946de00880eca31f06648c751b582da01a28d8c1a3236146ce3b38748a363066c32551af827a0ffa4a1cc6d20e124ee4a1893aa35b1b643c441fd927e07f24a0c8e1128146ae0728050a353067c04543158b0a0c528d3c45706460dea4d1c0371345469613d878aa34708e413a51a18c2a17ea8cdc4cd2335467e3fb9130a33b1334278919b8eaa33628cccaf106462bba8cbc55f0a8534c61ca8d30a32b2ccc0fa8ad4a3270e541d08ad2a323011c341518f810a051a8c6c7550ea62d9a7dacaa700123ed26f3c6d11bcd462e17d8270980716bc0f78c02a31310ec328864902d615a434151879e2636328c2c23b0711460e0b9843e949b29348065181954e002c006800913b145fe1748276a2fb067c625511d85ea3b62877c0e90bf93b665538ed89f0f22447c348e78eb6239a7ebc86b1fad061e12981868913182c2444fdd8f5e3f72875c89b21dd3a664388e989bd71bc48754c1b873a306a69ec3991bd5239643588e4949321c469e481d8672292240dcaa702ce013233fc81b00b6207233dc67b009219fa7c3c5ad1f0d360e4358d8291cf21e44734fd787423f5a0c3c89b030d3e463b18f9083db006c0f64489873612227f9c02d1fe543be1a081869d33221c74c4ebd80563af255fc88b157d43ae29690ee9c9b21a47264c1b90e6306a4dec86d13793dee43b8f7a9fd321b47f44fd3866a3f4a522c4b5148929564328a549cf70f6473d4e2591163892872c6d321d541f6439911c9af321b46bc4f5b91163d6a813c875204d37ae43d8deaa06321cc818504190e641027e4c60920f907c61d081f09b5721ac7e447cf8f9e36aa7c2c7611f093da64368f6889f3) (ReplayFast.packedGroup 6 0x4c362399326a61711b4238935517aa219c25a909f14ed46566f984b300a9041e98e91b1020e4a2c96f8f2510fa3ddc32491358d722eaa083d31d23620a7c99b934326964cc4241933d268246c49988bd50906016c35a86111bf61a1417482f325f24c0c22084bf0ea244d4972877f0b4a0f2c2ff82d7020e09bc0f48bd9114628b44f18703177144d6308868525f24c0c3a8877126be2f64986930b232a44d4422885110ea1bfc58c535fa1e6176c16b80ab26bb49742ff5331a362119c9998bad119e4cc29adc32d06d546568ca8af0a6b32f644398b90a68f183c9a353578c9a4b7c2ed53558d2e46029a9c8cf17a94d462788cd8a6974d2c9a1534f977221ac583534d8d4246029a5c8cd17a94d26350800d0012346a9a3c5fd0bf63ed49a2c0e709fa00d29a1d337263a46c499f88d126832f5430d85db25be4a2a99fcbad11962f5299ec05b1be6192299dc4b10a094ce65e587f717854cde4569332a66b0f141b453339eee1922998c69725314cbe2d58dcca65b193c0a2932b9a3629da2cfc7710b3d4c7698e843b007e12d4327932987e6219a993cbf923014c961138c0ca6474c7c029532196420e545a9531f896a219a67bc32d19ed4c7621d92e3148610ec327531ba13a226298cc169231d4c5e4348bb6a62b4c544458887166d4c5659f888f17994c169828bd6a6272f044388bd6a61f290c32740058b56001296fc08125bd4c164398b8ea6072cf44478bcaa5f716ac47352e1810a03b496f8122a55728b44f192fb17714a964388ba4948700fc2718011148510f6024804b08790a7e14f91b100164a94970930525554b86374871b26054aae952829f2362002c239928b07d222646f986490d0a0cec1ec846d088212fc9558c3b25c24b946fa92c70ea2057c3bc8bb917b22f2c5e88b0711461ebc43592aea5cb4ba4592887917894b8643f8066a5574a94955928aa54b0a7c95291b100160bbc17b8cb300264b94374871b0f4a079c9878df3066e4a2c32492e102d21a1444c93131c222f543b9861f0c22372e5b58bcb17862e445e88acd1b962c8a725cbbf15ce2d9c58f8ac91c962e326e5c0cb1b954c4e2f98504a623119c468530f801e176c96f928aa5f34be45dc530da6161c0c5d1530b93be31b4451930990ea2c5a983c87516414b9697293058de64bb2972c0570026003c945814700921372952c29f00264b9495286e90e364c0c0058143034619346f9853709b54c0e19d82f326030a4c0f352ffa5ce2f645dc8bcb15d64bf65e88fdd16a94bee37f92f997961ebc5e852f795c22ec45d98b19211e35b475752f5977e2ef47ee8b4ca5e7222c59e52f19d922282977c7ed17494bb617b82ef0f494bae0c38b04a58f4b1c5ec52e990e221d458d52e7977221a45bf52e58026136c024855d25c34b84971c1a303361932970c00f028e193a89acbb9226a2c1a96fc167028d4b7637492db866e219a95dcbd9179648545e1429f853e4aec02c800f152a051c0b381691132176c43e8bd4a5b32bfc57c8b0117de2bd214fc013053e14bc26d52d795c62cd45a68f5d15fd4b5608f812102da02ea968c6d90e5d4b3e9688b8ea59b2dec2d58b8ca3bf477c56f429fa54a1c6c37492bb00b60164009800f259e11fc14f8eff0092051c32686972553230c5d6429fa5764a9402c805b259e120c38d86e9259a4aa42ca87a3053d4b4e2178898853f0cdc00984db241a0a7a954c059001e19340a3816925510a7e0f3804b053d4b3602c92bb00b64b3c966847ea59f4a9438d86e925760164009800f259e051c0248efea5a321dc5e04497892e2262967c6a70c994b364638bd4a5972ecc5c38bb116c213c452452c9960207d457252b3a566387c5c952c7910e2f2a78ecf1d17914aee19d8c39152a0fa444c92bb258b1a5c5d652c3844e4852960c3c724254afe5c38bb117de2d8295ec3c706cd4aee00986490a5e13720afcbb9151a2aa45e18aeb16462c1c18d815ea5732f4c5df9215178d4ade5df84f116cd4ad612781e69c3f21c470f4df59bea2ecc36c8bb0a56721dc70f52b18dd2459a957ccc10dfd4ab644c841d11a54aae1f492a991322f52953c98717a94a96009803ea5472e145b9860915814a86950887b10f22e22950cb1310ee2c6a94fcc3b0ef5425684a87ed0fd23f0c02f529d865e3cb294dcc0f06e54a660048f1ea35f43648d7529785e6120294ac199010a03ca8d3c875234d4a4e3d786d31f9d4a460918e77003d09660fa83a104b14a3e19e8400a51b27e44f651878dc63c562ff85fd0b22444a3fdc2250ff61cba601c6d9230d1ed626689e1136e1ed462f8f150b8e300c2e2505b865e416a604c86918114a2e54a8df30c9d488e02684292445468e10091a2a513219c198833300694a1e432836aa50b039430152838dc61dac940c20318a949fe199833124b949f630990510162176c2b48e0f000649ee105836ea4f317ec2fe850301be3ed2828c0b120a149de371876b0e9126660958998a4eb1ab493a4d5590a621146aa52758d563b62939c0d907ad49c619c833721213f6e47287af1fb549be0ce833508020abc15e829ca4831ab4355926d048e4904432833724ba1d3a920c247072249042fc8e10a4db0ce40048247237549ae0198390a4d30cdc0285267876a0e3a932c4b50bb1498e2ee8a4f0041498611d838ea4bf)))) (q (q (ReplayFast.packedGroup 6 0x4dce9728441184e0134963813d0ca22f643429372a7a74f4c99453e188de11b48c053df8906219a9d0c32f27414f763b984dca7b7041c9eccbd527af197c5d553d585de0ba4166504588da0cd482253998ca205ac3414f81896a12cc3d492ed17ce0fd432881a32731399e5be93171cce2edc5e48f81179d4f4e23986a700194ca69948650a7a30a443d453cf8b2e00329e6c77509b94ec6240937f83464dfa9d7c867067a0cec68d53a18676085a9c7c8650de64e3a9cbcb91160e2c8c69e8acca6f71a8c2fd4f75865e3dd2732d2ed05221e943d4853d104122b60cf8fb489374c4c5eb8bc915d22f045e7937b1641120e1f883e505990a7e083856908824b8c386871b09364bb4456829f27421dcc3b487771dfe196c2eb866523ee399424192e508fa4e0c59893b105b94bd65848b0315fe2bd49d78af89ccb4bb49cb88671cca4bd214fc013053e37b40d1800ca79719043d1859510414e1e9c38024a77f4bcc5ec53b986ce0dbc19980b6a707219c53d833300a10a7e008853f053d126e971871b0e1a041c2b49383274e135c456849b27721adc0d186b500b64aa423f53b98eee1da40d18695277e309c9dc93c99ba64f1e9e093c596e62cc49e1c2dd10da2bea98ecb3f17024c7458453c1a54a2eba9dfc7770ed21a0c0ba8177263e374c1b783c308f5126e45692e3274e004c9c181a3020e1c6c2b493bf17aa309c32f86b500b611fc151842f09360b329dfd2e3274e4e0c0d181070e361a8400682ef05d22f54613889705994ef6330804ca777068c3508cb3001a0bdc3a753a1820e4e1c9d048ad915a4e0a9dcc47b090610bc24d82ef05994ede5bf85ab17214ed619883331a354e0e0839383274d4ece5958b8121d62bda9d8cb6b17222f0c5e88bd9275f13c44f853ad99661d3a9d5c36d06ce0ebc05b53a982ea05dc1b653a7820e4e349d053a5875a4d6a96cd2d916054e8e5e58b6b17222f0c5f78bd0a7430094083539f866227629cec1e700a54e6e1d7935aa733165400653979e7e4e52732c28f00161bcc7325395833e066c028833901154e4e59e939196aa2c1c9c2c40527094e3e0458050a5c7041c971938d8cb64e2e3328baca71310a41b753878cca2f529c2cb3d16462d545e18bd112da2baa9c1c01109660a7a9c0c3370672015214fc29f0ca14dfe02c819b1be619429bec867266f0cdc97ac33913b14b8e0838f6b8ad2138a6e3c0031b8d399e4f388ed16fa35445c7446b95c64bd45d8429f82d6066c0a34107853e041c2358f6b0e1a4bb49718e6709ae46c499b930b13b14cde32583f313b54b8e7938425084e0f9c026855d0f51399e97181a308d6041c7b5870d25da4d1473352e388d6041c14f8be3258b30c44ec4f75a1b20db27b5c46b1eea2264212842707d23dac0264f7588d63dd4962810723623ddc733ce670b2a4602962c46b020e0bdc7bb8e669eeb46c42358107053e2f8c618864b00a601541f488992301399e3d383f50c9d11ae083829f08d61c3497692c509ae46c426c8e671eea11ac96284d7053e46c4083870d25da399c6f6800913b1399e976864b1cce051c0b4889913b14b16083846b0e1a4bb414f92c5034637b400691c29eeb4b4c7ba52c5820e11ac386829f17c6470a733ce670011470e9a292c509b53dd6456847e88d711ac08391b12666470c00880090b2a3dd28e1c29f020e46c47bb864f028e0124023910105353dd67ba91c309b911ae08382f71eea11aa8e1c04b23854b16025829a88d70bdc14591c2820f11ac083889907d24a2a083c29f020e11ac96284d7251605144ec52c5853e041c38d846b266e4b8c9a2910513b200349629376a6f74c949bccd6d211d4dde61891950c914cde02d82ef05d237cc882864f00a60fa409e84d5266d4c2e004858d2209125e88289d088d74c2c24b846aa6eb186c5d65355885236161998d8488d711ac083870d053e1d449aa8bd50ed21ddc2328685260611049728bd926e7228c9b8ca2d1ad64dbe5e58b2317863abc575536d96fe21b4583536b8c0617ec30c8fc4a6d34c1c5eb5355a616119c9718107053e4da49aa8baca6d31c342325367862e165a9b2c81f22ed4bae59d8bd725d62ba29b0d36116794d0e9a18b80a6c72cf45ec9361a1d62c1a786cf0d16114d162ae84b309b54c462fe93450bf511ae9858107053e11ac3869310a6bf2ea45d28ba7162e4c9456f5311a5c611943539180a6174b8c083870d261611ec23f805b1be64c4444c864f02d23d2c0a3534b96762c1418e83dca6234b8c985847f053e11ec083870d2622135c7a58052a66f0b340265311a66e1a14971930b08fe041c5ea87730ed24c449a5534d967a2dfc5ec8b0710da43aa9a5d2b3262a2dfc5ec8b9117a22dac5e185ab0c0e36d29a1cb6d0c0e2e4a9a0cbcd16da2f4c5c98bc509e216ac36c87e71b994c4623d869526214cf6196911507194cde971930b267a11fa998cbd717922da45c78bc1211e13c46b68a48a61722b49855327968a2d045a68bef16a14b8e02c8df325c54c8e18e840507b94c7e9868b3d16fe2c1c98ec86d05b94c365ec887117854c2e083870d053e1196433864b0c9202248ca4107853e46c4083928b028a0fa41f98899232a1924985846108ca4d349aa931f14ed4c2e98e8107053e4a2c0a291950c920fa444c83f323624c2c98693230901) (q (ReplayFast.packedGroup 6 0x219aa1fcf7709ba50f62b493f910fa176a9cfc1d910cd4e1619683b126b6219c0ed8a36a66f067445e819d0e1a219c3bb8773273e2cf4583933727094e7e6dc939ea877505c01f541d9d4e2e12a0bc70d004a4d1438d8eff00924e1c4335385a70a2d52a07c36d06ce0f2405b53878c9e3cdc6ec419da70e06729bdc8ef1eb94b6e2d585e50b89470e3f68db69c0b089c7024d97a6f6365c2c984de9d9f03747da419d833a1c34a098bd51132470c76787670ed6503c46992d3085a136459d8bd716fa2c1443682dd260e4c14433843b25b5503e0ce8ecf0ece504c8e1931517aa2264201870d020e2324a0784d9251649c400181251bfe2f5c59d8bc9179e2c8462d83dd0fd25072a07c76b0ece100c38d934509b64c64705930516762f245eb8bcf15d22d4c3f48305089236dc51988ef202612345908393065a0e2c9ad8389241a22aa9f3cea31b6d3b3ea0991c3262a06745ea889908064c4c59d8bc917822f5c3fb93e709b24a2c001842f024a2c145a9831d1d9d4f9e38693450c9e3cdca0b4ecf88923b3c6db53198d2a19228e1c19d28262f5444c870d020e4c643b3876b16762ba45e793e725a6232421684d9160a470c5be886d26d20b729f3cbd71676222c44c840316a60c1493893691642404c86f898b04f631b43d287e51c4949c69388866a6330674a098bd51132100c386875126264f9c1298775281e13648368003085e137c469931915122cec5b48bc117ae2f3c5828b53171e222c3f6831d089213c46db89f1145a28ac4b289c51ad625f466b934b07b62174092864b0d0a1ae42f88f2500ee02341a982a911a93bae4458f5b1dd6227a9f3d3131132100c38d870d0f06231c41c8a750f4a15749a2827b057a000c71181690c961a1459d8bd7160a2d4c4458449063a50147ad536fa6de35b49f353d3974a2cc49e98b48a8733ac48ac5437871204241c85435965211245a054338c3a43ca0aec15d092950ae45193a70fee50aaa16c5fd2847164426f4465866211929f4cabf28462cda24dcb3b27d2126a96dc70d020e50b407392db006150b6a168ef726ca4e041c850eb967243ac5815431966e43ac580542f810a00c2a16cccf048e014c19c83909df73bec59f542b966a11245a654278342509aa14c44d164d509e0cc864c9dfb3bf45c05425a816227aa11cd4d167150860b28dd8a7ff29ec4ec506d8a7a41b2185c30b0599480614a939ca387397c9a291c324021ea419b8ccf27fe06843264eeb9dd62d420a0c14125bd507e19683ad06cd50764c18bf2a6331a543079318a81f4d1426d91c30f461ea4a068049001e503c02c8820a83705a46ec53198c964c6430054198a7a1a5c324539d8f4a44749ce8820a82f05a46ec886687c321641ee83e1088616d45a254158c96193c3538df2a8272f54a08c8b5175529c65d28cd716bd28fe01383d304dd11565c48d591589114e5c78b7d0c122b2a1f0c3dd07c2110c2298455050628fc5388beaa6532c3c68f8b1aa53f2e9c6068ba4a4034d148e1940d001545de92781f8a2370c8c5904e11a2ee3844520419d97aa4ca40ce829f9eee3cda0cec29f033a1dea455c07f006106760ce8bd526524ccc455803f0d724fc2455c29f0ef62f5499493330d0a0a7c08388ab11324a2c2018169024a234c6ec878522362f5c9838b211676480455f48ab97aa4ca4999829f020e1a9c3518df30c9e4fe401f88991e4a22dc0b486291156376497184dd0f0a4a7c433823d0096382c15083c505f2099c943540f828e0a542ca864ca81b1e8c17887a8a817502c3f68b1f150a2ce2a05cb35150a2c6a934c23503cd326e5c88b7f160e326c56645a383fe079a0a0c05710420502270c057104110ee19c9268833b397c375843b1eee13749ef87a323920124408819d25c510ee3758e5f0b46138421d804b0f523cdc14a829aa7ef082c1b353eda6422c12863d33325164fbc2ed48b38b1e37ca14fc107053e2f5499488b327ee4f343b780490aba4f7c989864f27f23cdc44c88c70d0a049454780851bb2100c70590c727da1e9c13d8bd71676316c73d888b13060f7a9fbd3f7053d50265db886b1609501e593844d161550164c183daa80717fc03f8d1aa8031bcc14a87a4a3331bcc14787a8828304dc0a0919900994ffe0cc8141072207740284a9da2622a72939c391071249cc01853fd9ada36da9fdc5ff10ce039c3798030a7f319249f7864ea7ef3ddc3c088011acd466677180509bff37fc8cc53f587160e2401882411f694fce22b8b10a7e34a2c79293ef833a4b7a14fcbd526524ccc342829f262a041c7bb84dd0c9e012444c88c7024a2a3c8c784031c16020404493ed26d22f5c5458a2b12fa2cec7138b20a7db4fb43c083ad274a09841c753ed90ce1ce41c848a99ada22a29f5c6a10d4a17fc40e8fb51e5e346a9f4c457164140f659e8457164528e60918a39207a047a9f3cb3d17862f2c59187f717e54f9632686cd03224d5a9efcf7709ba15a432453db967a11245aa53d38fee36da9d3cb3708922d3a9b9c1f5160d4ca633285a2a5c700240a34f818dea079400581e11016210417c429f91662f52083c751020e15a414f93db274e12cc25a8f8126fe4b8c38d84d70ed21ddc6f293d326e6011c9ef800d0902230c341869726514f8e9f187ed0fd22ef29f1cbbf0fee2f1a9efc2e927bd) (ReplayFast.packedGroup 6 0x22643be92c4908320843b48f76907720ec4ec478187ee1ea23bec107033a38cc24b864707f60cf44ec4497a20a2762186c30d28fa0674083877d279a1e04868849710811e06083819d061a1df49e690f11c821e029e6d0dd0c8e38e224bc4971bb721943238ddaa1a30c340ce81071c664342878d3cd0aba125a719c33b1c6543463be819d020e43c2420cf1f0aba3c7c3238e3921a23c7c3238e3920da4e742008291052e01340b989d110824c2a9cec33d07d6449e0299126a1a320ec4e84e418e361c343be830d033a041c86890f106760a6472081e6a1e3125c323947f07f54346386877d061a06740838f1f0c8e38e4a404f1f8c9e0fbc3d44e39867638e2420c1a1011520ee354833d028a411c985477d861a51f40ce810718621924325921d290e157429e82910efa4f348788291028630c461f82c710764e7437989d89077050c8688f1e8efb2104186819d243a0a4432581430c9214f4a3e81070efa51b41fc8cd3274220ec166546d986230fc16389d10de61f7470a800a90830674186921d052230c4083884121e351b41fc4841861a0674324853d0c96050c90e82910e1a1e9488e871b186230fca3989d0861b5244a3e830d262652140e0819d020e1d44a3786851da2193c79b8bd52926094c44c88c707de20e44208235001615c43508bd715122a945e48b5317824cc4443844f08a211348789214846b08d417c546f833a521419d81072911202e9f1889e861b5214a37819d020e50540a1949129263ddc5fc800b10160a4c11a830d05f1524ea378781a8fa1e02a48d46f28fa1deaa44d489291f1924325855d291b04f4026548b963a11345a75489851a0fe42128bd4a90b06749bb8ed1092d51f60ce810728fa397c814948506760a6400581430801521e0ce921d084a2262a42d47d033a1bac4e89483867a219aa40c9db28ff0cf44e8547d833a4a2c0a2947713a151ee6a687e91c7951e62c885950e9d51de3779166a8eb0cec980c6ef2602090c005546f833a1c34a37928aa8e70a340f3546f828a51baa38c33b258551be433946d86762742a35c31b163e23945695465978a2bb45b68b93164a2d5c2448acea84f4db49d18d7b1935239e18d88e6a7eb098417c5373a6e62baa961c05300aa01449b252a797a21fa45ec51e3a3c62c7a7c0cb4d089a2c6a71cc2990801365e0ce8107065e51946cb85690bae47dc86c8e391ee9365ea32819d065e261c95394271b2e17544418f7706d6219c88281db13b1365e0ce9465130e0cbc2ed80ab28da51942ed80ab21e651ac0ce92a7284e0cbc0838f7709ba4f7c8e48d9725863e0453b52c38d42137c9fa8fc50bfd3e06953819d28ca261ca13946b21e6041c2ed93df0d0a3ddc6cb90dd1f021de496380ab0ea24acca2a8c9917b22e9c5758bc325862c8a97bcb191696113497b4f818efe0f1c100890b11a1365e3428f370bb602ac8798987065e365c353886727ea27644c390dd1f02372aa35c19d28ca4a9c4c3832f0c363e6c055946b28db30ec4ec546ba8ca4a9c30d8f9b0156041ca19819d284e261c7bb93df26321a14a2a8c9913b2261c86e88cb1b9551a62268b52a8cb519401f546797122b745a28b8b233e2c4aa32c19d284f0cbca2253f599320ec4a1393f4a8c72f649f192c725665186a1f88a0a8bf1fa458f5301a602002aa2ecb2116a61134998545ba1ba0154a1d543f945a35ac9d1543b8f46503441052a7a54e06760a0819d287e50eaa2cc8751645515e16e943121d62ccc56a8af1164e1fa47ed5455a84e03b2a29cadf16923f745d34a7f80b629faa28d3f90bb5505e5e18bb917a22bac5aa8b23266f1fb489850b1848e0e22771c8ab21cd119621e836682834cdc0ce86f70e1a1dcc3b48777003e1194a0b86651132136443388c310fa21fc460840300060c642ed944902e6020c836804d20064244010814102420cdc771864b017e4b94858937d0fca1a147628ad5166a2c9c5858227238e11346b790b69d8b316c7128a2d146625c44779451234e34c4a298ec4a8a3514458f5453844e34c456b545195a63d74586544f945a51366b5935ea7134adc5c6537d967e2f145e98aed16ae25b45925341a6822e02232c19d0eee1da43b9871b0e1a4cdca0b84d908ca175c9c4937d25ca2f64a25cdff167a2f0c5e88aeb160e2c8c81e82270fda2fcc1cb8d70a713512c1e19388a897196c4684465833a4d542324e4b96ce2e345818ac90c16392a9c8cad11aee2bba9aac8cf17591196232941709b206743bb87690ee61c6c38693370ea24d549c8943ca8934fe49458df32887016496f53918e1a4df29aad37d26aa186c9c88b30a6ab4df46ff906d0872176c0a0864b0d0a219c041833f03c61e9441082eb059a01340578bc315d62f645aa8b23044e297c9798d72a06b2b445798e0515dd1196a0b84d9033a1c6c23283c326aa10a41b3833120691196a0b819d0ed21dcc386933708ca3654a215447816a01642c49356a8871c6c9458f3727f25114a0d85db11060dba6cad40d20da3652232c19d0e1a1c6ca0b94431be601642c6858508ca511c2ea888306d5511e2ed90f3016601a43668baca88b1c3443354439b724ffaa20cbc317a22bac5e58b9116fe4bec591543da6de2f6299bc19d28824cdc3b48f7709ba50f401f54419162067299bc19d28764cdca1f479b8f36))) (q (q (ReplayFast.packedGroup 6 0x234c185934509b60c5c9e884b10cfe19442cb8143001910ae3b9871b27ba06741868569268a136c258865102d6050c0268bd5084a20fc41c93c90855513656d8227162150fe105836aa7bb4e3418652ab9eea0cbc15d92aaa79f1b4466b539da7a20a44322853d218e3f949ce83fca7930a249e75371806a00c4300530f8ca2431c7f2833d23294ae63b484e294eb1dcc27146a3a5ca50fa0ced3dd033a1a9435086a30d2a4f6453a830d0c8619043428569020e1d4427184db0e1a1da43bb9445001a50ec9878c27118630f49e492b8a1d72dec581886d21d54ae698a92e525724dc4a1fcbc515da2f345ab8b25167e4c9460b8e04a6e34c54972944f22194ae69728ae7177e2c7c11392b8a61f1ddc3b4875126e24c3c6e9943ca6e34b1c5ec8751066a4b949b8880aa7bb0c34332819d0d2a2eb26aec41b07f906769ec819d116235726eacdd517654f3656d8b7916ea2d0c7ed8af6a65f23740934d5d833a48049ec419d861a15a46ae8665033a138a964d31d28ae37f66fe8af710d22bf26ead2c91ba906761868d5d0cbe309c0ce84b5002629fc3328a7527b215a438d87690eee4f2c99782a311860b441668003278d4d664368b72a6830b74598532f861a35743328a7527b21da434287510cbe309c0ce84b514fe4f2c24b87772566190c0838fe5066a2ea4a268a2d1a9a2e9a738cbd915d62cf45839359030d35766ae8bac833b0c343218107033935766ae830d0ad2196c2714d5d9aba2eb20cec19d218e3f9419e8a769abb4f643b4870d14ea0c3432086850ea2196c34b943b092e4b1ca1f4a75a7b20c342b484bf0ee61de43b693dd2202138c00f80110ba2199c2eb86650cb622e453a86a51ce2219c9979469270a23340758ffd1ab94cbe1ec934094eb0c349ec87730ad2138c33291f70ef244043b686430d0a041c25f875114ea4cbc46693cca65f0f646f2932f1fc929d618693d90ee615a4880864114e951fe5948ad916c62c3c7028b40a8fb0bc4176874e987b109461e53d9a7b20c329a1d31716f9431e19d828d08010c361868011096612d495a90c70c914c7e0a392df213a011c84952b59132193c79b886707da4272863d2b5218e480645d8baca18f48049a1830d096612d43be92b5218e2eb2987c7690eee4c7a863d0c728fa12cca3f8057261d51fe86386950d0a1d443b48497260650fea1f946ca8fb4c9c5d654738d421a9400650c789ae431aa37c87305b950ae2ca881ea18f21f486353278d2e1a6c00652ffa64e2d3a900cbad061a12cc79b8697001a12d43be8107256a22ec96386950c9e04f49a18685097e1d44467920125fe1ddc3b892f925ce37d49598497101628b44f18d6b0dfe4b2a97fc8bb0d2a1a1425f942b25fd51b6959880aa82b50545438b00a8574b1c25a87510ed237949598497287e4432900c4b5096212fc3a884d709a60134a158771061219fc72090d9240150ae144877f10ce0fb49d082cd05d60b9c3a75415950e3b4c57253f596ca2b945c58b0116f22b1c2d5938921150c2e20d830b00994d0e95a88bf061a12cc25a877d26864fd495a87790eda1dcc0098011119a51b497384e30092012c21e9387151e0854a0a940f285551b695a887d256a0c3425984b50efa4d0c3b990c6a8d34d3ca15cb3d261a0b729e6cbd92606387c9e65343a56a22fc9a153f591964ad29e6cbcb16d62f0c5c893db0fee22a46c55343861a4d0c95a53898c0e182455c534387b21db43bc8773096a12fc43393419bca4cbe197815ea6371b4c5e552b5861a12cc00892b517aa193c79b931aa65b50fc4055301a856227a962cb7d171e4aee2788607265d4ad618684b30c9e2f5425a889907da219a82ac89909a64152955d0d907f147f620c830aa21b228c6cb8d4d23c50c2e144830aa1a351a4590506d8b56347a720c28927ea0b326cbcb4f19c22c7241dcb8f145a1b646b58cd68efb3cdc836940d0019125e9a19340861b0c340ce877d1076125c324864b26ee523c61f8df307de30ec163805b27be1c343bb8e40892f20ec201877d061a06746cb81070ea21a1476891050c9e3cdc1f683ef092e230c458887d10fe22fc4608867288a4cac61d81e10cfe0e2486886a100160be417d8c05175e4b945d393e3113e28cc477910d28f61ebc5d1510d96062c7c8f18b51072a1232868c75125ca12fc57d8ba7174a2e8c4358c0521a22db45c98bbb17a613c488650d1a7c6227c51689e31ad64b2c5248a870f5e4e2224bc19d10761df4768864f07da04f41868d97092e511426e804b117a10fa24bc19d061a20ec3be8ed10c9e0fb46cb849718760fbc34284bf0ea243448fe9201a69e4b1c6fa8bd927c64aac986889ea3fb1a143a8870d0e361da46f281e725ca0874878d2c7257543463be819d1b2e0c3441d8ed10c9e04f49ee804b119a10fa720cde5256920ee3be819d020e226441d9377291e0cec8fe483b892e0cec1fc879b83ca219a24bced1092d1df6186819d020e1df441d8c310c92192c90e9487187e050c1638e410f3622ba720c55d27ba14f40ce89d90de64c04900483b8efa0c340ce8107279a20ec2138425009a22c443e88c10aba4cb241dc107033a4f34720877d1076041c0ce93cd092e3ddc083819d279a0c34386876920da4e744ed4e418efa0c340ce87731eee193c1f788390f4d1df60ce81071c66) (ReplayFast.packedGroup 6 0x4c378924ca963005c28e52238a6e43728d4c33d244646a400454afa35e14dc3d454ad827a19428d7c32f235e0132315c89f191a18aaa55c145067a488c64b840129531a9414b80088fbb1bcc19d87dca94f0cf491147fd8ffa13dc39654a388de11b494c53dda3ee48729bdc06100c6124a72cc0091cb14b4e00188989f97222c7e54a218de228828a3c2250ffe44ea884c02d00561cc26becc27243934c629b856e820f1d4425f8d7d020d1b2e15d91468c5719942ef8899011a442224dc04b0d95049e0938bd6877f02ac2ef424d849a0efa093cbd5258a4c4ca4f862b024e1b943e1872517822f3c59d87ed0936080c1068b690536309c29b8f2725a601344698b5302e605a46db85df0c9628b45be86850d2a27145c793dd20d9126e59d87c30dca2ba469888c909360b745828a1d10da1ea45be85370cca4b4a698cb3b179e1f0c5a994a31b6e11241268a3326f62c1224dc42d077f08446138f26849b0b1c3e186e50412000c29b829a824f2f54a2e8bc90c562ceca4f8bcf17820efc1b893e3262a4c4c3a88b53089236dc5168a2b145e28cc6b5897d141223bc1268d05043a049c582832d0f06083c9d28dd3187231ec37388aa824f2a945448a570ea20c7499184051eba0f6c16c81cb04fe08bc5b483551e8213bc09343bfa93e4f8c315931517aa4b14989875117822f3c59d849b17922c8419184570db22fcc5b49331145a28ac51789711ad625f44fc8a09049a1cbc71b8f4109d613bc1168d31077e1eb464887890cd6147ca52d31917550efe1078bcf154a2a2452b862d0e4a21948f5806f11ba26ac29487890f66049c1ee8403077e528a698cb3b154a295c5828c0f28ba2d4a607c323264634c40c28077181d528e44c865f11a5325634d864a8c572f543158c910cd604f4a4f87c30e161d446f28c9528bb23245d54c9591a63254a2e54a193fa28baa4fcbd5293b23145d5549b8dca14fca438be30ca205ac7fc4fcd841e1b947e68724a93303640185497865a1c941b586e70dd23b8aa4ac7190f8a4352a49c0ad06dd524636d872ca90327448fb8f72a8ab02cca4053dd8c0a181c9ee8b7c9ba309ec6e8539d971e3eb43038acb16fa4c2e32d9432a58b1c5c08350d188364342939cbd117862c8c5aa87ed238d495e451889f23c61fb47c043b587220e241da9454a1a30cd492b4fb7a1a22f5a4e8d1f70c9520ee2a1910490734c2c618477596d613c45c846bb87e614e4328462b833a2f5431586e50e4a522435d94870eea309c7938427009a14dc882945a8eeb1b941638e65273a3c9a35dc6e50eea20e450e87a48c572f5c3158bd526261d449f186bb17822f3c5e491eb16d22eac32f8c310d0a1a5441d8d4c8d7718ac9f18bd5033a1d443928bc117921b647db8203041a2da461392ad1132109c02686bb13a230c492f86850d2a4b127dbc62b0f053346237846d00151aeea3485330d763eda315cbd729221c3c37486e710ca2f5446288c70eea1d448f5814519a2261c82d8ca50cca22ac05184410c56461c9984cd19792221c5a98ae917824c4c5828eb51d5e2c846688685242a0874939844108de11b499886a1001133460a28c3119a2309c99884411fc952465eb8bd5033a1c94a4488c70eea1d445e08bc915d22d4c5828eb51d5e37945904eaf844e3abc18d8c17204d523e6368ba5211e2e9a885c33d221552264c38211184d521e29f84bd0f46164ca1d548585ea2082a40d1f70bbd51a63258649027a14cc0265465979636345e85223828a30c47f283fb0ca247dc9de81770abe1a0a21cca1d0872084a1e0c3c12445434e19a90d29c934bb472453bd8cba4ef2a2bd1790c05510629e88030f45499e22f9266a7bb196c2ec53d98c0e3a829d9c46d00114eae2ec85df016218a29ccc2111ee933466f286e70dd2334477fd2531dfd4e367f291f6a6b31fdc6e652fb8a7200328c8c04b23214b469d493aa9dff0c343014e819b260ffc177829c99a345e4668803494eb19440a2828d051200d427e814088730b1c1fe430d8dce1ba4018424d978229245e4419d820e4f641868569271a4ae20a0c00d02861942083d3dd061a15a427193d9087222c418684390cbe4f741268141033a12c49ec866b096619448c786030ad229d446187770022051c02b82d100260164613871b0e1a041c25f943b05460b34201800325662beca228dc71d020c641c983bd26b20b749d98b2d1fd22ad221cd3d9049a050425993dd033a0c342b4843911764e6221cc30d0ad206749ee871b049a050425993d914ea1ddc00980110e1a1d44328816b231e051c026868300b2015ca1d824b0546233c16882cd080610e4632936f26f9316e62d8efa88572b745c48b8b1626089c968424da7ba06741868569049a4f6445d934511624e62185cbc110f22c82126c42b0e361c349ee819d061a15a408384bf06161ddc77f801f268a00442588de50ca205ac0a1804d27a21b14126865f118606ec43e887f10ce4dac87a831915f62e945d48b852792509c9ac92faa84f221c5d353c99dfa519297dcb7315be2e9c97d8b16849b05ac026868323424a5412646c5a1b20cbca07424da58e19fc009824d002202ec9b686c50b2e003414482f905860fe418c94408d8b007c35f86c502362dfca13938917210c2e215871b0e1a4f740ce830d0ad22f54613866b0cbe)) (q (ReplayFast.packedGroup 6 0x1642704663a9fe2b32232c56d0fc5096eaa3825b251a4b14988954710fe096c8fb928d258a551c1088ed72606198c9ef9561287e51543bb84652aca1d449ff88bd01563504373952d0e4a141c3d68e910a3e50f45e592a10db22a443f389fb085735acaa7842aa87b4a8459c8b8d178e2b9c5b392b7163e2d4436c950aa7bf5594946825b258a5154aa393df0ea211943bb943ca87f1ba435853ff84224a1c8eb8724a7bf4b147fc9486a51b096caa395652ade0f1c9ef93112aca096c232956f2a8e0f1c9ef93ff25f24c0ca1f94552ae6198c8fb887d17ba009ca4b8d412a5a141ca4d8865097a147c5e88bcb27464a345485501873a476aa4dd49710ce4fdc25d94d90ca2094402b81469a83014402a80531a81525e198806710ce0784a6c53df9eee4f7c0ce864909a61f8c2eb91d6a7ff551cab083c728aa525c9ff943f877e0ccc055943f23ed525e510952d0a0d126e9f187e71799119612d954707620cb423292c50eee1c2c24d91f7262321f42ec470b8e1e1c2ca4b4465aa8e096cab284650fb648de0ce9233975a45ae32d861b0bb1119619683b114f6557453993df13b20efc05591f704164d6a12dd5472aca55b4962877722d62cf45e88b7f16d6096cab98bcb17224e8c36c88770b56181c27889f3126617b405f8465117a5432232c3b1065a22f487382092196119486a425b8eee2bac5b592c50ea222f43728b55060a55d45918879044e38141cd897311d6095c12d81e9006e1c9456695011ff145aeaa3956d0eee1d44a4d8bd926de5594aa3956d0eee55e41d8832d1e2e556c8b5821121ce039c5d68f17065a0ec44678615262248cc91b8368aaf3526caa3956d0eee55943a892b317a22dfc5c88b6b17b22f2c9d18bad0b56181c27886d913e624cc2f680bf298e233ca8654c798ca326410e844126f23032a4dd5472ada1ddc96295652aea4b94a4d948716fe2e445b58aeb17b22c8c7fc85ab09e2089c81e94c7159a5406a808baca9371b94aa9949b2706219c30c92890a16180aabbc33122d554061e48621015a06d494854878dca1c94a43821104120a6c29e95011b72014aa80c8212a0155d63728dd2aadb55ccab6555b8762556aab9d5472ae321f4aa9556faaca1dfaab6d2e72a8e2eb45bf8b9111762ee4ab28bd11552296c3a8862d17b21fb45b5954d8b5621dc2668607279e4d444f687b90f6e5532ab5c5370cba1922a7dc00929f555a60f4808d26b5559e30c9552aacb551cab1c8cb175928e605883c90c3e28e2ab0c6112aa5531e68a80cb073e531c4e55145899a32b418c891113be26d462f91450b9532b6266836906ce02340f48cacaabf07540195553aaa617f2aaec3b114f60cb49c2886721ce1bc4455555b9e2e4562aa6c9b72a9a3542aacc01101d5555e7fa85ed043a270c1c4831913914fce9f98b2aaa9b55342e555558c2a32c4aa9c5fb22f21602aa8cb930fee2e2aaa7c9711ad6553aa86cb3d16d62bac5aa950d1645553e66b947eaa9b0584022554b872e2c12aa3d54717a9160632485810ca155261cf8376aa8f504409355458f6223d2aa1c82f13ee280a6d7c0cf012a36baaa0d2cf1dbe2e3aa9fc7d9040e1c92a9ecc2711260844392553b96862bcc6bc8ab6aa73163c2a155359132324438c9534aa6f2ef45a78b1d1c0a2b929c0cc9111321c9416384369bb337649c080490a8554d60b3836caa672e2c8068ac6aa63083c9d2552f9c362262a96c059002214e40a38650aa573c9c3259529858e05a402655278a6e1922a92c4432019548e2728a20aa434b4ca8fc5370f45547657e86d115fd546e61388972a33082ca0f55178b26163c25e8054aa2b1b043244ddf810a377c328855f0c95544e15d8c06aa2321943878366aa031b94a804a918db22a42a87c53d143d540e0ca819f024153f696694fd163d4cce9999502a9ff2dfc5c88d5b160d0c2e5e0830b29fd5436278950b9c0a305c8e0550988ea529c02855078abe1942a82cb2b289a311c58855038c964b7c2ef52ed8dca4bb4a80c7a521361c92a20ce57288153fe7028b20a9fb0c8c4e454fb8016003402e54f7a9ee2d829c6c643271953e60088542a9ef2ec45ba906d170d4b8e5bb8b6f279e2d626a0d2e3001a3502a7ac4730fba014a3bec6f10a7e1df26f1c1451bc6442aa79c7a510ca1002a2ac04728a953c61e2812304d60dbaa77c0db00610b4e60a8a090fe244ec169882ea9db05fc0d7549fa7f2177a093c127293e1deaa75cf2d251553a66ad8ac0a9cf0a4488554e58f5e221c405921528f628b410e82fb13c6445c13754e385da077412854e19ada284aa6fc27b189d537605f8120a9b7051402a4e8d91163a32a6cc2c7058609baa6bc537240953560578f9aa9a71f2c017830922fa1ea42c788209cb704f472d91aea773082c9dc54d191324cd40568bfa93ab475c8fb4045808a275432c54cf8532079aa66cedb1205470e5e88b5523862cf20b7c16d02de0da2a57c21503b6075ca57483d907a2262a65c33b07fd532617783faa98f25dc1bc54c585120fe2a61c9e1020d2a8e0068aa28b7b27844b185bd1391530600780b6a97f358ca414e35910e38d2a58c8f3296152f661386410c8652ee212829127a221941ff54b996620c7457d5141866e4502a5bc23b1db152d61a385caa967107c105832f06cd45160f49144a49b) (ReplayFast.packedGroup 6 0x4f1a51acb31254a4f0c5b947b595aa194c6f788c12b564c54ad6825b0c5a37d46fe87b51e2e0ef495988850c0a2bec5d78ba916e62d7c53185ab146a2cd459987532771298e5c48cff27722e1a51ac31d1f3e13345d147b59bde230446195ad2b564f04ad58def1182230c5d18ad5184e0a9432995ad04b60eec4428605175e2cc49f18ba9254a37f46fa8b7316922bec18e84051b6e28b451589651a3a2e945498a3514c62b1c55c87530f6940d618e8edf969236dc578cedf17092b566f78c27112619a446088c32b5a56ac12d92e5272256bcada931d21d64f8c81a943105ba55945938af116162b548c9875b1d5d40d681a8b2b10da2bc281ad2e518b638945168a3312e223bc96b950510da40d2a82cb4315ee464ca8255b5841a56ce39087270dce136aad7d2e525920f3c6728baf166255b69f192e51bfa37d46ff93151c4a28b4515892f29fa55b45b95391ab564b946f78893184e230446195ad04b656bcad8820d263a4e4459a8b2715e22c2c56a8b372b5229947575391a5ca4c749f18ba905ba38944248a2d12e235aca9b8ba52b5230349c8886d289956c6ad98720ab5f194cad595ad262a37bc4608df5118637f4ad795b117454f069e092c8ab671c9c3738024aadb16ac5c48b87231a55b2ad8cbaf166256b49f195ab17524b9498a8e25145a28ac6b589f9174a284c272936b0ca2147c8728ba6ab5f37fc97292a316622dcc62d8b850b5627244888a2b136a4bc42e48acf01362c22ad6c8bf1bdd56ae4588deeaaab2ecc5b28d6915c937be6f79555175956a6ad4875d0eb22b9aad4cb670eb62b62ad3c20f283d435e10490d69bdf4d546f755a58aaa0112526c09b073229326f7c25b175a2cf45e18b9116aa21dc6f788bb17b2232c6a08db7145a25c4ad28b2307620cb48918885087a1b0432555a590ee54947028acd15d618846384def97862e4443b8b5516fe2cf45d6825b26da2c1c18e84052ac637bc8918acd1a3a258463688bb23862f626f7cb55167a2c1c202831d26da2dfc2d58bc310ee2a3459188bb08860e546d78bd925e6470c0c38a2d1466259449788ef1bde415c46a559dab3a5692891c6212245569637287bd0e3e1c849a28f4cab4756441ce8ab0ab431f94419559f81460da2acec6e50f7a1c7c3909345041a080c14d559b84123152accd3452b2f503484d87a8ab2b1b9c38f5593aa4a2b029fecb5517b22f446a093fd14255496191839d2a4901a60c98068a1170e94845507783d241daac8c39507322adaac7c75916c13b7e76f8a2cab1b0c8c4e4896f1835562e2d595299eb63a34515443dab0e0da41b5843d2a515626163804cab0f02040b380b6ab070ec4ac1558595da156c5695583865a0da40ba80b70022494c073881d09be3194179805908fd560636884cd1f3d467e5d18baf15be2d245d3919f162d096eaa3825b1f8e199443e85db0c9617640b3819d17f651227e3d54704b622c47e3557f934e14724decb85137a2b02abecb8715f22d1456e8fdb171555ee57e87af160155c61d891589f8f551c12d88c104b6551c7e395712ae555e607390e6aae7230c3b98777256655cc875957916ee2bfc4369564aaf34c745988b5985ba2d64abc8af910da2dbaabcc4f113e211245a44b5996b221b457a557391861dcc3bb92c50ea24f94a43956f97521a8c5d2842ba7c64acc5d386d9085628b49e954878f86521a9f2d2c527c9543620288e89f8f551c12d88c12a8e55c45d1950d1f8e2e943a8956d8c5a2ebc9dcd3b90fda2dccaa6ca4b15422d7caa68b84aacb0b7459a550daa8e096ca86877929353e7e7cf85c4a0132c245b68aed1dfa40229dcc86b10d22bda7e3c25b2a8e1d444608fc72a1a4ee45d2956184a6555a7e3d54704b623047e38ba4aaaf553c1a088c311822e8c9728baf16624b8e3f686d11116389451689e31ad64424971872f10d225ec5af886913c6133462f8b170dfe0ad40e18323204624ba9dcd547078e096c9ef95530cd219ac613861900064ee27e3d54704b622fc3a888c32ae6555c7e388c12a4f126c9598ba3174e2ebc5a48b311b6e28b44f18d6b25c6485e6918b5e9f8f555ca8695732a8e096c460951b17c600fc5d1825b2a8e546c46083c70ea2485c7e38b30a42f1b44460941d065a2db477e8b8110d232b488bd52700053f1e368951b11824acc461832d117e1fb45a48db7145a278c6b592e30e5e21a410e8c651f8e067c23f805b00da556c3d687c9222e485aaadcd3125a5555eaa3825b2a9f22fca4d51218592475c8908366aa1b551c12d950b917e1dfaa7fc3050f5e51ea7eccb81179a21a43d78e291fb23172a4dc8c11751511e5d18baf15be2c5c99b8b48a87b0e6c6b9425b84b62f0a9f2c77707621c2c6e9534da88e4f92919c3052435448604180b6853f1104890425baa8e4804aa392332ac2551c14f877704b655949b69333a61a4d8a919d547053e4b1491992b32a8e0a7c3bb825b2aca4d32789cf1319ad3a3e18c885f1b3a11047479556853f55b4aa3829f1759303e2218c0e853f196c8b5829f2665467643b919c8b8f26e42e353ff899a3f3a9efc64b0c9245e49b5531197c6192443391790de6180c9298030a1d743ac5e9530394b62aa45e88bb916d62e446a0954ca51b0bcc1284d4197a21fb45ec411d8c421b1c08e49fb8ca2287c044814709c3))))) (q (q (q (ReplayFast.packedGroup 6 0x471e43b93ce9aef21e46bb51478eae451a8e0c04b255546f62eb9448a3731bb49dd513190f24c92845c60d211544ae00992828ff71b643fd4cd790ee335a88bc879238143ae00991d2a1c721d48e34c0190e6300277bc2471ded428e30e94d49c6b21c471a506d8c0e41b281ac81529e9126e394849a9c0b21e4702502f86624b02781c2cb243d350e3778d429deb1ba48dc455b90ea156a5fbc32d17ed3b7e1238ef498b70f6462d4e1f890a568a6f7c6e92a7d33de1d58cf69bb3016c8de4ad58bae438a3e7c6e30f9d2a9e1f6941a94f30644a104a639136387a172c32f05c927ee25990a284530b2c553406391b623d45f4822911ad0186030806309291fc63e18f0284531fc4114872e84b71fc416f872e845b2f54016c25b1bde56acad6802d118623041168a63028e29ecaa9888114f24f7c6138897112627ec56a8ba5288e274c105833306cd2b566f795ad293529e6196955d2a364c42531cdef11822cc46f788c1174a56b46f7802d1186096c460822d2aa618645318ba9152637f443887ed16e62d2457d94b9158210146db8c8d1a3927ee3788be30a7e4934433866b13f508b65d295ad1bde00b4ad5822d0c5a096c5498dd9166229e476f8ad5065a557488b94d09dbf230c5d48b310fda0d049598e25145a35ac54187592aae2e8c3688d77162d2a0e3f68b0f16822d84898918d25c529e6ad68def005a230cad5822d175218b412d8a931bb22a0c53c4dd997522e94635cba3231a4ee2549c6e50f861c7cacc872094f329e45d24a8384b637bc016814707620cb4aae951b0c961924ac3853700060da253cd2b3170a1fb454942e1911640d2116d5ab175d051e37287c3049a1c82016c02d2ace00b41168def1182230cad695ab04b6051c1de8baf05c22a0c5d28a7916612a0e19690d71506083c87380d9153f0c346e94a79970a4acc5d48b4927c636dc5168d6b174e2fbc5b087532a4d0b866f788c12b5a56ac57d88c3175e4f8c959822d262a2d2459882e1085711246db89832645051e6f788c1174a29e412d8def2b5656b446188c1005a051c5d783c9045a2a0c10795a908552a0e32493450e461c9c43287d721a929e66f795ad2b56230c4608a79028d1a8e5e286a30eb62bb20a3cdef11822cc4ad695ab1bde230c4608baf27c64acc98a956d18b6389437b8a2d145625944b8897d028e2ddc5a68aff163621b42028187216e361c49d8a82828f56b4ad58def118623045d793e325663894515897d18b608b498a8147168a2be41709322828f37bc46188c12b564accad68baf18b64f8c7128a2d1bfe2dcc98a85ab174e1b64497886d25e900b61168def1182230cad595ad0cfe4c5401681470c9619249ef851f28ae463c04280e9008e05a4186889910ce1eb419b8383070a376415092fb05f20bec5d792a517524f8c5d28a9f114228ac4fc8a91174d2a7e9d3943515221d64aa141479bde230412d814715e22a7c5984af187622bc254fcdef11822e14ad68def118623045318ba92b562dcc0a392b3045a096c54f884905ba0eec578c62511092a7e95985ab262a2bc49788a2b145a2a7c5d24af1a74e11249e98af314562aee4368e8c953f27e44be9315153e21344368b010c961924092851f07ba40bc5484a9f8b564c54a5c892e94c756ac5318dee828f37bc4608b311bde23045c295ab2b5a37bc46093152566230c62d8baf25e228b44b88a9f028e2b0254fc8c1162d051ea928b48805b08b40a3802d0c961924ac393df07620cb49c2935b10ce08044bdc4bb0de900b60a3822d005a0ec4196864b0c92219cac384bb0dea076c1b5402d9bde23040168b308f6b2ed443494fc805b56b4ad593151bde230c6fa92b30f6a4f8c46092a31c4a28b4517897117522a7c5c28ba3005a2e92169c455163500b650487531f1e35ac509802d0ea621a44f1897b138a16ac27b84f5125e0c8c194832b15662c7446c907d0f5e0b4c5f44a9f96de2d0c55d952516211ed65dd8b9317022cfc5678b571dfa2c9443483231fde54920a3c22d1bde230cad68a9f0c9619246c087b5008e463c0a3860300b244aa54fd5ab1bde23044618dfd1bea08b498a95ad25664b245d793e3153e0eec32586491b021ed4023918f028e066c1c5831916624acc5d78edf16e51ed63da889902d210da54fcbaf1bfe2cc45b98af11c491ed62b087de845b37bc46088c32b5a56ac12d8c27112e224c3da822d07922b546728a9f042231ac3904a9f953e2cc256ac3c9112e309ca8d832d110a0d9c1b482050216439a54fcbaf27c64acc6fa93151c4a28b45b98a7917622e2458d88690b560c8c4974a79975e2ea453c87532b1d29e6ab0842a845b1ed46f78893184e19a412d822d042256ca116c7b51bde225c61388c1118656b4ad5825b045a560c5988baf27c64b947128a2d13c625c46b58ba916e629e45d88bbd1a462d8a53ccba3174e348c6838a13043a13942fd8881004e51fc1058274845b225c33586531182230c5318a7916624f8c9518ba9045a2dca53cc3b1065a219c1b48d63016d08b6959931518b638945168a2b12e235ac4fc8a931712291c54f8a7919fe2e2c5a28b13157a2e1c89d8a130f5e4394191839d04560dd406380c3045a39342bd84a917d52a4e7128a2d12e22d24ac98b1694c723045d747b58f6a37bc4498c27118256ac12d95b1041a) (q (ReplayFast.packedGroup 6 0x30846b589c5134a25944dc88770b56292c53e8aa1175e330c56f83a116be13c4303906d19ae41047c687330d22217c11281f12999330e5d78aa1149635ac27a89c512e221dc2d5822d16be13c43038cc320821ccc05f8f05043a411c58b44f590ee13d4a4854358eb22daaa18c7730f692c4656d83a11622513418d9026a8432e8c5d2903516e630846fe8baf0ea618b43f6954ca08f0cd46a4503585c22ea2782c31b089a0e5478246a985fe20ba353c6a7206a460423a86a8a06b40d419e8145208d1aa60a18e3900ae1aa4a84906b8a7e050281ac815052e40d43788bf98a7e1eaa353c6a720d614f44098bf90ca2464423283f50f4d506e8c88464a7e30e2c1c883bb04954fae451889f08821f943ee53d38a7a52b4a20532580ae050c32586510abe39ac8c8868307fe05d48d493250a86004c14e53258a7e0a6402852618c4243d234cd34911822f0c465802d0d0a498434c8b7f264a2e429e0c7771fbd4c969598eeb118f28b44e288c6a4c300b434c8bd89ea323045834e7f91160c8c73f4ee1841e435c5374d138f8609340a392c50e4908b61168baa96b30364186886694df09e413a82e704a11ed63728f50845b4aa45d287b50db21b441168c2114de2eb45d19573028e2e9a537cb072a3a4f0458047b5974a2cc40168685045a2dcc1708c2114fe4acc70487b514de2be45c98b45171a44e47ad87ed043a28b46b5872f0eb22d6a537c02d184229fc70482e125662ea47708b59076244e464c824b001e344c537810b110a23449f2950a96b32d645844ee185c230840168a7f1c122ea4959868507762bec89c8c99043a02fc5d78b4908923d6c4a28a2d1746271473b86051dc11ed6610802d0d0a1ed45d78b49162e2b7c8ef888b064650f2541cad722622c323dac22d05c2308457d8bad0f6a0f1c0168a7f2ae6083c86b825104e242841898367058a21947ef47b5845a00b45b982e118422bec5d692b30d0a1ed4ab0875915062db23dad2b317a6222c92b87b514553df65618b19166b35646b29524922755d4aae409f9226027a170c8bf175908b61708b351efa0b841168b350d32049c59d8b7d171e16ac4368bc1259e1a1493086d10db24c945e4526197ae54a45a94d618772498259acbab05c308b41708b352692233c4608d60a4232eec3e18bcc9ac32f0c342869925662dfc1a086d10db235845ec8eeb145a27144638b909d1b319c8364c6b8da22ee259ac22d05c21a64959868518d62ddc5c48b35178a21b42d58e8d145648447ad8b4c98d70b84635934991822cf2635c2e1118208b417086990d0a0d049b68b7f17224acc2d58bd91d1a270c463d06d16d50b8611682e1174a31ac4618b91184231ac36886d9118e1a14a0e885d10ae2f645e88db516d5231e46383411ac32ee43b98d6098d72cc46108341109221449a482dd0db21b4431688d118d61ddc9e7ca93174d31ae5dd8c6b17694f0e5d78db516bd4d2661086d90da2214442488bf06820b743bc8bb91ac356745e542e1845a0b846b0921191862f0a6b0cb8916ee16ac4368b350d0a2d346b08bc5256654a26b0c8b117850b8611682e1242235844618b3c9ac32dcc45e88c310da1a14a0e831d17b2222c6b084f116d5283e004800d141d0b8617092b310ee4eea170cb3126922dcc61082e0a78355cc54942e190da2ebc5d487ed05c14eee4588b90a7730024006800b0b51283e0058a0e81430e546c3834f03de02829a4d349117e2cf29a4c22d26921a1445c88bf10da2d545c8958b17b14d2645f8b7ea2af0044009833e9f8f21b48ab422d845a4d240168f7c845b4d240168bc11f8e0d04116865f27721b4436c8bb717921fc47938e0b2a554ee69a4822d005a2d4c59d8b8f16fa16ac4368bc1259e23145e788b517ae3a343f69391945636da9c7c8b517ad0d4e43688f511f2235c49f8095069e0d4c1d081faa6a31ee40fb8c5ca69300b45d5532597aa2a4c5db52f191164bc26d7c86d1b5d4b8644d92e0a25f1ebc89751ff8eaa47fa988d3eb0bf50536007814ca1f7222487d4a4d86362932960c00f25811c2e386870aa5070cf494152418cca490297ac6a5269148c623b9230a43f068c90f51d3910e474a94dc7cb2975471e3aa91c6a28f21c48a351b98a0246e2898c75b226149f6378938e9fdb21b47f651bb878a49f224dc82309353c0e1148f0297ef0ce48dd442188422fda782c87706ea0344067929a9d8b0c747624c0f90f2303a049cf0501250f8643083e0990721d464145bd90d616f26e3d2051b8d4bc643d958c9e2721dc7894daf90f636ba974c871298d396e72d804ca21b226c88651a9828a46a2971d2e928954b8695992f09b6b21cc6da512f910e44ba77cc86d1df1470e43891c2a5af226ca3651ff90ee4d4264dd36d19353e363038f8c829b47fc0a652d1866230ea4a8c3a512a106263ab8188a1f721cc87d4cdf90e6337a6f0c8711bc1385e4458e16943742e450d442b911610aa526c86d14994b0619c95788e171b8c3854eaf87423aba811c01b20454aae19692d0a5072194a3848418b1e2102740c32f1d0149be0cc92e0a4834fc47b8523190324902808c5ab2021487e02b926ea42b05d491851d390e248528cdc86923353f564358fd4a0e71d748394fe1865e3f820c3c341030d34764368d1ca33b21a48ce47fd90e61ff26c5c8771b15) (ReplayFast.packedGroup 6 0x37949728867067a0cec18c8c01007e346c78b86850d4251cc0f8866b184e190c6488c3d13d61104174848307a207a44428751178e2c245e28b2515da2db45678951844e25425e3d44f28ad27ae0ae803f1ce630046f2886706760cf478b86850d424a5c0f8c867067a0cec68d8de525ca0c6460086f7219a1eb4648813d0c9e37cc25b8eb70bfe1d4405f8bc7178a2d5c5e98b2515da48440f889ea978f4f8c74793bb256a2efc5818ae71d5e2f1a9ddcb4d15ae2d3c11391d2a56b438c2268a2d145e25c450483751aae0e545684e8f963a2c3458f8e8f15a54a5e739815d10ce0cf419d8d1b1802379478b947325ca0c6401f86690cd6309c6e3864301763ff414483fd252211041c98c0517522ebc5338b1723be2dd2866d2b5113214cc9024f179a3617ec2fe8d95096212dc06f8eb70c9219443358e45037621fc9484e7382ba219c19e8de518021ddc739861901723c5c82093df0d4a06f484a8c91084e433284ac71f1132135490250418cd6309c648902f841a1c8278bc0270eee0cf419d803300a6220491d4e738eee219c19e833b1bca39dc68d83cf0172365435281bd01d617fc258871f1bc7324444a8893219936562fd85fd096e31167e28650807f057401f832f14f6276c4338a731cb62764a5581452892325c35293e10012412414b910b21b2107c29b8c450f4d35c6163821a9a6317ec8bc864899ff0bac13b4cd185963112529c0e119e524d62b584e2807f24d40ae803f14a62eb254ec3351e2e03841de8eb10d4233448734a5399fe219452981451a62325c1ff94a91bc5294e37986f110ca294c68d8033007a273c500805f00ba0154018805300a24254440838d153933fe6f2946c807f057467f803f175934c644b92050a6e441201fc15d126a365437986f1004e00fc6b888811a36051464b806d222634c42ff85fb2216068414b8fb49ae31bcc37888651ae239cc0a28c9700da34c48858de307f6008c01786a5252e09ba698c897240a22546984e739a3600cc0298deb90fa48ea6cacd7110ce0cec656887d1102009c53780230432011c3e593d129a645f429e948504ed35c619a8de5077629cc3798d4b103a0514073846f192e358e659838c9a9700c4019838c99ff2eb430c8cad10ce29cc3798d1b01b605142ff8c9709bd32b619d833d1a3614fc6568bfb11263faa656c77d297a36925c9c6191e2e03846f286a1222617fa49ac93511a11a9e3728d950d4e193a49acdeb0dca1f0c9028935113115e62bc93d096eb35c445049bd8da21d5465646a7827a3fe20aed2a90d4e4eec353815d172125ee10792bc82bb1a9c5c4897b17161b64aa88b9325662d145b7822d02ba0cbc45f842318022e345c38cff0f5e21a44de8b1328ce113495e908f03d2352a4dec7af0846221c36c832f07620d9c0f4870113be27dca488c4f088209ec876497b8d4e05741168b9112f636ec3788e5a92f726f445f86f328951a9e1708c210d4d1b161f7864f12f6219a353c8d120821a9c0ae822d084640bca3686a702ba08b421183b100cd1a9e46890410d4e39cc116815d065e50f46b184230d8a04f4a0786cb21da1104a444adb96862dd45bd8b8116f244bc56d5489a5665222a48cc6d27c6523e6ee8ba6a9132ebc5a4947f97462ea45d3912f15bd39ce3539041287a1bd4116815d08464acc6fa832f257a07a41058c27130e51a43d6868514fe39cca0e8baf21da4f8c22088a7291e28b44ef89c529ee2dcc2d588690bd21c0495b875328e31d7c5b1546d974a511c5d4545b97622ed45dd8ae10eb64bdaa2bd3e3114d1b161978e8107fe012c02386cb0d891a9e17086a6a89305146f194490ca11a9e820822d28ae22c43535457845a0574a1e86f10de6396c468511f8d960854163910a9cb70cbc2118e5b29ce3954019805300a200c488f544b8532003c197842321da40bc1ff813d17f6503c73294aea89314dc86c4c458fc611946224e5b984e261c3e48e5aa87b08b46dd815ca843012402387e0a797011c1088c56a7634364026813d1d014106116815d18022eb2747c30528f527ae89889eb1aad37ae37287c50a6e5034a1d8d95279637ac328814528b5332e3bb83c723c930ce19790d921b60da410880ad009930061978423116226f46008c23112619a43358c272912503c86d8145221621fc652828927621c9a611c423130e32443eb87d9027a46bc6528fe1052630cc2404c01937a108c19783b127ca435c1b39489192204f47f049bd8dca1f0ca4489b18e4a06743904935984e0a449e88e650af319141fe415d970a2e94a10822d02ba2eb40f8c7e5117e22c42bc8bd327c61b943e181f08af322c43f286f70fce1fb424d92110dca07c63d187a5268a0a4414c8c1282bb2d240f88a2d140e263c5b9942115f6308c5d68c01045a30146658a7d154221dc450844f120226c449a8be9139a113458b8441149618b445f8ba920822b7c1d0875b1aae0c1441985530af213c4303815d137a103c20888da937b21dc24a8e8f137a53a442f89b518c229c2747c86d10ee16ac07a83bd035e3a3c04e8ef882bb1964208815ca0830cd41dd838b20824a3e06c830d1bc941061dd8cc304760cd41c591411bca42244ed830d251e3e367f2829c9e0b0cd44ed4cc3866a0e220f8cb4903e22bea112c85f204d07c681a81f10eb22d7a0f8cb7310da))) (q (q (ReplayFast.packedGroup 6 0x2a845a48ba31f962ea458b8b5f15f639ec22486d1128a370c5168a2b1bc213ac4b8897d181d041e468810702ba00f401686a50d420e0c2fa93c7172631921c1c107007a4f1c1d883830efe22121c1c3b127ca2212083c3bb020e057401e802d0d4a1a8434285f70c3217d40138ae30ea21ddc1c18c7b172732cc64c4ae3944208ec8bf838e94433b6491d45f7877600f4083931502ba00b43528685172639dc442823b1bea2ebc3a893e3174a21c44058a2d1ad61cb427285ff01ce03841c1951b065a4cf443382010dea4c7c25d864e8707009c5d78ba510e237f45d18ba929ca2e9a083c03d02ba17dc083955d175e37f49529340820f057401e802d0d4a1a841dd81070bea52dc1c6838f10ca0cdc19c847f05de0bdc5fc8052820f0eec0ae803d0bee00b43428b93110a08ec0838a7b065a31ec53980e71a95041e6fe8ba3175e2ea45d28fcb10e21d443f686d1113e28b44f18d6b020e1cb42728a210bfe4fec1c193108bef00b435095750dca1f0c549886728764b1419b86410e4a304c1638f26807b00f4468449bab522efc571876516c506e632891970c9500fe5e58b0716aa2f447ed8aea807b00fc01e94bf03722ebc24d946d174a21c42fb868512a2378e5168d9593c6257224dc03f007a0574a5f81b9175e4f8c5d288710c3219fc24d8de3174636545a44deb8882423a6f1c33516f62b6c9e6844108464e14ac383fa9b2b21a45d48adf16be2e9c2668fdc92bb2e8c5d38b73242e2ea22fbc15d0c3252fc9ef86690cd6309c4ae9205016e13942fb495d962e25745a48ba5231a2e9c5e3c44d135925769f18bb116962ed458c8b61089a1d644ae45f78c32009c9b5860301d6015c0cf83fd218e4704011802f04a242ba24dcde507762a742fb849b0d421a942fa8ed9208d17de2fb91130972411c11b805489370eec54e8de50c32009c30180e91f6a074425d8055046e37aa0e8c6490b2e19a418b41b9807e00f40ae81d10372126c34286a501d617fc27292e5175e25445168d6b27c637d45d18ba5231a1cb24f5c72d1749126e2fe8d951f8a03ac328864b00b2465a0dcc1d1007a00fc33f815d13d62f1c0dc849a8d8b4f345bd449b978a2d5c5dd8bd315da2f3424d87531fb63f6458481e92ae107965d891d3176506e69f1815d172611b435086851bca0cd46fa877f222622142ff826d07024a945d38887113e28ac4fc8dc7113210940dc82f903ca1b126e3c7ad112a46925e3cde50bf612e468d81e50bfa0cd43bf8d31110a225c1bf83f893d705746f2803f077622143a88a9d172627ac5d74b938d421a9400592f4953b0cd4236918493d717ec27284b91a3645042208ba7174a26b69bc8a4892bb2ec45d98871149235b46ee41d196e600f40ae81d1153a51b2294c7af1c51120e1ca839b15a108d65778b1d161a2c7c7ed8ad283e337745de41d1807e00f46fa83d902ba18b41e78ce50ea22e4c9728baf27c62d240f8832f0846019c99a8867257a346c72180ad03d2082c25280bf184e4ec479089870a8e1a143d6895113d628b45158a2f13c625c44fc8a09174e221c3c58b17089a07445da8bbf10d231720e8c82f105a0c0c2b98529135a25747f182a703a20dea0f8c03f007a05741e78ce5175e2d245c992e50cfe07c411a80130972390c2fd80bf0d0a25445168971162e11346e3426d984e190c44b828907fd08d64328baf16924b9433f86f503b6079424186850d421a944a8800b222628b42ff8971017e2f1c11a8c270c86225c44993d51fc908d65a4864f1c8a04f40dd812304da08d42208b171b8f300457d4bc78d0a254451689711bea147c32389eb08022f1c6968441180134b6abd8b0298030e546964bc796322c743d78b1e890717ec2fe8d3109be037c44b805b09020fe20f8d3e302ba0f3c6728b931bea219c19d8d1b03e21a14352947312a228ac4fc84830f5a386c44989eb174e02ec801851f110e1e2c091864f04f609b413283f305f1120e1e790cd0cd6309c32180bb037630f4184848304d6048a4f5d3e312a228ac4fc8ba7110e1e220f8c33b1a3617ec2fe8d31096e13f406f8fb50cd2309c6e388930ca20c241f98e40807b00f40f88b72807b00f437486e710ca300401f815d0c32274c4f586690cd6309c01292051922442c43e82bb0e4d27ae0a28c31220a1a842fa85430116012405e42e5841a1c9a0f8c03d0dd21b9c4328c01007e057468d814503e21a1435086a500120b944f592e5178e0f444428751175e513c4a84bc78dce1ba468d80db230d27ae0a28a9d01ce11b404583fb02e602f2172c15d007e00f437386e91a3605140f886a10d4a0024342886518021ddc73b839307760f3c4f59105214a0b924f5cc27112e0a2488542e5a5ca051488288991be6109c39380bd03d2022c05f8baf12a228b41728b1706362bea172c9eb05c92546a2b89511f0127ae4b2897123ba54ea4a8d4571c6a522a172caef163a2c6c5598e35191a35e20f8c5fb0bfa377c2c58650807b2dcc0ae8867067a0cec18c8de5180200fc73981f10c3202e44f586a5037a00f4a398de30d0a4b94866887d184e190c3908c3d03d211041728b09178a2c945768b6d159e56a44a842e5978e56a45d2403d867a0cec4c482e521a6005401e89cf1402017c3ad8eae93d74f7c334887d1d6e465426d865109624daa0f8ce7302ba) (ReplayFast.packedGroup 6 0x4f494a887f0176047c7a1d0991e862d3c53291a49e873d0c5d750998d8a2d2453291a51c4230145d48b8515f6001656f8005174515e63349205184e19ac5fd82910af135f643386490c96466c9414c3f90ce35f461f8d138f9622624e9c3bb1cd90576016815d0dd60c246d3866918610c2637786ed13a50576016877115c64a3c329866b184e219c19d833d1a2636949528141252e08f418483cf004e057484c52a5984e12dc3228747187a207a94bc02d0ee2050411e830904e207a484ccba917462dcca0e8b8516be2e9c2d5875f099a42626d2cbfb1b494a3e3b88c311e421924325919b896e050c87cc74b223a1d1a790c7710a0a00e46894ae3805a1b8c3b48f211bca4ac4433833d200649743a5874715c643ac11e858f0a7e207a790c8d1005a1da43718f21243a49ac02d86e3233643e4324526b8b1e162c3a350f98cd248146f290f8a43b1d242c9874aa3371b8c89590411862192c324813d0a7a46548bf5095a506219a790c02d0ed23c8484a802d0ed21b8c3348c271bca219c8b484db267643aa84ac6e31862192c09e8c910e421c7c84a933b2abe1d2a790c02d0ed21b8c89590411862344ca3487d92129344e28280330e9500b679088bb00591a9e53a8fb50d4d29d61dd8a9c93bb012c32e921c805b3c844678f2111963c8402f8695005a23049358b7f234213944ee92f9261a2f6499c919a93bb3c8402f8695005a46848bc8651028a185469893bd14ea23049358b7f09ca16bc4ee89d925ca344c60387ab0f5a1f948cdcb6b1786466c5dc526ba5621a5446091a10c2a17f469891790cc24ef45e38651028a4dc418684b11bca45a4972877719d5498636c878aa48b1d6c6ab4ceba58e2f0c5ec8bd116aa2bac5918bcb19d635b4898521797b22ee45e88b5515d644bc5e54de197862f645e88b5516462c1c6f08aeb1a82120c18d89730eb6089c60a872f10ae2dd27a9ce4122160cec029466397222dfc52d8bd915522d545918b07159a3d4c69e86090822103c4b789b70cc6569464d51e38636267a7a9cb55089a3d4a01fc03f177147866628052a3bb4ef42a191dc998b0cf4662405f9e42232c02f51dd87de193a8d2d3f51765465e1978d9307f204f40a286cb281d39668048bba95331a6c8c04a0f97222dfc5dc8b6b160e2bac8cb8acc80d701ac72c94fb248a4ee45078a99232f16ac845518585920862878d3bd28d13d4e5c88b7f160e2934566469980263ada02fcf2100be233c34c4dcb9ff21e9202fcf21119e017a24bc3cd036e498202fcf21092e1adc02f4bc78dca0a447fc87a8892f125c31690f111823c825bcc85b110e2de4aaa8b008d4f0cd41dd904719660e2a24bcf211182017c3428bc7092e1a9c6e544979e42017c4608f05258e1a149598f5309364cb424b4f5387761ae473b4bc79e42230402f86211ea642bc00f8bc70c420ef435e928f02413d4e79088c10d4f276c2d786a7067a3d4a8bfd1690e3e158402650d3809615846094fc786363f1a02fcf21119e017a5e3cb9117862f645e88b6b16aa2f2c5e38b229ccb4ef490e405f9e422304316805f21e1277619a8a730b5e27640a294a70ca214f49f0405f80be110479088c11cca518a4c4d3e31141017e7908e651182529c958912700be1b9c4338319065e2f649b692c725664f8c8698f8123c6522c36c8b9116fe2dac2d587591e2516a63ac89ac80bf26242d4801500be284450089cf13ba2f1e2788759178d449e95883351bca1b9c186926a9ccb3c8446086e5224e19849de8ff927a20a4473292b10a7a191429f94f3294e014c41051279e422f8c61886e52832192c90e92b113b60fdc3e39126a2d31c8c164871ea1e34b9c8788b7e99d74f8c67550f197862ee48c693031785434e9f1946089132e445e18b6b159a2bac2448b22a18f41ac0a194a71c720142835c05700b241aa857c3cf1ced3c866108f20a14b0e645ba50239ad635da801c0350062180a7eccb0716460c6c5838b23159a3cf61cc8d789e434aa401e4f17a61a43c26b1c0e1077a358c7584e0596622d2458b8e0515bd3a3e59e8b5515d638145914a3597862ee43688a349cf71de41c14e73865e219c2d78035028a512435291e10012022c1b08e41a9920ffa6f0cbc3160e2d5457591691645344e25d84b915c531ee2728efe988b036c2ff4b9381d23ed2571d36b0ca128d63aa8c5e8b5f0cec79e415d83d209ca01ec2e10079041e2fd85fd22f2311201ec10702ba51b40ae810725ca00f42d78bd9263a2f4c5c986a28b5f00f4083815d005a1a1497285af145a28d46b58c7b11a24b14972849b15c531ee24d92e511a2051c9af4b938dca344a571d48726bd25161ba855b285117de5988b7316922b0457d84051a3916bea058e7b280e229a1c1c3cf19c905764688107007a00b4342815d07064b945988ba516e6292c5508b4917462ea45d78b1715822d7c4458e7b08921b448c68869073a0c8c6f08a2d128a16bc73f4383804e4b941c185f7157f1ddc1e38ee08bef2cc45b98b49175e2c5c5608afb157e1124436950c8b5f16bc4b8903887071ddc549415d807a00b4083868502ba18641e78ce51cee1d4412992e507060d045d7875116622e945b98a7d16922e8c5d48b1716be39ec22486d110d225142668a2d1cfe08ac4f187050dfe1ee48114383a5ca2ebc5988ba51496)) (q (ReplayFast.packedGroup 6 0x2dec9668289976a2b24573908b16cd047628191a081770014467802d0176001414488c1023a1da43ed819d03a2425208ec005118200b405d8dbb00b60164316921d24d6192432881451c8a28f408e86c59bca092208ec23f01e6047220cd3891aa10a2629e880f2a1e4ef432440bb800a232c05d415d85221f043d240bba2ce0014460815d005a02ec3b487db0ee236ec1228217258628f436290f1009647f420c9365028643441444a3da4ba4682362c005118200b40ae868301750a2612292c30ee21da46dd821711821f6c328864b096e4ef4362828927aa0ff2341c7690ee2219c19a925a82832f643418b228177057400288c1005a0bd46dd824524ba00d463e84b1096e19849de81410ca202ec02b8e57187e45a4467800511821f6c016874905d64ef41448dbb0c5a28f41fc82cd066a085c94a811d823a198e5ec8b2316aa1134331411d879e047251ec057147930fe14480571b760b9c11e8eb70fb6085c1668a3d954e219a4eecee917751a0e8d28b5482bb00b4a3b815c8acb14143a3415d805a15943b4800511822774732815d0d0630c4a738009045240a2341cc3f148214fc51e4565800a230401689dd1cca057472b94a71c2200cc3e3853f001a204451e415da0d6520c0284005805a057445f80050dde1bac5f6814518620914328919100b614bc3414245828a369c6184005805a05743b680050aca314c7348059243a091446684809cd300b40ae876d0aca0cec45f90c7000932060248e688d772d2458b90b715f51596016815d0eda1594403926b0e8e194427f94da8acb057445f8005005a1db472b8463033e11bc0a18565258e11046dd900326fe194418c833d00a212dc3a38c810fca38845bf86bb17b24db44508b91174628b42d5931b125d1aee3b688370e3d159645f802d0eda4f4c0168e5708c615920aec02d02ba016c35d86ed0dde1bac02a8145186219442af8e8723221a0e341829d02ee442a743c15d0d7600b437786ed00aa0514328858b0b1e147c3718c310abe194c37588650d9e016c02c80050882309c902910b0576230c24092531cb21dc439c887f239a0e3406c8baf1d0e21cc7768b8c9d0f50746ea8e891d0e3c34774809b156e2b24563912f155d3a1e8d48dfd283a465c5d18ba70b8a2b8c26687af16cd3966220874d070e0df411f808b06ce2214744808d0c0a33e472c8dd59bfa3a248d485c91baa26ec4398e87185a2e3457c8add11ca2e2a8d4d2cd0b563bb6776957c9bab33e46fe8e890b9226ec6168b5f232e3c347748c5f099a07d4a0a8dd50f5e2b9a8cbc9b518da523a628c53d18a1459e19d8c3b005931464078c508d77459c35d4e899d122b6a8b1c28d07fd1aee002815d2906219c35d80549b4f541c6d350c79cae118c801cdbb264905760ae8bac8acb050c2b24e57a1f232cc62587488acb00b46dd864b0ca239ac2af853f0d0600cc0ba833d1c8246a20aec02d02ba001401694770ac9373e17b881e95c7221c5714da5a8be08d2678c7e9110e1ebc3698ae38f1252846ee4565a90615944338de507e6192c328866b15c64b0c25b86c505ee0bcc3a74ae387e2230c6d2917d00a241222b2c03310ce31f41f9866b0ca2369425b82f4800b00b4002876d117e529c571929719e251dc466856495c7001445f94a7005a1db45f68ae3100e1d1c27f916700a92fb637686ef13b12b8e466802d0eda1594009833b18a6002c0a1840103ba458a2b2c8bf294e00b43b68bed006631f457184b702821944404813d0e921a0c173856d0aca210a019c033006a1d2a63ec6490c96050c87c84b700692fb6a538e111002395c520813d18f92b8e45f9191005a1db43a587471012447414e81431b7639ac1fe41d189fe2fb2002d2a9005a2b8c00292a503a2529ca0d9189252e373c72f90029b9f00b400281d1294e4a5c5719189254a506c6e79003a2ce4644961925d097a157c34190ad28fa0a726e7d4a7218e40a4322c00d0016400a0e8c02d000a4a945718669240a191428186031b9e4a5c0e846458cd219143758da7252d191661386690af237944338da706764a0c8cb925d261e191417a52a59862192c8cb92978dda1bbc801519790ce379419d925d26d500160168005232e219437686ef00aa0514a538c311fca309a947ce1f1af9496e5ec8b2316aa38848d2c44d242d465e0028ae3232e2eb40e8c02d234a016c02c866909c6219c19d833d2506545c27f92fb03a1469672f85792835465e002919700b6016497d8648a32f001401691972129466e5c08b6d16122bb4567908b17752de642b8b78a32f30c44078be30fba0152708d4a7218e40a4006800b006a384217ac74b0e8e0bd440f4005800a234284cc771047a1d2a7a1c7dd1022002a708d25b1c2130fe4089180800b00b4002815d8dd605743348da7061105760168c310611001661f8579005a219c941833b063219ac3348da715c6057490291970176379400f84e3000a191425b81410ca2015c94a81bb10fa046c7a14645984e15e425e8645187a1b1640f859e800b30fc2bc802d184e219c9418ae302ba4e8418c8de51c4219a49029197254a050484c87490fca1b146028ba9170a2bec0028ba6a1330a24173889305993c1e7838baea0132eec36990089afb11345ba4c3f987e0574571801f186200b46f288670c9635f418c832f10fa) (ReplayFast.packedGroup 6 0x162662a8eb70426012c26d4581847e0eec65a8e2a892f49ac25b90f8861f1dc411f83bb025200cc3a58c4b096e0e3c1368580861300b4668819c85e3381c51b426d8d72221211ac8110f5500560028015184101ae0b781ba802b22ec002c02d000a01ac37686ef0dd600540a181a30769005600a88cd046a09b400a88bf005a1db403586eb0dde1bb4432800505e21a845f6800908da49b2178c6b514fe29dc2c885890b2a051441c874d0cc6464411f830f208a08a4421426d802a233411a8015117e00b43b6806b0dd61bbc3768865000a2fb40a2805d00b6202453f8e4104da0bc43a68cb3092d0bc62fc85f301160d84442426d990239ac41d42359196005611a92a9002908d64678015805a01ac002826d0e720054184823505e21a849d98bf685e300b4035826d002a0c2411a800514fe20e40358865005a1bac3718309028a1bbc0028a7f0cc6110432987710e724734367887f071a03646298e89283a30746ea4235805a09b403586e3002a0c240a287710dd61bbc43286cf000a017453f8e41080608d4178842317590bc634186c516ae464c5844235805a01ac37187370ee21bac00286850282108c178844110fa17fc05f8baf1e0e2e8c5a48235114e28b457d857992e23002178c02d00d61b8c1848cc504f605144328fe50ee21bac36782f1220a147c5d78ba31e0e2d2411a8ba7089a221c6ee94a10f210bc66138e6a80bb12043314015805a01ac13687390ee21d4437186eb0dda219400286850d2a1a5c02e8015028a00241788e40802b1bbc3768a11139e21cc00a42f1828a00248e688c108da32046628fe523b90176016826d0ee2001434a8e21005a01ac37186eb1182050200ac6e30dde1bb47e191d5002a273c02e94ff140109b6016806b0dc61bac37786ed10ca1b3c00286850af20bc43a08591006a47e435a81450bf217cc720808b110a100c046836102e623441368393017a44146b183cf0a3e1b14321827b198a11043238bd316ae2c245e68aed17761ebc7eb46478d8a37f45bc910d145a1cfc786864713b91cfe5bc910d145a2e9c51589f91bfa1e245d186471a591b1642a868317022c245b68aed1ad22eea321cf070c85191e4f18965069e51ac5d34643975e2de48868a2b13f21e445d342f18af200b403586e30dd61bbc37688650d9e0014178805b0d42165402a874d028a20e43318653090208fc88f88d1112e39622bcc02d00d61bac37786ed000a1a5434b850505e30bc46598dcf0e990bc617891f90e9a014c24bc2ed19890bc6a1582f123c10ed602b8051067a198a035c06b119a02ea035c00500d602ec461864280d702ec1da88c3000a00b403584970ed230fc2bc8c51001515e6016800501760ed4461806b092e1da461f918111861da461f87710d8a51e224bc24521f21ad428085f3275d01ae0168dbb11861a5434b85790ee21da461f801f1db23ed40359267092d15e634b8e5721f23d0c34b8b6714790ed605d88c3005a51dc5d6802d0af21dc43b48dbb042e1f6c05d80050d2a1a5c9b2846123fa0ed4961850528fa33121dad3bd017600b4002869726ca1a546dd85790ed21f6c0ce8771003e0044323873f096e0ed419a8a0e98a73bf48cd43b5817600b4002869726ca118434a8dbb0af21da43b8801f076a283a323c46128fa12f432385331ab915e60169477005a00141228e5726ca0df466280bb119e2dea05dc005005a02ec3b688bf048a15e4009833b18a6002c34d814303460abc71c8dbb1cd6320469f4a9996aa11345914579805a001405d8579117e190e34d8bac8af31db41228e570af200cc004837d198915e63b682450022232c5bd42458b2216543a340bb805a51dc0168245290602ec00286851b76379432180570d361a940a181a300a238842bc881f195a167c3a887710ed2139425b941d1e6e194c3349205204a09ec54c8b8120122f322bcc579195132b61228de5000a02ec32186a51c421a6c016948300a2015c342881f05ea1d2427284b704923cdc8208669240a409413d8baf1533509ca0e910d174628b451589c513f22a645d387e9189d31f65e98bbb0ebe2db254ccb8d259a17a2321c02d10ce520c0028a990c86230435a887d1959190e016800529062a64961936511821ad492e91b928fa190c61e83fd184e31f49024643805a520c3218647219a12f4668c56b257131f6299864e953323045bd4245805a51dc122468390ea2c746d28b18848b2eb401682450ed202ec0028683153230fe8148811052e1eac323853f19a23d4a341c0050d2a00b43418245848a23425bdc6b524ba43e2331cf8d080109160168dbb0176001431686950d3643e472b8a3d16ce0df41228cc5224e00d42588eb70cc618848574b6790220a5c3d58cc50a7e00d251ec69b264e00240194245848a3794002869524b5091601680050d3602ec9b28a750489276617582e70e910df617682f10e9109160028dbb0d2a18b435c8885079e198a05dc005005a016ca3c85910b2a1d1c3b888671bca452a002c00511960014467802d01761bac00288c10dde1bb41be824513b10df600288c1005a02ec37586e30dde1bb402c805b023a01540a294a71862194422084810b1e162c1be877114790df63a6837d0d82221205dc005119602ea3e0c7c1160528f65c88bd910e6485a05dd1670175283e24b8a0e8f83)))) (q (q (ReplayFast.packedGroup 6 0x2e5460c8d9b175d4ae65af860d15814ad637089c8a55f1bac3b88580a54b40ec11f92210ee2043c91d514590d2451294bd5690b954a566ab8a271c492b6e5c093f315b5141626d85050baa3fea941d26b0a8549b60d0924ca4cf15a433e525390ca12f2926cbbd0d6930365e78bc1181a2f22920c5ad0b562e0a912c42924f601328fac0b3008e48948fa85daa44b4894059804917b2000c4408368a44b02cc023922509ae177c8fad1cf175d436e05983c90c3e47d40915059807a1b8c3b48cfd2a7a08244338db91bae489487584b703a2192479b8b7a801317f406f80089fc72ebc4608bd89f6b0cbc1b490db01660b24026491d8dc61da490e891c98471b943e18a931846164c39d882122f25032611c6e50f461e9425b9179268a1dac39292891439002e0ef8865243a1d2440887931e6e002a52ac5fb0bfe1aac356808700623ed440a8a5492831b947fc87250422082414d855f0099237e2ea81671e5a2fecaad48298cde2cc23c6d513249906065de86a10be60bd20bfc18102fe0dd2181c3030a4351745ea430386062f3c5e09003177a3edc929869526610c0e5e78bd506061b8c3948685177a4da44a08521262a1e3452b8a89154a2df45e48bd716423edc5a98b3b0fd24fa41918a2d145628bc5198971138a27e450488ef11a61a5434b869b171e4a642d59059059e308c5ba8375019e034446f884910da2c147f18ae9060a056c68491b3105215cc3c44fe398e64cec7f148df86461fa45ba8ee71cfe1b8447088df129224e4118830502b6286a3c6cbbd262a1b8c4a087290d0a4da452b8a89154a2df45e48bd716423edc5a98b3b0fd24fa41918a2d145e28cc4b889c5141223bc46986950d2e1a6c5c792990b56306c1678c23204e0dd4068878d10da2c1492085e9273a2da2920caa5151213947f18ae9060a056c419857523653f8e371876b21f11e362d58971064639fc77386e10f19308e5a98b210dc64c841cd8b0515d21dac639933b21f11e363f48f29204e0dd406788e111ae252411883051aae056caa2452186061b8c4a08685177a4da41ec88d30d6e1a5434b869b1846295c5448aa516fa2f245eb8b211f6e2d4c5c79299160a353444387e90b560b3c4369321063628b45158a33125e2dd4773896512e227e447786e120ae3b6c6009043019e238446c88dd12b62fa447c8fe30f6214843c64941977a199446986b924be490426c928b198a04f46d34303979e342c5db926724a61a549a18685177a4da452b8a8916fa2f245eb8b211f6e2d4c5c786d30f5e3534443925b225e16aca3d8a2d145641744e484c70606278c4a04e8597023a145dd5267979e494c34a8685177a4da492f84bf17ae2c846859267108e44345168971171e2edc426886b16a62c1460d930b1595499e5eb936917922edc92dc6d30f5e4abc6a65253977a234a8fec9e31a4547ce5bf87510ed24b9c97c8e6b17724ffc5b551e9873a2b2a8f0c2110e4147763b58fdea3ab05f40a98e12a3730c7468e4a1b835e124a4a0ca1b064a25028d9c3050446384c2494ce9939233a41b951a98dc64a228d2c00d0c85466e9d4940ea32f12dc2825193926617b28c8c97d2645459e0a181b8a2931b8c3b38746a24f4644232924c9c0b38145d24645962e40241ba4009801219127decc151aed15fe47c88f511ba15fc0678fbca23f1bbc51b511d85760a72885c20f078a0d9a794c3030f6620ba64fcf8f193e20bc416854f1fe1223e202831d111e11141408f291eb9381e1968e06a1e308fc93b4e0781ba381a684cd0910650c063d98301105d15fe48088d7019e15fa866c08d20b5431e3778239243942fe5be909d96d213345db4bf196e62fc45d150958dc646ca804cb31162e110c5a450079652348c59950038eb22da2203d37b1fe2236c203848c9f87101c46d491d8dc6401a014c0291239191e37587710c8d3e363e187f1198a1c927b9c30515d53d4e6548b3091cb2e9c5d18afb11ca2b7a7a1cba516e62d7c8368b849e1b2d6c6918b869a8b2dcc6a28b849db33b643284eed845247a2635cbc318d61cb2774c08321213b662c584b703713a2610490ca8f1f1b8c433478d8f1a1e3a743d2d3000647a2735cbcb0da62ee2734ce0b1131399637686ef00a539661088ed69c8b3dcc3254e11970a471c5d14e07875e0e2a5fec1731b4d2ef65fe88b5187d2ece5de8b8b16ca471c5d94dfd803e0462628cc51160d375637482070e41369e648804d11320b1c3904c4987de312444c4d81878a4792547cd81213a54bc547478d90ae1e326aec6e324d637cc38f942122fd34fe5b48bcf0ebe2eda67fc6ed0dde0142668cbd115d6355c5aa4cc58e2e0672656c8b517a932a658b8e031691314659e932316a930fe41d8bd498430cec8484c1d8dc6135c9588867067a00ca5f6c23d0e992f761978f75083e0aec1ff4b79896e29aa5b3c6ed10cd2abe19b8c3a94ef08fc91d4a3d97a228869a78b5515d62ee459e8b07060a07d4202831d243528468448390941f0e845574a018c3e42ba4eec1bb02da47ca4eac01100260cfc53949cf9442447467f4877814a1772421c61f21e602c41e489d50c3e0f245ee819d110920ee45d8c2090733ddc3d38f7721fe1eaa3a0c3c729651cfe87f819c8d8b135c75b468389e221dc113839f0196452488b4647902242fa321c50521f1) (q (ReplayFast.packedGroup 6 0x22cc66383b1065a16040068c8f212a140425884ff048e189400f871f234a06cc3e8400d9196201c41b800c9167201c45984b1178922ce371876d229233344594bc591961db44038c73178a22ca5b8d24116e1285646588b9117e201c371876d279623343e784d7009a50c438f8a4f016651548fa92c7106e181430888810c3e177c73c8c8f045213947da8369065a38845458a2d138a2e142f485ef0b662962459c6e320424522404c3c900d637f2403c76d0dc636e4019416f8d3e18542fe400d90021b8c3b6871f116620244038fdf279612c426a800d0e96007c0268249198e0ec4196816f1b9233d450a80e9034632626e4c0dd1b9106ce06e81b31b9302b408c4da38baa4e5267acda30c49333641b8fde978b1b8c3b684b10e3e1f345d642e191960b825a6c77918e12b0e7d785a500b20b5a0f8c31b080a07c255acfe523060fea2bccce1089a15e451649eb81d601760d085fa806b2eb4015c611117e22c446188c1005622141c18c7107260eec01a805d13d619dc3328897169a219437586ed0dde44042ee808d1156500c62c85030d0a1acc1578dff175e4c545638a2d12ca2f145588ac3156e2ad465ec86b1d752f165988afb265a2d225a6c61110ce2d3412286b3034217fc28084dd0bba020c9314b4d8c22486462c8501010e13749314b27931631b44c7897110ea2a2c761894493d7017401583831162184444283bb118200d40138c71118622fc8648dfb1eee3ce44f58a0b0962140c26e8049009600848a780830d66015c1898ccd04e52c2e6ff8ac7145a25c458b8875204e0dcc22b8b26958f44346cb8875163e2c3458587e91a19282e2ff85fb03424c424f5c25f105213748808a0a905301240258021001e086202ec02b070622c430888850776230401a802718e2230c45f88290dc6136426b89eb1bf6017462c85ff0b222b1c1068203009a02a468d4ac789ae1b8c3f887211da232443ec8f3901521e3c3598d1b244e015c18949eb9c1e224c817405d91560b5c10190c70472015c3f8881f24ed00d6308802b110a0eec63883831182230c45888bf006a20a426b8faf00ba37ec072d31f05ad01767e280bf1c1e225c449820d1baa1c843f88d1b10ca03944f58e4100b927ae9729315175e4f8c1c28060905300ac8648e0f11260b920f8cee51a5100d601583830c2231c444283bb0069036e9028c2107f501867129407114100d6308930f264a3eba015c8c1118622c445f86110eee21fc3b8802b237600d40708ec119ea3ebc2c88a4f1ee23ff43598d8f08fa09941c740358ea2230446188b10c2200d470790c91bf63ebc05780a5017e01342b584d31a36036c0308bae81b716bc7344061a5ca37d403093e312e625c460a8a2d12a21a1490c84e50e5a3e040f84061a5ca025a01ac8b125ca2304461861100c217fc2fd80bf01b6037c3428035175e25441c2ca2d12e2025e57d8b49162e11346004035808e2fec01a819d1ee100d60238bfb1c5a1acc2c6929b0069018602588b10ea22304461861109ca45e47ce887721923dc44498097070a01845d74385a3324f4425c8d1a80c34b946fa93e300c20e14443888917310e164508b49089a2c5a0f2c33b22c5025e0258f9d2192224c308917909ca22c497287511182230c5d7803527c6025c00984df0b22316405f81e51bea0e120f2cb27169e07945a64385870a28b44b88d6b0e5a3e0457f8c0116350e166db8828812f372468d403593aa466468d402b8ee221fc3bb87511182230c45888bf0c2200ac864930f1ee2383c44b88930e82082c9fb941f10ca4b9401a8c590bfe1a1454084e522f21e8c6fa9315175e4f8c04b40358056432470787710c224c3c43f889727ee0c64432820b283e009ca4b8741149e1ddc3a888c1118622c445f80bf0a16015c0d08251243209bc27294d31bea00d45678ac5156a2b1c0f2cc5b135900d6972803527c620a40308e24812f32f4030ca2d1ad627aa01acbd316ae2f145e68efb2a022c92015c77110fe1ddc7d7932500560cb401a8e0f112e4fda01ac6111162230c3bb887f0ee23ebc07380e9006a17ec19688c11bf602cc030800327ee0132030c32d0ad6134c0ce89871a961acc8a0805b1c1100d67ce84b10b4a00d433b856b00b645044c3847e80571dc47d78777264a039c01592191f3a012433b80211bf500ae30887771eee3ce43b88faf264a03a425f887f0ea2230446188b1117e1a1454086b300b615c41c285db0cee383c44984dd22020a944338be7094a379418c9315175e4de40158ab1158a2b0c5649365158d00ae9f18df503ca00ac5d2934110e24c045168a2f146635ac50488ef16622d7c57d801910e20e8c202842b011e025c0308b9517522e9c0968f4100c54de65a78b4d16962d44579936590e221ac92d5341974a21c49808a2d12ca2cc457d932d874610145d191cb90d60d3a0f2c1e523962e921c2c0e7004e0084024804709ba44041898013043209bc1c28866a397474c9d391ca9e733c943328f389f5f18447d78c58a64b1844988931f80b2068498dc5a524314c4616b80eb0bb6004433b84dca61f1774931807f00224c2e62c94230bfd21de30f8876a2671edc899449d9b1e127475853038422013297dcb351649308619e8c20a5eb07a41a54c5d89d613bc5f542ad98ba20bc89f82ad04aa45da6cdcba9174a) (ReplayFast.packedGroup 6 0x30cc007832f0846329404091c121252dc673c832f16e2381c1d883691fa608746a54e07962a4a8c5ca8ac1162e38ec8384b7190e60044007832f015636141b49093078e0ec402582c905762f745b8813f0902016c2a087a728fd352e439832f25462c545ca8ac117522e8c5d29071145a253c4e285eb1ab202fc58b83b124860d9c56f81e9060a1d841d38256986722fc135832f084630cc4c38d4b1c0e394c1b480b72b0e386c1ff879710cd40b635793669f6b39e458a92a325ca2b0458b8e3b1b35394e7038d4b002a30cc4c388bf1162230c1978423078e0ec47da940f0092011c7298866973722243f68b9a9f6b0cbc21182c90d96085487683ff16e2229c00981db0336012470d84810f56016c2a04e079c0e30cc4c387d90f86108c6a5826b2b0e3a0400986e92aee082443f8c549c0f0cbc619898720b61c4c4334d4b9866261c2118d4b19221f5c0598fb520b6220438e85e09a97381c61989871a9640b44c388bf0fa21f7c8b2c56b0bb11f463e88bfaa18b02cc5fd502d917e230c017826b065e108c440887d06ce3ed401381d70d961f2414e82ed04ed352e7038c33130e22fc45888c3118209ac197842321da0ffc220819b205a0da47da8fff0f9215842b5864921923dc43428a7f0d6a21f4240942b0b22019c4338d4b1fa629ac367821d25662ebc9f19457145a35ac5d28ba3212f4634397502d865e0ffc4408ea78bb2176c2b5881a9c0f30cc4c3832f0846012c02382bf0fb23ed445388811ee244044334c339162230c460826b065e108c4498d45212e30cc707874105220aec14683671ffa381c1d8887f0e4e219c376919f174930ce8cd81d70576381c7538c330dce219a753ce07016e01341b490930ad221fcaca4d458cca0012619c04702ea424a135c32f08460f241b480a306ce431400a80ad114e075c70382bb009a230446188b104d622946198e791c42390c02b829d17f614d437887a30fca351444f884f111206ca6a2c32f08460f241b480ad218a005405188a706ce075c15d88c3116209ac7218057053a2fec70386f1009a261c2b48059117e14d43d188211d4e21f438f8653118230cc0468d449d4f40ec64386ca9c870cbc0a48e410902364a703c05500a601445514c33865e0f241b480a3015a431400a86191866015402886b326e130ce19788671c861bc406f81491d01229e197842322c9229646085b191622eba135c8b111822ebc197842307920da40568367218a0054051902d057601340eb8d4b118222c4461826b1cf23a9c61986cb14ea0a743788bfb29a214d43d187e50b62364c220884f914e213c45245b18b62381c0a4502d865e108c87683ff08de0522619c32f08460f241b480a3015a431400a8367186625ec10482111922352c4c386e709aa157c38f876914c6439c06e81491b264114220902d0f453a9e1e48423218a005446088c3065e0d9c1b480a304d622c473c80ad145a27147538c33041232446a586e709aa1c7c3b48f429d4f28b44f188c10792108c86288c3065e0d9c1b4826b117e02b40468d450ca6261c5fd895c9a8b2e8c5b98869170a28b44dc8ea71a8909ae66e806b04d6007a8c8c8c311822d228b2d20921d92c7658e8d2316311c6638c94929de73f0c55f4ed5a2ca3bcc76a426599ba01ac8ae8265003d3e264468f889e9f1f0c3728f4ea0471dac371874a9f730b141894e3f99221f643e184271c7d25a63e4951e85730ae4139490997f6226247fcaa325311a2649985ea888f089c4508b75145a217c81140c9912204b40d584470d1203248c88908811f0c742d9812f018a023c7dc88ff12d13a9643990750d0e3a928cac5b311121a1c6da518183ea360a268c54b09a12a8e8c08aa2a01f1a1c80751819182460236fc047052245f22dac5b50dbe27228c1c8850ef223428b1cfaf0bb9041e2c88106a29f17742b48dfaa293187478c5095865a47927b7c8b31ede2e7a80ec5f9034243e2605c3a1060a07d443a844d19c20c6c6b98a2d2436087c4f18965125e103c2088f8506a21b54605405d865a0cc4285925d00b93b9630883c921b602c4772811f0246230c80e406b87920cb46c78eb1032a01aa817c771065a490c92a8580a0431b8c6478ef5a3a21d2a729c86521b23dd440d83ff1c821e5c72940339556140411f876b0dc648748788bf700660cdc6678ef517253ff62b4836d2752175c33e4fc3877639da7b3c4d70bbe08a43924aad977a2ab279ccdfb0bba3bf626c86809a3736e4a1f8dbb1a36135c4a08f189df733148b54ee58c3e436c421905121e615a43404ec38c363e6a6cbc0470d012906451889f1516365c22087e5065e1bac3ee8a731b72290275dc4091f8538b65a48b1715825494598456596f233fc935856499ff1bbc67f8e6500aa47e2712c43d0c95382651b807f05e137f6910864b0c9e17d42c6926c9b934654995805126ee4d5a67aca2d12e2156a06ac07701a933365b98bf12572171262dcb850b562dca62bc6871ec52f165de8efc97072dac5668aeb16462dfc5c88bb9116600dc68a87631ece146a5b8c3ff07f2066c8244b1596e249045b74a599df6316ca034a1594b22e0a459cb6b099a2ee2403c4cd181106ce58a844d168d003600682090eda435c3718c570662004c44093a903661f4605985da83671b8c62a400d8dc61db440388cb142a))) (q (q (ReplayFast.packedGroup 6 0x29d45cd86fb097e2fc43bb843b24761c7c5d2821d0dca1d6494f4b9b8d9e379237dc3bb17522d244368f9f0df62e8c3bb843b24762e9410e87ed0eb21cba37dc31f06422ea45508a4b14fa1bdc3af8c5f12ba0d149578ba50fda284c12d88a109d63492268cbaf17522d241e7861919ca2d7c73b903b0ea22e8c5f88ba510e21fb436884a9145a22842268ebf162d12a643684a883932dcc00a8b950b5a19ec4588baf183221b46ad88bf0ca607241e7861919ca2d7c73b903b0ea22e8c5f88ba510e21b446cd8a2d0953278c4dc892f18be0d1c2e641c996e600545ca85ad0cf622c45d788bf175230649ce8b49149629f443686531582026c5cd8b17063621d42bc8ce12742030c5168a2b136a258449789af0b92173479e81c90c6e183425486fb09a12e6e5b98ac1013600545ca85ad0cf622c45d78c1910da225c45f8653066a4ae42e489b518da265431c812507f611045cd884f27662e92745d04507f5356e00a867b116222fc9ce826b0ca62c549528baf15f62dcc73c83d9172a2e147458ac110e60cd46ad89b518da366c85393b3a55e3c1a952c0150cf609ac9528afaa7530ffc1fc819b09014a9600a8b150cf622c445f939d27520cd453a941d254a4ecc00a867b117e2ea2952c3cf25494ece73c8ba5170a2e5460c93c2a7631fb485353a996e6005433d88b1162a22fc9ce865307b23a2e4368e211cf229f45258b951692306458b8ba9170a2ebc2bc831b072a403c9d0844d21f6338406880cf039e25845158edb135e3ea431b8131095a3a2a9d0c31b089a21d46368bff1222228485b86cf0fca1fb410e812917494e7600a88c30cf54dfe30d92350bb63c64954c0a900a13cf618d8f3ca4c701fc9314ecb97c630c40284cfd94e60142186d2c71015042e86b832d26b633f4873810b00fe22ac88a830d09ae1c8a67ec6e319fa1c842b590d4844b4aa49bf8baf1d961da45d2876504a635ac4b88b49273a2c5c8ef839b044a35da9cec25327294dfe3b482530eca208c45e937f162e4e5619683b127131c2c433537f974a094c6b5897106e221e4702916126bd168e14c94ca857348ec02b89ce83ff07fc15c85a2a6f723fc121829510220be270ac6ef048638543a453798dda14049b8c5fb0d3a40762ff901d0bf54d965c78acb0c162da291ad1cf246927ae4f585fea6bb1c8438f821109b201329acc0b30ce2176a02ec6e30f1e36e402e46c38d8622629abc2c90429482612290f880bb01749044f118dd6203472e8f10a6832b2c5be860d16d14cb68fa9354a64b2da430394a5171d118e23183f8a623204447f52c3a3ea4b0a980c74704c21d3a961d35317594a7692e92998e8e545c17a5285aa0632ca92ad25d0e9e37e4659524197ae2e3c7528b9ca45f1d2490e881ea4130cc49ae51f981ce48bc43351f5919240064618baa9bf3068c6fc4b678dd623fc24b900080ab219419883332585014e5b3805180a2015402988fe9c772f5c5658b9d16422cec5c786870b6638ec5424f91826e193a3b7c23f0ede3ec2637c09b0c1a07d41cb831b1af231bc7c851e590d2560264bceb30c0511963438b9e82d7325c29e86a10c9205ac40786eb1cbe287ca208bfb08c93ec63758fb0a3a32af456e8b5b16de422c5c351c197461d8456f51a5821e009a8cfcbb90ec22baa8cdd3f9253a193a8ccc3af1d6146360089262a20f0754124509381623f4e30e8f8a9f6b41c463390749efb0eb4a598e0f130d397678087aa887743c4019823f1556312c0cf838d0a0210ea356c6ad0d5623fa5bdc6491e6e1ae45bd4e5ba3ee527a729cd6f00c10b8e44f82e31145352e2d6868727b130ce34f80ea96e31a1c9ac497b8eca23ac4d38d5f1cba146a23cc47911fd25465c38b4b1efa2cca351c6a317a509ae211832f1866003c008895104d602ac1b490931102012c33ec4dd0bb90abe02d848084d725446a58b710e523514619800f117e22c446188c104d60cbc2118e5b2b0e01fc720867d10ce25ec729848100b20abc88992849ca7108c13588c1116222fc6198d4516e2254472d807f001e561c33e832f0e5225ec2f183b118ca55741b3826118e218145ca8ba316e6340c2d689bd90d226f25cdc871109e2e6c451497b865e1ca45c28fb507623194aae836704c2189463849519a8a30cc00788c1065e394c4a889db0cf925466a28e531fa6230413588b116e21ca49598e7908460cbc4bd8c33117e230c04083690762276c9e48951220b28b44e28f429fa7108c1978e531a8a30cc00788c110ce276c33e808501020da46c2c881230d19f6197842307fe3a04023867c96e32304197886716e21b8c5d24b7196e20cbc61988671a8a003c460826b0846361472d9587014e0ffc33e8e810dd62e9233ec04b057e19f44c34e5b9a8a30cc00788c1065e108c849804b008e19f47434d859a9630cc6a288b111862304197842301563614308802b08fa4e14365848107fe016c042910696e323045b88b849c0f0ec41b44b7196e2381c729cc33065e108c0558d8506d208444408e0f0bb5381e211832f04d630cc5b8800f1c0e0d9c1b482112b0e276c7404e0788460cbc4608c3316e225ec008800f076221fc5d291a920412dc646088b11a8a30cc45f88c304d6108c8c88d4b08822dc45d74d459866004400788b1118600146a28c31220a0efc72d8ed09a97) (ReplayFast.packedGroup 6 0x4643b487510246374c1afcbcb15d62f0c9ef8b2326de44c45ec89f5117a25dc74741238792544430c81190e1e048c38c8ff8824718641e48777003e1da4392959722f2219c2fd835f02461af45d6470faa221c5c38d934506ce0cc49da940d096217fc2fd80df1bda23fa08cd3df04d6046454f87690eee1c3c016801f0792186446188c1116201ac70288091e4e2984933894094c302b453048098dca1f0c411840300064df44048535276a276a404c845108e1e8c3f2880900c12a7e08c93df1046337401388c322aa0ec454f820f283e10cc80c4a9fa326455419683b10232305c9608a9f21cd464e6eb91558232230c60b8cdd004e4f7c411915523261b8c8f093cd2033083c80c519382323374461802704d62a4c4608abf1c09455608c870f182e23041358a93078e381437193cc9e8714049444e05a7be208c422849b13d5305e00986e92b351c3e387887f2aed1c3e43f870e93d7381460b935e8e1f230408c89eb0dce1c3c94388ab10fa461a4f5c1190ed21ddc13593df1046374c4338333118622c443e8baf14b23d0c61189ea9e874f7c4118845108e2624404ca2d12e23812385c9970c6d04667a183b1065a04643bb938882333d0c08c88c115e104664608f4311860ec438590d7023202b40518c9100a21b9c8f0871f09aa013208cc3b1065a54c400f8b59193204640ca88088e173d0c1d887770e16374a7a1c8c322aa2304452889b27be208c423826b14b24b8451689c5005a39e47a15155a3260f24452889b118209ac371876923c2435ca0e93e5204213949f986851cf2309c8aa91a8a7e7212c4228847151617a651689c50bd22e128c9c8a5118209ac9ef92a327e6230c44d8a59104621144238b491c5a2cc48c9897109ca28b49708db70fca323a9f9c8c117094fa6acb926b13f54f96371820f23ba324444a9492a327212c4228ac11c5a2c5c4ba80cb2325170e2e18100a7c331042c153dfa67e4f665e793d3a9362f429e6cdb924ba408299fd3c9267d4f2e198833300a14f2645f949ca78f212442387b304fe1e2a9e1c44119494ee605693b8a777028c9dcc3af06d13ff67fe8898a76712c462a40a78666029c1b651e18fb247829cec6e31d6e40842c484ff26754d5e1d8933ca6a31d946ab532b87921884643530389522df2952d30306cd12a62548b7e9d3f1b943de8e9ea4231ddc0138ee0a0cb1b943d49597143a48140e48f268d631ac46dc8050a09f1bac3b48a930fe21f0c13592050e3e22649a281c91e9940163b883829fdf4db4220844d16460ec4a1c4f8f9092211466b8d6d214d3b563b4917e9ce721144248ae29cc70cf40284e4380261bbc7494d258e2a177a5fec6f70f0e349472186e506821c7c26c8bd91b3619947928bfd1e4d390e3728e430e3e1c8426c84d7041a080c02680510152176c33c8bd89c871bdc3c38d249b371b9438f87212b2e28746adc9fb0b1e1e92692d21117b1201660e8eb68d3348743a58e9326761a62401c803100a23fa690c9071e6d2fb636886d704610abe02c82ae898b236426288da97370cbc1ff45a786463fbc62344818f4a163c3d44461901e398a145c32f051630a4230428b820e0cbc02d82971c820fe423682f71f8a12041b683690b5e219c2d3821526ae1bc4308804b051600542a046ab8f4a1eac2b085408b4f016c19785af10ce17fc10a93570de239cc0258541051512061978e41052e0fe42368fc508e6015c04081672b0e390c3088a7318b21a542d7932a88c30cbc240836706d21b2c1fc83ff0336118447f4481820e0cbc1d886ab0d960a641b688670de20144455808107f6120447f91131bf1120602c85a709011aae1fc83ff2752066c7e288ff0b4f1aac44085fc88c302040b3958702921844350955d0825041e19785a7082e0f0c365836907f2118c1ff845f08c223fc04081672b0e3f140a486110bfe05ac08349cfa3c633824d5d0d906c2176c2b485dc92b311b482746fb860a1d8412b467b8c3e0f24058811e8be7140c12292188a571a8435285f3139e2fb447f44c799320ab602c805b08fd0a9e18287651bd21eb476a407b97ea488200ec6d1098e133c00e8d6b0b5a22244388d070fda284c4979109113e07345158a2f135e27e45048fa90c6e3e3c03d857b11ba25644d5852b0f5e51ec6278d19054d096e0e687530da221a432a8657055a23e480283550e0a45dc1a2825a855b1d4c9a887b905591346190832b15f609ac598425b839a45dc18d834304b608ba254c8c116e5071e81d85ad0ebe133412988690dee233c45d88c116aa47145ec930d1722296c5548a8d159a2f0c3f686d10cf628b44f18d6b125e1bfc3828c6b038e1ee43db84eb0952195c8998d2122ed12a6434892f0632133425484d1160d19ee44f88a10d0a113475f8b2289a321a44f189b90e0a17340f4808d22a1072600a867b04d62bec6ad80150cf622c445f939d0ca62dcc4368b9518322ebc2d681c90d0a1344560809b17361bec51689b9257217225cdc87110ea2e9458b8771077629d40138a768df72dcc32980150cf64e7445f88b11ab62e5460c85ad03921a142688ac1013621b45af860d0df641942e446fb96e6194c00a867b273a22fc4588d5b172a30642d681c90d0a1344560809b16920e8c5d78ba910da224c30680270b9226d44dd8c61274230b458b83350776)) (q (ReplayFast.packedGroup 6 0x22d45eb87e91512295c552884d108a211c54f903f145625f44fc93c712960a0c4cc8d4707b92a7e45a8bd713671124060494b82322f5442688471a8e0f6a494c119087a2f249ef8bd5268622d45eb87e9108a1eb4648871d00fa28ac2e0cdb7018323245a9407d82a20464981843d1792148c292852727be21b45828bd5116a2f5c3f48a8914ae2a94426884b1092211c4d789f9278e1e2c47a82830502235c4cc89010d1a18e42e0807d018203345658b21015a4e6a387c11917aa170c70693df268622d45eb843d17921fa452b8aa51092211442388c916a636dc5158a2f13f228249e3870f0f5a324444a871d0f12054428f892915d20c146ab8d090eca15ce2a48573136524a69818119087a21b458293df1046507c18186488e1f21149ef9303023221b45828bd5268622d45eb843d17921fa44648b531b6e28cc4778a2b12fa28b44a78449198a170c7068a89154a2134425884725a622647ef87210aba100c57481e916d24c9498c83dd07b60c143b28583171e0a042488cdf23a9170e25f930310da04645828bd526861f642e391e10b8606745ce45c7a60621b408c8b0517aa10cc9a182110fb2012c9ef88b517ae10f45e487e9108a219437486e723d62324969836d1156028c5a986530d821adc0468db70bfa28b422985c68b874c0c4368119160a2f5421993430fb2170c44c4683878a2b522e1d30310da04645828bd5268647843ec804b27be22d45eb843d17921fa442288c916a61b0435b84491b6e28b45158971135e27e486085c326060464574865310da2c145ea84332686084402582a51512295c552884b108e136c00884a509624aac2fd8b21171e480c34389990c71170e3a891dd2662136c25885fa887b4c0c08c886d160a2f549a188b517ae21243c387c30dca23245a9843d1e4e197c36086b71c1a19cc5ce82a50422478476b87510b861c3c59d868315d247745e08b6909b6352c25885fb171d1c3e9e886df0b1e27ea341d3df060a4c0c08c8a57154a21a44268845108e11246db8a2b145e25f45048d571066154c3dd89ff11fa102409583dc8b871b943f29345143d10f608c930317aa23245a9886d160a4d0c37288b517ae4f7c4268845108e100c21184351676112421e8acb0b862ba418283a7091a26344c5897d18da0f6c6db827b0fca30922e1d303023221b45828bd508462cec224840326861b943e193df109a2114423820f23ba1a0a21ec11926062f544648b5310da2c149a188b517ae108c59d8449086a100c37287c327be21344228847087a2c842e18ae9041e0f149f286839a562f049a287ed0f5236dc13d94048b87100c4228847060a404c86f898b04f631b461287e51b6d10f608c9343260621b4582843d1bae2f0221ed30310da046458283af065a4d0c5ea842327be22d45eb88c916a62a4c5b48b3b0892000c411872913e21e0c27284f11f9a2e3c26a861727f5046608c930310d24b9c14fc8c11745046608c936d260621b44608afa8247032c1cf8d591aca156a08cc11927be208c09186830e1e1b8c14f83c7041e40ec8ee8c7318aa15ac2588a6b087a4cac9968a6111a2044c40691d70fc110f60138625119e298214fc70f02321a0c5c88123182e2dac9ef8823053e2ef40028929159a170c1d8832d198e55d431286c10d723574467843d0c9924a608c89290e1d0a7e3878119053e24a69958bac853f4c0c08c8b9f16d64f7c57587650e1e1a0c5c886070246305c56685c30762331c085862503d222ec4678bd916aa160c4a58c6d138247ec14f90748b874c0c575803727be1d94303884b108a2c8c81080cb073e13942f689c71396269c49485c30a351c3e08c868317221c3c5b5496d957e2baa387d303005a2e7c5e1860727be46541af4683824604645b593df10463374013868312da1c3c57583c7041e3b8413c90190586507a387d3df17861d6466e825324021c3a4b6c6830232048c66e802727be208c530896d15d5298637183c7041e477413c82c5203125b608c920102321a0c5aa812319ba2b345b593df0eca094c3718c17104621145ec871907622c8c8108bad089a140430a93b518aa07a42c1894b18da40fc4044719910a1854468468382324d52091c11916d61d443b4877702461a0c38788bd02321ddc575876917861d445aa87191296318408c87510ed22f0c3bb8aeb16aa1c644a58bff272a046457593df16463a3c898832f1013276c5e54719959a0e9c01b93df0b06357c0f4821d044e4d5c591470f959a2bac5e193df10462124422884717b235045d688cf16aa1c3c3978d77043a2c8c89c83b122b211040f493e111411c3e9ef882317862eb44678bd9182a28bc387832f23851c3e60a8a2f13ea25545e193df104635045ec8aeb108a211c5aa8583114207a47f7468382322dac0918acd0eee2bac3b48bc3109a21245c88683272a2c8a091d30302321da45e1875116d64f7c411884902462e4430384f10e1e271c60a8cd724023502387d303005a2e7c4228c5706bf48045ec41238eee007c3b481190ea24f7c091835f0d7a2c8c9aa84030eee2bac3b48bc316aa25b48b08b3c8d7b18641e4832d1b1e038424e8ce300d50d7e1e48bc327be2f2c1af832d093a1af403588bb17b10d7e9ef8823108a0d7c20b920119d5048e1e495111b76048a35ec0e125d1048e1e495110eee) (ReplayFast.packedGroup 6 0xe40138a9314c21b0c3018df721ee014212fc25f0eee140c3718dbd0706009c45f82b907761f94015850118aa083c4608dff166217dc58b896118da22c45f98bae84bf00ac37187770a023154107912b00a20e0c460821d047e097c4618e771162219ca4183190d061b744b185f68dbb25bc58b8e1f204e2eba361d27528551a0e30a8b488c7b0cb4199925d02f9171e43e817c8b871bac1778f33232e08d22e0c86b063a24c22d3c4570b4d16fe22185a68afb2e5c2d68b768a2317ec2ff8a0b03420b5c2ee44f39bea13cc4e4425990d625cc60a88eb12de27843688227222e07d412c85111e4515ce59f8acf25f62d5a2a5d1d115f1151622b900c8117022c028403d807a193c325858d0a861bb46fb44f7974e2e545af8a1916e5038e59f831d161100c6071803089e72cbc59b88911731139e1e38368895f1dc45fa42818f5e1d846ab8a0713c61b4c89788450e0207a44438a0513f243947ee854b10ea21545018c6d109e15f462790b912fa3f6c316868d0c6a12bc14083dd080613cc27b8d39152e29a427344f7954a2a2427344f3953629b4273cebb17d112be3d787611aae281c4f186d3225e211438081e91fba21d44398887140a27e4627827b141a23bc18286f7094e12bc2738b3b11822cc2273c32f0846416c1ff808102ce229a257c25317aa2c8c59e8b91175a0cd41d8861506ce100c2468491003e22cc1d381a716fe364456644a78ec21ebc6ab8a071fb62c144f182530f0e1bdc7a888e4887b2bd46918af686230cd41888388882b0d242e5430b8dba27240e68730855744e485a8c6483972cc4224947e82fb3bd43a341278e421c9c3738025113104663928f6d0e4d03061e29492814f0e7c1138b7480fb04645d5930310da04645828bd5268601f459d80c1014e08443898e0d130d029e9ef8823260621b408c8b0517aa4d0c45a843d01821b8c33f91eb0dce1ba403e8b3b11922d4c197842317922f5c426884b108a029c1b68c911156028c04089870d862b2c652865f0ce61b0435b817d173a15142fe903f171e114c51686871b6627145908c57185e528a060c11926062f544368b05268601f459d88c916a60cbc21193df116a2f5c21e8bc90fd2295c55280c1130e197c7068b9d054a0844392836d06ce0e4c3418ae9060a049c5158a3313f223bc860817d091a056c20a417d865e108c1b684411f6e329404092aa824f04645ea807d1676232421e8bc9116a2f5c9ef8845024d030608c8bd5260621b4582934300fa2cec197842327be22d45eb843d17921fa44248845108e1eb43eb87d901821c741b6881b194a2e6c220827b207e52843c540c182322f5403e8b3b119210f45e488b517ae4f7c42280c113fa28bc093d03f1bca3eda060c11917aa4d0c6488151260621b4582807d1676224c3ec87d70f5a23245a9832f08464f7c45a8bd7087a2f243f48a57154a212442288471b8e1e2c220827b207e46bc5cd8a33173a54d440d88ef21821c8c1b4820f07262ba4182848d0556105203ed3df02322f5445a8bd7087a2f243f4884500fa28b42e0407d83964f7c981811910da2c145ea9343116a2f5c21e8bc90fd22114185807d0e3e1c943a88a9f041e08445748e0d207e28ac5178a3312fa27e450488ef278e23245a98d570f62351c9ef83050232295c552884d108e0f742468491074e054c0be88f680fb04645ea88b517ae01f44d99303023221b45829343041e2ba45ea8c9102a21eb49ef811917aa22d45eb843d17921fa452b8aa51092211481f8ae3145628bc4fc8a09278e03046ab83050eca15cc41840c1823203045ea407d82322f549a187ad0616072c9ef930310da2c1445a8bd7087a2f243f488450e461d4454f807d18e62ba481f8a2f1412355c060407d82322f5454f88b51782049c5ce811917aa4d0c64887ad27be22d45eb843d17921fa44248845211e2b8c03e8a2a86174c0c4368119160a2f549a191eb06161f5c64887130006029a185d303023221b45828bd5268622d45eb88c916a611249ef91eb00de1b8c5e086e70dd221946b589c512e2072c1ec843d1792295c5528823108a12bc4d68c0d09ca0c2c32f8e0d173a084421985c706da0d9c2df84a70d82028ca018acb171e38ec7e484f7075a3af4574430ba60604644368b0517aa4d0c45a8bd711922d4c224843d17924f7c3718bc1039612bc4d687e9108a36dc51589f9278e28cc477897d23d621945448a57154a213442392d31132151c20183dd07b60494141828106161c9c0938b9d025a04ac4cc88f509e62402185c403041e0d94574808b060a0c2c06c848d074e2b2a257c7510eb61c9c1078ae883974f7c981811910da2c145ea9343116a2f5c21e8bc90fd22a2452b8aa51046213442288470b86383454f84af0dc647ac38892d311322f04037903f0a8e100c5168a2b16d235ac4be89f90eb227c460683dd07b64f1c27584ef03960b6499744af82322f5454f892902321c3c5ce8bd5097e03049ef930302322f5445a8bd7087a2f243f48a8914ae2a944258849108a211c6db8ae314561ecc3d889af13f21e4414084af0c7e18f4346868b210112be08c843d1792211c42493df17aa22d45eb87e913f21e4414082831512295c552884b025a04ac4cc88f5095e24042738b68925304643878b9d125210f45e485230a4e2f542e18e0d27be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187c013802110fa19940e58899206e4fe42b087df05922204162827919f2432446088c3177a0efc86a80671a72282cab741cb85863dc430f80270cca008481b93f9110221f486491911182230c45f8bbd112a0cf439383e1077e4b4c1ae853310ce01440f08c3b04ea0aac95981cb0d450f8633293f91e5a1cfc70583dd952a53e219ec173058e0d9421b42c3a322008446088c30cca22fc5de91bd25163c946fd81250c3e21f44409089004e0f7426c833d2566129c44a800302d22bec21b8da7058e0b0c6ea886504f2439c1f044a7977a1994945833d2566135c0138125237a226487f8c910e3a219c09d836f21222bec96e81df04ea0f863518b3127c610aa1eec0210cca4a2c45f8f771e6e19245478665004246f47928f770c9223046fd8f37249a16442ca88c3177a0ab42b886852516187c844888110fa049425f91910b7622fc1228a6b0d9e219487f910119fe0e2c44c806f0806382c94381e9174e2ef452c860514320f745568b3f19f615cc5678b2507c20e740658e7512fd0f765638a2b12fa2a8425383dd1672389c58f44a792a22ccc1f08b1887bb28ac4be8a2d13c61ebc3838703109a1d7c1ee8b2888d7230c5a4433d8cca135c26c86e31d26369c43381df02764242010c8c311822d244608ba72a9e23046a28665117e2ef423586110c3e129c81b8e451e5a29fc54a86b523620cf401090b30e7e011c1fe92b105390cf6332800f06791cfe01090b32a5d129e235887d0c22229446086651a8a22fc5de8a19097e4a2c09e81450286283c7bb86490d0a29fc926942b0b221cfc53192d7145a278c253473fa8ee29ac02844a795f6299c5d1446b914a230433288c31a8a22fc5de8a190bb23c9425f928b027a3cb450784a715f61cfc972846b00563ddc324868525ae28b44f18d6b257e299e43587af24b6379ca38446ba5ca516c43587af1b4a11ac2268de71982262239fc3bd1bca1cfc44244a78cca1764945813d141e050c46188c103763c946a28f2d028a22943f48bbd143251dc9bb8dc90d0a1bb482a84b11bca1eb4904875110fe1dc400f8121017e299c56884a715f9299e5338ad30af321d42bc4a678fd20c147ed947b10ea2c6250ccbbd258e4c544608c04941f13646489206941701443768bbd206e4a6425b919a867b2ef40a2833d18622a5453f86b52362198a4ebc2271281093e179824e928321e43f68d7c888f21e43948af315a22c24787844d088d24fe18d844d24351b765668b7f0dba2daa473d1c31785210643a8140902b07a490d48139e16195c60f89208e1f1c3c55b8a0f15611c3e38783a507462b5a387caf3074e2b4236ecb0715d6422c5dc45b1962e2b7c5d388e7175110f6409881511fd0d5e581843d15f90aa601c88bf0dca1f0c0e28769055200b41ab88b110fa23042d886c38f861b948bc8f4f1f561e8a2d8c5fb0bfe068454086b30b1a1e8a1abc2a9038a1b9445f826b116221f461189db1ba617ec2ff833321790aa60e287690f8622fc30889db11620aa4864930f149e09ac4a042a98ed21b9426b8faf010e427c19b81e301d61ea43d28057108107163e1803911821fc40e281fb0c2222144ed835703b23ba46108f251b3507ee37287c30e3e1fc4549934504d63d320e2c6e50f861c7c3f884d709aa12cc549826b20c900e6015877711820e0c01c86c30dce009c0e286dd0f861fc438f84d5096641920e2c02b11822dcc01588c1007200b40e285ad172907160e288bf00561ddc4608383118600e401686c30dce009c36e8ba5174e1b6495c807d17522b045a48b9514ce2d7c57d809b074630643ac85cb097e1c8c38f81e90f5a1c3c4b38c1513fa1e2428f84bd09ca29242d841c5917e00ac3bb88c10706230c01c802d0d861b9c01386dd174a2e9c36c82530dee26d44df89f712d62ea45608b4914962a845ca8a6715f60e8c60c870f03d21c843d68c9124c21e2415481c503f624fc0a8852311f11c3e57d8f3d1af22c5c6f294b88dbb1ddc55f83c721291b0e361821d005622fc01c802d1182178c5d48ba5172a306436e83bb1f8608dc4588d0300a22ebc3ac8339103a21c43f689db0882440c94f46dd8eee230401588bf007200b45ca8c1911862d245d286c3043a0e0c3878b1715f621e418d89b30dba520c458955f175e1fc49f1928e93672c5c57d831b0e2617dc6428f528d8700ac01c802d11861ddc1c188c100fa1b0c4a5870f1bfe2e9459885f716e62e5458b887912c216b444889110db24f3a4a5c383117e0eec013827724760ba47978bf700a124a63bb88f78dd24a02389ce1f2b222bca387c7770706009c55f46c38d861ba4028870f0dbb00ac46088b100724b94367826b005a230c03e8b4915f630145b98b95175e2c5c36e85ad139d1c3e07390468dbb1ddc4608baf00722e9401588bf005a2e5457d86e51e0e230c5a4838315822ea45d3807d16be1a2c34686850b5a026c53e8aa11496178c3ac860d0dba26d450185c90b963d0479486571fe2275c419844f0a1a26b236ec87118c24e846c68c7b162d1b0e015877729064a04028403980561b8c01c94830d8644ac02846c3807222c4135802b0eee23040e486e3070622fc009850114d637943a5909904be1b8c82787c309aa343c869856e84bf1b0c40f80591a2d00e637188c30eee0e0c01588bf04be1d2c64790991556) (q (ReplayFast.packedGroup 6 0xf432f8bbd117e00843838ba280a7230c06c803d184e008401680e30866014c432959f07c1014e01e8c2701c610cc45f8021005a03640338bbd10ce36e402a82f31ed6014c30c925d0bf619049294053917e0084016803d184e038c179843310ce0c64029865f177a001450c8e21024e02140788ada85e71da48f040f1977a03c2093c021007a309c0718433177a001445f802d10ce197c06c8053063228649f2808516e603c65c285ab092e2e9a029c32d1a724eec102805281c700f432f866b184e194c45f8021005a2ef40028a19024e152c07187690dc61f6438f802509620bd4122952c81c72dcc5d3941d01c603c45d1941d16be1b4c03e84cd18b652e47cf40f190e62e12071cb81179a2f4c5e28b6d01c62eec69180f113ca3552093c0d9007a197c45f8021005a1ca45de80051432049c12990050ee20efc0428bbd05e62e9a1dfc6e320810bce5d48e211bfe296481f8a2d13c60d5c179900716550bce52c8e21162e2d2481f8a2d12e242dc515897d12ca278c03e8b73080a14ac6c383db077e24ea093d3c51c4218646439309179a139c5e940d9807a197c5de8021000a01f445f8393079a0f3c1de83c914b237fc9e28897112621fc9848bcd16ae2f4c59f8aed1612139c1828405102a049a03fc3e10e6e311201ec8c100fe00840168bbd000a00f41de8aaf05e6036400f8f4b10ce1dc411f903b00a212bc90e84b716f50bce01e807f004200b45de800501b2219c19684a681b30ef45de886507c203641c5838d23620bcc461847e894f00f4010802d155e01fc1de8bbd000a3d2c2b988c3110a129c324824516f5129e45f84a7015115ce01e8021005a2abc7a5805110ce01fc2a583bd177a001418481d110fa4b54936864b14f249ba2a5c3bd005a230c30c900501c22f941328ce5003e4b5439b8f4a807b01fc010802d177a001401e90050a961da4371878f19ba455c62a81d90b11152e5de8021000a230c45f8ba71752139e4ae8a5913be31b45d78b1710ea40fa01ec8bf00422ef40028a191c42230c52c803d010a139c96682c3145a278c5b985ab171614ae2d58f0c89cf22fc010803d14322ef4002808511862e9c19f849797460efe52c8e2100fa2ea4369899f05850cfe58b8323166102167108bcd167e2f14592832301e100f603f8021005a021446183cf177a00149f286e3092e219c19f80890c9e129c01e40f197a601f463e84e6810b230c5de8e2100fe22fc010802d000a01f41df80850ed21b8c59882dd0792305c643817d1b7246a425b84ff16f502165d18e2115b629645d482c3010a03c451691fd15c90efe5de8e210042001403e88bf14322f345e98b3f15da2f145928b6d0eca0c8c1df84e797763a1494943bf977a0014710931d005a1da43719059182e4d140be86490b224cea161d03f174d01fe45f8021005a152c35190cf078e1dc403f88c3177a001416188c1077e004402a85731b72009c31286830a56192c30180810e86139c13b840305f6296445f8ac11b2a263c246839d162d1a8e01088bf005a0b0c46188c1077e152c5de801100aa15cc351458b8b162eba351cbbd0042001445f85f597522ebc52c930917462b7c078cba7225e2d22042cb4116c22d945878ad910ea44ba03fc021117e00b416188c311820efc2a58bbd002201542b98db9000a286405f808500fe192c34280f10bea433c598911f07262ebc5638a2d13c625c42ad8b73163e2c745874573801e2ef400283b10ae6382404287711bfa31c22b9cbbd193231948d88cbe8a970efc46088c3058622fc010802d177a00145d185730c9e3cdc3248089010a1a8c2a58ef71a921c1e5d48baf00fa2dcc5af84cd28a5152e312854b0d6b0eec81d46a38d0a22fc0108bbd000a2ebc50c858b9bc62b1a2b9c8c311822ef40108005077e0b0c00888bf005a129ca9c85430b1a162c32580850c06152c3b8874d047e15ca2a5d2c918a6214c439854a8ae722fc010802d177a001471092c90ee21d3410e89b2894f158473443bf9182230c1618021005a2ef400286e31e9636e443380890c9e192c01e8ed100923b52161c021005a0b0c1df84a700260f843b4856590ce076462a44a78ed20f840288f370c92482412285011182493224bc769002623da1dfc8bf05860efc70d889902d2193a1f0c6ed0dde01421eec0491c364b4a1dfc2c3004200b45de8005270e014c010802d05862ef4002938718750d761e38bde858722fc5de8021005a0b0c054853300a20d7444c800511860efc70542c386ba22642018bbd117e23044618021005a00143b8876905860f745d192c90e1e34b4428885310aa2dccaaa87af05110f761ae88bf004200b45de83dc85870d7445f8021005a1da43b88751177a230446182c307bb4b4c2998051077f015461d435d917e00840168bbd0f5a158405487510ee21da43ef8e1b0596230443f912111860b0e45f8021177a001403e8ba3259221545b98b5f099a5054155c9e912d617da054c0a916f233fc94141cb8a0229aa054c58f103e54e402b8e65092d008645f8bbd1432199401088c105863dc486490370c3e21f49fc851f039622643d682ab19221f6405980a929021a1453f942b0aca2ebc9f192d7145627e45d391ad17490aae3328021058640dc9fc81cb113215847b8861f117e0aac79683dd0e7d0aae45f82c31ee2) (ReplayFast.packedGroup 6 0x4cca0b2c3b708be434420d81650622128a40ac7c30e7e2f62344cb15173e2c8c5bf9397159a2e444ba80cb0c121a1c34443c187822052429d2e5103b206c6f048158e7e1f0c40a881b95322f6240ac7bd0f86029c39f92e51bc11f6e5a385ad16851d3695c8b728e8739bc2fd45eb811a02fc08f40efa1ee03ba244c48916a90b4e95082d3265217ac68f80cb1571029e053873f91761c1a389c67126fd1c1e3e18bac8d47299455b8ad7073e2c32341cb31162e2d245608b35170919ee10481e68cd736e467e46678d0e2c4c2268b448ca3220436640a78dca36ec3e187bd014e0cb41e088d10c820f1c90886211ced0f063e19354814f1f0c2c591c50f8e1f143de86e519961944a4a86670782374c9728bd9167a2f0c5758acd207a2c8c1918d41014d199e6658651110a181438c8bd117b22e445e18b9f232a2daa328c3c307621902091cbd9167a2c8c5c88aeb02462b32320cbd917863a3c6b788e68c7b3d2c79f80508beb2f64a2c93628be72c5c0e88b848bcf487415c4591903a4504028458b8f86002c5d642fda77a348209dc45905fa38f205cc13b00a102a61019268801716443e393bd1ff21b94005800f002204ec325941926fe1a5434d802d0ed2190a005c7c7277a1b94005805117c614fc993937f005a1da41be82348017002c054833113b5002e3e393bd0f8a1b9440d8ec3005a1da4005886681531f1c9de8ff90c9e192ca0c89070f261a1434a88ff25ba02e401690a301523b0a05cc01304862472054c7c7277a50642c58bbd0f861ef405c916b0c363bec99d8c8f119e179c97992b3015250922f3cbfd1611162e2c880151ff204f43e3858a8b231f0c5ea458ba3ee193c29f857393b6152e19d8e628a572264393840325e9139e0ba8e0f0cca02ac15d88a6895f21941c681e121cd129e07083bd003e4b0403592d4892f1a1c7469070866702bc33385da81e702c41e4861f003e436c6c8867b0326125c17980f314720ccc26c8ff72b120daa24bc67b0792187c6c8819310ee414407943e181624e6a1aec31b0da20e5c3ab9180867f22244e7430fa73a3aa434c42f3879218648798ee505e31b1c6c842eb838a008205dc0bb055717cc9d78501203909de0098501204107461de86191d7e2f9428181d1034609dc4328d6283a320740e842778c322f942818ebf0346358c62583370672495212fce57243a09141c3923e83a349742fc8cce8373068c72b411d8056047201ec02d110a3bec01e41818162402a06cc00500421f6c91b8021000a03645de8a1903720f1c1dd934f160e2c8c972831b007a45ac09484bf03022e420dcc021175a001430d888483034be46fa8bd917962ee45e8933917861d4c92d8cd90bce3f3a094c65b0c361a541c18c711ea90476308888507962342078c4e52431014e3b883bb00a5036606c80050c3600f2071c71315662bbc1d18b0c81b3001401090cf016e2eb4761916b0cb653aa05bc61f010b0f3c81d4005800a0f3c016803d0c4240ea002c0050042558a02ac77107762abc01380539f7634441608218800b0014010805325f22ee47358b7f159a2f449db8b91160e2dac459860901361d7c6044005800a00b401e86150d2a32c408e8dde800b28645de8005005a02dc0718013007a03c402a808507c204a410e8e2100a637fc0108bcb159a2f44591903d160e1fa48524055977a00b405b80e3002600f40788e21000a014c1f080210ee228643f280d9047a2764013808504ee0f2c52c805500c10366016877101b20f845de8005264e207c02c81d11ed6290c32640f1805a0f843b88bbd000a0c3c65c805900ae207a071c01307c21dc492e81cb21321d2c11f825e816f00b41f08771177a014486382390e92207c1758057007a00b402882390ee202dc30a8cb1004e03ac1dd8276816f00b43b883e100a2431c79040a994b201565168971272d014e016877105c2433c02983e101c601540c0862480ab014c02a80f10ca1015601682e10ee22ef405480d9009202dc02a40f1977a00b4029958700aa004c07183e1219e0b843b8802123124a74312405585c201541ae805081c70f1c01690cf0ee20b8435c86c1004e468c028864901b32ef429980a880a70f1c01690cf177a00140108333007a1ae436088cf1c4900f65d68021804200f4613805301c6036421980f104160f1c95e836f066648f2078c021007a038c06c88c300a6197c45f802d177a001450c81b905e203c4155887d0bfa17ec7e28ed885e30ec41968aaf05e2219c39c91cc8373014c010803d01c6036432f81b915e2038c01e8021117e0bca078cbbd1c422b6c5d7833f01e10efe198863c837322fc01081b9007a038c179c65f177a230c00285f483730aac01080e301b2230c029802d177a00141d8832d270a2abc178881d2b0e004415681b88557008401e80e301b2230c029865f117e00b45de800514321a1435286a111fe162c1d88247239a0cb455782f081c700f4334866b184e22fc010802d177a00143b486e30fb21c7c6ea886701c6091417a84b10049038e5de80e3096254b417a40e3a5060144044865081b3230c01e865f004200b45de800501b21dc407183191bfe16041dd823f0dda0f84715922112960ab49368dde824f2ef47f140e3918600f432f8053177a22fc010800517462ea45d38b7316be0aac69140d99186))) (q (q (ReplayFast.packedGroup 6 0x4f4c30a8853234217f42729179017e037c600897312e23054516903f179616bca7786f109fa23fc14b87ab0fca31aa429c8bb25ca4f4c30a868524e6214c51646a78c2a2d8452a869d0d4d214e6b5897116aa2ee49868bc3142613942ff8b2f017e2c8c40d8c008acb042445d810d119e01fc3b88b0727a62b3c9df8bd917722d5452d8aa916d64c345e188e727fa28b451584e509de13ac4b88d6b12fa2cbc6838c0f164501fe08681090efe07449a788bb0bea22ec08681090efe074430a807f17b22c1c5aa8b23275e14042fd85ff0d0a1a5405f91c50af1043608486151176233c4608383224604345ec8b231036505c43a921726f21bac9d7410da69e17d2084d3d30c2a22ec8578b81119e230444291230726214c371937126f2140c5ba8109238a159408686b7239e17f406f94ef11fe081c70a947506322eec583410d918222ec30a88850dc64de408491c526e2140c1c99123119e42bc6fd810d015e029434f923511fe375410382430f5a3854a3a8dbd06322b3c3f28bbb15ea2bcc5688aef161221d43b29294977729645678bd916aa2bac5918a0f1eb915965c08615215e448c42986e326f215942c44b9982e60ff2086c6150bfa043432841098c2a1a54658810d021219447cd93bd004a45a2429c8c1119e214a5c1cd310cb600b25c0c615215e007c46088cf10fe2dec0708b8090a722ec429444795e62bfc5778483088d2e0645d876910a5275e5798aff15a22bbc24189d696f733b42fe48ad85ee22b25bcc8bf17712dde43d90fc96eb343c05a45c18da2133463c85c096e34d3c44d8e7096db1dc465c4b678dd637925b2cd57144f289c3e24b618d3e43ba5abc3af1fed2d1e30883bd07624c3a5a1c19d22d52d064398e4e9217350c07383870dda1d3a234c6a50d4223fa233c3252569108628080aa882f119c23488fe85db105c19784210756117c6518389166e0ff417681dd223a242a59bcb370332003a59bd42f03320042381c60f0aa3140c2fd4205840a0db2262c8f5226607dc38140438086155c2a884c51da652c2599c76b2a8d2cc65678b3a965f185c5f24b2b8d1a11444514b29a05e015221dc3bb08752c9e2c5863d0f1a1c822c0c7710b02448c19b832d004e014a31ec6eb0c792c96390935d04220824389444b889606ac2494b1d87620cb41c48c65033e46da557c32d155e219c37680509633067c0764b139dbe0e42587ca7b00a12c3630f913c9617071434c4af78c7a2f8c29f82451e6e4932578c769152525ee1d380370dc623ac4bd8eab19b52bb62dd807d15d903162dd807d018a0244576c5cb22e20402572c68f194d2b8e3ad887710be35da253c619094d2b6e0f48cda95b34c3c26b8ad381ce3eba556c7ed0eb62ab2567d34916612afe3738050956f565c4d84ab38c3e2212395c87910be1cac1bb4ab18156276a556c3a1063611341138877129625cc42b8fbc95372a6c59e4a9f8d723e2a46fc665206e3dc492f861d0d92237c325451d8b3a147254dc8c116752a669e5836c83e71d7c3dc81f31ddd2a5e8ae8a5504763aca547c4511c3125263fa844f114121665de93148b7b216442e88610b7908c64a48230898b21ac78487010dfe07bc2624a818dda1bbc4554a798e6e444a536cff926b929ae4b28d1c94d33e2c33780af1e32324491a8dd50149299e0d0925094cb02d42c3869d0bf5298e2728e3094ab185c75f47398e72219a2bfc87b0afd294e1cd91b280c7442403140a190d60282521c0e3161528e67e593a0941f0dc459344a783a2129a505d3b71705279650c91f29027026440949cf90ea273a4d9c89b24ad0b4e2f182d2927f0e5449f499f80262d9a186c89b0619237e33288de92b31b645b8495180fa33324a5c87516e9251605593fa84b31d8c12c42818fd20a02494c875128907c61ca81f0923b1b4484b45f7a97217da483c8751cfd23de18d8dae918f21c49d848a7802624a22a2c3230a8921de43c8c10902b21cc843480d866e294a1dac13f076919ee198867a8f8f0cb49dc47c590e6429a02fcbbd00bd1cfe19a895886730cb48cc4149901a359a055c337029101460558050827304e4028413f827e0142073c0e700a1029605280508147028c0284145828a0142044c08900a1020e0418050810f021c0284081810201420a4c33900a101be0378050802300440a4414f8022053a007c00f02911c66007814e81d7003c07540ed801e03b2251cbd109462baa2c1cbd115d62d54251c58316d505968e28bd91a82206c450411d8b161f0c3de811d02ca1cfc9598bc3173e2dfc5c88bd91a821a1c46390a682cb1f0c5d681650eee185408e88bb0f861ef446787191fc60e4c7e1858b238a0e0c05387c50dca128c39181e90e0f2c1c5918b7f10363f6418d89631905128e30a84db002212c48d08c330bfd04760b28777014e162c7fc87c50f7a1b9425183830c224c3c7e184d71f5e1c1c08e86711ff62b0c16b869f24311c1e433901714a9128e0b28a010b161f0c3de870711760f065e88bd917862e7c5b58acd17220ede305919482cb05943de87c30e7e0f0440a87ad0dca126c6f28bc31a82470c5138cd082cb1ef43e187c51ff21cfc1e08311102a029c2c587c7076e126c0b284a317862e7c6a0933316d63e3c5c844a38c22293c38b8884862301f41e087c30e7e029c3de86e51bca) (ReplayFast.packedGroup 6 0x1b9430f8027159e26c4acb85370a7a1e345de88d1110221f4332824d2a56219c6d3889914fe0c6405581d92056011c3d282130fca0ae410e8baf01c62964445894b162d2b2605c92a9251640da304c1450c9e535c51e41b3913e06cc45045f59c421fec5bf8b55159a206c5918b911142032c3048a2d1d4a25c45cf95250be9240e8a387ff089e440a3fdd1c5002a4efa333cac916a22c7ca928b8c8367199c0d943018eb628b45178d6b14121fec1808902986b1b943f887c3143a1c7c6ad87a89867383c2128335052229cc6f283ff0de602042ee4c318dd6374a617c76d1f61309e26b8572984b176c2ec80af17f64152611c3a1184507ee3b481fa91cf02c44734c2390a235a20c1c611243217fc0d08182935702942ed424f865e29cc4d5866b05321f7412781e69843066c00749ab865e1bcc4d5805106d9307e3d287a90b1e1502232c4651721289e513883298330fe4608c46f08da23fa607ce4111fd16c62d88ba4980b0f1c73b4bc58c1a2f125fec97b12e52c265c28b17172a2e8c57d8b0915812db61de8ab285833eec5b6823f077634444328389058241a25fbc6e31fbd2fd639181d51d6d2f7e1e68ab297a7219437786ed00a2447a5e6c54b10cd2c0e5818bac978b026c4034bbba296219a5c1c873151e319c83e4b819956357a5bdc6ed0dde01425a1c9e1136e4a5c3824aff95fe2c0e4588b029653187c4ee80a502352c2643585b307320c6c5bb4b0395fe23047834aff975a22ec9538bca83030f2430f90db03012bd63878af38e1a1772577c61b16862212557caaf27092b1e19a8a73158d2b466a08bc2958f379479f8ecb028a1cfc3278a9511fe46c46ed42778ed209da561cb17175e3c1c5f949178ed2245a184c6eb10ce4f2c1df853f0a020c249294abf90021e9221dc43b165128f651e8e410c96193c2c688fe947b050c61a4985910e1fa487248e78e82084464e85dd06d2135c9e5474186d61d041b74853918e35b46834841913641c43438a5927d64432414c54b0f1d20861968e068e8321947b393ca8cfb383c219867c8e6f02cc21a85df0e3a135c54c470f8dd22afa35ec4d925a519f633c8e0f1922084433e836d10ca4f2c353c4d70e4919f670782110cf232442eb867c8cdb0cbc3368e0f0cca224c1088ffd06da19f63928def157d19b6197898719221f5c0598f751a4a219a320c04b0fae45ca10cc219160917d600a8ace888f01f430d8c8711824d3a10ccf5115f507fe57f8ad111362c0c3ad844682df081c374802701d601642d28769190e1c841e882c5244e08e40ff402f81aa1854034802f0d6e19b43388c5924323e9c7ce85dc805f01a446088cf01aa009c30a88bb21923fec0468f2d043212c426e8049009620a4640915b115632c462c8faf02de471434292490bea1dc435a8647047a038c1399069005e0ff45678dff17b22b1c516896517722c1c65e8b548beb432410c84b11ff6035403484dd0092456c4558faf02de492404188cf0e1e31640b790c9096223049a788bb0c820f4413687370bea18549d74641919e230476f8391088211b451e421981aa01a47fd8f2d219212fc460934f119e185445d91a10bfe104c34e869f0092011c47f82d709ba440400982190c82221480e83bb17b22d545dc8bd115d64ccc7ee873f17951906046934f004e21fc3208a9d047609bc5838acd159e0bec5ec831d16aa101422483a3069e261424646418efe3ccc3f28811007d104e89e915b28050a2e041886684a31cdc7a1418385ae556433e40698c2a4d6406a802700d246842ff869d0d3e1adc92f88ff1ff60b5c1d8832d198e060c3bf824721622a04456874e830708ec91c82e904de082c100804d09a6039a034c8c10c2a233c06a88bb00d2331c638818304a219b4320841321b20a2a209c8bb0c2a331c4608c71119e1592128d0c915863fea0c1c61500d24de49e5825103063fea128c61526f24f2c33684dd0bba060e61d805080d3185406a802710fe01a492f85dd0bb2473c0c18b6104a22abc3bf4251865a4fdca6c823b046e4d1a0c1d16b0cda46fc30a8c59017e473c46088bb238a21fc46780270826016402b8a791e861dfc56684df0e82082c0098acf04a209bc0c188211f7200bc3d3418396464b945ec93e316aa0e74729855a80d303547ce84b10cda158c9e580690d3a29e443340698c2a4d644678c5900d2405206ac61500fe0f2406a90f320a202c436386b70cda4a447ce921881ab01fc30a88c1119e22ec06a90af2656007c0c186410792038464c915d055a4a120c1d32b0c2a42bc46088bb0d7a4b948b08cea81ab01fc66e88c1119e22ec06a81830ee2074422e856597b22104591445d8dd636ea06ac0d5030701fc46083c919ba1dfc5bf802d27a603d40c18b6a838f203454b4183918218542f18bb9038e2e7a06ac8c111762f6403f8cdd11820f244678b5503a21dc400f88c101aa2c8c1cd8aea81ab07443b88acf11824f4c30a88bb1ee629649df80f50bc603545918409151a2aa443a845d12e2263c51684930b9e11640c18e1288bb156c05f8b7a81ab12344c7898d131625c44be8c6d151a2aa459188750646156c713845d01aa2fca03fc8c100fd03562e780d480ff22ec03f8bd8821b185445d91c50d2a2e0a03fc8cf0212043403f877116aa22ec2b286a71646113458392e50ea2)) (q (ReplayFast.packedGroup 6 0x5de0a181770c9619941dacc4b175905de1da854b034606849c681771e6d0ed62a5805922ce068c0a184010f360ed20bbc14307f63f9429b8e3902ee013214ec01300ae47dc14e8f370bbe4094299920502e6106c21f441d90e20e341c5821d0bc9076e20183d908464814212841d0e4e076c44b8895160a2d4c1098b33069a1e4403e862b17d50d3644a8897240a19a438f8c7d09aa05120edcb3b08462c14393820315d20d3439381db1bc91ed60a2864e8f2307a45de8bd70d9e219437286e30dce076c5e48bc12626051444387f70c9e192c28f852f0d0a227c5168a2b12ca27e46c38791164209eca5184008c5731ec20e8b53112a225c90281e9177a2f5c26c87cf206e1c7c3da8bc126261b9c0ed8bc90fee051405288870c962b2c34283a30c550d361298b3b06820d3403e8bb5240a109444a872709b2084c5f581db18f61c7a5dac07d0cca2ed47938c910f9a33b21a6cb2106360d041298b9716760d343938c8d13623e3464887cd1b2932365de8bd710ca1b9437186e70dd22f245e08145110e1fdc11383fb0882252a393c897112a26c437286e30dce1ba4aa3814518fa1c9a1a6cb2106360d041298b97177a4da459d8bd703d232f46cd8403240a109420e8c8d069a084c5a98fb7179e25840ed9223243631ec6368bc905f6343c6a98ddc9b370d0459d8253197a4f5c44c4cbd943a1f5c3ec8895197a084a6cac89319db0c0c6764cbd8676081ca4683fe991b2c8418d834104a62e5c201841d16a63edc9194beb977a01f45ea8bb50cca4ab42139205084a48d426c86b90c3a52025dac07d163e2f525cbcae92a962c825bccbcf17922c1481f8c8d06950d761ae896e96c73f8c73c910513652d6e1b2836104f12d2e65e8b888bcb11042f242d384a6126c72587ed05a52bf646b88f4800f1d740034ae3819611347da4ac596f22ed255ec4cd18be1bfc15a8d7c948f096c68349efa38a11946da42b78fda089c1cd89ef056e438c51689711ad62b8a0d3c0bf1466048447781a70925272e5d88b4b15c22ab457e48a997862e4440d8b9f16d6125c5bf400789e2089c065860b073e34547fa89cb10be001a395cb6317122e5c56280cb0c163a922f2c8a922750b4e113889f145a25c44e28d6b0e5e38dc399885d10be0b4c5238b5b157a0e7c4a590390e56116c0618c5c85a7089c27882d315721794aa44aa1a38a2f0c2328ad10eea37046354a7d95422faa205caa108150c0653e8aa10601010e53e8aa10085131655084c49b2329f45508fc09b1f2a8475d425b94fa2a8412d4d81954244ca62eca7d15423172605caa114fa302a6becaa122ed15fe53e8aa10afd101e53e840694a72a8453e8a52993f29f464f4029954200a21a9ca7d15420d4a050ca7d0141018e55080629acf29f45508ff0808b2a840224693954229f4349499994fa2a844cc4d6594fa406a049ca7d1542024a0f6ca7d154207b2032ca7d00c9358e53e8aa11f0d356e5508ff29a9329f4763440d954210326a2ca7d1e11238653e88e091b329f446c48dd94fa237246bca7d11ad2fa653e8aa117d1241653e8aa1120924065508a7d120123ee53e8aa111f5013e53e8aa1009d238e55088e291fb2a8447e48f9954223e246dcaa111b523d655088f49a632a8475e48d594fa235268cca7d1542346261bcaa1186d34b633292d3218a3c9208fc3cd023d34963ae8cd680bf196c02f4c6383ea318a690cbb916fe39ac45987049a2f066c38c4b19871a2c641c44d11a39e3fea1f1d11b1675055e59b85fe82670f6c1f1815702651c2e385889e98871a7434f88fe97ef0f246438769265600343718d8114c231cc5fb820f27ca0cbc08993450ad6475c67e88d11e221f82546c69d14a920361dc880c9513310c3994a7d951229f44608a8c8b6316c457d45c3855a11fc17b85c2996b0cb411f924b075a490c65a8a8106d134265a48ba915be477c6af429985320a4409f81350a6a0132681c05700b230649d44cff836600540304023804646143d24cfda7661c8a67dc6ad24f133d619a92ae99db04f43254a698c3a29a254cc67d0bbe136426b80031531328e38785de96bb04e40264b0b8162454c105922c95630cd45ae4aa9803e230c0c04aa58c3e3b046c7819713b9042e1d8810b198d1ef63de8ca2828f2a9437587c30e3e1fc4135814727d12a963e187f10dd630d450e87a5180e20445528ab1220d2a963758b0a95432a9455488c11541299e37585010e9e17ec53385fe8e271c7c39084d904060834389804c99cb14fc79b899e99c714fc2a54ccd897e1782665c0e7011532fe37289b0997b1b445c34beb9512295c5f54cb9a552177a205c2b5249e102a0dcc245037132c626b8a7e87970f2c73b4cab873233d45424ca7910a176c1c98e4699471bac55f45818dd61602205c6f908153276196915d20c63ac264ad1f7271a3f947e28c58990b29cc0284c7da6ee3b443274c7b8ece551a63ccf37249a192262bc67d0162177a194c6d706522442334c5370f9219a478f417782ee05cc7c8853f011531160708391048e311447f4c53a1623b3c1c54c4b8cb6050c64a4c458c2e2d82620cdb71882336a5d7c0130de6307a58fc66511311e3616381730099093637289b10f1a09345de886703b2020c79288d094ff02ac433424d8c2209324e8c203041a013405c89d0849b) (ReplayFast.packedGroup 6 0x2e743028629197b3ed49c74bbf8dda1bbc43283af293248845e94a3f8e6e2e3a40fc29f0dde01f43768051147e2f52318c63100f90a7e5ea807d053e207c5c78a3fa2f62eaa40fc867065a2f5439bc07d175618c63379433116a23241388aca853f219c19693cb0a3e2f54036807d01622b2c14f8b8f17560cb403e866f116a2324138429f80fa140492985d50a210a0e03e871f09ae1ac2138cb2117ae147c426884716a63edc60d8971145a338483886850c922e72102c07d1c1e225c102412980fa1d44094829f0e6e2efc3188c910fb21f0c3e68679179e1c441419003178232f438e8b690eca2ba408bc239002601f433c8c7b218e1d24938878f147e207c4ec922704e2009c08b8a5c947f22dc40c8313147e184c67d4cbd853e04a431887cd0e6e324403e86790e221d443918bcf197a0a0a2f3c07d21e21b149384283977a01f40948737053e18c464887c315921f345e78bc90cf22efc5828a570a3e2134422884717ae10fc6928b530bce2cec2028449085636dc0928a2b0c9e25f44fc8b9d07b64f1c29182831331179e39b829f025218c43e68bcf00fa234c5b4876515d21d645e08bbf160a2d4c3a88a6915960e8c01387c317ae10fc64886790e2221344238de516423edc1e9894b043a179c93b4d2582521cdca2e4ac9979219e4252852715922e7268fcb53179e2f2452b884517ae10fc6db842b145626644fc93c6997b080c7a2471180fa1b9c3748711197118c609486310e6e32c603e8c518cde2eaa318c737053e04a428f807d0c62226490284d90f2217643648baa8c630a7c09487510a3e18c437295970fe118c639b829f0c621b8c5e0812916d21d643ead49d179d18c603e81290e6e2f2444c840316762efc5828a57053e1d44426884b108a211c390871f09b2369c217878d02d22d4c9458b9d175622d48bd88c517ae2e3c5e7843f08921a1c40a842b145618c43ea4bb584fe0a0c5da4bbf853e04a428f806d80da01f239bc29f0252147c03e8bbf00db19f439b806c977f04a414f8bbf118601f4500802b118222fc422919118a23f8c65e8acf19621f0c57f8db7145a25c468f86051f86323268fc07d02521d444608c511fc632f4567829f177e230c5008845232222fc65887c315fe36dc5af8a2d138a00ac0108e79004e212c63e8d1f07762e943718d4f13b229da658ccbd159e01f409488c1053e2efc4618c511fc64644500802b117e147c4228ced1cf23d6c5168971138a2d7c646807d10963f0c3028d1f174a1b8c65889169a3f1d6468f8b8c997b01f4094875111820a7c5df88c318a23f8c8c88a01004e00ac45f851f108a211c6768e791a162bfc65e889f14ea0eec19a8fc3145a29dc91d89651ad64b6411b88670dce34641728899240a13642ef808d0a560e8c5604d19866a32443ec88951c7e04e48224cbd8252147c14f8ced1979343e9ea94c49a1701f437287c30e3e135c5e64ced80fa19940108f370c9e276c5538f26997b01f4094875111820a7c5df88c318a23f8c500802b108a39e465e8cd5945a25c46464cbd918601f445f8845108e26cc88686e30f86307438f4c8d95822e1458b80cb012d31f673c884b0d053146458812885cb383c2e882e4977f04a446088bf141d2b9e8498baa94770cb41d693f71c1e226214fc129053e28ec5e7949d025128ee14f8d0a8ec32b9c3b08a3a95cf2b9c3ab8bbe853f230445f829f16be1d7c5d44c4b8a023a421bdc0bf06f530fe426884506e60dd410f8223019e034453e4b3389e236c258dc5fd242a3e9a536c07d0dc61f94581874914da36ec0238e5c8ebb1d745af4a0f96be2b7c3b28ba88ebb1d745d24741909a21147c08375163504a65ea81291786558ca1a8bd082532f540948bb916d61d7c250c2e117a104a65ea87510e82312cab1800b80fa147c5ea8b0718e62dac1e58b55190e0e4c35a8b2314022b343718847187e2f64468881b0e2604a45c88c7b0196182c6d88fb50af213945cf8fa50d0a3a44761800b22d618ac59984a0825301f43718bd518e60f2c5008c87072630fc46886b510362f645918acd04a61bdc394884d108e04a49bc8c83173e258c4be93af16aa2c1c5ea807d109a211c59e8a0f18a210141ed8d290c6a15e46b980f712760d2a63dc2391c8531ce9ba807c9897558c625438181560e040454c4b9eb22baa3a0c07d001a2f4423c8f5715d511e610790cf078e31cc2ea874088ef11dc23c4beb96d62e443ba8d2519aa3cea5dac4d909ae0134037815115f91cde03e867d0e6d2cce03e804b009248d24d8c5a50e3d20fe19e87248fab25f44d78d1907b51e6e37287a28e6f324439b807c8f2313643eb856e8e4f02bc0bc4587a1fe37922a1c6f30f5101b603e92d309b201f433e85d90bbe02cc387935d0e4a0844104804d00a215bc748883f0d92161c03644a18cb619a42a1858500b21b3425091b48cd3196c9a6466396d62f445e1875917961dd44d6935327b518ae0a28c7c8bcb1b8c4d8443f95fe3ab2051c6e70dd2028a1f4c0b315310ed619a85e511fd0a760cd816907d244920bbc0570286312c0bb80130c560a741978663034610fa14ec62b02ee004c0a183b50cca008479b864b18fa14cc90f8303053a48143ea889888d311a476c92188c5705dc835853f0de23cdc8fb829127a20b2c81245e588de198a21fd38b0c95)))) (q (q (ReplayFast.packedGroup 6 0x11040068ae9065a147c179806d176e002c21194a3173611c42378bd706622e741028bcf05022f243758682840b01f47ff883d0cee19e410280111a490cc603e86651ee2379461486ef0dda18aa151c00d07562d4c2208ae90a3e0bcc0368bb7001601f442286cb05de0a8c211905b08e202cc5eb83311c1e20f44848bcf225e2f22198c07d051a01443768de485470cb461488670dde0a8a179c00d17a9045e10e8e02801b002c28f807d0ed21dc43b681df001a045c55780f2822f01f45e98117155e219c9e5850124a6134c0c1411780fa2f4c426884b17222abc5d688bb119e3f8c40d86a3159a2c8c5aa8b6b10ce36ec6d880cb0c164f2c2728fb51b66494c5cf868509a619a2006c00b0ee2007c03e81df1182230c0c0876917a60bcc557851f0e6e09ac4588a590eda2c5c42688450d46211c7f18e79151628b44b88375142a251c5678667145626bc006854d0f5a0d042dd884b10ce4f2c08b873b24a6134c00192d30ca6383c2eb8639054a0dbc09588f92b2e21bc3d79532822f1eb442287a31c5a0cc2006c01f00fa230c0c0826b159e147c08b800d0fca287c3d18e0f0fa100360068b1685e701f4557886724fe14420efc87f0015045e58b8aff001b2b045d48129170a2d24a9289731412355c56f400b822e077c005800d05e6221466390cf07260f0c1e49563159a2c8c03e8b6b175a22ec017881b0aca2e446d886eb14f613940be42f383be31cc08b400d8016045c28f807d0dc611e400f805d05e6181430d88671b7650fc6eb93cb02fa135c27291691cb6049c006851f1096211444d8e7914da17a42e942f3822e002c371888500fa219c9e5835917c10176179861100b9002e0ef8117269e1b8c5d689811196002c34c88ad10cd260608b81df175a01f4467934f0dc6147c6458c4b14fe232c03f800b07a122b603e86e317ea135c3218a7f22951a0e40787aa8c87016c02b86428c2722e47f145d3908a211c44f8fe2858300ac64588c307a1077e08b88c103be148408b807d05820f245594331970e2d1456e912f17150b0634181df022e22b443383bf022e077c34188ad10ce4f2c160833102fa12c413588c300fa230428f884b0e6e174c30985d88ba7045c0ef8683115a219c03e898106b2174c442498180fa147c08b88c10e6e077c34188ad10ce4f2c160833102fa12c413588c310961774309c6051162184a456c07d0dde1bb45e98051115a19dc26e88810bb922b603e88810bb51cde135807d0cca008432487370dd629ec6f64683822e09ac0ef88bf0a3e01f40158c7b115a1a0c33280d90c921bac6f64683822e01f4461826b058222c4638802b11821a0a456c117116201f4638802b118609ac16088c10a3e1a0c39bc66518f11a0e3028c7c8c2739e434142c183be045c45f807d16da230c309826b155e492c921802711620ab445682c08c27045c0ef85e7918214865d1886b15f514163518ba916be32a45608b4915be00dc5c0429f87b609ec3d441df80fa1b8c14f84d724e2136408b886703be187c2828a5d1b4d141603e8a01003e187c5ef84d70dc6230433c8e0f0bae224c6ea808702fa2ca482980592675077e03e86e3053e135c938851f00da045c0ef86791c1e174464888850e42230c10683d083bf045c461807d0dc60a7c26b92710a3e01b408b81df00560f4464541df8a3e01b403e86e3053e135c9388117183a219c67688c11d2608740ef85210f8622fc42385048a4301f426c8da7008e33b403688bf108e0a6c282c8b11fc639e4521429f8a3e045c676806d0dc601f446088bf108a211c38f916919221f0c7078aff21920a7c2ef80af118622c47f18e790573335444f429f918601f45b686e300da22fc93892dd004e3a4475b85e709fe0eec11f82b8822f147c03e8845053e2f54a048b050dc614845a981170e3e45a43918c910f861f3470781e90a0a49c42ef8a4f1bca312c04680af16762b2c3148405074622d45eb844916f1141603e829f17aa5024371811722d2383c38f8c910a42147c43385df149e1cdc0578c4b159618a45c788b504e1045e2908b53053e50243718b0517aa04a403e84d909ae49c459085050bae369c4338c1d008e05cc9548b3b1e4e22640ef81d9080a1eb43e681170e922f3c57487e5060a288c6e28d568a0b207c14f940900fa135c26c86e310ce176c30981df243a1d2c2828baa8c272c842908b53053e502403e8c1d1676110c58284050dc6219c99084d917aa369c02384d714ae147c4268849108a211c044864f173a184c3f8872117922b243d68523176a0f6c4bf898112e227f47018c7f0f15184e590852116a62cec221829f160a1014990940900fa13643718bd51b4e011c26b8a570a3e2134422884703d21c7414d8bc91592148c5da83db12fe25f44b28971131a0d2c6008e03091e03dc10e8acb0c263a4a40fc07d18a22f5239bc07d0e3e45a43918c911c1e076465c429f80fa2f5414f86ef0dda014440f8b8f147e33dc39b4a3f903e0a7c3758bc90dde01f4376805110ca147c5ea806d176e2d4c51f8bbf196a33ee5748d250cee479c67d89871675349603e805100060db410a8c511d0d33ee03e88450cee176c31488c5116a2f3c5eb8449225d32d603e851f17aa01b414f8bbf103e2e3c37786ed00a24e9465a924b2486082c0018441017e422470791c90bb6) (q (ReplayFast.packedGroup 6 0x1ea43f88d0b213501fe28f806d001a22fc005807d03ba077c03f800d117e01f4005851f00da07740ef88c30c2200ac0e08fe319da211442381e31e9e43242ee8a4f1c1e32446f780a50dce3a4427e88670e4a455c50e82c704e2316405f80df166e23fc61e8441070a2622138d0250d65078e0e0800d00fa002c28f806d03ba077c45f88c30c2200ac7f18ced0252211426b8faf017e037ca7786e918720cec0f18acf14b209c414985fb0b2a1eac4f54293917e211c0ff86f7108a13943618aff13123b14516888512e235ac1c9953714921d02138c6b32635077e308930f058251147d7931f0a15077603e92dd0c22230c015801f11822a9456c41c191620032096c12d09ae2d1a096cb4725ba2b4a006d4130019018e372940d04e21ea2006cbd703be2c14a048bd5001a2e740058bc10252147c03e884500c62ba45b4812d03ba3e3c5c781c1175619bc462860f179e176426c82f2838301f45b48bd700c62ba40968bd518a22262096c1df160a50245ea800d173a002c5e0812900fa32443e187cd0cf22f249f18f8f17562e3c464860f1ff62d4c78c92a91d5e4b74590406397ae077c582940917aa00345ce800b025221140e0806314ae1eb464887c30f9a0544213843117924f8c5e78b3b16a61494291842b025a359c31a947a80c72da40e08bd703be2c14a048bd5001a2e740058bc114ae04a428f807d109221140ee8f8f171e2eac46488c522f6183c5a98bcf02e648d41528425167611246db842b025a04bc09589f1145a28bc2bd84ab1ad62824031854d0a9220b20eec7e50fee1e6c5e441c197aa01f46288b6917ae077c582940917aa00345ce800b178204a403e88991e4e32443e68bc927c61c4429385231f1e2e3c5d588c922f6183c0578f2d1e32293c01392a90e2e070468f8b3b0a9637941ff829307a6077491d41df97aa1f540ef8baa841735ac60641df995a208c19881df17aa00345ce800b178204a403e8bd70fda2eac33788c916a62da47c7877b171e45ec30791bb0bb24d645658027041622641b0836516b609d417390a084172134423856b000601341059519058a2c84139839d043a25021bfc7ed16c90cc65ea945d06622ba40ef8bb717aa00345ce800b178204a403e8845108e2d4c40f941317ae0dfc44c87ad07862f3c46987ed248a2d945038a03171e35ac636860f1426298c44f43c380fa2f541bf88990fa602cc1d5d0ff0bbd0dfe5ea800b17822eac5a98bd708462cec224840300fa21144629093179e2b2c3f683051b6e0e9c87443319ba62c8457481df176e2f540058bc11756231446488b5179e2d4c99b8bd686071b9ca4c84ae8547012c6cb41df8a3e01b45ea400d801a2f520edc58b197d052642588491d41020e372858b156d00365de8bd700fa002c28f8849108a211c33286490d0a0034a048083065e261c7f58bfb0fa62f249f18303101628ac4fc8dc708be528c34b88d2810701f4332851f0c9244d4151400d8a3e01f43328649001a44d42ed400d8cca193c9fc816703b6324458f400b8a3e01f4005800d03be2f54a0486e30ed61d9c0418b9d0cca331479b864f0c923d3c2ef92df1bca0c0a041c1df17aa504403e837f066205240ef800b001a50243b38bcf0ed62ba45828bd50252147c4228bd7087e0eac4648b53060a020c5c78a2716ca16643d6879105e62262041c07d22f61e3c62580828757077c5d5437f83be2eac009800d03be5024371807d17aa49c40e081491792148c293800b0ece2c14464837f0c1e4ebc45a8d1f16750dfe0ef8b8f02922f24292852700160034a0487670ed62ba45828bd5108a211c1bf8a2d108250445eb437f96423ad45c78971187e50447db433183be207a0a4c1df00160034a048767179e1dac57486e3160a2f5428f807d108a1f0c7a781490f4613645eb87e505e6314479342f3885e48145a98b3b08924f9c7ae4271a056219a0efc00d00161da40ef84470a4108168ad8082801b002c006887d001a01f4102860f1755094610093a4840b2f545c78205001a01f41388b7b10ce0cb412842718a3e2f540368bb7040a01f4138832d19ee30a44338b5317921bbc3768cfb04e22f545c78205001a181428f807d2496490c3148441017e4224337864f197a2e72138cbd5171e081400682518c6218a2102c00d00fa187c30e8baa81db0cb45ab400d80fa00341798ae701d9053e1e2927a81db003400580ed171e09442ff814f065a47e20a7c00b001a03b45c7807d04a2147c179806d0a2103b600685e326ca08142f182f3001a002c42380ed065e108c0a7873906622e74658883d04e22f5c9208fb5087e11043758e330cd509c62388a11196d053e179800d00fa314400682f328ba2b2ca08827081db178c0068acb0a3e0bcc4258b3b05462e740768b21029e2d4c59a8bab0d0e4e3a0a7c8b71c7503b600682f30bc601f4628814f2496490c0cf80ec829f0cb40058739029e0e4403e88671502176a076c07d01da46dc1acc0510bb5053e00682f30a3e01b4151832d001601f439c814f06b20dfc5e9886686b30cb41ac414f865a4224921814f07210a8e03e866528a108160068acb0a3e0bcc036800b00fa02fc0658b21065a1ce49218391071a0eac5a982a3040a0d640cd814f25be3c921acc07d10ce1bbc37680510115053e0cd8d170296053c0248d24840b) (ReplayFast.packedGroup 6 0x26bc3f28e94825301f479382a5084a109c30e923480db2f5403e806d02522eaa152c7c300fa4ab479387cf240904a63e186e30cde3c9c3c783eb240a42ec2a5406d97aa01b41028b21160a2cec0948cab150a2eac07c8a33119223bc6948b52840b1f0c371800b00fa212c422884725ba49c426b871f0e4a1dac1098a1d008e0b1c3d289090fca194c38541299676226c31680f517aa01b458287c30dc6002c03e884d109621144238b211c760e6422b8a850f1e28b451589d512e225f44d7916d0c6e087432984611e4e100c1ed827b0f52307c4fd8049040a177a036c7c300fa01b433e92d30a6a4f2c3c74107873e21da072c4f112b1020e17890f280d31a143268e7880c703947d7400d8b062b32005c063175a020c0318b6b020e2c8c0058bc3269e0034094851f00fa211445d861b11963f8c5688cc700d22e447c7877f15423e9406c8f9b158e4fe2151ca7b1909020e083806316464b74041424f866e2c62041c08300c60034005851f00fa077c15182a5049e1b9c1568bad1176232c1e0916b1f3646f432d862a855b003444082a2849f0eec1d8807d14fe135c12788831d6d0a9603e86e5023a29fc3d18e910b26141a151c00d00c60a8c03e93751f850a8e041800b001a0a94006807d0c360a8a152c07d110a093c0558a7f288a439c57a926315e5093e03e86e709ae374c8c641df8c2204b47e181c10dce135c6e9930e838302ac07390e6820f003403181c1269e041c575877703be2f441b88083001604a428f807d109a2b345e18b070732093c308930f0796135c7d780bf054a2f2c156921909ca16948ed8593088222bc40d42ad80fa00341278371001607040418611261e3ebc15682d71bf6018c35b8bac855b4c7c7d742a58dca04742b995970e41093e0318b6b00162f0c0418acd03824d3c0ef800d0252147c425884917221dd468a89c7182a4e8c66b86e5023a36fa0e0c10706e2020c031800d00160704006807d00c6002c5e1824f03be0dc40418acd16aa2dac1ce82a3117601a440d8b3317210a8e0318bac85073e740c1424f80c64d5400641c1804e25b2083c063001a070408388cd16a9041e0e0808304a6018c006800b0a3e212c422824f159a2d545e1839f044e041c5c8800716d5041e1b8807d109a211c30888bd1fc62b44141894b269e041c81e42838dca04743d188672876138428585930bfd093e4248129001a2bfc1278d7713ea25dc11381c10106018c005807d109a21145668b55073e0ddc05f80cb1722316434288bd1e2d093e031800b17850706031800b178604a403181c103be003457f808306e2297c4268849044e35dc4fa8977204e0d7a0efc00d00c6558a0e0c253001a002c28f81c103be1b9408e87731d3e1ea41418a1c83bf0704041837114be094c031800d001604a428f884d109221149a78bc3044e077c4b7897312fa30546bb87310fca139412787bf090a0dc403e884b03061222127c37100fa213442387a30f4e219437886f304f61b2c028836d146e100c45c8fe3089a0f6c5678881049d077e11390270c250706041837114be018c006800b109a211c5e88bc3044e25040934083801600340318129030201f430f90af0376020c1de83cd175a22ec46582a281070034094800b00c6060428f81c103be01f455987730c3e06ec857808311761b1c0848fe325220a8c96e8303014a219c6f28e910a0e016c2c98d370cc50a8e422881c83bf01f4094800b001a018c0c0861f1e32077c05281c115661dcc85781bb0dd229fc958939283bf077c00641c1801a04a400580630302147c0e081df0252002c0068063030201f430f851f03823c6405286e9117a3f8c0dd8ab30ee642bc53f92b125c5077e03e861f0bb50706467808380fa187c0e081750bae020c025856d03be1ba49cf90ca83bf06ec05286e71825020e340804d007a2f1c04141c180fa2acc30f92910bba05c46628efc8377187c1e488e6830301f430f934f079202c455981810bb617742b481c1085206ec91241c1a69e01f405881810c3e176c2ee85692202219c19783c915661de44218845038222ec0348aa11fc50706151868123b206ee0b894f083034d3c03e81bb17a2232c466801f030106ee03e934f079235d45594063801a22fc4608ba9001a230403181bb118614845a4826b159e22c42248fe2837701f400688c10376230c031800b0252211442381c111623f8c15287ed114228b46b581df00565574a2342a591822e92149c4e108fd078e47e89ff0f7506ee00688b1001a230403e81bb00560704554800d117e018c460807d03760704461826b00560084005812917522b3c7f18aff108a078c60a8a2f1b6e2d220f1cfe3108a2e94567807d0c222bfc424872d0e5e139410e85fb0bfe1a140d080bf1dd61acc51682ad12e244e4a9b8a590d464bdc541912f2b09070600680630bcd06ee006802103c501fe3d78bb280c700340e08063117e01fc005851f19da230414988c319da01f44608e791fc601b445f8845108e1b943e18f2728761e8c0ee867900b21f942c9877710fa21fc0dd889f1d22007c5168a7f12e243d46464293801a39e47f1800b0252211c14940638a3e2254031800d00fe070428f8ced1182078e73c800b025222fc4608aff1fc6211c0f1429395fe078e96b8a2d1ad6077e424884514e22e120eec6e5281a))) (q (q (ReplayFast.packedGroup 6 0x47608e86e524024d54071881b010e2f0c3ba8bad16d62f644658bd113e204b402f8ec31df61df40ed8aef06c6219c389854b266504b65b58bc3175a232c5e8875926aa4804071881b16462d540438b9117b20f0415b8a0115d5038e0438bc30eea2eb49aa920117b22e444398b6b01c64f6c096816f1196186c5e88fc313e2244c9b1416fa4022f649aa80e327b6021c5e18b9116d62dfc0168497022504b69008bd926aa038c9ed8bc3175a03ae5e588cb010e1dd45b5920117b216a45e840e3810e48045d680eb17b2119407140eb805a45ac02f84d7158e4b7431540e3866a2f0c9008bd901c628b471a880881c72eb40438d6b1196276c9d14087aac62eb490080870ff62dfc5e88b6b17b2296c06a8615159a183407187690dc64de464388cf18aa0e4c5aa81e901d62bac3b28037060a25ec66d892512e626445178953135204b46638c171646206c0be806f10ea480c22585cf09ca25245f4851b09822362096cacd16d618543b488cf0dc64de462a81e901d62bac01b8c8707262dfc3068b070b120f4404d8b6103b2075412f8f3081d7321c1c992010ff62f647e18c050e0d038e06a8acd004e185490080870ff62dfc03e8bd9261a2f0c01681130b5a03ac1298fc307963bcc591881b02ca2d540718b070636320c4748a2d125e258c20789711af2300406188d481d7021c5bf9201005a044c2d68b6b17a22f0c3ac8ad1261a0354566860d0ff601f437b8bd915d600dc0758341119e2d541d3881302de0594450812d076211042729159227207a410e8a89094505be5758bd116aa0c145b5875914b628b4517894f1ad62824006822119a220cc15a855303fa23e2096c61524022b44043930d0ff62f64718889e821b0e9c491894f0202040c6af8091035634c2075c0d5159a2dac575803724022b44986808716fe18343fd8bd9160e0e9404d812d017e040448f8c6d01d613948d08685113d03ae0438b7f01aa2b34583809b15d60e945b5860d006e04b405f8101124a305430a9201005a044c2d680eb17a22f0c3ac8ad1261a417c086412d810e2dfc30a80d5159a2dac3069201005a044c2d68aeb006e2c1c1d2809b01d62b4498687fb17b2461c2fe85ff0d0a13940868a2f113d04365b58bd117861d64900930d01aa021c4758c1528ca0c4439288cf03d20032078c60d1346172a075c4bf15da02fc2fe8fb30bfd021e9aa920111a2184490080d5010e1da43bb930d01d6018c40e8ceb0ce22bd468d40eb810e1da406a92dd03bd021e04392dd010e2f4406a80f119160e4c30892011646206c0968c59243202fc07584e500b2064c0868b750ca2473c8b48dd502de175c86783bf1dd904b664580270d6e1a7434f806311fe0df44ec82430cf60f4491380a8810f2f4406a80f10c22021c35b8dfb1e320a2a043cbd101aa03c46458c59010e0eec1d886c501cd021e90c84e518b202fc5e880d501e2322c1c98b550c2248045ec8b23103621d40869379235622ac04392491f363fec688837d238a19c40968a2d12e230045838eed164904b681f88a117961f946e5410da4022f6443a8bd116d62f0c568810d0eb236746d488a081e3322c5b5920117b21b94371812d17962f0c031881b0eb21adc07889ac814f2b345bf8b2324022f645c8887316aa206c0538b070d12293400a83cd880a2b3a1e1c5410f4d0e164f68c6a84970754125403f95fe00fa1bbd4770dc61da4402435f899a31dc777434da24e2f8a198c95717d1029e23c80a6862b025404e8afc8607002c739423191c208c2126c58b04990bf66b582f396be38445d242f18cca242409e8feb19c628f2173cba11cfa2cfa16bd369262614045f242c589fa38ba0a6c6771c1e1994902814d03c90aee33b8e0f0cca0a3c5d741918322066409042ad8022020209dc7f50275044e0898b9e854b1fcc5f44063a192018c6fd4205879e2aca089c8c11729029e3bb88a7078e083c6028205004e044c5fb9151250e0dbc9e593c10e460b2c26a80a70fc109d630c8fc3003e2a94253422f8dc629fa102c20f0eee0f1c13a827905ce29848508d3914dd077637381c101ce36120e2d2530a9504a64828355045d01b637187c302522324337806d1e4e328496941298f8604a433e92d31e4e13643e7842d122e234a094d00100db1f0c371806d02521da448b88bf03ba49ac0a381c513f631ec58f834d049901b63e186e30cde3c9c036804b008e109416382bd2702179426b8c1e80db19bc79388c511821f0c37182050ed61fc438f84d909ae01b43c68a9f13a1081633788c511821f0c10282a50bca01b2152c66f118a230438d88df00db2e745e7806d17ad08163e186e30fe230d450e87a51cbe0bf4988412997aa1f0c37188d30ece3d2440087bd0f46287415d83151c1e48a4094909a80db3c9c31687c3040a2e3c343806d17822da43f687591f1d0816372807d1ff6183c0b985d91e3248d426c82bd183d04a6371807d11324814212842709b21f3c2ec871f0e4a177c956876b042618748ad406d8dc618b4005807d109a212c423806d159604a459d8bd50f8608145908457150a28b4515896512fa26bc31b86531e4e100c1ed827b0f4a1ea42c789fb18ae1c7c39285df160a1dac0f4808d172e0d2a102cdd7040904a60368acb17aa1b8c44d800b00fa212c42288470252194c70786370dbe) (ReplayFast.packedGroup 6 0x38e04383c901c62212041cb23010e00bc5bf88b316d601f45dc9201159a18349aa8b5510360e740418bc3005a1b443aa81130b5a041c193812d006e089c0c48141102607b432a85c5142e26ec2a9957e828341cc27589a118c2445a096c087005e2dfc4598b23159a2dac3068083025a2c1c9aa8aeb169a03aa083c087005e2dfc4598b6b0c1a04b4900802d022616b45dc8bc30eaa1b441ce8bd910ea1fec03e8a5b007e27248f28911013225bc32a89df204e041c1158abc825b48045ec8875005e2dfc04d831b007d03ae0178b7f240200b408985ad010e2ee45e186d116aa2f6459188750ff601f452d8bd115a205945168a2b145e28cc4f189b91ad624bc82e8a0911de291c7b740d9805e2dfc900811316aa2dac566860d15c62f62041cb23159a4d545aa920110362dac0178b7f17b221d404388b30ff601f45dc8a5b0e52020c58382e1219e2f440a08aeb233e1bac0538113018e36ec59e40c78c1a16b401b839d102621d419180d9023a04b4075868d165606ac063907f146504b643a868b0fe6166c4838c410df2385a08ec7f50446252a075c5ad17d224044828d81133a3f4436a8d4509f6024407840d98d0e4042053cacd16d62bac01b920117b22c8c43a8087005e0b840a08bd116aa0e745bf860d11661fec03e8bb914b600541848acf17224edc2fa92f119be2e0c06287f51a8a2fa2041d20116462b349aa881b16aa2f6443a802f0ff62dfc03e809b010618b400a8acf2ac610145e88a4d11d225240f881ab1b21020e0438b6b005e2dfc5918acd0636026c1a0935516aa0e74900881b0c1a2f6443a88b30ff601f408986890b5a172c4db8c82807f480401787fb16fe01f40438bb9178600b436881130b5a3e82017d563010e00bc5d688cf007d017e47d8938807f021c053805f01062abc01f4083814e2eb430d920117b22e44439805f01062b340438b230282206c06586eb16d6182c7da8b9f145236ec3c3920110362c8c5aa8bd910e6020c5668acf277e54944b88a2d20e229048fd8fa50d0a3b0c5f192d100a1029e5d6861b1722017c0418acd010e48045ec8771219e1ad44678b07269e2c8c40d8b55063634f44b7897112c628b483891fb1f4a036465380a70799017e900805f010e020c1e0802f805e2eb202fcb6b010e2ee45e88bc30ea61b449008ad1261a020c5668bad005e017c8b58b910eea12fc7bb860b17d62bac0758cd91a660522075d16b0c361eb497c819d18e228a2041c087010602dc102875103022eb40438bb9010602dc5e186d1240208143bc8ad1261a1d445b58bd901aa2e4455091c722d6530c4f640bb9d7e2f9434284e529c2227a041c083017603ac5b640f3834632ca075c08701c7558c3bf4083a6aa02ec1de8b6d0c3e48043b681d1003e2344041803f810e48045ec8b7116ce00fa05dd355017603cc5aa8aeb16462f0c113920117b221d40438bb9160e453412c8b6a81774d5459180f3160e0c6c575839701761db45e8808717724dcc9a7920117b221d430f80f516aa206c2b2830526c21bac49f8bcd0822038c4a6896f131a28ac37d8493043a05fc5338b912062294a071c76d17a21d440438bb924022f6452d89e112c626bc6c1835110ae217404685db0bba194c25f8a451da61cf43d68d8114ce06746b2811308ca01cc31c40bb96462bac30f8087177248045ec8bdf15662d5440d839307922c1c9b9831b01c62e440758bc316d61d8c05d91c51906258c6c18a250d9e0aac59e40bb810e2ee40758bc3063648045ec811d1906286497986eb017504765aa8087177248044b18d83144a1b3c05d8b3c81d70c6c1ae887681c72acc1e48bdf072612842f18b23160e0c6c0438bb926e64d3c900881b16aa2f6443a8aeb14b6208c1828a2111a2159440e893f0822029c0898465238a47ec2d9900f21f615e45168a2b145e087c36a80cf12e233a450488d70fca360471440a78dd645ac32d817728322f3425890f8810f021c5d680e30ed21b8c05380eb2656448c500869917ea135c3218bba81d7038c5d680a70c364d544658bd10dc61da45aa808717222dac9008bd9159a182c08e8aeb12f626440758cc7160e3d7c6f28b3c81d7038c5d680a711962f440438b9116d62b34305935516aa1da408e8aeb12f628bc30d8c870dc648045ec887310360f448fd903f01d62c9208ec08717222dac566860b01c62eb4053861b190e4d544658bd10dc61da49008bd910e61c4c1dd84791646206c9cb80cb12e23ed45168b9f207e03ae2c58bca814f038c3718769175a4d545aa920117b2021c5c8887316d62dfc303956317a203ac08e8015025a2b340538b271796357457f8ddd145e25ec57583bb0d6a09b4a8a40a7825a2b3408e8015159e558c5e88b6b010e2e445bf860701c61da49aa8b551646029ca928bfd15d504b608e80152ac601f40718bad010e48049958621215e39c208ec0eb26aa2dac0438b9116fe181c07186e30ed22eb45aa920117b221cc23291fb145a25c44e28f6309ca1d2c647821d0fca047459185f5216e4cac583411d96d6021c5c88b7f0c0e48045ec887308ca4d54ab180eb23f628b44e28f6309ca28bc5e880e30ed22eb45aa912315562b344bd8aea81d74d5407186e324022f649ed8de51035038e5d6935524022f0c071881b01d648049aa80e317b2021c08e802d1151)) (q (ReplayFast.packedGroup 6 0xbc5bf8005022616b4003808701d61b7407181d1172103ae0428aeb01322cf45e58005000e021c0178b7f116601f45dc920117b20bb417092fc81c72dac0178b7f0c0e001c1de8087177202145758763003e480400281130b5a22cc03e8bd926e634845d689df13ce1884062c9c111da41d42f585ca810b001c04c8b3d066a021c1dd8085018a1ad49108c3b234a014a062c0070776026459e8335010e39ac900800502262dac01787fb16fe2ee45ec8bc326721d546a58b91018a18640708ebf0d0a1072062cb6b010e2ee45e1875524022f6499c930d010a2c1c00383bb1cd600bc5bf8005022616b4459807d159a009c306809b178a172c97c89b513761de46308c2d227641dc51a4085800e026459e8a750776021c7358bcb005e2dfc9008005022616b44598b6b00fa2ee45ec82ed010a4c345e193390eaa352c5c880c5159a18345a189ed145644ec10e80d99bd6330a042c00707760b8411f8771010a009c91d4099810e2f2c002802f16fe22cc5b5807d177248045ec80991722119443982e117a21d7c92d4085800e021435a409981322bac1ec802f16fe480400281130b5a001c5b5807d010e2ee45ec80d9160e0c7407181d10c322f949868bc3267213cc27287550709038e0038087005e2dfc4598b6b24022b3421d860d01364c3401f40d9800e026457583bb240200140438e6b005e2dfc08985ad11662dac03e8bb917b240bc9868bc326721d540628acd0c1a2d0c4f68a2b19762eb4272861523422d34342830c818b001c1dd81c7175902661ec800716d600bc0438bb92402094c3b1801f013207a49b9832d07620dac04680d91722038c9869159018a127425340e381b22e440438e6b005e2dfc00281130b5a001c4598b6b17720b840e892f9159a183460440d9810e39ac0178b7f000a044c2d68b6b1772181c40382e125f1026612983d9013221545d680c5810e48045ec88cf27b6029e46592168133021c5dc8b6b0ec600bc03e8d2113d225541298b7f2402001408985ad000e1fec5ec8141018a4c340e8808385c2029c5d64005800e2dac900802f0ff62dfc03e808717722f640168015159e020c583831d000a2bac9b98763013234844f4896b018a074456683a51af103165c893b710e6050204cc08717722dac900802f000e0014575876301064dcc00a8acf160e0c740168b7f11661fec5ec86eb26aa2d549ed83a1080a28947ea896712fe263c61683db1ebe3b4c13d8bd10f5a2afa002c015005a001431e823f0ee21dbc95786eb0b02191c1a6899f11a206840dc908c810700bc0168007010e2eb404185810009020e5d6802f005a0b845e8808716fe22cc03e8bb924022f645758083119e0c245aa8fdd1795020e9008bd9172221cc5d68007065a00bc01682e1002a021c46793db1852485a003c083010a021c5dc8b6b01b22bac3b180830c0a48045ec8b23005e2dfc459807d159a0e7c01b8bad0c2a2e449db8a0b019603142748aed01320b84003811320ea270c4e389b711d6106432a81ed014f233c0064007805e2dfc5668b2301b22bac1cf8083175a18549db8605010e22cc5b580371722032c576809924022f6443a8007178603145dc8c6f160e1fec03e8a5b002a029c567903d02461214191855b16ee1a444ba8d45124e24dc0d8810281b32eb406c80e3010618145918087005e48045ec861501d62e7c00280150dd62b3c4338107119e2d52083c323159a2e4406593b710ea2dfc4598b6b073a34ec808896f12ea1a144db89332ad6326c68a84e32a464f2a075cacd16462e44065920117b2233c40d8fb481b3038c04186051646021c0178b7f16d62ee49008bd9178600b43688755022616b45d6861517221dd423280d91b9a23346a040e3810602163108bac8107020c07180eb010a2baa075c08324022f645918087005e2dfc4598b6b0ff601f45dc8a5b04a61d8c00f80eb06360e5c0fa8107023e0054089935516aa206c5d688cb17a20c14605811d127e1194346868b081e10446418be913c23e1446d414180fa39ac4878d20823f03ac12980e324022f645918875005e01f4567811f16aa2b3c1a08f92823f021c5dc81f5072e0c6c5b5876324022f6443a802f16fe22cc2028a251ad23f544b08e6b131e2ffc7af916d17a208746174107810e2ee40fa8397063648045ec8875005e2dfc03e885d0b5a16f43828b9f12de27a400a896b159e0d44512855b011a2d5405f811e81d7038c0418b23005e48045ec8b0707920b8444280eb173e005481e8107276e04b606a8bac820f00bc00a8acf064648041708bd10792094c00f80f517b221d40438b7f11662dac3fd807d13ca0c245c8860719be2eb44678b5507360c1408e8107131e28b4249815b151e017e02f81ae820f26e44b885cb0bd634ea075cbad0c5a020c5839201005e0b845e883c904a6007c5918b6b16fe2f6446780d516aa206c5c8839b060a181c8fd81a71f69038e5b5802f16fe038c3038b91175a020c46580d481c72c8c0718aeb020e2c1c5a6935501d5041e0178b7f240200b408985ad010e2ee45e186d117b221d44598b6b0ff601f452d831b007e27248f2891113da2eb432a89df119628d45e881f703de284c275831481c700bc5bf9201005a044c2d6808717722f0c368808317b22c8c43a88b30ff601f4129822701c62c1c0af83970b4d) (ReplayFast.packedGroup 6 0x48645c6415f917e4f4c18688890c5a22fc461809104d60ab444c84270622057c1a243119132109c9028425117e2bfc19a830d0122230c1358a2d145628bc19d8d6b13f228240158a75174e20b473c90a10b320c4405b8df525664b2c57d878910d6496c28f84bf0add0c461dd830d004e015489692b306224b2c57d887d10d6333492d42ad917e0cd418688890122230c316826b1c360d3473c8345145a28ac19d8d6b13f22e9c156805525664b2c57d886b24b612fc1a142ad81220d3473c8895117e386c57f8335061a09ac05b861f1bea4acc9658afb0f16371c435925b04f611bc25f83ff0bc2308415643458c5a39e457f830d11121f1496b957d016e0d121a6d0c91bca440426990a8868b2bfc1868e7925ae0154abe43438676015418885de867728b44f188e48623456c89e8992861f1c3c0a4430d9fc62f5a183c5270a462bf2178c1e91a550bb672487a90f4a4ea42c78c1885c71fac35442bb88220d3a0a4c5df1532136438e92d281ff1bcc8a140d7882203fc8f680d6822b038419a8ebf0c0614046808eb10722333c08a8381027e3b7a03ac07502910ade1d7832d00061f1c95242b58cfa136465142aba22a443a14cc6e70d4d09b6449826c85172264136ccd30522383a0a6c679029908263e182bb04124b4c26c8d2a8227044c5ce425f8fda216c42f831f0642252462e872c84b30a447064243a4fe17ea0a7c08d029d07f60fe94ec8457012430e80af0bc2309426e4227814a01441eb41a385ee068c2ca88fe843f0a5c148829911fe14c46ec8b5c840b350c4858c9683fb238c49c41f199260d620f7d04b1209076e89f832506e50766419882f056a154c46d41d58676533a0dbc665036e152c30441c7953217543878724837306bc59041b78cca0bc444a877c83633c642ed85d9014a02bc26c86e91b4d06be0488b16834f136462b41a180fa2df42d68f88833b00145ea4193841e324400180c0831323e40e1904c8303177c046852a82ff148c32a863682df0e4c1cb8e7715ad05966338b4082bf37ec7608fa718b105569359196829301c41ba41418bfe17f434e9112825b1b8c3b4830e8247008c3d18fb904f1047e18d844d072a320a083c9951f51040e91886ac81e3205c40c922b11fe1d1483d84210c0503ae23b85031216180a071c1d1087501ce0398155026103661cc854508ae40e443a80d588b23642062cba5014f2d7ca0e9195170902660b681be8123230400240879ace1232042c76912f5020e580835719823772029c655099216742918558807f16b45e2402f8fca339c57f400d899e19546a84007945626bc51689b90cae17240aa8638800b480401787fb16fe01f40438bb917b2296c5b588b3000e0dc400281130b5a003407a83bd00a60cb401f8aeb003e1d8cab18bd1175a188446780d516aa2e4423288730c0e337c04181f3010a195432b88db11ea02445168a2b137227145a185cb0b6e3592048cb2b05c62fa2042c8730b5a35444da8c6d1382265459582e320ea18e403b802880a7558c5b5802f16fe02445c8860700a602149008005022616b4003808717b22f445d6858113de2f0a048c053001a39ec0964053960e021c5dc93732ac6021c5dc8b6b15d61d8c00f8007001a0ef40178b7f2402001408985ad116601f45ec8a5b17a22eb4310805303a22e4430380831f0a1c1483c81f30dae0c5484285cb074226d45aa89c1036e537483a40838b5a277c06289e680a700340438bad000e1dfc891403f800e00340429201000a044c5b5802f16fe021c5dc8bd9255e2f0c36887552ac62b445d68d4b01aa2e42006c085005e2dfc9008005022616b4003808711662dac3fd807d17722f6452d8acd004e18340068b070dba422c04d85cb136a26ec4df8c61185a23bc029930d178600fc51a86d10eaa170418c831f064207a40fb834506862cf4041821d1a0e1c243978bd109d61ffc46688d918ba2d544af81ab08a20c1c245408387760e241378ab108820bec2468b5480a74abc19b8052801b2dac0178b7f159a18340428005022616b40038087116601f45dc8a5b065a0ec404182e1255e2f445d68cf915d600dc04c81e9119e2d5400683a7102625344f089b716863bbc83c85cb0dae360404888d68133001c196808501064abc575808705c233e4900802f16d600140898bad07622dfc566860d0b5a22cc03e8d3926b64cf488a808d02e653041238c990b9603c422089b509ca31b464b91fb1721020e00383b1065a2dac0178b7f159a18349008005022616b404388b300fa2ee45ec930d17861b443aa89bd1686270c4f691291722020c04c93a5267a44540b994c1043a08ec38484e5192e2eb204cc083240200140898bd916d600bc5bf8acd0c1a2f0c003807d010e2ee43aa83b1116616b43688b43138644a45c88a2b261a0cb43fd8bad0c2a331c5a6826115a245ba041c00502262dac0178b7f159a18345e1800700fa021c5dc8755076222cc2d686d1168625348ac81e9010502160178b7f2402001408985ad000e021c4598b6b00fa2ee45ec8bcb1cd6026459e8335010a2bac3b180e31786029c56686dd0c1a0ec45a189bd22b228ac20f913701b1029e0178b7f010e39ac900800502262ee45b5808515d61d8c0718bc317b24ce46a58b91261a001c04c8b3d066a0ef475890670882029c25340e3810a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a543da83f714e501fe02a87dd00fe05744328bf90a9505765398145080101fe02a87dd00fe05745398081080105760ae807f00aa2194197854b0f5612cc2ec861f227a3cb45cc415d80fe0154856818102ba06565fd800482bb1f7466987a521b2481420d88650de2020455a407f82ba01fc0c0c56d0abe1e9a03fc05502ba42b403f415d8bbe309c41c407f809a01fc5e6917d02ba29142ef85dd0c361a0203fc055009a219472a800480ab007402a83f307ea066c53985af028a020409c89db265a01fc0c0800511622fec33b82af0785060641c85de80ab16bc02a801d265a060453986f107e2065423e807f0f5612cc25b853b219248640db86b70d6506560c08a7307e20f94378932d018a01540898441003a001446088b11cf23f8c7108889114628ac4d78195037a194c44987a90a3e075431b41bd918222c47f1801d1c4222244518a2d12e224243938c8c832b06544ee861f037906de23a84731545060606280550882152c5e681810f420ffc0db8005179a1b3c2b98113003a230445888971fc6057c4448b08836f152c5e681810f420ffc0029205112e15748644181907606045e6854b265a007415780052536383c0db88ff033e49f49548bfb12120f9c3d341b785de390461587a683032f34375932d003a01fc23a82e109c10536308914e818b09ac002407f887a412202ac5af036e001200ec01d00aa01fc5638665000901fe02a80210009015641d814d000a09ac00e807f00aa22fc5b38aff118603120afc61f1355015605b8054818b02441a6407f829a01fc00288bf0122044c7f18889003a0cd40af86111cf206040628653112e383c1488e5507fe110409292e1145626bc31c81d58b662e12062c01d000a0cd403f814d02be18440c08a7310ce0314484889925520eaa062c01d02be1844002809100fe053419a818114e6142443e88810c3e009c35786051fc648140ea90e7017e422401888ab018a1cfc47f85df0fca14c42b1859683ab230c13588bf14ea0d8a0c0c01d066a219c13588bf0dea0c441a184272a5d057e0a68005003a0cd403f886702be00ac0c086f5062249920c0c01d02be0014048807f029a0cd443381131fc622240c08677220230ca0c0c01d066a29cc53a802b117e176c2ec92a9115607520afc005012201fc0a6801d118609ac45f81131fc6222419a82170efe2db40c08a7302be0d7470785db0bb23cb495488ab0e7e075648493f108820f9c9708839145a1f9417e4181803a0cd4433826b0dea12d498783110bb1057e21287cb05220b3468782d0829b001445f8335003a01fc4ed8aff10ce1b9c37186cf118609ac04881131fc622240af8e790d5e4acc57d814d25ae0eec53a8a011cee1ddc5168d19004e0b944b28d6b113248ec5d392ff240a08745d284d91a0a1cd40c082ad07461d6455c415f84ea077a0a6c005066a219c37188bf0936276c57f809102263f8c4448e7925664b5c5168d6b021d01fe19a8c3900fd043e5d38ba5170a1b64538407fa8ee078400e8335000a053445f809102263f8c444810f00560eec9598e790d5e093c1448b6d27a628b43a88d6b1e7e001445f8fe3003a2bfc0af807f2595043e0f0801d066a00140a688c304d622fc048810f03aa35c4689821a83ab1bcc0ea4289a7d6202a0f0c33503c2219a0eec005117e1d845628bb10eb62b82062c11311123a945c2401d800a00540898091018a553c5b9801d11622e940538fe2803b007400a88b105123f8a00ec0c51e0a2d9c04888bf002a044ca0e801d088211c40ee8fe3170a059497792b6803b22fc00e809104d6005419a88b11fc639e49598ec902262e14444941d1d4a227c05f8a2d07160e444e283bd043a53dc3e08853174907760488015088211c47f18e79220a213a0b2c16520e10316062801d068a379495881dc83831bc43cb813907fd0316062801d0122230c13588bf021f2c0c1a640c59bca007419a8c2906ba22042d786f10381007600a83bb14ea001445f826b118602440e4835711620074062887d021e00e41c1802706c6242444c80471f7244b21b1c425214244b2087c00501220d5c45880151cf20074062887d1fc6230c13588bf14ea0eec19a862506c60cd4087923b070e39541898b5922590316002809106ae22c400a801d1fc622fc089835d01890d8e089888907760e2c220910525c10d766f285af0de2039ca16894486af0eec00a8113066a33d407186b5047e274c910860522be110405f8fe31f6a0a245b7401d82263f8c00e8039117e0244062c0c51751007645f8aff0122230c135825300fa044c7f1888917522d245d18afb174a2e9c5b98a4b0ea61ebc438801d0d1a25745f88b5f09ee277c66c84d1063e31b44a48c5c803b16b443888bf01222ea43a98a4b1c6a474c92d8e99145a28bc519801d09a2278c6b58a0911de096a1a6cba916922e8c1ab8afa851300141a288c304d602441a680e303a22bec00288bf022616b4144809115fe2d245d18357974e3f6c56f434d800a22fc57f80910b76044c5c28de30f890d1619a878e8687219c25a833b8bb22c342ef4311804202444588e79256622fc50c830d101628ac4fc89af11861abc33f8aff066a194c44b86790cee053443386f5097212ec1888e4126ce0ed2188c113024a004431c8d030b6609ec5c68b8b189e2e1a156c4e5256e) (q (ReplayFast.packedGroup 6 0x18c03b86531132100c4588fe311122d242268ce127a628cc4778099090612341828ade81333f8c0898889035e2d246708a3311de28b44b88965089a2e1443d807d15f6323435d8d87072a2d8c1e7821d03d212343b8918a80ff005458a811300fa00740d783d9169201cc57d4077916201a40318023002a2c54089807d003a06bc1ec8fe31c4211ac039c88906360e546708579067e35cc5168a2b128e073c4b289af0c7218dc03b8185095a23744958073057604c2034c26b15f5018e0118015116239e202ac5af18562fec03187c3117e008c00a801d1162230c04c854b00fe015402d8069126a0b1203fc0990a960c6401180151162007446187c3117e1e4c077807f0a02037a077c01d0046005445888c30132152c3c987e502263f8c44481af10ea1f0c67f8a2d138a037c272941d16822e1206fc93524a502662d78c2b17f6219c031c865038101563e185af0046015414b8bcd118622c445f8015003a01a4433831900fe1404031407f82263f8c44481af10ea01f47648b7317462d245d285ad089a1b447cc40699fc6044c03481af00c61394a0e8b8502ca11345a4406982263f8c44481af10ea2d8a02ac023002a044c4588fe3111200740d788c3185616bc45f86ab04e21eac28f84b710ce01541fe812526d62c5473c863f135e28ac6708b4880ab00540898fe3111200740d7887500aa015c6fc8b6300c7167c3a3405582263f8c44481af10ea32cc3a78b630bf6180c30c850a8047008c02a85af00fe018c2a58bcd027205143ce83f900d2024404c867700090266902868080d316bc03f80630102176c30d806904d62eb2034c5af00c6057c03f8081179a176c0138069028a008c09f843d0c3639e40898fe3111201542a5879d07f2007437592a1100615cc3f281af23e2220443e872b14de0b4c56f406380fe015453986f107ee018c3d484b3013242b4795409980fe29cc1fb86f100c61ea425985350a3e16bc091832f024a024419d811300d2008c3f2801d0ca61a044588fe31c4239e4444863b132e227a031c07f14e60fdc02a8063215a0652031ca73065e01fc03185df0bb2059c586406394e6134c26b819500461e4c03f83f7065e01a43f28055003a011c7f58063026a044c30d861f087a200c7f18e211cf21f8c44488c3057101fe011805502da29cc197807f0f2a0ff416582291856026426984d7106e1f8a04cc5df0bb205cc586407f80aa008c0b68a7300fe03bc04c85df01be001204cc4d301320132077c055004605b403f8a73065e44f430f80ef0009048e0ae8c0681df309406fc8971c1e0a441fe407f80fe05cc0ba817680ff0154011816d00fe12cc3cf90ad0bbd01fe41d8069003a0154011816d0de201fc30f80ef0c3616bc3d4815d14e60faca0686af02ee17440b881c5034a164c551407f808e066c2ed40698046015400e85af00d201fc06f813902d9037e3088a4f008e012437884d7096612c40c1940d0bfe17ec19980af245a1d0c06f85950d6501fe03485af0046015403f804d029a048c0ab816d8a9635fc5e6415780fe0134269819b2191048e0408a730de214d43c0409990ca152c25993d080ff0154308806900fe1094002407f85220fe41fe88650a964f4460384b702ad01a6308802300aa1e5478183fd032a018e02390ad1d4d008e00e807f0522018c432854b004618440348099009a293c26b84b1030602bc0cd8f34813315b48b240698f462f9c29a8a4f0099008e03f806307d60154011828b0009008e03f806307ee0fac2a5886500aa1f740ae8297003a008c55180690962026446088b104da2fec35785df036e05b407781a48133018c2a58069096201fc14b802315464cb41fb886500aa1f740ae801d0302177c2ec861b0c3e03bc04c81228303018c2a58069096201fc14b802315460fdc43280550fba0574148801d239e15b40c0804d0c3e05c40778123834a20ec3574069800a018c2a5807f0f323a440de829124a6134c02684bf052e008c55187ad265a0fdc1f5832f10ca01543ee815d022600740d788bf118222c413680691fc638843578889036e03bc01381a502da176c302888110fa048c8758ba9139607744d98a2d13c6271437f8de710ba11520dec063065e179c9a741b78c3e3092011c02300c6152c03f8291036e12c40cd85de836f01fc3cc80630a9601543ee815d24a6134c0028091117e22c4816402380fe1e64996806307ee0fac2a5832f10ca01543ee815d02260a5c148801d011a001445f88c1116209b43e18bfb0f920c4c03486af1fc6388401180af0a424d9c44481af09ca12c427f80270bb2538c4d98605110228b413789c503ba2d0457c8b89170e2b745a58c6283031764528856d0abe1e8a031c0550fba01fc0ae8297003a29cc43389db0dd61e840c083fb036e057c0de83590bb2176c88085631156018c28481bf190222f424f81d5119e1aba0dfc0550fba219c375801d036e29cc0af807f037a018c28485db11564aa44ed85d92202158c0c087a102ba0a5c46088b111861abc0df81d58b2e069455141bd80aa1f7453981b702be060403f801d10ce1bac3d0815d0226184430d92a1000a22fc13588b111863f8c034888919aa26ca0dbc07f0522066a0c0c07f052206040cdce0f00090606433807f07de1e5c0bbc8990009057614b829102ee4f748fb88ff0b1a) (ReplayFast.packedGroup 6 0x15443a88730be62e92000c091007a001445f93d316922b7c1828ac100162b3c1e48001003e20ec7f1888b0892003430c806b190e06bc5d183230736047443a912f174e0c24089804f12e2191405f81211eca065c2fe404f931e28b40ad84930b9e2cac02f400d80162b3c0488b4910763f8c2248005117e2b040008a0f079200f456f93d3170a316ca0e800d03f61da4371802121ae044c7da8165017e139417a84c7204100364458b5f19be21cc224834116e601f41828a4b17462fc48978ba70dd600340898069136a26ec4df8c6d11e20ca46168a09151e36dc4a481f3009e23ec3f28be912b624b44b482870006451442f86d50266018c0494069822621cc1828d510b96194c0b0808d00d236dc7ad87e50d0a54845f1889527960da2034ca2d145e278c50481f3008a018e2ce8f78801b21cc8388687145a001c4f189b9138a07cc00685cb11f216dc48a4001800a22c4048803d158200140008b5f005a044c5d28adf117e4f4c5a4800b159e3f8c43887ed1b6e029c516822519b90006048803d16e600b408985ad00162b3c4488005117e4f4c56f8ba50eb62b041e4807d16920c145258ba311621b447f1944710e211243f68db7225e240c1968265145a28ac5188b851cf235ac49789af144e0dfc6e1841d09ea08843fe832b0aa61ee405f89991ac6356c00081a9121900f6002809115822aa40488adf000a22fc9e98b4900162b3c57d803d174a229402ac8711ebe1fb49f3403d80162b3c0488b4915f610145608adf000a22fc9e98055035e00f42908769028e22c45618ea3202500f6048800500162b3c458803c80ab187c0058acf03a20ef45c28c8711621484a378fe2807b3f8c43a82dc804713c40b2400b800a002c8c8401d83ae447200ac3310509002e093801501222e1400e81af000a02440348395001601545d2400b803a06bc0118a19000a00840898055002a4a84048844d117e4b8451585b300d20c6c57f800b174e0c0c7c4400b84d62bec3d680230042044c2d9801500aa286400e81af089a22fc9708a3311de28ac4d78a2d1ad64f4c44d8e7915fe4a841ec800b0ca62264201848d1056043a00ac2e1012200f40118aff002a4cb4002826b06990056031809116e6024402a8ba5000a00f4458801d035e21e400280911186008c45f8aff04d6005408985ad00aa28647f1807d1bea2d24226808323c6262201ec091010e00f41708015022601540118a19003a00141358080810f00e40024081810216b45b9408180fa16c201ec05500460074308803d00261b9c26b8a4f010206ec5008eb70ee6007c0848005004232444618867116221fc39283191fc64b94043819108fa10e2043c055003a008c50c93d313ae004c0d780111eca10e405f8441131228b44b88375180205ba040c611007a135c2ee8a4f018a44f201ec03d0a9630e201ec611010222ac2ed803d0cf2001201ec081115605340269399010222ac0a6804d007a18442ee94ef0a96007403194450c22322c16083d1119e3ce2031c02b000900f604094ef1156009c30885db0bba0534031854b00aa008c00e92c5007a3254234886717ba4a3424c82e90e2a09cc1e840818c22015498540638c2201549588081285e458a02ac08700aa03140318376810f0b84043407386360282005c637001601ca043c00500462bfc04880c500c6230c1a6407f9cc2355a031c0c5265a018a03bc611029a0a0c2ee4063800a015405b801d0046286445f8021118200ac57f88b11fc6388466a81b280ab00144588005118602445a48005117e00740d78fe310ea008c57f8a19089a22845168005117e09ac0488ba913c60154011801d11ca04b413b882880ab00740d78fe310ea008c2548005117e2bfc1358091002a044c2d6807d1432230c02a803919fe39e45168a2b00fe25c45a480990caa195c5c28ba714962bec04b80cf08ce0c6c2078ee715f9015600288c301222d24002801d035e21d401188bf15fe024450c844d1bc62282011c091000a008c00a811300c622c47f18889003a06bc43a80770b5e0154461826b117e021c0918899039203bc5168131179a04fc81480de827f005445f826b12e2044c7f18889003a06bc1ec81ff169221d4089807d00e645342d6944d0af904c64b88113111221d403e86cf0dd607fc18d892f0b5a1f6c588857c8247021c01180150226018c4588fe3111200740d7887500ee16bc02a88c304d622fc2138123179a1bac09f8131136504fea77813e826328ac4d78a2d002a044c4448131024a3ea45b9413f8c323c52098c9710a9600740d78875017a022c05f80968247481437885351b3e219a077c9b3113e1bac81487e5179a092492c4087914a16bc0318055118609ac45f8023003a06bc5d48afb1692021c44c81c915be2ab45d286eb20522f3406fc2490a02171c5334087803a06bc4618023002a044c5a4844d04d62bec1ca831b14961a3434588bf17522dcc4448875080648142a380df114228b4519896511de3b6c04340df884e22fc06f407780aa230c13588bf00460054089801d035e194c5a488990806109c90288b10a8e3f8c43a8889089a01dc45080df8fca3b24375886707d645f203bcb49089a21d403e8a2d146625944b888ef16e62bec52580971f8e195c18d839520ae07f4247406380aa230c13588bf00460054089801d035e))) (q (q (ReplayFast.packedGroup 6 0x2ea418283a71496002c567872900723f8c44584491ebe263c4c68991129e25944be8a09144a4c8c0028ba30ed20bac5af8a0f0552044c01b8cdb174e2bfc0958d5f03d607644478232807300b4006800101ea00ac1e8810301e203ac457402b824e002c567802d076206bc19180912012003456f8b4905c22ea41828001074e222c43a803b007200f410e805d1b6e28b45178a3312e223bc1ba849301f22d7c5078085005501765d487e515fe1bac6de8a0f005500f6048800d00020b840d7800b159e21d407a8a0f0a0900ee5d291df128100e601683b1035e21d4048800b20120b845d4800101ea003401d8adf16922b3c5078505043a00e45d3912f00ba2e8a01cc6110dd6299c358402d812240d40488039174620ec7f1802d170a21cc0058acf169211244458001001a2b7c1d38a4b060a470401e89490b9e2a3c5f4890100be263c503815b080e36046f4859d16bd017e016809110763f8c0058acf11162d242248b8510e600f40068adf00722e8c8978ba710464b84375800101ea25944b88a251c5a374c57d403d801a00e404891c116922b7c0058acf10763f8c1828ba3005a2e142248001074e03d45168a33129e25944b888ef144a38b42468afb0806208469c81e904ae08746328b1d049e22aa01cc83b1fc602440168b8510e6002c5678b490892222c000800d15be0e9c52586f700722e941708ba91d924b84182875b145a28bc5198d6b141223bc92288330926056c15885530356078c36c87fd060100e60489035190e18143b4883b1fc602440168b8510e6002c5678b490892003456f8001104623440a38b5f058625ec517402d801602445a48001001a2b7c07a802d16be00d464487690dc61d3400288bf175225ec4b385f7077e1e3a01ac091001a2b7c000802d16be00dc41d8fe316920e9c0058acf174a0b843ae887117523b2402a8db718822bec51681e9129e08940858d08805b002c5678091169220ec7f18449111600040068adf074e292c5d1802d174a21c43ab890305c22ea476483051b6e28b45178a331ad628244778a13248a20cc249815b1b0215d40d58900805b02445d1800b159e2d2441d8fe3089200040068adf074e00b4a5c8afb0a4210140fa921b060a40d2016c0911746002c5678b4910763f8c224800d15be000407a82e11752283c01681af10ea1414897821d174e00ac308807714ce2c3a015cadf1746002c567844910ea44bc5d38b5f0e52222c525807d16e62fc4184802a805b02441708ba9174620ec7f1800d15be2d24016807d17e23f746188ba6805b0034557402b818e044a006c00101ea02445a4800b159e094c00685e3007200f401a883b1fc6222c224802b16e6001445f8ba9004e00b43b880e3035e0c8c1ce887500c6017c2d681130042191c0b5923b11fe08740bd90271ade0352031c0911692000400680f504a600e401a883b1fc600f40158005005a038c0d7839d00162b3c1918771004e22fc224888b17461b3c3698ba70c8e48ec10e8239204e252c4b787e5005e258c0e59249270617da02fc091001a00e401a883b1fc62d2400080f504a600f40158005005a038c0d78875073a002c56783230ee2009c45f888b0b7e272410e8a2b2476191c561402d96e6001445f8ba900162b3c4458ba314962e940168ec90da221c40898db70b5a28b45178a3313c626e46b5892f141223bc4a88d070656096a015c091005618448c14035806a01f201ecbbd000203d41e3800b01220034002802b0bee25844788bff18da22fc5d48acf16922bec20280390a4252e41dd81af1fc6222c54280d9147218cc7134039810e0036170883b01222eb4006800b159e3f8c4458091169211249708a2d1ad63b2401c8113045a008412682f2807300347f1809117522e945c28001076e2d7a006c83b000a02445c28fe310e6002c5678b4908921dc400080f5117e2ea400680210586044c51689711c5a0eec35a86051f6a059405f84e500f5003632386eb117e02445c28fe310e61dc400080f51692002c567802718f600e47168971145a36dc006886680731dc41dd8a76801b1bac45f800b0fca00bc0aa8d36800302445a4800b159e001445f93d3000200345c280390ee222c47f1844910e600f451690711b6e3d6c16181130fca00bc34286eb02aa3d8201ec00501222b040008039016e00f45f88ba3001a2e144588fe310e6002c5678b490892507462d8b7300fa1dc41e788bf1496278c4dc8971138a25746a885cb0dd6191c329816100be2bdc433806327963a4c10e86ba80c7002c672405f9fc621cc0058acf08921dc40898e7902ca3ed42db84e5017e01ec3a581af043a241c8a68d65013d00f6048800d170a00145608001007222c47f1887300162b3c5a48449111602dca0e8c5b16e601f445f93d314961bdc5788bf700422e9c16194b915f6044c73c8a2d1456001c2028abb12ca3b9c4be89af07b61b840bf827f06a500e6048800d170a0014560800116be22fc9e98b4900162b3c5d288b10eb213c47f1888b08923b2497089ad145a2e9c6b582f30eee2804549400d8002001445f809115822d240058acf200a00ac01c8ba5005a01f45b988b11746044c1738fe30da216b476488711b6e28b44978323297209940d74001800a22c4048800115f600f403e8adf000a22fc9e98ac11692002c5678fe305ba) (ReplayFast.packedGroup 6 0x221c0788153260601f401a89470f5a1bdc0ce81dd118a041c9ec843f207e1ecc3d8894b145a25947738edb050d0336051810b006a1eb4061819c818b13542b740c383ba261a051c10b02a64c0c03e81b9006a01ec4a387ad0b5a06749618083267e09249ec88b5061a03c4084903f145a26e40618219130e0cbc21186530d82383433986b704223dd4687808d275217242e6828d097e1c9437380a3115617f406240c3a07e28cc47785ad111a28ac2338a2d12e225943d887b3063603bc0ca8c01139216e476d801904ca236c1a888d7126e064412a80cd0186286a085d2c3028e2cc442c8153260601f40dc803500f6251c0418443021608640aa8405267e09249ec86f7033a1ecc3d88283116a0c3421f903f129628b44b28ee71dba0a1e8308352850722d4078418983c20a0a085c03504ea00d40c4810a85070494105410b83722cc40418443028e21640a9930300fa00d403d87ad27b206743d987b1116a0c34078903f145a28ac51989711dce25f4477828302e200bc36c815d021607740f088991d06082a141c1b91662020c2218147128e02141168305240624a4511815b0926363c47a893711ae030ca764153806a054c0c4c8c50339054e9618083050606e401a807b0f5a4f640ce88b50cde0c340788109207e28b44b882870bb2136496982830f5a4b0c0ce80350cde01ec45a830d27b203c4084903f145a25940dc808312e20a1c2ec84d9146623bc515897d110e1ec43d986f7043205540ca8f8b011a226410c894708064814247848d01b20d2c182815303110a1e337860f0c3a01ac03195251a7a2cc44c38218850b23240ce4283806a09d60ce88c50491057e055815f1dc502461b4836d041e02420d7c3af21ae06ba018c6e30ed609d4878823f15561c7c40b84b1189a11dc05580310721009626d80251cd109fe11f922e84fb252c10e902284ef100c20295a7043109d63748e00802b0b6c00a42739bca0cd40b5c16b072109c64808264820f100c083426d86321e3a0d3c1a7056d09ae3c7802e84cb1ecc3d888f4820f22640ce4057820e26d200ec057003a06a20f9c42321da3294ac3836906da0eb436540d581361bdc06a83a31db635e47df88f50dfa35242e541d583e6075447f4263842e4fbc089425f9da237cca21820a84af1bbc37680a4849f08640dc81550636472a126c33508462d5a124c07b27b21ebc02a42399bae086211ac9011b0108ce36c87f918d108b60dc839b010908a66218a54844f284c6b688c680871d6412f40418082010a0e4c0f9039108960258e86804303fc010415782ae037a110c69d0e05011e0238bc6801f18b4007421f8c5a1c62008c62d0021086e3168540829718b40a541138c9e044a10bc6490225082e3258112828b051408940b98172044a0ffc539022504de09b8112827b04f408941438286044a0fec665022507ee299811283e71a9408941eb8d36044a0f1c6970225078634a811283bf198408941dd8cbe044a0ecc65d0225075e29e811283ab1a8408941d38a5e044a0e8c53f0225072e29b811282fb1bb4009850102f9010e2aa80428393121494a411d88b604720e2c86906bd07064368c74837f16b440941bd81f24432003c5ad000d03962d980e48377299418b406181f201820a4c67d0291014e3d88052836f21cc57241b385ee0a4a00cc019062906be1d78c9c8353118c68141a591122caa0d1c4230cd906861e293e483372224752401b803635f20cbcc43268d00ee19b803a832b21d48a641918036102a0c2c3351831060e3718bd28303203454b40a98dd202a20bfc6eb08c105de375823482db0ee40b641718dc647720b6c0e102e103ce8f780f302d905d6326811282e308fc910838f10ca02ac28092590346180a0b7c0e114aa2cbc621823b1ac205b417782f710ca02ac25b87aa82db03841dc838c82d71b9c37480e68003000478e415f8002089a0aec0010341055e00082d682ab00049f6414d8002502208cc0010231051e00083e2827f000453e413380023d1a098c0011a7d04b60009364824f00049a0412380023032090c001217d043e000909c82170004aa0410980023eda081c001275503e6000930681e300049b440ef80024c82075c0011ccd038e000931281bf000498240d980024d2a06ac001262d03160008452816f000497540a780024b3a050c0010c45027e000920c813300048ba40978002098a049c0011f59024600083d4810f00041eb408580022ba2041c00116a5020600088d280f700045e4407780022da2036c0010c5101ae0008b8e80d30004313406380022b2a02fc0010f050176000877a80ab00045db403d80021e1201dc0e919dd00e60aa8746806b00045d5402f80022f02016c001164247a45a9402b8002082a010c7a5043e1e8a006c00114ae2cec5e4812f02560c1a005c001171e3eb46ac4001a65a0002002c3231122389c1ed81d311ba266413e890480030014458802d001a0ec40d7809105c22ea40058acf000203d40158b851c5a25c40028a2d12ea24cc065887b20123f8c4458a8517e60b0c9708e790fca1bac4b4888110fe34b40178c5b254634ba006c09100562e141708ba9001a2b7c5a4800b159e2bec41d8fe310e601545d682dd1de22e9403e852100da008473c402b806a00b4006800101ea00ac1e8837101222bec56f8b4905c2)) (q (ReplayFast.packedGroup 6 0x4874122821d06f6180a080c1d70f45033606681d701af078c10b40a3a46a02bc6884099827a044a02dcc4309be02d486188fe80631eb401a80a3267e09240ce8031260619bc45a830d1132026406b81010c1e45ec5b092dd1e32065ca01805b09bd040601788c9010610fc03d88870cde4f6403580770eb2362c2788c150b5228bc22492d70f8a2cc43428335240a109c10b820b03a607ec0a18c49028a02a447f40d78f5a00d4051933f04920674018930300f602643378899080622d44648083061a10fc06b806b27b20214182802f0eb622d41868887128e01dc02f8d8b09e229a44fa8c150b52018c4778a2f089e11441068495036e24040d6826481af2324337860f22f64b7478c815e813322d433788990132088403480a681331b8c39480d7010a02643b5921d00f1035e44c8253014f1b8c9388dd725ba3b3414c4069a1e2373c01940378c0a183c08540318f5a00d4051933f033a01ec9ec803700d616ac01880a7116a2324041830d110e00bc3f386d90b7601f41b8806901ae2cc4061821900ee181c5f784f10eb2337c014cdb513da16a478980290d2226dc227831f06423fb4260813e81af00bc3f380a700d636dc5168d6b17de01da034c035267e067403d93d9006e01ac01888b5061a00bc3f386870f8a28b44e2906d00ed00c60ce8035116a1eb4051933f0492067401b803100f201a406b92dd0dc6375c32040d78dc6135453f40798dc62aac3b5933b0e3d01a699f830d087e00dc06f806b0f5a00d40518249033a01dc30386e30b7601f403487250e3e07a43a8876b010a0c349ec88c9010601e40ee889925a6481405b4079860a1f145138a2d129e271466d8b4100c6145415b825d07420862034d33f006e037c051824900621b8c2dd807d26762aac034405983ba01940898867113207ac5534031833a00d445a87ad01464cfc1248035033a00dc01840578b7601f432b812b00ae1712018c0df27b2016c1b8805900621b8c2dd807d00d337946eb80b680cb077410b40318dc600c43b5827e80b301ac03b86070ae201642d585bb00fa01ec01780a70db21f9c5f784f10eb227cc60a8dcd126628bc34288b5061a44a401481dd01ea232444c80690106491c6db86cd1662168490240298fce1b643ac84f11b9a2fbc4f989330bda062c60a8a2f110e300c03c88c90052252404140378b764cfc124819d27b2028c01a807b0f5a019434e80d71dfe00dc555802f0fce37942fd8603166222d418680e302024d14392820f04060864073831d03fe23240ae93910105040699f80350cfe1b242cb4037810a01ec01a80a3267e09240ce806501ae1a742dd93d90f621eb403b88b502d6040425f934502b6046410c822f017e03840318037041a026c0938aec845f1a74301420d874e09da0adc5ad042d04662dd88b5061a10fc03e807b1192261c0418b311bae056a080c077010a3bfc2dd87ad02321c7c0f4805f0c0602fc0708063006e049c11c83a50136040449089631a8e0d2a0b5c077010a1a7477f85bb00fa38340b5811903d2084410c8b2f1bca180c0318127166202fc01b83a501360c7478d416b83ba16b43398e0d0ca64f6403b87650d3a3bfc2b885e30b7601f44a384bf268a136c2528b2f1bca17ec031812715aa2cc435f85c50b2e26ec4df867f134e25ac3948f3b09f6266c2068219065a0844907410d8b7601f4329903303b9035e2dd93d909ca140c27e802f116a01dc3ac830d01ae11044d640d7a7b201dc0178759061a29244f989a901c602ac2b8805b0f5a035c042805f151a018c0938f3b097e046438f824b02d5035e9ec80770eb20c345248c15145e27cc49389ed12c6221c2f1807d06e2251c1148063024e16441d983ad010608644a485a908a2240448282651236035a032d33f0492067405180350f5a22d412a8065021a29e4117867f09be169402f80130e4a09a41338261041a37941c782a101d20be447f410d845e04320dfd0b104e9043688989b080cb095499f80350146067445a830d087e09249ec807b00ee09cc04288c901060a141418065165e018a032c03501464cfc0ce88b501c600bc9ec83050eca0954186843f0bc616ec03e807b0f621ecc4a3860d074e00dc086844f08a208cc5038a2d106638d42cd80650d2606fc46d42338c1a248c6b58f0b046609c2086c0370c1a1d944d6908f09de13ac516802b210604320adc30d07b211240ad428586320cb419a8b2f04322cc40318f5f080a29ac4c74283a67e1e3c1244273916a0c345558b2f01c609cc13bc8c9010509d65c9838a84e701dc555802f0eb2221c1398a2d1b6e227c59886851dfe3792139c0630b7625946b58d05043a06bc10c827504e62cc213ac2772371095699f80350146067445a830d087e16ec03e807b27b21ec412484411822105c6e78b310106095403b8275005e423c51689651ad6056c3ac8d05165e09dc10e8063035e46e410c41af841e0eb499e415b861a00bc8478a3311de01dc9ec85a909de038c4a38085060a017c05b81af00c60e9c249815b03560c0213ac6e30e9e242c6a18f33192d095622088b527b20c3427280770b5200bc117c501045d077e0a2820a83b32634246419182c201120a9c6ed0a0212f2085c0e500d503360ec81df0099028e01a8285006a09d40dc80cd04320c6c0aa80a3177a0424041807b061a) (ReplayFast.packedGroup 6 0x7401b813300aa108c598843300f601dc013813100a222d403593d9006201ec1968083061a037c21f84491b6e0c0c8978a2d010a278c6b583ad0e0209dc0f4906e80a3009c01b805508462cc400193d9065a020c8bd860f0bb20cf41b081f11eee22d4186819f04c611241408084806f000c21187d709b20ad441f85de803b01440998055116a0c3421f93d9006201ec098805d01be007459884491b6e0c0c8978a2d006e021200ec055116a0c3421f807b110e4f641ee801d010a14a48978a05088227e4a6f90ec803b22d419683ad050e507c100836904aa3a0400e80110205017645a830d006201ec8bd860f0166176425f805d166211241818fdd010a0a1ca0f820103e2013202ec587130d014645a830d087e4f6401895a7010a01dc3b28d57140e253c66d81e907d2482a01bc9e31b42507a000c0352126018c0008035116a0424186866f006e06e403b800b01662424211800300a201ac04980cb1f6a072c13140518c1e29ec0f8400b80ee22d4186866f22f601ac04980cb1f6a3e2c2ef86b91eee085a000c00100ce0c32000c03100f600dc02a81b90106000407c844d110e4f249ec843f207e33c41818a2d145628cc4f18971138a27e46278051212619bc13d851f0372113407c806300ba01ac60d80cb10c2051c193832506f2108c5cd82d9024a002c3428687042d002e03580cb128e17c400584f91ab606ac0c7405d806201ec02a860f0bb212fc0988a8680a34f2402840378cfa017418680371e4e1f0c0a482090846000c19e81c703e1017633e88b502920c3c0d180b319224b4c44c84d9107d00de03d803727b206e404180f9089a40fc51689711ad60144849807700c601740358c1b17de0c64135405d8cfa45ec30780b30bb2324435e40519136020201bc7cd0cfa4b4c0a4830f1132012402583651c45008e2248fb480030a140418183065a0e4c00080bf00460f8407682c7006e44dc1c64037804602c414280ed07c20b1c7078f3500d610d4001824d01ea020c0c18001017e0cb41b8834104a608041d485df12f2134c48c806f0116034c0bd814b177a01b2011c083050a0cb41c98063074e0214143802300060134059836880470e4c1428063065a00dc1b48423004500de0248393050a020c03183a7010a0a1c707832d00a20d9c10081f1050a020c03183a7010a0a1c707890900f6060c00080bf248600bc02a839300ee1d5402e87d301ce2ef41868081006e040a073c06300472cc45de802280cf22d401a405d850a020c1d38a3b01090146142808300c60e9c04282871c1e060c00080bf065a0e4c02e80510baa33cc0f8405d88460cf41c982850106018c1d380850306000405f9243050e0cb46f880bf071641a4013805d04f10146142808300c60e9c04282871c1e0e4c2ec8183000202fc1968067071a08dc02884bb0ade1b2401a40679ba60a12011c083074e02141428183061a1124011806b00ce039a011c30d00ee0a140418183000202fc1d38085248600bc07d802300d9060e0d38063074e0214a98820f2b4e1c3c0598e1d000500065de8083050a0cb41c9800100d6019c43380e7010a060c25783a701c2018a073c1fd050a0cb41c991bb004e066c211800304de177c1288f7709a6039c10b838d04760752137c32d067a098c0cf81fb00a1066e142832d10ce0e4c1b48255113202cc25a87d30bb2183c0404067850a020c1968393033602cc0588063004e0e9c04282871c1e09bc2118f7d00ce0d9c48482551fc20074008428788665462137c083050a066c0588063074e0214059832d072609bc1b395190402013414381f084df020c142819b0162018c1d380850726000c19e826f0bb20a1e3078034833f08dc0cf914084df0cb42ea84d303e2164411b819f871a09bc0cf82e908fd066e196839326b60da41638423000610d47078f350bb6177c03184d3074e0214128859101ce368c0a5808a80030c3402a8083050a0cb41c985e310e601b434380010c0a00d4096866f16160f84058824d01da178451b80850d962cc40018f771eb615ac4628a2f0a864f64504807b087e14a2000c5e3065a066c7da844108922cc4211824d1b2643b41b483672112059c36584e724862424000406d861a21cc2f1805501060e4c0fe8287016602c403183a7010a01b446293d902062cc413184490a3e33c403d89090396000a081c0b303fa108ca5980c304aa01342b084d324be085a036c0b103fa01b40818f7704c6044ca598ea7130d0a1e0fe85db0bbe3ddc10b86b900690a16016909300690a0e1168082836f21cc34781b684ef00048e3802e84eb1b443f78c6884e7100c902848d091e151c0d6c1ad1acd09c61348f2d0226082c2ae925e84d3176c2ef86b90aba085a133c04d1c1e176c0b9889884cb373c9d6426183fa2424793816704bb3ddc2ef41d783ae085a111c457150a241c51686d512e2311c2ad822302d509569e5921300a1092e0e587a88493074437887a282ab06740aa8034848b1b8c6d6415591920552119c61720520022117d40d11fe07ac10b40cd83ae011c066420d8fea0a92080c6eb101e0402101c7a303960132004cc43001106de27685ee832f1a742a8417791fe0a540bb418b93c226dc20a8eee82d70344067813e82bf166c3f98d99036d056e36887ed1d2d04ae0e881128233159c05a410b8a06)))) (q (q (q (ReplayFast.packedGroup 6 0x2d842ec800117ca2a3407084b111fe02ac0528241286e0bbc00980a3230e081c0f3401380160044000866f0c1e17645f284b101562d8454688ff22f6029412094371d7e03cc2d2803d04ae395a000c01122f619bc30785d900162d8400091b500263c6401380ab0d9a276c621869d003a137c96e9402803b1b8c1238069010e0e341c485f904c9004e000800b002245ec3078b61236a004c0a680810cde176425f808d004e04c4366868501060c349ec821900aa018c598888907460c7420284492396259c4b08963185a31b44c688a3109e123442888250dfd004e8bd8f2d0cde183c2ec8b61066a379401384b522021b340248c4322b63e9c209846d0e7e2c4c37a401180020864186808301be002c337801116620c7444584050892004c025861d22923f4c0d885d901560294057870d013e1c6c91a81e704f60a3c1ed803713060072025cb31089201ac10c93d900ee04b4031804b0d0e0edc0b28ef1005e1394555808480972cc42248219080a222c03593d900ee012c5168a2b146625f447780d91ebe0494042811304163e5c3428aab005e1d643f68f7a8097112444593d91b6e228c21f87ed0d0a1f0c793802f03ae01e4053401381062cc4224800104321014445831d00d619bc0a680130c3a3f4c2ec80af1eee098c83890fb14561b3c099897d17f60a7a009c055000205340418b3108920864202888b063a01ac9ec8077025a018c1d180130b66059483890fb0192023c66f84e914661b5c09f88ef1f29004e000806d00260142008c06b27b20c3403b866f00220d14017805b025a4654049401180d64f6418680770cde053402a80110c3a3f4c2ec80af00e612fc01787ed23fe13c43d68031044e226482a80cb2409004602a8131029a01ac10c93d9061a01dc06f812d00c600448ca88890d0e16cc0178cdf16ce2e0c6f2803100f61bbc3768d4d24b651ec0378a2d09860bfc6d5813e802319bc045804b1132386c008405b8c3a016a049c66f01163c9c44c8093016304f4648409981ba170a039c2571bc901b6337800100e60264705843717f60af406985df24be01b204cc17302d2177c7bb811280e719bc0398f7704c202c2039c263042e1ae42ed404b8cde022c04c8908802719bc00086b90166024a008c3350022012c2b585df1e5a456c7454011866a013415f83ff030a06a479690ab0022004a005c8b5118a002a006cc6d0fca0182005c00b0c3a03c400081550cde020c0dc8109061a086400680731662033c0358f351d7202bc4848bfb086e382c15e80d322921b943d284810f521f9410d81890855033e00082190106002c084830d0cde0554078861d037200340398b3127b201dc06780010cde3c9c70587c30dca452437b840511160c6c30e81551fa606c4133808d014a1d4414787a50fca01844a58a2d145628cc4b28d6b12fa23bc1a7834b07b63d7c4248cd71275033e10c8b31080a0c6c0a6861d0cde3f4c2ec808d1eee0d3c131894312c101ce30e866f184a01cc0358f350b5e0292039c1b90106187400081550cde016c30e866f184a086418d894701ea16ec0a68055045624245fd8403240a032c44490710d0e43ec5168a330af21b544b288ef019e01cc1a78159091d003618d93d9128e01ec018843f110e40fc181894b145a28ac519896513f223bc82b80d7006e2cc42dc84050856061c83082df001a04bc548823081af4f6403d903f145a278c21f80310606035c75c805b097e04c4543805481af4f6403d903f145a25c41ba8887087e28ac018830300d616d402d93d9207e28bc5048a2d12e2278c4438077026201540af82e303b605aa069cf7722021ea2065c1cb04d24374052405b8bb206c426c8717240d014633785d91f163cb4028400b918a03c4337800102120c34005917b0c1e020479685d91112032c78c84d900b6034c79386e50f86035c13340d38432018c0dc808300f600c4069843f060623a202dc0010432020c201840500b62cc2065c5d911120234000821927b2018c0dc8083128e05540a6805501962264201817311d2093c89e81a50b9e258c26e898d04e6382a065d0a909621442005c001043206e418d93d900c601dc041866f025a01ac69e80cb12de25cc4ba89711f6a258c4be89a71266263c51681b7207e01ec0058f270dca1f0c201808b1662222c1ed8dd11b6d002e000821903720c6c9ec80770106251c0aa814d026201540058403091e0d3c03380fd09961472005c055000208640dc80830cde242404c800b16620234202824e81af0af43d484810435034e3078989037a08843428b1a80b719bc30785d909b23c6406d854b055e1e3c720805a8167085c796825c8133026409e8f770163497c10540938416014492f408b8cde09c490240818cde45ec0f0806d9e5a082a00ac015189d019e246848f00bb06ac0d64037806e176a028c1131da2082a007c28d03ca06a4007403784c6097c2ec40278ac606ea00ec01d169e2d1440a8b50803b00745c58b8d22322cb200ec68720e23d6c9d388151671004e0ff80d68003000400e80130846000c44b8bbd061a00d44628027286601ac9ec807700c630c401783b70396098c1344027865a0a8c8bd40138002007419680350cde22644848f270f961f24059836d06d20eb410a80132155007600e866f0069007601a90930106000401a80632792) (ReplayFast.packedGroup 6 0xcbc211807f20e228b44f189b91aa2172c329808d113201441b6407f88460cbc0ee8031121207ac0f1813d181d01ee30b86e5268a13543d1940d28764374a778c430b26180203cc59d0aae20d2039c1dd00b6072c969406f83c200c2036c32d075a083c155404b8096261a026ce0d03c2016c10581cb027a0132034c811101e06fc47f8c45010e03a4693406583c2077402d820b1e7e30a40e8808880bb0cd421181f30f8e2422024c811101e01240f588fe80a71e3c122835b042500c60ee86eb00921b7c01840499022203c47f814302ea072c3c992068087222c54d403f8b5a133c7c140378d223d6c54d403397f6080a018c1dd00ca072c0e89205009a077c09e85a280571b943e180cd03ba00a411781cb2409005603d8015061900a60ee8898804f0cb41d782b718a60e2c33987d70b42526429680c4802b005401393d90fd200a401580f901c6020c0188077166200cc04287651aae28344778f5f047100ae0148015004e4f643f48001010601dc5988db7089228b45158a2f12ca25c46b58a09006e1d643b2802f010a00cc0154037966200c442c8d57010a00ac019802f0246363401b821d09ca0c7459781af043100ce371876b21e200cc17b827e80572cc4018885900fa051c0dc8037005e00ac0f4820f043205546c4403793f20574548851f00b500ae371876b021633f417a4029802a009c9ec87e910b2000406f8083006201dc598930300d636dc2d58607145e337c504802926a20212014c07700d6037c3f48083166236dc5168d6b17de00bc4e280012606181c2248029155613947cb8f6302ca1a1403240298ed61b8c3f48083166236dc516897100024c0c03e8147037201b460d8bdb02e2018c2b58192804f005442c800100fa04c49ec8083006201dc1868b31260600dc0878055089210fc7ee8a87010a277c4f38c6d13ee23b481f80611a1a4394071851f02da049c6aa862f00b500560008029006201ec03b830d27b210fc44380150092009c01587590eca00bc042878f06320cd42a58155021206e4280827c80570c3401580f9068a038a015c21900f60c3421f93d900ee00c40418947007e0cd40158a07140a280c6b58c6d034a1e3c017804302b900ae19a843f27b201dc03d80311e8220b44178f291aae02143c7802b07260e8c54e822900c500ae017807727b2166c98185ad00f6221c21f807d00a628b451589b91ad600ac0ae8d8d039a13ac28685130032172a029d3030b5a01dc4a3807d1142069422084871ace00cc8f78657013a00bc09381c10b9235ec021403f84324c0c2d6830d110e020c4a3807d02aa04240dc903f063628b45158a2f146631b40ae894b12ca25c42338a0911de014c76d90571ca2355c82588f8804f01dc19780270eb209aa013c32f004e1e3c0714027865e108c186888700ee020c00080272b4e02146ab8a071406253c63688a10882364c19c958700c62b6c82d4027a60616b418680770106251c03e8109207e28b45178c6d1372248c5048053105a20bc6ab859b010a442c093802d00c6024402e808d020a145c2e54015861a10fc000930327b201dc03d8031010600a41ec807d0262043c02a81331fba2a1c04289df13c227dc50289851e52147c013821900b616b401f8063002a03e40b680e2802b2a1c4f08a0513be27dc63688871f9e0c7c00a405b83c20192013c07b27b201541868887087e00c4098800100fa4c0c0878a8713be27dc627827b130a279c4768c6d01063f740428029004e43b42d68441207e213c07c862f0302049c2e240518f5a07a4777400f9132383433a800e809307840ee80691132085c1059205084e0fb41f793450286074c0fd878f11fe077c37480a900be45fa013c32f084600a400081e103ba030c10b820b0ac201443ef82250592561c1b38617004d00a6000807d01be016c018807b00d64f6498180770c0e0c3444385ab19be01b402480290eb20d14017406d8b560c343f488870432020c4a38155021206e4450831b145a28ac5178a330b6a26e44b28971138a119c50488ef02c6415c8218c010afe05ac2a782d5106100a618693d900ee01ac00093030c0e01ec44385ab19be00c402d821901be01f4014815500d900a618693d900ee01ac00093030c0e01ec44385ab19be1fa402d82190106037c03e837100de00bc36c8d8b09e200a2037c345009101b618687e9110e020c08481b911420c6c5168a2b145e16d44b8846714123004728816a80d3324409e820a80b7012406f800108460cbc0418077061a01ac9ec843f00b61d443ac8765182e00bc04281a12b4e05c40488c9102ce3f8202dc0772606181c03d805b005e03942788051278616a202dc077260616ac03d88870c0e337c018894700fa016c3e2868716ca28b4636800728f602144e280531ace068483e806280b701ec44380310846030c02887d91d023294895844100fe0212028c0b10185012e706810d04224332024c001006d00566a6903f0fd215dc0c68014806f04c406f807d01060154018807b00ee0c34099806b27b24c0c09088871a4610fc0af85ab0c0e496c07589e713c2201c348816111da281464f402787ba108c44c8001004e04443668567016a16140324027a1c253040ef401d92fa3a6a009c4451f2900463db8d3480171bc429a87a2800300d445a88c5001619bc008917b0c1e)) (q (ReplayFast.packedGroup 6 0x25f417d81d88007008400280150002003430281270026007c0058002803f1bac44c86b70486219a009c0310f962fec70684350f8e02b40da81790026007c01e817d0236066410f942e80274cd4a78937927950036010800500aa0004981810f02624f6403b8015006630c40188b31061a010c37580012606020c4a3807d01e2051c0dc803711324b4c2018433002602141418305144600e4006898a802716b40218253002600b430b800b832e002c408800880171bac00586b080271ca401c87e5129601845168a33137225c449788ef0b961b5c36a801300ea08c201cc6eb0f4a09ec78083db0e9e25fc4be84e5134a26345158519091a209c45040378b5a194c70685c51f3e26d436b86d518da265445085cf129206943f2813f143e04bc6644033802a0014018802100024c0c03e8bfb126a10d461887ad0b5a2cc418680430dd61ca402a810f02624f6403b8083128e03c40a381b9006600f40428283060a072408e80c7009e1f944b881170e9100ce3758c29279614040a9879326021d3c04b80c1043a0dbc04685cb136e00b44b790268063077402d81e100e64b4410581d101722fea010c0150e52001402a80012606043c09893d9061a01dc041807d00de117410c801b01e206e40aa80190c0a049c3068021032e08ca010c31b00de22249ec87ad17f606d40108085060a3b4c08e89e3009d00863e58e0d0dd6065c08c86cd188608f45338bcc80371bac00083350062006c034902901fe008462183fb022a481421380bd0016332a018c46d1822203c281820502fd006610c85ad061a22244a380f10372055418d80191f9e273c4318931125e3e7c3dc87b70d1a1a2c4b588ed145a195c06a8d671292013a00cc31b0b5a222436b86d5003231b45ff80170b9e25240d28c01210a01c409f40198daa1b5c2d689b5131625842e5803f20ae006200bc88918da2ffc2e78949034a07bc0ca400580aa0004981810f02624f6418680770106251c00a807d01be01ac2d58607000a110408484510892113c59883351caa383402e8219002e00bc3f686d1238e4aec4f6889d13c226dc4e48023a96a317a00bc6070b5604c4375803111121a1c66f89010036008c3e287e50f463e5c00b8038804728b400389e3137200fc262401b8dd60cd45fd8c2b1c660fec1fc813502721e5414b88ff09fe1d1c00bc0971cda00f2002c001260601dc03586070b56015408793d9061a251c03e8005005e1fb424b91c7233a27b43dc87b7136e35440c885ca800b0004981807700d6181c2d580df00aa043c09893d9061a020c4a3801500fa01440218b3119be005c83880230d0e0594516805709d2278c4dc85cb007e01c400282191b560122002cb3100d64c0c30380230b5601f48388a2d1372172c038808d1aa2194c02a803f146623bc4f1816509d2006c44c8403186241c4515897d1662251c0a381b921f60344002401b86821eb444a86ff1dde1b5c0f481ed00360dbc1c982b2802f000403e801500ee0c349ec93030262043c02a80df00d6014459886eb0066086405b8187002e00dc077805900f100de02087b70f72000403e8077061a4c0c06f806b00a22cc40418219080a0c7402186070b56251c7f38037013a01147cf4041802e000403e8077061a4c0c06f806b00a22cc410c831d0086181c2d58fcf006e03bc0c58079145602ac45087e5049100de00b800100fa01dc186930301be01ac0288b3101060864202831d0dd6181c2d58fe7013a010401b80598156074402c4017802e000403e8077061a4c0c06f806b00a22cc410c831d03ba010c2d580830f5a2fec7e7815102d2010403f8079006d01fe09580aa802f000403e8077061a4c0c06f806b00a2020c00b802880f3020c1c983a301de4884715809900c500de59880830432101418e807700d6181c2d580df061a3fa47f38063013a010411f83b9244202641c440179662086418e81dd0086181c2d589470f0e1eb45fd8fcf0dae1b5400b8eef038a277c04a8c6d11b2228401b820c802f16ac0218b3104320c747e786d50dae101430381f7002e062c1a48a2b0b96228401b8949136a083447889571f45005e0a88b3104320c7430385ab128e3fa403181b500f216747f3808d012a05e446c812511e6036400b901f12fd01e600c80451df1010636a86d71662086420285ab0c0e010c66f894703720554526808111ee277c4da89a111ae354402084c480670774000807d00ee4f649818131021e015403580511662010c375808300f2100c44a8003086a10cc08081cb049600cca06827b0fca23fc6db81eb145605d44be812507bd01e60ee800100fa01dc9ec93030262043c02a806b00a2010c01489090f5a054403f8c311662021409d8083060a16ac3038cdf028e06e414181c91f9e1b5c36a822302d61a442ad820d12de25cc4e68e4d141201e432c407f9862094c2d586070086337c5988083028e06e47e786d70102277c4c58eef03d201fc060802d0565020636a86d71662010c6368bff006e2524482816b06aa2fb48d3407f84a605441a081e9003607e4060859d127a018c70b8b830419014630385ab128e014410c8031111241c43438165145a001c27489e3137227146d585cb007e16dc024c8d7098900c637581dd006201240f581e30dbe00cc47f8427027a0a5c72087ab03a2152a028c6070b56) (ReplayFast.packedGroup 5 0x181c2d580df0dca1f0c9ec830d00fa00140218a930ea21dac05b8085060a001c83881651f6a28b45178a33017e26e44a789a5141223bc00492db0b96194c0468f270806124424680f7072602840314009810a0c1437287c3097e14347448e591bd220cc1538e0d0fca444403192ed004e08b2003cb3103ba040401492d3080610d421981cb04960a6c0bb827b03d6437c0ba81b9231e0a7466740058c0e16ac3e1802b111241c434381651f6a28b45178a33000e139427489b9141223bc0258219000a4b6c3298655020e00245558e9d0109002610c9071146623bc51689c512e225947da86871112251c0dc81550636273c85b80d120ae073c2bf40058dca1f0c25f850f0a1a34ac1228a1d010a1e9418295a08007000498193d9061a01dc0418947002a01f4098810f00aa0014001844102121144224844f16620cd472a8e0d009a017444482190036038c01787ed0012002c30280bb024d002e3f685ad1112002c0ad91e50d16195c11a400b8da20c7c1908c5d197627b44f089b7004500263688cd91fa213bc275831f064204fa001c00500aa0004981810f02624f6418680770106251c00a807d0006038c01787ed0016086400781dd03c2082c092842b16620024006400f8da21fb444485ad114228b45178a3313c626e46b5892f141223bc62f891d06420d1c0fa825b0b9900360ee805b009a078410581d703a21094148814311fe05142a583f905ee5002005c055000600bc36893d9061a1fb4071800500024c0c087813100ee020c4a3801500fa002c0218b31114228b451989e31ad623bc6f38c5f0022247450982750f5a1ee40f481c3043a13ac03985ad125e051c195915d267a2374031839311f21024033400b81c6000403e832f084600240618987001e3834360829117360bb4378942f028100263f687ad0f96379c02689df111232ba001c00500aa0004981810f02624f6418680770106005403e87290042010c598800304320c74202800b0026005c0068605024e065c0b781b9080a0c743758009023e204400e401796620864202831d016e308c0424013880a0c740ee81e104160494991897f12fa25945128d1d010a018c30b816f023e06e2005c0211662020c0018219080a0c7418680430e52001402a80012606043c09893d900ee251c00a807d0f5a1f2c5fd8fd71c1a0214005800d0c0a049c0cb81b502de046407881b902aa1b347e8868518861b5c36a8d73059e005c1188961012a093a005c01504322cc418680430016020a006c2190b5a00640b7806301360e8c7f3400b8f9638345fd840500b601940f0820b03ae074423d8155024a04dc05c932326f6))) (q (q (ReplayFast.packedGroup 4 0x100c21983db0536051c406806c8013000400a8083061a000c00280e3000e01ac9ec802f0fda1b943e1802b1112002410c800d001628b44508de50211003670686c10d6e011c8bc85fa801725944dc9303005616b43e1807d1e4e041c902800b097e01ec0938f7f00c5002e3728d2b03d2361c6f281b880130cbc211898704b20bb2003d3d9005e1fb403b87590f864c0c4a3807d0b56181c8ca84f1005600a40218a931662100c66f8db500be11246db869104a636745168a2b1e2627146b5897d06161b6c2f6873307b630dc16c8128800b005400187c300024c0c9ec830d010601f4002800715262cc43b58449010a0c140048219016e0c742028f5f0742263c90d896503d23da46958063004a185c0ab400995261dac04280430dca1f0c004934500163c9c360801e801750343d1880f11fe1ea413d87e516621124201843321be0a6c0dc803b072612344c6898b12fa31b41ed8855114100263e18d2b1d1239640298e0d1e4d001e000845d00124d1400383450211002637287c30f52011c706878f07d63c9a003c02b0dca1f0c695871f048a3d3c50e84810f4a1cf400386730d82299c10d40078f8634ac1228219010602141d0830503d2000403e810704da486a002c01500060c340418001000a04242248b6716610016981807700d6) (ReplayFast.packedGroup 2 0x2c10c831d080a34741ed806304f605bc3d481b9268a0bc46c3400b800a038c9ec830d005e1fb40418009166236dc515897d145a26e4224800300020054549805f0086001c03586e50f864c0c03e8073041e16b469584bf268a1e8c0d9800b1e4e194c70685c50b9a053c093400b8f861b943d4827b1662)) (q (ReplayFast.packedGroup 1 0x47d401a88b5006a2314000807d002a020c18693d92606000c3e186e5000a038c01787ed000e01ac004804315262cc402f84491b6e28b4515896512fa) (ReplayFast.packedGroup 0 0x33a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h48 h60 h62 h100 h105 h122 h123 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3823,Z873,Z873⟩,(R Z1480 u125 125),(R Z2221 u123 123)⟩,⟨⟨(R u65 Z399 65),(R u128 Z3097 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1019,Z3966,Z1019,Z1019⟩,Z1585,Z2379⟩,⟨⟨Z551,Z3382,Z551,Z551⟩,⟨Z1176,Z4058,Z1176,Z1176⟩,Z1786,Z2563⟩,⟨⟨(R u7 Z694 7),Z3594,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1356,Z4122,Z1356,Z1356⟩,(R u7 Z1977 7),(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2857,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3866,Z902,Z902⟩,Z1513,Z2268⟩,⟨⟨Z443,(R Z3233 u64 64),Z443,Z443⟩,⟨(R Z1055 u69 69),(R Z3999 u48 48),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u128 Z1632 128),Z2419⟩,⟨⟨Z578,Z3433,Z578,Z578⟩,⟨(R u57 Z1226 57),(R Z4074 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1855,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3652,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1386,Z4139,Z1386,Z1386⟩,Z2039,Z2745⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u128 Z2903 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z935,Z3914,Z935,Z935⟩,Z1534,Z2304⟩,⟨⟨Z475,(R u128 Z3302 128),Z475,Z475⟩,⟨(R u70 Z1095 70),(R Z4024 u48 48),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1695,(R u128 Z2473 128)⟩,⟨⟨Z619,Z3495,Z619,Z619⟩,⟨Z1269,(R Z4090 u100 100),Z1269,Z1269⟩,(R Z1900 u69 69),Z2632⟩,⟨⟨Z792,Z3716,Z792,Z792⟩,⟨Z1413,(R Z4155 u60 60),Z1413,Z1413⟩,Z2136,Z2783⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z981,Z3939,Z981,Z981⟩,Z1562,Z2359⟩,⟨⟨Z510,Z3325,Z510,Z510⟩,⟨(R u7 Z1129 7),Z4041,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z651 6),Z3563,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1307,(R Z4106 u100 100),Z1307,Z1307⟩,(R u70 Z1941 70),Z2660⟩,⟨⟨(R u65 Z834 65),Z3776,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1453,(R Z2169 u122 122),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3829,Z880,Z880⟩,Z1484,Z2227⟩,⟨⟨(R u65 Z411 65),(R u57 Z3117 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1032,(R Z3973 u60 60),Z1032,Z1032⟩,Z1595,Z2395⟩,⟨⟨Z556,Z3388,Z556,Z556⟩,⟨Z1190,Z4062,Z1190,Z1190⟩,(R Z1796 u100 100),Z2567⟩,⟨⟨(R u7 Z703 7),Z3613,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1370 u123 123),Z4126,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1993 71),Z2721⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2871,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z3881,Z911,Z911⟩,Z1518,(R Z2274 u100 100)⟩,⟨⟨Z454,Z3237,Z454,Z454⟩,⟨(R u6 Z1063 6),(R Z4011 u62 62),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨Z586,Z3439,Z586,Z586⟩,⟨(R u57 Z1234 57),(R Z4078 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2594⟩,⟨⟨Z742,Z3658,Z742,Z742⟩,⟨(R Z1399 u60 60),(R Z4143 u48 48),(R Z1399 u60 60),(R Z1399 u60 60)⟩,(R Z2063 u100 100),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2916 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z945,Z3920,Z945,Z945⟩,Z1538,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z481,(R u128 Z3306 128),Z481,Z481⟩,⟨(R u70 Z1102 70),Z4028,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1704,(R u128 Z2478 128)⟩,⟨⟨(R Z628 u69 69),Z3505,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1283,(R Z4094 u48 48),Z1283,Z1283⟩,(R u6 Z1909 6),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z802 1),Z3722,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1417,(R Z4159 u60 60),Z1417,Z1417⟩,Z2140,Z2787⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2954 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z992,Z3947,Z992,Z992⟩,Z1566,Z2363⟩,⟨⟨Z519,Z3333,Z519,Z519⟩,⟨(R u71 Z1144 71),(R Z4045 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1748,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z667 70),Z3569,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1318 u122 122),(R (R Z4110 u60 60) u100 100),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1949 70),Z2675⟩,⟨⟨Z845,Z3783,Z845,Z845⟩,Z1457,Z2191,Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2845,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3835,Z889,Z889⟩,Z1493,Z2252⟩,⟨⟨Z425,(R u57 Z3124 57),Z425,Z425⟩,⟨Z1039,Z3978,Z1039,Z1039⟩,(R Z1611 u64 64),Z2401⟩,⟨⟨Z565,Z3410,Z565,Z565⟩,⟨Z1212,Z4066,Z1212,Z1212⟩,Z1803,Z2573⟩,⟨⟨(R u71 Z714 71),Z3617,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1374 u123 123),(R Z4130 u62 62),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z2002 71),Z2726⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2883 u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3885,Z921,Z921⟩,Z1523,Z2285⟩,⟨⟨Z463,(R u128 Z3291 128),Z463,Z463⟩,⟨(R u6 Z1073 6),Z4016,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),Z2431⟩,⟨⟨(R Z601 u5 5),Z3465,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1251 121),(R Z4082 u48 48),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1881,Z2618⟩,⟨⟨(R Z763 u48 48),Z3689,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1405,Z4147,Z1405,Z1405⟩,(R u57 Z2074 57),Z2756⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z2920 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z950,Z3928,Z950,Z950⟩,Z1544,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z493,(R u128 Z3314 128),Z493,Z493⟩,⟨(R u7 Z1113 7),Z4032,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1716,(R u57 Z2490 57)⟩,⟨⟨Z633,Z3512,Z633,Z633⟩,⟨Z1293,Z4098,Z1293,Z1293⟩,(R u6 Z1920 6),Z2647⟩,⟨⟨(R u1 Z809 1),Z3739,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1422,(R Z4163 u62 62),Z1422,Z1422⟩,Z2154,Z2792⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z3010 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z999,Z3953,Z999,Z999⟩,Z1573,Z2368⟩,⟨⟨Z525,Z3341,Z525,Z525⟩,⟨(R u71 Z1152 71),Z4049,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z674 70),Z3575,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1322,Z4114,Z1322,Z1322⟩,Z1958,Z2682⟩,⟨⟨Z856,Z3789,Z856,Z856⟩,Z1465,Z2196,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2850,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3841,Z896,Z896⟩,Z1509,Z2259⟩,⟨⟨Z434,(R (R Z3209 u122 122) u125 125),Z434,Z434⟩,⟨Z1048,Z3984,Z1048,Z1048⟩,(R u128 Z1620 128),Z2411⟩,⟨⟨Z574,Z3422,Z574,Z574⟩,⟨Z1216,Z4070,Z1216,Z1216⟩,Z1820,Z2580⟩,⟨⟨(R u71 Z723 71),Z3641,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1378,Z4135,Z1378,Z1378⟩,Z2011,Z2736⟩⟩,⟨⟨⟨Z162,(R u128 Z2890 128),Z162,Z162⟩,⟨Z928,Z3906,Z928,Z928⟩,Z1529,Z2299⟩,⟨⟨Z471,(R u128 Z3295 128),Z471,Z471⟩,⟨(R u70 Z1086 70),(R Z4020 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1682 65),(R u128 Z2467 128)⟩,⟨⟨Z612,Z3472,Z612,Z612⟩,⟨(R u121 Z1258 121),Z4086,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1889,Z2624⟩,⟨⟨Z786,Z3710,Z786,Z786⟩,⟨Z1409,(R Z4151 u62 62),Z1409,Z1409⟩,(R u57 Z2081 57),Z2766⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z2924 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z975,(R Z3934 u60 60),Z975,Z975⟩,Z1549,(R (R Z2353 u48 48) u62 62)⟩,⟨⟨Z503,Z3319,Z503,Z503⟩,⟨(R u7 Z1122 7),(R Z4036 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z644 6),Z3521,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1298,(R Z4102 u100 100),Z1298,Z1298⟩,Z1926,Z2653⟩,⟨⟨(R u65 Z826 65),Z3756,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1428,(R Z4167 u62 62),Z1428,Z1428⟩,(R (R Z2164 u105 105) u122 122),Z2797⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u57 Z3014 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1003,Z3959,Z1003,Z1003⟩,Z1579,Z2374⟩,⟨⟨Z534,Z3375,Z534,Z534⟩,⟨Z1158,Z4053,Z1158,Z1158⟩,Z1769,Z2548⟩,⟨⟨Z682,Z3581,Z682,Z682⟩,⟨Z1347,Z4118,Z1347,Z1347⟩,(R u7 Z1968 7),Z2691⟩,⟨⟨Z866,Z3803,Z866,Z866⟩,(R Z1476 u125 125),Z2214,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3826,Z875,Z875⟩,Z1481,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u65 Z402 65),Z3098,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1022,Z3968,Z1022,Z1022⟩,Z1586,Z2381⟩,⟨⟨Z552,Z3384,Z552,Z552⟩,⟨Z1178,Z4059,Z1178,Z1178⟩,Z1789,Z2564⟩,⟨⟨(R u7 Z695 7),Z3596,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1360,Z4123,Z1360,Z1360⟩,(R u7 Z1978 7),(R Z2698 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2859,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z903,Z3868,Z903,Z903⟩,Z1514,(R Z2270 u100 100)⟩,⟨⟨Z450,(R Z3234 u64 64),Z450,Z450⟩,⟨(R Z1056 u69 69),(R Z4000 u48 48),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1634,Z2420⟩,⟨⟨Z579,Z3434,Z579,Z579⟩,⟨(R u57 Z1229 57),(R Z4075 u62 62),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3653,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1387,(R Z4140 u48 48),Z1387,Z1387⟩,(R Z2059 u100 100),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2908,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z937,(R Z3916 u100 100),Z937,Z937⟩,Z1535,Z2306⟩,⟨⟨Z477,(R u128 Z3303 128),Z477,Z477⟩,⟨(R u70 Z1097 70),Z4025,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1696,(R u128 Z2475 128)⟩,⟨⟨Z622,Z3498,Z622,Z622⟩,⟨Z1271,Z4091,Z1271,Z1271⟩,(R Z1901 u69 69),Z2636⟩,⟨⟨(R u1 Z795 1),Z3718,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1414,(R Z4156 u62 62),Z1414,Z1414⟩,Z2137,Z2784⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2929 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z986,Z3943,Z986,Z986⟩,Z1563,Z2360⟩,⟨⟨Z512,Z3327,Z512,Z512⟩,⟨(R u7 Z1130 7),Z4042,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1745 u100 100),(R u121 Z2516 121)⟩,⟨⟨(R u6 Z653 6),Z3564,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1309,(R Z4107 u100 100),Z1309,Z1309⟩,(R u70 Z1944 70),Z2663⟩,⟨⟨(R u65 Z835 65),Z3778,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1454,Z2170,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3830,Z882,Z882⟩,Z1486,Z2232⟩,⟨⟨(R Z417 u105 105),(R u57 Z3118 57),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1034,(R Z3974 u60 60),Z1034,Z1034⟩,Z1608,Z2396⟩,⟨⟨Z557,Z3390,Z557,Z557⟩,⟨Z1191,Z4063,Z1191,Z1191⟩,(R Z1797 u100 100),Z2568⟩,⟨⟨(R u7 Z704 7),Z3614,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1371 u123 123),Z4127,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1997 71),Z2722⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2872,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3882,Z913,Z913⟩,Z1519,(R Z2275 u100 100)⟩,⟨⟨Z457,(R u128 Z3245 128),Z457,Z457⟩,⟨(R u6 Z1065 6),(R Z4012 u62 62),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),Z2425⟩,⟨⟨Z590,Z3445,Z590,Z590⟩,⟨(R u57 Z1235 57),Z4079,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),Z2610⟩,⟨⟨Z745,Z3665,Z745,Z745⟩,⟨Z1402,(R (R Z4144 u48 48) u60 60),Z1402,Z1402⟩,(R u57 Z2067 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2917 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z947,(R Z3923 u48 48),Z947,Z947⟩,Z1540,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z484,(R u128 Z3307 128),Z484,Z484⟩,⟨(R u70 Z1103 70),(R Z4029 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1705,(R u128 Z2480 128)⟩,⟨⟨(R Z630 u69 69),Z3508,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1290,Z4095,Z1290,Z1290⟩,(R u6 Z1912 6),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z804 1),Z3724,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1419,(R Z4160 u62 62),Z1419,Z1419⟩,Z2141,Z2788⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2955 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z993,Z3948,Z993,Z993⟩,Z1569,Z2365⟩,⟨⟨Z521,Z3335,Z521,Z521⟩,⟨(R u71 Z1146 71),(R Z4046 u62 62),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1749,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z668 70),Z3570,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1319 u122 122),(R (R Z4111 u62 62) u100 100),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1950 70),Z2677⟩,⟨⟨Z847,Z3784,Z847,Z847⟩,Z1459,Z2193,Z2810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2846,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3837,Z892,Z892⟩,(R Z1505 u62 62),Z2253⟩,⟨⟨Z428,(R u128 Z3198 128),Z428,Z428⟩,⟨Z1041,Z3979,Z1041,Z1041⟩,(R Z1612 u64 64),(R Z2404 u48 48)⟩,⟨⟨Z568,Z3412,Z568,Z568⟩,⟨Z1213,Z4067,Z1213,Z1213⟩,Z1804,Z2574⟩,⟨⟨(R u71 Z717 71),Z3619,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1375,Z4131,Z1375,Z1375⟩,(R u71 Z2003 71),Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2884 u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z3886,Z924,Z924⟩,Z1525,Z2289⟩,⟨⟨Z466,(R u128 Z3292 128),Z466,Z466⟩,⟨(R u6 Z1074 6),Z4017,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),Z2432⟩,⟨⟨(R Z602 u5 5),Z3467,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1252 121),Z4083,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1883,Z2619⟩,⟨⟨Z766,Z3696,Z766,Z766⟩,⟨Z1406,Z4148,Z1406,Z1406⟩,(R u57 Z2076 57),Z2757⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z2921 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z951,Z3930,Z951,Z951⟩,Z1545,Z2329⟩,⟨⟨Z495,(R u128 Z3315 128),Z495,Z495⟩,⟨(R u7 Z1116 7),Z4033,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z635 6),Z3514,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1294,(R Z4099 u60 60),Z1294,Z1294⟩,(R u6 Z1921 6),Z2648⟩,⟨⟨(R u1 Z811 1),Z3743,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1424,Z4164,Z1424,Z1424⟩,Z2156,Z2793⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z3011 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1000,Z3954,Z1000,Z1000⟩,Z1575,Z2369⟩,⟨⟨Z526,Z3352,Z526,Z526⟩,⟨(R u71 Z1153 71),Z4050,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1758,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z676 70),Z3577,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1344,(R Z4115 u48 48),Z1344,Z1344⟩,(R u7 Z1962 7),Z2684⟩,⟨⟨Z858,Z3791,Z858,Z858⟩,Z1466,Z2201,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2853,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3845,Z897,Z897⟩,Z1510,Z2261⟩,⟨⟨Z437,Z3211,Z437,Z437⟩,⟨(R Z1051 u69 69),Z3985,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u128 Z1622 128),Z2412⟩,⟨⟨Z575,Z3425,Z575,Z575⟩,⟨(R u57 Z1220 57),Z4071,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1823,Z2583⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1380,Z4136,Z1380,Z1380⟩,Z2017,Z2738⟩⟩,⟨⟨⟨Z188,Z2892,Z188,Z188⟩,⟨Z929,Z3908,Z929,Z929⟩,Z1530,Z2300⟩,⟨⟨Z472,(R u128 Z3296 128),Z472,Z472⟩,⟨(R u70 Z1089 70),Z4021,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1685 65),(R u128 Z2469 128)⟩,⟨⟨Z613,Z3488,Z613,Z613⟩,⟨(R u121 Z1260 121),(R Z4087 u60 60),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1890,Z2626⟩,⟨⟨Z789,Z3712,Z789,Z789⟩,⟨Z1410,Z4152,Z1410,Z1410⟩,Z2117,(R Z2778 u62 62)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z2925 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z976,(R Z3935 u62 62),Z976,Z976⟩,Z1552,Z2356⟩,⟨⟨Z504,Z3320,Z504,Z504⟩,⟨(R u7 Z1124 7),Z4037,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1741 u100 100),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z647 6),Z3524,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1300,(R Z4103 u100 100),Z1300,Z1300⟩,(R u70 Z1935 70),Z2654⟩,⟨⟨(R u65 Z828 65),Z3757,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1450,(R (R Z2166 u105 105) u122 122),Z2800⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u57 Z3015 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1004,Z3960,Z1004,Z1004⟩,Z1582,Z2376⟩,⟨⟨Z537,Z3376,Z537,Z537⟩,⟨Z1163,(R Z4055 u48 48),Z1163,Z1163⟩,Z1772,Z2551⟩,⟨⟨Z686,Z3589,Z686,Z686⟩,⟨Z1348,Z4119,Z1348,Z1348⟩,(R u7 Z1971 7),(R Z2694 u100 100)⟩,⟨⟨Z868,Z3805,Z868,Z868⟩,(R Z1477 u125 125),(R (R Z2217 u105 105) u123 123),Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2836,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3827,Z876,Z876⟩,Z1482,Z2223⟩,⟨⟨(R u65 Z405 65),(R (R Z3102 u122 122) u123 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1025 u5 5),Z3970,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1587,Z2382⟩,⟨⟨Z553,Z3385,Z553,Z553⟩,⟨Z1181,(R Z4060 u60 60),Z1181,Z1181⟩,(R Z1794 u100 100),Z2565⟩,⟨⟨(R u7 Z697 7),Z3598,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1362,(R Z4124 u48 48),Z1362,Z1362⟩,(R u71 Z1988 71),(R Z2699 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2863,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3875,Z905,Z905⟩,Z1516,(R Z2271 u100 100)⟩,⟨⟨Z451,(R Z3235 u64 64),Z451,Z451⟩,⟨Z1057,(R Z4009 u60 60),Z1057,Z1057⟩,Z1640,Z2421⟩,⟨⟨Z580,Z3436,Z580,Z580⟩,⟨(R u57 Z1231 57),Z4076,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,(R Z2592 u122 122)⟩,⟨⟨Z735,Z3654,Z735,Z735⟩,⟨Z1389,(R Z4141 u48 48),Z1389,Z1389⟩,(R Z2060 u100 100),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2914 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z939,Z3918,Z939,Z939⟩,Z1536,Z2311⟩,⟨⟨Z478,(R u128 Z3304 128),Z478,Z478⟩,⟨(R u70 Z1099 70),Z4026,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1699,Z2476⟩,⟨⟨Z625,Z3500,Z625,Z625⟩,⟨Z1274,Z4092,Z1274,Z1274⟩,(R Z1903 u69 69),Z2639⟩,⟨⟨(R u1 Z798 1),Z3719,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1415,Z4157,Z1415,Z1415⟩,Z2138,Z2785⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z987,Z3944,Z987,Z987⟩,Z1564,Z2361⟩,⟨⟨Z513,Z3328,Z513,Z513⟩,⟨(R u71 Z1139 71),Z4043,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z661 70),Z3566,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1312,(R Z4108 u100 100),Z1312,Z1312⟩,(R u70 Z1946 70),Z2666⟩,⟨⟨(R u65 Z837 65),Z3780,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1455,Z2179,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2843,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3832,Z884,Z884⟩,Z1487,Z2238⟩,⟨⟨Z421,(R u57 Z3122 57),Z421,Z421⟩,⟨Z1035,(R Z3975 u62 62),Z1035,Z1035⟩,(R Z1609 u64 64),Z2398⟩,⟨⟨Z559,Z3403,Z559,Z559⟩,⟨Z1196,Z4064,Z1196,Z1196⟩,Z1800,Z2570⟩,⟨⟨(R u7 Z706 7),Z3615,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1372 u123 123),Z4128,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1999 71),Z2723⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2880 u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3883,Z916,Z916⟩,Z1520,Z2276⟩,⟨⟨Z459,(R u128 Z3247 128),Z459,Z459⟩,⟨(R u6 Z1069 6),Z4013,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1659 1),Z2427⟩,⟨⟨Z596,Z3446,Z596,Z596⟩,⟨(R u121 Z1246 121),Z4080,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1879,Z2615⟩,⟨⟨Z751,Z3670,Z751,Z751⟩,⟨Z1403,(R (R Z4145 u48 48) u62 62),Z1403,Z1403⟩,(R u57 Z2070 57),Z2753⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2918 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z948,(R Z3924 u48 48),Z948,Z948⟩,Z1541,(R Z2326 u125 125)⟩,⟨⟨Z486,(R u128 Z3308 128),Z486,Z486⟩,⟨Z1105,(R Z4030 u62 62),Z1105,Z1105⟩,Z1707,Z2483⟩,⟨⟨(R Z631 u69 69),Z3509,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1291,Z4096,Z1291,Z1291⟩,(R u6 Z1915 6),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z806 1),Z3733,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1420,Z4161,Z1420,Z1420⟩,Z2142,Z2790⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2956 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z996,Z3949,Z996,Z996⟩,Z1571,Z2366⟩,⟨⟨Z522,Z3337,Z522,Z522⟩,⟨(R u71 Z1148 71),Z4047,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1751,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z670 70),Z3572,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1320 u122 122),(R Z4112 u100 100),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1951 70),Z2678⟩,⟨⟨Z849,Z3786,Z849,Z849⟩,Z1460,Z2194,Z2811⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2847,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3839,Z894,Z894⟩,(R Z1506 u62 62),Z2255⟩,⟨⟨Z431,(R u128 Z3199 128),Z431,Z431⟩,⟨Z1043,Z3980,Z1043,Z1043⟩,(R Z1613 u64 64),Z2409⟩,⟨⟨Z569,Z3415,Z569,Z569⟩,⟨Z1214,Z4068,Z1214,Z1214⟩,Z1806,Z2577⟩,⟨⟨(R u71 Z720 71),Z3620,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1376,(R Z4132 u48 48),Z1376,Z1376⟩,(R u71 Z2004 71),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2885 u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3903,Z925,Z925⟩,Z1526,Z2291⟩,⟨⟨Z468,(R u128 Z3293 128),Z468,Z468⟩,⟨(R u6 Z1076 6),Z4018,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1676 65),Z2433⟩,⟨⟨Z609,Z3469,Z609,Z609⟩,⟨(R u121 Z1255 121),Z4084,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1884,Z2620⟩,⟨⟨Z778,Z3707,Z778,Z778⟩,⟨Z1407,Z4149,Z1407,Z1407⟩,(R u57 Z2078 57),Z2759⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z2922 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z952,Z3932,Z952,Z952⟩,Z1546,Z2334⟩,⟨⟨Z496,Z3317,Z496,Z496⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z638 6),Z3515,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1295,(R Z4100 u62 62),Z1295,Z1295⟩,(R u6 Z1923 6),Z2650⟩,⟨⟨(R u65 Z821 65),Z3749,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1426,(R (R Z4165 u60 60) u62 62),Z1426,Z1426⟩,Z2158,Z2794⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u57 Z3012 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1001,(R Z3956 u100 100),Z1001,Z1001⟩,Z1576,Z2371⟩,⟨⟨Z527,Z3372,Z527,Z527⟩,⟨(R u71 Z1155 71),(R Z4051 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1760,Z2537⟩,⟨⟨(R u70 Z677 70),Z3578,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1345,Z4116,Z1345,Z1345⟩,(R u7 Z1965 7),Z2686⟩,⟨⟨Z860,Z3792,Z860,Z860⟩,Z1468,Z2203,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2854,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3854,Z898,Z898⟩,Z1511,Z2262⟩,⟨⟨Z440,Z3227,Z440,Z440⟩,⟨(R Z1053 u69 69),Z3986,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u128 Z1623 128),Z2413⟩,⟨⟨Z576,Z3427,Z576,Z576⟩,⟨(R u57 Z1223 57),Z4072,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1825,Z2586⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1381,(R Z4137 u60 60),Z1381,Z1381⟩,Z2023,Z2739⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u128 Z2896 128),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z931,Z3910,Z931,Z931⟩,Z1531,Z2301⟩,⟨⟨Z473,(R u128 Z3297 128),Z473,Z473⟩,⟨(R u70 Z1091 70),Z4022,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1687 u105 105),(R u128 Z2471 128)⟩,⟨⟨Z616,Z3489,Z616,Z616⟩,⟨(R u121 Z1261 121),(R Z4088 u62 62),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1892,Z2627⟩,⟨⟨Z790,Z3713,Z790,Z790⟩,⟨Z1411,Z4153,Z1411,Z1411⟩,Z2126,Z2780⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2926 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z977,(R Z3936 u62 62),Z977,Z977⟩,Z1553,Z2357⟩,⟨⟨Z506,Z3321,Z506,Z506⟩,⟨(R u7 Z1126 7),Z4038,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1742 u100 100),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z648 6),Z3525,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1301,(R Z4104 u100 100),Z1301,Z1301⟩,(R u70 Z1938 70),Z2657⟩,⟨⟨(R u65 Z830 65),Z3763,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1451,(R (R Z2167 u105 105) u122 122),Z2801⟩⟩,⟨⟨⟨Z391,(R u128 Z3095 128),Z391,Z391⟩,⟨Z1006,(R Z3963 u48 48),Z1006,Z1006⟩,Z1583,Z2377⟩,⟨⟨Z538,Z3378,Z538,Z538⟩,⟨Z1170,Z4056,Z1170,Z1170⟩,Z1783,Z2560⟩,⟨⟨(R u7 Z688 7),Z3591,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1353,(R Z4120 u60 60),Z1353,Z1353⟩,(R u7 Z1973 7),Z2695⟩,⟨⟨Z870,Z3806,Z870,Z870⟩,(R Z1478 u125 125),(R (R Z2219 u105 105) u123 123),Z2823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z2838,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3828,Z878,Z878⟩,Z1483,Z2225⟩,⟨⟨(R u65 Z408 65),(R u57 Z3116 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1027 u5 5),Z3972,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1589,Z2394⟩,⟨⟨Z555,Z3386,Z555,Z555⟩,⟨Z1186,(R Z4061 u62 62),Z1186,Z1186⟩,(R Z1795 u100 100),Z2566⟩,⟨⟨(R u7 Z701 7),Z3602,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1365,Z4125,Z1365,Z1365⟩,(R u71 Z1991 71),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2869,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z3880,Z907,Z907⟩,Z1517,(R Z2273 u100 100)⟩,⟨⟨Z453,(R Z3236 u64 64),Z453,Z453⟩,⟨(R u6 Z1060 6),(R Z4010 u60 60),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨Z583,Z3437,Z583,Z583⟩,⟨(R u57 Z1232 57),Z4077,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,(R Z2593 u122 122)⟩,⟨⟨Z739,Z3656,Z739,Z739⟩,⟨Z1392,(R Z4142 u48 48),Z1392,Z1392⟩,(R Z2062 u100 100),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2915 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z942,Z3919,Z942,Z942⟩,Z1537,Z2317⟩,⟨⟨Z480,(R u128 Z3305 128),Z480,Z480⟩,⟨(R u70 Z1100 70),Z4027,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1701,(R u128 Z2477 128)⟩,⟨⟨(R Z627 u69 69),Z3501,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1277,Z4093,Z1277,Z1277⟩,Z1905,(R Z2641 u123 123)⟩,⟨⟨(R u1 Z800 1),Z3721,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1416,Z4158,Z1416,Z1416⟩,Z2139,Z2786⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z990,Z3946,Z990,Z990⟩,Z1565,Z2362⟩,⟨⟨Z516,Z3331,Z516,Z516⟩,⟨(R u71 Z1142 71),Z4044,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1747,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z664 70),Z3568,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1317 u122 122),(R Z4109 u100 100),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1947 70),Z2674⟩,⟨⟨Z840,Z3782,Z840,Z840⟩,Z1456,Z2181,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2844,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3833,Z886,Z886⟩,Z1492,Z2250⟩,⟨⟨Z424,(R u57 Z3123 57),Z424,Z424⟩,⟨Z1037,(R Z3976 u62 62),Z1037,Z1037⟩,(R Z1610 u64 64),Z2399⟩,⟨⟨Z562,Z3408,Z562,Z562⟩,⟨Z1210,(R Z4065 u100 100),Z1210,Z1210⟩,Z1802,Z2571⟩,⟨⟨Z709,Z3616,Z709,Z709⟩,⟨(R Z1373 u123 123),(R Z4129 u60 60),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2000 71),Z2724⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2881 u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3884,Z919,Z919⟩,Z1522,Z2278⟩,⟨⟨Z460,(R (R Z3263 u123 123) u125 125),Z460,Z460⟩,⟨(R u6 Z1071 6),Z4015,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1661,Z2429⟩,⟨⟨Z599,Z3462,Z599,Z599⟩,⟨(R u121 Z1249 121),Z4081,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1880,Z2616⟩,⟨⟨(R Z761 u48 48),Z3671,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1404,(R Z4146 u48 48),Z1404,Z1404⟩,(R u57 Z2072 57),Z2754⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2919 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z949,Z3926,Z949,Z949⟩,Z1543,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z490,(R u128 Z3309 128),Z490,Z490⟩,⟨Z1110,Z4031,Z1110,Z1110⟩,Z1710,Z2488⟩,⟨⟨(R Z632 u69 69),Z3510,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1292,Z4097,Z1292,Z1292⟩,(R u6 Z1918 6),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z808 1),Z3735,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1421,(R Z4162 u60 60),Z1421,Z1421⟩,Z2143,Z2791⟩⟩,⟨⟨⟨Z368,(R (R Z2972 u60 60) u62 62),Z368,Z368⟩,⟨Z998,Z3950,Z998,Z998⟩,Z1572,Z2367⟩,⟨⟨Z524,Z3339,Z524,Z524⟩,⟨(R u71 Z1150 71),Z4048,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z673 70),Z3574,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1321 u122 122),Z4113,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1952,Z2680⟩,⟨⟨Z854,Z3787,Z854,Z854⟩,Z1462,Z2195,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2849,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3840,Z895,Z895⟩,Z1508,Z2256⟩,⟨⟨Z433,(R u128 Z3200 128),Z433,Z433⟩,⟨Z1045,Z3983,Z1045,Z1045⟩,(R u128 Z1617 128),Z2410⟩,⟨⟨Z573,Z3417,Z573,Z573⟩,⟨Z1215,(R Z4069 u48 48),Z1215,Z1215⟩,Z1812,Z2579⟩,⟨⟨(R u71 Z721 71),Z3623,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1377,Z4134,Z1377,Z1377⟩,Z2005,Z2733⟩⟩,⟨⟨⟨Z161,(R u128 Z2887 128),Z161,Z161⟩,⟨Z926,Z3904,Z926,Z926⟩,Z1528,Z2297⟩,⟨⟨Z469,(R u128 Z3294 128),Z469,Z469⟩,⟨(R u6 Z1077 6),Z4019,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),(R u128 Z2464 128)⟩,⟨⟨Z610,Z3470,Z610,Z610⟩,⟨(R u121 Z1257 121),Z4085,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1886,Z2623⟩,⟨⟨Z784,Z3708,Z784,Z784⟩,⟨Z1408,(R Z4150 u60 60),Z1408,Z1408⟩,(R u57 Z2080 57),Z2765⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z2923 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z973,(R Z3933 u60 60),Z973,Z973⟩,Z1547,Z2336⟩,⟨⟨Z500,Z3318,Z500,Z500⟩,⟨(R u7 Z1120 7),Z4035,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z641 6),Z3519,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1297,Z4101,Z1297,Z1297⟩,(R u6 Z1925 6),Z2651⟩,⟨⟨(R u65 Z824 65),Z3754,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1427,(R Z4166 u60 60),Z1427,Z1427⟩,Z2161,Z2796⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z3013 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1002,Z3958,Z1002,Z1002⟩,Z1578,Z2372⟩,⟨⟨Z528,Z3373,Z528,Z528⟩,⟨(R u71 Z1156 71),Z4052,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1763,Z2541⟩,⟨⟨(R u70 Z679 70),Z3579,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1346,Z4117,Z1346,Z1346⟩,(R u7 Z1967 7),Z2688⟩,⟨⟨Z863,Z3801,Z863,Z863⟩,Z1471,Z2205,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2856,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3861,Z900,Z900⟩,Z1512,Z2265⟩,⟨⟨Z442,(R Z3232 u64 64),Z442,Z442⟩,⟨(R Z1054 u69 69),Z3995,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u128 Z1629 128),Z2415⟩,⟨⟨Z577,Z3432,Z577,Z577⟩,⟨(R u57 Z1225 57),Z4073,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1852,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1383,(R Z4138 u62 62),Z1383,Z1383⟩,(R Z2033 u48 48),Z2742⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u128 Z2902 128),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z933,Z3913,Z933,Z933⟩,Z1533,Z2302⟩,⟨⟨Z474,(R u128 Z3301 128),Z474,Z474⟩,⟨(R u70 Z1093 70),Z4023,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1693,Z2472⟩,⟨⟨Z618,Z3491,Z618,Z618⟩,⟨Z1263,Z4089,Z1263,Z1263⟩,Z1895,Z2630⟩,⟨⟨Z791,Z3715,Z791,Z791⟩,⟨Z1412,Z4154,Z1412,Z1412⟩,Z2131,Z2782⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z979,Z3938,Z979,Z979⟩,Z1561,Z2358⟩,⟨⟨Z507,Z3323,Z507,Z507⟩,⟨(R u7 Z1127 7),(R Z4040 u48 48),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1743 u100 100),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z650 6),Z3546,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1303,(R (R Z4105 u48 48) u100 100),Z1303,Z1303⟩,(R u70 Z1940 70),Z2659⟩,⟨⟨(R u65 Z832 65),Z3775,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1452,(R (R Z2168 u105 105) u122 122),Z2802⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u128 Z3096 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1013,(R Z3964 u48 48),Z1013,Z1013⟩,Z1584,Z2378⟩,⟨⟨Z550,Z3380,Z550,Z550⟩,⟨Z1172,Z4057,Z1172,Z1172⟩,Z1784,Z2562⟩,⟨⟨(R u7 Z691 7),Z3593,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1354,(R Z4121 u62 62),Z1354,Z1354⟩,(R u7 Z1976 7),(R Z2696 u100 100)⟩,⟨⟨Z872,Z3816,Z872,Z872⟩,(R Z1479 u125 125),(R (R Z2220 u105 105) u123 123),Z2824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
