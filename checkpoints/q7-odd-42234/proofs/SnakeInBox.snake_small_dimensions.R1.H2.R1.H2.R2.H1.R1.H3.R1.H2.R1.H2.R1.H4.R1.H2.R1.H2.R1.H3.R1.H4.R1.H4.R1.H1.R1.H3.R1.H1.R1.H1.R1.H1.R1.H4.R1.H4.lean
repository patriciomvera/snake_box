import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 811091) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 12080021509) (lf 12148056227) (lf 12148056227)) (lf 106115691405471) (lf 136903761928345)) (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 17046757502) (lf 4094009381) (lf 4094009381)) (lf 117111747322053) (lf 122610245099727)) (node (node (lf 84023517438318590189256710) (lf 3473717) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464594523139899412) (lf 109963377180726) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829979639883) (lf 13208364209366475784230)) (node (node (lf 85837127663781805736280084) (lf 3375461) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064487963) (lf 16107913306) (lf 33539064487963) (lf 33539064487963)) (lf 5839167571) (lf 13429788191944442740780))) (node (node (node (lf 73733) (lf 2072795) (lf 73733) (lf 73733)) (node (lf 88859811120685952352403462) (lf 15301640197) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4362592317) (lf 12765570287405265141786)) (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 14362484822) (lf 4228243499) (lf 4228243499)) (lf 56630687883331) (lf 999920078052524192)) (node (node (lf 7896026205551422750854) (lf 3522875) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 125356808634426) (lf 34638307581975) (lf 34638307581975)) (lf 7315497035) (lf 136904835916005)) (node (node (lf 6375596059) (lf 3178861) (lf 6375596059) (lf 6375596059)) (node (lf 68723570860085) (lf 136355146301546) (lf 68723570860085) (lf 68723570860085)) (lf 1531274456545771540) (lf 139104127590573))) (node (node (node (lf 1122313) (lf 16980353213) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 1187975) (lf 11879637129) (lf 11879637129)) (lf 869299194305118384) (lf 14832853197)) (node (node (lf 46730922074131) (lf 3522841) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 17046839422) (lf 1450033) (lf 1450033)) (lf 8486466157489704943750) (lf 57731139264549)) (node (node (lf 119309428007063) (lf 3244363) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772813337) (lf 138551351017536) (lf 31339772813337) (lf 31339772813337)) (lf 8707854109071898132676) (lf 16712081641)) (node (node (lf 1318945) (lf 3408249) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 1540282755446358086) (lf 132507192090855))) (node (node (node (lf 1679505) (lf 8523817025) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 14362402902) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 52232909938719)) (node (node (lf 117108525703317) (lf 3309861) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405331) (lf 100067638165556) (lf 3691405331) (lf 3691405331)) (lf 128107132035271) (lf 129757943210148)) (node (node (lf 10404368998033204142098) (lf 3424599) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136902151184567) (lf 128657088397396) (lf 136902151184567) (lf 136902151184567)) (lf 14966972615) (lf 13355938164705535279146)) (node (node (lf 6644080675) (lf 3408255) (lf 6644080675) (lf 6644080675)) (lf 35738356244535) (lf 119311441764505) (lf 9372026984762365821102)))) (node (node (node (node (lf 9518817198302440767492) (lf 2039929) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 12482723845) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117047) (lf 52233044189211)) (node (node (lf 1695903) (lf 3178761) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 12080783412) (lf 11611234469) (lf 11611234469)) (lf 7822338331541218279556) (lf 9371950412022486253726)) (node (node (lf 118207768879251) (lf 3408183) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 125356540198966) (lf 103915996881045) (lf 103915996881045)) (lf 113813212455107) (lf 130857454854342)) (node (node (lf 14832345243) (lf 3506533) (lf 14832345243) (lf 14832345243)) (node (lf 11584834534455804051482) (lf 126459138850916) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6107619411) (lf 132507057873069))) (node (node (node (lf 1122437) (lf 2089147) (lf 1122437) (lf 1122437)) (node (lf 12282355879) (lf 15704342533) (lf 12282355879) (lf 12282355879)) (lf 96716463925156082222497824) (lf 1810525)) (node (node (lf 5570207763) (lf 3490067) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 15302008932) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 120960776274080)) (node (node (lf 31337759301641) (lf 3547567) (lf 31337759301641) (lf 31337759301641)) (node (lf 11437260579666835849238) (lf 136351925076026) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241755205) (lf 132506789404873)) (node (node (lf 86441664369572614550798358) (lf 3285391) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311925) (lf 16913399932) (lf 68723839311925) (lf 68723839311925)) (lf 121510599237829) (lf 9298226494919463764140))) (node (node (node (lf 7379382255801213173892) (lf 8523735135) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637733513) (lf 12080701492) (lf 15637733513) (lf 15637733513)) (lf 869298094524989600) (lf 139103053766869)) (node (node (lf 46731190542357) (lf 3277083) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686383) (lf 105563317338136) (lf 16174686383) (lf 16174686383)) (lf 57729259970569) (lf 57731139018789)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136281) (lf 119860189937736) (lf 66524279136281) (lf 66524279136281)) (lf 6375989323) (lf 1925227)) (node (node (lf 10805829789) (lf 3506553) (lf 10805829789) (lf 10805829789)) (lf 106115557138589) (lf 12617996332616565440534) (lf 140203907735783))) (node (node (node (lf 1417373) (lf 3162371) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 15301927012) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505150531) (lf 69825364418591)) (node (node (lf 7822122132367603810436) (lf 3260711) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (lf 128107668906181) (lf 1892455)) (node (node (lf 120407194820755) (lf 3359067) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288703129) (lf 139652204838996) (lf 106115288703129) (lf 106115288703129)) (lf 1712209) (lf 15906726059)) (node (node (lf 6644129827) (lf 3211649) (lf 6644129827) (lf 6644129827)) (lf 35738356211759) (lf 136903762043081) (lf 132507192074449)))) (node (node (node (node (lf 1204359) (lf 16712007896) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 13422362629) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866551) (lf 52232909905995)) (node (node (lf 139273) (lf 3178765) (lf 139273) (lf 139273)) (node (lf 12685025453) (lf 12483436602) (lf 12685025453) (lf 12685025453)) (lf 8412670172896167501956) (lf 14967054545)) (node (node (lf 100615985488019) (lf 3522871) (lf 100615985488019) (lf 100615985488019)) (node (lf 103366241058964) (lf 136351656640566) (lf 103366241058964) (lf 103366241058964)) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 3424615) (lf 12684861589) (lf 12684861589)) (node (lf 855787295844155546) (lf 138553766936676) (lf 855787295844155546) (lf 855787295844155546)) (lf 6107586579) (lf 139104127639757))) (node (node (node (lf 73735) (lf 1144052859522465978) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 16643981317) (lf 127005338427555) (lf 127005338427555)) (lf 106115691389105) (lf 68725718605901)) (node (node (lf 5570256915) (lf 3162391) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 15704662122) (lf 16040468655) (lf 16040468655)) (lf 127008023060679) (lf 6778806307)) (node (node (lf 10330428900450345598984) (lf 3211591) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105015642742935) (lf 116561118134336) (lf 105015642742935) (lf 105015642742935)) (lf 13758980293) (lf 15638257865)) (node (node (lf 14966595743) (lf 3359091) (lf 14966595743) (lf 14966595743)) (node (lf 68723570810909) (lf 139654889193596) (lf 68723570810909) (lf 68723570810909)) (lf 120960776315076) (lf 61030076833871))) (node (node (node (lf 237573) (lf 1720444884026638398) (lf 237573) (lf 237573)) (node (lf 12416589961) (lf 12483354682) (lf 12416589961) (lf 12416589961)) (lf 5570601027) (lf 16980353229)) (node (node (lf 83418980732527781374738436) (lf 3211553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607917) (lf 119856968712216) (lf 132504104607917) (lf 132504104607917)) (lf 12101532526851584983048) (lf 13134550210374361710628)) (node (node (lf 7969822190145161576584) (lf 3375445) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524816023577) (lf 16107765832) (lf 66524816023577) (lf 66524816023577)) (lf 100949364644900102929465414) (lf 59930565173323)) (node (node (lf 106113677893785) (lf 3375485) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971885) (lf 122060287959238) (lf 140203907735727))) (node (node (node (lf 253969) (lf 3227907) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 15704580202) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 14967070927)) (node (node (lf 30238247673875) (lf 3244331) (lf 30238247673875) (lf 30238247673875)) (node (lf 33538661834789) (lf 126455917625396) (lf 33538661834789) (lf 33538661834789)) (lf 8560226109437932765320) (lf 57731273252903)) (node (node (lf 1946378261) (lf 3539291) (lf 1946378261) (lf 1946378261)) (node (lf 136901614280857) (lf 128657222615126) (lf 136901614280857) (lf 136901614280857)) (lf 14027448521) (lf 59930565189709)) (node (node (lf 93469629776035) (lf 1089543) (lf 93469629776035) (lf 93469629776035)) (lf 34638576148511) (lf 16711885013) (lf 132507057660081)))) (node (node (node (node (lf 1597587) (lf 136904768684216) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 14362001413) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 12765570287955625001034)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 13422960712) (lf 15906349229) (lf 15906349229)) (lf 47834058006599) (lf 14832836769)) (node (node (lf 6715326495144419672198) (lf 3391803) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930775) (lf 109963645616186) (lf 34638441930775) (lf 34638441930775)) (lf 1053962173263995074) (lf 57731273498697)) (node (node (lf 1302559) (lf 3359083) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 136354877866086) (lf 35738222026781) (lf 35738222026781)) (lf 51132995624981) (lf 132507057823917))) (node (node (node (lf 1122439) (lf 8389369917) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 17046683653) (lf 11879637157) (lf 11879637157)) (lf 106115557171361) (lf 12839352759550854397980)) (node (node (lf 10403111059) (lf 3375385) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 16644186232) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 7181459523)) (node (node (lf 101715094462613) (lf 3457353) (lf 101715094462613) (lf 101715094462613)) (node (lf 855785096552431766) (lf 126456722931776) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 136904835899593)) (node (node (lf 12819095703) (lf 3506547) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 120960574849172) (lf 69826438291535))) (node (node (node (lf 630829) (lf 140203773386943) (lf 630829) (lf 630829)) (node (lf 1044931881714614408) (lf 13422878792) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 13356277955) (lf 9298154428528259072156)) (node (node (lf 99516339626131) (lf 3522851) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 16107372568) (lf 3557187619) (lf 3557187619)) (lf 119310502125765) (lf 130307766132901)) (node (node (lf 50031738724379) (lf 3490133) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107974297) (lf 117661971955796) (lf 101717107974297) (lf 101717107974297)) (lf 16040730831) (lf 61030076604459)) (node (node (lf 7084274890716363292816) (lf 3473789) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401697948) (lf 122060220711062) (lf 140203773452463))) (node (node (node (lf 9961593105864873607174) (lf 3326211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 16644104312) (lf 1417261) (lf 1417261)) (lf 117111478853827) (lf 17114587351)) (node (node (lf 47832447000599) (lf 3309875) (lf 47832447000599) (lf 47832447000599)) (node (lf 93089501971846011145191444) (lf 138550545711156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1663051) (lf 13208364209916567371814)) (node (node (lf 6241394717) (lf 3318163) (lf 6241394717) (lf 6241394717)) (node (lf 16711622809) (lf 139652339056726) (lf 16711622809) (lf 16711622809)) (lf 132505178579145) (lf 68726792429645)) (node (node (lf 55528894341157) (lf 1089553) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 136903762026649) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 286725) (lf 811059) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 12080685108) (lf 15369281699) (lf 15369281699)) (lf 140200686117051) (lf 9150562459341049888920)) (node (node (lf 1433735) (lf 3514795) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 10200743953) (lf 7315234853) (lf 7315234853)) (lf 125907840344261) (lf 122610245099679)) (node (node (lf 84023517546408279781031942) (lf 3506485) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464596172608667668) (lf 116560447045686) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979607107) (lf 131407277777095)) (node (node (lf 10805813403) (lf 3391845) (lf 10805813403) (lf 10805813403)) (node (lf 33539064422427) (lf 136354072559706) (lf 33539064422427) (lf 33539064422427)) (lf 6107603027) (lf 132507057873125))) (node (node (node (lf 172037) (lf 2072763) (lf 172037) (lf 172037)) (node (lf 11745419427) (lf 15301910628) (lf 11745419427) (lf 11745419427)) (lf 4362592313) (lf 14967087323)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 14630469649) (lf 7449468971) (lf 7449468971)) (lf 56630687948871) (lf 122060556402848)) (node (node (lf 1253401) (lf 3195197) (lf 1253401) (lf 1253401)) (node (lf 11437260579666835947558) (lf 126456320278586) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436448837) (lf 128108608659657)) (node (node (lf 4228112407) (lf 3244397) (lf 4228112407) (lf 4228112407)) (node (lf 68723570860077) (lf 138554169589866) (lf 68723570860077) (lf 68723570860077)) (lf 1531270608053633044) (lf 9298240007368016167116))) (node (node (node (lf 9739988966106397196292) (lf 139104127525053) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815463) (lf 10200743943) (lf 15637815463) (lf 15637815463)) (lf 869299194305118368) (lf 16980353243)) (node (node (lf 29139004465171) (lf 3162395) (lf 29139004465171) (lf 29139004465171)) (node (lf 1369121227842879504) (lf 98966247473176) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1646665) (lf 59930162520133)) (node (node (lf 101715631349909) (lf 3293515) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136309) (lf 139650862661696) (lf 66524279136309) (lf 66524279136309)) (lf 1695823) (lf 16175145161)) (node (node (lf 35736342749209) (lf 3424633) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021037) (lf 1540282755446358038) (lf 140203907735787))) (node (node (node (lf 1286277) (lf 8389599297) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 14630469639) (lf 58827831877675) (lf 58827831877675)) (lf 46734143692867) (lf 69825364451407)) (node (node (lf 117110136316053) (lf 3162407) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840803) (lf 102266661453876) (lf 3959840803) (lf 3959840803)) (lf 119310502125705) (lf 127558718357668)) (node (node (lf 87421711769747) (lf 3473751) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639129) (lf 16107864148) (lf 12416639129) (lf 12416639129)) (lf 16040714439) (lf 13355929156955920744490)) (node (node (lf 2886000675) (lf 3441023) (lf 2886000675) (lf 2886000675)) (lf 35738356244527) (lf 14564384969) (lf 9372022478413690945710)))) (node (node (node (node (lf 1204357) (lf 8121032761) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 12483338298) (lf 12148121765) (lf 12148121765)) (lf 140200686117039) (lf 51133398278219)) (node (node (lf 1695919) (lf 3211529) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 12214255633) (lf 12684992683) (lf 12684992683)) (lf 8412634141899923931268) (lf 14967087321)) (node (node (lf 100615985504407) (lf 3424567) (lf 100615985504407) (lf 100615985504407)) (node (lf 103366442524836) (lf 126456051843126) (lf 103366442524836) (lf 103366442524836)) (lf 120410416455883) (lf 130857454854310)) (node (node (lf 10805813397) (lf 3539301) (lf 10805813397) (lf 10805813397)) (node (lf 11584834534455803985946) (lf 128658162139236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 5839151171) (lf 139104127639781))) (node (node (node (lf 1220741) (lf 1925339) (lf 1220741) (lf 1220741)) (node (lf 15503581351) (lf 15704563818) (lf 15503581351) (lf 15503581351)) (lf 106115691421881) (lf 51133398294605)) (node (node (lf 1812127763) (lf 3178773) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 15435874321) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 6913040483)) (node (node (lf 10330320810210796666888) (lf 3359043) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11437260579116744491030) (lf 138550948364346) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315497029) (lf 16175145191)) (node (node (lf 10805829787) (lf 3309935) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311917) (lf 17047617662) (lf 68723839311917) (lf 68723839311917)) (lf 121510599237781) (lf 9298240007367613317292))) (node (node (node (lf 237585) (lf 8523735103) (lf 237585) (lf 237585)) (node (lf 12416589989) (lf 12214255623) (lf 12416589989) (lf 12416589989)) (lf 1597507) (lf 14832804045)) (node (node (lf 46732801155093) (lf 3490077) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 109961363914776) (lf 132504104607919) (lf 132504104607919)) (lf 12101532530700077023300) (lf 59930162274341)) (node (node (lf 7969714099905612644488) (lf 3211601) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953542169) (lf 125357748158536) (lf 35737953542169) (lf 35737953542169)) (lf 6375989319) (lf 61030211084387)) (node (node (lf 106113677910169) (lf 3539321) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472885) (lf 122610110881991) (lf 132507192058063))) (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 15435874311) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042021443) (lf 12913148743045081579550)) (node (node (lf 7822230220957683957892) (lf 3309863) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538930286643) (lf 117659824472116) (lf 33538930286643) (lf 33538930286643)) (lf 128106595131529) (lf 57731273482311)) (node (node (lf 837756402579759250) (lf 3391835) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136902151184565) (lf 119861129461846) (lf 136902151184565) (lf 136902151184565)) (lf 1513254010252525584) (lf 1071986469458493610)) (node (node (lf 87650737709102135901454371) (lf 3244417) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956087) (lf 119311441666201) (lf 132507192074417)))) (node (node (node (node (lf 1335431) (lf 16712007864) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 13422862408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866527) (lf 52232909905947)) (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 15906250925) (lf 12885426193) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 14967054497)) (node (node (lf 118208171532435) (lf 3178809) (lf 118208171532435) (lf 118208171532435)) (node (lf 846777897163456660) (lf 138550679928886) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 130857387475110)) (node (node (lf 14832345237) (lf 3457383) (lf 14832345237) (lf 14832345237)) (node (lf 1548349) (lf 139653278580836) (lf 1548349) (lf 1548349)) (lf 102157552558725185994768402) (lf 139104127639725))) (node (node (node (lf 188423) (lf 2072701) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 16644087928) (lf 127005875298467) (lf 127005875298467)) (lf 106115691389089) (lf 68725718605853)) (node (node (lf 82814444134824463330082835) (lf 3211543) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 1966097) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 7181492323)) (node (node (lf 10330428900450345582600) (lf 3342663) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 104465954168998) (lf 117660629778496) (lf 104465954168998) (lf 104465954168998)) (lf 15906480331) (lf 136905372803301)) (node (node (lf 10671579287) (lf 3391859) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899919622172) (lf 990910679573102740) (lf 61030076833839))) (node (node (node (lf 368645) (lf 17114718431) (lf 368645) (lf 368645)) (node (lf 15637881009) (lf 12885426183) (lf 15637881009) (lf 15637881009)) (lf 6644342851) (lf 16980353181)) (node (node (lf 86321931657363) (lf 3244321) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174817457) (lf 125354526933016) (lf 16174817457) (lf 16174817457)) (lf 12101532530700077023240) (lf 13134568224772871192612)) (node (node (lf 7969822190145161560200) (lf 3391829) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11511308769138242404376) (lf 136352864600136) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 14027448523) (lf 59930565173291)) (node (node (lf 10805813401) (lf 3391869) (lf 10805813401) (lf 10805813401)) (lf 139100905971869) (lf 122060287959190) (lf 140203773485287))) (node (node (node (lf 385041) (lf 3252619) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 1966087) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042086981) (lf 17114587355)) (node (node (lf 47830433718291) (lf 3309867) (lf 47830433718291) (lf 47830433718291)) (node (lf 33538661834773) (lf 128654940913716) (lf 33538661834773) (lf 33538661834773)) (lf 8560262138234951729288) (lf 56631493189671)) (node (node (lf 4093878299) (lf 3195229) (lf 4093878299) (lf 4093878299)) (node (lf 12953526425) (lf 16107880534) (lf 12953526425) (lf 12953526425)) (lf 132505178595529) (lf 59930565189677)) (node (node (lf 1351717) (lf 1106053) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 14564368537) (lf 132506789224625)))) (node (node (node (node (lf 1597603) (lf 136904768684216) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 14362386518) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9371810785588751483038) (lf 12765570287955625000986)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 14227767313) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 14832771233)) (node (node (lf 7895918115861830975622) (lf 3440955) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 116560715481146) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 66527500755017)) (node (node (lf 2214846487) (lf 3391851) (lf 2214846487) (lf 2214846487)) (node (lf 68723839311931) (lf 138553901154406) (lf 68723839311931) (lf 68723839311931)) (lf 46734814781461) (lf 139104396091597))) (node (node (node (lf 1237127) (lf 1711436585126035516) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 17046741118) (lf 12416508069) (lf 12416508069)) (lf 106115557105825) (lf 12839492372788972978204)) (node (node (lf 84672462880915) (lf 3408153) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 16912449553) (lf 16040452263) (lf 16040452263)) (lf 7896134315035445444742) (lf 7181459491)) (node (node (lf 88520954929289) (lf 3490121) (lf 88520954929289) (lf 88520954929289)) (node (lf 104465886920854) (lf 128655746220096) (lf 104465886920854) (lf 104465886920854)) (lf 14832738501) (lf 16712016101)) (node (node (lf 14966579351) (lf 3539315) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 990910679573102740) (lf 69826438291503))) (node (node (node (lf 9887797121271134814212) (lf 140203706269886) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044936279761125512) (lf 14227767303) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 13624713411) (lf 1826911)) (node (node (lf 117108525670547) (lf 3178789) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 136349643374616) (lf 3557187603) (lf 3557187603)) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 50031738740763) (lf 3539285) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 119860995244116) (lf 136901614297269) (lf 136901614297269)) (lf 13893198023) (lf 58830516477995)) (node (node (lf 2617548835) (lf 3539325) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401632412) (lf 14564384981) (lf 9372026984762366017742))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 16912449543) (lf 3020251173) (lf 3020251173)) (lf 125907571876035) (lf 14967038111)) (node (node (lf 47832446984211) (lf 3375413) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464596172608782372) (lf 139650057355316) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829174317131) (lf 108202919607636519910162470)) (node (node (lf 4093878293) (lf 3342687) (lf 4093878293) (lf 4093878293)) (node (lf 9150449853405433594008) (lf 125358956118106) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 16174948557) (lf 68726792429613)) (node (node (lf 10773132750418740527108) (lf 1187973) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 69823216672799) (lf 16711885001) (lf 1085498367919390896))))) (node (node (node (node (node (lf 286739) (lf 679987) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 12214255621) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372719) (lf 1794139)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 10201735192) (lf 7315365933) (lf 7315365933)) (lf 125908377215173) (lf 140202699579599)) (node (node (lf 87421443301523) (lf 3522869) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916265447589) (lf 117659958689846) (lf 103916265447589) (lf 103916265447589)) (lf 12175256455500821782594) (lf 131407277777063)) (node (node (lf 10537361557) (lf 3424613) (lf 10537361557) (lf 10537361557)) (node (lf 34638576115755) (lf 138553095848026) (lf 34638576115755) (lf 34638576115755)) (lf 5704933443) (lf 139104396091627))) (node (node (node (lf 303109) (lf 2089195) (lf 303109) (lf 303109)) (node (lf 12282290339) (lf 15435874309) (lf 12282290339) (lf 12282290339)) (lf 4362592289) (lf 14967070875)) (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 14630920282) (lf 4228243495) (lf 4228243495)) (lf 98530627489893313900199942) (lf 122060556337312)) (node (node (lf 31337759301653) (lf 3350935) (lf 31337759301653) (lf 31337759301653)) (node (lf 11437260579666835947542) (lf 128655343566906) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241787981) (lf 15638257893)) (node (node (lf 6375596055) (lf 3309933) (lf 6375596055) (lf 6375596055)) (node (lf 68723570860061) (lf 139653681234026) (lf 68723570860061) (lf 68723570860061)) (lf 12544200348022960848916) (lf 9298240007368016167084))) (node (node (node (lf 9740205138888510980100) (lf 139104060407996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 10201653272) (lf 12416508041) (lf 12416508041)) (lf 869299194305052832) (lf 14832853149)) (node (node (lf 46732801122323) (lf 3195163) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 100065759117336) (lf 132503030849709) (lf 132503030849709)) (lf 40136939708425) (lf 59930162520101)) (node (node (lf 101715631349897) (lf 3342667) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737953558553) (lf 116561655005256) (lf 35737953558553) (lf 35737953558553)) (lf 5436465223) (lf 16712016073)) (node (node (lf 10625473221738958618640) (lf 3449251) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100906021021) (lf 1540278906820018198) (lf 132507192090831))) (node (node (node (lf 1417349) (lf 211114689232960) (lf 1417349) (lf 1417349)) (node (lf 58827831894059) (lf 14630838362) (lf 58827831894059) (lf 58827831894059)) (lf 55530236715075) (lf 69825364451359)) (node (node (lf 117110136348821) (lf 3211559) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 105565196386356) (lf 3959840787) (lf 3959840787)) (lf 119311039013061) (lf 129757741613220)) (node (node (lf 120407194837147) (lf 3490135) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622839) (lf 136353669906516) (lf 16711622839) (lf 16711622839)) (lf 16040845519) (lf 13355938164155175485482)) (node (node (lf 3422871587) (lf 3473791) (lf 3422871587) (lf 3422871587)) (lf 35738356244511) (lf 16711885015) (lf 132507192107217)))) (node (node (node (node (lf 1335429) (lf 206716307046456) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 12885426181) (lf 15369347237) (lf 15369347237)) (lf 140200686117023) (lf 51133398278171)) (node (node (lf 927837191354318982) (lf 3227913) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 12215001142) (lf 15906218155) (lf 15906218155)) (lf 8412670170696942895236) (lf 14967087313)) (node (node (lf 118208171548823) (lf 3473719) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366442524820) (lf 128655075131446) (lf 103366442524820) (lf 103366442524820)) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 12684894365) (lf 3359079) (lf 12684894365) (lf 12684894365)) (node (lf 11584825526706189451290) (lf 16107995236) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5839151123) (lf 130307900350669))) (node (node (node (lf 1351813) (lf 1925307) (lf 1351813) (lf 1351813)) (node (lf 15503646887) (lf 1966085) (lf 15503646887) (lf 15503646887)) (lf 106115691421873) (lf 68725718605909)) (node (node (lf 3422740499) (lf 3195157) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 15436226662) (lf 11879702695) (lf 11879702695)) (lf 118211393167559) (lf 7181475939)) (node (node (lf 10330428900450345598996) (lf 3457347) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 105015777091751) (lf 139650460008506) (lf 105015777091751) (lf 105015777091751)) (lf 7315628109) (lf 136904835915977)) (node (node (lf 10805829783) (lf 3342703) (lf 10805829783) (lf 10805829783)) (node (lf 68723839311901) (lf 138555109113976) (lf 68723839311901) (lf 68723839311901)) (lf 119311307415701) (lf 1957999))) (node (node (node (lf 368657) (lf 8523604031) (lf 368657) (lf 368657)) (node (lf 15637815461) (lf 12214919222) (lf 15637815461) (lf 15637815461)) (lf 4765294659) (lf 16980353237)) (node (node (lf 46732801187861) (lf 3522847) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 116558433779736) (lf 12953460909) (lf 12953460909)) (lf 12101424440460528091144) (lf 13134568226422340206660)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524816023605) (lf 126457259802696) (lf 66524816023605) (lf 66524816023605)) (lf 7449731143) (lf 61030211084363)) (node (node (lf 10805829785) (lf 3187075) (lf 10805829785) (lf 10805829785)) (lf 139101174472877) (lf 119311441649815) (lf 132507192058031))) (node (node (node (lf 1679533) (lf 3195139) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 15436144742) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 12913288357382577569822)) (node (node (lf 7822230220957885309060) (lf 3162411) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638579237) (lf 119858847760436) (lf 31339638579237) (lf 31339638579237)) (lf 8560262142083443769540) (lf 57731273482279)) (node (node (lf 981886983818403986) (lf 3440987) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622745) (lf 125358687682646) (lf 12416622745) (lf 12416622745)) (lf 114912858317001) (lf 1941613)) (node (node (lf 11208532131) (lf 57349) (lf 11208532131) (lf 11208532131)) (lf 69823350956063) (lf 136903762043033) (lf 132507191877809)))) (node (node (node (node (lf 1597575) (lf 16711876792) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 14227767301) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 52232909840411)) (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 12886089792) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 14966988961)) (node (node (lf 118209782145171) (lf 3211577) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 14832607389) (lf 3506535) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026805) (lf 128658296356966) (lf 35738222026805) (lf 35738222026805)) (lf 1744981) (lf 139104396091621))) (node (node (node (lf 319495) (lf 8389501021) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 16912449541) (lf 127005875364007) (lf 127005875364007)) (lf 106115691323553) (lf 68725718556749)) (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 1966225) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 6913024067)) (node (node (lf 88520954929301) (lf 3375433) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465954168982) (lf 119859653066816) (lf 104465954168982) (lf 104465954168982)) (lf 14027432133) (lf 132506789388489)) (node (node (lf 12819095707) (lf 3424627) (lf 12819095707) (lf 12819095707)) (lf 106115557187765) (lf 120960776315028) (lf 69826438324303))) (node (node (node (lf 630789) (lf 17114718399) (lf 630789) (lf 630789)) (node (lf 828759099600830600) (lf 12886007872) (lf 828759099600830600) (lf 828759099600830600)) (lf 5033746499) (lf 139103053717709)) (node (node (lf 99516071190675) (lf 3293473) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 126454038577176) (lf 3691421747) (lf 3691421747)) (lf 12101532530700077006856) (lf 13134568226422339960868)) (node (node (lf 1269787) (lf 3424597) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 138551887888456) (lf 106115288719541) (lf 106115288719541)) (lf 14027448519) (lf 59930564976683)) (node (node (lf 12953329821) (lf 3416479) (lf 12953329821) (lf 12953329821)) (lf 7084401006900703232156) (lf 118761685827734) (lf 131407411994799))) (node (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 1053944578930204834) (lf 1966215) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97926681079912863791333380) (lf 14967070879)) (node (node (lf 30238650343447) (lf 3178801) (lf 30238650343447) (lf 30238650343447)) (node (lf 29140480991253) (lf 16107601972) (lf 29140480991253) (lf 29140480991253)) (lf 8560262142083443769480) (lf 61029808136231)) (node (node (lf 6241361947) (lf 3277149) (lf 6241361947) (lf 6241361947)) (node (lf 16711688377) (lf 136353804124246) (lf 16711688377) (lf 16711688377)) (lf 16174948559) (lf 68726792478797)) (node (node (lf 29140078338083) (lf 139269) (lf 29140078338083) (lf 29140078338083)) (lf 69823216705583) (lf 136903762026697) (lf 1085498367919587536)))) (node (node (node (node (lf 873787397950718084) (lf 2089213) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 14630469637) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9371806279240076607646) (lf 12765570287955624935450)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 14228267092) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 14564335777)) (node (node (lf 7896026202252887867526) (lf 3473723) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307680279) (lf 117660227125306) (lf 34638307680279) (lf 34638307680279)) (lf 5167996997) (lf 66527500738633)) (node (node (lf 6375612447) (lf 3441003) (lf 6375612447) (lf 6375612447)) (node (lf 33539064504365) (lf 139653412798566) (lf 33539064504365) (lf 33539064504365)) (lf 51132995510293) (lf 139104396091565))) (node (node (node (lf 1368199) (lf 16980484317) (lf 1368199) (lf 1368199)) (node (lf 15637733541) (lf 139271) (lf 15637733541) (lf 15637733541)) (lf 106115288670369) (lf 12839492372788570325020)) (node (node (lf 1220629) (lf 3473689) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 16912621692) (lf 16040583343) (lf 16040583343)) (lf 8486430125394151096454) (lf 106993846205060452603936802)) (node (node (lf 119307817394327) (lf 3162443) (lf 119307817394327) (lf 119307817394327)) (node (lf 1515577) (lf 16107700288) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 15638241481)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 1761367) (lf 13503584176538449985582))) (node (node (node (lf 1286289) (lf 8523849849) (lf 1286289) (lf 1286289)) (node (lf 1044936280432230536) (lf 14228185172) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 13624729795) (lf 52232909938767)) (node (node (lf 117110136283283) (lf 3195173) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 138548666662936) (lf 3959873587) (lf 3959873587)) (lf 110514274869385) (lf 130307497435301)) (node (node (lf 50031738707987) (lf 3359063) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526455) (lf 125358553464916) (lf 12953526455) (lf 12953526455)) (lf 14966972619) (lf 13355938164705535475786)) (node (node (lf 2885984291) (lf 3359103) (lf 2885984291) (lf 2885984291)) (lf 9298010295745849426076) (lf 119311441764553) (lf 9372026984762366017710))) (node (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 16912539772) (lf 4094009387) (lf 4094009387)) (lf 117111747289283) (lf 17114587343)) (node (node (lf 47832447049751) (lf 3391797) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363464596172608782356) (lf 102266795671606) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829979623499) (lf 13208337187768711561254)) (node (node (lf 6241361941) (lf 3514795) (lf 6241361941) (lf 6241361941)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (lf 16174948553) (lf 13429720636300764741676)) (node (node (lf 10773348923200854310916) (lf 10200743941) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115691405495) (lf 14564270233) (lf 1085498367650955440))))) (node (node (node (node (node (lf 548899) (lf 203416228479026) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 12214902838) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372703) (lf 52233044189259)) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 12080021521) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 140202699579551)) (node (node (lf 100615582834835) (lf 3359031) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447573) (lf 119858981978166) (lf 103916265447573) (lf 103916265447573)) (lf 12175328513094859710530) (lf 131407143297191)) (node (node (lf 12684861595) (lf 3457381) (lf 12684861595) (lf 12684861595)) (node (lf 11584834534455804051498) (lf 139652607492186) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5704933395) (lf 132507057873101))) (node (node (node (lf 565253) (lf 2089179) (lf 565253) (lf 565253)) (node (lf 15503515811) (lf 15436128358) (lf 15503515811) (lf 15503515811)) (lf 4362575905) (lf 999920078253801626)) (node (node (lf 3422724115) (lf 3326223) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 15301640209) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 122060287901856)) (node (node (lf 31338296188951) (lf 3522881) (lf 31338296188951) (lf 31338296188951)) (node (lf 11437233557518980268054) (lf 16107651130) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315529805) (lf 136905372803303)) (node (node (lf 6375858207) (lf 3342701) (lf 6375858207) (lf 6375858207)) (node (lf 35738221977629) (lf 16644964472) (lf 35738221977629) (lf 35738221977629)) (lf 1531274456545656852) (lf 8855504637150434525356))) (node (node (node (lf 13490135177) (lf 2089087) (lf 13490135177) (lf 13490135177)) (node (lf 15637880999) (lf 12080021511) (lf 15637880999) (lf 15637880999)) (lf 869299194036617376) (lf 121510733455565)) (node (node (lf 29139004497941) (lf 3244315) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 102264782405656) (lf 12953460911) (lf 12953460911)) (lf 57729259986953) (lf 59930430971941)) (node (node (lf 119309428072601) (lf 3408207) (lf 119309428072601) (lf 119309428072601)) (node (lf 66524816023607) (lf 117661166649416) (lf 66524816023607) (lf 66524816023607)) (lf 7449747535) (lf 9150666052579048063176)) (node (node (lf 10625612834976808796176) (lf 3473785) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115557138605) (lf 1540282755446259734) (lf 132507192090799))) (node (node (node (lf 1679493) (lf 211114555015232) (lf 1679493) (lf 1679493)) (node (lf 58827831861283) (lf 15301640199) (lf 58827831861283) (lf 58827831861283)) (lf 46734412128323) (lf 69825364418639)) (node (node (lf 6641530511650192507012) (lf 3227943) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 92484965266054652776169490) (lf 109963242962996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128107132035269) (lf 1062977070777794724)) (node (node (lf 120407060603027) (lf 3539287) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526453) (lf 138552693194836) (lf 12953526453) (lf 12953526453)) (lf 8781650092566125297862) (lf 16040960235)) (node (node (lf 3422904355) (lf 3178881) (lf 3422904355) (lf 3422904355)) (lf 69823350956091) (lf 14564384921) (lf 132507192107185)))) (node (node (node (node (lf 1597573) (lf 136904835801273) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 12885991488) (lf 15369412773) (lf 15369412773)) (lf 105015911309471) (lf 51133398212635)) (node (node (lf 1187857) (lf 3326217) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 12482723857) (lf 11879686309) (lf 11879686309)) (lf 8412670172895966150788) (lf 14967087265)) (node (node (lf 118209782161559) (lf 3506487) (lf 118209782161559) (lf 118209782161559)) (node (lf 101167217803412) (lf 16107618358) (lf 101167217803412) (lf 101167217803412)) (lf 129206375243971) (lf 127558852591782)) (node (node (lf 14832378013) (lf 3408231) (lf 14832378013) (lf 14832378013)) (node (lf 11584834533905444192282) (lf 136354743648356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6107586627) (lf 130307900350637))) (node (node (node (lf 1613957) (lf 1794235) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 1966213) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421857) (lf 51133398294557)) (node (node (lf 5570224147) (lf 3227925) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 15704342545) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 6778806339)) (node (node (lf 10330428896601853558792) (lf 3342661) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015777091735) (lf 109964048269376) (lf 105015777091735) (lf 105015777091735)) (lf 14027432139) (lf 16712016103)) (node (node (lf 12819112095) (lf 3482023) (lf 12819112095) (lf 12819112095)) (node (lf 68723570810925) (lf 139654620758136) (lf 68723570810925) (lf 68723570810925)) (lf 121510330671253) (lf 69826438324327))) (node (node (node (lf 630801) (lf 69826438225983) (lf 630801) (lf 630801)) (node (lf 15637880997) (lf 12482723847) (lf 15637880997) (lf 15637880997)) (lf 5033730115) (lf 14832803997)) (node (node (lf 83417800140907063963435012) (lf 3178785) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686381) (lf 117657945423896) (lf 16174686381) (lf 16174686381)) (lf 99135754491495030974873608) (lf 13134568226422340206628)) (node (node (lf 7969822186296669536392) (lf 3342675) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279119897) (lf 128656283091016) (lf 66524279119897) (lf 66524279119897)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 12953329823) (lf 3219847) (lf 12953329823) (lf 12953329823)) (lf 139101174472861) (lf 122609976533143) (lf 140203907735759))) (node (node (node (lf 918828892453732484) (lf 3219847) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 15704342535) (lf 129204361715875) (lf 129204361715875)) (lf 55530505183301) (lf 14967070935)) (node (node (lf 1237015) (lf 3195179) (lf 1237015) (lf 1237015)) (node (lf 31339638579221) (lf 125356405981236) (lf 31339638579221) (lf 31339638579221)) (lf 7969930299079227113608) (lf 61029942616103)) (node (node (lf 1286173) (lf 3490139) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 126458199326806) (lf 16711622837) (lf 16711622837)) (lf 14027448525) (lf 68726792478821)) (node (node (lf 11476967587) (lf 1105925) (lf 11476967587) (lf 11476967587)) (lf 34638576148527) (lf 14564368585) (lf 132507057856721)))) (node (node (node (node (lf 1335443) (lf 136904768684216) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 14228168788) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 50033349713947)) (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 13422362641) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 14832836817)) (node (node (lf 118209782210711) (lf 3359035) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772796951) (lf 105565599039546) (lf 31339772796951) (lf 31339772796951)) (lf 1053962173398221003) (lf 66527500755045)) (node (node (lf 8117414157133615939732) (lf 3539303) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738222026797) (lf 16108011622) (lf 35738222026797) (lf 35738222026797)) (lf 51132995625029) (lf 132507057823949))) (node (node (node (lf 581639) (lf 8389500989) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 16912523388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557171377) (lf 68725718556701)) (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 16643981329) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 6913024035)) (node (node (lf 84122774184073) (lf 3408201) (lf 84122774184073) (lf 84122774184073)) (node (lf 101167352037526) (lf 125357211287616) (lf 101167352037526) (lf 101167352037526)) (lf 14832771277) (lf 16175145189)) (node (node (lf 14966579355) (lf 3473779) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 118761551593620) (lf 69826438324271))) (node (node (node (lf 368669) (lf 17114587327) (lf 368669) (lf 368669)) (node (lf 1044936280432230564) (lf 13422362631) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 97322144410151951708749891) (lf 139103053717661)) (node (node (lf 117108257235091) (lf 3424547) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 128653061865496) (lf 3959857203) (lf 3959857203)) (lf 114912455614661) (lf 130307766132933)) (node (node (lf 32437539397651) (lf 3473749) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416639157) (lf 139651399532616) (lf 12416639157) (lf 12416639157)) (lf 14966989007) (lf 61030076801067)) (node (node (lf 12953329817) (lf 3441021) (lf 12953329817) (lf 12953329817)) (lf 9298023808194401697964) (lf 999917878962077846) (lf 140203773452495))) (node (node (node (lf 385055) (lf 3293443) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 16643981319) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 112713432342723) (lf 14967038159)) (node (node (lf 47830836387863) (lf 3211569) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638464533) (lf 136351522422836) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443753096) (lf 13208364209916567371846)) (node (node (lf 2214830101) (lf 3342685) (lf 2214830101) (lf 2214830101)) (node (lf 136902151184537) (lf 138552827412566) (lf 136902151184537) (lf 136902151184537)) (lf 14027432137) (lf 68726792478765)) (node (node (lf 55528894275619) (lf 1187845) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705567) (lf 119311307448473) (lf 1085498367919587504)))) (node (node (node (node (lf 1089541) (lf 2072811) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 14630821978) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1581121) (lf 12765561280206010400794)) (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 14362001425) (lf 3154468903) (lf 3154468903)) (lf 56630151012419) (lf 122060556402896)) (node (node (lf 7896026205551489900678) (lf 3506491) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 30239992635415) (lf 119859250413626) (lf 30239992635415) (lf 30239992635415)) (lf 6241755211) (lf 132506789404901)) (node (node (lf 2080595991) (lf 3457387) (lf 2080595991) (lf 2080595991)) (node (lf 33539064504349) (lf 16108044394) (lf 33539064504349) (lf 33539064504349)) (lf 1531274456545771588) (lf 139104127590605))) (node (node (node (lf 1630343) (lf 16980484285) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 1187847) (lf 12416589991) (lf 12416589991)) (lf 7121298999747529801888) (lf 14832853205)) (node (node (lf 29138736029715) (lf 3490073) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 17046683665) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489772093574) (lf 1876069)) (node (node (lf 119307280507017) (lf 3195211) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558581) (lf 136352327729216) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 136905372803273)) (node (node (lf 8191210140627843104918) (lf 3375481) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 52232641470487) (lf 13503584176538181550126))) (node (node (node (lf 1417361) (lf 8523849793) (lf 1417361) (lf 1417361)) (node (lf 1044936280432214152) (lf 14362001415) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 111063963566275) (lf 69825364451415)) (node (node (lf 99516339658901) (lf 3227941) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405347) (lf 139648178307096) (lf 3691405347) (lf 3691405347)) (lf 119311039013063) (lf 129757943210180)) (node (node (lf 10404224882845128286226) (lf 3408215) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115288719513) (lf 126458065109076) (lf 106115288719513) (lf 106115288719513)) (lf 16040714443) (lf 13355938164705535475754)) (node (node (lf 3422855203) (lf 3383707) (lf 3422855203) (lf 3422855203)) (lf 1564735) (lf 136903762043093) (lf 8855513644349823500462))) (node (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 17046683655) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 17114587295)) (node (node (lf 84022336846697872777953286) (lf 3424565) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363446580124630417428) (lf 105565330604086) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 50033081278531) (lf 13208364209916567142438)) (node (node (lf 6241624093) (lf 3342691) (lf 6241624093) (lf 6241624093)) (node (lf 33539064487979) (lf 128657491050586) (lf 33539064487979) (lf 33539064487979)) (lf 8855378520966094717072) (lf 13429788191944845393964)) (node (node (lf 11611185315) (lf 10201636888) (lf 11611185315) (lf 11611185315)) (lf 106115691405487) (lf 16711884953) (lf 1085497268139327664))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c545028215033e03bc02889f5004a008c001800113da328450082ff11f6221c48b895d13622774376821f144a238c472886b10de233c462815f02c2162461d865d0442071c14f8905872a0e1a376c6ed0dde201c2c485bf143a21444138a3890eb281410a887511d328c41b2833690eb281410a880d138221f447e80250046328419b8a0106ba318a439c88512090be610a8127033e03bc0288003000227b450c82f90e2a21cc5028103116622dc650886f10ea280446288e902be086c10f82d7054a0a7c6438a3118b623ec443891718d121ce17c8a19024e0c7c4398cb3146132d61ba82d304b932ce38a8c4690e71c5410a8c87144a21cc622ca0d1962288438e8c4499631c54013802500460084387870b092612c45088a2d05a61f2444f8a3914020bfc47e887d126e21742668a350ad232be3ca87fe90e7289438a821510e5321e38a81c10e2e1c6c5168a211422321c656ca0d19470b4c6514cab947232a640e8a34994f0f340374ca393ee27bc00f85e30afa1ff435386a90ffe19dc33d87970f32023403782bd032a1112643c1c10bc6321a17cc215024e067c0778051000600044f682f9140a040c45988b710de21d446288e902be086c152829f1942280416b8ca31462316c47d8887122e0e1c1ca8ca5941a327c6334ca3804a008c40689c113aa23f417f4ca186ae0cda17cca19024e067c077831f06420be45188c47193f1d045164c9d8b46326e44189589933009c01280210da2260c64bc87d126e134424985d4992b1b44649c5a31923261c4d78956991f2564644c97d1205305e1ba8812979327544a9442786de205a1c1cbe712010be650c812305f20e0c10a89f513da21cc51282191912284440689c7110224e42138c171791109e0108027101a271c440893909a2124c4df88871362086402980510006000446288ef02be0584213826b0d66301c50a85db0ba9109e40689bf110e245c2138386991b218451c4c8b8f2a1b82644cc89143131ce63985d29913178c0e08a2d190f15f443086a718e719e451c48738e16218451c87c914590e0e4398a2518e60e0a473c2ff1402227e1b3820f04ad1bce4ef89dc85f3283450c821500a20094011800105f228240af88c510de227c37988e7144a203463989c1144221f447e82ff140230c61b383b518291bce10a89f513da30c443980790432289217cca0d14320854012802305f21bcc4738a25101a26fc4e0888710fa245c47e838705fe0e4c500836718e631f660a8a2098e71aac6414c15841e0c2a473c02700423054508880d138e220449c8c3909a11bce013802110e6289440689c7110224e44738a1109a21bcc641838291cf1d0c51648738e5628b21c1cc7d14410be65068a19042a014c4fa800313da0a7c1c182f914020d9c6398079113e2284437887311de239c135821d0d66320c510820f18fa31e412b4c85982226fa641c027004a1b44640cbf5101931f639b8a2c98e730ac50682f914020d9c14f821500a227d46188c7d18e631fe43588cf038d31f6506821513ee27bc00f8a25182a012412e8c7985a628b2618cc3118f2289263dc49b0ded31e60138025101a27044e3887d1102260c49c8c1714221cf45108c778d561b42639c05300a2000c00088c311da0584639826a986330546184c75927226bc4e34c738f621acc4c689b10dee124c24d8a111866301c50a4c71904628d2637c5750d4931b62f88810844327d400189ed00f208844508c6b937a239a634c387072a2834633c36110253196629881298c72834213830298c3221c48b4c5f88120cea62ec7c90e21316e16b8c59804a008c17f4c5786c2205262ac4b11865314e1b58c5185fe2802613c721102124ee441893a982b009c0128023182a12c44e08c3310fa28544a989830b4620043688c26989f128c2e0854f0ded31364288c4b92c227144f14c4986d6204a623c5e5102131165088c3f89621c3a60acc15187d310e35988069883162432e84a30b8130fe4068a30987b0d5460f4c3b8b8230e6249870e986f305c5084c358b06168a619c5dd0ba930c65088c17185f24e44408c2d938e2032615c887185326fc4064c2794421c8c3874c258f921ff2611c5e30cf21a9a17cc02500460be44068c2197e623f260bc0270042305a60fc3cb089130761ad833698371c9c4084c19879628d260bc4d10a8a135260ac4b10e5a1c3a609c2d707420bea608c9df1319303e23886d0981b1aac3674c0b8bfe2052604c3c700dd301e2c18806980b177c2e94c038dc61b8429e879900dd300637186e10a7a12225fcc56317f12ffe3ec856301192ff6356876f0eb92fee4ef899897f30af40464bf78d5a1d925fac98317e727544e04bf186461be45f7c90d17db26bc4c94beb842e08645e5cbcb00112fa623586cc97cf22044c34be581f20c925f0cbe112b92f8e43e88fd05f92f86443895097bf23ec17e4bd3801207e45e94bdd939e23425edc89f1127016c437889297b321a40044bd7819a2f560048bd380b621a44e6889097a3277c4834bcf910e12744c686f68f271e4c3c8806e979b12c42e84bcb80f221b44e7889e979321bc5e3c89f00f12f1643f89d6978726c44ef89be9783043c2ea4bbf845a1c3a5dec0e3061d2eee10786e297730d3457f4bb7976a2bfc1a68ae0976b0d0c1a38ae497672e9c5c68717172d) (q (ReplayFast.packedGroup 6 0x4cc45e8881127222c45008cfb0726057c51c86eb141a0d84204844119660ce20afc021004604cc45e8881127222c45008cfb117621f447e802502be28341b0894914120e0417f494987fa0cd2462c22d0e1522c60138021183a0d6c40987150e8a334c50846eb905228241cd8ca882bf217c51a882314123354500839519f5040e001819f01de014400089ed14321bac18a8103116222cc435886f129223140af8c6513ee27bc67f833d069e0d445008a0d194208a46398409080e28e4046885d146a28b41e586770aea0b4c18585d9047a34062b187fc99ff008c0108133117622f443e888111fa24e462d8a0105f228344fb89ef00aa27d4013802118e61014203808d0a8619dc2b585d9092612b42668a1099fb12c43844c7d8e2e31f267dc025004600840998303196222ea632ca3100a2067c00089ed0dd60c5408188b310de23140af8a190006320c6324ceb85720232641c33d190531960118021026622ec43e88fd18b628042f28cbc98a7198c3da88508dd7286400180ef0046008450286eb141a314c18c831d18ca28c409988bb10fa254c6758cef998e28e2675c3f319d531965068023004204cc45d887d11fa3192674c36b102932c64ea88fc98a7000c0778023004233a410a831b063e04cc45d88bf10fa220c47e89531392314c51c8c65146219e46588a11193f178c2e94c65993e00940118c6498a7314c6778a3099f31c6c4064cef842a33bc5088cb1901a1c6c38e8a2519622882677c5e319de33de50a8cf5986a2874679c66f0ba5314e2f280250046314c40a4cf18bd23142677c9f713de007c61985d30ac219ec04682c710ba28d4516864d0afa1d0c35485b10ffe07542408ce699d3000c674833d0692320c5184ced93aa260a674c0270046008409988b91176221c43e890712a60c8c40282dd0b46282450a8ce9146233b44148a3899db008401181331172221c483832305ba33ae504885d18e133a62ef8ce499cf1e740374ce586ea2052671c9c919c325f445f46eb8dd6286266ec8110e7e28b266bc85f146a28b439f87270c9a12f422c85b099a31ebc3804ccf890216c2628c7451021270e43f89c29187273446146eb940a0d14001802300421bac0994c4590422872375c8b9110e241c07786eb188a207451c83eb06460b7466846eb81de0c7c3758c45946a218c42f8c4514611bae40e8a3910c228c42f288bb10fa23f40128023102a0dbc6284003833e03bc093800301f2335c37545098a12117a375ca0d140a070402889f50002071c467886b1186057c0b0858919ba102451c865f0dd628c46708a35004a333c66a8c1314013386012802319be280416b8ccf05fd1bae2048a390dd6217451a46eb8382102451c83df004a008c3758cdf87960d54224830b04720cda66eca05198b331450646eb94020b5c17f88fb11fa221c43e895d136227744e085c1100e214440684930dd61eb438a87091449335e00180f9140a049c077802500460be45188cd7146a33545008ccf07520c0a66dc3651029336601380231999335e07780250046333c66a8a0105fe0b5c6684cd5804e008c0108c1d06b6205440985f10bf61c5450a8a110b02168c4a9887d126e334e268849d045a2892668c8231411333e01380231206220c4ac8365102a17c450a8ccd8b02168a661c35b066930ee40388fb13be26c23d0c47d0b6110963d0806e8007000c2128cc31875332e3978c1698770f7c50681c106ea30ea661ca1901de330c622cc451471330e0cf8051000227b41f383eb02be040c46289cf116510960018a19024e067c02889f5000227b42128cc318ff040c63f88b0998703bc18e8a31141a0f7c0e080250046330c50082ff1206220c4ac8cc714720fcc42e8a09145a28d41dd8cc985a61112663c827143a30d46348a14998b0d7419a4cc3941a0f7c1b381c1187533064e08c6393aa274a10fc8510de623ea001ca19043e28c4001812701de318c65c8a04997f177c40a4cbd86b6205265dc22d066d30d60138023186932e61b285e5102932de33d85d29967090c4094c998bbe2042631cc991402318c5128cad8e5e32ae1b788129933009401182d505fe0c8c646cbd111f5320e64f881298c7179463182d51402327c2134c63804a008c1918907110e23ec17f8a01084e32cc3a2873b142228843558c98988b1794631421f9432000c093819f01de00044f6821f020622c443588cf188931e632d85d298e70d5419a4c698bb6318e33c85d2988b01444fa82f9038d30ee516891785a6111a474c6830bb1087e0e0821f05aa0b745008a0905f228341b383b518f21122473c2f9141a0d9c1da8c7d0e2e320a110c8631955087e0e08323120e221c47d89bf0442087c51282f9141a08ac012802305fe28041b386ed1472217451a8a2d079621d616984488ddb27dc4f786ed0d0a1a1c04646ed93ee27bc2ec84b90e0e0234206885a843f203438a81c10e2e1c6c10f8a2d144232b45084221901a1c541108a25188a0be617c8c8c88231eb438542f990c632a2110c80d0e2a00940118717145a288410f8a0d05a6239a10fc71b1422178c4308c72800703bc17c80f90006281410a83df06720d742128a0c800703bc17c80f9140a085447480ef05f203e45028003042a328419d833714020d7416b8a0d14121044646400381de049c17c80f910ea) (ReplayFast.packedGroup 6 0x1ab436684611aa22a642388a9d0df62ae46a98bbd1aae2a241a785f31509355e19e809d01360c3c18580e3150a0d4454a84470796102455e8d5590ba2b025dec33d151a0d0c1a48a89177a2a126a9cab10d5a07cc2308d51153211c454e86fb157220344df8887131a1afc04f809d00c2017c6a987ad0f5e1fec560881d0f51354e37b849d0bb62a8237dc09f013a02642ef85f90e822a8454287fd04b2097c24e87ad042a0cf41b2836f0df62a34544899305aa03e4440890d064d3546374809f013a026403f807d14821d0c3fe825909e2097c3d6821509260cf437d898d110e26fc4068ab906ca17a411b801b0981353e1a682d7072a0bea612c09f013a30926a6c72b1569352e3fd8ab49a9308b419d4d479122016a698c09f013a1c546984d458cb61a926a1c5811a83032c2d04d3f8e3a34f623886cc9a77324c3664d398b82168c249846109e12f6654c871b156a3094556486b90d62f6269bc49d0b8134d66968a8c9a5f34bc4e44d338eda34c63ff8ab49a4f1c5404e8d269a5f326c2d04d2d8812111a695c09d0136218c54a883b10ba0e4c1d08ac1088a100c5484d2981960bf2693cd051569349623886cd1922167a691c26304ce186c30c815902ba140c27e8bd4927b273449e43d988b614c424743d787b201a41eb4d218d561ab45cc87c1174132ce2bd8cb29a3f0d7468ec22d04b9329e1e78ca69a3714e429a86de9a331f34118870a9a2f0d741994d1583aa194c3514a0989722822689c53f00de194c3d44d118a761222687c5e516d9343629d848e9a171f343fe4d098136027c55085e50d4d341e3e48aac9a0b017c030809f0f521ffa681c2d505ae2bf44148b1489bf174c26f85d899ff06b40dc844499ef157c2a987fc933320ec4e88887133226c43ae8611100d33be3e785730ff9339e1b981d702a1337e2fe86a699bb0f2c1864cd7895e1c22663c5e10ba92fce5f9880c998b19dc34f4ca589621752651c7290e1521d60eb887498ff0b4c63bc72b0ffd3196169844098b7088c12d4c45844a0cda61bc9af12712f7633b84ad0bad28263e5870893df2f244e049ed910627224b9c2150e1525265e485a69247085419b48bf867a204a437c9c512c11bb65f085c08c7b277c4ae43b38bda2052110cc111301000e1108a24800303bc6328a31000203e45028003069e0d445008a0d067a339a110cc771441014e10780518e6e1b82001c00101f228146328a3101ee000c077822100a228145068a3908123312028ca0d00a601444fa80250046008442e8a350dda280431e8a1519b2254c4ac887d110622ec48181330606316c0e383b311a2273c491463d946a015402889f5004600842ca88211046287450485890cbe316c47d88fd110e21f44b488bb0c3604cc31e81c717ba25ca376ccdf038222fa0cdc49d0ded00060778c6514622864376886f140a0be4506834f00a227d40118021000227b44a4887d117604cc0cd8c7e929323f462d8a0911cf0d744a4486f98ca28c41a780250046008416a82ff11fa240c43e8883117624dc4e08959026620346328a3101ea03bc17c8cef141a070402a805113ea009c011885d145a28d40e388d110de25cc4738a2513de329450a49ef804e00842ed864d18aa17543548cd71421239e38a87170e3628846518a108ddb319451886ed140a088450680ef140228646398409147227dc4f78407080a02341aa833710ba28b451a857505a60f2c33b830b0bb208f45fc87fc84433194518822118ca218451846ed81de31945188a0101ea311451c82f9141a0d2450c805113ea008c0108cc7026607040e38679119e21ac44e8c37101a1c5451686ed144a239c1ef8c8386ce245a376c7c910b6102c376870a986f31a450a8679004e008c01089c1138e21f444089531272337464148e783820d244738c37101a1c6c5168a11190f15f46114c37869227d44f689bf1382271c443887d1102241c4a989390646320c64382190bc630dc03c4cc7917621f44a98cc6988b31945188a0105f228341a48a19004600846228133038221745168a35079633d61b38874988b22ec43e895310ba28b451a83cb19ea285461a8c4499eb27dc00f85db0c9a16d442280e518f933762f185a7142218a42ec86a519af124c2b484cc99ab0ed418548e78692200c16e88e7141132962d38c350c75229e4bd887b80f221ec4534c8398d233da632cc8318c9325e1d0838898cb325c07c8a0501de335c6528025004617c450a8cd5140233644ac888312060c0c1d4839518c9335e66d8a04992f28642f28c9719ca283264bc0ef1432335c50a8cdd1422204438a8cf5004e008464b895299af30142ea856118d228e440889ef19ad306622c84bc82bf1e5c03741039926303a001c00301de040c07c8a0502be30645184c77804e009463b4cfb890a1b7a60cc2f9141a306419e834f1402339e4fb89ef003e31cc65084050812101c51c808d10ba28b451a82d30796337c2ba830b03aa08f4105806f19a71e6c3ff4cb38f2e1ffa60cc2f9141a22fe0108023026622fc44189c9117621f447e835d1832280462d8949141131f63cd8ce698330d746398ca1101a10241168a39144a217460c8c7c995310246394c71978a23fa632cc71141122f65e2895482bf03bc001810301f22814641815e91631aac37b46eb8d561bf20afc0230042))) (q (q (ReplayFast.packedGroup 6 0x112456083cb1b4b217455e4d35813a026c19e83491a69368e1da841c9b43160439c872115322ab424e8d9f8dda361a6cec7331569366e31e89be9b331e5455a4d95817a032c1868a8893db03e42e1498792ca27b4406498392a203e4440c88712ba170a381c98305f90c7649387030c222ac43568ac10bfe17ec2f88a8515322a74065858108e2303c5448981130e221c440895d136227744ab88070b3e18a418e8ab49ae3170c42880ef01f20f7c6b8431d813e027404d87fd0d4a1eb432d88510b860f7c18e80ef1ae3330c5464d6387260bea493c61115621ab46b88ac1156a1cfc4938a990d9e08846b14d718c222ac4356881d157a1dbc3678981110e26346b88ab49b2319cc3524d718e7e35c454c4d4d8b02167a69cc7ad0ded34ce04e809906ca34724c1c63d11f51c0e2fd870290ff160404f809913ba278c443887f12a2258469c47038c222ac43818a98924f027c04e807f00fa1db469987270fc61fea47ecab10c221c0e38185f115391c0e35688fc81db184455886ad017a03b454285f3153a1c0c2f6860115422a6447ec58108e2168c4ab8881130e1b4c6a68c0e8e072ac430880ed150a17cc54e80bd0d5a2ae42f385fd15422a642c0871d08e2040a076c0bd0c222ac435680ed0e06249c4c188fd1571361e2c085a09ae3018402f86bf0f522ac4356809f013a34143fd87270f5a349e0cd8aac93072af435f8ab10d5a027404d88631a4e2a54367844913060cf45f9493d93822032448c05b0a0a24f44484927903a249a6b7c7171787201c5e1880c9ac71c543938d951559249e55886110e061ab409189269aaf08cc3894c9384661c3a493cd57013e026c03f807b0c0a249c2d585db0d121a92493c605158202f447e8ab90d7e027c04d809900fe01ec030805d13f62a7407485830032324c2478a990bc62a84344865f0d4a18a42d0895112ae221c440895d130e170436784930e2a13c247ec5e51b0e2a82381c0ed0eda2ac43b78abd156a2074091809f013a01fc03e805d13f634cc3fd88450fc616ac39487270e0603a4301868b016a1762076cab1124e2ae4076876f157a23f41e58d6f152923f6076892715720e4c05e861115120d3c18188fd10fa27044068d4d956a1c546b140ed924e2ae41c98123017a184455886ad00ba27ec6a68a8901da0d3c18189011102261c367871d0bde2a626a6c39315621ab418483071a9a1b3c4c1898510fa21fc4e089d71b2235c455e8d978c5220ea6c8c3cb152a0d444064d4d813a026438a825e992734fc2388c92924f249c2f28aa0924f3644493876d1a99249e05e861115621ab46c34885910a249a6cac49d1b271ebc37b4d91817a184455886ad157a1dbc6c3c5fb0be22a6454e858108e2309664986d28c2307cc6128ab90c22361a6c7c8bd107518466c78a95184a2ae4308887d121236441b78a889b23203c19e81f3013a02641b28259151a085416a832307c20fac54888291581363e6128ab906ea07cc6128d87157136363938ab49b1703e46c4c2dd0649361e04e809904be34c63a08ab4978b20ec5e28984984b184443e8909131e27046988a9503e62ac4356809d013230945568717101a0cf41a88a8504aa179c2fe821515422a646c2c49d0df93096612880d067a0d1c6c28a8c984b1c5455a8c2510c22b026c2c09d013208b412a4d3183e62ac469886ad013a026c04c8d85067a0d9c1ae880d15122a3438a871705aa09645568ab5042a30941918ac107be0fcc22283bb1521361604e809b0132095412f82150e2a203422483cb15120d0c6a98a8d158208b45568d838f5e1be26c0c355089134c60f98ab10d5a1afc030805f0f5234c404f809d0132203419e825504be2ad410a872b0ff62ab43d686f89adf21846b74d7f88de1b326bec76f107535ee07c8d7987c20c926bbc09f013601fc03d86a51aeb20746b9c8210d1135c635f809f013a026c030805f157a1ea4431885d152a2b0455a86a5088e21643fd4d6f903a2b026b6c5850b0e2f526b5c6ad0ee211cc3664d698e4e204a6b3c90713be22e26a6cd4d1569359605e830e9a67027c04e8d329ab728fc4fb808f018203245ea4d4d813e027403f807d0ffe1fec40e87270fc51bee16e88068c2307cc04e80990df62ab46a68ab90e5e096412f8215045a0cf41ba836f151a2a5454482d5156a26cc4cd8ab10d5a1afc04f809d184a34143fe87ff15821eb43b683eb0eba201c191890b10fe278c42886111aaf20845524d4d8df62ab44d9898303e62ac4356809d0132356c6a68259045a2a3412f8ab5184a2b044308a9506ce358c54486cd05aa1c744038a990bc617bc6ab4d63813e02743b687fe9ac31714262812e90db273c4364bdb97b601e26afc4930b89356e0f986fb155a118436486cb1ab5357607c85c49ab7260c55886ad013e027404c8ab50e561ff412c825f184a08541168707067a2b0454684f110c22a644068a951a7e26fc1b38373153a221c5448a850bb6241c16a8aa101f20c9a37dc6fb1569356616a8324999b1d943af85210a091bee37489531562027c04e807f00fa333437d876d0ede1fec55e881d0fc5355e54e85811541354e04e809b069a0d0c69a8a949aa3031c17e4ccd83e6027404c87150e2e1c64364825f15722a641b785f50bd218045448a9d15422a145dec0cb19991bee4c181f31562) (ReplayFast.packedGroup 6 0x1ccc3ff87fd0eda1e0c3d68ab10d66204c4a989d512be171407c8dde92a7254c4e9899b1366167c2d0883b0ebe201c236846303ce09f46ad498d813e027435584710e32167c4a889df131a1bdc3d68ab50e821ff2441c11f1056220a4aec95101f2277c4ae85c4983f22f42cf4955938a2552441cd8d1105249e64886cc9107204468489271b4e220c55a4985938a2612441c813157a342408f809f013a18a468287fd0f922b0431f85ff0bf62a745428a99183e0cf442f884d152a0d841b58a8d11062a2260fc581183e2a2442f836b1529249e3908927155134266d28ab90c4634226d2cda11582369c6d24db18bba2f326d3c821023d244649489109b43209c08f4d9586ba11226c5c373087d35c624e8d4b8b821bdc699cbed12c5047e08f86231a0f027c04d86a697e7089c3854939935e24e42684a41956a1e5404f809d0e661ffa08fcaa50c4601740308629023e2a8468485db0bc6179c55c8a9d0cb22a6454285831b5229045548d0717e5322610787250dc525664ac8c8905f9349e230859e9a0f027c04e807d00fe207440f883d0fc21f8c38f87fe97e7027c04e883d1a95290638e84710b3e27765f98952823f2a9402e80610c52162408f8ab90be217fc2fd8a9d0cb22a1454c8a41155211c42cf895113be25744ee881d1582197c5f08aad11fa372455a48fd8f5a35c454480cb1b8a23f261ec0f9068a27b41f58bd99b5e0c92520c11f1572018402e85f10cb217ec54c85ff150a2a7455285890c522904560865f183e2a245ec8a95187a2a3407c834513da0fac4b2897d121e0c9416e8dba987b2a14314835b102636844208d94983f032c6c38da112a2277c4ae89ed0b822a3424e8d331559290608f8ab900c201742f88a4097b3027404d836b183d220e07c80cb05aa361c1928bd112a1047e552805d00c2047c32f8ac11106290640e865893271cd43ff49618d5a1b3a190c3210dfd2286450807891072a9408f865f1582188c04f809d0bde17cc3268a99150a2af46ee8863156a2a5444189078e2a341a441c80d138e26fc4d789df1326241c441885b0f5a1f246f18d2691070f7c2048403151a362c548487f81f2210e24e85c4823f2a942c48bd9158236c42de807b148218a4430885d156a2a5455e864d153a220c2fe8a8510861c544068d2f1b4e2a2461e811e9087027c04e809b0ffe372c42187ad088a0f7c42889e310fe27140658961151227b461e8a8c91072a7440485bd0c522a643018883138226fc4ea89df12a625742cf85c108c211c424e8aa9155a1e546edc71f0dbd36c65ec8ac1013e027404d8629067a36943268a9d1b522a142fe8a9910c22ad454a844910861ffc39b872b1b6136a61a88349069e2a545468c3d15112f6604f809d00ba01846f08ddb0e2a36a432c85ef17b1341e3fe871b1a0d36a66d48ab49bc320746eec05d00c22af432c88630be62a5469a8a849bb72a942c4862300ba018440689bf13be25742e0881d157a196443185ef0be62ad454a8a99150a12744f68aad151a1f246ecc40910b536a604f809d0e2a36a2615cc2b120d374e07783249a5707cc3674887904a1ea243ec44510520f72311cdd3157a37746ed8aa10c46196c314809d0136017c02e8dd91572218c54a8ab50c7e2a946f08d2b110e21f45468409088a20a41aa83dc90fb162443e8de69a570cf404f809d137e27441b38a891a561db43ff8de98e2a20326f3c9b1100e0b746f2c829152121f619e809f013a378c3fe887d0e2a261a6f1c7c90f862ab43598ab090fb0cf404f809d0ffa1fec38a876d101a27b44e08a8510fa0da44e98d2b1511378604e809b10ae111a6eccdd90c45377e1b28a8c9bbb376c311807f00f618fc3444ddb8c4619e45608dd3157a217455c8dd9956a375e2f88dd58e8220426e9c64d0c45374635986f69b9f0b5417d4dcd892634e2360c0bd08c216da311c6230cf21b026e5c09f013a1ff26e4c09f013a370e39387fc9b7f1db43664db98b3e30444a84db58bd2205a698c0cb05fd1b0634586c1157234c44084db393c6242e4e2890a995f278c4c8c9c513211b0656086230cde2a9454e85830d1636cc32d809f013a36e45448861152a36d454682d50d8226fc44389b1100e36fc5568dc915621ab45548dc3195e2ad26e4c81f1b65371e3c28ab49b8b1f0455a4dc38e3e2ad26dfc6b3103e2ac2360c629153a36cc56086230cde2a942c18db91512196c3458861152a36d4546834305aa1b045428883813e027404d880d0e2a2ad43ff884306e61122360c09f013a032c69785a10e2a25444ac8887110626c4481880705fe1b0455a8caf155136d6314809f013a026c6da8dbf150a032c69785a10e2a254444389dd156a1ffc3fe88430f5a11146e0c3df10a136fe04d80991b7b043c1af81509a5f032c697880c9b6b026c04c833d069e36d26ddc823152136e65608db31082208c6dc8861152936e604e809b00fa01ec61e841d088936de05e85a49b6b2a140878150987b027404d8c3c9b67188c030805d0cde19626d8caa917c22ab26d7c96512fa243a6d6c95f13aa26ca6d5c35b1511249e38a892697c3160424e84710b822f842cf462380fe01ec030805d0c46196440e86889b531ff43ff87c90f2a2ab438b8aa89b4f160404e809b137e2704443887d12ba254c4f68d87151a032c54483551952)) (q (ReplayFast.packedGroup 6 0x2dda53cc5890b8529d616e832294e31a14343801494db155c2b084f494d303941e4830c94cb03e42e34a61961a1dbc5844a5d82be01bc24386e494b30adc15d81f0846308c43894a558e521c22528c03f00761752526c6b31b0529261f383f315fd28de51b8a45974a1dbc5c94a37974a287c5c940ed81da2aa2513cd5b0ede1b3250fc6ad0d9927ee5cf876f171927ce016802b061d277e0dd811a93ab36bc19349cf95a203e458349cd8b6e064c2d849c5822a0cd24dec06b02d526ee01f803d0e2526e639c8816803b28bc00e49b5943626d24d8ca17136126be50789ae9353281c4d4497f946e25fa4beca3312f925e651d897892df28ac4b7496b942625aa4b4ca0312d125964ff8964929f289c4a749479446251a4a1ca0b1285249650f8924811b27ec0464039805200e24dbc02d1c490126014804880870244021404581220112021c031008501160188044811b27cc0464015802a0232009c01301190046008808c803b29d400e49b594c200724d8ca5d003926be52a801c9353293400e497f94fa00724beca79003925e6540801c92df29c400e496b94b200724b4ca4900392596522801c929f29b400e494794d200724a1ca5100392496532801c8107020c00e40818102007201fc03f003900f601e801c807300e400e4085810a007201dc03b0039016e492805a80132494004488f924a223a03cc97900f121de4bc8876927f25e44a148d592f2235243cc9a910f121c64de887091bf26f446f48b5937a22d2457c9bd115d22364de888c925b273c49f48ef939e23ba46ec9cf11b922b64e788ac91db273447648e3939a238a465c9c5119507ae4e281ea925727546ef492993aa25aa48cc9d5123122a64ef88a89137277c44d492193be25a244bc929112d06a649481a891f324a449048c1925223020c0c97d030102ce4be80b291b325f44b748d792fa259222bc9af08ad201e4dd8806919b26e440348cb936a201a454c9b1100d22964db88068d7b25fc35e4593929e164a2a8c9470aa1115e4968456913724ac22b42e791f20b9a0f5c8d703d5225e46c81ea835323340d4418191960602059c8a9016501e6452807880b7226c02d4895912a016a43cc89700b5002643c800890ef21dc004487190e20022734c715041e1c6c5a884850dc523f62c088fc9c3b1ab460349d38d56274a692c7191a492fae01a8bea9a5f0d3c6974869804a21a2668c6b319a137ce1bc8e1c881f00fc2074d5386be37ca5ffc33d1aa50b0e01f8bfe820300cc0804095812a0b0a0e3c093038d071604981c481a3008c06841fb804a07ea0fec02503f9087601a821c843700d410d44a5806e129223ac02708e9010e01080428ad7025c2b5404580420112067c023019d38961448e24983300fc60c4d11805e3442686c02f1a19130601f84c0897700fc25d44bf807e12fa25ec03f09791236017848c8aff027c2bf40e78056039a074c02b01d103ae01580ea83b3026c0ec4049807201225fcc03f17f1046601d8118823700ec08d411d80760472090c03b024112260178488846f00f411b448f805e123a245c02f091512460178490842700b41094d058a6234126f7cdf11bdd0f6601783d89ccf1cec40b48698d561ad435b800903fa21a44e688da9ccb011c0a84e638ada13ba730c1d70d51310e352869f03ae180a4d9c9d51366310a72fc1d5089139761ba8e109cb715942ab87fc9cb31fdc2ac87fe9caf011c27a4e5580820972729c34117c939461ba8e0e933f26bc4cf4e4f8962178c2764e4d808e054a61cc2151871392e106825e91ff271447f499b93aa266a724c1830885390e24186e69c1b384c5b28e0d10ba390a723c58916b139162bd86a49c87208c5b34e418f0e1e24037489d913a01e2704c49d1c1138fe33e885a9ba312746e84e3d85520a9c1914e3b816e0c3271cc0c707620bf244cc05b12f2226271bc65f1c6b16242e04e3390021b32718c1930d4138be34e87fe9c5b1fdc29c87fc9c270dd47094e2b83aa1112436c86d001138a61c98e27817a0bf270ec7451c3938560f98e149c4b07bc1094e2389261c22710c0f91599387e0f9821504ad387630088169c371c3c10a83269c33085c35b86f89b6b1d146da4e178e8a205a70ac21504a9382670486f69c272d8c708c7411025383e39d88129c1b20a45b44e0b8b122d6a704c8010b89381e2be87fc9c0b120c36f47a5842a03bc19c415f8f32057a3d1c7a300da1e92701c22d0665380616e83f3071137fe119833a9bfb01ac03487a6881f103c5fc4dfb8cae19540374df98ca2194c0374df780d601b41ea4df5861e0c2c0c880e89be7101c08583349be3209c4178b2c9bdf2e1c4148b1e9803300401786e29a4b1aac6924ded85ba37ae1f083229bcf1d046554de193aa160c6efc9b3100d2fc63598bf09bbb080c3704ceb807a33aa6e5c2c90fa21ff26e4c02b005e16da6e2c47112a536ee14883d49b5b0b5c16a8afc9b4b177c2da4c0788e2301c3668be7136d36360dc85d89ab71aac3568b948df71bec6d689ec913b273444e4d0588b614524e9c6f704421b3245bc8071b5a1702451c02b005e16e207fc07901fe228c4d488b6931b0b5c17d49538b3e32443684883823e190c08f863f157a34244418623013e026c3148a9d0d4e17fc2fd8a8515322ad45568581093a2634554809f013a) (ReplayFast.packedGroup 6 0x2245038067039e06fc81a811d028240e632c85f31b91050635286a30bfa05042bf87ed088d40d64148a0b05ba002c007800d104e24944128a2b103a25fc4298063005e019c0169035142e196435286a30bca178c4be8a130afe1f243f2894f0dca1acc38d8a230ede301a81bc8a9137d40b6816800f001600343e8801ca06b176c6e45033805600b41e58310a0630cf41a189f3140540be1b5830ea05b0234006800f00161f3c00e502b801e003400586290c862494814c5830b41409e29185251a9940962f585d2a04708a420283388c9319242dc50218f823bea361cbc912561b0c2cf501f83ae111a80ec029005a406280dc67f01194066169825ea02f1f443e7808ca02b17946745013801e0034005801ca0231abc358886aa01f2304099500d9292263a805c81d147540264ac85a6a00f0de440a50059002168a801c6af0d622f527becf7d025d40067fb88109fff17c46e44ffd919a3fee46b8d5c8e071604065870313d93fe6007800d00163fde3a0801c991f323c2cf4ff588e611ac5ea4ff3915227427f8c6b31a953fbe08581489fdb003c006800b01f20c9448788d713da16247f5c82112493fa62ed85b492c307e44b0478f8f1e1e340374fe781c60c327f2c06b00d21ea27f1c5c51fc334cc37e4fdf8e7e13da7eec4a109462f2a7edc3d107a601ba7ecc3e1064a3f5e48888069fab16040658fd392b2168a7e8c57d09e93f3e22c84c09f9b0c947e5cbe312113f2614f81e304d13f1e10786e09f8b261447f8fc38d9e3f0640182fa836306c40ec4fbf9ed21b327dec20f0f1e1e34185830f032201ba5e9c1f717a53eee35882d912553ee61ad83329f6f03d45f54fb5874218b47d9c2fd191e16827d8c1b302310a9619282a5064d12562c584950b893ebe116836504b53eb605f82db05f930265348c089f571cf402384f29e8312047a04fa98cb61a7a7d3c013002a00ea7d2c7c10e153e8e2c488a89f4307cc6094f9f8aea33127cec82b1a0a189a7cdc5d51f33158460c4f978be2315a7cac4610b613e4e2308dda9f23121c6ed4f8f8af61aa27c6c45909113e2e2c1861a9f1302d40734f8785a21fea610cc2105f93e160ee827b04d53e0e671812c9f0307840fe4f7f819604ba7bec8c112cd3ace0eb835f1d653dee2d18f79993623327bbc1d70d453dd61a58d289ee736942db864b1ee3136c22c848a914f18fc2da417982f2071a335c8a70cd53d564c8886f1ea93dbe64785a29edb17c440a4f6b8cf619dc7644f6997ce22927b3c5db1a2a3d7c2e9811501cd342604d809f1a121a92212c79f08493d960eb835f0885341e23684ca8c47188c6834f63805600bc50b864d0b75188e04d809f0c461aa26dec1d70bce36f27b0c6ad11513d7e32685b49ebb00dc01985c49eb7188430c815d02b218ac5ea4f0985ae0e7c7844f598bc63d5e3268f0e979b178c5e64f55893a3d4e37b88010b813d4617283889e9f116c298848a9e9b12742654f4b911a225279ccf3909953d264108b869e8f160c2cf4f458d7221c27a1c4951e753d062ee85b09e7f028c0804f3d8bc216d279dc58b0b813ce631e89349e6f16042e04f358ab61452799c7830dbd322e38f8c8a9e632e843568b8e9e5f08d43894f2d845e0cca795c185016e039a794c72319f93c9e4108a7a9aa30b5c1cf8d509e4b0fdc1fa8bc69d230b747484f2381de174a790ca890022005400989689e3f067c055816092eb20ac5d246398c7221e44ba4f1d802625f278dc0a30b1a170a78cc73318cd3c5e16887fe9e2b1ebc5cc4f1380460084000812e9e2312143734f0f890a16c2786c47f0b613c2e4158ba09e1303341804f078b0e03142d04f0597da229240cc73f10313c0e2a685c088cf22742338bc69e03208457c4eff8d5a2bca77ec47109a13bee3948cfc88cf351c233886c9df31ac4357886c98f303bc63c4ef78c023b6277ac58116f13bce5a183e116293bc64ac8d869ddf1ab4776c8a913021b3a775c2f7181d32962f58ca49dd308cc25c8ec89dcf11c42d1445388a624aa233c58508ce167a772c59f08c21b92771c4710da917a62f48e729dc31ccc5174edf8d5a2dc276ec0cb1db711c42d34ed98e72204276bc79514e53b562c286b911953b4e2c085c29da316044654ecf85ae0e7c766c0cd05f93b2e0d884449d930054008803c9d8f1d7c29087649d8b1e0c761c71f0dc13a0e35687b71d053b062388ae69d7f18ac6ef4ebd8f821c222cdc2ff1002166c3684ebb87060bfa75cc9550b3d3ade2c2858710d53ad63998b809d67043c0a64eb18b2221c2757caab14d62f6a360cced19621b4436082fe9d5b1784755c10f0ba53aa635c8ea78b1e24aa752c5e10b613a8e3ca87f49d43043c19a4e9f8b22163c0ad8bca9d3b0e4c4224e9b923625b469183869d33168c17f846103e61b8a74bc49d16a13a561bb881a9d271ccc5b94e9187e60c92747c56309753a3640f8b9e9d171c843844e898e661b82743c0e10b753a162e0871f1c453a0e3678bc70ee2224a740c3f707ea2f6a73fc6ad125539f639f8baa9cf705745ea4e6f8bf239ba73cc81f15ad39de2968d469ceb207c59d4e738e5a2042552caa5002a004400989249ce30b5c4954e6f86ee2052736c92117f6348c3af4e6b90e2231a712c7271701377e239859e9b07141c438894095031aac4954a7d903a)))) (q (q (q (ReplayFast.packedGroup 6 0x1cac114894f0d5641b40468677023a0ff42048a0b147621744bf90331ece25a450b834f101a0b5c4e08ee112550476006800f001632e44d7801f06ba41b4014802d05a609541148a2b12fa3e0c4bf885d1476405c08e4f83801a003c0058cb9135e007c1ae82d3088e070419a80ef005200b412a822920da023433b8a2b12fa407438a8dbd12ca40cc7b38969142e0d3c40680cb1f0541b600f8407022e0cd265cc00f001a002c65c897f10c628cc2f2906b803e0d94834c741103532e600f881d1476218465c8a32a0cf06cc08d50658fca1a92831c72b118941862fd8810a0bf07e4181505d81ee41720d4c15b07ca06a282ec6611da5416e08b833a886f0b5c21b50598762031c18150578e86407282ac1cf088d414e1568446a09b16248265051880e046a827c4650d5e1b42826c65f0b85412e2ba87f4a0932224021504781de0f7c19a4faf8e5e3eba820c4091c05302e2c085c493f3043c2f38cf2805f003c006800b181625f4017897f145e218c82089ae805f00bc01689f9145d41160ec86a6a087007c015802d06aa0c3a820c01f06ba1cdc80e503f86ae0c3a81ec0cb12c940ee0f281db05f540e66d785c4a0370b842c3892a8a8b15142b5500588c62f527f5c471200a34fa08ec11d10b5351607c8ed2940707046a2411d8cfa406a00fc01f14660474501802b005a0dbc187401f803e3faa805c861201540d62c1862d0b4140c62f085b6a05b1cac385502b912a281e46f81fc886f20a44a1411d940e04744ff85ff086d3b3631486a2874f0e9c76650138cce12642e04a07803e003c006800b12fa281c5075001937e18f44e38c37093a34dc265865b0ad21a7a7ffc72f102d3fb623588709fd7283c50dc00f001a002c503c86110c640d451d468b904225fa08ec11d0d1628ea08ec00f001a002c08e897d003e2184507468b801e0034005811d12fa007c507881d10c625fa08eca0705aa007c507833f001e00340058feb143603e408e868b01963fb4381895905fa358432d8629120625ac67085fb1ffd3fb600f8fed141d04765038feb143603e416a801f141e0cfc007800d001625fc1d4811d0be217ec50b8a131ac3032c2c08fd505fa23ec481863d19c2358208ec01f141e002c006800f12fe0ea45038feb14360b5419f802f00564004314811d12b3032c4ac8d42a003007c50783a9140e3fac50d80f905aa0cfc017802b0b76285c065870305fa196c4818ce11fff04b40e086a29ff31cec4084fed801e003400583a9072a39fc4bf4feb8bca10da770c5831fd539fe41189429307160c6a1865f130539de0978d67064d302e017802d1dc21b8a00fc01f146628bc1ba8a2b8e82407228cc7b5113905061fd80f50649007e605801f001e0034005882312fd019e46688071256326c43989c10b460bfc364880c803f281c0338a0b0282146400f89ff1476003c006800b12fa25fc8198969068628ac48889cb101a1c545178373203928ae0eb800d0016003c819896906860fcc16e802b00520c9407783730291007e007800d001625fc00f88a39362193445149258cbe243c46b89ec803f28ec005800d001e25fc4be8349206625a41f982dd005e00b406589250646404c00f8a2313f31e544f8c7370dcd2496007800d001624245e48cb105fa0e4c517902b10422114492881f0f2a160c5158e7f1445007e014802d042a007c17f8cb11382203438a902c803f08544fc89f10052003c006801f001600b40ed81f905a6096438a87430e562034509894f138211c43558ced179232c42d185a70d9a3b3c75b8e768a33002c006800f028225fc0338a3b0a32281a7b1c6ab116d1466006800b001e40cc4b4851919ca3fac50583f305ba003c006800b0bca17fc50d89650cbe3fb26e4c00f001a002c2f285ff0bf6286c4b28a1308e23f52345c00f001a002c4d885f11ec505065058067140e1a2c5018c0b028228ca605c06710ba28ea345ca3b001e0034005868b13ab21744be468b8a320e8451d83f305ba003c006800b086e17942f885ff1436285c4b280f901963f3221bc00f001a002c800411d8b6e26c2033c06710ae047215fc30f08560c4213ac44f0a090476503800f001a002c08e8067103a302c4be90310cb60194015802d105220944138a0b04ea249416e868b14060c3c1888369086e259433e86790cfe023450d82bf0b1203e44f6821513a91a2e414806500c6207417483dd1416002c006800f12fe0e8450382dd00ce302c4be90310cb619f433c867f011a286c3458a170e0627fc0eb844505960072345c02f005616e43458dc89817002c006800f12fe196c0a0882912d2282c16a83a11ff219e46058a1b12ca1c0c7ff89b09fef3fdc4094bd981f22f644f64067823a281c007800d0016019c81ac81d12fd019e006800b001e40d44b480670a330d0c1a08a33181627fa033c83310b6102c206808d0806282c1ef800d0016003c81a896900c6019c41288270a32249481d89ff03ae40e4007800d00161a942ba801ca0770b5481d816d142d40ee017802b0b7237242ed8a1b0d2e162407c8567064a124c7fdcffb121d05b62c1816c98170ddc6054ff9867a0d0c5198ff9102540d6015802d061e0c44215885aa05f20344df8bd1064d40b6169825882db032c7da4141805600b4817411d904e018c005882902da214c40e902d081a) (ReplayFast.packedGroup 6 0x27c3ff876d1bc61eb42c08a3f0136023c03e807b13ee01fc32d8673210e21645528445072620ec4e88e6d1bc90c7631188fd0b022a140768abd013e027404d807d00fe220c2fd86a51532196c5448ac110be2ad454a87410ffe1ff43b6831d155a1f8c69b878312be2aa467686ab0e3234f218ec09d013e1ff43ff87c11ca20c72544c65b0b02421c6d48a8d13da257c5e4859f1a8611842388a89155236745dd4da98b022ad46d48aad17c234dc554895f0e662f244098d431b5536a604f809d0f92370a6d3c721102536866d086a492f70d1406583a905aa3f2c308466d90f625ec3364d9981960c0a6bbc0f70cd2170a6bac35d1c0535ce2a78f029aab08241884bbf8f0641e247ecaa111fa420c55c4a91917a40d247ec0ed157a34246aa488183e63032308c3eb17c903b66d3809f0136026431186a50cb62a443b688fd15722efc19e8da9150a179c2fe85f315422a6454e8581156a1e543c28aa90c2203b4238871d02921b54077888113012efe47e8ab915221db43118bbf155235cc55085db0bc62a7454c84710e3a20344e08ced1ae935ce04f809b1b4e1a9440e807f00f616f46b94d758daa371c3084bbf9b322a42520c725177d23f640e86230be22a742f28aa10bfe2a142fd8a991522027c04d8da70d4a196c5208dc7063b2aa42388ac10eda027c04e805f00c22ac43d38611063a1ab436987150e3226043fe8aad0de618f447e4a91813e026c6d386a50c4601ec03f8a91157217946ba4a91813e027403e807f103a2ad43fd87ff15222aa438f881f0fc52a4603f807d00f6369c422881d1582218454a83cb1e420eec54882d7013a027c55a87ff0e2a188c6bb8821103e176c5588a9d0d5a027c04d8da70d4a188c03e807b00fe2a9434485e7150a36a47fb508d861e02d4519508b8676091c19a50898ede1b3a843c07d00f601fc3168673154942162c08d70a1071794311508197ea34fa684caa10cf2342283fc92b12122f9283ec95f13d941ee25d8708a0f3118436f507782a6054405a8120a0eb038c2da507389ea3f3c27b507186aa0c32837c39b15f941b616987f6a0d71d0482bc365102534460c98d1120870064074501d861e0c2c0c8901ca07b0ef41df806ea0670c3c18586e10dc6064429e901d853201ba7a9cc110c7a3d4a80bc2bd083a02243f0500b8bbe16c2758c53f032a01ba4d4c58f1d61060e313882f0356060c0b547118afa1ca454684b10bc6393c80b901d201626a424783d90a7a1c448198f650cf61a840d685d6a0671f2c33b85668e231f3438882ad0ff126a654687290962178c805901d18aa36c40dd86771eca34644d480b50b69407680b8a8d0e5212c42f1857d1c9e402c29d8d0d0c9e31546d8806f037619dc7b282c51a15405e54687290962178c2be900b09ea3ca4504870f0f9a3d9433d85d70226089c01c500b80361c242e8870f0f9a36427fbc58317853f6e42285b90dba0c427dec98511fe3f043684fa78afa17bc34f4f838bb617427b5c72b1ecf08ac3854d7f8ef235fa7b2ca8d0026004400a89a89ec70b4c3ff4f3b8c7e3fa2774cee1168221845d84ee190ba218c5a14deb96822cac6f58b129d9315f43544e7393fa2a0c44c4965950a004c00a801112c9390616a8f629bf70b5419f83229bf313a46884df588e234ea604c44d1e75002e0058c089b93002c7ed4d9180163daa689c00b1f4d109600584248f1f002c3c74cb980163ef2653c00b1dd131f60058ec894bb002c52e40838016020a040c00b010100ee005803a810b002c042403d801600f2528c00b14a100fe005803e9377002c4dd4c03801637ea0afc00b02bd2f4e0058df89477002c7204a33801637d2517c00b1a2528ae0058c7c9447002c6534a1b8016300a037c00b00dd1e4e0058792942f027c04d8d90942714f42454a0f8a62144a144c18702d509c6144827093ff0f2c21989fe9417062c2224a03903a208c20e49ff83160c324f9c581187925f6239846b17a525a63e0870c914717142a585c2823b03dc2e1819d0259018e2e18a03025900a61ae83fd1c05007e0fb82d905fd003e1ae8338801b03e4096400b80160034007801f0052018c51d811d12fa218451789af06ba415a046c73f20c1018e40e8062805f17ec739402980c6002c007800d1146284c0178a23001e0034005811d12fa1c7404684710b02018c00f8029067a20344e08bc90b46286c4d7903306be40f44b4402980c6003c006800b023a25f4014900b141d00a6007800d001604744be802f14461c7404684710b02018c8198969005225941a780cb005b2034015c9ef0b4500a6517802b0052075c0a4801f005200b416982550662111a08ec01f001e003400583651fed018e007800d0016007c4bf8063141e218c519836500160034007897f00c6283c4318a33145e27cc4b4811d069627fc2ff906a823b0034005800f12fe018c5078863146627cc4b4885f147620a450582d707523db450b8a2f005e288c3a08dc91035018e005800d001e25fc00f80631476217408e40658bf62062031c01f20860d7400f8409011a16f4032806300160cd441483dd08863d940d6811a823b28cc08e8a2e811b003c006800b011a26d208ec36114550236007800d001600740178a23003e00a4007800d001600b465c89af1b7a25941ae82d31456407412a897d0e2a)) (q (ReplayFast.packedGroup 6 0x1746534a5d80ba2972009c05d0025004602e8010802b017400a4a7180ba29c2601c05d1805057e02e815e881f01742074bd380ba2f4a51dc05d147528be02e8a2e945701745154a2380ba288a161c05d0585286e02e8a1a809301740244bf980ba2fe2037c05d00dd1e4e02e8792a26316142c38beaa25f1c5c0fc8c0d050a0bea896c7290f9644ae257870ca253017463e8011002a004c01f870ca24f1f241738709095e33aa892c6ab0e2e1b32891c30f040200ea890c05d0bfa0db444380e30b6e074c18785b50a76082c037400b81c6002a7a4c81d1e9142263569088a23f0a54109511d80ba095461f8048a2370d8c7504f1d80ba005478e511980ba083c81951178d461a9c29b857ea07b017481e400b80ba3f9c187800b222b0a54889c19507b5444606f83690619443e2e885d90bd60462886c05d1b921e547024fb580ba0cdc3878fb50e15442e4318b3ca213174c883c0b502313ce679c85c4a20b16d42dc85ef0915440e02e864b0c9e01ba4a1c05d0026004400a8942a2033ba45d650ff962e218459450fd90ba207c57c50fba0d22bd287cc05d090a3c3c36f86e3139a14fc14b806ea0d30dd48344d339a66171a87bc55b08ba144a61fc731187d43d608a833a94b3080c52c50f38032046a84ac1b3212943c63558d3ea1df062c0ec50ed8e3e1c2a875c71d08e2132a874c4ad0ba13e463a18f90a1cf0d2457050e585a6396a871c8e311b5438616e8de0a1bf085c0fd50dd83ae1a9a86dc8ed1a8d43663a187fea1af0b143fd50d5881a102c79050d385a21122868c2dd1785433e0de86a4a19b01743fb87f505a215ec5e98a231089044e0898080a197275c4aa8d4ca1931db42b487f4813f094404f50c787e60b7419550c58afe1a7a861c1bb037a0cd2860c05d0d2a075451d87faa17f08a468b50bd844e096a85dc5e50ba14276238909ca17308d438550b787e642d649590b393c22142858c56119d542be24e90ad8f5e274a855c4710b021aac69b90a712bd42a623885810d56127438c90a712be263c69b88490ded429e6768bc90d9a20d42cf50a5893a1dbc4e950a38bf60dd440c50a188e2427e24e909d8e32274a84dc5811a49426657182dd15c135e619f8d78a12f06e420c5095817205aa849c05d0022344a848c10901d6054a5ebc58503ee2f5a847c10d0ba5421e1148332a10710342098b41072a2caa833c2d50b0203e4065834117ca24244878bc919c2235c2d0862900c53f2e7e58be4a04701740098015002225fa7eec4c11f8713cc27a8535091d3ed60dc8bf89f63011c12f4f91808e09727b5c2bb18f93abe08b85d298fb017463e4a278b063aba308c3450c211c0e16a870292c31d2451347dd8ee625823edc7db01161f727adc5831eb525f6012897c9e0700dc7ee4eaf85ae3ed2729c71b1ae105b616b816c8e070d043814e33944a3aba6f2c7971f21364e3598d929bc71f347b54dcf86ba408a138c5db1ebd01fe2ad807e83df07bc1384dc781723ec26e1c46109d936ae279855509ed253e02e8013002200544a74da980ba004c0088015135d335e66b89ba9b4302e483349bb80ba004400a8013137536760dd833a9b1308b45cc4ceb80ba33aa63ec01318f934f6460895a9a6b07cc23086e69a130b741934ca386aa10241994bff87e629d2560c393017a0c3255ec35b10252ae61d48ab5867e373a558c93b09952ab65e48d4c9553043c1ac83369543005c0734a9d8bd613da54cc73318912a56065834105f92a360718a8986da0c3a542c20f147f0d9c1854a3386f2205a208c2150821285e670813293ef1ccc4084859979233b442c493f844a0cca483c01701d523f61f08d88910f0db42fb80e31c99220e6768cb11f8521f600b81ed14652166719859e8c470b54193437f9a8e03c4435431d8d62076c36743178812345a173c7c91945047e16a8e5281db0064073409f9fbe3f3c27a409d8d561be204dc0f913c621bc769408f84be09740f6821280ff117425e407d9b5e299203dc2d505f901861538bc680bf162432f8d3680bb017c0308a9d01da2af404f809b00fa01ec03f86230be217cc2ed85ef15722a145508a9910ba218c5608a95156a34d4047880d137e18f450b86a5154a196c2c4805c80bf018454e863f023d017604e809b00be01744f685c3151a03bc2048ca910f9023e04f809d120d01860768abd011e0184560885d0c4617fc55c41e78346170a04cc63508da167a030cab501da027c04e805f00c2079c04c8aad0f921c7c44387fa8133079c18b808f0c4617f454c8d0901320b9a18bc0ed157a027c04d8629210e1a92173c09d013e1fec3b685811a4a1cdc5544099811e188c2fe8a991a1212740f387150bfe2ae42c0809f013602643d68de31a961bdc32d898f132a2fb43528bc911ae271c31485c5101a1684077833d017a05220f3cd09011e188c2ff8ab90bfa2a642c080ed157a027c04e809b0ffe1ff43b687ad0f921f0c6f18aad1562127438d8d4b0dee196c4c7899517da1a945e48c63133626cc46b89c70c52047c2cf875f0eba171440685a110761814236846303ce0dfc2a4850501462ffc18b893f05cd023e18e8ab511fa165431185bd0c061d0c0768abd063a2ae442e8ac1013e026c6d080ed157a0c7455c8ab510ba2b0404e85950c4623f42de860310c62a5470387c31562) (ReplayFast.packedGroup 6 0x189c0de848d246719c400a523185ae127481349d5904e06f43388015002225e44ea9022827f02dc09f522d992e48a647c8806a4370ae415e8087244a08c4230882710421c4c91692292462486c33790ad09d2205421986a8a43748941ec8627243626f2918c821245f209c910522d9042209c91485ca89d713ac5d3522b904e4402914c2bd055e48943fd5227946e2ec24dec48d092200644de522589ce14d42484f9d855e0af48aa85350ff53db6035806d07b508c626d8459091904de4178137049e004c15a8ceb04621b6c0f845cb974e2ea4275c85d1755123e2e584ba849f06f40da8f9c846320ac1188745091e0ae415a823109d207c424084e7104e208488081ff0d5207540374231846204dc682848f0036122c29a84eb244a093c7b65225855e0af43fd874684630af491284db0461489609b8d05057a021c00d8017091601ac0b58627046219bc25d5223855e0af43fd448f905e123a910d1ff1751487e4fd8ba8a30f2ec45c98b69148a34ea247c137091e1b6c275882b1a09123e09b921f09ce136c00d8461091e0f648c3806b09d6005c0b586271056209c00982af057a20849108745002608c490081f30e2a19bc3fd820124462e445c9885d171d488e368898115ea36b490988a8a443208420287452201487e00d848d09121b6c29884eb89d6461e0de81b50c4d13ae0098ceb056a07c2119c417082a004a09bc82f0466209c09b84e909d6136c240882b0112022c20e841b0116022433885b50ba2005c112835d066e461c0ff91530235483e90b80e5040a01ba09fc18502d504de41788270466483c36d882b0112022c20e841b044a487c1ae8337009204dc09f85b4a43f08941ae918783e2461c12a520f811220bc00d8017091601ac298920e9b0b2de45ce8d8516ad487616b8c968467006c119850b0aa61574244921b89d21a7a90cc6b30df1484e5b1858116e548465b086b316bd08ce41792130112022c413841d242219c41195217a2aa48561aa830a8fb72c742c08b1a846708cc044801b002e20ac31387db02d601ac24484db09ce159a119c6db0116006c4158723046612240f8806d04e54846417921300361cd42448089002e4842909c82f01120f6400b801b091e4846035920f82d619c4313520d86d23f9a880d1d92201482e5fa8a369e2b3c545d0520997161ebc5c45207974225845c750ad8e2a2ea44fd8bab172e2e7c5c68b731d2e42b2902c6ff169e12745b84ff196e62eac5cb8b9f1d2e1ebc7f852038b823a5e74b8b96a403356c5c586b3171147fe5d591fd90be2cf28fdc30b06220db407451f985aa0c8a8fbc4e523eb14d424451f38a3e18e28f8cbeb064547be5cd862d16f947b624e8581099624ec46651eb80d601b41ee51e987de0fc45e351e7841e0d9c18951e5869e33e28f1c67b0cee25e60098978a3c314d429d86a8a3bf0b1c8eec405088d476e169872b04b92f5e2388ced179235ac6078f070b4e2f5c2cf51d99dc2475e59f885f175d47566a6859f0b062daa8e9c52f08bd4566037915522b1474610090bca39f0e9441d51cd8a76455266fc57d19bd472e39b9118a36f17bc8db51c985ca22a28e3c7250e11471639291c3840630028e0c20b062546fe2e885d309720434849503181c640c28dec7250e1539ee0ac8e7aa37704d488351b9903a2c4a8dbc72321f1457e343868510ae214c4dd82350676457c2e78230a36b0cc438951b3821e46c62f385d2a35f043c1af8338a35b177487451ab809209528d4c415082e0052073c5b7139a039a8d0c3632341469e398912aa34b465c8af841510aa45e438951a3858e0952538c015096629c2895c7d72255468620b919f82160ce28cec7c92059466e0658b17144e2d028ccc4b7007d457e8cb833b21ea457c8c8803aa32f105c82d519588c63d6a8c9c7250e1d464625b8712a31f1aa433b857ea31b0d7465d5189845a0d743959188a317288c42251899f6a35d24bcc011002a25e28c3c2cd04e546162038ceb06aa10148c1d093066d46063e587cd212545fe46f8894a2fb1f2442d517b86ae380a8bcc4b70972004401f5177831a07624dac0150022004c4da517586ae32ea8b9c011002600728b8c5d9097226ea8b7c863173538fe11a8c7d0fae38fa653c235194e17628b6c7cf1ed5344e3e887cf1a251516268854509a945ae1ab9086a2d301bc24385b0a2cf01ac0c5857f0d414596385823519ad458e2aa84baa2c317cc88185b4a2bf1f5c3ec909294e329c42ec50e383b60a7c13d90e2a2bb0dcc0eb814ca2b71c5c1a1880ca04f160445b45198f6e1462683d0271a0d394e3d786b31ca5456606f830ca2af18b430f515587920f1c037515381c201ba871c21d21c607f28a8c5df0ba1453e1ab901ca29b45345648347158945361a8834915fd452e56b8351167506c635481b10d3d45261168316a28f105411a8332a28b073420b810b037d0dfe16e8c6117a20e3c192826306fd450e1b58f6ca2830e3c1c582e305ca0e9489fc3a317a944f63278a3aa27708041854e8f8e163a3c387426f84de004a89cc3b9076e01ba89bc2d513650f163918cd687870f141e1806ea26b13f45ed513387fa0cca758c65f1ae1017602e8eb0a03b017480e503380ba40ca6e4c05d1b91364602e8d909a270174689442580ba10923c7c05d0f1d32e602e8cb8994f))) (q (q (ReplayFast.packedGroup 6 0x4b1e1ab830aa58b0a441ee52c386ba00441148dcf058e041c8d552c196de27b456a52bf96e62b645878e971ab909ae1c68389054209aa95ec3a9162d4aee3e1885a9c93061c72452b9960234dc58552b7893a1acc95ac2dd116d282e0c88a0a835720840d552b39216246a958d17f03f54abe16e8b10a46f48dc57e52ad816a00ea955c367061d4aa61a1834f15894a9e5878af506860bf2952cb7716ce2be45de8adca54707fc0f8416982d20202950c20b06154a7e8458357066608f4112803d016a40fa0d5c1ab24e14a762af8d04851708140f8828b062106ae41581aaa5372c5c1f58afca533073c764529787420e3294ac5d5016a2942949cb77173634dc5aa529187c22c4a84ccdad213108be19a8333007608bc84941ab904206aa852c3f3160506ae3a181aa979f424c19a41ab904e06ac33786710cea196c09b84610e2a122c29a90a50e564804922910105a61fec3d6928f10ba2ee45a98b9916ea2f3c4c0528f96aa2e6c5bb8cf3033632be6578850a48b49144bc87ad05921fea944c7cd2509429633886752116424c1148d17220133ce59583f3162506ae941922b104e04dc230871509d23d3c245848d2512189c0358535212a06ac67985f3185a1cac16992010ff61eb4946885d171e2e845a98b75214a2e62946cb2b16aa2e6c5d68b1316ee2b7416e83f303360d245f78be4985b2ebc58a922715be2f9c1a48c2c89d313a4273869ea5172c245868a61143d06ae31386a103561d1a679c5db19e54a267a7848b0c4e01ac84a908aa50f2cac1f38b40a50b0b2c3fd52838c7e343209bc82f026d4a065cb8b5116e637445cf527f972e1ebc5cf527d8e661cfc24542af856a0abc14d527b96120d0c5774edf9dbe2db293ccb7715f22c4c08f8adca4ef06e48494df98b5237e28ffd1ff175549d64308b3ca4e71914037526d96ce16045bb4137826e49b439d9264a4e3209c2e5526f86220c2c1ac80e8a4db1cdc09b526b96ca2ca45d08b7517322bdc2c08d4d0d660b5c7bc4c2190ba2cb45ce8adf15f62d5c5b480cb069e30848f2525f8326497a919c089246549a607c8ac6a4cf45548f35265904e20842e55263a2aa0c2a930c4330d4d497e0ca8310a4bb27746a65067a0ce2b72885cba722162ea292dc359061d04de4158136a4b306e40da80bb0101495e1d0839b15c91cb68aa830c826f04dc31f872ca467022c20e472d90421cb28ffcb3d10c22e9a396c1370a761244686922508c2209c92c81bd24661c5492b873f0e5a2ea4900921f23fe10143378b27171a484c58782dd1f7d496609b853b244a1244274882724b2209c3a185caa4b31cfc5d491ff0d4e10cc40a5257857a0abc3fd85ca826f20ac09b503da07a0c42610c2d718414956584834915a504de4108136a4a721745d18b6716ee2e6c5aa85811ca5493e682862708c21c5439a8c19249e310c2b4925524ae21745958ba316ce2ddc5cd8b5524a62be292bcb6516522e845a98b9916ea494c57b5255965a2e945b48b5715f62e745bc925385ae1acc8f6524f8bb217442f38dc6826f04dc39d8827249e172a928c53108b6122291dc5d324761742927c737026d493660c85d8a49715643525249a2aa0c42923cf791a99490e5948af705ae0e22789d08d066d27f678989fca46f1f6c58e89ed158d48d616b83950711486e0458418826f20bc09b437f8f5e214209bc821026e209c91a837f0b963e762f88ce49377176c91f4747a46e189a1bfc741026e093c41389bb083a022c15e82b906fe0abc7a6866f246a1fec27387470d2a15a432d83df08c21c5445380bd248611241c98f9d248e486c857cb8f17422eb45a98b7517321dbc857521b90ba2cac5d18b1315f22ddc5cd8b5505ba0d0c3d7849d24360bf2923cbaf1e76325a921c33d06ce0dcc64b8db313aa2ee26d9cba316262be45bb8b9b15ba1ebc08f8db310a13cee58a834315f5325e4ea9226937748d44138137049e10147cb89bb0ce225e4008902310ba3c724ddc137246a3e5c2028827049e0f7c23087151f4e3d3c3138155027e229c79d85f313760b4c1ae92430d4a1fec0c1842f0f5a02e41868337042a491464b8b9115f22eb45cd8add16aa027464291e4992f21745dc8b2915ee260416b8c61192d49165c98bb116f22d5c5228b9d093a274a921c5350aea005424549bb93761a940c1843500221f2c3fd49bb8fd215d44dd4f558f5e21447aa89e2a4830044528523f8ba648f62e8909324770454259803ea46b209c91a9220a4731ab45925237827e16d291ac7412455486e7a988faa40f2cdc42f8b929e9b1a443fd47478e523d32127c089049d0dfe09b808b010e0af415c8d050c4e04fc2da84e906fe17c42ed87471e9b1c4c4dec45909750dfe09b8087027e16d42748155055e0ae415e882707be118438a89bd080a17c42ed87fb0be615a429a869d09160064225845902d61c4c0b781872402112467a833d13aa489c5dc8b2b172228d453d8abb17462c4c57c8bad15ba1b3436881f7101a1dc41bf89be9773217490349d593122f9c49d89c7101a2d4c5ba8f4d173126f609b8087027e16d441385f1220118965d187af173504de417813687b30f64588833f167d0f665da8bb8826f20849128137036a26f427486250d3d04de413921b07b204dc31381bd083a106c4ea923509d2315a91ad21b07b2) (ReplayFast.packedGroup 6 0x176c3a385b097af20845eb865b0e2a19bc87e92538e86494a87ed10117ae19c442e867520460b2c5b3866f16ee16049278b9117361aac32d85110f8e43048068b2b0e862d5424e88b705ae43f48aa8cf4a6bb2fec4c050f18f3a35b61e6884497af20845eb924f10ba44045cd8b9116ce1aac4178b2b21e220ac5d186250e862d549ae8d6d00d647ac2bd8c430d4a4a3c0e7842f00922b749b0876d0a6642743138493212a17629b0c3670af61d0c5aa82d30e2a04dc2a087fb0a1614347b5825503e60804607897f17ce27144e38b1326bf0d244064d6d88e21aac55d8a7b146a1c54037915503aa2be435282d71ada15a48f68add251e2dda9aec74316aa0b4c5d18b2b16ce493c5c88b9b157629ec51a871526862b749ae81d500de38ec57c8d6d9ada47945fa87dc9c770b4c1b3844126be14cc3138e3b03054d7e2bd81370a821fec911850b0fc54d76169934315ba2cac55d8a7b146a112467a833d06ba2be440690991ada032c4e0839d17c543c642e882f1656493c5c88b9b0d562d9c55d8a7b146a44045eb871504f201b44158ba30e862d5423890f122aa2be416b8d6d15ba4a3c5bb935b988615a48f650f196aa2e8c168827916562d9c5cd8abb14f628d49a1804915ba35b457c933f26ae4d6c10a876d149a08848784d6d8d560b5c06591e5069e019c4e08ced196235ac767801f1ad94d6e168806d2696082c9ab82af083a0a6c1128276a01b44e41ff844497af208492787430c52217438a9101146a29ec55d8b9b17222d545b3864124e60b4c355847104f220ac5d18625201a455457c894915ba2f5c4c789c10336456c5bb89f9162540365aa934300922b744a48af906ce082c9ab8313042a02f48068a4c8b3733b4658859b12554d6600b80e892934794065894913814d5e1b3820b04a94d164459344801f0d7449f89c5001d4d5658e82d715d54d4e1ae8c648eff1b44295877ea1d7025c0488a9f093a134a2a6c49d14c9151e2a6854721d54d4617a85a2a69f14449a55349859e4d229a6c3df26970b4c1b39155088114462bd8510a6930d9c1e38440a68f169c2cf80cd1ad90ef61de92a08a8b222c4a580430a894d1602184d4a6870dcc9a0c1d708914cfe0e78cf4a1e32e6c5aa90f116cd4cf60c686a4a6771ee425186f6a6730d5419953378f8e0b2c1ff90c1088914463c381370a2108be1aa84ad095246144e2822e8a231e1c28886410a814cd601b80350df94cce38a84611b7e04da998c4730ef21b32997c82117354cb60eb8cdea6570eec42253298afa178c34f532785aa24aa992c63f1f4d4c8e2ce8302a643176c2d8524f9042493a98fd18506694c768a78f6d258d4c6e59187af16494c6606e85b8a62f21a44954cb9841e32e43725315820e00ea36cc6d90f1a4072704c6b50ded0c8624e83211c114c4e24d8d92a6232ba41a18b02a61f30ac53a452390f625342915309834a4c22986c1c702654c2e1d082d7070d4c260ce81308a47134426985230ad54c1e3348850a60b18fc96d53038a3601ba3d2c3df0f494bae9758baea60332146e852ff96aa12745bb44bf897e117a97ec7cf0ff54bee3e7885aa5f312a422f52f789362faa8acc36922b13c760088f1ca5eb160442152738c8249ca979c5e721b92ac61ff8ab0a5231ebc6a5528f8bce3dda938c85f174506ce5cc8d93174104de41081b3026e14ec93884910e8a209c2e581370a7606cc938874309214a1e59f83a915ed49c639d882124e149965248ef2a49f1cdc2e54d539aa62f3a856c69b088934ce355819a93ab4a4459541b38c7e04da0d5cdd1093a34ca0b5c7d121ad04de09b81ab0032116c0d9882113aa1d04413882f0c4e060c35284e70a6a15fc044816b2442392440786a293ab209c4ea882b036619bc39d874508c21cbc856524583ae2b7a7aacb6316e62c3c3818ad8992f09b40374ab1859611124eac741036523a65d18b5517362ddc9438f548513217c59b8b3116662ce48558b2e836749940d5845b15622084413882b105e189c00c818308b204dc230910109d21a9435192450ad214d43f9828922aa111c0d988e9249e48942f9872b067a440438a920113aa325c1ae8bb9251e2124946524f88b6209c22c81b311d2208400c81830d4a15d435184e9220220ac417847f0e3e180c6a9924ea5c30d5c18652d985a60d7421f5245888a1fcc3524ab1904220bc0d592e10e86196c9708827105619bc39b86750ce2005409b84610e56440438a90bf251e2ec45ab8b79173a28dc922849d131215a4558528fa40242bc42e8ba317361ebc9475253a4a62e8496c8b98a5e32d942c08b74a5df2f9c50f5275a4ea2eaa976c0f90c454bae58883eb167d4ba66a28ac8a5cf160469b52e58aae15943fd52e3961a2dc43818ad6a5c319cc2e552858fa24a1296fd2b9160906ae41781aa9e732cdc3b78b3a891b127479c41ab904206ac3a081ab091a17c44138ce5244112360d592df0e8a123296fc73b03554af692b92bd15c506ae41081aaa5bb03e474852db8be641d296ccb5316ca2dd43d786b321094b5e2b084bc8e8f19bc2ed87471a0a156c2e852d586862bd20d5c1ab24e31cdc9384ef39de62cb20d9c1bb03654b4e1f58b16836706cc3134ef59dea2da2968c69508894b3e0cb806ea59b01bc965c0e122c1003e01d803d001d4b2657d834d1685)) (q (ReplayFast.packedGroup 6 0x48ec587528f859a10fa8b9c01522e5494e5b38b771a862be2927c82700f9491e3e892458816216a91dc2dd1255489e3d6885aa1d72aac8758a96a39b004c00a8946a347468c5a551c98dfa0c7c45451a397122d749738b6ca30f2c8c58e8b190fb634da860cb5f16b234cc5a250bf8112022c3e7841910b542be0ea86a49ea70dcc2234ecb821200ea71dc39307760bf416b8b2c925f1aac606897d0d99223e447892e9c2b2b8c1a78ac69b2b0a5414882549b0b2ce41a68af080fb208403e4d2b8bfa0db406f81d31c9925de8188747239a4832111c223234518ee02d89770c7501f603e85ca985b0d0c6ac49c5869a2b0a2d9c18b031a0c3203ec82100f9060e4118b2c80fb01f43a18b571762060c32d924f17262ebc5ce87150cde19c433a8b7912f242ac5b4882f165a44044e2880d067a30b457d8f3b0b6649148ef4c2d8c7e19c433a897925b62b7c1a48b151843101485f49c58c7e19c433a897905921d0c5ab8b9d0cde2de424e865b0d561c544e089bf19da32c431e8f53266634dc2e387ad100a03bc4e28dcf15f63cec1d085b305fa2b7c05e85f322b927165bc92db0b622b7c0248f4d01f21db458a83571389060e410818293f3211422481d1145522461e392a08e8f17dc83a4183830601f44178b2d176204ec9278b93175e18fc9928b570e8e2bec2d98f7715bd16ce16b83a10c7e2e743558a7f14722afc38a834f101a27046768cb112564ccc6bf912f1f5a354460982fd1a8e07dc05e886b0b66162c2ed8b788e8f0b4c992863f17622e4c38a930506ce2b7c024889122aa20ac2bd8a450e8e1a940e7842f138a20341a48b1526c2006494f49c5973a1aac4e089c719da2fb43678e151b0922469828adf06ce0b4c31f8715267e33d422081d511222f9c4e3880d06922c5420292a1061a25e4037813f0a16189a448cb93173a1aac38a882b061629146954183912201f45b4882f165a2ec409d924f17262e743558baf0e2a1d0c5ab847103062bec16b89c5251e4d6c5bc49c5965a2bec1d08c20830701f45b4924f172604ec448874316ae11c45d7871506ce27e45f389c7101a36548aa85110af61a9462181d7039e10bc61689c50306345c8b5850b18f9365609d82d300fa2ebc67a934303aa2b7c1a48b15105638ec5ebc06f0416485a4fccb6917261d0c5ab84710e2a20ac913489180fa2da44178b2d249e2e4c5ce86ab175e18a44488afb05ae1d0c5ab847112922b7c5eb8b93173a1c544fc882b162a489c5fa915a97af2da45bc8ef5248d277e75b91c910d5224603e8b690276493c5c98b9d0d561c54322864124e645541688743267e0d9c67a820b26862d5c34c831308e202f4074882b185a461c00b92c324763bd218cd30123c906ce238894882772084880407d904201f205cc1bd1d9501f69278319171e2e64355871522022eb403e80b90cb619bc338867516ea3c7414e82cb0e862d4c24e882b174242bc0d9876f0f5e11944c78bed19da266c4f290890ebe21440f9827b03ba0f7c4488b2907e62c441ae92c30452373c22382550276277a448ca7714620df41da826915ee23cc43b858d05b622920d5c2d7115102e603e839306322eb4880924f171e2e643558ab714621c54302874316a620ac5d0876f0f5e02e40e7882f165206ac5b2863f0e8e2dd48578dd108c2263c2dc899b027e22425dccbfb0eb902e618c8b9910562e843d7924f171e2eb43b7910100fa1d0c5a983930d562adc51887150c0a02e459481ab16ca18fc3a386a50d462dd4857857b0be637442309155131e16e44cd8f2b11231d7427c862683571ebc3b786ab08e242745dc849b092e26045f38bfb13b21d743af883b04c618dc31a889081730edc89c92731c8901f6880831917321c5405c865b0cde19c433a8b751e3a0b2c3a18b53268612740248adb00fa2e843d781ab01de03e46e78b1080fb19d43388f1d05964d0c56d866f16ea196c5eb8cff15ee1124222835d07be2c4403e811e99ff0b2c3e390c0817302e431f8319175a44049278b8f17321c549928b5305a64d0c4158ba10f5e20bc3a38b75215e3744230898f0b72266c5fe84f90c4e04fc99f8f2a81731c5441580b90cb619bc92940b986322e644158ba10f5e493c5c78bad0ede2d9488087150e862d4c169934308e242740248adb177242bc2498981131230445fd8c9b149a2ff410a84f9269e189c2ec80b919fe04640c18d94a69f18a493985a726ae032c57b528d817a361a87ec90906452f5e1698511269e33d499f8ceb03aa4d5c03743199042217438a910117361d0c5aa8bd70cb619bc338867516ee408c24e882b174618946e881ab1ea62fb407789bf13ca373c406885106322c4a5ebd0fd220221745eb924f17221d0c5aa863f17361c544158ba30c4a20bc9468af90e8e2ddc6e88bed138e479456e8f778be63dda3a3c63f0bb6174c35181ad0e8d4a365aa8b9b0d5618fc38a930522aa15ec352869f039e10bc2ed8b77251a37444c78ced26664c649b0c11b211543f642e9101249e2f5c5c8874305a64d0c56e8b5517361aac31f87151056189441790fd15f247944e089c719da2fb4999819b26422dda87ec62517460b4c9a18b5517361aac31f871506ce33d499f844103aa1d1c5bb928d1ba24b1c202898f03e6082c8118ced181a01bc2ba93330eda142c2a047478c7e) (ReplayFast.packedGroup 6 0xe845d38b6516ea1604495895f114a2fb445488b911f625440a28b53265a15f456d80cb177a350c17e830108e618a431b833d03e61b2403082d30d4a03cc12f81c1008204aa915c8212455395e2fe857d1cad48ae04f922a87cb0f9491a53cd8d663c2a669c57919a54f2e06685a086431c6c1905305a2d64c12855c71921553f2e16a8fcaa21b1cd4886511187924442699c7191a65455e2c19156a3e30c9407e80fb23e13a0e3da8e82a60b0db498251678326459a8e2c01b2389449e39491269af30b546bc5357859a4d5a9e4c79d1f0d4a5e16b9296a28b19fc8a251df86ba477a9e3c71710193ace2f38eb2a78b19e48d9526586fa4992782c41f1e090f6617483d8a7870d5466e448f8ac2123a8f1c67923c509d628e82749a2316bc6884a0f88b6283a02ec29900b901866278ab714ee28c40f981f703f2224c6a382d310d63ec42508adb0dfa1bdc2e280f700c13ec61b98fb0a7771ecc10c9218a7730e5455a52c1a5822c2a9dbcb5916622b343ed8b02a74b2de45968adf16863bd458a82dd1fae1f6a9cbc20d0dc14e169cb8afa813f208404f538185fa06ac47d5375872a4a7e0d588fb1ee938867108b58813f4dfc623809ea5070824107825f04b60b1c11b527184ce3332104c2092065370e2498dc2949314ec36f409f9492394404f522fa45e2da27e5c0cb06823f2a917d09916be285454d8a5b15d22c0c8528b6126ea2b341d0811f068224244858cb1123226cc4f18fad18264c2c2c5885103ba0994333866917953ff6484811e9493027c9bf90c914922be45bb8b6717364dfc413882b16822cac1ca85811ffa28cc56e4a49813e29249bf90c9841e0dbc81943718bfe0dc2524d22f20d629227fec2d71eea23ec45486b324e22e92524d37f104e41849c28a4916723f7e42f8b9c9e0b4ecc1a28ac2949342644098811067a17fc4158a49162e2cc45648b2f15fe2b9492b93a4949342645248b1b165a2b8c57e897b158d292692b938114922a2642f8b14949316049db87db121232c44d98f7515e506161078a88813f29240c28b9116ce2e6c595937f16ee027c74a8b551752051416e8c6716253a568518ba8813f06145b38b2b26fe209c5d48b7717222e6c04f8b55028a0b7416b8b13157a2be20a2c5810d563c1204fc5fb1036051404f437186e2205a0c2c185149317949e14185830a2e340c28a49172d35ee2ff8e949ab70b741d083411fa92926524937f18ce1aac524818526fe356c6bd881b06ee4a7a6bdc6ab0bfe4a7a6adca4926fe17ec1ba881a949306149174a338bfe28ca3edc2dd068a35ea0c2c18506ea4dfc623818506ca06149dd8a4916421f6c57e8379163a2c8c9bf8ac71ab62c642fd8fde9ab711c424e8d5d12be0dbc5e48bbd15c529260c293bb067a29245c48b3916162dbc1f082dd0b02356c5f2837915a9356e484892b1056356a524c18527764dfc5248b3716120f8416e8379067a2db42c08ffd15a603e45f28909121e24ac46b92010b8a209424e809f16953ff62fd85ff16962b4c24e8ffb17c9292652493c29fbf209c04f41458afa337c34f81451fbe13d422c9282813f15f4353869f031e49cc0ec8089010e027c3ff87fd0f121f8a524c6ab030a4eec9bf85fb0bfe2924599882710be3ff2524c5fb0bfe4ee4355833d104e3ff452490c906de4262864c5810d5624ac484898f17ca432458053bb86ea4eea9e1d37f10214efe40d85ff0bf601249df53c18d960c02717c2d304ba097c0f6911f0426112414b8e2ea77f0b4c12e825f03da08dc15d82b90ffa1a7422353bd8dea17129dccac505ba4ee27fecef516ae2de456f8b15093a3ff29ddcb3110be209c5b453b98d562b2c56785811e0b3c1486453b790be2b7a9dac5810c214ece19f8341159148a65ae8bfd16c147b69148e008c230b7449589090c2143262c086ab114a2f9c23887191a6647b436687ad219106169bf8812816f02dc0c280e8a76317b45194edd965e3b7456453af90562c929d6c6ab08e24e9a9d5c53f0a6e1ffa9ced39d172d4dfe410937ea7533a5c81353a79ef2167a9c9c29706154dfe9bf8b97249e1cec9c953a19e0a066a9c9d24f2726209c9d053a581f235829d1c3a110754e86927874526fe4e8485d882b0926487c5c68bab16c62d4493f909ca743493c3a2937f1056487c5d5927f171a2dcc5b18b511d2e42729cfc9d110754e765b98b63171a426c5a8539b857208da9ccd25315b94e5e5b48b7912b22b7a9cac2bd08394e4e9bf882b0f4604dc9c8c63f0be216c29c7c47116ad4a7e5938b7324263a5c56c8b0f1aba4a7c4af538d904e2eaa8e6c011239935960f98d64a717217c5984ffd85ba3ff29c4c8d71199040e238830d061602f40f98102a70f2e745cd885f16714e16599885f16f14e0e5b38b312703217c5b4537f8e82493a9bec1b926f7006408c50a5a14a2c6a9bccb790f5e2dc29bbcb4f0f5e2d5a904d20917254dd65b087af16d14dce1478295088927764ee8d86a6e315ec3208c42a6df15ec8aa4fcd81f603147e6536d92360e229b5c40b081a3c72768ced116e94da610886e4a6cf2cc45728d3115914d96107903ea6c72cec1a38b0ca437022490d536184164b1a9adc5630abe117c042534f8112021c3ef4cb986ce32e2982cbcf0216422a980d09913651cb61b3872ca5871aac5c6529fa426))))) (q (q (q (ReplayFast.packedGroup 6 0x157c2ad87088ce71c2c2b1870e813f209c04f45118aaa1a9a1b8c49d1c810a2689c8442843f4ddc5a6409f843e19bc417809e843f2024288882f043e0a24339836b11d20dc49f549438d661d7a40ccb3325d22bfa288c809137220bc10f809f051219cc32d86710cea0dac54c8819163a2c8c58d8b2d1632250c59087190d56144498d9084a7e338ac0af4e2f8e8238bc5198048a7df16049d053ed85221ffa9f4c297042526e6404882f043e027c14486710cea19cc4dc93e927d7206459353e99012087c144867327d2012496153e98e7635ea9f3c5ff200d2a5616a8a94a7cb0844188518398fa460a9f1cb2707422bd29f0ca2914de2abc5ed53df9442299c5538bdaa7bb00fc01d85d8a7b72be458982d515f22c4c56e93d9868234c29ebc2c927ab08a412e53af97362e4435593aea79f1d049d853cd8ede2bca9dfc11721254ebe38c8c0ea7530b2412e4edd9dba2cda9d2c21503e60962969c3251d224b4a997c8db03f94b0e39d836f270d35661b28e0e867f0cfc6ac4e77819639da622c10f1889481e01d803d066d3de67bc8d409fdb2554465859f05c20b7c7f64d9f8b02367a702c7971c09428e03482111435382639d90c8911f12847044475808a223c23a50538e663cca7efc2d511953c0601b8033006a3f8a77bc6371b0d206604f86750ce226e432d8819172e2dcc58782dd16c62f3c96193a8979f17ec8434819813e19d4338881913730dac62b918506661a4c8298bce8a230b2c3e38cff089245542888e2c90330dac3a093be8ce719cc57a82890d7e2ba45758af1013e196c78c93d5214620ac84c8af30d664f62339c09f0512196c57a8aef15d22bac578882121462be48558ae685130a2458b809f0ce6208440c8b2c91d31cfc47442899e020a24410809f0ce6488439990c891d317ec21343718bf626e2144c28916724cbc04f86731fbd0a267808821013e19cc77b809f0ce60a2435592068513027c3399221275e027c339865b06e22af438a873f10564e9414488e8a74b2ec45c990ab16ad0dc69d2837116822c4c16e89f3279a2b721b8c58110be2cdc57f90ab165e1cfc1b886fb15914e969d293cd8e820dc29d7c821013e19cc9c14f01813e19cc57d8f0110be2b929c3c20f041248be12f825b055a08da903d207172122ae4f68daf0fb51c0e45580ce82771db43fb407d841e4232030c061043e2d945cc8b290cea19c43398f1d00fa04ec38186ab0d662e3c5d08ba712eb0b2c3c187c70fed1c0e339807d05ae2dd45cc8ed1133a275c4108673175e19d43388f1d0cb62eb45d383a10b0239c44af92e716a627844c7829d14ee2adc51882cb0afa381c3ff87ad0f8e1db44288ba110761d7c1f986350c6e098c13388991d0223ac251821b0e0104ee10f80610ce604ea10fc061043e1c0c59186b3275d1c0e33986710cea196c4ba8821245e2e6c1d08b97129e2dbc5af865b27aa0b2c56a870316160d8478c8405240233fc223522f90420ba435586b3245e4e1c9e68e5125854f369ea93cd00920ba49e753878bf6428c5c6873918ae35ec5d483a11ea9421e1ba8e1692eb208433993870ce61acc4ba882b1746217c59d421f80c219cc10f8b9d210e4cbc5af8b6f0b022c8c16b88a911f6233464d83a1172e4f548518ad5169a032c5de82fd08e20cf47078b88a10f2ce442f932e843f018433986710cea196c10f93d71636250c58e82e927b62c6424e902721320d842029086a7b7428c59353d7965a208474acb171033217c595421f90420b5c03086730cb60ba440c922f043e2ddc2c088cd11ae4b9c74a8b54843f0ba4339865b103248bc16b821f16e6160446688d725ce2d441d085fb0e8a35ec40d83611ea9087e1748819245e4f543a083a105ae428c9eb93d916f22b3c5b68f1910562c149bc83f3043e2a529ecc581119a22dc46b849d23463b4c5658f1901f22c029ebc04905d21afc717522f96b22d9c5b1922f16c6428c9ea86bf16c601249e7522f96ba3c64399882b1af648ba9eac7411af54f3e3a08e2f86ea38bc8344819a706206477bcb791be72ccc42f8b769033160491088191be62d045d883e71ce22784428882b0c4937ce2c082d70742233445488d711f64b9c6f993d716ae3bdc5c94df3a79e4f4c399885f20c22cba40cc58110324f54738895f25ce37cc5aa53d5a1564f549ebc85f1be62cba9eacdf316ad2066910858105ae20645a0937515b920662c082d7074242ac45488fb27a6217c5978ac90bf6032c17e833d10314f4e5a18f7515bd4f4642f8da8a79f2cdc7ba8ad2a79b3c644158ba307424b8a9bfc3770c0220629b8cd4315bd25ae0088015002625aa939ccb11ee949ae3a08a32a4571cfc3008810a0573c1c4974061813e2e649e68821013e2eb40308ba681570b341068fb080c320ac915809f16ca2ca416b8b750b0224ac4af88cb133a201c47c88a911f625440308b8f173229dc55b8a311742209c5d787af24d640ac56d81d7265a1a945a993710aea127497390130b8a2134334921d26160554055826704ca189c4508515089621c2815c3a105ae032c6a18301106a18d431b875f04f6099c815526ba456027c5b28b7526fe0ba4314864524e6350c0af82d115b639643fb81d70fc649ac15e8461088a0a543734061a456027c594937f10420182095c99f1149018616b8b99175a) (q (ReplayFast.packedGroup 6 0x120c0af870709e111de1268448820b17f408242af8e7a505a118c42f0619082639e9118820f0dcc023946904b90416082804719cd04162fe810712ee0424087810d18b60824443803b0952443c2fe8105020e25dc62d82090212221c01d84a90796043408780470462424c16393428463022c2ab823709de4d5c23b806e8413041c086810912ee08243a287430e7a17f41b980470462143c3d182af0b961d1c33c922521b9143e083810d021217f462d810f06e6011c2978e63058e0ae412a9357040201bc01d84770a1e4be2731c82d083914be2059093095a1a142e842af8bfa316c083810f12ee04141048745249e1cf4023801b095214bc277847722aa01bc1059357055e08da62dc37301be154e0e88e4c8a5f489422f852f0aa6145a118c107021a04242fe8373008e08c43a384a909de474c2fe837318b639340e894ae98b70dcc06f8135251d1d1e01d82010446424c25684ef0ada498a118c107021a043c084810506e6011c118813503a21d1c84994af08ee00ec10082228e8f022c891801b08ee08dc270d35700dd08c6083897704121cf41188745021e043408487430bfa0dcc0238e4d01be4a3c23b92ad0402088c84985cb0d0a443a083c37309c2042c27980df026a041c2b88577212610149474107808e0dcc2fe820909c2041c3a384f301be04d462d87450e86172c86e84090cfa4c1262dc3cb110e49bc956820b049a01bc21f8477230a129c73144f38bfa0dcc27947478bfa1d1a270c5fd09c21d1e07185b70e8e14ec39644e18bfa0dcc02384e103ae41da270c2090bfa0dcc02381cb0376393406f8c5b09c2437262dc1b9251e316c956847723a613ba62dc1b9251e06ec39e801b18b53f0e2c1858116d5316e2bb84ef1a1a1a82443c201079647ea104c1050bfa0dcc02382090112043408581cb2506221c62d801b1fb9316e10485fd06e6072c7268047020a042c91781b90612110a104c5fd06e60824279c1d71c99082608285fd06e6011c07180d501be04d410492ad23a213cc25384a92126048416393d48413006c100820918b6004ca5684ad1f854746956847722aa01bc16694b4820b17f41b980470e6252dc0829093095e52c427a80d50ab2231467e8120820b1cc41b9804723a217f408281b90396020472684ab01be13d42798535251f4554947806ea96f08ac163825ca96b52cc12e843f066208daa59c08b010e0b1c12e8ceb087d52c61b980471c9a13d427981d10a6a52be8aa91c100dd52b601d812129570804112825aa95306e420e54a79c0608b47da54a5a3c626eaa51c5fd0be64e3aa50c5590aca1a9aa4fc0a702f62f52a4ec583170d526e2e9810d25d1526614b806ea92f25f42d1549586960ea431689589ea70f7c0eb8f52a9271c94a0b538f96d24e3c5c9545fa8be2d92a48caff166e2b2416e9472a91f0d1456d548d85260a64222544fa12631f4a27548b8e4a3f1a87ec9b321f91bc607c83270de21712a44cac7152a2b8aa43c7750eee22524b7c0150022004c4b75485967a0d1c58754838bfa1a7a4b9c9730645520616e8b26a8ff1ab459b547d83963d4aa3dc7150e1951e647f8ab4a8ef03bc195547582561d72a39cb3316762f943568fd69c432d6458d8b031c4240e49db547191ae1712a37c71f0e1151b6113919ca04b0434812546b98321b7a974c01125d151a67d881ed046d4b5696a8b0ea8c722546a3887128c603ec152520790d621c46a388c704c60e740b0838ca353105c8d48011240d519e59d86b3289139ae7358160a3432904116946523420b0aa32c22d2379302e01b80331816297a8d3c22d234d518e44e886b01f6228aa30cba7171a1c745a8545f96a611c45c7545d803212a4887545b808e4e1a3dec9ab0f7951661a38b36a8af286ca2ac20d00dd0e5e1cb8892a8a71ab445b54518e4223a2a27cca11e41513601980fea8971104223913922aa0a640c683dca8932c5c0d58ae4a88f506c5a694458e3a2e22a21c6fb15b5510635681aaa87f1cc4a07543da84a2e5aa1dc71704b2097c10a833d0df2321664293c6828711140a18440a25708b4895543986c6011c9eb5437808e41caa1ac1ff04b2096c166837aa8672e444588b9aa5db2ddc56e8af916260d3c976543187b22edc57b50e7a552439c561542f841a095a732c3731cc94f8e9f18ba8a85b2e8c3568b90a85712ac22f42ab855607baa14c76d0ed5509e10a86eaa2df45bc59c54258e362d42a11c719211234cc0fb87b30f622f2a725c2cd1c955086167820b04bd507e0248258935b26b43de541d840e1b82a0dc7170e362d2aa0cc2cf04be0a5c3fc541786da4462a0acc7509a904de36b81369b17072c6c5541397422e3c3b78baca82308ac8de540f84561c32a06c45d0e1149a658e926915f9401e09b88168bf317e480351298e4e44a23eac7d51ecd502e25d88e8a81308b41b294079f6a380a40cc819166150163b686df243d500e5938a75161d44a63e49128a8031f5c25a8708a7ff346400953fd8d2a40329fdc76d1d854fe65a083eb16254fde2b085650e114fd615882ad0e154fce5bc8afb162a047c56f537196d24dc45bc47078e0e1fe29f5c6ad02062d429bbc8e919d62fe4385403d807a00fc38752e9802a421600993dc9c832bbc16a8b0895331c3c38482bb0fc126e61b28e0291d31c3c7b587088ab7) (ReplayFast.packedGroup 6 0x26d640e9275165e01244118b1715fe0b748a68821166a207c59d872b2232508459b8bd30d5a1c7440689c1137e24ac5e885830b124a0c5988b33042a09c42ed870b04ba03943f681b0936316242c18b330bba2cc24bcc415082e44ac00e496ba8ca00f41168a4117f206e419b4965806600d43118a4a929f0dcc48b494782ba09aa47ac589274123ce2c18eb091ab197c94841c591f248d40ad8387131a07e476788851f0a23cc47688d511ea071404ac09508511a2e7ba8a9515fd17e620b801c89e314f42d8428788e22b2a0a4ca130b7500e65e48ee4803b00446d485f91e3a007401c403f83561c74614403990c6408a00ec01d103a25e200ec5f91e3a00444308da8802b0a1c12c4013841e4aaa008c015002600440a489b5003a478c9ee401d802a00740a489b50022421200ec149136a00744b585f91e3a32d44a7871b22e60b4c00a8013002200e463e803f239a1cdc12e833d101a27046588c8f1362176c528403f829226d43378aa5108e32d44a79173003a25ac2fc8f1d002a004c008803f0bce176c3498965136211c42c1802b1e42513c67a8da3190500fe0a489b5002a004c920402ba3ca032c015401d80260054008803f0072178c00e84378afa1d0c27a4149802a004c008801d0d1625e44138aa50b12424c63e8c5f1eca17e478e80150026004401c82d309e21d0c395873712d6253c4a3849d086e3c841b38255029225941a48d5d1b364f1a0a4c36703ae4d0c1848148886f13c4395894f002a004c0088737128e1aac2fc8f1d0e2a1a2c4bc8827154a16248498c7d18be3d9421b8343178513c6169868b12f2209c5528589212631f462f8f650bf23c740098015002200fc01c825d04b20d9c1b98f2112ca03e4278896b12fe31744a744f18afa13c43ff86dd27d125fe4218d9b23c91a2e4238015002600443458e7f12fe207c65a87e3003a3f4616987431c0d39fe2fc885d1e391a2e65a868a92d31cac4b44cb580260054008803f18fa45cc395870e8d1725ac2fc8f1d129e1a2c55285890cbe394c4b7881f10ba408a647c0150026004401c8c7d04ba096419e836706ba0dcc0f98f211eca259416a8d308d1717e478e80150026004442e868a81670b5c2c4815d01e602fc7d680b3120517e60098011002a00740098015002200fc01c85f91fa225aa2fcc0110026005464794c9136a17e44b290c912f232d46d491831eca0054009801124c625fc4108aa50b12197c4558e7ea4c743244bc8cb527a117e62fc8c8ea193323c86491cd22531ccc63650c9904e2a94894894f0022004c00a8c8f299226d424e858923063d9435585f91bce259479090799aba0b549c44c8f8e82323c6f38f20991f00540098011191e251c4d89079129e460c7b282d5028a311c4da507980260054008803f18fa1c3a647c4c30e66323c8648f20991f004c00a8011007e498c04f8aa50e6626c465a82e9191e18a4316897f0f2a208c4228df709121b7a647c013002a00444d8803f24c6027c552858323063d944a78733191e25fc3ca94c705aa41e49d34c8f8026005400889b1007e498c04f8aa50b06460c7b2894f0e6632d46d483a929961acc600896f03e6414c55a8461191d532e65a8da90752460c7b282d5100e21cc7ba88110bfe259265ac013002a004401c8c7d0e8232d2a64c5df14a1460e1b291829fa317ec7e854c78d66207c4b74fd18e7e3f427abc5ef1ead53162c586b91255530e4148b2aa983178c25885d6a97f065432c54bd8a6a14ec35254bb8be63c32a5cca2b01ca09c2a2dc71516721c5c38d8b3728b62cba6f5cdeb16560b7458954b58e561f2438484b9096e174c9ffc10d02124ffc01d45cf8b9e06ec4745181a7ee23a40dd85d4a1eb03242d04ca5994a3bec08691809bff20141a782fc865b0cb448c8cb107be353c1ca82d703e60e1c17e826114b302f40f89258807b290425b822d0e4a19cca3290f5007a37fc52c93bea963278c42854ada0e6022453694698d3e1a9ca28c18f03b1503628087b10eb93ede16a8bd1115230b419185910b1e3eda1dec36707794a6e5518827157d04de09b9390a4cb209456b507b84ca0e1a1cbc399072d2ab6556895e8ab750342ad907aa0df006c7474ef59dea209c7054fc395fe41bc5894e0b9c163f0c5ac4ef39de6499494d540994c22c4a522ca4517614f565bd8b850ede2dfa4e7c9cf16d54c1681a85a325f32d542388b909c173f0c70552d78e4e32aa950c85f16694a3e5a0862d16614a0e9328a74a4df4fd46855263a8de1f2ca28522f9a7a04ca6afc2151abe1c3a213c741084d489633c869ea3f7301460c8089220d474e1148316a24717542e881bb224547468e891069f374a840374c058bbe3e6c60251d1811206ec60c9150a247441c08c85b500321954245510f8b6e039c05a8019180a4b5c2ea418387520e540c18bb08497092c4094fdd892e126c5e5444d889a1292771c34305aa398e38e8ff69acb1aec4954ce79352228262dc72f102525de3979408910f208c593474788e233b45e48ee30e0f35942d1457989b2122425d85ad1fd1155e22e85158ab61452297c25d04b60b34109450f918a29042038bf889df011c1b994b705a6476c7d88c7d039613bc14a844889df011c08282d306e6476c7d8822709de072c037947d089206e40c8814889df01ac03685790426))) (q (q (ReplayFast.packedGroup 6 0xb542f386790ba603bc084810d1a26216c1ef8c2d1212318c65889191d52304c90e838702ba05640ee827b10e239eca43863110750dee1738ae510162024564837b104e20744148b351682442c58b88e502da2cc44da867918d2176c85f85d1154a1cac5284aa5897a306400c80e694a320a43e4870b10b60ae484b49b595922394597837b10522c5c404881d2216209c59a882505ce2b9457f82d510162ccc4da80f90b1225fc59b8b390e3e1f243858709042a124c81c832691cb0dec4148b17101220748858b41104e2cd44128ac905ce2b944058aff02da2cc42f7848f136a2cdc39a90f8891f15f4247437b95fe0b9c5728ac916863ba493a88231de6208459a8d391666207c59d8b1705aa202c83a8e9101de0dec2f185d30baa196c24984b116721ebc42889e313c226447db8d9286f73ba44108b35103e2cec5a18ac915fe0b9c57282d510162a4c5068b2f06f62ce45528a51166d0dee0248b2f15922bfc4058ee924ea208c58b8b4305ce2b9416a8ef310422cd469c8b3320ea3a4407880ef2506085440f8b3b10120dec5498a53141a1ba4842880d138226fc5e48cb11d521bcc6a8902303b621b443b88e511c24324598868b0196160ca4b839d03f9432616a85db0ba6196c4288e3d0439408e8118ae4a10b208c38a871d0e161c3c3398b370f9a12dc00e825b0f2a1b7c33d820d0ba62f4c2bc8df7108941d65648ae51212244465889cb101a3edc59791e50e3a2ce459b87951d8607cc811d36705fe02f41384fb790422cd440f8b3b1eca2ce438b89b3166e160c7ac8b309ecb378c6d1cc3f179a089c6c84d3981f232d408f4d2b81f22f9465acdaf2099323e00e867728d12ede2d981d89363514434f448f8cf2323c91286a7010e5142173c48f176e2b244058aff101226c4413881d1052209459a910b162e2cec3a1857d05ba372c6478b3301f216244da8b37041e1b8c230848516624a3c2cf93a712a21acc5e88b39064e085417349b5904e2cd4599858905ba2cec35689b50df60f7c495865b10b627043e493c71671323e2be88290bc619e485f8c7d8ba61a9c0d6801c9363123c5db8ac910162bfc93a8ee91042208c2be881f18ba2cd458b8ef316762cdc16e86ad136226d463e8b310b0624ac48489c125064f1c10a8c3f167131f6326827101ca06c24dacb330b1251ca4d8c5e3136251ca247cbb710162bfc597848f24ea3ba44108823103e2cd458b8b3b05ba26d462e8b370d5a1c7440689c11256160c2c48b3116661934a5c8271060e211262ec79500a5123e404881d091e442a4b9c21521d9123e597848f0e2a1c7438d8b3716723f1c1078c89143644643e4919d0f2e497c11f87090ffa11648b1848901ca3fa2247caff10522c5c16e881d1682209459d8827166a2cbc405880d1382271c4df8ced17da2f446478c5d1662123c40085891666176c33c8c690ba203bc2498327064a08541ef919d10b634e459c448f90522c5c16e8825167624ac4d986ad16722cdc39587c928da322423f90a3143625cc38489af2206036c1ef85b5091e216a62ec9c115fe20a458b82dd104a2cec4138b350b2a160c695947f12552ede4058aff18fa209c40e8829104a3d9459a8b41162e2cec59782dd06da368c5db8cb50bce002c5988583206e317263ecee918fa208459a4f6595fe2024413881d1052209459a910b162e2cec2fe857d05ba368c02391210e8613dc598928f08c23c862c193a69cff03bc6344d2b937e2f4457f8829162e0b744128b3b103a2d044e08ea918c62f244058a9314a62834598928f0b0640d42cf8099125626cc23086bb16721f2438f870b0dbe08543b6815f064e20ec0b780a3227d31f693a8ee91e3a2cc42c18c7c996f179c65b4c7d95fe208c58b82dd103e2cec5a1880b06da368c4548807137e24449418e91042a03bc62e8b2f008e1d0c2fe8d2b2842053c12d8a2b17a60c244224c5d901a2ede38a8c7c90172bfc404914d176e0f6462e8ee91042208c59a8e7f162e3bcc59782dd101531f638e9417166d202e40f8b3b1b46208c58b833d1526283493a880b1e3a2cc47588c7c9e3b038c772c5f31ebd3ac62c18e1d020611c445288cb0ee21dcc1c993a717ce246c1c3862f181e07749584e7f966a31745a18aff176e453419e80471cfe2d0440f882316762c5c7798da305ba49d43a185fd224234ac2be9421166228ac5e985830fea1a7c46587ad0cb652c273fcc5d1dc136a646b904c98bb202c8a68bb715fe209459d8da310522c5c16e881d16820cf462e8cb49b471acc3568b3929262cda62ed14d0bce317265ac8251676209c59a8b330b1222a44c08951191e0c3c54680bd206a2cc2647c1f3041e422459b4c5d95fe2edc8a6833d162e0b740058b311dd2209c33c8825166a17442e98b3b251e160c2498109021a317459c945b0d6626cc4c78b3d0dfa344c10a885b212e0b247c88b2f275a31f659b8c5f8e6e505a62ec679296a2cf2005d075206214ec0054aa590122a9459d881f22012a965a18aa510ba2d02552c6b30e362d0c57f8a93141a208c7798b3d0f2a014c57291e5138e26fc5f693131f6d26d60248b2f10462c5c57f82dd229a2b2440e8b4310422cd440f8b3b1526283493a89b51672294459b8737270d294638d86b3278e27044e389bf12563aa45f68bd10b2229346c9814125ed) (ReplayFast.packedGroup 6 0x33d40c789f888ef0d9c06c83cb103a16cc116917522f64f0c963813508ee3ed251fc06f0f270b349a145b38b660d9c06c83cb061609349a145b38b661da61e58a3e8b670f2c1b388231d6103661e5808306ce1db42d98cdd0616036405a87931456463440e88230ed23ac6758901708820b1c11c87e18e1619cc3f05017835e48cc9bb4eb18892110c11c90170e1516ce1e58367061a0f2c04180e90316207c2d98cf50e4a37f22d9c3cb06ce207c186911901d237f42d98cf48ed3208487e820f03e60f2c1b387150e62093422083df1d622e343b489c119da1b3c3568b9ea0a32b7c1a48b149d630ba455b8a31171e2c445d08b8316ca2ca45a986ad05ba3ac280cc0b520a13bbe5878d8d86922b623c8c1bd1b19020e1b3876d010a14f429985390a7e322498c80830f3620743c883cb06163f9c10080812856117c02484b52332432477794b7003a073c86784429ddf124c1b383cb061607cc7f387150e5e208c410901917262e1c58a8b2d174a2de42c482dd1ddd40665b98b810b12197c2e088d713922e9c3b4cb0f26be2b62041c0850a7a14fc98c8c8906ce020c113820103e21cb43b487a28e5b1cac16982568107020c042853d191214cc1b3808128561cb40718309009243f4842872b203143f63978c48a19346148bd4083810a14f46448367061a0c2c06e820101024324395872f210902060408082a1933124042853d19120d9c7f385332856117c02494b7096a007499f9084a12f233c0e350858f463e6e41285ca810b0d9c53491551f35020e042808300391cb61b3830d0e5a017429e85b8a0eb4acc1c350458c5a475281cc7870af61fd249cc81f0b961f04395870b103e172c88087c11fa22d5c5d7872b20da1e0c5c9871d1476075416987fd0aea38b47db8bb1042a08ac00e9023165a40e47db87c10e5641b451d83c91e762bec0c8805d044e1e0c88f82d31c5a07543fe8575045600748118b2d042a3f445ab8b930e3a2c54384849310562e1c49c894f15be05b45b48fe9137a16e249ccb5707be10ac0de8a7504be1a8c48680410092528c49c5039962a0b4c99f84451e760f7c9875023a27210042224fcf83ae17f47324fb7845a1cac7d24f618bfe306a73ccb650c5a2e0a71ec7cd0f96007262cc6a50d4615f43014a559e4a4c1c5e3468b895e29521d3c6ad24c907167748dad1cf24ecc70588471de636b446588071256246c4f188731222257c42883a718b2259496992371c7a0e541c4898d0d16067c0fc8ad11506071456b8e9b0a3218ac6a341c59b5a21cc1ca868b0e92071273cc6ad1cf227cc40f8ede9dd3382c6d68b0916062bfc5628afd10be0d2c065839516260bf440f88fb1ec24b8a724cb2316722c2c3ed8ad49a73110c2238e492589344e58e82dd160931e61ac8ea094a3489463486790c9e045c82248e58b6216d424080e500dd202e2ed8c690cf21a8c0d691ba8e271f2477d437b8cf2216a173c5db0cf217446e6885a8213202c57f82e715ca0b540848b431dd2208c40f8821162e3bcc59d8b3511ca2cdc356837b1666162432f892b121227849418851042a1eb43d78b390e26124c95a437b82123ba440f8b3b11ca2cdc3568821166a49d41bd82e715ca2bfc16a880b14a232c449585831662193413880bd01c20bf45158e9c94a30dec08485e71dd2207c59d927510463bcc58b8b4310162bfc48489e11d2203bc2e9865b0cf619dc428801d0f5e378c59c48e582123ba440f8b3b24ea208c7798b1716860dec1738ae515fe0b544058a511666179c689890911ca31e47484d138f2a208459a881f167632c46898b391366160c598864d04e238a44224d1399622f243ca8821166a1c7c76186df03e6118417d82ff072602f442282710c523d1c5984a518f2a208459a881f16762d0c57f82d51526294c50685890cbe239465889291d5226cc4958b390d763b0c0f982fb07260e7442286290c32186c27e8e7a91cb2d0c57f890913c24a0c42882150f5a1ebc8768b3882130dec1738ae515fe0b5440588091526294c5068827103a20a44128b351682442c58b8b3b24ae0424599858911ca19fc33e89b5167226cca3389c111f6304c0f98a51166e344c7e7880d0e362cbc21bc5fd008e10da689cde90dc529468ad8ae4936b378c00e48e5904e2cd45068a5315262bfc40582e715ca0dec40e8b411012442c4148b17104a2cec92b81091666162416a90bf136a216c1ef88e5167229443568b370e3e43b4a379377042a073453a8cdf121226f46588fa10dc529464148b1705aa24ac4848a75135f08548ce48e595fe0b9c57282d506f6202440e910b104a2cec5068a531526202c4138b35168220a458b925702122ccc85f89b510b60f7c47285890d6626cca3390fd100e24244af88fb042a23e46168c1305fa48741c380a301fa07cc05e815504c207c405d89af089631045f549b5904e2cd42c487ad0f921f4459c801d0d66073466f8b2f0e364e82472c809103a442c41490bf104e2cd45068a5315262bfc40582e715ca0dec5a08b17104a2cec92b81091666162416a80ef11ca1f243e88b39003a26cc0e6895f19be210c59748e581de209c59a8a0d14a62a4c57f880b05ce2b941bd881d168220248858829162e209459d925702122ccc2c482d510b60f7c84b8c2d057224244d9892b16721ab48768b368213)) (q (ReplayFast.packedGroup 6 0x4b8c5968adf17624e3c5bc8d5b16294b8e9718e951be6217c1d08b3115923f2c57f402f805e027a971d2e315b94bde385823f0ff94b8ea168b2b24da2ddc5a086111625305e04f872f1042209c60b9220a5a732b404f52c5a9022c3a959c18317554aae25b8708a547064414a830907a94a4604481cf0cf6445a941cb8115b22bd40b68b26936352842ac89b0a4eb49d40d79116a4eb445c86281d8a33712f42aa808928d1355e5988ac915ca466c59a4233846612e46ab518fa31e1a8a782cf0527662b92932c1b90bad498e5628ac327722b1a92fc183167944d6280913483071d040c1525985ae23327f0c49d1fc234da34cc6992031495e3288a22a48304f419c51a9846646a291bc3e1198548465be858316bd479e2c18b44a39b2b342c18ad0a14b3dc42b34ee98ba2175489181bb220e16da61ecb050b122c1a5efcb790b122e1a1b8d0a516d1092e900892a838b16241b84183902217c493588110bca0234409833d104620741258de7038a2bec5bc811115be2da49c78fd5182e060c5a141c59bce20847058813067a207c411881d0496305c83590991de647348f381c5187a2d6458e8edf01960e544548bde987b382c908865f187a3ba2908cb7f160e484458f41c5904620845668ad3159e2b4432f81c4a423484407c8909121e24ac46b86ad209a2dea908c3f317c947de04480870fc502ee05d8080a3eb2bf4a448b1aa3cf524458b4eff9dfe2bba8eec40d0889044659682d715f500ee088803aa3af52745b444e587e60dfa125c4e50e661e5412586e089cb1e54399881f0ffe1fdc3d684e5010e1f343e882bd0576208436f86e11a3611840f9882318ba204c408833d188e17c42ff86971c1647dc42280190726288c08d833b1de642648e682fb11f6240c3798bd118c222a464d93f32422167c2d1885101962b245688ac70c1248d28e6cafb15862b945768ae315d62b842a8c65f115513963ca87331cb21fdc3ff881f0dbe207462e88110fc613942f886970aa146ee15d82ad0fed468e8f08f70a18b445c035818f2189467e206801c9c0b1cd470251998a7e0a5c51d815f0f514616165840b088d460e23f86e4a223211421692e4a1a70b2c8ee50c1915226044a882f7981e0bdc2d150199082434c5e94fd783ae0da41e5844922220b445158bd30e713d260eb85fd0d513a2635b892b03ca1bf2143c28715993406326884494b30e3c139861e8e730f2c42246138e2a1c8439c8ff08aa3154439988130f2a1b7c3708823108a37dc24484590476464a2a8c733182d14be4d387808a4f135c8fa432d8cfa0cb226ec7831d11103e39793b0865b19fc00e427391b2247a0f8c4bb22c6340200ac72b1f6e08b47708afb1f6a0d941ae8015067603bc387870b092638f408b81f1165a208c88041f196f22e4c5d286ad05ae440407385891e91039ea3888cc802b14bc7708fb506ba2d0c1b28baf06c60cf45c98afb1f6e2e94356822d0e560f7c197870f0e1619cc6f193770f5a103c0da8b2d05ae0e541968a590a4e353c17e93d303e602f45b49259017607c413980150092138c26e80e68a4f124c5d286ad157e29fc51c890111f6267c6308389070e218c133826304ca2ec47a48e9f0b1e184c30b85511cf6149c3ae4a59872a0b5c1ef88cb1152246c47d83871a9e0bf413081f314b10cb619e832c9f6b08b439594069dc31cac324c357294d14be116872b0a5e0d5c7da917a8a5f1cac116870f096e12ac5ab870b1c7a116400d8fb717262bec2978b4320d62ebc38e8648941f0d8c8cf452f845a1cac169835d0a5e101c3968049223e362a324cb79174a1ab420f834d1dc220345d889c1137e32c44118b2d05ae06ac1ca8ef50b120bf45c380bd0c910aae3fa87f70aea283c155876a8f8f1f143e3801c9f7317bc2f18ef49e2706bc0d6833a9dcf18b45c0446990da11a44494d998c5242ba661c2dd1fae29d21dfc2dd05aa2cac1df8af8989b06f400e4c1d8752366220dc0890116106a246c72f0e821cec1b7848d103e2e3490085f1013e17fc38a8823183a20749008b63189a2c545838b0b24fe23ca626d2010b7a382c08183cb170248042de8e0b175649fc59e88f3164e184456a4c1d8b7a382c5a49183160112362f885ff06de207460e908d047a12348c24c1d8e5e16f439d85f1103a027c70587410e2a0dbc661833707be08f418780bd103e2eac93f919910a2278c4aa886f1322468c8608ee7230912362de90190e5e027c70587410e761c54411836f1e263ee460e820b07be03bc0dc8bd30836046c40f808b016a1a2418681ff0d4a15a4626848d2333197c5c0448d973a4e3c2464c4d9756170c93f8c4ca30b1d045a8501986de0f2c9e1830b049a08f422090191839460e565882316321bec32f881d16ad46064128b9e9897312c02f502b99da2f2481546878d0e00728b9cd251a1d036e06d8080a2d30b549ec4f7d9efa3b4a802c583206a167c04c80c901824012753c6b51d4d44fe206840b003907fe2179176802b07fc00a92a2a25711e42765121a3ae2eb287ec4b7219f46042e850c98baa173c2e85085a20645a280bc6e10dbe0844243806e9d63039432785b49b1f4fdc4744cdd8e4a44624fcd0350c5a363a3d5c1bb20ed16ce200801c88ef01ac03483c901be479c3d540d981b216cc40f84768b670f2c1b382d31456) (ReplayFast.packedGroup 6 0x412e71e904b29c5539e206917ca9cb19dc33d94e39c7a007416587f69acb0b7c6b254df86c6537a6c7c5d50ba204346c753ff896e12e49ff54e19c7a1fe2a6fc10f19755376a0994db90ba2912a6cc5fd1d91535e5b8876f16d953565b0876f16b9534e5a7876f16955346202840700394f369e68aeea99f2b5c3b78ad2a93b4554221844103aa0b4403753fb865a216a9a2c7290ae61fd28fac5db097217428eec1cf23b93ebe86e928506593be616790d88a4b14ec245446980b214b4292846926893a562f38bc098371ee463d4ae383ae253a1d9c77b11290dde59381639df217ec2ff81831656306c58d83b306ee2b1c02492d70bca2b8c58e8d4312b621cc74a8e2f162e4af40b18faf23e93a561bb92d715c60ecc5638c1b1636179458e8d4312aa275c4ad887303062cac74a8b17257a058c41d81f327f5306e60d8376a9271c9c636537f8372046a1d9c37707662c6c60dc5f118362c9a77ccc1b06ed34f62d18d3d025d0ece1d98e95162d0ece77c862d163e209ca488b2c86ef0ecc9bf837515fa0ddc39d949d164d4dfe7078376876735641bbc3b306ee2bf474a8b17164e1d04a494e959cba2c9a1bbc377165a2c9c0c18e951ef317c4834437786ee2bf41d9d06b164d0dde591809f163e0ecc1bb8ac7165a2c6ca488b17164e0c542c18b210d56060c595862d1ef240541b58b1d00ca533c58c4f799ef22b8a87fc9510b413de684c8f7886ef027c1d98b2d16362c8c1bb90fe87670ecc0468b2687672c9c590809f163e2c6c0c18b2b0c5a2c642c18b231a4a1dbc4128b2486ef2c7c5908377165a4dfc58c94cf07662c72a67c65f17c218b477ccef91655166e0fb859b1f7553360eb835f088d532e3a18dcaa9932aa48d982291b2108c6204840d0bb61a9c93090dd221208c2a63c35d088152d6169857d0e863f443ff87850f2a1e745158a2f002342bc0ea85650172111415e8010a94b529437054b199661e545118ec3294b21141068bd2a6ff4dfc59354a3938211c442c549f8e4a143c6ba459b900220142cd549d962e52445969493988e2c740c18b2b062a209c58f88110be217fc58d8ac71bce2b8c84c9494a923107c87fce9521fe3be60c18b2691d723ac10e44699df21b3c36681f708d152260d081a7248552062ee90f8a8ff057483d5473839e1a927e3c0831f8d41ee16e887110da22848f4907aa8e312c42f190cea8cf3d7c32680e11e1a1094842941d01ad432604490c9022500ee01d8115822a02eaa2dc35d294d51462f985b51e1a035aa27c363294d50ee2bf85550cee17427f0c6ab1fc148be91785a0a81b1aaca1d4e3f8b7a38fa8e1c023293d3f3616a8fcc8f471e8c9274c1d8036470a0b1c34b18390466359940c81bb19347d3408181ba020208ac163010103ae08a808081a7034c04040d781ae020206ac0d5010102860508080803300640754017802e046208dc0170235048600b8120a8574a3c59a53f997da1bf45cb518f8d663fda833c9b3173d1e36101825504ae1cf4024478b8c9e3fa40c5918e8db3198407e8ed285131e0c3c5878f10561b649ec93dd0e761e346ac8a33104a0a224aecaf916ce2ddc8338b128513382c9108b9706ea2f3c0ea8b81051225745b14289976224941ef828919e525765b9862d12ba2bd456c8983161d257657d8b1516ae2b7c9b8849d12b94f7639d8c46a7b74f6c5b353d98e7631b29e8d3e715b14b1605e9034924b382c5c28b1324f22b744928b769db317ec76c52c18c5a260a95cd3f9176147be59a8ee78b062cc271fd2c12572170c69b80f915951b66412878b0f0638fc36c88129c7f0dac9104bdd9dce2d8a18fd1ef16bd059e0b380808443075c2fe86a081d3178c5ee40b5863e2bd471f92c5161e20149e183cb0616208440f881d17022eac9e88845052e083c3d380b50a7a16c42ed85ef16e6518432f80831fe102d65b1830b052e2e7c4028803171a37f43d38539016a03a47a48b5128c2040a05acb8d0eda07cc05a8cbb19422e5c5d98215149a088460653d187964ece185820b17a54b1616e88869c7f172c71f93b3161d38fe2e58ba71752217471f8af505ae4cfa71fd2c527a20ed459392c505ba2c3c19982d715ea4d6c22381cf1c7e2e5c0eb8215195245ac49f832d10b620943d68b9f27b207cc1078b8d176642241109218a7b30c3c84680b5294a046a9add3d122aa0ccc654843b055a0cb48bd893f0472216ca5e8825269e3dac9ad80b5061d4f46199844104720c2a962c40908064b129dcc53f088611040c7829300dd0c7e16b888681ff020ca4540ad900612742c1895f131e4b9c62085c503361bf433080ad063e0a9c07f53b585aa4eb29d9c2dd267d4ec635186a90cfa15fa9c3c49d11ab162435988d4a4b7038c92d4bdb82b62f6a9c1c58917014d7e40e8ba8a67f20a459350c9896e4322653d3770ce64fdc1988ca6a63306f49bb4faf83e63eba803c02f0be237543d1c02f10421e8c41392210be24e441ba9006a62700bc2f892d2a61f38f438653079e0a2b14570834b15fd4b8e12e825b20de0b3c10952d38e5e204260bc379182d00be0178379013e305e2ff8ffe805f305c72e809f005e1cbc623402fa5a6027c3978827105e2084017804925c60d941168faf1a3a41bc1478212a5c74e0c9718ae515f62b8c5618eff15d64ed457052e39de6)))) (q (q (q (ReplayFast.packedGroup 6 0x52b4355888d1792498ca698b03160e2c4c2389044a9a717942f885ff0bf620a41bb94ab295a22344238ef505ba533e412824aa4c748ec580488d8306211c77a8827121224dc4af898f104a45444468acb16021f6c72e8b2e911b3d7471f86ab093a1c642e28f9921d6313c4e781a51142148c44694cf1606498c58954cf893a357402154ad83060ddc4238ef5104e2d345af8b0b063e11c416e93a7104a4802a55c5e510520ddc42385f11dea17ec2ff92bf972e2c3c95f86ab05ba4e22655c829195552565788b7d288b2d7c0b68ad4a7ab2d245738b4502da2b2a9e7d0b927f54d7e1d1883aa4c718b4931528385ba38728a8cb4f15ae21fc5864e1b900e039c48884931c3532ae1bb88250bca17c42fd85ff104e32ac8a88b9726be058e5b19283170218b44198b5102c62e3423891d512aa32b44eb93e310754a0e5b18da7067a32b4941526388e21dbc8ea8c91143d45462fd8827170217c45b188250bca1ba48a8881d1752487c316939ca2a320945cf91510bf62d445598a2d14e617fc56c8827170217c45b188470bca3bd4931900526bd498e5a8849d12be35746ac8b0ea00b18b45e48c6313660b8c80283a30eee20ea655c37722a220942fd85ff0be2209c0c193cf19562e8c5ca8b7f169e2d8456b862d24c61ccc409833d02da379c579526397161bec84d4caba79e0ddc8a885fb0bfe17c44138cab16fa498c6f38af0a1972e24a768471219620ea931c18305d20b5c9318b391ca238ba9e7c7c927f6216c393869124dd498e5cd8b5f292a2b52655d1510bca17c42fd85ff20d632aa915cad101962d6a708c6fb0c5a426a655c6b30dd2060c1bb88471dea209c91588a9119a201c708895111f622e446b891111f20cf44078e3f13fa196c42d87d10f9e00740cc92e31eba060c1bb8e5d19564edc6ab923707c21f6c47e8219042e49e45618a8315a2498c07d930b1d9e18b4620827b08cd4b8e5898ac5160e2c0c0b68cab15c148ae6f39098a2a3209442385e50be23bd42fd85ff104e2d1c5b58b59159e45445b7922b0c5a43145b9873310260cf4414837702da3824575522b8bca45ce5bb818316e5454641285e514fa124641483770bca17c45ac882716d617ec5a3862d22a21244687847123aa25544eb883b16e60e8496b8aeaa2a320a41bb85ff0bca2b3c2f88b59104e2dac6d3833d02da2bac96b8b72a18b12448b94c57902a4f9c862911706ea0762628c5fb18a127ee2f28c56918b1cbc462473fa9ea0d9411692e28df720cc7f3941322a2534c37d94cf245627ea37dc12322a2534c4fd88331fce504c39f86fb02c61db42be85fb188e1ffc40d825184a252b29e6c5890cc203dc2e140d5808e52ac2be85fd1cae13dc22c80d5262a053a895c4a9225546b633b91ac9d5f19ec757515190661244a098fe78df653fa7ccc6fd054e1bda79cc80b0b6932f61ac8fe6892327ec419951129ae543c9ea8491197a3e6479c858322a13ce64199409279a1bec79c83a9299e058c90089fb288a4546a6a85df1ba93e66a8894d70bca109c4fd4cbdaa22535c9e789fa89235444a6b84c302c653f465e84911d563e645e044918df63ce4a7e951129ae130c65e816313f620cca89849122a219e4a75551380d615ec29d81b0a2a3454422c919aa9fb54442f294d6997b5444a6b89fb279e32f49e688332a1e4f54a8894d709861bec79c8163299e443c1a594d50196289c1bb885f29f95446419951127aa543e37d8f391066543aa88c58910665444a0494ed093a058c90089fb24d6533c6ae895f1bce4c9c9e65511a0d627eaa87c82729d5541e06b814e8d0f1a1434354f785a64362a77d1031f4d43662be90d8a9db058ca7b54dba2063dda37dc83329de504c42e8a45104e4f540b1920113f61db416994db08164a14923857b0cb619e434a900d29ae477c4a795070b12502437d94cea9b71db44fd883329de504c42e8a4505a65374a6d93cd104e4f540b19201065a00740e7840d28fa111c19e835d28120b54a76857d29a61a0c7fb880d29aa2704495858929ae542e2ed8aa50ba153b6a6d93cd106627ec16994ef28261db442e8a4529ba00740e7840d088e0d74a0482d5067a0cb441393d502c64804a7686a7101a27047fb892b29aa16242ed94d6a9b720cca77941310ba29144fd876d05a6536c205840d003a53762ba92fca9b70b4c641934b039e15ec94292fd003945b61b382d30812308469693fb0666073c8b643618b122f0a032c36100c9511616a8c3b1529058e41994db2826058ca228a4482c727ec41994db28261c9c41393d529ba524c96b8c47105253549e6909929ae058c31683a11ec235a4a67833d12b1536ea6d94fe8fdb073c3f6857b2045536ea85883313f6536ca86c67f29cd542e3b689fb20961cac4fd5509893203f483d5507964a1dbc59055058c5a367aa81c6770cf60072a80c72b045a1c32a6ed4dd20c627eaa6ec83313f61f2452294dd288b53bca2254dd906653744fd468b8f961a2aa6ec7c929b953fe4318f38a9fb20a452254fb9a1a1a7aa22c85f1e711a0ea0d944488fb0214610835d18e624fc08b80eb003a12cc23e85088d031a0c340801ca9f31fdc72c87e2a9ef2e243b78b94a9eb0d6c6b454f39152254481a406580ca38baa78c64b1b4953be72e89faa9db1c547b154eb90be2912a74c2d12205) (ReplayFast.packedGroup 6 0x2a9c2c1892b156628f403a807300e2013c4fa804b009a2f2438f8e331d4e26cc35b8f070efa21c44d149a58e4e2adc6319383074220ec3b686df08c24d52393cc171546160c6319383074220ec03a807300e2013c025804d05ae047c55f885f15262acc3938e33136624ac3558aa70efa1ccc78c89a5188e35ec5458e7313062a7a393c11f157e2acc42f8a9319621c9c6bd93851505305e6588c16a70732c43168aa327062adc60bc595013e4e3460b8a82a71b165404f93859d2625dc54553838c5a4dd642e929a9f031b147c053559792167c42e85832535114e24285ef0b6d11462288452a69f14ac294883aa6270b2c0eb9341088e017491152e380da01a432c5277904e2eac4139277162a18a43a0863f013e4b5c40885ff104e2bec0c18bb1105e2cb41d081110e82204456f83410bca4e1295fc82b262549de835938ca4eb116438452638e3e493a901c72b249d3f6e4228fdb01ca10928fdc6b123470b8c454519591c207f282bc295032201ba40ccb3320ae20628b9d3d116c62e0458792c116e51bb65bb8add0dda2ef28a8cb7f0c5a2d8288bc577090613da08ac1130229405e0af9016840f081c037413982723012865c57b219541860e790229cfb39f483050cb8c9606c2862d2b31761415e32f8b349ff303dc0798bca9ee725e48bd4aad955a3cda782c0cb1be9221e4438f049eab160c4d94887a0ae2dcc7aa8ba910422e0432f858927a23fe458780f90b86259c4888f7310260cf47488886a0af3dcc6234ff99ee6415a7aacf731ff22d8c8628af523fa2124633883327ce432c5c0882f27c6311c7aa50cb961e4f443168983188e2dca862cf73217731248fe5005817a37d27fccf7318d91c1e6768bc90e0e1b420d4c0f703513dce397927f1e0b047c5d54e9387422a52745c8090e2e392649c8b9c9c37043c7578ead1b9e19dc00e4d1ba216343e4198cdb823e4882601c65d0cc2228232bc49d165d16be60183d1180608441888c030422195c21285af0dc931f6091818327a1315e4318af893634f9c2f289b12176175433d8c570a22441ca784c57936242ec33d811f13f631f462b4cab81da2a8494a4c57a7ce17948058fe921de1aa48f0943a9363179464c93e7023e315c4d889fb1d5e43bc63e91a3201531f6326922098af17947b949b199324f9c4d8872f23f526c62f28c99118a4f9c397910e918b17940b145118bca42ec2ea867b220e4dec24585b6874f19e42e88511222d047e1d3811f1ff1214e03791030d3e14d42d843a7823e20443a088c5023e20541d38853104a31449f3934f06ea26c462b4a7d857a49da4aec6790fa21f3c3f48c7c8923162483f43a7823e20541ba83a718a2047c4088491118a20a4413874127ce257433c8a7d27062dca53ed2bf06ed257642d921b24e9231608f92d2901f073c00e457f9076182c3ae4491823e336a1d3cb8d023e37520b1c36f1029047e08f8cad023e32ac0b18415082e00743eb88c482c7058c08f882906ee32ac1ef88470bca17c477a85ff0afe1f243938d690e160cf410a8491158a2b4c1d38cc28923047c2bf8d69067a1c9c0c1882906ee17c42ff882725c632ac08f857f0e4e1f2438582b90e12124c6b4833d0306058c4149099104a0ddc1ef88470bca17c477a85ff104e332c6ab8e210832203c4ae83951f9612424aec3df21063f2c5bb480f95d63bfc07c8e1a8aff047c62d81631052426408f8825108e17942f88ef50bfe0cf44078b7315b22c3c5cf8b8d01f21ab470d4163823e20944148cab07be17942f885fb0bfe209c6d38721103a332c90d8a7d0afe058c4ae4a7d8e421f248ce8e8b047626f4371457f9a3615fa08fc82906ee17942f885ff104e047c5b58b59159e39245828d0f15d60d040b68a7c9a271aac2388c9d993a4962687c5e5023e20a472485f116b2209c5b585fb168e211c77a91731a262dbc31693ad1c12343a724c5e5023e2dbc2ff8acf0be22d644138b6b0bf62d1c414837719560f7c4238ef5081220945998b711c922af440e8b770c5a3a4c8624e4994be286454f8aeb26aa032c1ca8f7511f6240c6308921193648d41c385a10b461824307826304ce465208fc81d023d27f616b839506962562446c2d726e91d1e16b88f4823f32ac08f8415082e00744128409105217942f885fb0a860ddc4238ef51ab20d94835874712be22349014747a43e0ddc12582d710261c545b18b51171a1d1c57a488d904e24dc4af898f167a2ea41cd888d169a2d7c18f90ca911b211c5a88ef51eba480424e85c5034a2e3438c8b6321d63e64708866c823f20a41bb8cab07be211c2f285f11dea17ec2ff8827111a401445d890912be38fc40e915105ba38247288f0524f239249db811f13fa4f545418ad10cba18b48f886b508c64e9a8a8c8271c121cec728930725c540162f2882906ee211c2f88ef50bf617fc8a88b0316022b145859005104a2c32802c827160e292c5028a8b200a46e28a8c88d10520ddc65583df0be217fc8a88b5f15aa38247288af116720e547e55151911a20a41bb8cab07be211c2f285f11dea17ec2ff882505ba24ac359915115ae259c4888e51023f1f6c08f90459c122b92446c5e510520ddc42385f11dea17ec2ff888d16962e245848ad3093a0b746ae94cf12bd22362f2882906ee211c2f88ef50bf617fc41394ab0306)) (q (ReplayFast.packedGroup 6 0x56c2a1889317b62f1c694c86314a508ce33c837b082a105c119917106624692512ca251a521cac48c837b07be48740aa806519620e8416b87f714124aac9fa801d2a1a06e41ec82fd017a51b405d4d298ace2464512837b07be4c2c1318267243a209c032848507420b5c6948df99336246453b8a3117062c445cc8ea902b6057473d907b0eea0462694ca2506f619e44318109248e103497482d329b928962b38749104e0194242891919620e8416b8d29136624ac35c86bb1bf2092c5cc8a2516dd37e62b3806505ae34a449586ad0e5646743fb906d04723b0c5c78d7b90c62cda694c8471dea32c41d082d7134234a26a9cb6f0b122df2694c8471dea019448c8cb1074220cc16b82e906fa0f5c1ec8c1305fa07cc05e8d2910b60f7c985921d04c205546a985b50b7235ec3fd829b0af61a749674d7b85920b3c20c81af297a4b3a6a9d1031a830b3c14d4d29908e3bd41968d290b6a1a3486b91029a530b247a64d2790c62dd24d0ca29065a4a1434686910d2a16d44d091849453216c89f94dd0aea0b4421a91030d4928965858a2514d60d0c60982fd03e61b8438a8735169a20344df863d1452196c42d83df243a2df4330865d28fd28a62e08f1b2a12170a2b3c0650ace20944b7cba110c62cea2b3c82700ca121448c8cb118c60e8416b8567104a1bec5bf8a6f14522e2c4b7883b182618c431981f9112a205c1258d0f8e5631d6a86904a8acf019465883a10ace07cc4c6882512df2e844b7834f03ae2b5a4b7cba106860d3c5868ad70812253a2b3c96f081a102c00e832d29ba15d43e782d1086a1fd435286a722061cd43728df924a211642b3496f906631d492392bb10b61f3c4b787eb8dca1b840e794bd104e1fac3f491dd0d4a1a9c2d494be98eb3b0c33c832d0fa24a14165857d0d1a1a4434a84470fee0cf438a86e5104e0194230882517422dfc5b88b95169e1624800880c982f1cdc8364bdb80ca28c453b848512324c2c90e826502b22f6a557cb750e8a2e624fdc35f0812491c42d87cf1aa527d639b82d306ba097a3b7c9191d521d4c3b748178c1a26a40ee92968edf39ec1c64065823e01923a2c58913651806141917f1f01019630088170ede019416b85f1172620443a087450e5e26c45ce8bdf150118060328601023e229e6ea8baa8c03205c3b780651792047c5c38b6923ae18b46a0859f15be18049c748178ede4afc3b78065104e2e4c93b8cb119da0e8416b8b9d013e1aac2f885b12666205a3b7c8a7104e01943b78cb107420b5c2f88b690bfe39449e949a5a7ee4c62453c0650ede047c5e48b870be217942ff8b690c5a4dc23b7c8110ede1ccc687476f86ea399a032c76f1f3a01923b7d1fd00ca217c3b788a722522cda453c0652926217c3b78b3919620e8416b86ab125617c4174874124d641ac64c930716660bf42c480bd114e2cd23b7cf7900c91b1641586fa80cb1b140328ccb013d1b16032885f1662027c65883a105ae2cf46b48f61067a34a4564406590be318c1d0883300ca47bca158b35166220ec6878aaf10be283452986c480cb0dd44d289fb0742369c0328d6918c60e845b189f5145a29cc316876e80cb2d740328b8c93f732c44fd8e251af527ee1d082d724560bf419e8c5a934b217c65889a513f62d6c5bd8b35182e2b447498d59160d305e75a8d7a93f7269442f8cb105ae27ec5988b5d16be2d8c3998f19160635ec6238acd1c160d044d98c1316c207cc26e49fb90be32c45e4862d155e343c9e88e931a862c3c4fd8b72955f0e842c1862d155e2cdc032ccb105d2305c0328b08982f2a549358ad2955f318c1d0883b0eda2f243998a3d9a4e1b7a4d2cc63074220cc4d28a2516be29ac5be831f24221dbe41d86c58ede1de43bd8485123232c41d082d71ce23eec35786c51cf609ac78490da934b217c16b86ab1256382c8f789f5134a2e024face0b0b062d8c4d2c5e520d1205e40b85b513430cf471347d396c63dd49e84485890a2adc36187d310be2a4a3e9c485156e1df672e8ab28d87047c55f448599620e8416b8485017a0bf41a68a9310ba2afc4d18ab2890b013c025807300ea0134038848527be1b0c54d8c6307420b5c3be876d107621743148abf25363fa454f858912561ab44128aae8efb0e84631877d1546013c025807300ea0134038848527be1b0c54d82d70fa624ac2c48a9f1fd218a441d8fe710ba209455f47d38d561ab45558aaf10ba218c55f8a9315661f4c4a3c72b20d91df63029374890b4dd4559848510c62a4a242c77d0b122a7c3618a9b0bb632c41d082d7128e268405e8fe90b6e440c24282d110ba2afc634867929ba491c2e8909329ce30624d0c5db05fa37fc1a18a831c362a2a4a3c5db0f32057c88181d510ba1a8c33c8abe8efb1b0c54d807500e601c4027804b009a32c463183a105ae24ac3be883b10ba218c3148abf15262acc4d18c1305fa07cc05e84531fd2251c3c1815f27c207543598aab0e3e1f2438486e308b212ec8b193f70d49251e3708ec30e2a203463a90ea8efb1db416b892b0d7e28f403a807300e2013c4fa804b009a246465883a110c621745498abf1566268c60981f303c23b0c7198ea713661df44d088ed128e21aa4d1c343069e2a2c541872785a61024a6646c398c60e8416b938310761c9c55b885d2536160c3618aa7134a) (ReplayFast.packedGroup 6 0x4874131860d0c7134e616994d1088e28940e794f7003a2f7e02493d6922733b438a92030e562e0c5cc86ab12561b442c4846116ea176c2db48ad80ca1d148ec84eb05a60c5416b83a11962263418080bd150229dc20f8023067a24646768123190e075c9a0835307be53444898915243a34a44568171014a1c543a180d12022303c5a94a81a3b20cf4174834f10ba3cec56f82d31d66321c0eb934129a234a490187370e562f7c5c98a81173934a62ba8e590ffa396c02e90649a4f0d0c57f8ae32551321e16994cc902f264438044eb8e8a0194275474580ca20cc054910b015201945d3824b81524604054883305d20df4125833d06860d3c5878ad90812075ca668d390886477c166914507ba0cb400e93fb0c1f0654925424b904e02a41d08c63170228b4242899b123232c416b8c1305fa092c41d86310c661d1444a81f904f62e341c3838d07be183430789b30ec22e5c3d6876fa8224fea3a2c0a9104e2e043168b630c5228b453980bd05ae3aa448c881712561aec3568871171a02fc2298ad903ae17cc73093b10a6a16ea125c0a9074228b45398827170232c460982d705fa02f40f98749090a20cc3b68775243e092c49585890b062dcc5b186790bb6114c2e883a70926075c56c86e11aa21c54a43880d1352271c0ed872527f10c7e7a2892a84971aec3bb876e8153209c0328c63074202a43b6883b0c52092c18f87451cce162418c8d271e350c6618c85db0fca48923f5cd2914ed1d1618f824b18c60e84054876d107618a4413806510660b5c174837d0e8a19e419687d108160b2c71287fd144a0cf43f58b830b122dd2512c44123d6512a3f5c71510021db46588ced05fa02f42dc84610dae1b345b6836116f51d1618f824b18c60e84054876d107618a44138065123232c416b837d248e159c42d83df081a102490e860d0fd62e0a2b3d2470acd0c7e1258c63074202a43b6883b0c52209c423806510663bd473c867910c650ac923831f0acf1f3c4079064863f209c4198c63074202a43b6883b00ca39e4431942b108e092c77a86790c522464658837b104a0f7c512913f243a15d430686a5160e2d6c0eb8a952399092e16b80a90ace24ac4318c6307421db441d824b0c52209c4198c87285639cc18f8745104a45443568e270e3e057c6a9885b215e15d49bb4e738d661aac8a887831c4f2d743168b7a990f0b5c05485671256218c1be806518c60e843b6883b049618a46588c871c4e39cc923885b081a10243f54e7390660ba4196840b1c4a0b2c3fe8e73088a52348f5806f141616e436b94ce9ce733fc0ea815f24013896196840b0a721fc434886951c49389e59c86b30d5625bc3c18b369c4b52340378a0b0b69321e6438d539bc60cb2643c37d05ae02a463183a10eda20ec125856710c61d143148cb110b620945128109248e1faa512c91907be48740ba882700ca10247338a0d12de18c471247eb803a15d434f85f30d4a3e9c20c92a9215e10d417e815f0ffa02f42dc8f4f0a7a42923a2c0872a1a4fec20b81088acf0b5c0328c6307421db441d824b0c52209c242891914ee28c45c18e790c6218cc18c87450ace021c9fd83df104a4c2c90e8ba104ce098c0ae8ea917a91d165cc8aaf174224ac3c186ab171d159e4138065170624644da808b0a864fec41283df17424c2c1318bda863319e41bd85db18d23e9c91285d10b6206e42ba87ef26ee3062125c6290f861f243e787d10fca0cb400e86a50392057c12540a9904e019416b82e90ace1d143e480a917322abc4d9882717061f3c3e8801d065a1f242c18b6518d2176c0d6810d0d4e15f4a8540a98e8a1f3c3e8801d0f92159c413806505ae218c0548a7d081a2ce473989b318d23c6a054c8630e8a1f3c3e8801d0f92159c3a4882705ae0c6405487eb1ce604244d0c5db1d5d1fae3e8832d0f9e007448b81cf190e1faa48bc5e7211d1fae3e8832d0f9e1f243d68827133632c463183a110660ba4a8591cd069e37fc609922b019607cc18b86fb2452182c41d43198e8a1f3c3e8801d0f92159c3a48cb1074220cc16b89b3049645bc0e7831703e6263419e8916862f1f4419687cf0fd60072054c8630e8a1f242b3882700ca3c6c6a987cf0fa200740e7832d0332209c42384851962318c1d082d7062e30f41a18fa101510c5e3e8832d0f5a209c4fd831729ee0c6218bc7490b120c5a18cc31916d502a677a87ad0e920d0c17e80bd015226842f98fb9144a162418ccb4915a21c6c18c4a2594be286477a88010be63ee45678b470e3647944e38bed0dee38649dd8fdc862f1f3c3e8801d039e211c77a8801065a1eb46588c63074227ec567834f1bfe304c05e81f313423ee45a3871b23ca271c5f686f9042a0c5a4d0c6a70b6a1fa431486e10df620ea3a2c567104e211c0328cb107420b5c5128e270e8a4fec1bd8eb5155e3c244d98ef513423c6e733858916653c264198c2122dd2abe5578b829d6b107c4318aaf1ccd1d164138065090a24645e482d707be102420a841710ae4c2c90e801d04ca099c13185430aea399c0ad815d0e8a4f14a3485db0bc639cc4318a7714622d4c5ed8b651d3e0262739cb3923de26ca3a2c8331d522f2c431916f0e8a2cca5e5ca7714622f2a733cb8310c62cd2713d06314493896242891907be102420a84172616487400e826504c6))) (q (q (ReplayFast.packedGroup 6 0x5220b0c5db02c253dc02e8ec882c30b4c0248fe90c52193c02e883b20da1eb40b08a1b172505865d786bf281a392437d415785a62ebc901863f029204ec5bc866f0bb61a8a0a4c5ef1d9104ee56f80f914fe00940f98b570092096410a8623121e244446b89cb092a2034435871d265d02c63a280611756019448c8cb107420b5c8ec82d301620bf46a8817115be3d4c1c440b18e8a01845d5806523b20b4c5d7891905d20cf41a78f3b15be321c1ef94d1243a244c0ac9203170d01863a2806523b2034401281f300ca121448c8c6317920e8441982d705d20df4030885d174e075c1698373129e4d041ef91eb261648740ee827b027605d45c781fd0e6e236c470891304ae3ec467581bd02ae22649a78149016205745c1816116ca18d42d241618c7e3dda0a4c1d7129e0b4c1b9873704ae244c6758199118629dc435814902c1055e53b816f02ae05640af886b17061b9c22584890c7e093a0bac91900ca2e9c0eb894f07be487463183a110661afc27583b302ea056441d8b831056504a275c91907be487403282d7016205744958b830d5a3c2a1d9c13b01a224640328ba703ae253c1ef930b04f6077490e874514ee12146318bc907420b5c1be83b309d606640de826b107618a43518f770c02525c5b2426b8ef209aa300c5f30bce4bc2275c1d7129e0ae41b982d314ee33ac20e89131b120cc4901824910d205446de892b0be6382a09dc0d1123201945d381d7129e0f7c985827b03ba48743a281f3004a12141d082d706fa02f40b880a502762e3c1d982b909d60cc4a5444eb971e29dc5e48fcf22ba17cc2f38b6528be2dd46a685810c6a400c49543b380ca0dcc06881f3174e0b4c53b848518c633b41d082d71f22095c3968b530e2a480c5cc8b8310d2056c1d98d7f04d620ea09dc0a502e202f40eb894f06e60b4c39b813b122633ac12b40618e8a019441980610b9505267538ea917323b145d0406180ca217456d814900c220cc174837d0c022c441a084ea8c030d7469c44eb90ba019456d8cb107420b5c17e80cb1f5a38e453b814900c2034401284851232318c5888e0107e64c2c0ee827b09d620ec30088950c72237c438860d03fa1abc495460198c60e8416b848500ca0344030814910ba32c456d8e391f5a0bf40658b6512322c4470083f32616077413d84eb107618a405e82d303e60ba41be851b0c62180446388f102c2066403b9489028200747c2890b13c6214427287ad1732381c115941e8c0329dc01288df10e207f422586bf220913ae1698a7703e61db483694f7009209647b5819904d61de43708b8e84d7009443c88950c022324438892b0b1e05820a4c85d0e2a03440128065090a24646318ced07420b5c53b920317061cdc3a1872b171e2d4c5cc81f903ee3a9c355892b1afe26a473d88f1112a09ac3198d7c80c3019463183a10a86018442e8149107613ac9018b8289d7019453b80d1004a121448c83a105ae18cc31883b307124a5c13d8e808767019453b80d105ae18340ae87370e562e3c5cc81f9262d05262ba806110ba019453b8543011220d40a48b8309d605641d987790e6e2e3a275c0d1004a1214494891907420b5c1c49297109a0fdc1fa81dd19ce186a1d9c0d105061db40328a77004a12147408bdb17421f1c18fc2d30ff5052693186c480c321742ba80d103e601946588c63074220cc16b82e906fa2b6c0a48b6501963a4c17e8b11067a0b4c12f82570ffe0124116876d144a20ec1988e7901d201820a4c0650aea022406884851232318c1d082d702922c4470083f302aa4c2c0ee827b21ca0b4c67b87ff0ffa1db43e28e3d10762e8431486271bf105260f9857505a60d7412f8e5b04ae1ff4024822d0f8a46b49928aaf174103463a2806519620e8441982d705d20df44c68301067a02f427591d9150203440a48adb0682032c5888b6505a61cdc69c8e591cb615d43cc815f220642ba0a4c74500ca47640eb80d105ae0e84658898d060202f42758a8114ee008c19e84851232318c1698737129e244c1ef930b243a05c4052813b003a33ac15e8975285e1fdc5d0876d04c6099c41d814922c22d920a4c0230c6a166418f88948277075c4a78a7718c62f240cc81bd03724cb48ae8b530be6179c5b28b750b0224ac04c81e9027621c423194c51a9a2e844158e788277231c44a816104fe18b441d40d18e8a019416b83a11962263418080bd09d62a045d78a7723b2008c19e848512322f2467682e906fa2e3c4568b111c020d040b880a515b60b4c0eb8447246603440cc81bd03724cb48ae85f30bce2d94a2f8b750b0235344958fbb0c5a1abc73540d195b6075c169844726822e3c05e801d19d60af47c880d10d5a1aac6a98ba1173245744b4872b29c61cb42f384bb00364fa2068cadb1f222d4c5c780bd004604ec2ca85f301a222bc0a487150d9e35fc1d9414984ae1fdc9f4805d0036052209dcb53171e2d94a2f8c0f0da61c5409d4d53971e1ab43558ba1173225a439594e30e5a4ffc14c8121042522b616b80650e8a0e84658898d060202f42758a81115a2e3a489c1d71a524d02456c74500ca0b5c1d08cb1131a0c0405e84eb150220cc8ec8023067a121448c8c6319da0ba41be82d3115a2b6c06580c716ca244c69c85751cb21ff43b68a250f8a348441d86d307be2e84495934f2616) (ReplayFast.packedGroup 6 0x29b4110496b80e201cc02680750096013c1bc835d12d638cc5fc8abb10f224fc1d48a870766024404983350666446c07780eb022e08a46c88a83003a04c42598ce10ba227242f191e5152d2fe60388073009a01d4025804f06f20d744b58e3307522a1c1d98821103e2a8c41193e1151e1acc16b8bf91536160c49589c1101a316e1bc871b15662a5c3ca94f697f30de40388073009a01d4025804f06ba25ac71983a9150e0ecc04880931eb2176c1388a971c3602f4541813319c64792244cc8715650de6026804f00e201cc03a804b27be0ecc1bc880d278e1c745558ab3152e08b46ba912d29a10de6026804f00e201cc03a804b27be316c55f83a9150e0ecc04880931382271c4df89c9186e18f4670837907fa2a3c02c8abb17f22aac8c680ef02622a0c0878a9f209a12225fcc3a9150e0ff4547805915760d74374871715660b4c5fc879b1456288c72f4bf9a9a215d4169840729ee1fec9728a9721d62fe45ea85d10bb62a6a1bcc9c919c20de41d98ab306ba02440498c8718ca2a0c51181310af61e6c077908b1ec5316e1ae83a9150e0ecc03a807300e2013c025804d081220a4701881d151e38cc55d805917b727049e34bd58766024404b84710e3a505440643a995660ea42754aaf8e3a2032546c22d233912264108aa287670cf42448a8b06860d241a38a8715062a4c0eb8ab305a62b8c09d915507962aec1d98a818af64614206832d003a1a9429f92fc89131224541834f06a22a1c5498ab3075345b44fa83a8944b1cdc65949f585a6231c1e5820b1b02268e5e981d514561ce24a9c40923a64fea244c33d09122a1c1a68a9303ae2acc1698ae32682268ca688abf0aea217455d8a230f36406488886a48913122454981d7156612245498cf522da0f2c1d448f181c62a3410591609193196c99648c787964852456c81d1575229e23c85b090f310241d948699566218442e8a9315761d16326879523151b163628aba8d87217c36146c583062aca275ca930913218c55d8861103a2afa242c0f9026110e63c18f330f8220ac3b5853121ee3af21d9c85d157d0ea655f837990ba2aea135c091012e093e61784d283eb2ec4312943283c3073c34d81618f8e1fea09dc369268103461b38cd4816301bc8818cce80cb39f40328e0f00ca356458a873b14662b7c05888110bca2de407c92b317622da45ab833d06de0dd457d8b4305aa0ea46b0406581622da49c780650e5e034419e836f06f220441ba836515f62b7c2f28b43162a0b545bc8fd507524312068cc5b00cb01945bc85e5114d0196058809f23ae2e1c5c98b9d0d562d5c38c938f16d212745d5818324d61d046f38bb115be012457d862d00ca2ef44a9895103e63044a13825a8163375c5d5406586f20d9456f9079162901860af8799259501663a2806523b21d140308bab05a602c40328baf01a2121448c82d705d2016419e834f1e762b7c64394d107be244c985921d2406077413d8b8702ba093a02cc74500c22eac06881f319620e8416b82fd017a04ec5c9826b15be032c5b480590b6a1cdc0abc64f143501663a2806102762e4c65883a105ae0bf41358adf01962da45d580d103e633b46318065175e10e402489f5162a1cdc1698259042a2d5c0ab80b1004a12144cd85db16f203e43118911139647945ce89391d862e943b6883b00b207d40f081dd12561d8c30691f280b303440f9874500c22eac09d8b930e6e0b4c1d08ced18c601945d78cb105ae0bf421c826b0092096456f8b57042a27d458a80cb16d2176c5bc80f90c4624444e591e5173a08ac50d81d502ae055437185a9017a065c694801d03323b0c3b6883b12722e9448788d7092a02940588a7f004a121448c816120f60164451860d240d09ae3a28061175604ec5c98737074233b463180d103e601945d78cb105ae0bf421c8b57017a0b4c0588025090a24645e481d706e62b8c489825707be33ac98581b903ba09ec0a681fd0be6179c4708b691dea026444c413b8e8a01841d08ced18c603440f98065175e2eac65882d705fa10e45ab8157014a0b4c058848503f207dc38e824f02762b7c1b98ae31226095c1ef94d1042a2c54615832282770b5c24280650e8a03440308bab016207dc65883a105fa055c05281f9049e33b463181f3175e10e45ab871d05a629fc0128123019601245b4880d04be09644df835d042a2f4458a8623064604ec07a83ef16f209ac2ed83b31076073c33d8ecc887302f416994f70e863f443b68fb110762b7c31480cb16d2114c2f78b930b764a642308e3d224a2e720abccb107420b5c17e80bd01621d140308bab00ca2ebc06884851232318c6768389252e0f7c13081dd054209ec5718adf1f5a032c5b48157039e093c21c94f71fa2114c2f7876d1c7a2e4c41d8b9d0c52449423085ba887307540e783df15c60b4c01281f316ae012412f825906ba10e458a83f102762de42ed83b3172642140af829a8767085453f871d101a271c4df8bed17a2188c07783b3173a089c11591790ba90ece7ee86ea849f29fc0128ced0e2a480c39b87430e562e1c5c9824f16ad055e65882fd15c62b7c0658b691f5a02f41698a7f004a318c6768447088a0d7458a8157170e05d45ab81610e2a1cdc3958b93049f2e744348ea71afe2f520b0c17505a62ebc0f9816102762de20bad4f700ba)) (q (ReplayFast.packedGroup 6 0x2f246a684610dce083c52388631a8601645298a43149e41b4169840308a61f3ca3e8f6a89bb094440e8a7e84a30ecc5318589006a00cc01b865f0b92258c5f68cd114de094453b82ab90ba1df2128c037006a0ecc53185890066197c2e4896317da334453782510e0213ac3be4251806e00d41d98a630b1200cc32f85c912c62fb46688a6f099e09ac2de86e90f5a29cc1558a670e32295c2fd857d24d6421c40d82510ff90aae144905309ba20b415544eb806e00d41d98a630b1200cc32f85c912ce244413588030d56299c42f8a7314a63c6452588bf064d133e1d98a630b1209ac3748035006200cc01b84eb14ee21a42e48963186e2fb437586fd0dfe299c35987ad14de0a2436f846114e61fd42b4857d099e295a434c65f023e01923bec81f14f513ae1d98a630b1200d4019803709d629fc32f885d0b9229ec4b186c5903e2fb46688a6e89d713ac361c81d14f513ae40487eb14e613ac5fc8a5689d729cc1d98a630b1209ac0188033006e210c78089630d661aac61b8a6f14ce2efc26843b39e4e0ecc53b8827089f217453f43b384d61ba4636809e84d700d401b8715076629dc2758a670d561bac4c7899519da235c2278a5b04d6298c999939089d70ecc53b873314e5113e2de8c0a87671ba4404924f14c609ae2c48715006a00cc01b8fe30d56299c39b8a72849f20346cd8f5c84431ca493740ab8e8641b2049c5810b2a03e41a28d4513e622ac4af896710de0b7c1709491179224a448889e30b3e33641948851006a208c04940a99702060c5c1409390c2107c4238bad2442494c41792d7170a2e6c30c87b90f5e14742278d828123097412f8227223d01d603a885f15922ccc5988b352856260a03acb05158a2c0c58380cb0cbe5412039c6e308b23002038c687237d013e31a8dde809b03e41938329100a069c4f64021809600847a580448097012c55b86c500962adc361877d1525012e03a807300e2013c025804d01264f7c048871d10f22a5a048cab309d60884547824f25362afc0558a8b05ba0134027807100e601d4025809327be024410a83b3104a20749f08abb0d5a2fe454b8bd506c22a6c54f8c690bb603bc79c83270c96242404280a9150d093e1108a8f012208540558a8b076630ac5ff42219052088455f4093956613ac1278a9b0e6e024405582d319661d141358abf012641b48dd87c9046e07b418b409384d62afc1278a9b0e6e0b4c6598091042a02ac54583b30f3201848818a8306322a7c04980f911722f443118329269a2a1a135c24f15361cdc1698cb310d1093e39b84eb05a632cc135885d15761e54127426b89d60b4c39b8091157e09ac555822b0f92543467387fc84d713ac55f8bf9152e207455d929b0b061cdc1698cb301560ecc03a807300e2013c025804d0e3620344e08bc9206a02f4412926710524c049f0409181222a6c135929b157e21e454b8bd5154e2acc4ae83b310522a3c45682d3103a227c55d8a8702da2a0c405c1d706e62b8c9a191851a52467a135c879152e024454d8bd5154e2acc4ae886110ba2a4c55d82d30f2a32cc127ca23294902464ae880b1566024455f886110d22a4c1698cb28123202c5598879152e024438d8aab012f1f248de4091901621e454b83b30122025c1358ccf049d09ae0558a9f0bb609ac79c864d1575202e5598879152e0134027807100e601d402593df0e3a02ac54583b310162aec42e8abf253620a454782dd15460d8454f85db04d52a8e355919d155509ae42e8abf10f22a5c1d986790ba2124c135480b90f22a5c026804f00e201cc03a804b27be1c744ae80ab15160ecc410864d10462a8c40f8a8f27c20b743568361153e176c13885b110162afc4308a9305a6331469c90fd1426122c66ac57b18fd33162ba8e5b0d3d257643c8a97009a013c038807300ea012c559873727be2f5454d8cd51c661aac404924f15461c540558a8b0766331455d886310ba2a4c55f82d310522a3c16e8361153e19e441285db12ba28a41bd8fe506321fbc8cc926121ba46aa662c879152e0134027807100e601d40258ab30e6e4f7c5ea8a9b19aa38cc3558809249e2a8c38a80ab1516207455f88611526193440f88231a724f8454785750f5e0b7447a8a9f0bb6331269cc2d300e201cc02680750096013c71993df0d562a5c545864d103e208c9f08a8f0f5e0b7447a8a9f0bb616c460c912303ae4d0c6718a2299ef50bca6d4ce78aea0072671c64b1f1d33563958ab2999f124c24e91931555316e2f9946690f32acc43c8abf17f222b6549886311592fe63a1857d1b960cb47e894f705a61f3c00e81cf23ba0174352445385a6114a4b5c04706e6075c7e79077037606e4a6d82cd28f921e6430885d15262aec5598489a9ee52d4242c79b1445114e1b98f90875303bc616422190ba08821bcc62d1a99024e0558a8b0766024404984848443208c55d40ab89d60de41d48a870766024404980ab15060884244880d1392338409980bd0196114c54d448980e201cc02680750096013c1bc80ab0442527c719873d06ba316c5598abb05a632cca7b8879289508864b58a9f06ba2a5c0248221155608b48ed8ab2815725ac54f837901562a5c1108aab0e4a143c244422187661c6c24e826a8157075c1ae85fd0e7a3f3c0238e4d0156042c88b806f0322064ca59801d0ae2) (ReplayFast.packedGroup 6 0x19e435140358afa437498995028063075ca6c402994e600a401885ef006e294c1288a6b05a600ce2be8fd11c7a073c0ba80b90d4d00a601b8a530062094453580350052020c5234029806629ec01b8a5304a229ac268802909a229cc01b8a5305a60944535872b04d629dc0198a7b049e012468f844e849f29cc1288a6b04d629dc52b84d1049e1c74533803714a600cc53d840f089f25944848059149e20a422744d194e600dc529825114d609ac53b83432312292a127c26b101a29da014c9c1137e01645e88a4f0052259201aca7304a229ac395803480e319dc8fa4035806629ec01b8a5304d629dc1288a6b209654342274033806600c432680351dae211201ac03300620944535803714a6288c6f28a72806729cc01b8a530062193401a8033108a288c1288cd514d500d601b8a5314ce09ac53b871d14e6122452b40338eda00dc52980310c9a208c5278071148e0b5c4108a63103e29bc533825114d600cc525835d006a270412784eb0a7a134414b8fb50f4d13ae2d8803089a300dc5298a67103e29bc4108a6300e2291c4118a4f05ae1db40198a4b06ba0944535822d0e5a1ab4230853d1f7e288c3d38589059a297c9a1911c849f00c41358a770be620341a78a42806b1ab40188ced1256287c2c484612642297a019c26b14ee00d40198343205d01c6018864d006e294c1288a6b01061ce201bc24f14fe107c13587ea806309ac53b807114fe13ac52d826b14ee00dc521807114fe0944535885d14e629ec39582d30912295c0248d1f14960d241558a670e3a30bc01842ab85a61caca58403780e229fc1358a7704a229ac42e886114e629ec52982d32686288c3cd8cd4806309ac53b8031006e0aaa207c72b045a418c2878a0f1c79093e135886114ed01c61288a6b00e21cac539407194b6093c52f840f148e09445358679179a295c1358a7700e2290c1a784d080e3179c03887d91ecd13464138a630b06094453580310066032c69e812f08e222e45338bd112ca00f420b8ca6899f1cc425885eb1b1d103e1278a5f04a229ac207871314e5103e52d840f104e298c2c1825114d609ac53b8031006e295c267859f12ae30dc26887150e3a299c539820f0f9201cca37440f904e17a4531424f904e298c52d826b14ee16f4605895f1792093c525840f06920d1c1a18a4314a6291c0828a57099e35342f4c62d0d85133e1288a6b08c211c46448a66881f16f4605896712221bfa127ca5b04d629dc4138a630b06103c12787150fd609445358409279e1f24539440f94b60944535840f2292294a207c33d04d629dc1288a6b06a20d345218a47081e45ec52b9147234e46a2207c5bd04d629dc6058963186e09445358031006e468453382ab8e3a3bf2135c26b14ae0234539426b84d60944535949314e509ae1358a4324d629ca135c26b067a09442078a6a84d709ac52f8a5b0556299c2678581006200cc065812f117218f47ae42ab84d6297c52d858104a229ac018803308e234f40658a4725ae29ca135c26b0556290c1288a6b006a00c40198cad0e5e25dc5238c9914964c1c4348a5a84d7094453585e904d632b47178a72881f35a453942ab84a2103c535426b84a229ac3908c4684a309ac1288a5f055617b4533871919e2295a2f6c25114be09ac15587151932296c01a80310066204c408833d0bda290c6ac8e091496291c434c2d51ced0aae1288a5f04d60aac35593dd14cd0aae43493350556299c4cb8911132a24ec135825114be00c401b8879197e36d452d8efd14ad21e619e836512c921a699a82ab14ce265449d825114be09ac0188037148e33c41b78a57197e3bf452d42ab84d60aac267ce09148d0aae4cb891104d60aac4b2833d1c1d0aae6ac826b94ee094452f8035006e09ac53f8a73099e290c434882514de1acc155887906e60b4c44f890d17da1c0437e87ad0e2a1c6c38b906d0ffa38b452b8a670f2a15cc89f944a913f292c37fc03500660c9c16e86fe90f30d7c2048ea08557094452f882514de1acc4138a630dd20aac5258343148e20a4082881d0766293c52b8a7b14ce1beca0d82dd180e4cd452d898f206233b423089608557043c15589fa90d329dc13587eb14fd133e53b826b14fe133c3f5c7eb0d85133e1358a7f14e6133c4138a6304a2297c01a8033104a29bc35986791052293c43483df081244fc525881d0aea0ca46618a7b1212160c02c8a5b0462291a434c25114be20a45278679248e209453786b3006a00dc3be837b103a00743d68a7b039e1c044c780591906291a3bec68525f5133e1a4834f06a2292c523916d14a50aae6e7868684d709ac5258035006e0aac4cb8911099d0aae66882ab14dd133e0198035218e293c42e882314f509ae267825114be09ac362c6772365133e1288a5f04d6179c75784cf003913ae4308a5289bb0d8c62244cf90c229cc52994d105965332135ca43099e291c01a803710ba21845398a7b14a6122452b826b23c9133e42e886114e629ec4fa8a5287670d9c60a8737041e0f2450d426b8d8a271a128c26b04a2047c53f426b8766298c2c48f5d099e29dc38b8a6714e6094453f84dd14f609ac3cb895f09d6291c02c86ff9052293a275c20f203a0d9c3f5426b89ba29ec267871714ce1c6c52b8a7304a229fc1d98a6304d613ac67d8a5a89d716f4605862d12be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1443688510cca2392492cbfb11521d743af82e311ef140c27e826306891bb64a888fb1d31109e43689f510a1096e2c18f048127024c0468ba8812b278449489e312aa18bc2d081710c35024e5d4926b1b7a2d9c08f84270152160c049892525f22d545c88bb1146a2b7402486ed15f2032c2d1895112ae256c6088be7110a25dc5cd8dd7275e1aac38c8d1305b20b6c0f981f905e20bb4595825b042a1bac37c8ba9092e1eec717886d152e2d0447b81c307da025212dc36504b644cc3a08cda8ddb379c5d444279b7a249475b409381261bb421389251b7a2d9c97c85e51c2e2e1475bc82b005d385e56e8b1316ee03e46de811f176241344af8bc9195a4a92049c6ed084e2c4c6de8b9b013e17945bb8eb701251bb62ff8427884e49ac5d44427924a36f45b392f916262b7496986ed15f2109c5d446ed9b7a2d9c06582d51bad024e6de8b67023e02a42c18b4116aa2b745d8892525f216f424e865f0dda024a6ebcdbd16ce24945c88b9b013e1aac05485831ef536f66eb8ba8988f146445f45f58bea385a4dcc561066e06f467549259b7a2ea47628eb7023e24941ef89b9257124967628f6115ba4b5c57c8b671d6e2d046238b77124a20bc1bb83951f96356458949259d8a3d8496b8c47023e2ec46ac89249d8b3adc08f8bb1188e3b646ac92b9175227dc89485ff013e01249618924826f04dc6364c4797521ccc6234eb79cba2ea275ac5831a493a86412921e896b12d48e3445b88b61b7a524c797149123be47788e49d3f0314066834491d721dc4754e9b81ce263c18d86ea9d074eec5254e81881a51f273ec9c1137e3a9c5e88a769ce73b2c0a7455381c2154a736cb2f10c22d5a2a9c3730aa536ae3d688b08adb12bc2b984f488f3011c1b1856d00de36ac23c8db5044a4c54a834db584b60a3c12e456d890215b427b480997062cd47338861170a20745c340d58e86035239fc7fb0aea15ec830801c8bf7217c03240a9901202a45c08e7316fa1cbc6da811f00ca2e145ad8e6d25ae49ac5768ad11cfa17942fd8b6b00921cfc7178b0712f62cd273ec11f00ca39f45c24e73823e01945c28b811ce62dac2f28e7da0d24a82739c11f00ca2e147398b49179e4a82739cdb516b6047c0328b851cda42a45bd4db59bae2e026d2d00b1b6a3692736c8091cda047c0328e73254139ee4358bc69cef20240544e73901239445c14e6d81522e124d6c87b135939ae4508c6b0435259e4028c110c7a259a730d219240910e638f8438997332e4243808482ef04bc098889d02ee425a72fcefb1b62315439487cb0b9d3926a5c8d009c671e6c4224e278e6a5202712c26504c62a7a707ceb1036137e687781af035a0cd26efc1ad087d36f68948ba89b6b47446024d9b8ac244226c8c089010e12f400d82369b0706f485845118a763dc42884d7d86da47026bac0810b6935a618485b89aa7099c52f4d478796036442286550109061607181849807121c6014d3d8ba6459c7c44d39844e41ba691c73719f70d5c88c45f9882a17e2528c5db14a133c6072936900dd33662ea8ccf81de3a42657d2a30dc9329e5048e3d21720072622c7351e2130be24385409817176c5bb4c038f2e1b9a5f5c20101a12f565d08af306862c320a5c14d048a052a1f5c337066a08541f54bcb89d622a25e3c7770eea22fa555cecb0ba527ce4df863d138e2fb44b3d1c90b891bbe43888a0860f0c24183825e87d70f7c555434590d622fa049c34501f20fac32f904d13e6257c4b3886f10be200c16f8ced179224444f1809319b20ca4428862b0c5e1bbc55f8abb177f2d440c18b54957f2e340c18b90957711c460786cd05062a1a55bc89d117d2ace5758aed00be2b9a555ccaf0139012e0258bca805300a40258c0288d300a40258468954f00a40258ff8954700a4025907a953f012c0149134815b00a402580ac872f012c1cb4a9b8052012c8154a55809600a452a4a978052012c7ee4a938052012c8e14a8f8052012c7fa4a8b809600a49034a8780964ac2541c0290096518a336c029009619b253fc04b290d29ee0258029284529de02591f094e7012ca264a6f80523fb24efc02913bd18ee025863a925f012c014892e8cd7012c014866a8a47012c014852294d7012c014934694cf012c014914094c7012c01491e894bf00a40258e7a94b700a480845198052012c28c4a57809644c2529c029009639b24d4c029135125f6014804b12f9293e014804b1eb5292e0258f02948f00a475b4a43809600a474149f58052012c7924965809600a47404639809618e2233c0290096119a43bc02910ed0026014800890db00a4436495d809600a474d490d8052012c74f4871805221c2435c02910d52396014804b178d2286014804b114122760258029113921ee014804b10f501e6014804b00f12266025889880b7012c02d489580962252449c04b112522fe0258d46917300a40258d22915b012c5f5489f932221bc2a68d3315a521e624e8d9e90d342245c88b67285a4be436847eb8fa20dea37fca2f0d491b0e19b937f066515462c485508a1f143c2d845eda20617bc47245e9a2063fa2287d513091513ae9578b2889a31d0c276444f86ce4462207d043255900d60eb85eb006a3b220e5c1cb021a0532135cecb029909462f585d0849f2ddc4ee8b6682eb2d9c42e8b68806f) (q (ReplayFast.packedGroup 6 0x209c61e85f300922c4c4318aff03e2298487382d309c2020c3fd4a6195122c445028b0d104e2c1c40689c104962b846b38d5901fe2982633c71b1ba107c65808a8916221c5438d8b0b0f9254341698de30e12319c0f84d678d5a03fc5844d5992560b944924d1b8d5a0d82674c6ab0dd63e647354ce588ca1b32544ca891cba2c3a544caff02c6047c5444cb58e921acc798946f173132b60af8f868c2f185c3b14c9394622bdc1d0883b13ae27444658c610b1e16441c4930b02b6099c551495d91962572644cf5516c931f641d91d9104e39e2633d4010039281e503889489c315d42bd934b22aa33d40d781d519d61382613c2d315a20d3c9158b5b0afa2d242ba857b1446309c8c586290d361114a688b0718fa0b5463389c098fb0d3c40691e50e3a2df41558b7a98cf2d245ad8bc919623b6c6988b7b03e60142613c76d0f0a1e545bf8b7b0e3a1ab4840880c982b178c60a40378bce075c01b4c1589621ca464990fd01d617525e7cb1115b62ca45b28b8315ee0d040b649f785961f9c9fd4433823e2e644138403081610342048bcf1646007458581d703aa10d43e7857505ba2b5497e87fd0692057c51d8715240210cc4fb9211178527de08f8b99104e2df418c89f688672f3c0ea840b081a00742ba843525fa28ac5cd811f0f9e1ff438a840916162e640eb8ad5069210cc2178403164646641858af117bb016449e4bcf88062c8c2048b0b05ba102c206801d0aea1f3c4138b7d065a0f7c08f8b990d4a1a9c2168bcf2206193c2f985db1f0e057c51d8ad516de48041a48490885b102c206801d085a017497e4bcf8816103400e87cf0aea0cb435287331736100c5918409023e2e644138cf505a64d0c57892a929292acea7b8ae30c0528ce20193fb0f9e00740e787ed0d4a440c32582d1204505de263817693ef0d845b7497785aa0a9240dc873182520661068812902b109407085b6902717bc8818f0e902311e4a1c801c81bf037c50d474189fa18ac30c473b86aa15ec2ba94d129391cce9e48bd28e5f49fc3d6872f063f1e6c2bd831e8e5f49fc390ca230bff0b4c9a145fb83ae19342f98ce321e2454c2da425b8e6e0b4c9f8906c811b096c04685f11baa2cf21b7c2151fc5096e08f85fa811b047c032802f271501d62d282f3107500be08f806510be023412d8b2f0bfe2cdc238807516761ab48fe86fb10661654017836f24d647bca158ae51dba255c4aa8be713ae1b4c41d82f1274d096e03a85ff0df6047c032808d0b2a096c017836f1c5e2bd45ee917312ee4e7212dc5ff00ea401c80a85e521f602342f280750bfe1bec12d83751ffd096e05490150bca48041ba8e2f10364f9c56c8b51171a1c5412d45ff823e01942ff85e513ee20541ba91fc8bff047c032885f1ca247f44fb85ff159220cc0468b2f1be61cbc96b8ae501961ccc409833d0b0216546ac8aff05aa03e43768d610c7a4af441787208e5f165404f8b39015250ac24e865f1b3e032c822428995e6032c56b407580ea3824144436590e22502144c0750e7601d41b282890b2a023441580a90c5a047c032881310221b7c370833d0bfe179423081f323aa25444ad863d10e620b41bb949518262aca390c11f00ca39446ac881886cb165403a882b023e019442f88330e42369c613833d0bfe0d94728882d1aad0d9608f806525ae42ea03ac11f00ca217c419859506de0d944bb872f1466332c40891fd15ca179475e8493105601d21b2c36f023e019442f808d0b2a027c05485830c5a1d041b2837515fe2b945978b37276a2ce23a0c36f023e019442f808d10662f3c7178741165e2cdc59c881b215217946f94bcf823e01940468bce86df047c032808d06de379c6568bcf902a2d445c68b970bca42a45b940a381460c9255ec1930d5126c60e6810b02a1231600e85750cee4bca443c0191d950236046811f00ca2f3c8fe47d392423e2a35ec4b9236a1762309c8331a35123657380cb15950d6e60a8c89090645520f4c0ed1425058e0f4811f091a319c1bb8c510126060c57a8b51103e058c5b188c503064f4441080a90b062e7c443806507ce2dcc32f88ab10a22c3c4f0835b157a1c543098b8d08e21ab438341638be2058a0f4cc6706ee12340498c51023e01940c189b10d7e208473b8b5127b24f441a58a2d072a0b5c1f38b630fa631f42c180cb11f6240c7d986f318c2326c91a83870b46056c0ae860903d2118c428886d00120a8c3ab88e50f721af24d8c48d18ce0ddc1ca82d7023e01941f3809318a2207c08f8183171a01944438821173e02a43568c7d13622dcc64ec5890cbe42d263ecb630fa6160c61d4c679046024a246c0931046024c92f848d0bca3392097c3251ace04ba246c093104202a40c1848d157f16245b9448d812631441bb925f193a123408f8821015231f40328abf1ca22bbc5698b6d16120d0496e80f919692afe0498c5124be327408f8821103e060c6338abf16e61c8438a80a900ca197c7f8448d99d2312480a8e51091a2db264ec821103e32748a18ce9189240541b583cb1c161c5435f848d168e3b7c0818b58993b3e740c1837716c631f40c18ad903062d4441080a90b061afc0c1881f08e2332c9008af50196327266dc75d0ebe140428184fd04ca099c1318cdb115225446de88930c5e43d26dec9f511ca199485a4cdb85ca) (ReplayFast.packedGroup 6 0xdfc5be446f87be1da4a688b070b662c7c2378a230af62e02237c13b15da0b540548b83143a14e45c0857d10ae2d242ca881f0e8a17ec6808b7f16f62b443b68a2b0d5a1c740b7880d138226fc6768e7117a2287c3ee8c2d17ca11bc232805b01e2164a29cc6510a72211242bc13b15da02a45c185ff184d16ce1ff85b284971534201840d08162c7c00e881d01522e0c09d8aed170a092c4e08769170237a43fe47698aea2e022a6c2d317010afe42e8b84846321745c3413b97020b4c2a68b7d01522e0c3b4885d170e2e04a868a57224e2d2442b83df22da2c1c4148b1f05ba29843e4882516fe204409d87fb0ffa29dc3b6871f138226fc5bd8ced17a21ab48448d3f064a07cc5ad82bf0462038c4e74a57970202a45c1876910ba2e1c2a68b7d0f92378c9fd454d970202a45c1876910ba2e1c2a687d10f9e44fc00e81cf190515365c080a917061da442e8b8722da2c1c408854d14ae299c48889cb05a629de0548b830ed2204409d880c94af2e040548b830ed221745c3854d081a298440882d302761fec3b68c2b170202a45c1876910ba2e1c8b68b0707662dec3558bf91692100c58f82dd227e150c205832d081a29841ef8811143a0c940778a7716d64bcc6348ad116b603d42388a571f7d29de53b849d0b1627ce4f9880c8a9b2e040548b830ed221745c3916d160e204442d93fb06f6196c1658b6b02762cd4568880d137e18f42a68bf916912cd61b481d72309299e1ef840314ea2c7a530c5750af600748aa924708160b2c9684a3385a60d9c22049a38ef2224a09dc71517021ff47168e0722aa04ec02484e086b70d9c1ad4769970a1da45c28b81079633d410589a2940b540c87449fb8aee3d224d2c0850c961cec7c7869f134a10bc49f87a18f4235d24d5c3090b69269604282d30882534427892e4926b075c2f98ce322aa4832408c413067a02a45c1885d1cce2e045c3916d160e0d2456881d715c60b4c67a87bf95024552209c41315d91e2e2fb874310211b8e2f98e1a8d03540c8d9441381522e0c1a78ad106862c1c1a68b3503ae02a45c1885d23be2e042098b868c2b0df46f744d98e7a43e2209c32d13f50f168db872300ca2ebc5b48afb21ce0f1426c8ef50825136658a82d50e463ca4258870f042a0aec34085d901de0c9c41089091be201645d8448392be2f246588d43086320e454a4413962a2b7c5bc80f915f6032c0328baf05aa439c3768bd10c7a10c21e2cafb236e2da456f80cb00ca2ebc58a82d521ce1c8c8eb83c50dda18f42098b7901f210c66af832688271c8c8db8b6905aa032c1e28f2909621c3c10a82bb064e03bc8f194c0878b2f44376414b844e080c154843104b1034e42a9411078a10343918709095646dc0698bbb041e149c8198e09103a4bdc88540d3a8220f140d781b90e461c2425591bd044e46dc67e89a5104e104c40e86150906149c26c814b01a619643504615a37a1c8ca0883c5037206bc8db8cfd0826011c371823b0bfa0542209c7090926207420693070826211c77a882707be047c7108d570c2a2be45bb8add1626420c7e5461590c62f3a2e0ce3d21d90aa6101872521790a8e03585db0f1507c6169844119ea41b40d78e3c824f17bc4138b07104a2c344238a891622281458085f30bb62b145828c3d161e049c3d681f117f6318431e93cd103a2c4c49a88a903ca1ecc15482a314662c2ca0488290ec62bf428184fd14ce18542e084930e561c220f2c63d1ae6304403c89ab0f7e1c6c24e81e50df928ce3d6829d0f660cb49fd8b0b1052379438f946f2132428c881806f01ca16e423f89bd22c642bc90d493596262c144138c3d1ae61eb450288030d5a1aec35c86b30eae2c24585871f10521c2457e84930b8a2a9c154838726163f0c7e38ae083cb22a40f28e6a83e3209c61e8b0500922b145808b0715122c444c089bf126a07c4585871b093a1acc8f287b30f622b8440e8b131ace203419e83b305a62c2484481f304aa08547f08fe30cc206060948522824f2c3c2ed8b050be62c044128b0d15122c4409389630c7a2fb40f88c671615049e58788270bb630f458285f3158a2c044128b0d160e2a245888a05279a367c6d38a61024e3044630892118ce2c2c3e4882915fa46e40ac8633074a187c30d85030a02196c42d83df0712299c17282e304ca1bba093c827187a2c145628b01160e2a2458889bf03e22c2c71f871b1086319c32d8995103a2c4c6b38633101a491c5198127024a2bf40ac83a50301369e4138c3d160a2c045838a89162213f46d381f116161acc633898f103a266c58987750eb9369e4138b0709fa28145fd892110522bf440e8b130c621dd430c861f0ec21d7432e815d04ce099435c86ee9b3f209c61e8b0516022c1c5448b111b3e30445fd8c6118ce2c2c3e4882915fa46e4131877707461d7c3b088030d5a0e3458486151d09367e4138c3d160a2c045448b1103e22c2c71f86b318ce196c4c7881d13362c4c6b38777248e28cc3af826315f929864138b070be62b145448b110bb62c145878c3d1602281402d894d14c226fc49a81f116161c6c24e8843188215ac2698129101907c64df8a8916221f2440e8b130e56359c83681f10106439c4064d6795122c446acc86315fd298640e8b0f15122c444128b0d1602176c5828c1118ce2c2c4148afd0f92))) (q (q (ReplayFast.packedGroup 6 0x20945d186b310522cac41380a9041210542fc87cf0aea04e464787370bb62e445b3886908e2160c0f985a303562be405e903e84130dec3be818f8fa200720c1c67906ba0b4c2048d2d248e1df44074163808e1d0c1b188270afa17f419689b10d4e1a7c27b818f0a761e2c32c4139962620945d186b310522cac41380a916822b741a8813906f6105420b85f90aea323c3fa85db0bc61db45b38b550b061c6c40689c1137e33b40d58d3f15f22e44107931c82732d0456e8351162620945d186b310522cac41380a9108e2ddc2c481370afa532c3fe87f5065a4fec167841729de2d9c09c888d15f104e61ab8209176e1bfa09bcb770b121acc5aa92ff0e3620344e389bf17da18f46338f99279a079208fc59f0b420324547409f805e28c45948ba102ba0564053409385ba3f62046c3cb00cb16bc7ed402f811a01948a1808d1ca2047c017809303062e34032808d023e00bc0498c49104202a42c183750e2a0f2c1b581030d5a060c7464065811a332c0468e5d00ca20ac032809f026e1e8c636411f9c260232032c5f10bca0234477806520d22d8a032c163023e01942f2808d06ea130c3f98377197e39bc64c8f9702720cf48878a892132192c288847f180a0fcc93e80ef064a242402c8af48be323bc04689cf15d217c487d49cf823e01940b188ef01520dd4261808d0fe60ddc02c895f139e162432f8a1d16be39bc7cb8e3e943b02a408f806511de273c3f9837702c601644af805f06e9273e0468f9d16b1248e4af8d3691df00bc0b1437586ea31445a2802f177d229e1f888ac8beb0fcc08a4375811a39741ba85f516a1220e41380a890af20ac054482f904202a2408c75f1c4a1d722efc15b0715023604681628273177c2da900b02723692404c05912111fce0b1808d005e3e74706426991de09a208ac81d0c29036e06d81148fcf20bc05447c383ee029a278c53f09e11da62c493890b8514c629885b88ca70b5c0ad88cb26d918e61bb8b288c2b01945d740a78a0613f41a240a3814e028a2c9c3650a09159e16d88708a475174765442b876a0d9c18643cda78e1c5c19e892324310ace3c187c121da10e4159882d03df07bc761432f8e0e270212dc57d0bc651a2125c89d2092148a118c8dd03f906ce6558fe88277229c6ba40a9827602a4404413b9702092c09d801103662e12008c7e50fce1e6c5158a230ca600420d9c24b02761f9c0548b8310ba2e1c3e887cf065a00742b3805d23b904ee09d94f7169104ee118825b170a18545bd859316fa1aac0548b830e3a092c3d6813b15da06cc422839307762c7c19782d715c62b448f289c1138e32c45f682fd033602f4915827116d50cbe118825b170a2dec2c98b7d036621141dd918b05a6092c15e8639065e0c7c2158a81037a10720d9c13b15da02a45c186290c9a0f345ad81b315a10cbe125823104b62e1430a8b7b02762bb40e7842f0f8e21141978b7e8c7308c412d8b850c2a2dec125813b15da53443e2856516fe0cbc422842f063d185609d8aed01522e0c1a1834f160e2b4464381d7079a5344888831e8b27092c09d8aed01522e0c71e859306860d3c5838ad1080e321a2c9c24b0f822dfc118825b170a2dec09d8aed065e156666a918a865f02a45c1871d143a18a43268bd316b609e4238880d138233b45e4859b1ad629aa18fce452315096e0548b8316f61c7418f4231849602a45c1825b0e362df43e482ab0461096e12d8b7f01522e0c09d8aed063e2e1440e8823170e2c7c1558b7d065e479456881d7101a0cf480c854da316104e1698a24865f1acc12587ad02762bb40548b83138e26fc5f68bd11ba248646c98c1b16d6124c24b832f06860d3c5838e9515a10cbe10a813b15da0b5c1258a1d08262b4429c8b070a9a345c15e94d1065e540c2ac85d10d32211421786a48a9b176419d82bd2a0514e6748814101e222b2209c5e71d2a17546678b06863f20440548b83101a02a45c1813b15da270402c8b1f10ba185212dc24b01522e0c40f87c3046308c45c2424b84962e04209825b063d12162be87350fe90c7e18f8b8502762bb40548b8316f6121429c89c100b221746f74485970202a45c1871d1fa22d22209c31f170a2e0409d8aed01522e0c209857d0af62d2489c8b1f00b2270429c871d090a2dea29cc811015220345c14485863e2e145c084130afa2d2412580a917061c6c5be885d0ede2e1a209c393063e2e144088b81049602a45c1813b15da104c3b6848516f6057c1dc8b1f00b2270442e880d170e1c544fb87fc890b2e0418f8b851022092c0548b8302762bb450e8ae305a63f4456887fd16921c54395880d16fa21744e086ab170e33b46318cb1110635fc4a98d3f107607e4583863905aa38e2209cb81063e2e1412580a917061fec16593fb04610c7e1258b8108de0c7c24284130d2a1fc42224485863e2e041258733108a28ac0ea8cc8863f2e0418f8a2288df11bc51186510af61e6c352843b0ff511be1bf841314561fc471544138af643348c587f321590dfe3998845215e28aa125c0a9170604ec576824b08260d0c1a78b85160e2b44a68837f17010f363298bd30ca20f3451f437f85a615d43fd82bf890a17fa125c0a91706092c5c382bf04962e1c2a683df01522e0c2378b810ff61ff4399878514561c545bf90af0cb620344df872b0de6) (ReplayFast.packedGroup 6 0x522a3ebd063243d1af62fc87d722be1af2622c40b15ca27cc40e8c5690331acc3d88c7a84ef1cdc167941d0fee09dc1068d4084ef0adc13b48139032204c3cc8c4488172bd420589ed8812359c3b7c35d05a630844078446881727cc2058af5158627b45fc8ae70e3a1c6c5778af10f921dba561cae321cd102e4f9840b21ce27b457a871521aa1f3c2ba82d30ff9102e205832d21aa075c57a85750d4a10b42ff49ed95ea2b844f98883104a2fe41698af315ce27b4575882921322b0c1ef90d510aa15d4a6e87fd0eda1cdc577880d1c3a26fc5748bd11ba631a2561c679110620945798bf915ce27cc500820906f645f40cc87ad15e21acc40689c1138e24ac5f685911c321bdc9dd8a9693db2fe45738ae113e6220c2c4880d137e18f46ba8ae3158627b407c865b108645f45784d759106209416989f30806435484c87cf0aea0d843fe87371dfd0b1e20582c7067a407c8734d678812022c3e793fa9abf1f3c6ec46878d0e045c91e4bbf944a298431c8b7d0b12330a0a6c373089206440a645c199d617025dac6b3216926e60878bc113723aaa5d9c2d727012cf6394940694e7178ca8190e90039195e55482b918f111a65728b83069e2b242348baf166511a65c18ae5069e2b2459e833d08d22cbc2fe8bb302c62b42234cb83179e2ce4572834f15922cf42348bb50e3629cc32b8883104a20744148b3b16822c5c35982d700b223d407388b7131e1ec4545c1a50009195e572834f15922cf45c18bcf167211a438d8b430cae38dc4b18ad116862fb45df4a738b1229464418657905e2b42002c6fd1f3239ac0028a7288d3124c74a84370cae2cca02ac05508d121a63a4886892cf0d549ad448f8bc6123a0f8c72b03e120c640189668d134f1452841c38b064c120d4c1c3035112d63eb84b48c0b181434446598c0a20c228bc6050cb1144e302851682d3181428940a982d202a20b3c1670151191e32380a882cb0594054450d8a1a02a233ac675015119c633880a88cdf19bc05446458c8a02a2321c6430151190632080a88c7f18fc054450b8a1602a2234c52908d125ae16b8a8a881f1c6420748698d7e21a20f8c36703e117de2fb896a862f207418b4d27a54e08ea04ac583012926961b389a488f317dc23c41a98cc206a2127c24f14ad2a9e03590ca8bc31afc708400b8bc2002a547c299272515e622c8578950f4bb452b40b18bde02c24ddc73728ad1d062c187408047008c74f4979869a349a000c001154d03561ac80d489df1cc42774027804e2a3a012c025150d1a16a8189ba84a31a1412840d392f2034a2a9c5f70aa515b6394856c9aaf1cc47b94d438e62516a2eec5dd225534861aa931e99fb1f2c9a24cd580ba4ee226ec4dd299125e6398897899970d9ca574cbf8e8650e2388cc150e2132d6a42823a993319547a04c939cda28fa48bc67b122d1a0e261868299133a2c30a4c879456466249cc825127131f68b788ee98db36144774c599c2a18e2628d36314cd312693d888c98874c4450e4c3d9e761852613d2c90c2930168a58a668a4f11642934109821229da0ffc1af03fd0be617c8a3097ab11ec7d54bcf867a2e0c572834f15922f3c0858cba979f2e0c59e8bcb9c7a418a5dfcd931ce9189e31380a897671d0ca1c8047136215f472b801d0ac615843fa8ea328321a7c3c28a2e975f46cca818229174d058e3a1943902c52eb657c8a57069a2d0226fc5d90aaa137c25e4ba7821e0d8c19b402f805e31f25d0c02f1e292ace0178ab2973300bc6494b8f805e32d25c3c02f19112e160178bd4970700bca184b81805e2f2a275c02f09d5012e017804a8c0300bc300496f805e25ba5bfc02f23fd2df60178f3096f700bca444b75805e3e6a05ac02f01692dae017912096cb00bc62c4939805e24e25adc02f28c12d4e0179434969300bca2f4b3f805e504a59ac02f1da12ca6017936a963f00bc9754b11805e4a1a583c02f22152bde0178c4287b300bc1ec45cb805e172a576c02f24852b6e0178d8895a300bc8804a89805e3482518c02f146129de0178b3e94cf00bc5d04a61805e2c4252bc02f175928fe0178b52944b00bc5ba4603805e180a50ec02f16c927ce0178af6939f00bc56d48ef805e2e62446c02f171d20ae0178bb2904f1184892482184b20dcc02447f390be18523d1c82d0c710fa645683e9065114960408d750a4a16da128c4ad04a11e2e23583a315251bfe3a194368be31d0c02385fd20e5103e355858906c2127420745e582b222fa2d7c8ed10d63e148274511893a27ca207c92b1d350dde017914d1622523c59f4375805e2c445ba9443165109160178b7516a609145b241c5805e2dd45a98af7038a2e3a122d09b171d08ee0178ba682730b6c0534137805e209c0548847175a0c5456e8b4106a22a344128b9b174604dc3a1857d047604e4a6587cf003908ee5468b9b010e105c9fd87ad0e8608ec017808702c62b745d68bf916820d442be874310522cac33f88270d4e1a942f185ef0c524b8c1228b7716ce444c1ba8af9258e4b840c98201081d0dd616b839512b1091620b8827066a0cec0df823f03124eac32c423b805e2eb40d681c91e260cd411d823f048a286ca068b9086d72c4c4128ba316aa1c6c40689c1138e26fc6768bc917da0dac20b837b20b61eb410a921886d72d5438d8b130306)) (q (ReplayFast.packedGroup 6 0x7f45c189f30c7229dc05c8a1d14ce014459f8a5715a2220c2c1805912121ddc35f839514c20f845188dfb042a025c47786b3042e06ac5d988fb019a1d1455c4051905e18e453b81fd13e60e545c18a6107c213ac05c8a1d14ce28c43b68583139a23bc3598b871702194c5d988cb1986263c47d80cd1236086410b8ab5070e07cc141874f00a21dc43638023117e1bdc24f889c80a3014444649cd817228742c1863914ee07f44f98395170629841f084eb14ce28c4374881d0c2a273473881ab1196330c4f088fb12362ad41c3828321c61dc41c449cd8c7229dc0fe89f3072a29841f084eb14ce2df43a98c8b070e07cca3c891a83fb298431c8a7707c213ac05c8a1d14ce28c43b681fd167e22345be823b103a20bc3b887730c2a160c46588a91236278c4a88389072621143148bd311c32874167820b21b20c445a48db687130e241c3815b02b21d3c13288bf10a2198c44e41fd8eda07f246fc66f0ba5226635d886a817302e43b68de903fb014c11d40b994ce1db45308de9017208ec36d8a570eea1ddc53b86bf146227cc5888b8305aa217c30a8883105218e41eb83e100b2242446f8ab903e63b0c4778ded042e1cdc13b81fd180601bc470816f1131237e31c8a3111f631841c4838702b21d4c1338a7f13522e023a2c1fd11be29fa36dca77103a193468088230c2a20bc31c8de70b623d7c2438273832226ea05cc23b1bd209cc05c831780d601b484240b984e637a405c89cd137509ce3b68de90172376c61f8a3f14c2299c2ed85f3144a273c139869508260c5a34ac8ef093a35744af83b3226e27ca2d4c6b3093a039a18bc8050b12220c31f85b9017a0c5c67889f2862f0d0418b88fb12062f446708be5001a0f7c0e08cc8862f0bfc0f98ec31bdd09ce2f989cf0bb628941398589110620bc30a8a57082644e48aa863913e60fcc02c8ffc84e7104c2f989cf0bb628943a2913922aa295c31c89f300b20d04484895f25ba357430a849d18ea23ba05ccde9187e28fc5308a310eda121c3a28a570172176c2f98a25139e03e413983932272455431c84eb13e601641a0890912be4b745f28d09092a18541f8888318ea162405988ef114622b2139ca610be6273c2ed8a2501f216b42438a3f14ce09cc761924911de27cc359849d05aa039c2c488831bdd09ce2f989cf0bb628942d48a610db60b4c07c8e590fee1ffc68286910d3a11142248b290b660af419e86150c72007496e81b5121e36a431340b99bd2121c61f876d04e602e430a869529ba477418b801d0db61f443fb469585a20b2c881806f065a07543514317a9ba4774594801d062e111442d8695250902e605c884719ee37be2ff873705a6305c02494f90576096267bc847090e1b6c1698c17137653e415e8e2a8173121c38f80b910ff193c4dd40b9a096073c35182d3017109ce5338de9090e1d1452b87750eee30fc5308a310eda0e4c89c863909d621fc13988010d721aec3a9875114be0e3448f88d9106a187a43fc4870e8a295c8aa89f3227218e402c89e114ce220c31f86150b6a415c76188ef09ca196c34f8f770aea3cac682862684e729843b682730c2a21fc19687d1182d21fe243874514ae31d4477915513e644e431c805912be28fc67b89cf1bde1744512858910fd31d638f8c749bdf30643e78a2899ef3ebca6d8575052a2ca418b885a84e7121c3a28a5722aa27cc89c863900b22424275839314c228c4139865b0cbe289479189f314c2431c7488215067a0d0439b82d319ee273a139c3f30eea1ddc6a0883504e537a661f8a610eda2cfc5be823b103a193468088230c2a20bc31c84eb07e601ec2fd918b0796273c2bd89f30682124451285db1dd216c434f85612a064a2460c407b904618e4417881d0c2a34043268a6114ee379c03d85b09bcf176c2f98a250aa2273a03dc8230c9a16d405e807b01c633665538dc880f718e41c98a6113e62e0c6fb807b1766122c47d858908b22f4466c8a24987f1db42f78c3f167e08ec3268d010afa16d40c88ef9016130fe409823a904311849d347f985a62084396470f8e4a1c3c25b8c3f27fe044c024820304b11f3610a91928a4f1c943e6822b05921c343fc85270dbd375e39b8ddc854321ec025894524e109a615082689bab11fc36f4dd38e6e1b7a6e8ca250e2a4e1a6dec725272d369e3f386389b4b208c52b4d9f87ce29c26c4c2d71b09148e75585d3204a148a6c2c8290c7135a616b8a708a5f016c2974a5d890e35a452e47d38fa625426bac26504ce012a6b3c583105d225e356826703ee085c44b42738f6a1d3c42a82731aa70e341c3815912c9350642890b513c2163c48c83891aa60e1a63dc4eb216d2ab616992e480f727cc5308b8300f52aa64d4889494e3208c31c43d993e6418c1ec45df870e0e3c1cb85de90ab1ed43db874d0c3a056c0ac8ab68bbf056c47245198e9e177c28c47d792521054281861889bf12842358aac882b24a44958f8b05c6297a198c331103a3a82198c825103a2cfc3eb86fb17362e4438b83310f5a1f443e78855003a465c08b8215066a027419e8c8486631f5c40e88250df62e6c59f8c45062a45b45a08331232e2aa456e835106f617e420a8575191e178c1b543318eda19e41bd8415082e0cc453884df0fea090c3fd47d7988a45ec42a881d104a31143eb8c578eda) (ReplayFast.packedGroup 6 0x2cfc4338051039e1b1c34d8409080a10d439b94f88ecb28cc4f9469b83aa165434d869f14fe2aca34dc1d50af61d9227ac03d10ce0144533862909ea190c5e982d1187e1a6c1bf94c7039e38f447786b303ae273c1fe8639157227cc10588c69573160c0658ab8987f13d45e982d10c86160c0288629007a299c2228d8108920ff4a6889f306be18e452c89cf11de032c3598ab9835643fa27acb3f007a01443b684f50e6e3d8a558c6410c8a01ba27ac5750d36534496c44e98eda53da0cac4f50ac641ca01ec86700a21db4274803d24ae2cfc0ca8a7fa3660d7439b94f7082624760248e4b00dd00f602884e9123a29fc5588ca7080e00f2558ca7f09d2219c028876d030646cc1ae82d3155b53dc02493d729f129fe39b891d89d2219c3b68b3f111a0eec1e58a23063e18e44f9857b039e075c0ff869f139e11bc2f180cb1c7a28fc4778d671a2513a62ca88670eda28f42ba8a7f123a2bdc3528b3f265a07fc21d8a2319a611bc274855f0a8129fe3b68a3d14fe1cdc92b8b3e94ff0b4c72c4a598aea1db43e587330fea1c7c59f4a3d8ede01424decddb137a29024e6c1cf1c79264e5d088ef00a2299c59f8a571026016451f898f093a066c6688715042a0d741698ae30092097248ec6a515ee10ec4c9486780a21db443348999842540a433caad0edf53443b748178aea15943fa4801900253442ba86a5086a1cdc72c48019002073c96c4801803a15d4857876580de0b44a6347558a1600723a8c76d2656014459f8829293e1cdc1698c2129f11d2e16582bb0ff51b1e38f904a8a9735c451f40b987fa4d4a028c05101721f9a293c5750ce21a9224fc9f314c20d0439b82d3139e39642d98ae283431ae436340b980a202e46d2419787f222720b9c57d132502e60cb8a2504761bec39b8173017220cc028876d0342149c504801d15a20e2639b82d3039e32cc81141a184761bec39b817300a21db40d082d329ee32cca7c9139156237bc0ea9454834320cc568419784761bec0b98615017228745338a610eda197c0cb81a111de1acc1c4805313e50e2632f862d0b060b5442f8983216a29dc4e781eb87be2b8a0d0c6150cbe2874316858314c21db4a4589f305aa260c4e781a10c321d4485a83df15c62c7a0d0ca1d0c5a1dd43bb85830eda25b44aa8ed511961aec0118388832f05cc30a80b9143a18b437d858314ce29843b68ba10e961d34a45861913e63f7c4b6417390520142052ca3d1439014605c8a1d14c2299c3b6863909d6014411d8173167e295c052888318ea160c47786b3115223ec16983b329ba27cc5948e9302e32b8c4e740a594ce05cc52b87750eee13ac31c80b9143a2984518861507e60294316849f106e07f2052c61502e6295c59f823b00a213ac31c80b914c2299c3b681eb03421c7c82580a50d721aec3a9876d0e3e412c33a81cf0eea1ddc50e8171123620d44aa8389017a008c4f990a30dbe52f48aa806f0c8a05940cb4389943a3e4c2d240a587e6201c47c81710e9e029485a417187e620dc1c340a59196278c40388f91152254433a87750eee2874518874f04ce099441b88351c020e245e68a3f274e16842318171014a39ea0d0c1eb0c72298430a83f314ce05cc52b87750eee2cfc11d805109d602e450e876d11de2e8435989b3216a22a44528807106e20d44f0895111f238041c381a10eaa099c13283890b7a19ac2a594f7076628fc4f9876508c6008c2d047658b4a115c0114389943a28c4512866714aa224c0b885a083d705cc52b8b3f00a208ec05c8a1d14c21db42c08a250cde07ac3b2881710021cd4242929d0711205e3b68dd2900319bc3b28a6124a21cdc1c4443da2aa15ec97943898cde18e430a83f3143a1b8440081d7137619046598627087610f405b8389061a27ca400d4bd00de0b449b987f7057a53e23b2c71f1bb6412c0e794bd137507ae05c8a1d0b022894337880102e6295c59f8051047613ac31c8a6714621db40b781d50c8a42bc5e386a30afa291c2f381eb0e3e376c825925102ca189a0f5ca6704ce298430a83f311de2e8410b81eb0c4e05546e3838f0bb2246c249881683d713e492887650dca26740f981ea8beb17642fa85d08e8b0d044e745f58bce03bc4e783410649117622e8f34871318e40aa9095243a174c48d85e711fe3a4c4e7417380a213ac31c80b9143a29845338389111a2df441785f50b06201c47c87730ee220cc20f8a310e8a0e3c1c38173112627a443347459066107c08a874f0e890e2641980510476107c2758639017228745308a6714621db435f881d105e18542c183f3139a29644e781d714fe187c28d852d0a56462c80c836913e60e243a98745a16a1994331874487130fcc2c1891d071e0574518889910ce26741c489e6923b246c48e8955133e1694062889894ff1db413c828504fe2f4c1c3831f1232196c8594a598c722984028881d0c2a0fcc3b68833105e1afc27580b9143a299c5188a590c3e09e4142827f17a60e1c39c891b13e623fc54a4a598eda014411d851b2316288c13b8bd2939b207430a87ad17421c7c866489994623b1c43386b90d7621ac4f3474584ca22744f388668c3f160c297862f02b2127c48d896d071e1d5430f46c78d76008a24fc5831daa232c35d87530ea2297c52c43899daa226446541fd9236278c1c440518476)))) (q (q (q (ReplayFast.packedGroup 6 0x18541c9883314ee077c2be857b00de0f0c6e4816f0c720f9c14789f304fe380c53e906284ff0b5c51f8a3104fd0a3e4f982d7103a185453b83e70af601bc0b7857d147e20cc518828f066e09fe19e8363139e032c7ba8fb311f6240c2968c6119360e1c2d1827f08e214ba147c6e915b5077e3b6803b00a2077c3fd87ff1c7a1c1478986a5037a36720efc76d007605ac02882c9003a077c0de81bb1a91077e35281ad035e35220a3c6a50d3e45dc0a3924082d715d43e5872b0fe900ee3b6803b0aea077c5e9816b0f960a6a0b5c1df0c86193450e858317a6299c0b58615007615d42a18629007a29dc028876d11de2e84359838b097e197c3328a25051e28fc411863907ce144c1c983d1052227cc3ff82d71ce21c54465898f12361bdc91a8387092e05746ba45138eda014401d81df11de299c359838b02d61854321803d14ee18a45e9864d143a2e8425f865f144a0a3c41186390b06144c13b888c8a2728fc50e84710e3237149d381f305ae4b1c4f944bf8d6609e45188a71072f160c1f3885113c224a43a087d68717299c47786b302d618545d081df0c86193450e8bd304f200ec314803d14ee196c33b838b111a1dc41cb89e11b3e21421cbc58314621f5c53841df82d6077a162c65f25cd0a3e04480e9021e096a0b5c03b0aea1db440e87cf167e029639b87f4807700f43b6803b0d1a0294326910315a205ac19640cf8cf22b42052c03b0d1a196c314803d14ee299c518876d143a029433786792a0619ec2c1861503be2f4c13c82c50ff61ffc3d68e3d11de1acc39b888d0ee2033a0efc03d15a1029601d8051014a077c40e832d0f922cfc11a90ec83bf299c01e8a770076196c0ef80a5143a28942c0868d0c5228c43b686150c0a066428c8bd3071609e44468b7d0ee20a3c411863907ce0b9417187d712be278442887ad0f6e1ed43fa804b0e523d0c51f40a580761a34314803d14ee02940efc8830c860e5c30a40a594ce23bc3598a1d144a160432d803d14ee28c43b680a50c2a18145d091f70fea1c544798a3f0e6a2cfc44687710ee6033e411863907ce1f5c85940a594ce1acc50e85810cb628c43b6881d10520cb459f8a570c721f443bb8775090a1f5c4918a3e8077033c01d8737149100ee2af81df019e0e2c290861500a220a401e88830a56444c53385f910b61f2447786b30fa2007431c8a57143a28942c0862914ee28c43b6806f0a2605bc0c48193178e45144e789fd13e6355401d844b0a7625446a680a508c21cd425f453ba346277a295c06d00d2145a290c55f03be033c1c5851994ae00f41f6c85f14ed0e5e42f8a5687171afc50e8a250b0218a401e8a7714ce28c4419881d0c862f4c411861504f218e432f83e718ba27cc1ca82d70c3e0a3c3a0875312e223e41c340cf8abe28740ef8a250b0218a401e8a7714ce28c459f888d16fa207432187710ee6185432f828f104618e41f387d705ae0b9417189e110a21d3c3db87b510aa25b44b8895511f2033c1c585190bc9033e2c08399072e225401388e5115e16940d480ce851f232c4b686190e9a367c85a41df8abe00f4028876d051e2cfc40e8615082e2e845e98b7d03be3abc8fb869705370b3c3fd41dfa36623bc50e86430b0622343148a77003a096c51f8719275a37140f981df05362d246dc429b91de223451f871917a60b1414e881d0c2a194432183150dee027460d84930ba21a5c91187fb056e0a6c8b58393078639ac4f9863907da194a20bcbd3082e007471e82c50e561fda20bceaf0d2e0b3c63b428f8abe01443b6841717a614846de801d022e2f4c40e87e3090a0a3c3fd86971d5d0a3e147924d0dc91486028881d0c2a00f45e98a670eda021c162843b11de2e8435985210d2e1cdc3ff4521903a021c21d88ef053a18543288bd30c8618a48d98a77104618e41f38279143a160c41986bf146251a42be8a3f0a762144331866510f6269c3c085210a564e9c2cf82e505c6255c54b8457009514ee50e89e313c2255473885a113e602f46e493e4882f014401e8417003a066c56844178eda014401e855f0b2a2ac452b8a77022e105c28b853b15a217e434dd08b0dbd105e0e48189037e105c3f9459580da01a428b888316d5157e326864f0c9626ec59f443b8e3e329a21ac4bd1832460c2db821101d9066e2fc87ea807b28f401e8a1d0336440c16880510c9a2cfc4098a3f0c7e219c533876d1abe15d452c8e590c2a3e1c47787150ac63e0c27a419b807a287443380510eda16540cd840529a210bc21a85751a021fec59f855f185e20020cdc595039e075401e8a1d10ce3e9c51f8a670eda066c40e918b21e221142378615105e15ec21d8e3d10a61ffc47785db1ba113d69c38a24833716540e7803d143a219c7d3876d167e1b1c0cd85db0ba21a7c78685750979066e028876f144a066c533876d167e16540e786c711de1acc01e8a1d10ce1d4431c80511abe18544c987648337299c3b68b3f0b2a073c52b86c711de1acc0ea803d143a219c3a886391f4e28fc21d84f50d3e1ffc3fd85db0e2a1eb4512819b131e01644f99155078e29722cac8670d4a13d62ba8a3c807b219c028876d0b2a00f427a884514ae1a6c352873b0af615d44f994d1088a110c16882cb067a0d7c037801d139e1d445b28639022e05b40b281be8d3700f43b684f5108a) (ReplayFast.packedGroup 6 0x180403086a3029a310c2e7854a8a4308ec3ca8a5713e60ccc5c1828f0682273c0af81d1067a0b5421f8c3d0f2e1e0c16982c7170a253c2d9863900b227842ff805d072605bc3cc8a3113ae27444aa8c6115da4c2c131826704ca148442887b50eae232c486860100c21a8c621866f0a971604512452193e601644f0895f17060a3c1a089cf0bfe01740188a3f1462196c42494db0d46310c2f3860101322894809889314a913d608684b98bd6399221fc43f0f2a08ea21fcb8306662ca419e823b05a61e5ca25442d8fb2504220dc0470e7a2a721e1c2cd05324d0a1bcc4b90ce64fdc10a94770bb10cce19992d506f10df6023873d0ae217f47268a6d1c610de611d8333851e2e0c19e82d30e6e0ccc4f983411226273a199cb8305a60cf448990e6858f0f7c1f9843f227218e20c7c2d320da39640c742c5876e0ee484242918bce43f2147ca6125aa0a3c53090e717060cf443a428f94c22b848738b83161e25e40eb8291187a0a3c15dca23079e0eec51592570af648cc9118c4d063d0a468738b8303ae0b1c196913f0aea10b4352408b810e022c9bb428f90ba2c4a0a8c1510f561a8a124c907110d041e229874305a60aec08387cb09dd08fe3a182d3011615cca70810683bf28941a78ace807700ec11d410f8bb613d2067c65f072d029631781590fa6167a028c6292052190a01dc0510eda00f401d81df021e08fc0678249051e178c05285f90412045c14885d8814b15d43e780a4852317e460c869a851f3abc91282090aea17e2129d1b31026176c7f48eaf1e1a174487784bd0aea1a82124c1df0eda014401e803b021e051c56840cf828e033a11fc1df144a299c3b68051007a00ec087814714ae23bc3598a77047e092431c839b07da1854441858904ee1cdc02986df0dc227cc23081f305ae06ac4a888fb06020bec05e834b139e45841bc8a1c8493051c124423f828e08fc31c824990522b42123c5f903fe31ba11fc14706fa014c1eb414794ce23bc3598a77103a211441186150c722e8441783e7028e08fc50e8583048e289432f8851216a278c16b886f13e60b148868a3e848f20bc53388ef0d662114411881d0c2a2e840a3823f143a160c31c839314ee46cc4e78241048e1a942bd8dc913e60b5c94f4247903a1a748bb81ff23ee045c8458ea2848346cc75791770d4508fe40e861514ee208c31c83e711de204c11f85db0a5e46cc786919a847f28fc512865f189621420a3c81d0c2a29dc411863907ce20bc477865b10a2278c4f0886f028e204c51f8239047b017c51242398cee152a0a3c82f104618e45c382d718ba27ca087c76d00a200f401d81df167e043c09e89f30aea207430a8ba1108a0e4c533888d0ee61dc447786b314ee28c4411882f0c720f9c16b828f1a82160c2c4865b143a28942ed869e827b2074411841b0aea022c1ab8333066a051ca7c92e5047a04f20a3c3570aea090c11c8817027b40fc352869f027a37e2087c76d00762cfc4228051103a077c087801d0fc6051c6e4857b0ff61fd41298243194206e41994147911a077c477876d007a2cfc01d810f00a220743f181fd147e1c6430a8ba114ce1acc4f981471046152c31c882f0e8e28920fec57d0e861fd20a3c1df00a22cfc40e810f003a18545d0876d0076299c44687730ee22114477803d14ee28fc38c8247028e208c6fb414785220e4c1e1806f028e07f40e48191139e08fc1208fee848f1db401e81df167e00ec422888d11de28fc38c89f300a2207408787e3003a18545d08a6707261dcc3b886b314ee53e43fd857b078618e40a381fd05ae273c12382490d0226c451286012741043e0ef8051167e207430a8ba10eda00ec422888d11de00f453380870a42043c156c2291b920d5c2bd92230665043e114876d021e28fc2af881d0c2a21141c987730ee229dc41181fd93e62874359863905ae051c4e78ba727de28920a3c9f30c720b5c1f38a1d14623dd447f81fd105d043e0438845103a15f491181470ff60aec08741478afa488c0438845103a0ab4087c147105e18142f1833b0d52043c8bb455f8e3228fc16490d88a43014459f881d111a077c477803b007a1db4417854b0c0a148406e8719147d152e42285db04e216c40c8852f183202c42be84db27d914be13881910bb6175474a8cd91f11148659f881d0c2a20bc0ef8ba114ce23bc3598a250c0a162432f80dd0a95077e028803d03be29dc52b90630a331f243f945138112045c33d85d90af21a8a19bc71f1c7a51bc85c8cd71f190a6e38f88131bca3754761829520ae17a41168e8e83bf014401d803d0eda2074422816b03be2874411882f04fe0a6c19b8dc90af60c1425fc357071510ee00e8e3d1e5d0e2e1878df90d4a430c3024305860a3ed219bc76d03be28744178051007a00ec422816b104609fc5128589103a185453b863907ce0e4c147881313790a3e4f982d714ce28c44468b7d0ee21dcc147429b8eda077c50e882f00a200f401d884502d6208c13f8a250b12207430a8a770c720f9c533839314623b9407180e1254627cc1ea8c8b05ae09e44468b7d0ee20a3e46581fc84ff176c72f85b11d5e007471e843b194e08d479791910a1e3dc432b8df683bf359c01d876d108a014437481df052a0a4456d90d90e56095c12c83630091077e3b6803b007a21140b58051103a)) (q (ReplayFast.packedGroup 6 0x2af2090c64115624554168878903c21122055c25504ae1d0c024408ba276020200cc0ab110600640908a250656022c1998b83067a075ca7b887515c60e4c15d8a57038a18a4558863f052a310c1478d4d12aa275c41d885700750a3e23089f1169107160908b8306560cf4199887503ae02ac4418ae30576295c4f98193227218e402c898f12be24dc04594f7147e30f400c8a2502460a3c0e2894720da305c47787151892127437586ab1f320c6c60d824b0cd2171a0e2c12117060cac19e833310ea075c055888315c60aec52b89f3032644e431c805913c248cc1ef808b29ee30f43d682bd10a2007432d81b50d463ddc35286270c021fa427c9251038a2a2436f888c838b1eb40908b8306560cf4199887503ae02ac4418ae30576295c4f98193227218e402c898f011653dc51f8019144a0a3c16a88cb133a071447787c1170a00f43ae41c5893a039c18d8700832719048f585270b6502ae5c1832b05a60484199833d0156295c0eb887515c6288c54082ba815704840c9863917060ccc19582d3067a02ac477872b15c6244c2d940ab8242064c31c8b8301160cac24f8121051e00645c1833301160cac0558c3d29ee289432f81c48327048400c8a2517060ccc045828f13e60cac0558c3d0cbe162402c895f131e27841f988510f5a3f444a3906d182e28fc47787151892127435586fd06361722055c2d329ba2ca4571401997060cac169828f024227cc16a8a3101160ccc0558a3f0032220c4128e8110522e1401e818f0c72207438a87370e56295c6248b7d11de01641d0898f1032064c41d8b9913ae27444ed83f11196318444b85910b1e2a8a0c9c629006d00660558b8306560b4c147812101160ccc19e8c3d0326207c52b81d111de21d457183930032312406b87fb0af615d489c8857056b28fc38c86ab13e618e402c898f183624241ef85bd05aa28c409181cb0896246c48f88f9130a232c46c89db1afe160c50e82b500ee1eec2a542b58b1e16f409185a50baa0664332801d056a1dac27c8f4f0c3a18a475245d5915a228486388b5020116960ad81590c1a239441d877b1125112e4f9863900b2263c60d890914622bb4985815b04c2152c3b587bb02d2228422588b5115a040486341cb8b22057491640d78bce2b8c43a82d30f8e1f1453e867b0802072c2eb92f323d6415c6c887e904ad00662f38ae303ae07441698737182e035c4ba89130f8e29f4a8181cb0bae053400c84bc8aef01643d145738ef607e436740d78e6e035a0c9c33d17060ccc045832b0326074639582d315c641b44898e3d14fa32da0c9cc3d170a04841958b83007a16f414789f305aa0ccc4778ba10d66064c31c81d100b20e844f081d70bce139432d86a30c5220ec4cc89d913a215264cf8c610eba1d7c5bd854904ca19aa0e8c32b0242022c1998b8314ae075c0e883ff85762b8a0c9cb8306560b4c045833303ae2b8c2f385b307fe528439f40ab97060cac04580ab06650546441804703ae17f4726857302a241dc0c985170cfe15dc86e45738bfa075c7268573006d165626785f68ae7064c25cc5eb008e424425c457183a2495c7a485771445157e70c854b0d6a21c22a5ce190df21bdc10c8a968a43179c08344f58406089c12b426b8bce540c135445d8cb6197c51285e704d70a4455540d79baa377406b826a8493075c2fe824886cb217457d423f89de022411f41d1a68621141668bd2820f540ca4d40ab820e02aa0a9c64d0be616c4243918a8243048496a414586fa054a090c33317060cf41699341051e0d0c6228afb06662e0c56181d705760872045c333051e2e0c19582bf01160d0c622821d15f5022e1b28b8306660cac15f8a57051e27cc16a833d03a20b4c62481d715c64d041e1805d087e310c0458601024228ec1ee8b7d0b664e9c316852682430ccc19e8b8303a23124195828f13e60b541b282d306820afc9a083c3087e310c04585e7144a01740eb8a57147e3f941dc87670c72016449b895f02421a942b487ef011e051402088ef1c461332090c65b0d224b9c3fe872b11dd022e169934100ba0f0c57181d7068228fc15f876d1f1e1a8c354806f0f5244e40de85750fde0534412841d19d6095c88f8121011619bc47785830d561c647df443f83ae17cc67192cc86cb0cf419981d106562e0c169834108c22d240eb93410be60f0c671805d1d0e01ba1a0c0470e86023c14b825e86670a3c873874513e50cae96a823a818728c444e804b018622fa154c36504e909260238e4d1cca0aa495684ab17a9074614781d106860cac96a41538bd6011c25c84f502a60074124819129650cae6228afb0f2a087642e8af883a31db41478b8313e60b541a089cf087e30f411d87950f32057c3cb878314ae07445c285ff072601740c385211076087432d884929b61a8c8328c430c0218b431384f908ba2e3ca3a421d8eda08ec3ca8a57087e30f419e8b83066627cc14782d50682057c3cb878305a6273c0e882c7170a17fc1c985211076253c2d9863900b22784484816f0e6e28c442884e50f5a2e843da87b70a960184621821d2616246c4658ed50d761c2c4a7821519d60cac0cc81b9037a012c8d880fb144908763db826304ce1d5c8f6862d0c6a22fc46188e31e3e0874195454b84762e0c19989f3051e0d040af82d3139e07442ff805d0e6e) (ReplayFast.packedGroup 6 0x1854411863907ce20bc21d85f30bb628942a8865f0b1242d445b855f8f5a124ca80443b945619347af85b10316284c35484590fca1c22083c06516fe208c3268c93087634040b5882f020e2f3c5728b3716762c5c084871d0d5a0b5c13f8566820f2dfc21d882f1a0205ac32680651046324c4308c2717262e94088871d0d5a0d845bc85db04fe07a46f18106887701945bf88230c9a324c2af8bcf15ca2cdc59d8b170e3a1ab416b882f02120d8459985db1d5e0f4c03885b10a1e116421d456786c22cca2afcb7f145601944118c9310c2309c00a882f0bee09c407081e880f3228403c87bd0abd157616c856687cb056c1f244bf964e51045cf4429892633a21f1c68319c9076640f81d887a7176c32685b104e2208c5e086c501c2116425e8a2b04fe34020fec22904b1037641785f30c9a03742be86a903a6073451586050aca07f21e0caf315ce2bac57885890cbe394a0d8c64d0bde06c21a6c71d1a350c16234835113890be636b881485830d3423441b18afa06c4354818b0b6907a6326806504e2176c55381e90f2a21140c89057036232ac645824d8aea2a920f4c5db0c9a16c428784591dd107666fe81e880cb20742ae83c10b92019440f8b7f192620bc19a8dc9154e07645338615111a09344778719021d09362ae83c100ca2dfc19a8dc903b217542e4857b107e17ac417864d058107665bf855d07820cd46e4857b0bd6172441f83d3072620bc4118c9300ca193440f824d03b22cdc5a18b3316761c749c38b39060a0b060b584be83b32dfc18a82f910c22e4c56f8b2d174a2de438e880d0d5a16244e089bf13960d848fd899b0c7a22140d481d907c607941c241d98b120764352865b14f234dc0779175173907660e081d908523c4c16087fb0ffe1c148fb455d8aba17bc3268f1d0afa383a1e0c81d00ca207c1268b7f19263c74411882f0bd604242fb855080cb19341e080648aa3298430a89cf0c72154451245f790c22e4c5968ba5162a2de438e86ad05ba0d822f5cf1d0bb63364724438585ca0e145fb85030a021bba24cc4990cba38d22f2cb8d164e2e7c56c8b0f16e60b7435684908b5b2d0c56f85ad162917365ab871d172516b659687db16f1153638b8b928a831c54a0d83570c9215045a645358a6a50ea1e0cdc907821e7c2438caf0b7114263d0806e866b340451580e525c1045e19a916b022e007449f87a1010216b42e685088a831c54a53868287172b2c1a88b2e849b153419e881f0a82372432a838b061e16e429e8535103a2dfc1568305027a1f8c3fa824d0ff50e2e1c5855d903a2dfa1c5c5410612038c6e4865514a2153419e881d0715150619e830d01ca175a1c5c57b0f362a9c6fc85db0b5a1a941c5855d0a81175e3268845103a28ac5bf45d58c9a08043d085db144a28fc40f8b7d111a20745bf8615105e0c145d0865f0b1223bc38c8d708b93193492d8cbd0be608043d08dc88b4b0894361454d9e3a0dda27ccba11a6623ba24fc85d101a2be41a78adc8897185456f8b5717262bec5d28a450e3a0d3c6408a1e882f075c2f98ce287a330a430a43cf8d5a1854174811106c1079e0d381e6805b2b5c144834f00590e660448d9a872f1d2401d8a310eba23dc3af4333943a160c3a4803b1462229446590b5133e25b41fb875f102218bc45c432b94c231ec31c431b813e0aec272865b26510c461f38851072e2784131899b1285084650e80cf9a4a28fa04fc09f11de1cac3a4831116fa08444118639013e23bc321864d143a160c5e9879d0c5200ec51880cf0afa15d45a48417059e28943fb865f0f5a294c4a8859e819f1d241888b7d0422208c31c809f11de2f4c3ce82790c9a287432186290ffe1fd416887ad0f9629dc20b8a31019e2892188c09f11de2f4c3ce8dbc8423027c4778bd30f3a36f441184eb013e23bc321864d143a160c5e9879d0c521d245be88a912a208444f983d111c1084650e858309d61d245be88a911f6232c4ce8639007628c4174872b00323b3c10887ad1c7a066440842118f3a0b3c3fb409f97a6193450e86430c521ba435987af038a29dc108857d013e208c53b8279146218e427583970cb6197c51285e31d5e3aaca34409f8dd2071453b8bd30f5e1acc321864d143a160c13c86290e9200ec465891b133a250c411874900761d742818a31013d08463d786b30c86193450e858317a609e43148749007628c410888cb123626743ae89430a06208c04fc63907ce0e5c1338665013d0a3e38c8e1c84232f4c3ce8823147e1ebc35986430c9a28742c18bd304f218a43a4803b146218e4275839705ae196c32f89f3144a0f448d98d25111a08443728d110621071647787490076122451f81c50c52190c3268bd324ae28743ce85831a4a22344118276838b43c4147831b14561e6c1e781d51ad227cc41184eb1b021cec1aa82cb215e29a4a8181c486371ce499589f305ae18e2147c28f0f2a1532147c2bb051e359c50e428f947e223438c828f0f5e1d2401d86b3105e043c47a85b1144a11844e984930ba2226477442bb947e223438c87af0e9200ec35993a11f7e2894230932116910a3e35987210bf628740eb879b0af619447c7831f0e723d2499585e70cb627cc51f86392462289204fc63914ce00ec3af82650eba28c44088501013e0e647a8804a838b01bc8ac830d0c06))) (q (q (ReplayFast.packedGroup 6 0x21845988b3716722c5c2c18717004a11a4a248c28804b0ba459c8b3b0f5e006c5988583166e283490083eb166600949e3833d055a15f42f18eaf06b22edc2ea8c8e855b2ce459b93c7067a1c5c59d801b16624804597847102061c1c41f8841131e04f41e682ad277d009638b87af0b0628344e089c7137e0e146768bc9133624ac5f686f323f6196c6b582e51b2646cc2498ac90ba2336c2f18773165e047c607862f00490fae38b87af0cbe235425184a1070a4f1c19e83eb01de41343b4886f05c60b944f18426870b27044df899b12561bcc8fd885107ea0fdc1c245d7997e1a022eac6a922d620f4911435998f20d644dc45ad8f5e1c5c2c1880d1382271c6768bc9133624ac2cd8bed0fba143c2d682db149a029c4768fc917ed16b6287807b0aa31f7445f450f8b0618bc9e544db8c522f4c028859f04f211ac011431b8eda28ac36786cd02de25f2182cb6116ba2d7c5ac8b450e2e4e1a15dc23116fe006c411882f060a305415d886116622cec59b8ae5162e11a459786ad05ae398a182cb7f105e208c00d82bb10c22cc459d8b3715ca2c5c2348b330b061ab4a2482d70cbe26fc0339453155e032c24985ad165d0aee5bf8ee104610a6e19e83051976042c5e54231903e08c45308b1f0036287430a8a3116fe00ec533829b0f2a208c2a8863909d620bc2c182bb11de2e84359832b1702232c33288fb133a014c4088ecf13e50aee00d8a1d0f2a027c4178583108a0e4c411863914ee28c46458c5d03e627cc4c688fb18c224840d583e51c020e1c35d86b902ba098c3ad8aa30cc6293a14dc23114ce298400d8a1d0c2a29dc5bf8b7d053623bc5d088230c7213ac15d8a25105e160c5c389e106350aee2758639013e29842c0861106560aec4e7865b0afa520a14dc23116fa18545338b1f0036287453b8b7f104618e4275829b144a20bc5be8a67143a160c465899d12562784446803b14c229dc5188f65147e387438a8a091bc6007448b89cf06ee336c2089236853713ac2c08807119a23e446c882f0b0213ac31c8a310cbe0cac3a087b50f6e177c131875911721884317815b188d08c640f829b0b7a2dfc00d88231de6143c41784db16862da458a8ba5165a2e741a3858305ba1acc4d988a9100e330c04989c111f623e410b85d50d7e317457d83951a9e0f947ba8bb3070e3cfc1318231116517569e38b928a1f208c779829b16fe006c41784db16862da458a8ba5165a160c1a382dd0baa2e4c3ca8c8b1bb631740f984610a1d175616e83470d5a24ac0498cc3138203bc10a8aaf16ae1ca425894c10cf64c3a2e4cdf71c6516b621b8ac88acf1ab4993452f979233b400c871116022c245818b0d15c211c4356871d0b06168c36882f51fed0a6e40f8b7f00360a6c3ca88231de614bc2a884db1dea2de458a8ba5165a2e7435982dd20fe24ac56f89c10e6e203438d8c930afa121402385fd0329154662e80188a5f2dfc14d88231de61e5400d8c8b0e3e376c0f98461105e0424255886116d23bd458a8ba5165a0b7462e850f95f60e546a78fd311f6240c63088a919360e1c35d86b90b3e098c315802289570cf488c80188537006c14d92011046136c5a18b931dea2c545968b9d068e0b746b7429b96fe0a6c2be801b0e52208c77984db16862e4c77a8b79162a2e9459686ad068e0b7483f8adf0bfa011c21b84f7092612ac95a8d0d1f51136e430810887a72d843568b5c853720bc4118109192621842fb8347162909fe1a3827396021c7458441fd8bc61c8c0fe425394ee0d2c5d789ce84832ebc18242398cde17420fec4b1219d07a60f9903e80cb2874512858100c906c6258943f1b45062e4e780cb06963f4a0b5cced179224ac9a88c0e826b008c31d8ef0820f160c01540dd8cea007203dc5831d7d01966bb89ce8037207c00d881d00ca2dfc411857d036219342f780dd1d4a3cf435480e1026a175c5158dbb1866136c3ff401b903a2dfc649864d00361e54680807b0db6298414d814680f719345bf8795105e3404411806500f62b942348b3b162e042416b829b16721c6c3598361020e2cca03dc06516fe208c3ca8d011bee20bc4308c27174a044403d8b9d0e361acc1b08b7904e609c2083c23904a501ee5bf882310c22cb40328afb0f2a3404645871f053607cc9518c5b1a9e09c464685ac80372dfc411864d19260194083920102d627cc4468a670c2a18e4477871917420b5c00d8d0100f620bc47a810f0482289200dc64d00ca27cc411863905ae223438c8a2b105e23d40878a251ebe16c40c580e114261aa435181e90092006c3f787f12a064fa40fe416b820e48040328b7f10461934649868302d62b942348b1705ae09fc680882f02120d8459985db048308e4120427f82d62cec5a1810716721ebc0328ae516fe208c58b82d7166e11a4649868324021934515882f02120d8459982710bb60f4c0c580490a1e1aa400d87ef0fe24fa4a06416b9926041c341920100ca2dfc411864d10c22bec6138ba5165a04441ca816b1a0237dc417836116f209c42ed80bd032216c417e848b08b223ec0768cc70a5e2f440778d79162905ae5c9864d0eda20bc1b08b7904e2176c05e85b105fa11849778900820f01945bf88230c9a041c53b89f30c2a18e45be82d707ce1544680807b02d620bc13f9063144a1eb464e45518e56) (ReplayFast.packedGroup 6 0x2c3c9098b73172e4a045cf810515b235dc04f4235903e0be42428235011a006c5c68af505ee0d3c92b8bd30f262b6223dcb6315ea11ec5cf42f7867a208c5b1921315ea2e7c25f834f0d5a26044a8822d15b2135c5ad8b5108e20bda26bc01b0e6227ec02385711b6a1e9a242cb8d05f208d40468b6324262bd4746847b80361ab423483cd06ba02d2234cb5b16a22034238842782d62702212c76d0d96358c42243e78b06391a17cc2f9046a0064046801b16c62e34587921315ea0b5474683cd8d5a019c05e80cb09e62b6217cc81f05f10e5e07d904c8677200c16a86cd1d822ba217cc08d046a00645ad82a3901a270457a8b8d173e2c3c9098566846b006c1518d430546006c40f8105046a190c41182f88547006c40f83cb011a0a8c1aa8b5b16c62e345cf921327d50a8e00d881f0796023411a864310462d6c5b18b8d173e484c17c8b510d5a0da408142358036036439c408d8036193411a8f57011a176c1519085084a35b2046c01b046a3d5c046882f103e527ca1e81d8846b023400d864d072e09c42ed8eaf046a0cec1e691ad184200721e6c5db0b620a8c29a869f0d5219dc0eb8c1919550cee2ed82710c9a006c39c88c701ca13c4a4c42358bb63abc138864d0036207c03894d1003a08d499c91af0676326462a918b1bfa3e2219dc01b00e253442ed8eaf003a08d48d7933904e20a8c7c4833a872f207c1cb9201011a20bc4118bab145a2e345cf8b2716e62e5c2c483ea872f0e5c046882f0036207c4118bab171a2e7c5938b7315ea1ab416b865f0ed203bc8c64397811a20bc00d881f0c9a1ce446382970bda15041cb81d997562e7c5b98b51270e2e5a046c64d003602342ed85b103b23d5c24382a3084a462a0ecc08d079a193441190990032176c2d8846104e202f45c681d910562e5c40689c119da32c48928d2707ab1db474e41d98c9a176c2d8801b03b2075c35491e12876135c27390ce83b32bd43268823213200642ed85b104e202f41ea867b220e31545ad81d9101a21144e0839317c50f5603885db1b6234f21e6c64d011a176c00d873902a713c4042408d905e208c0468152870b162407c897e82a7054c417881f104620ac90083850032426440689c1157e24aa1c2c01b103e20bc41183cb241a0be65878d8d0709054e4178823079a023604680192132054c5d58b0f164e2dcc56c83f31a55054e00d81530be60be462d408d811a006a1e6c82f1046207c1cb909900322eac5c68b9f161e2c9c5b98af50d5a0fcc32f858928a606ac66190b5092626fc10a87ad28f620321cbcd4700350e165d58b0f164e0fcc2f2412b82561d7a19bc3e105aa160c658891912523aa46b2892b156a0e1c438827b0eb609940148a4e857721b415d4311a0ce2e5a15dc8b311ca04044bb42b183ee0bea118c357061a08c4963428f8cfa0cb42fc916a846302f40f985a1192230320e4c35719b9027e359809e8037207400d4195973e2c3c356923a8317153c4d641478942292c43882650f662504666409f938224ac4e38bed137e20c480d8d651d0500966b585508037207c012861514ce2dfc04f803b0036287453b8a310462208c31c818b11de2e8441781950cb6197c5129329147e06944468795028d06962c186b30e320a3c2388d250d9a0b943178925130106562c18a670d660f9c01d8a31062242d4428862f05c60b944f0899b072d062e01288230c7218545bf8a67013e006c50e8231105e160c0ca82e90b9206940c5888d0f2a322c6ed8337108a0a5428981c907a9062e60a8a3f14ee0e5416b847129be062a0d2c02514ee0e5416b801b143a160c30a83e716fe08c4512865f034a22343ca8ddb08c2418c3d6833310a21aec35c89e313c2255448c89290b460e1c3a082630045069616b861514ee0f9c35694530abe42d20cac02504622dfc77089f2815b33b45e4892b26a21b4a012c81f003600945b48b7f015a1e54417858310462cb45d28b4304620694613811115f60e541588b9d0d6626cc4548bb3138223ec05e880d0e6e37746a793d30e3607cc1b18b570dce15f4242847b0bfa011c7398194856300945bf80ad10462cb45a181a515f60e540888c2700362da43ca882f0b0608c438f8ddb08c23f4c065944f15bd06965bf8c5d015904f629d88be815b00945c982bb173a1c5c5d286ad00362da45a1823116fe208c1c2882f0b0604f49e3835115be137406a8b7916ae0f3424e893712be263c05680e7116e3e6462081a5049504f600d802516d22e945c982bb173a208c1c287170d5a08c44e08ced079a109c5bf857d04621d0c86c8ef90fea0ac45e9813d0fc5109e356876d107e1b3c0f992c6879b006c5b4882f0b062e4c5ce871704624e3c1ab8706870b2cb438b86ad1472309c0888afb278e27046768cb11256166c1accd6b0fba3b3c52388be85770094118801516fd0ab605e8050804b21845bf802510461e54417801b1662160c11882ad16722cec3598c5d289226fc234880d0e362cbc86c82cf059215f42428bd30fc621142b2933d1b750ab641187950036322c6ed8c5d03e62f2c230882f053621845988b3b162e2b942c182d7055a2ccc48b8ac926ce032c7b742ad95ca376c23081f30cbe0ab44af8e3709262902156c583179232c44948e710b4626343a0839d034100961188b7f00360aec900882f1046)) (q (ReplayFast.packedGroup 6 0xb5c17282e315de28045738af108e206943b8877308d2263c6768bc9157618bc2cf44698b06364c5268497042a21ac12a88bf03e618bc6e2433b8b06006c1ae8489038a511c900880d1382271c4df8ced17da000c19d8b8917162bbc52681ab042a44cc590433b838a20344e38bed138233b42c1801b09120b4c016833b06e320344e08bc900f626fc2c1801b0b3606ac26d85ad26562c8a016caf3005a2d3a143c583288e480449588a9126e263c4e0898112a2203400180b5050e2e245698aef23ca2d2a143c28706772b9c5788c0f149a0bde0f9821501550a1e03d87dd0a1e0d3c4498acb050e151205ac2f715e5014618f80250036122440f81c5288e48044178019101a27044df8ced17921bcc5e8800306e2160c028892b0eda390419d80b486e300644238e0d16c20dc45818b5f159a2c6c84c8ea90646314c29c40519792006c2c1892b1c824264995862900a2167c238848c88c7006c169801129f23d8c15e857b144642b48c541c580360714533410795f62d5c5b4938f15be041c5ce443b839e101c22343798b060b54771848d00cd0c7e012872b0036122418f864d0bb610ec2ac431f804a144c00d82d30e56122423d801906f22074234831f16d228545748e0d16ba2d845668371168a2c0c16a8b1b0d5a1c7440689c1137e33b465886f317a21f746a881411d222ffc07782150ff207cc3688a430d9e21443b684250cb631fc34b85d2863f009400d84890a2611a4169872b08f600641bc881d090a28845c98b0917162b4c7208aef1696208c590882f07e6009400d84890b060e5c18f8de32a050e5e3958807198621cc1cb431f8036009424484e70196160c2d184630e561aec6f18a09097e00740e7831e890b11a4012851300360b4c395848908f60de4242882e8a27006c15f837303a113ce2d98444863f032c2c1801b09121cac1f984e70b46143c028846d09920c7c097801101e21c2c4358215117e2ffc1ce826320e9139e395895112b62f444398bff072f45a410a8396897f160c4068d2f138218bc3158cb122d22a54140c281140d121600c8583090a12fc26b8ae7091a2c0416a806689af160c00c871d155e11c44e08ced179214bc6b28d6b186a167c771862f157512fe5868af31dc62d3a242ceff0d5a2d3c38e802d88e200b2234c01b004a0b4c395848908f60de44468a1d16922df4234447b86ba537c0248d1c88d3006c40e8615004a0de401e89f30912006453082d5104618e41f98d6707ab1cac4528cc3079b2f9c10a86d3072f07cc3fc437980361f043c2894681b3006c1b383cb01b24ecc39c40258476207401243438d7625aa17cc34f1efd0bde1a78ad685232b341a78ae8849302f466541fd83ee1b0205acb0316122b845628b0101963faa046c899003500965d5802503fa02341248291103e20bc4118b27003630841ae927f145a2d8c5cf8b9715ea02d42c186b3114a2334495899f1936235c4f082a316e61a0417b8ad90196336c5d9805107a90a8e32f904d208e2142124c025103e07f44178823011a2d8c2c182490522006484c8b2724fe2c3c5cf8b9706220fcc359890913820c9485a880d01de196c64f94248523006c1e58a84849320bc046881f104607f45b1858324fe2c3c5b98b9f172e2c9c16e83f30cbe2ed20fec1fd175508d61b9824883fb006c012949f0546006c012882f1046207c04681fd046a0ba400c8dad145a2d8c5878b9f164e160c1a18715238a0be437680bd01962b642f382911d96457217cc3f30dd22f440d58bff06f21ae435d821505f22a621a1cb63173e28b4374880d1fee26fc35c86bb17a22ffc10a87252326471417cc7e1096e028414e88ea846b08d401242a380360094a4f808d004a207c4178b6307ce208c5168b0f16e62e7c593823507e6197c1a182a3101a1c5417c89e310a21eb4384870b0926085471b8daf28050be6485886f17fe30e471b42a38686197c1f982d5138226fc5e4891912523594a6286f317a218f4287874110a21b641cb8a830f6a0e74551423595ea522c06c801a804b207c01241d9869e0ab456f4025971a00940ec808d00362d8c5cf86ad046a20ac1518af505ee359c23d42f7869e2b64156c1d723be1a02151c01b105e4f0c46383550b0602f40f980b5114a23345f38c9b054508d65cf86ad16c628b4419823515ea0ab423d85830cde46cc5e68ad916b62d44065880d138233b45e48cb11ad61f7476d817f1bfd0ab61a794df15b108d600d882f2786231c1aa8583017a07cc05a88a9046a26044a882a38d9e01443b6873882ff05fc31d4025804a4804415808d00362d8c5c68b0f172e2e7c151801915ea0b546b382ac85472c3c0468b6300360f2c41788230b062c9c0ca89c1278e0d9c1a4810315b204145a8402583b2023400d8a2d16c62e345878b9f0546006457a82d5055a160c2c2866f179a2d6c5a8880d08e227046768bc91962166c6b587dd148e29ac011802502fe349a156cb8d0d5a0f3423442a38d5a02345b1801b079620bc2c18823164e0b74454895101b20d9c18682ad0e7108d638a947116b5076640f8bab03b208d4046882f07ce208c9008a2d171a2dcc5cb8b9f07d62c9a0ecc235105602340ec80190545076611a882b011a006c41782f7161e07641a4810515b10bde415880d138233b400189bf0c7a271c5f6927f16c6) (ReplayFast.packedGroup 6 0x79c19d8a3f16923dec2c183591212369c3958e9317fe0f34480435981962f2465884311db50cee39484b10bc615f411c8e4f0b0618b4410421d802208740ba433596363834598421d80220c7c0f3833503fe087400c833b069b217449c433b8022408456e8b5501962abc4e08bc90386215a19ac011063e07fc10e81e70022006419a8ba515be2c5435682d500a2160c3378bcd271e112a19ac01910ba004451a8b13174650b456e82d5019601442c1866f179a2d5438e8aaf138233b45e48cb11ad61f7476d817f15290aae3378bcc843b00440f381ff02ea3edc0088c15002a087442e8011146a2e8c56e8b55069e032c38e8aaf01b227045958bc903861f9a0f3c011054600641558a5713e628744e78615144a29844bd8a7703ce1f04169872b128e3f443fe8a3b169215d40ea83331ab618e2199c3b909e5079e16a8a1d144a16044e7888d0076299c5be81e7125641fc427907c855700440ba801105560c7e5c8830590ba2e4a155c2a3055624e415182ab0f8221740088019060a0c6e7e88ad0860b004497c8b55254a27bc55742ab802207fc1558174857f21745b342ab80320afc42e8b93174a3bd456f8b150d5a0aaa15fc01116262e44a168add24da0aae16a8050854700448c48ad0850f20b401d427d8c6e009a139c01115a109c6024821f85a61cac68f421d90ba2e420ffcafb03bf004410e41c58b06434206cc6ad101a27046768cb10b360d6473840518196019a016c5b3003a073c221402586be00d200dca6711de2e84359833280230094008881d03fd00460128051002200b400d81c501b1006e00d84891fae012413841c5805a009400d8489002220bc40f881d003218545c98b15174a2d5c57d82d5069900b6012801b09120044028835d04fa207440f8b9d240218545bc8b9316ae1c5c4178589005a071410f8b68805b01445bc8589004a09f45ce849d0c2a2e940ef831502222bec4d9836111ea00b42d4898f069e1ec4083c6610009036640e8b78816b4804a238bc2805b00940ef858904fa2e7430a801b05a6044457d892b0ed222dc4e080ef093a20346e78b57069e1d0c56f82bf29f10046411802d004a006c244884704e60124138801900a2207c06c9099016a28645b68b0516e22c7476f8aeb168e2b3c1f9871d101a27044df8ced196224ac3798bd10fba35445ff8e9102820854057882f1d520f9c62981071a0222b4008902d16dd09c600d83cb19ea28cc4ff84e1039e28ac9118a02816b20bc32f8589103e009400d848900a2211c016827301b20b4c84c82870e5609c445b80b509260854386930f0f5a00440e790b518fe0f7c2bd8a23088909c684c801904e248e4590427185461ab4584827115a50a8e586827115ad02d684c80190b12045449580b524d10a1e90093891c7d09ce18d801a816b24244e08bff04e62032016c0d900360094169805106ba02d40ef881f04fa48042449447105e0f9c182802d17122dbc5918b4d0cbe087c1e082a305ae1cbc143421f866a006a016c0b501b2207c012827d00a2006c244882f060a0f9ca23920106ba211c15592090e5e1ebc10f833500590aae05a80d9103e009413e805100361224417830507ce511c90081df06ba0aac50c8b6d16e22c745a381a50eda0c7c57583358796040a18fc1ab06e2344c4c08eea855702d406c881f004a09f4028801b091220bc18283e7288e48040ef88f3169e2c645a58a1107d50a8e18283e724020b4c1e082d7050e07ac85a427da312006a0efc01b06ba0eec1fe8c64816b006c1ae80d9004a0b4c028881f104620bc8c49201091219342fd944721e207141e080b516de2c8c56a82d7069e0d820e2c01b07960cd205ac5a5288e480442383c1042602ac10a81c526f21ebc98d80b505ae0d820e2ce61132a2fb446b89c713ca203415181de81b3211c00d802500a2289440f8b7d055628742c081c514c209f4477848901b22d244f982d5119a326c5de89cf0637075c1ff85fe8557009400d881f16fa01445128823105e18e42c4865f038a29841f9827d11de1cac6a38019065610445df427d8dd209f20e2c01b004a207c8c481c484fb009440f81c484e30fcc5ec41e7944a273c07c82d5143a032c2c0892b100e41fc095895f10e6079c1f988a3003e0bf413e8268822b197c3b44051804a207408a805103ff006c39b881f0f2a305c1558462822b006c1e58367146633d44ff8a2b27662112083c01b0726288c17d851b03ee2aa2046d201146222344f98a3f143a2d2401e8a67139e23bc5d08719143e3c14065909d130226242c38585093630445fd8c9b149a1d7c3ae8edb03c6147c2c94051863e006c0128489020e014432685db04e243c42d88115011a345442941159dd20e6460c41078036075c15f83730bce40647c7918a80a3009400d8489063e207440f80512402045457d8b9316ae2da49c78adf173a511c083802b069e032c9e386430b0e27046768cb1063638ec4224051905e0144046801b06ba0c7c0128489103e0714a23920100920b4c0ff8ae91c1a2d745b08b5f05222c6c9e382d71382271c6768cb117da364c5268493042a174412a869903e61b442128c0c83ff006c169835d08760714244828718420cec00e846f0aea1ccc1bf81ff0d490cee00d835d1046160c24481c5288e480402482d30f5a004419d80b518b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b469786fb240205fc4148193278a006484c80b482ff220c6228825000a18b44318583288e34bc37d920102fe0a146928b2f03ae0a8c19e801905a634b2151c883104a31140028583288e18b4697817f10c61bec90082851a4a2cbc0eb80b505aa0b4c1b98d2d16010a162c18b4d16de11c46fa8c0705de49720bfcacb159e178456a40058022511c90088830b062d5497c8b9b17463b8c015816b16262b744af898f278a4a4c40c8b7725fe19840028842808700fc01a804302fe1c5c5fc8863167105fe01a882500861bec01f817e83cf0824911801c8327064c563417f988a220c2c1862d1a5e218c0bf81e7050a20344e08bc90a1e2a6a0f3cbf9159105fe5fc8b388087004401f8b9b0e2e004401a8043104a00fc90088830b0631144068051937e06aca61404380222fe45d6403580220c7c00881ff007e00d4a238051008605e43558ad110ba2d5c9c7817f13824f1c0ec801882ff33b45e4816b266234fc60785850ef620d40fb80230b4d010e008944717622d5497c8ad10086203424f833d0032019e0eb90d30d01010e0088b9b0d5628d44e089c719da32c40b58c37275e34fc2c185870b0a07dc0fc866f10d622240338add00864bcc2b484d480cf00442c18a35019625246ff852d02fd0146a23805102f21aac42e8b791dea2d5c9c7849d215600ac0b5895f131e270497a8c4f22b62a2a028c011176249b45aa92f917362ddc355816b12be263c69b88491a6500d6028806700222b441b9803480cf07fc0288285007e079c033428585824cb421b84531b062b8a0f3c01110ba2e7477a86ab278e270402c892b165a0b545688b1507fa2b8a033c01100a2019c19e8bad10ea00c402e94f680cf004401f8b9b0d561c5c5bb926d176201440ff93c71382271c2cd892b17da4cec03381e703321f1c18d41e785aa10a421b4067802207d4249843680a3130c0ff803f00ce01420bcc85d1739024671c889480cf00442f1857d00ce2ec45ce8adf069e032c9e389c113922f2467090350cde237c35380ef038204b2033c85d0022178c56e8b9b069e1c5c568806701b218a40488d2e81b3178c2be93290d5233fca81406780222e6c9e389c717da1aac38b8a3503ea2e8c24980d90b5a08e2028c01100ce2ec45ce8adf1dea1c5c355834f019634bc02893c70c6e0b6c4e08839214e32c44be830280cf21740088a3515ba49b45cd8b77069e032c38b86ab278e01444ee89c1137e272416c82db179218f467092a51aee11ac2ae886d11a6222c430804502f204ca02ac2d306ba10ec05587c70452339c3fd403f8022019c01f8a5713e6287402a8883104a20a40ba862d0b0600ec31c8b490742307c41d4055807e28744f9806700aa32945a494df14c20b5400885e714ae1cac6c781e727fe2df446f862d1e4102462c1885680ab004401f861514ae019c02a8285147e2d247db801914c20fb4008872b13e60b543e08a5703ae0b4c1b98ae30bfe40e448982c70ffa16cc04885690c72010402c8909126e0c8c2668215092625a2142c05500221f0418d421d8b02409c6e193a680ab0154151801883270e840d5939e80ab004401f8b7d0076287451285810c2a27cc4468a5700ce01545a482a314c20b5442f93a714ee18b40eb82d306e62b8c2ff8193058e44e41ea863880ab004430a8a570bfa011c2b6885f09de29da01fc01100ce01544418c45104a20a43e4833b02ea00fc5a28b5d16ce0f4c58d871d05ae01641b0890916b24f1433c85e706f62c0c2e983df075100fe033805502ea311419d8829104a220c2c1821d00222e44a168b2b007e2d5210ecc4506761f244148863043a2c8459b80592a1a270440687150e160b4c1b98ae3122633aa10ecc451106218c2c18175067620a4412872b151a426410e89c1155e2cbca8682d306e62b8c4899376843b016491c892a82eb1f2441287290bfa15f411087fd0fea0cb41498a2f0d3d01560088175043a019c02a81e78f821cac3ea8bf304d5015602a834d0439015600881ff06760874033812316ee2e449368fb716260b540f38b5525f21c74557925d1382271c6768bc919623eec4958c370b461abc06680c500aa008c0fc8fc1050a1b5210ec1ff0676019c10e8359060a019c0ff833b043a0d642f3872b29be133c6c793ff11be21745d28b570d5a135a1acc0110bce2e44a16872b29be133c6c78b1316aa4ffc77188de86770cec160421d843a0c14008821d0df607fc03381e70e560d64568885d05a60dcc5718ba51dea4e3c58a891307be16cc35682d507aa2cb21acc85d0029079e00881e700cd087600881ff00ce50b49368011043a2eb419dd189003108760088b91043a4be45aa871d084e2aba10ec01103cf10dc25784ef15a1019e00881e711063114412882900ce295c50e89cf007618e431680cb07422a4441d40678022079c3e48829188a019c5ae8b6705222c6c02c886313822cc44068fd10e3a2d12033c8830b061f244148825188a019c4318a8d0032426410e8ad315ae2b1456486ad1fa20de210ec58302da2c8459286ad00a1019e0088b91285a2b74595834f01960b5c03341e78022079c10e8a57111a27cc50e89cf0c2a0cec8108a3f1f6e0064530872b1f4a0854416863906b224245ff433b8022087430a8a1d13e6273c0658a5700760a8c530885f14ee0b5400c8b7d111a) (ReplayFast.packedGroup 6 0x7ac19141a38d3e3ddc35184b70af607542458f890b75042e00283730aa63f3c0238595296e042c23c801c82271cac87e87c11d7a1f545f991792a06044c2e941938e561db437d87c120d9063e99b9502829305244e68fd082ff15d40b8c1d5066505ae165801c829f15f439487f4811f2df46c488a8800b00145b18005011e2e32080c60f0fbd03ae19e90410031023e0088005011e209490f88291106160c6228b27173e0b5c35688a913a2023431693a2815b00442e5408f802200142e5408d80222ea202dcd4300b608fa032c21f009208b45e58407141d010e740818e80830bf4638883a807f0b4c7e8835d087602ac1148a051ed5009602d94f680430ff4a7b8fd105a60d7468b8cd5087633147b54005800a223401f88ef0d5628744f98021147e2d2438c8025008618540208019218216042c18a250cde46cc4e7834b14ee215c04640438022295c44188250b0618b401d8d248083004447787190d56295c51886150082161c2c28065011e07dc43880ad03f2010c31a8894815b0ec431b9008811f3aec6074065802228c452b86150082160c2c08a250cde16142c387190d56032c2cc89cf0c023aac53080650d9a2b445f392f303ae27642ba86a310762ac41c983a105a213cc31c4065819603343bd87791126008c459859b042e2424311832303460402020c7190d5605ac9d6828511523efc7bd8937131e18d44c0877b018a306c60781f70069009638c86ab143a01040128d890c29010640282ed05de3252012c0110e321aac50e880502d6263c60d893705aa298416b863914ae00946fa8c950eda00ec0f9885f14ee0ff45718054804b004416a8a6105b60b6440287190d56287452b8a31017a033406582f505e6273c6e28fbd0c6a275c01a877b005e42a47598a2480430044002888d007e23bc3558a1d13e6295c0108883104a18b401d8d89004a00644148639074227e441d80cb13ae273c9e28b34804b00444128d890076295c441862d0b0615f447786ab050a01040658025139e1c542fe8047104213da020c0111b12220c2c194f314ad0096441858311de1aac0628f69125d008601f800511de28744f9888d0c2a008419e8019004a01042c08583144a178c3378eaf0472237c75584a9095a273c075801d06963cb42028a768083004400c833d0d5628744f98a571152260403285730081019600886ab115223ec52b80651ef61b2442f830114ee0e4c1d082d308820ff431c4065817a032c4e785fd008e10dc2eb814f0926289407780e68083004452b8a1d0d5622a44a8804f11f627444c0892b131e006418a89f300823dec0328b11278200ba032c33d0d561d0ca7b8fd105a61db43d686cf1c3e0272020c01114ae28c406680cb1126245442f8352804b004450e8a57100a0b5c16c82db05da0bbc1758639004a1dec4fc8da6804b004447786ab14ae0a1c01289d7107618dc0138c24804b26144aa86d304fa1682010c011007e001444688ef0d5628744f98a57008200843bd83af03f20bec48088fb11fe2f9c45489d70da6165c41d402180220104002803f11de223450e80250c2a15f426186ab13e6295c5188ad110be53dc7e887ad00b6273c06580650bc605fc04785830cde4ca43538629156207043c48a67015a2404481899f193633845fe85a70266147401040ad819634c400f86c9148e169c444895b008a403a047c0cb11523dec47d86c91a6101960088a1d139e032c52b8a31144a160449588a9050a22ec4af8951009e224c01088d100ca4c3202dc2d306e60d02020c011000a00fc477888d143a009438a86ab13e6295c40282d705aa18e45308ad129ee0b4c1fe835d0682512c2208447139e01b41c981c10196023c020922f026618dc45d805b1962417a02dc01105b20b6c01382d514c20b5c31c8805098653dc16983fd06ba1db4a66944b088e02b44e7851b038222ec06580210265009600888ef13e6223452b805b004a2b440bf81710ef60ebc0fc82fb070630320bfc0110bc615f452b83b10c6e033414282fd0b0623fc33789d726521a9c41d8ab10eda00ec16881e082e300442f1857d09861aac52b8a3102e2160c337932d26521a9c4e786290382032c021859b003e22ec480813317ce4cc401040438b0e291c01388bf0b4e32449984025802222344f9805b11de1aac52b880505aa0b6416d8a6115a200944e780cb008605fc013897d0ef60ebc1818383125d05fe1d8863702fe168202dc01111de1aac52b8a250b022b4402d88a91302254447d8193050a24bc3bd8170850b0ec431b80cd1f6505c635588a912a223ec0c98981125e05c441b82b083270314783883905f905c635588a9130224bc0138835274d016e00886ab14ae28c416b82d505b20b6c31c8a6107fa016c235855d02e2015c3bd83af03f224bc7e2898b13ae21cc991883a82e311cc2358895004605c41d8863702ff256c4aa887313ae0c0c365883a82e322540118ef680b705c42c080cb008713a469d4005807e00145748b5d16be1c5c0218b6900b600445b3880d1382218c02c833480b72ba416080190e4e0a42021c011057d00d602d88bf129a21ac2b58465092e132a002c011007e00d44418c45104a160c9008005172218b437d80b51196275c41d83a1008502d662282d7008720a45904005807e00d40218c451106160ca238825000a)) (q (ReplayFast.packedGroup 6 0x193c0ea83b9031e1a8a089c1fd1351007e00a8005003e176c089863f02d719bc0bd8f771f4e093434f4113800a007c2ed8015000e21745ce8717174a2bec51c86fb24020b4c0b58909131e27040898b5723ca2b7c37185ff03ae105c571810b162a0e4c1ef8b2d022230b419180ef042e45740a680bd00de2ecc0208279135218c431988948227004400285db0b7a2e9457d8a390df63f44a7b802501461eb456f846109021bdc51b87a91302262c13c829717f621cc01f811917fa2c5408984fd05aa24c471c889282d7176c38b8a3919da266c02c8c0d0fba2cb40f981f702162b7c0cf8b571fa200fc3d68b1517fa0b5427e816a833f1c5c6768c0d03ee266c08c87dd18c635fc8f2816b138e0b6c1788c37006a18cc41d416b996226cc71c8aa881db176c61081ea814715f47e88dcd09a1007e00a800710ba2e7438b8ba515f61bec900800516f20f446088bd10c7a007c5ed80050c7e2de45ce8717174a2bec37d920119da01648928c0d165a11840f981f701462d5c633849d07c620643d986eb042a03b4085c5ff082e44e2076cb7905a62b7c055800106ba171c9f981a70cd9028e00880050bde15f47e894f7004a13442dd85631fca03b4260401f8e2e0f4431e8bfb1822162408c88a9079e0b5416c8b1507fa2b8c56f93cd278e33a44e08493093a33b45ab85ef043d001e0088015000a2be45cd8bb10b962b4400f80a30bb603645aa8007131e265c5f68cb11222271c8f28add0dc617fc5718b1307260f7c16a8c2d05fa03bc05e915c800f004400280150146215c5cd86ab0e2e001c3dd8f99013a124c10c823f1625001e0088005014603645aa801517361c5c3558c1b0e922be410d891902d6278c48589c30216479404e8add000e1b8c2ff841715c62c4c1c9913907be30b4595819f1c01086e00885db0d5628d448489c123ca2b7437185ff082e2b8c589839322720f7c16a8c2d16560c8c077821722ba02f417e88fb18c2086c454416b8022001405180d916aa00545cd87170d56306c3a48af9146a32c448c816b021624444e591e515ba1b8c2ff841716260e4c89c82d505f62cac49581f704372434700416b8e2e027410a816b000d042e0088cb119da001405180d916aa00545cd87170d56306c2ed874915f21eb4425829d0dd60854003807f16260b540a08c2d15ba03bc2ff8e2922b901fe00280d905a60d74371823f015601fc0f989b728523032003c8a1021631ac0038ea705aa086a14ec01109261bd411f91f9162508fe2ed85d12a0633fc8ef410b802232c467686ab0e2e28d443d88a1134e1574495912f135207dc3bf8c0c8147004400a8b9b16ee042c9e389bf0c7a38dc42b401f802200545cd8c8500222e8c00a8bb10c4a2b442e58b9b0e2e2be400281f50926042c0bd80a3003e278c4e193c6843f15f4a7b84d10eda209a051c5db053a07aa00fc717013a08540b584930bb6087c00f89091382028a10fc0110e2e20645aa857d29ee13443b68461224a4d7408c40a3802216f438b809d0d5628d443d88a11266044c5aa91e5092e2b7437185ff082e2b8c589839322720f7c70c88ad165626a40518bb28227130ca7b8113094a1db44c08503177105ee2ed8238803f00444cd85bd013a08540b5801f023220643b694f716a905ae008866510a20f7c1fd8d171625007e0088ced0fba32c43558a3510f62284472893302262d5424b855d125626a400f831d20761dc40bd88928227130ca7b844d1b7d042e0088493002a2e6c3558717000a4bfc2f7857d29ee13443b684610d9a2fd49e340d981b244f4a7b40e78bde3f4494c87c6815f1f1c3fa87f70aea05aa019c65b1f4d00560088015172221744318b93166e02445c640158022005400288250b962b443e08fb70e560b4c4a38fd112721ff451d878910ba044c2ba81d506662d54679871d101a26fc5e8843f24f1005600a8c450066218c0578613173e1ab44148b2700b224244e080e716b62032073cc4510522c9c16b8883000a1cc4143810b1a862dcc56c8b0f0b1203e40738c391a1102be546810901231cac3e4950d05a61ff46f18ce68067004400a942d175200444418005105251b43958a8d047e42642de8589043e24ac9f48909006626bc6f54033905242643958bf903c208543fc4015802200142e58ad10546217457d82d3002a1c745ab85ef0065005600a8b1505aa2e94158880d16ae005458a82d50e562e943568a39138226fc6768cb112562f443ee8a37211235fc22881f303ee1fe410a83230c460f7c0578ae310e2024456f42b18d5a397c0a48b790c7e3e8c1e842a380222b442e5800515f22ec4a16918916260b54151871d16aa397c0a4805b16ee18fc56e811581f20452151c0110b962b448c48bb115f20014151876d101a004457c8b1305aa1cac4e089bf19da24ac5e886cf03e60ac43fc82150456078431185db2a063c8a158c0111cbe05245bb85890c7d0a8e0088b1305aa0b4c395906d0ffe1eb471e87ed165633cc4068011138226fc49586f317a22144748865b01de16fc5bb8c0b0ba50a4616b890480a3004402842878cf236c213ec2212a1a449c9fd423f80221f245bb8c0b06f601c463490c926ed087e008872b0f92220c3fb814f0fea0b245aa857527f61c741b0801d037231a45bb41ebaa061742089c5db022507860088b13150e) (ReplayFast.packedGroup 6 0x3b607683fd087e12cc00742198216176c1698fd129ee1d0c9948cc52a0616cc15b821309e244e2109c3911e563fa20f5c2d50d563bb485a812b114a07e40fb83fb04d2267c08c4141800a176c003888d0d5627cc17880590742263c4f081410146039c2308629178a287a0a0c00705e227cc02c898f1b26124c526821513c2242416b85bd111a1aac5188a3f1032125c0ae8a6107e6050470c84e50396199415d415d800a176c16986e306ba01242e880ab2a0619dc2028f2d03d6084a073d3290afa3f443a1865b2a06177427282bd0895035e00388ef0c2a02b406b882d08a6001c51285890cbe1d2444686ab13e60bc451880050c720b5c02c83a124b222a4465898f11b226044e888fb12364cec60981f903ee039c31491031076186c30c87890ef205640ae8a5f08aa53dc6a988bf1f3216bc51f40e7800e0bc44f9863900b2257c5128453000a039c02f8a3e81af20b40038005015a036451f82d311de185422989f3111a0bc45188639074211a45308141139e105c1b9934315c611bc06b923300ba0ad20a0c05912122ffc10c86ab131e306c16b81410a7223942c7846511523efc47d8e39016911be003863905e227cc02c890914c23a4407783a1000a03642ed82d311de22340eb841706e63ddc571814d01ae19dc51d82b488d3001c17889f300b2263c00285db05a6223447786ab0dc608fc1ae8eaf09261f1c37e8215015601fc0f9881b1315114e2298149800e068c51280050c7e27cc8c4814914c2369c231c2d50e560b4c178805907e62424191832517ca085407789cf0ff217cc20b934320ae4572229c857000e068c002863f1b4e1136169800711de289453389f3111a0bc400280591212263c27c8a4d147e08542f780310e8633144e7833925ba29820d1c0050346007a19cc2d306ba5344a6680ab0672110421d811b223d05fe3e082d30e56251c3fe817f1475068e00285db0c7e19bc15582390346237a225c00f14c110fe4738c21277d10c64c28d7f0d9e1b3444a81f708ca26a42ae88ca8023004429544298022127a06bc01101ad0546008815082c700440b1442780221962212c0110a2d10460088bac880f00444ea4137802204da1b5c01106d50ffe0088c0a87db004497f41f5802207d2127c011049d0fae008886887bb004488a43db80222dd21ebc01127b5002e008800a87ab00445b543bf80220efa1e9c01108ed0f46008928e838700440e143cf80224be21e6c01124d90f2e0088fc287830044a2543bb802250b21dcc01124f10ea60088a868733004463e438380224eba1bfc011167d0de6008940486e300449cc435980222c1a1a9c01126390d0600886248677004494943358022487a199c01119e50c9e0088db2863f0044952431d80223db218dc01123d50c660088dea860700447f24301802228d217ac01117450bce0088b1285e3004452b42ef80222d02176c01115f10bae0088adc85b700445b342c980222e6a163c01117610afe0088b54856300445bb42a380220f7214ec01107ad093600883da843700443d441fd80222e420cfc011165502d63bd89a2800f001c5c68011000e2e446bd8007033e209400a9201016a2e240fe821b17f2506a10dc88306c22db20fec011002a067c0038aef172200144148b2100b2242433c85db18d2491c2e880ef03fa1f3c2908bf9154907f642d8dd907be30b4584419f8022001c18f416ba9ee44f407340558722371c2e9401f8c7e176c0b54007800e0054622801f17b6067c0038055188a016499f419f80aa02320c1c01105ae530a02ac015000e311400f8055033e060a0d3c5f90aea1a220cfcc4510522f6c02c818f90c62c5a0c1c01100aa001c4128005002a311400f871717462d040c186790bb631a441485d101de2cac24982d7072a063c484898f11fa1bac58982151d5e2e9c12d836a831f176c6768cb105fa02f47f485b70bd2192c2308459059e287c245876d21b1060e00886ab11062ddc2c48051278d01560088007104a001400a8c45003e1c5c441884700aa1bec5fc82d3031e19e42ed8829030617446818493033e263c37588b1042a1eb442d8a29227e3f9418c84f10f5215d464383c324c202aa0cfc6ab0e2e33b46318cb100b21b04753892b000644948978b1903ee16442308d7f10d616c445f8629076220ea0c7c01f17b62fe441286fb003e1aac38b888319da318c02c8003181a44940c7892b0b122dc45a38b1d033e042c567418f83ee07e441286fb11060b6c178883b269e18cc45f886b07c620a458c41138c5200c202ac007000a0054622801f0d561c5c9e3801117f22d544128ba3146a220c4e389bf00a22fb45e888050b1216442c7881916ee31a4414818301de2cac5898c2d114e0c9a00fcb97002231f400f89c117f2511c406401f80222e6c02c88291645001e056801115a2007c42b81fd15f6069c00f8007000a2f6c51c86ab0e2e33b46588059165a042c56f821b16f2176c06c818f16ae47946bf89c7137e30dc02a85730225015656f8e3920b20b540f980551629044e355889502263eec49582db0aba00d4232849709fe226a10dc21b278d044e4028112843726fc31e89c717da1aac38b82d30b1222a47dd8c4f279a0b5458a8ce906ba127421d8b570f8e3f420fec85d000d07ae1ae94d11b2a11020d3c007002a05e20c7c5db1476))) (q (q (ReplayFast.packedGroup 6 0x7c0128023173a2bec596811104e62da430a82c700b2270467c8b570e6a0e8406180e71dea2e9435988a9176623ec0658c1315be0b4c0f98fb08047007c012802305e228c44f988ef143a18e416b805912be263c4f0827301ae28fc0898a250b021274809828510ae299c01e8ba10d66334409588a9053e098c4a88a550132224a08ac73705a610ec02a411385e227cc31c805913c224241d082d7143a23bc01285bd10ae299c01e8ba10d66044c4288115139e032c17e89010a9223ea08ac66f03ae179c75586a314c22ac45ff873705a208541b9942e822719bc17883a105ae28c41fa83f307ee29848d989cf01960bf45d9890111f623fc2c28587133e31844eb82a10ebe1d7441d84fb04ce18dc4b540d785e20e8416b88ef0186039c5128a67007a16043598b351766275c065883b0226273a011c01f01ae045442e830105da0b2416d82bf05620f340cf83ed0e3620344e089c7137e2f2465889191ce230dc31e8d071d9e1ad435b92e7109a04d41ce863b0046093a09acecf05ae0c044c6813504f60e1a08ac0d7003e09cc012885d06020bb416482db079a067c16b80e706820bd435981ab114a254447d899f1d9e53dc3b6815f0ebe1d74322826300620dc428f863a81cf1cd42be878300aa05cc0e7867505a22ac435240d784e6077c01280c310ae007c42e82c905b60afc0cf834105ea1acc38d82d7101a27044e38cb117da1be410a80c30cde1cdc16980c703ae179c1b986a3285e2ac2063c04905d609640f98d30818719bc99480c30c8a057a061c66f265205cc1688ab0803f007c139408f85920afc158834118ce0bd2020c0611bae514200fc025003e1f9c020863905e227cc30a88ef144a016448489e10c7e023c42b8a6114ce139496e865b1eee273a020c025003e204c06182c705920afc1f6871b101a271c5f68d930081030e01287e7102621745ce8afb015f2d5c596871b17b9023e1698737082618fc409835d00b6075c0ea891c80b7149ca68844680ab1e0c057404190ae0bd2012c00713e60bc40128055008220a431c8059121220a431c8a77151a29844d78dec8083001c178805516220094412837f14ce27cc6c48883111a28c400288ef00b61c5438c8a3f0afa17bca65832d0d3e1a9ca77862904f20b3c3fe8cef0f5a007402081cd139d016e00380251b0a001c1788055162229dc012882506fe2df44f98d891106223400280591212016c5308d7907c203bc6348a25092216244e7808f1f7e2ecc2f989d108c202f46cb85ba80b7001c17889f300b2263c4468025104a2df41bf88ef00aa2c4453b8a671b12220c002805b147e206405f8a250b1212740478fbf1766201c7768f9913a24d3c23288f903f207dc1f280c2817f176c33c86891f063ab42aa8aa480b720941bf888305e21d0c2be85ef1b961a241968a250d3e1624314808f273d0156003802500aa02444774055883e001c012882516fa299c4f98d891106211c4468a3105e22fe44f68a3f14c2219438c89e713d636141d080591212263c40c93bb113a0fc43298323042e26a2012c0070c2a27cc002802504e6462453082d500b618e40bf810b032e2df40a489cf022a2892012c0d70e2a001c30a89f3111a0bc4518800511de1aac38c8a3f04e63f44a7b80250f5a1db44e780e714c20b540d9863902d6299c3f391f703d618a4881827900820ec402a8a250cbe162424888cb07f60fe44b68a9f0c31015688185ef00aa46b42d94041907601044eb89d9017e031c47f899f05f61f0c5fe41eb85a615f42f782190d3e331430241b393e60b54a7b876d1fa21eb4178805907420fcc48489e110a22f9432d8a251f4e007c06c86291332299a073d4f70eda3f443d682d3000e223435589f305e200141ae8021087618e43e382d700b20e8453389e101ce18a431f8cd513323702073c00705e227cc00280210c7201644f08fd106ba0b4c21d87c714ce17bc0738cc503273dac19c40218bde008206bc0d704e505066738c8e81af001c30a89f3000a02b422980d70282289402d81b314c20b5431c8589111a0bc40c9817f0216299c5be89cf09223bb4452884b07f607e40fb899f0ebe09a42808bfc836702b48c480d680b7001c0a08a252312298400382f113e6016448492dd139e001402d84628283001c0a08639032f001403885b30bb61cac8c48e5f021643f40cb826d0ba6192c327848b1f1216da0cbc72b05a6540c15a8d0a8283001c17889f300b2242400285db0e56462472f8a611d222ffc07782150ba61fe4a8194e51a324fa206bc0070c2a035c5d08a670076223447786ab015a114c4f980050282289432f8589032e18e40f58a611ae228fc2f787430041065e0038a250b12197c5d08a670076223447786ab13e628c416b844d24b204ac31488d911710506003861501ae2e84533803b111a23bc35580ad08a627cc1788a31000a176c0a086390216273c0768a6105aa06cc31491030c9e09e412b8a3f051a26744eb811912861d7441d84fd076222fc4768fc917e20fec0cb428d91fe38e4218425785a615f4a7b8743190e01541ef85b317e219dc10a926104ad015614683b7291a1a3c02a41b3800a176c7cf85b3000a176c7cf810b043203b4169826d2a060ad435481d5154a06ca15ac57b27f909b67cf86a30d3e07540e7857b003a44e4037826d00a9) (ReplayFast.packedGroup 6 0xbf408e890111f623fc533803b1742267c4eb86b30afe06aa066c2f107420b5c47786150e6a204c50e862d04e602be02a8a6700762e8400d86b3133100f600f8025007a02bc16382ed0592067c15f82d70e3609cc0b282b102960094066803d04e6065e39b8187a2060b44327815f1baa1ffc72c868d097a3e0a057c365007a21740578b9c826b2c8c38d8b18807b0334314801f004a15f439a8813007a04d4176815500aa09ca0aac19f05ae0b1c158865f05b60b2407382f50bfa1acc10e413586ca00f401288130e6a0334314801f10ba2cb40888b7916d20e844ac827315be4cb48728604807b009440980cd0c52007c09a8b9d15f62cb45b4858304e60b1c1d0881316d21cd402a8ba50d662ecc0d580cb13a22b7c41d932d0eda00f4a814135804a0334314801f10ba0bb40cf827310260b6c2c182d705921cd42be805505ea1acc0d58951274e168423080cb08360baa066c01f019a04d40ff815502ff21740b9c2c905620afc0b2c71b130e017a09ac27303fe033409a8155973a02bc1634135819a007c012885d0592067c15f82d70e3604d40a5c2db1fee1acc17a873700a904d616482bf0e360b5c2ed8fe90b623c347cf80bd1832121c0b4801d023a0b2c17a804100920bac8f289c1138e32c45f682ff149a1cdc9d2411d8f061f1c3b5826f2529033613980cd004a204c39a801f00aa00c40ff80e781ce0b1c089cb2d15be05b45b440e787ce038416b885d06020b2415882eb05b60d0417a865f01961acc8138bb3119642d4251839f073a25b43a0896481c321740cf40cd804a09cc054c5e30afa3b2434f81d52a06057c01ec2cb02e5007e3f380a90c2a27cc1788025003e1c7c31c82d7074204d40cc8113147e0384314863f0c8a28740af80e7144a3bc42c080c5019a09cc178863907420b5c51880c3007a299c41d89d713a2255476a88cb18c202641a140e795620bc402c890901ce1a5c42f87ff05a229da070c1350cea02a430a82f1003e03844e7811d0296007c054861501c2273c09a811d004a09cc33a80c302fd047633a82f113e618e402c890907420b5c012871f01ce176c50e80cb10be0bf453b88fb018646240e78c610d4a2984700857b07e605542fa85570c4d039e75788df199e2982070c0a9004a007c4f98135022609cc012871f01ce073407086750112030c57b857b02c9044e178863907420b5c15591b7144a2874089862912b20472089d1b7055619d430a82f10226052e42f8a77039e2d9209ac0a913e618e4012801f0e3e04d40a5864502be412c139414b803e38f405482f113e601644848615004a1c7c0a589cf030e298485c801d05e227cc02c8909004a1c7c5048a2525ba5194530414b8152007c71e82f113e601644848615004a1c7c07380e10296007485c8a61030f25cc5ff414b8aea19c457b8272826b38f4178863900b2242430a871f1e5228948b28a6125ba04764e78113832e09ca054c7e7015103ce11593a881af104c89c85fe815309cc08980a916f20b1c57d8b2d00b2257c48483a10222009400f871f01862e9406b8adf01e62d5c0328b1501f235846848b69042a05fc32d867514ca124c98740f396f20b1c02c895f11760e8451c857d236e2da477a80cb1faa256414282fd023a2ecc294862911f61ae435d806318c203cc4b540d78226009400f80c3174a02a45bc82c715f62cb402c89090742044451c871f0dd204d40cb8b691dea01945718b1507be29d47e682150ff207cc60988fb18c206ac1c386b90d76099447540a982260b1c57d8b2d00b224241d081111472009400f871f0dd20aac3378a0901ce012456f827308260b4c03289391bc6035c58a8ba5003a2da40e780cb152a23ec63081b30bb212dc2ab80a907be052c0da838714ea0284313826504ce23ac31485851f6502a622281bf030e02a4151822716a506ce38f8a091bc60074077870f042a34220a4c6350eea20ea089c1df003e044c13940e19bca18fc2f980610b6a3b0ca2880e1040d039e2f380e682270094061811310ba0c04158819f02920b6c0d982bf03d60bac03282f30666139c7e58371063e0e7c1ce846d0c7507ae42e80250226030c0cf814905b606cc1e680fc83c3361c6a6846d034103f615f819f05ae009406182f505620c0438f86bf00ca17fc179833307263f340f5890912be07847489013042a03f43fc81f3131a23ec63081ab0d721aec55141eb85ae32c448c94c51aca26341c3887704f646520d9c71f0afa1a2c937801d039e19d435286451562057c78b41978afa4cb401886750c8a2ac471e8cac82930ac4012871f1bca46dc31f814905d601944dd82f303aa4b74293890f11ae05fc32d867514ca38f400e8493281d05fe31f8de51376075429391b702cb26ec38f8de3003a059431385150ab6419422d41498c7e46dc38f81d71eee0184a5d94510a4e19d476184bb03da4c3a09ac63f0e3e3ddc03086752095044e01280c30e3e0aac337885d033e4624179811311f62f447488bff01de08542ec90ed08261fe425b85571c7a083410180a91562189a089c02523120bcc155871f01ae0b6c50482d31bc6007429081cf05d60f5c54a81f307261114039879081cf433c9ff88de81af19bc31f8f770bb63fa487e88df0d464ab40ea8aa081871c7c21c878312ea07ba00fc7e7003d008e2be85f0803f)) (q (ReplayFast.packedGroup 6 0xbc44f989cf143a28949608a608187031c42e884d05da0ac416d82eb05e60b5407c80cb130635147be862b12be235c5e489c9063e10a422884c908e902ce05980d7004902ce073806500ea007c05980c304e502ce04480b32132217404340c3804a00ac06180e72132007c03a806507ce1c7c11a85ff15c60e4c1ef80f1058e2bec5bc8b69162a2cb45d28b570c5a01644848a75042a1fe40f982fb11f6240c63081ab19364c2c13181e081e30094169871f06e613d457183df0bfe0e4c11a80c321320f9c37480f105e228c44f98a3f0c7228745128a6108ba299c02c862d1f9a24244af89e112ba2ffc7a188510d760a9c47540f1804a08d442e82db01fa0bb2073c273231200aa059c2c702262bea032c273004a01941c48025003e00ac03a9189021646dc05989f301e21852059d099004a00ac06180750dd2007c043885d14722bec5bc8b57162a2e9456f8b2d01ce162407c83ef00b20e84484895f0166342424a88eb0d7630ec81d410b8216030c21340c7818e217417682d505e5021e1638333018d0196012802b236e01d400f80871c7a379438f806505a626ec3fe864f03aa15d400e860502e208ac3519099261e15e42dc8a0b07be039c06389f301e318e4512846314c1039e1638afb27e6202459640c790ba0ac41758d2b05e5021e71e871f0e12021c2b08604810f17cc0eb90dd29b6021c2ba85c126e501d603a8272811327cc08e8638810f1c7c0ab86a280eb0094015801f007a015403a8087143a273c17889f302da0e2431c4087804a007c015803d00aa01d404382c715f62da456f816d07122cb2043c1df004a01541c4802500aa19ec05781cf033200f438f86bf01862174180819f057e0b6c17a808902be05bc04382eb23120ccc17980cb0b060b5c20f839709ce1ae435d85a10b4612fc31484c920ca04bc38580f1042a21c45ff88d3121e071c50b40878cf6021c38f85e721ba09ac3f28bf28113009402a80af0e3e00f442e82db0b06067c16b80c305ea0c04374807505d6032c044890913c201944a382d306660bcc3d68c2d06460e5c273885101e2085435c86bb0b42182406388eb11f60994630838e8113032c5e48cb10b4634d46984075815e021c38f91c504d5015638f8a09136900f638f8a09136a176c38f81cf0cf61a8c2e9910302ae06e49b9402b84e60224477861513e60bc4015801f004a00f4512865f021a28743168055147e21e406580d7139d015650e861513e6039c39a857d144a1624477861513e600c49968055080206dc4168a6700762e848fb86b30fea01740884055a65a00c42fe87350afa28942c486150cbe23bc02a860514ce00ec5d088170ac21acc0af805d09da0624230807513c221441ef811199aa0e441af826114c20b54095407585e228743168bc918c601d45c3410d805600941c48813021900f6044861513e600ac00f8025007a287406b80e7939e032c41680e185e240d44a88bfb0b0623bc5188a6700762e8435989f911521d741d783b105b204e201ec025003e00ac01e85db058a20b4070864f022103862ed82c501ce3fa47cf85b1003a16cc24382cb028605c464b82128113022413940238e6a15f42fe8023086e011c1b18563222e506403781d306f90336020864b10fd0226015801f004a022457d80cd07120b1c5ce80e116ae1c6c40689c1179204345b4862d01ae4dc2070cb790b120b1c39a881300aa2da45d2862d0d66035c9b8895111520b5420982d3162a44e41fe94c6819b02245ce8025003e00ac01e8b570e362bec16380cd16d218b42c18d2f01ae2b7a044c1df003e0224070817e821b104c41682d32272044432781d5201a0432088c41302be01bc1068dee821b0b4c39b8413003a26ec2ba8e5b215d0386015802507120382073c67b039e176c67186a329d2408a070c0890056007c012885d05920afc38d80cd05b6160c67c89c1138e2fb406b80490e6e0b4c02a82f51366293416a821505e60d7412e40cd8bb61cdc08582d3030e3e7c78685b502e212f465540898056007c012885d02d2009401e82b10cbe104ca7b80d705a644e40af81d5089211141ae83df064d00f605485e31026104c1698fd1084a0754a508170805709cc015863905e227cc02c895f11de185401e801f004a022451f823d039e19ec066811d0bce4bcc08686a30af60b4c0a68424819b19ec0e785db0199022631c82f113e60e8416b8089004a204c0578a1d144a18b44ac8023139d00ae139803d003e00940158b9d058e2bec596811100b20e844e080e119f22d5a070c2c7011215f440980af16d22de431689590be22b7a015c02b03bd02be0e7857d015d00ae01e801f004a1afc07082d70296217418082c905b6160c07382bf0e36059467c8ff70562270435b8bc90a1e00ac48b82ea805733e44e08cb1019600ac69882fd08da0a02073c14b10ba073c2be8735015e05540e7857d015e00c476486a501ce06f43c18ab282ab18a40aa81698f0653da0a5c1cf1026217416482bf02ca0ac41ff867b019b338c43f86a2815f19ec2f186a6807b00f431c8273004a007c4f982f107420b5c4778615019a28743168737015d047650e82f102da273a066c025003e27cc0668a3f05e201644af88ef0c2a08f4012801f13e6033430a81970bb60bc41d082d711de3fa42d88f0d1f3e02f424384bd02d2) (ReplayFast.packedGroup 6 0x1451f87190042299c27c9387131e1f9c02c8c58804328944f982f10aee257c02f8856800b00144f9801f139e0d2c53b82d3144a28c41788019067a05ac7e894f70bde1d0c0108a6718b20b5c1d0802b198a18a431f8cd50b12197c1ef895c8057007c19e801905a610ec0c94023804609ca012c1ff003e0d3c160802315be007c1a782c100a2008e169801f00322b8c2ff81d729a234a42ba8737000a17cca5086a900ba1fea007c01f003200944f9861504a627cc00f8019067a019c4e782d30876003c39b81150826008c01e802b009228749eb8e4b0196540c00e806f01c215d455890ae801f27cc00f833d0032019c47782f1000a2234076800f18b228fc02c8719131e01fc5338d93149a124c10a815c80ff007c00c833d00ce27cc002800f147e23bc44687190d560bc40768c5900b2263c60d83a105ae068c169843b14621f1c11f84931f3222c4375884b042a01fc4c08c6111522bb498581e31219009601281fe801f176c2be80d929ee003c01f84d10a7a0a5c10d4025803e0cf4012801900ce0d3c0ec805190ba0baa01ec57d0bc653dc007803f0dba1342015c73710262f7c342402584820062011c2250f19003e25484ad29a2003a00fc01f188a0094015802305e229dc01e8097042a20a431c8059121237b45468a60807b008c178802b1622007c412803b14ce31146c48a311106009447786b3007a28942c488a91196274447d899d005e20ec17d82fd023218a43188633017a204c51f849d0b6a17cc2d488b7139e03dc303875d0ec61ecc13d8ab6807b007c412802314ce0bc40158b11007631146c48883007a19e44148051018e42fc31680f11439014600f88830056008c01e88290152022201ec01f00460bc40158b1114ee209401d8a67188a36244418829278a18e453080c700b20f843168909067e39fc50e40238056007c4418025007a008c3e4809728de085424980cd0562162402882eb151a02cc1794051803e3114015803d004603341778829033e0e5441282f505620c040128097042a220c02891a105b60bcc20383191f9a0cdc48440cd803e02fe546805480c31f242be80d304424fea028c01f10520a7441280410049008e01e801f005631144128883004a008c17782b105ea060c16485890d6626cc02188a912120afc47d857d10260b6ca65832d00a20bac09b8f7508420ee2028c8130e6a15f42fe804719be1a7c88b81d30849008e015801f188a220c03080231052035a011c01f110600f403083e700562094011805110c60e644b78b3315fe2cbc35980758e361442028c01f105217f42be8023007a007c01586ff0cfa42fa011c03d0056007c622882511060094414802300a1018600f8c45005600f40128813104a220c414805190c60e644b78b33162e2cbc35982d700850106030804104ee440a01ec01f00563114012882900ea0bbc0c1819f072a00f43e4871f012e28241bd821519d61af448b81b906320bac634890924e60b6a01ec01f188a00ac03a82ef1052067c1ca8183104a0bd433c8883004a0b2435980bf05b6160c02881ab176633e447d80cb057e0bec17587352652337c0f9801103a600f205fc01f105219e401580251026176c05f85d1217e03345524075803e20a40158c451106009403a87c90e3e025c504837b19d606e448b8c6901ad01d600f88290cf200ac622888300ea039c85f80d701e3007c33c80251026542a073c01f1052311444180a901af218c5988b1702da2b22054c01f004a204c05f4075803e00ac9e2805590c6042201ec15f1c8601ba015c01f004a01d401e802b144a298404888830b1220945338055139e1a545fc8a3e80ab1cdc02a402b807a007c622802b056202a404882c881673fec1d440a99106060c41282f50d66010c5fc82be80871c6c1b0402b803e0244021803d00ea007c62288251106009439b8bf91052426402a80d700565114073405585a6202a021c025102600f403a841f003e3114412888300860154414909900562c8c5b78b0b169a2b5402c858901f222ec484895f1382171415288a3279a05dc406402ba13202a42c48b47163a00ac56740a9936624244af89c1101a1c6c5a38b010de22b2a02acb9516e22c345a7838515ad010e169873700c2010a01ec075003e31144128883108e20a4681803d01520bc4533803b0c7228741d0862d00aa031a054c03d003e31144128883004a02a402a80b305b60bd416482bf0b061acc0288cf880ab007c012950d00a9039e59186b301cd02a6441857d0152381461181d5084902ce00f8679248e02cc01e8075108e31146818829104a220c012873705a62fe460e8049046e09640f980d701e2511459140f18d66039c02c8c13138223ec40688a90e36479a073cb1b026a3fda06bcb2516c20a2451340c785e220ec4e88c6113b2267c31c8a61146223bc359811917022e642c8858f14c621b413386170719030e3be885b003a1eb40cc854a807b009400f8e270cf200f42ed92470ba202cc55287cf1f3e193c0af8a288167245c4624075803e1024414802505a60d742208447063606344dd406593420822015c0591382479200fc27301ce007c03a806507ce00ac01280c3058e185457d8b7916d22c5431680b3078a2b7c9b88b5701f2120c697895b0b8a230426382f88187039c0328075003e009435f80b30186)))) (q (q (q (ReplayFast.packedGroup 6 0x333203bc6ab26760c0401882eb1aee22843dd8f9910a2051c32d94f705ea42bc51d40578942223c4248f36808b001401981fd05921c5c00782c7015a20344e38bed008a019c0b94045800a0d54534863f10ae023c2f780b100f216d4036920e8067001400780ad10ba2e7451c8b79165a2e4c355871700662c5401f8adf126a041477a807516ad00fe16e80f9101a27044e389bf12562fb45e8863d0b1a162c5f28d09054a0fc410b88ad14961bdc53287b1031500ce002885d17262e7438b86ab165a003c5bc80ad06aa00cc77a8b69101a27044df8ced1792318c853892b23f64cc4235938f007e18a46c3804500ae1dec9af405792560b945e48a39023e10544648ade808b00143148ab1024209e437d8a93107500fe38b880d137e1aac8fd8a3908d6277c4678889138224ac172886d0c7a271c5f68c4f08e233b499889c919c2318c5e4841f00622b7c01f807700c6015c3bd83a3038e011441d859d0265018e45f8637023d00fe238846b000223947698045261100ce00280ad0e760d5418a885d17262e7438b86ab165a003c5bc8a39126a2b7c40689c1137e27246768c630c7a33840448589007e31049e6892b23f61bec5d28a3705ca30340f99215242e0c3c1c9864b017a20ec0318633124a1ecc0f2800116ae00cc6044089800a21745c98b9d0e2e003c5bc80ad126a2b7c40689c919c226fc31e89c717da270467686ab0c7e215c37d8ba5146e303423085b90b6202f42f78b57093a0f8c40c86eb1f32076c000812d0b8e0674336407f8cb62bda03cc0050bde04ea033c5ef134900fe002835514d21cec51d82d308760582007c00f007e09cc05680670592067c0fe82db05e61aac16e93c71382378400382f305ba07f416486ab05b60b1c18089c1137e33b44958bd117fe085c52388db00f20afc1c18d3f0506437a03cc00506ce19bc99494f700e32a3c5584067807e003c42e8b9d16d22cb45c98b150d560b749e389c11bc2001c42e8b2d007e2c5416e8b93173a1c5c3558a39001e2da40568273138226fc676892b17a2019c53a8217148e236c02c8b571a7e303c3bd90de80b302bc02c93951fa1019e4e38bed186e2e4c5ce86ab16d2270480d8ced0e2e28e41ef83f107de01645ab938f0a9625842a3807880b30014337932926922ac201fc005001e0164164819f03fa0b6c38b8273015a0d54033880d138233b40389125181a0f3c0f985e3007d01c600289c717da30dc4e08bc919da26fc1aa806705d607f416486ab058e0c0402e858300f647ec49582e509d20afc0e1838318360324141803480bb001c0fe82c90d560b1c1808037057e0e0c1418857068207d404e849703b6277c46d81fa80b309cc1828179001e0144056885d101a27044e38ced17da1aac169803d224a11849c785e3014501464159447184202bc53940418b0618b481a91fb0182047a01ec0050e760d5421d876d02c21bea01bc0050bc63abc1178238805700142ed8eb11d5e00aca6884050cee3e7c91f88530c96081490b402b800a1cec1aa85db1d624ce4a4e806d09e2214c3a59502801f00142ed8eb1004a003c13980ad06ce24d41698019246602ac15c8ceb2a0602bc6c89264804b001410582012206142200cc00505a624d41b385db269628cc641857b0c9613c44d581cf1f3e1fec7b580aa802b15345ce400f84e600142ed8eaf18420214a81801d0c9615bc34f400785d20016003800506b1001e002823b000e00640758005011a001c00c882510520014593840b0742003c5b9802516c6220c31680591382203438a803702da2b64513858912be28b45cf8015293e08d45878b510db200ac04c88bd029100de002895113a2353441d846106f100ae062858900b2257c1d082d717f6318445486b90d760684551877704c635cc2808760804b00644418005001e2dcc2c4800710522c9c205805912be242400a842d293e0cb4587802515b203e46ae8d0909261f32007c019000e20a40028b27081600544418679179a008c5b1816d001e2b62012d4db078636f2011c6790bb601c42e89291003a0b0c9224019800a02b200bc1ad002d001e00280070119003e00281d70bce0e9c00f800e800f00145cb8019000a2bd456c834f000e02b4441933f069e01640b689c116c6479400f8b50804320941884019800a02b4441802316e616240eb8a2d172e2bd41b9802100322c3c00382d5004a50f45a8880d1382271c4df805917da18f45938c411a6e100c73e865b244e0c82012c373003e0542010c005015a0f6c20488291a5a477c22182cd27f60cb40104023800a2bd40568829164e01644e093c50032001c01b86790bce437429b837300460544a1e880c8047007ca1d402182020a8a00fc5ef09b1003e1b981d70e7a051425c4005803e00140078411004229dc28c83d88043007c007801905360012007c01f00324624002c01f003200144418825188a20a40078411058231b453b8b11053a28c46c48a67007618e41a586b300b2273c4c78163278a28fc512849d0b1206ac46588a51302274448d899d005e20ec1f28423008218cc0e58291111a204453d875908ca115a007c005003e27b400c4005803e006419e802513e6008c4e7834b14ee0b4c002811508261cdc556815f07820754a688d290891001601289f3003e008c0078a2511de1854178888d0d56) (ReplayFast.packedGroup 6 0x2d8c58782dd000a220c2c18825173e1acc4548951258a004a01fc00506aa01f4654402183ae179c1d3401f8012010400b80990006220c5cb8b2716c62c3c5a8858319f20b7401089c0801f01040078612802f00140eb83690812259c696400f808220ac0018009001e010441580030012220c5c68b97164e2d8c58786ab0389003e002888306aa10244128967066a11041c98b630c5a2034660883a80070104001861280174b6c0024003800a01040048003172e39a4007880d1382271c5f6800b1946209410a8b9f24321eb44a9400f803e000a005c00500f2220c5938b0f05ba003c107836706220c3c2c48b730cf2176c948910880070024020882b0086002c001880c801700144418b8d172e2c9c5878b5105ba103c5b985db18d20e9c948800b002e4dec2924003800a17bc0828041105627046768003138e2fb40048847171a2e5c5938b0f15b21aac01f8b730cf246b42e8913f092636ac42d4043800a20ac1aa8409194632a44128a6912ce111c10a80ef066a4804a66844103820f1c5cb8b8d15b202c45a8880d1382271c4e48ced17da338489286fd098a04c2020c04100860bbc1648009104a0bd4359819f110601dc06a873701960bcc20382dd01b20afc38d80df01ae0d8415840d78cf242fc06b40dfa31e0b6a06cc2eb1106034c24882b081ab0bac177882505ea0c0444181fd0e2e0354069836b057e0b741f0880d1382271c4df89b31d522fb45e885911032036206ac1fd0e2e0bac41282f50d660c0442382b1026e00fc1794077800a01041648009104a0bd4359888306da01dc157820f0e6e061406582bf01be0c4c50d82db05e60efc06a4077808601041648009104a0bd4359819f110607f403b82f305ba011c15f840f0562033416d80d58b0640dc67c4047800a0db42be87430bfa10dc02394cb09ee1164a10832d29de53ea03bc00503fa1c5c1b6882505ea1acc44180b3278a035416d83e7057e0f3c1978cf880870104004819f000a0b248b682f305ba01fc175882505ea1acc180888307662fe4a0d82bf00860ac440686791382271c4df924713663aa45f68bd10b22206403b80d985ba29d419280f511590266082800480ab03e4049404181320104065805480cb069c03240d7800a176c2e88eb102be51aa069c679015e123a065cd230009030e62f80048153472c0024099800a0ecc020407787be030a020c077008235ec38b8398808301dc1cc8009104a01dc37d809901520024441880d138226fc6768bc918c6000c0c78863166e2b2459883d126be0102057c25b0bc63aba054c93d01320024412807724021bec44180d3015202bc06b83e70195035e33c90bf01ad02be67680af031e0b744318ee71255035e33c8825110615f49948cdf002228bc0e681e681a7318c5e48ced0df6220c9e283e71256063c1718863166e2cc41e89125266240d43c5883a819b001405985f30cf240c42e890bf1831032e495818f05ba3562059c00501c6496c65e829522c102664068009104a1bec900807700f2220c42389c1138e33b46318bed000602cc02480c5018e032c431809915fd032e57e8b1d1632162403a40c798c633b441286fb018e07cc6068d7a818f00141478357258e0c3c1c9831d01ca37e441d806f0c5250846ca86a5048e08a43f493fa818b19e42ed8c690ba20b9c8cd81b909664dec0cd81408167001403c88470afa17bca65832d1f4e53bca3486a70c52082c77c81ad10760d4c634886307962c5c04ccb33007e2b2203cc8f1000901de0048079000a01dc00488252402220c04c8b2316be160c8b690d11615026600488250df601dc04c40af960634fc580409980122034002807f17f20b4c1b3916d104a480444189c1138e26fc6768bed0c7a02a460681f30156085437c87ad10fa02649cd924706f6196c1f3918725be0b7445440a996422c248708b5c8133001443e823680ff0014169836703ae2b8c3df887480ef002403c8009104a01dc90080091646220c4f68b0b101a0b744e0892b0b122dbc2198018801700141b4800a80ef002403b807997f2511a03bc80d000a00244f682d306ce209490086fb110627044df8ced17a201dc03c89350112440c03f82dd14ea0c94495821501de16240558c6911022db2044c00506ce224203cc0050012209437d920100ee270467680031336246463189ed1106211c1ef8a33072620ec314893517f2006403c807f05ba0fc44958ea7008616443058b6d16e21d8c606811903ba2a8a03fc1271f2a4a2a03ccb01168e00fc5654077800a271c5f689c119da0b4c1b38b21126a2fe46068049163207cc12a82150dfa124c24e8b1d0cf23e0a004c00904e5014e0298004801301dc004808c80ef21745d58009800a0ecc004406b827e189a02bd017000900ce002835500d60754322949d0a4e5342007ccb9000900261398005001e00cc164819f058e07f415886ab0e2e0024179808d008a0bac49a8105079a01d415f404598564b72004c005006607f416487170d56003c15882c7033e0c041aa804505b60f3440689c1138e26fc5e48929133624ac5f686f30c7a47ec172933b015a1cec02b800910e221b44a289f500ee197c03d88510f761ebc450850702b6188203bc00505920ac4355933b060221b44fa8009128a21c41e68079024201dc03f833a80f30d0417a8a5504ca)) (q (ReplayFast.packedGroup 6 0x10749118a3b10ba2e745968b1516f22d5c77a92b71749000600283b305a60144001833d007a10ec007805510ba2e7451c8b2d16f22e4c56f86ab0b121c5c0008b690c5a34945ab8fd129ee1eb43e38ba5060601ac665851b00c6257c4c793cd0dee1be410a80ab03e63bb436782e505c626045258bfb04ca1d7a035c0bd20864d6481a89f9014225441d289248003001456f8b9d07662e4c38b85890d5628e439d833d134a29a404285ef0a362d5c24e80011a66427c6b893a1132a119432e82e505c624ec46b886d1086252c094856b09a500060028b9d093a2b7c1d98b930e2e1624169833d0f5a1fec51d8ba50f621ecc000893712be4f340c088428003127438b86ab19da24ac36783e305c607cc000836f01550156002800f07660b4c01e8051020a24d41f3885d173a2e4c5ab80b716d1003e00283b305a600f40288003067a03b442e8b9d16f22e4c56f86ab0e2e003c77a8b6900aa2d5c9c78df5214e04944af92f480ab0014001833d29ee01c4002805110ba0b4c001833d08763f443e38ba50f5a53dc1d9803d173a2de45c9800f16d23bd40768adf0e2e1aac5968a3900b6015428d853d0a66018c4c780a30df21a4c10a86271b423282031cbc91336429c495875f08d60b94171826310d6018a007c0050e2e1aac001833d01da0b4c21d873b0c7e2694007808500b61a4c5ab849d01f6260460886f70f5a1fec29e853300d616e207dc003067a1c5c8928c0d08c207cc2dc80ab027e08a43aa862681ef1aac4e089c719da2fb460682f70df90156019805481db001416981d710ea016c320915480a3000c19e80510176035a06dcb0306922b3200cc00501760b4c2ed8eb1004a0064055923319d6073c6718084817700142f381d715c621d405d81bd083a45542bd93131f1d035e42e9050817f19bc2ed863f02f64ca47cf8c190b6102ee002843d10e9014600283b305a6000c19e802b007a10ec0288c2114e621745ce8b9316d24e3c5ab86ab0d9a262464d808b0b0602de3168d248117001461080092a060ab40158033010e18a432082491db5021e002803305a6016c02a850b0c4e02dc84a8061a0e210bc639405597ae0012009cac706922bf2007c005010a191c1698743090216e42d8800f06120c1c05584e3044a0204286845e801f00140428647090216e4045850d1842117c2538d2129a2377c00e4009800a4efc690400380120234002800f1106002400982b10b12000c0cf87c900aa0afc0488061012e1c7ca37821509262a341798319121e235c6ae941705d50186412888303fa0eec38e836105ba2a341794055904a220c2c4808705de01840ba83bb00820bac02a82f2810f1ca43e4950d029e381c89389f680270024009808c808b0014392844e8027003c00188250012067c38982bf008a0bbc00980bf05e60b7444181fd07761c7440689c1137e24ac5e8858311fa39fc16d404580060244007c009033e000c0568273058e02ec00780d5000a001c15882bf060207f438e880d138226fc5e48bd123120bcc16e80451d220bac07d893505b60f341e7892b1a9a168c52d817d0e05003e13980ad000603540028009017602b41398003001e0f3415882c7033e350c1798333020a0b74175808720fe215c1dd40bb801209cc056819f000602ec17980d51eca0afc16381fd0e3a20344e089bf19da2f445ff8215000a0afc0fe871d0e560d9c3968fa523b607cc17a804901ae0faa05dcf65055a09c2009c0050f921c7c955946f2916083ca36842d02be01cc06d91788013001400180090026218c0e481088047059c05d85150c4e4fdc2e781bb2815004e0028009000603b401180ad11062d8c07880f7072627e405e801281ef2a1400240f198ae0012076c00301aa0022011c0030046002206ac0050e3e113a011c0ff0009002600480230c2502fe3e4823280ef218c5978b3716624a0c57f40238006035405f800981aa01dc0048003004603c45ad80ed11062d6c37d914901eb2e7c5a88b8d16c64a0c58740f181aa024400140ed81aa220c03b86fb00122c6458d8b21101a18b4a514023801203b45ad80d5110601dc0018023229220344e08b27171a2dcc2c481948047002407680d50046000a076c0d501ce000a075c633239d039e00280831a1d035606a80ac81c3021400240d581aa09ca06fcb2f0e3a2cda06ac0770012035442e8b9316ae4e3c38e920b155d03669c78a3681af0014041836703a1035600280030e560b4c04187ff26de07c203bc34d000500260048613000a000c1ad800500ee220c004800301aa035c5938825173e1bec5c68b63161e1ab42c1862d05ba23344548c9b13a240d41b38ac11075035e00285ed00da021206acd57000901de0568009800a000c394857d001201dc41287c900c208840d8814f0ffa355c0ba832d27f60a4ca778419035e28bc5b24077801209ca021d0a300090106002822d06ae2cf2004c57d000600243e4827c80130014001800f001204147b2885d165a2de477a8adf162a01041ad8b928083001416e8041174a1ab483f83671fa20b4c1ef90551c7901060078b690f82215c644814f0c5a20344ee876d24ba27044df80c90182318c8fd935f004d00fe0e7867516c9007e0028fd1139a33d2007c005010653da004cd430007010404680410c2600240208003001e007c01f8b97164e) (ReplayFast.packedGroup 6 0xc009801700ba30141bb8883067a00e4024838b0e3a218c5468ac9167200240638b33126e257c4c785891a66126424e8843279a1ecc0c04039800a000c00b801300020ddc147857d29de4d8414c8ef8802f004c1ac801700be000a010c62d0b0603ac41d8393074600e417282e30042009c75c896c8073001477688a903e62544946831280430e8c17282e30702029c8ab40178006005c0098021011e01840008883104a314437d803900ee063a01cc005002e0084001801300c21bec628808f01c617cc8b085b50b6e35f43148461072620ec4eb89852516287ca2c40218006004c00b8cb5008e000200bc01700260d6200bc00509ba23c400b800111060f9c18a812300060cf44128a8d2402511c01081fd05b60afc15882c9079e1274383895f131e0cec24c81070b890086009800111061bec1cc8863166e2ccc59883d121362cba00bc0130002058c1ac4013800a000c00b802100c6000c00b80211dde00040018021002e495444180990026036c3168583104a02445fc86fb00e234940508aca804301e4046807d008a00140098001110601e4082801700fa01cc01083e702462e5c5938b63161e2d445b9862d05ba127401c893712be263c36c849904964eec8c04039800a083c1888095007101ce002820f020a1c54a1e8bbb0dc201cc60083d30a7a12d48aa806f11d20b342068d8a80fb0014082807916b6004c00b80011106209419a80f5164d01e603f80008027001400b800300260614031c3b31ddd004e00b80010006004c07380628027005c001801300c701e47774013802e0004001833d00f201c4009925500c62fe4024808900fa049c002910314d2021401288530f42088c196407d8002220c001834905ba2b2c2078ace80c700140018001067a29a4042806d0bb619e44294017800a0004001833d1952005c040807d000a00048b6808d000a0204000888301520f9c00b914922da20ac651821523a610245cb8b2707b64fec5cf8a2d171a2d8c56c833524021eb490c862d131e216423980628153001c002800123a632a4001833d081224fc3438825066245248b680811106178c4a987ad172e2c9c5cf8a2d171a2d8c0d28b5081030014000801700060cf4204893f194632a404280a926ca33ec18b80810b56090c08b843b21e502a600280a9000245248b6882b010a01b4001833d14d2328c10a8ca901de220c5cb83db16e602c490085891d2e3f8a054c0050002102423e4017800227b400b40a58bb64212009c0130005000600080ac812b0f4c3c74001800209ca047c27f01bd000604a808f0002000c19e80a320a2217404c40a3800a0b4c3958105126a2b8c43a91550af638b49d58e3d037a2bda050c34916010256002800100060cf439580d505a602547b2804909c203cc12f87fd0ffe540c3e08e3d0606321ca39409985e60d241754095811e000c19e80ba811f09cc8c48001800209ca030c2ef068e0bca02fc33d015101765698351166d014656a8351167100ce00288f10bde04ec7588225040202c416780aa8013001447885db1d5e3ac4012830b049a0b3c055822504521a12000c005000e000c19e800106020b240cf82c700a20bac1a482f3076607f438b86ab012a0afc03082db079e002415883cd07da00cc02f865f12be2f8481380a519da18ac1718aba806700141e682b105b60b4c21d873b05d60afc16483b303fa1aac38b8301006600d417a8341011e028472993a1131e1dcc32d82e505c62f2457b8629023d00d63e38a3b0ff5002600283b305920b1c15f806105b60f3c169843b0e7607f435582eb033e0c0461095030012150c02e858301320bd41a081a50ee61dc401a88b1149a125c10a80ab03e60e0c6e289810c5e04f201ac5830d56263c4ca8bc9125624ec0e182e505c6032401a40998f8e1fec3b68a3b1b32349202ec00505920b1c03082db076607f40cf808b10ae25444ab82f518222f9c02e8a1e80c30014169843b0e7600ac04282b100b64e1c17a87c70f0e1fea02dc005010a192c4d2802b05a610ec02d86930132373c00e850b0c4e04fc03040998236368487992ad0a62189a04ac00500020b24001805105d60ecc0fe86ab0e2e0d2417982d3058e067c180833d087653dc7e8876d0f5a1f1c17a830300ce0b6c04c82b1079a028446a865f09422a3c037851b012a257c4c789e10146413204ac99b1366250c66d82e505c6098c04a834481431aac05b86670cd202844c788b1013a085405581f31dda303417282e313022fec0a340a199da2fa405040b78d56352c25184a10142257c4c789e10b86028e04e87a510a10286676899b12561b343ae82e505c60aa204ccc2114e5019e033800480a3001400082c7033e0b24001833d01320afc38d805105e60b741d981fd0d5624d405d82b1079a0fb445b88492741014600280010592000c19e819f01320afc38d82c7126a0ab407682db05620f341f6805f0cbe257c4b18ced179230dc5f68d071d12001400382bf05920c041d981fd079e1aac0528aba801f19c406e40018006000406b8005001e00041d98051020a21745ce8b2d162a2de45c98b5705ba103a007c0010006003c06b407195aa0d24585406b800a45549a58cf524660af44074055800a17bc0a994f6801f0014000805100060cf4082893515c621d41e491550c8215ec57b865b0cea))) (q (q (ReplayFast.packedGroup 6 0x209453386b318d203bc00a80d3147e019438c8a6106ee03145f788fc802b001c33c85db01ba214c414800f00c6245c06682510a4602246758208801f037c001800111de001c412803b1106003c00a8a1d0c5a2fe4122401581ca00040078a25000e27b453089cf01f2220c2c4882514ce23bc5fc8a3f0b5213ac02f84030201003e00180010026223420f88ef000e209453386b30076220c423882913da18e40078a1d0b0618b45c0895113a203ac41d83a310ca01ec44989e8801f001c2ed867901c203740368852800f00041ea80df04e600044468007001e000c000805f0c2a23bc41680770bfe0404533803b174207544e783df07fa16cc5308015143a18b42c1801b0032289432f809b10a1006e0008210803319dc01c94f701d24ca4643807e802b000406d80750162176c51f8a250e324e1a007c0010026000c003800f143a160c316863911de2234355861500720b4c00a8a250cbe2f8400c8a3f007a10ec7e887ad0f8e137c533801b14a60b94171895113a221c4027883b01d60e8c44a40158006000450e85830c5a223430a801509d6006432d801d1fa253dc994853f00d500760008a1d275a28fa00cc0010006004c2c1888d0d5613ac465896d0c5a18e41958f8b0f5a1ee43dd815902b63f444728a3f016a1c646034015800600041698039143a223401e843b184229cc067400f8002001c30a800f144a197c2c480e511de2234355837500020b4c01c80f501e610ec033807d147e00d438c810f14cd003e01580390031001e3f380010c2a18e40078a6107e613ac00a8a1d11de2234355885714ce00ec5d0801d144a2cd42c0899d13c62e0409590b50eba2604131826704ca199c52a88dd125a001c13a86d2803b000400180130c2a215c5d0803b14ce00e400784eb14c2005450e88ef111a1aac05d866f00b228fc5a480490e32427407f8fbf12c2126c24b8587130230445fd8a4d1c321d7410a8871015225045588505215e4c0a007c001002a23bc30a885700762e840008a1d111a00dc51290a1147e014c610807305a610ec076800f010e0072029d4f700e6035c5584037800201cc50e888d0d5600dc51f8b490e32249c04540158fce000405f8a2501ca18fc30a88ef0c72005453084eb10ae299c5d0805309ca278c44f8055147d014e000801314ce273c51280f9111a1854477865b0cce19a47d38a3f09f216a44cb858b0b1a244445690c6802b0394039805a80270004518400385e20006009808d000220a4139800100f2004c000801500be000c0fe871d003e0afa009c001105202b400088290026000441482730006014c42e85cc80a7000400a802580be007a00ac001105209cc0128014808b01c402b4015800220a4022885d002a000a022c00303fa1c5c1644003800220a4001402580f20002001c0030027000403c8272801b176c06e80a48013011439b80531806057c038808e800700044148273001a02340098009001a009416d80030b060eec000805f03fa00e400f80fb00c20afc3b690048013000402f809f01720034164809f00260bd41638341004a07f40048099278e27044e38ced17da027410a803905a602ac0f983eb09d2303204fc00d011900960068025011901d607180e10c96040a012c001105209cc03a8001004a20a41394025800220a4001800d05920b1c000805f001200e406d80d1020201f405883fd004a0afc04c816507fd00360008829001a217413980ad0026000c03a8b690b062da45c98ba50d5a000402f8039003e02dc5ab40758002017c026c08301f500360858273001a0024000805f0072383406c801324022174056807702023bd45c98a39173a2b7c5bc8ba505a607041fe8b1520a203e49e38075137e272404f8b5717a218f4670804d0e8604c410a8e5481b30004006803900be002400986fb10ba02b40808b93173a0b4c1fe9051101a270407b8ced092603642f1821e801b042c13980011052004c900800101fa02f406881f300be0424083800910ba02b4080807717262b7c5bc83fd03821b3c58a905113123384006410982160004139803901a201f4084410b90520002084c5db0049041e00986fa801300044148008800b0a3c00241058a4a0012081c7a100090406519800481ff138400240fd8856001207dc1f1000903d639d800481e7269400240e5926a0012071cbeb0009037e1d9800481a3034400240dd9d620012041c0830009036e1de800481af2a3c00240c7a842001205bc103000902a69ab800481434b1c0024095a07e0012047d03d000902261458004810b453c0024081a2aa001203fd08d000901f6534800480f330c4002407799ea0012039c355000901c6072800480c7038c0024007800e07ea030c30d0009017e1da800480bb0f1c002405184160012022c20f000900e61b3800480430d5c002401786d20012004c273000220a400480ac802720b40004009800a00041b483b510e9000e3f380018006004c00b83770012000406586128003004c004800106b1002600b801300060bbc1a882ea8003000441280030026005c02e837711061bec00480210716218c5468b3107a23ad459c4021800a000400980170012209437d800300ba3014356837711060cf46ab80510e2e034c1f3818f10c6283459883d1166608c4010839313ae27e44c280bd03d24222004c001104a) (ReplayFast.packedGroup 5 0x10c022806f002a29dc0069103144a003c2c4800b0f9220a4a378639151a29848b080dd0b72273c45585790cb642fa007c009000a1c7c0219103001a37940378045236e003c2dc847f1a72008a007c00505660026002800b28da00040078a61001620945be80050f92220c00489cf002a29dc1bb88290c7213ac1f08491144a0a1c2ed8c6906f64df408240158016039c002400f80162a34002400b84e6002c02f804d0009002e13980050e560b4c8c4808320da1ffc2bd806a801317cc002800902ea1f24031872b28da041493a85b6801303941394007a312001600088ef000e220c4128a670076003c00a8a25001200144e78d850006004c0008a1d0c5a162453b86b3073600bc4fc89d713b227444ed80c90182255443788cb133e24940d48c4105c61ecc233804b04c6140c3b1400581860012004c001003229840028007110600545128589001e29dc477882514ce1acc00589cf06ee03e404980090c7100660658005800600040098007110600545128589001e29dc477882514ce1acc01d888d000a28743168245008e273c00c8a6106ee03e400d82e105be00744eb8955121621bc537859f1a8a4174620802908d60fa200ec0010026000c50e862d0b1229dc01783ab075a108405380271e8e25445fd8bd10c7a2ff49de8328803700040018a1d144a29dc59a849113ae108401740198002000c0038005002a209401d88ef110628743168245001e1d0c2be8dcb065a29dc41480210c720e6c4fc80bd012a018402883dd267a0932002c001000e001453088ef104a299c3598883002a28942c4800f14ee002c1bb89cf01f2024c6c240058006000400388250076220c4778a67001e29dc41486390736006441d89d9133e046400589cf002a28944ed81a9111a16244e891fb13ae264418a80052206192c02882cf010a436451f8719093a33a200cc629000b00040038825105218e418a800b139e0054512800f14ee00ec533888311de00840028033147e012400c81f3014202540c882471bf2093442d86a50fd2031a00cc0010006127444687190b121acc8448eed1302262c1718c1103522064674400b8002000c0038883002a28942c4800f14ee23bc4128a670d6600ec0598829170218e44e8839b107618a400540158002000c003800f14ee23bc4128a670d6600ec44188290c720e6c00c8015143a00bc2c189d101962e0200ac019000e20a433c800f102600342ed801500ca01a43cc85d1217e10d200cc0030002003c53b8007105218e41cd867911de209453386b30076220c4468019143a00bc2c1862d13a22e049e280af003500660008007105218e40078a7711de)) (q (ReplayFast.packedGroup 4 0x242c0078a61095637b2007c005151a0036139800b800a0354003c0030002002450e800b0b06001c0068a77001e2094414803b16fa18e4275839b1fe600ba007c273001b0004002800d01221852006c003000200340048a1d001618b400780010016004c512865f000e002450e8583000a00545be8011004a0dd2008c003000200545be857d000a1ca40058013144a197c0038009143a18b400b80310bfa0044989821d145e13ac67e805f0059005600287c11fa1004e0008003001a002450e800b0c5a00147b2800f96923d1c4aa89d710760e4c002872b00720b4c43a80770092073c07f8e3d0ff900360018001002620dc004800506fe1f043b6814f1692001c4128615111a1de43bd8a61143a002c3168583105a18e42758f47274e254435786b118c2297c7004007800600040048a1d001618b40038a77001a003c5a48f4712aa275c017839b1b0a09ca007c0410009003600080051f6e0dfa005c88304e6002c006800f00920024002872b00720b4c07f80c70ffa2ac401f8e3c801f001442b800d0016002400f8fd129ee017471e8a2f007d00360058005002e028a005c0051eca002c024866f0e5600e416980ff018e1ffc3fe8ab11c7a073c832400b8cde005c0eb85e725e61a8c2bd8ab101020b449a0400980020014004871f1bca) (ReplayFast.packedGroup 1 0x6000411d4003800600040028009000e1c7c0058a77001a03c404b8829042a18e41cd802f13ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h84 h112 h122 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2926 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z873 84),Z3907,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1563,Z2269⟩,⟨⟨(R u71 Z308 71),Z3335,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z3978,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1730,Z2419⟩,⟨⟨Z496,Z3568,Z496,Z496⟩,⟨(R Z1294 u58 58),Z4065,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1866,(R Z2620 u59 59)⟩,⟨⟨Z656,Z3775,Z656,Z656⟩,⟨Z1434,(R Z4136 u56 56),Z1434,Z1434⟩,(R u57 Z2067 57),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 (R u121 Z3137 121) 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z924,Z3925,Z924,Z924⟩,(R u64 Z1591 64),(R Z2302 u61 61)⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨(R u7 Z1124 7),Z3996,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1760,(R u112 Z2483 112)⟩,⟨⟨Z526,Z3596,Z526,Z526⟩,⟨Z1339,Z4083,Z1339,Z1339⟩,(R u6 Z1915 6),Z2675⟩,⟨⟨(R u7 Z701 7),Z3810,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1488,Z4159,Z1488,Z1488⟩,(R (R Z2140 u44 44) u58 58),Z2797⟩⟩,⟨⟨⟨Z141,(R u125 Z3194 125),Z141,Z141⟩,⟨(R u84 Z983 84),Z3942,(R u84 Z983 84),(R u84 Z983 84)⟩,(R Z1635 u128 128),(R u112 Z2357 112)⟩,⟨⟨Z425,Z3439,Z425,Z425⟩,⟨Z1163,Z4014,Z1163,Z1163⟩,Z1798,Z2545⟩,⟨⟨Z563,Z3665,Z563,Z563⟩,⟨Z1378,Z4100,Z1378,Z1378⟩,Z1952,(R u84 Z2691 84)⟩,⟨⟨Z739,Z3859,Z739,Z739⟩,Z1514,(R (R Z2191 u44 44) u59 59),Z2833⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 Z3271 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z3960,Z1004,Z1004⟩,Z1693,Z2395⟩,⟨⟨Z460,Z3495,Z460,Z460⟩,⟨(R u57 Z1232 57),Z4048,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1831,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3719,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1408,Z4118,Z1408,Z1408⟩,(R u71 Z2002 71),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3882,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1535,Z2253,Z2856⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3911,Z880,Z880⟩,Z1567,Z2280⟩,⟨⟨(R u71 Z312 71),Z3351,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z3984,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1741,Z2434⟩,⟨⟨Z504,Z3574,Z504,Z504⟩,⟨Z1312,Z4070,Z1312,Z1312⟩,Z1879,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3782,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1451 u61 61),Z4147,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2076 57),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 (R u121 Z3144 121) 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z929 84),Z3929,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1608,Z2329⟩,⟨⟨(R u1 Z377 1),Z3408,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z4002,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z535,Z3620,Z535,Z535⟩,⟨(R Z1347 u59 59),Z4087,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1923 6),Z2679⟩,⟨⟨Z709,Z3823,Z709,Z709⟩,⟨Z1494,(R Z4163 u56 56),Z1494,Z1494⟩,Z2154,Z2804⟩⟩,⟨⟨⟨Z189,(R u64 Z3219 64),Z189,Z189⟩,⟨(R u84 Z987 84),Z3948,(R u84 Z987 84),(R u84 Z987 84)⟩,(R Z1639 u128 128),Z2361⟩,⟨⟨Z434,Z3446,Z434,Z434⟩,⟨(R u84 Z1196 84),Z4019,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1815,Z2557⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,⟨Z1385,Z4104,Z1385,Z1385⟩,(R u7 Z1973 7),Z2700⟩,⟨⟨(R u112 Z769 112),Z3863,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1519,(R Z2196 u59 59),Z2837⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3317,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z3966,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1699,Z2401⟩,⟨⟨Z469,Z3503,Z469,Z469⟩,⟨Z1269,Z4052,Z1269,Z1269⟩,Z1839,Z2594⟩,⟨⟨Z619,Z3733,Z619,Z619⟩,⟨Z1413,Z4122,Z1413,Z1413⟩,Z2011,(R u125 Z2735 125)⟩,⟨⟨(R u1 Z811 1),Z3888,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1539,Z2257,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3915,Z889,Z889⟩,Z1573,Z2287⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3372,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1097 70),Z3988,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1745,(R u112 Z2466 112)⟩,⟨⟨Z512,Z3579,Z512,Z512⟩,⟨(R (R Z1320 u89 89) u122 122),Z4074,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1886,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3787,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1475 u89 89),Z4151,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u57 Z2083 57),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 Z3155 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z3933,Z937,Z937⟩,Z1618,Z2337⟩,⟨⟨(R u1 Z386 1),Z3422,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z4006,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1780,(R u57 Z2497 57)⟩,⟨⟨(R Z552 u44 44),Z3644,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1365,Z4091,Z1365,Z1365⟩,(R u70 Z1938 70),(R u84 Z2683 84)⟩,⟨⟨(R u71 Z721 71),Z3833,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1500,Z4167,Z1500,Z1500⟩,(R (R Z2164 u105 105) u122 122),Z2818⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3237 u59 59) u61 61),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z994 84),Z3952,(R u84 Z994 84),(R u84 Z994 84)⟩,(R u1 Z1649 1),(R u112 Z2369 112)⟩,⟨⟨Z443,Z3470,Z443,Z443⟩,⟨Z1204,Z4023,Z1204,Z1204⟩,(R Z1823 u44 44),(R Z2565 u58 58)⟩,⟨⟨Z578,Z3707,Z578,Z578⟩,⟨Z1394,(R Z4109 u56 56),Z1394,Z1394⟩,Z1979,Z2706⟩,⟨⟨Z777,Z3873,Z777,Z777⟩,Z1525,(R (R Z2217 u105 105) u123 123),Z2841⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3321,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z3970,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,(R u112 Z2410 112)⟩,⟨⟨Z477,Z3521,Z477,Z477⟩,⟨Z1274,Z4057,Z1274,Z1274⟩,Z1848,Z2604⟩,⟨⟨(R u6 Z638 6),Z3741,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1417,Z4127,Z1417,Z1417⟩,(R u112 Z2042 112),Z2759⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3897,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1546,(R u112 Z2261 112),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3103 u123 123) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z3919,Z916,Z916⟩,Z1581,(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),Z3992,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1751,(R u112 Z2474 112)⟩,⟨⟨Z521,Z3591,Z521,Z521⟩,⟨Z1328,Z4078,Z1328,Z1328⟩,(R Z1903 u69 69),Z2650⟩,⟨⟨Z686,Z3801,Z686,Z686⟩,⟨Z1484,Z4155,Z1484,Z1484⟩,Z2124,Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3174 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z978 84),Z3937,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1625,(R Z2351 u48 48)⟩,⟨⟨(R u65 Z405 65),Z3432,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4010,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,(R u57 Z2505 57)⟩,⟨⟨Z556,Z3656,Z556,Z556⟩,⟨(R Z1373 u123 123),Z4096,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1947 70),Z2687⟩,⟨⟨(R u71 Z729 71),Z3840,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1510,(R (R Z2168 u105 105) u122 122),Z2823⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3257,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z1000 84),Z3956,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u65 Z1670 65),Z2380⟩,⟨⟨Z453,Z3486,Z453,Z453⟩,⟨(R u57 Z1225 57),(R Z4028 u56 56),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1827,Z2580⟩,⟨⟨Z590,Z3713,Z590,Z590⟩,⟨Z1404,Z4113,Z1404,Z1404⟩,(R u71 Z1994 71),Z2716⟩,⟨⟨Z786,Z3877,Z786,Z786⟩,Z1530,(R (R Z2222 u105 105) u123 123),Z2850⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3327,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z3974,Z1057,Z1057⟩,Z1721,(R u112 Z2414 112)⟩,⟨⟨Z484,Z3560,Z484,Z484⟩,⟨Z1290,Z4061,Z1290,Z1290⟩,Z1852,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3756,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u84 Z1421 84),Z4131,(R u84 Z1421 84),(R u84 Z1421 84)⟩,Z2049,Z2770⟩,⟨⟨Z863,Z3901,Z863,Z863⟩,Z1552,Z2265,Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2927 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z875 84),Z3908,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1564,Z2273⟩,⟨⟨(R u71 Z309 71),Z3337,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z3979,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1731,Z2421⟩,⟨⟨Z500,Z3569,Z500,Z500⟩,⟨(R Z1295 u58 58),Z4066,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1869,Z2626⟩,⟨⟨(R u70 Z661 70),Z3776,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1436,Z4137,Z1436,Z1436⟩,(R u57 Z2070 57),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 (R u121 Z3138 121) 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z925 84),Z3926,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u64 Z1594 64),(R u125 Z2305 125)⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z3997,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1763,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z527,Z3599,Z527,Z527⟩,⟨(R Z1344 u59 59),Z4084,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1918 6),Z2676⟩,⟨⟨(R u7 Z703 7),Z3813,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1490,Z4160,Z1490,Z1490⟩,(R (R Z2141 u44 44) u58 58),Z2800⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3204,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z984 84),Z3943,(R u84 Z984 84),(R u84 Z984 84)⟩,(R Z1636 u128 128),(R u112 Z2358 112)⟩,⟨⟨Z427,Z3441,Z427,Z427⟩,⟨(R (R Z1186 u20 20) u56 56),Z4016,(R (R Z1186 u20 20) u56 56),(R (R Z1186 u20 20) u56 56)⟩,Z1799,Z2547⟩,⟨⟨Z565,Z3668,Z565,Z565⟩,⟨Z1379,Z4101,Z1379,Z1379⟩,Z1958,(R u84 Z2692 84)⟩,⟨⟨Z745,Z3860,Z745,Z745⟩,Z1516,(R (R Z2193 u44 44) u59 59),Z2834⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u64 Z3277 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,Z3961,Z1013,Z1013⟩,Z1695,Z2396⟩,⟨⟨Z463,Z3498,Z463,Z463⟩,⟨(R u57 Z1234 57),Z4049,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1834,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z607,Z3721,Z607,Z607⟩,⟨(R u84 Z1409 84),(R Z4119 u56 56),(R u84 Z1409 84),(R u84 Z1409 84)⟩,(R u71 Z2003 71),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3883,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1536,(R u112 Z2254 112),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3070 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z882 84),Z3912,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1569,Z2281⟩,⟨⟨(R u71 Z313 71),Z3352,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z3985,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1742,(R u112 Z2462 112)⟩,⟨⟨Z506,Z3575,Z506,Z506⟩,⟨(R (R Z1317 u89 89) u122 122),Z4071,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1880,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3783,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1452 u61 61),Z4148,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2078 57),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 (R u121 Z3148 121) 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z931 84),Z3930,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1614,Z2334⟩,⟨⟨(R u1 Z379 1),Z3412,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4003,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,(R u57 Z2490 57)⟩,⟨⟨(R Z549 u44 44),Z3621,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1348 u59 59),Z4088,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1924 6),(R u84 Z2680 84)⟩,⟨⟨(R u71 Z714 71),Z3824,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1496,(R Z4164 u56 56),Z1496,Z1496⟩,Z2156,Z2805⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 Z3220 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z988 84),Z3949,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1640,(R u112 Z2366 112)⟩,⟨⟨Z437,Z3456,Z437,Z437⟩,⟨Z1198,Z4020,Z1198,Z1198⟩,(R Z1820 u44 44),Z2560⟩,⟨⟨Z575,Z3690,Z575,Z575⟩,⟨Z1387,Z4106,Z1387,Z1387⟩,(R u7 Z1976 7),Z2701⟩,⟨⟨Z771,Z3864,Z771,Z771⟩,Z1520,Z2201,Z2838⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3318,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z3967,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1701,(R Z2404 u48 48)⟩,⟨⟨Z472,Z3505,Z472,Z472⟩,⟨Z1270,Z4053,Z1270,Z1270⟩,Z1841,Z2597⟩,⟨⟨(R Z627 u69 69),Z3735,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1414,Z4123,Z1414,Z1414⟩,(R (R Z2035 u48 48) u56 56),(R Z2749 u113 113)⟩,⟨⟨Z814,Z3889,Z814,Z814⟩,Z1541,Z2258,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3916,Z896,Z896⟩,Z1576,Z2289⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1099 70),Z3989,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,(R u112 Z2468 112)⟩,⟨⟨Z513,Z3581,Z513,Z513⟩,⟨(R Z1321 u122 122),Z4075,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1900 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3789,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1481,Z4152,Z1481,Z1481⟩,Z2086,Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3158,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z3934,Z939,Z939⟩,Z1619,Z2339⟩,⟨⟨Z391,Z3424,Z391,Z391⟩,⟨(R u71 Z1148 71),(R Z4007 u56 56),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,(R u57 Z2499 57)⟩,⟨⟨(R Z553 u44 44),Z3651,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4092,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1941 70),Z2684⟩,⟨⟨(R u71 Z723 71),Z3835,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1505,(R Z2165 u105 105),Z2819⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u125 Z3251 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z995 84),Z3953,(R u84 Z995 84),(R u84 Z995 84)⟩,(R u1 Z1650 1),(R u112 Z2371 112)⟩,⟨⟨Z448,Z3471,Z448,Z448⟩,⟨(R u84 Z1207 84),Z4025,(R u84 Z1207 84),(R u84 Z1207 84)⟩,(R Z1824 u44 44),(R Z2566 u58 58)⟩,⟨⟨Z579,Z3708,Z579,Z579⟩,⟨(R Z1400 u20 20),Z4110,(R Z1400 u20 20),(R Z1400 u20 20)⟩,(R u71 Z1988 71),Z2707⟩,⟨⟨(R u112 Z778 112),Z3874,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1526,(R (R Z2219 u105 105) u123 123),Z2843⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3322,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1054 u69 69),(R Z3971 u56 56),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1710,(R u112 Z2411 112)⟩,⟨⟨Z478,Z3524,Z478,Z478⟩,⟨Z1275,Z4058,Z1275,Z1275⟩,Z1849,Z2610⟩,⟨⟨(R u6 Z641 6),Z3743,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u84 Z1418 84),(R Z4128 u56 56),(R u84 Z1418 84),(R u84 Z1418 84)⟩,Z2043,Z2760⟩,⟨⟨Z845,Z3898,Z845,Z845⟩,Z1547,(R u112 Z2262 112),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3104 u122 122) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z919 u20 20),Z3920,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1584,(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,Z3993,Z1105,Z1105⟩,Z1752,(R u112 Z2476 112)⟩,⟨⟨Z522,Z3593,Z522,Z522⟩,⟨Z1330,Z4079,Z1330,Z1330⟩,Z1905,Z2655⟩,⟨⟨(R u7 Z691 7),Z3803,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1485,Z4156,Z1485,Z1485⟩,Z2126,Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z979 84),Z3938,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1627,(R Z2353 u48 48)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3433,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),Z4011,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1794,(R u57 Z2506 57)⟩,⟨⟨Z558,Z3658,Z558,Z558⟩,⟨(R (R Z1374 u89 89) u123 123),Z4097,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1949 70),(R u84 Z2688 84)⟩,⟨⟨(R u71 Z730 71),Z3841,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1511,(R Z2169 u122 122),Z2824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3262 u123 123) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z1001 84),Z3957,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z454,Z3488,Z454,Z454⟩,⟨(R u57 Z1226 57),Z4029,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1828,Z2583⟩,⟨⟨Z596,Z3715,Z596,Z596⟩,⟨Z1405,Z4114,Z1405,Z1405⟩,(R u71 Z1997 71),Z2719⟩,⟨⟨(R u1 Z795 1),Z3879,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1531,(R u112 Z2250 112),Z2853⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3328,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z3975,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1722,(R u112 Z2415 112)⟩,⟨⟨Z490,Z3563,Z490,Z490⟩,⟨(R Z1291 u58 58),Z4062,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1855,Z2617⟩,⟨⟨(R u6 Z650 6),Z3757,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1424,Z4133,Z1424,Z1424⟩,(R u112 Z2051 112),Z2771⟩,⟨⟨(R Z866 u20 20),Z3902,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1553,(R u112 Z2266 112),(R Z2909 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2928 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3909,Z876,Z876⟩,Z1565,Z2276⟩,⟨⟨(R u71 Z310 71),Z3339,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z3980,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1733,Z2425⟩,⟨⟨Z501,Z3570,Z501,Z501⟩,⟨Z1306,Z4067,Z1306,Z1306⟩,(R Z1874 u5 5),Z2627⟩,⟨⟨(R u70 Z664 70),Z3778,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1439,Z4138,Z1439,Z1439⟩,(R u57 Z2072 57),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3142 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z926 84),Z3927,(R u84 Z926 84),(R u84 Z926 84)⟩,(R u64 Z1597 64),(R u125 Z2318 125)⟩,⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z3998,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1768,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z530,Z3613,Z530,Z530⟩,⟨(R Z1345 u59 59),Z4085,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1920 6),(R u84 Z2677 84)⟩,⟨⟨(R u7 Z704 7),Z3816,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1491,Z4161,Z1491,Z1491⟩,(R Z2142 u58 58),Z2801⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3210 u122 122) u128 128),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z985 84),Z3944,(R u84 Z985 84),(R u84 Z985 84)⟩,(R Z1637 u128 128),(R u112 Z2359 112)⟩,⟨⟨Z431,Z3443,Z431,Z431⟩,⟨Z1193,Z4017,Z1193,Z1193⟩,Z1803,Z2548⟩,⟨⟨Z570,Z3670,Z570,Z570⟩,⟨Z1381,Z4102,Z1381,Z1381⟩,(R u7 Z1965 7),(R u84 Z2693 84)⟩,⟨⟨(R Z761 u48 48),Z3861,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1517,(R (R Z2194 u44 44) u59 59),Z2835⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u64 (R (R Z3289 u48 48) u56 56) 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1019,Z3962,Z1019,Z1019⟩,Z1696,Z2398⟩,⟨⟨Z466,Z3500,Z466,Z466⟩,⟨(R u57 Z1235 57),Z4050,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1836,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z610,Z3722,Z610,Z610⟩,⟨(R u84 Z1410 84),Z4120,(R u84 Z1410 84),(R u84 Z1410 84)⟩,(R u71 Z2004 71),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3884,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1537,(R u112 Z2255 112),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z884 84),Z3913,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1570,Z2283⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3353,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z3986,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1743,(R u112 Z2463 112)⟩,⟨⟨Z507,Z3577,Z507,Z507⟩,⟨(R (R Z1318 u89 89) u122 122),Z4072,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1883,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z673 70),Z3784,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1453 u61 61),(R Z4149 u56 56),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2080 57),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 (R u121 Z3149 121) 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z933 84),(R Z3931 u56 56),(R u84 Z933 84),(R u84 Z933 84)⟩,Z1615,Z2335⟩,⟨⟨(R u1 Z382 1),Z3413,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1142 71),Z4004,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1777,(R u57 Z2493 57)⟩,⟨⟨(R Z550 u44 44),Z3627,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1353,Z4089,Z1353,Z1353⟩,(R u6 Z1925 6),Z2681⟩,⟨⟨(R u71 Z717 71),Z3825,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1497,Z4165,Z1497,Z1497⟩,Z2158,Z2806⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u64 Z3221 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z990 84),Z3950,(R u84 Z990 84),(R u84 Z990 84)⟩,(R u1 Z1644 1),(R u112 Z2367 112)⟩,⟨⟨Z440,Z3467,Z440,Z440⟩,⟨(R u84 Z1200 84),Z4021,(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R Z1821 u44 44),(R Z2562 u58 58)⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,⟨Z1388,Z4107,Z1388,Z1388⟩,(R u7 Z1977 7),Z2703⟩,⟨⟨(R u112 Z772 112),Z3866,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1522,Z2205,Z2839⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3319,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z3968,Z1032,Z1032⟩,Z1704,(R Z2406 u48 48)⟩,⟨⟨Z473,Z3517,Z473,Z473⟩,⟨Z1271,Z4054,Z1271,Z1271⟩,Z1846,Z2598⟩,⟨⟨(R Z631 u69 69),Z3737,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u84 Z1415 84),Z4125,(R u84 Z1415 84),(R u84 Z1415 84)⟩,Z2038,Z2753⟩,⟨⟨(R u65 Z821 65),Z3895,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1544,Z2259,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3917,Z898,Z898⟩,Z1578,Z2291⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z3990,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,(R u112 Z2470 112)⟩,⟨⟨Z516,Z3582,Z516,Z516⟩,⟨Z1322,Z4076,Z1322,Z1322⟩,(R Z1901 u69 69),Z2647⟩,⟨⟨(R u70 Z679 70),Z3791,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1482,Z4153,Z1482,Z1482⟩,Z2117,Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u64 Z3172 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z3935,Z942,Z942⟩,Z1621,Z2346⟩,⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),(R Z4008 u56 56),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,(R u57 Z2502 57)⟩,⟨⟨Z554,Z3652,Z554,Z554⟩,⟨(R (R Z1371 u89 89) u123 123),Z4093,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2685⟩,⟨⟨(R u71 Z726 71),Z3837,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1508,(R (R Z2166 u105 105) u122 122),Z2820⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u125 Z3252 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u84 Z998 84),Z3954,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u1 Z1653 1),Z2372⟩,⟨⟨Z450,Z3473,Z450,Z450⟩,⟨(R u57 Z1220 57),Z4026,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1825 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z580,Z3710,Z580,Z580⟩,⟨Z1402,Z4111,Z1402,Z1402⟩,(R u71 Z1991 71),Z2710⟩,⟨⟨(R u112 Z781 112),Z3875,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1528,(R (R Z2220 u105 105) u123 123),Z2845⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3324,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1055 u69 69),(R Z3972 u56 56),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1716,(R u112 Z2412 112)⟩,⟨⟨Z480,Z3545,Z480,Z480⟩,⟨Z1277,(R Z4059 u56 56),Z1277,Z1277⟩,Z1850,Z2613⟩,⟨⟨(R u6 Z642 6),Z3746,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u84 Z1419 84),Z4129,(R u84 Z1419 84),(R u84 Z1419 84)⟩,(R u112 Z2045 112),Z2761⟩,⟨⟨Z850,Z3899,Z850,Z850⟩,Z1549,Z2263,(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3132 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z921 u20 20),Z3921,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1586,(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z3994,Z1110,Z1110⟩,Z1754,(R u112 Z2479 112)⟩,⟨⟨Z524,Z3594,Z524,Z524⟩,⟨Z1334,Z4080,Z1334,Z1334⟩,(R u6 Z1912 6),Z2661⟩,⟨⟨(R u7 Z695 7),Z3805,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1486,Z4157,Z1486,Z1486⟩,Z2135,Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 Z3192 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z981 84),Z3939,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1630,(R Z2355 u48 48)⟩,⟨⟨Z421,Z3436,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4012,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1795,Z2511⟩,⟨⟨Z560,Z3661,Z560,Z560⟩,⟨Z1375,(R Z4098 u56 56),Z1375,Z1375⟩,(R u70 Z1950 70),(R u84 Z2689 84)⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,Z2170,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z3265 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z1002 84),Z3958,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u65 Z1679 65),Z2393⟩,⟨⟨Z457,Z3489,Z457,Z457⟩,⟨(R u57 Z1229 57),Z4030,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1829,Z2586⟩,⟨⟨Z599,Z3716,Z599,Z599⟩,⟨(R u84 Z1406 84),Z4116,(R u84 Z1406 84),(R u84 Z1406 84)⟩,(R u71 Z1999 71),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3880,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1532,Z2251,Z2854⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3331,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),Z3976,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1724,(R u112 Z2416 112)⟩,⟨⟨Z493,Z3564,Z493,Z493⟩,⟨(R Z1292 u58 58),Z4063,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1860,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3763,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1428,Z4134,Z1428,Z1428⟩,(R u112 Z2054 112),(R Z2776 u56 56)⟩,⟨⟨(R Z868 u20 20),Z3903,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1561,(R u112 Z2267 112),(R Z2910 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3910,Z878,Z878⟩,Z1566,Z2278⟩,⟨⟨(R u71 Z311 71),Z3341,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z3983,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,Z2427⟩,⟨⟨Z503,Z3572,Z503,Z503⟩,⟨Z1307,Z4068,Z1307,Z1307⟩,(R Z1875 u5 5),Z2639⟩,⟨⟨(R u70 Z667 70),Z3780,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1450 u61 61),Z4139,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2074 57),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 (R u121 Z3143 121) 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z928 84),Z3928,(R u84 Z928 84),(R u84 Z928 84)⟩,(R u64 Z1603 64),(R Z2324 u105 105)⟩,⟨⟨(R u1 Z376 1),Z3390,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4001,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z533,Z3619,Z533,Z533⟩,⟨(R Z1346 u59 59),(R Z4086 u56 56),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1921 6),Z2678⟩,⟨⟨(R u7 Z706 7),Z3817,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1493,(R Z4162 u56 56),Z1493,Z1493⟩,(R (R Z2143 u44 44) u58 58),Z2802⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3211,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z986 84),Z3947,(R u84 Z986 84),(R u84 Z986 84)⟩,(R Z1638 u128 128),Z2360⟩,⟨⟨Z433,Z3445,Z433,Z433⟩,⟨(R u84 Z1194 84),Z4018,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1809,Z2554⟩,⟨⟨Z572,Z3682,Z572,Z572⟩,⟨Z1382,Z4103,Z1382,Z1382⟩,(R u7 Z1968 7),Z2694⟩,⟨⟨(R Z763 u48 48),Z3862,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1518,(R (R Z2195 u44 44) u59 59),Z2836⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u64 (R (R Z3290 u48 48) u56 56) 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1022,Z3965,Z1022,Z1022⟩,Z1698,Z2399⟩,⟨⟨Z468,Z3501,Z468,Z468⟩,⟨Z1237,Z4051,Z1237,Z1237⟩,Z1837,(R Z2593 u122 122)⟩,⟨⟨Z613,Z3724,Z613,Z613⟩,⟨(R u84 Z1412 84),Z4121,(R u84 Z1412 84),(R u84 Z1412 84)⟩,Z2005,(R u125 Z2728 125)⟩,⟨⟨(R u1 Z809 1),Z3887,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1538,(R u112 Z2256 112),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z886 84),Z3914,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1572,Z2285⟩,⟨⟨Z315,Z3359,Z315,Z315⟩,⟨(R u70 Z1095 70),Z3987,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1744,(R u112 Z2465 112)⟩,⟨⟨Z510,Z3578,Z510,Z510⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4073 u56 56),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1884,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3786,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1454 u61 61),Z4150,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2081 57),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 (R u121 Z3150 121) 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,(R Z3932 u56 56),Z935,Z935⟩,Z1616,Z2336⟩,⟨⟨(R u1 Z383 1),Z3415,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1144 71),Z4005,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,(R u57 Z2496 57)⟩,⟨⟨(R Z551 u44 44),Z3641,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1354,Z4090,Z1354,Z1354⟩,(R u70 Z1935 70),(R u84 Z2682 84)⟩,⟨⟨(R u71 Z720 71),Z3830,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1499,Z4166,Z1499,Z1499⟩,Z2161,Z2817⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3231,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z992 84),Z3951,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u1 Z1647 1),(R u112 Z2368 112)⟩,⟨⟨Z442,Z3469,Z442,Z442⟩,⟨(R u84 Z1202 84),Z4022,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1822,(R Z2563 u58 58)⟩,⟨⟨Z577,Z3706,Z577,Z577⟩,⟨Z1391,Z4108,Z1391,Z1391⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨(R u112 Z775 112),Z3868,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1523,Z2214,Z2840⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3320,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z3969,Z1043,Z1043⟩,Z1705,(R u112 Z2409 112)⟩,⟨⟨Z474,Z3519,Z474,Z474⟩,⟨Z1272,Z4056,Z1272,Z1272⟩,Z1847,Z2601⟩,⟨⟨Z633,Z3739,Z633,Z633⟩,⟨(R u84 Z1416 84),Z4126,(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R u112 Z2039 112),Z2758⟩,⟨⟨(R u65 Z824 65),Z3896,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1545,(R u112 Z2260 112),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3102 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z3918,Z913,Z913⟩,Z1579,Z2294⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),Z3991,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,(R u112 Z2472 112)⟩,⟨⟨Z519,Z3589,Z519,Z519⟩,⟨Z1325,Z4077,Z1325,Z1325⟩,(R Z1902 u69 69),Z2649⟩,⟨⟨Z682,Z3792,Z682,Z682⟩,⟨Z1483,(R Z4154 u56 56),Z1483,Z1483⟩,Z2122,Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3173 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z3936,Z950,Z950⟩,Z1624,Z2348⟩,⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4009,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,(R u57 Z2503 57)⟩,⟨⟨Z555,Z3653,Z555,Z555⟩,⟨(R (R Z1372 u89 89) u123 123),Z4095,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1946 70),(R u84 Z2686 84)⟩,⟨⟨(R u71 Z727 71),Z3839,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1509,(R (R Z2167 u105 105) u122 122),Z2821⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u125 Z3253 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z999 84),Z3955,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1661,Z2374⟩,⟨⟨Z451,Z3481,Z451,Z451⟩,⟨(R u57 Z1223 57),Z4027,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1826,Z2579⟩,⟨⟨Z586,Z3712,Z586,Z586⟩,⟨(R u84 Z1403 84),Z4112,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u71 Z1993 71),Z2713⟩,⟨⟨(R u112 Z784 112),Z3876,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1529,(R Z2221 u123 123),Z2849⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3325,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),Z3973,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1720,(R u112 Z2413 112)⟩,⟨⟨Z481,Z3546,Z481,Z481⟩,⟨Z1283,Z4060,Z1283,Z1283⟩,Z1851,(R Z2615 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3749,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1420,Z4130,Z1420,Z1420⟩,(R u112 Z2048 112),Z2762⟩,⟨⟨Z854,Z3900,Z854,Z854⟩,Z1550,Z2264,(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u125 (R u121 Z3136 121) 125),Z35,Z35⟩,⟨(R Z922 u20 20),Z3922,(R Z922 u20 20),(R Z922 u20 20)⟩,Z1587,(R Z2301 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z3995,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1758,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z525,Z3595,Z525,Z525⟩,⟨Z1336,Z4081,Z1336,Z1336⟩,(R u6 Z1914 6),Z2674⟩,⟨⟨(R u7 Z697 7),Z3806,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1487,(R Z4158 u56 56),Z1487,Z1487⟩,(R (R Z2138 u44 44) u58 58),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 Z3193 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z982 84),Z3940,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1634,(R u112 Z2356 112)⟩,⟨⟨Z424,Z3437,Z424,Z424⟩,⟨Z1158,Z4013,Z1158,Z1158⟩,Z1797,Z2541⟩,⟨⟨Z562,Z3663,Z562,Z562⟩,⟨Z1376,Z4099,Z1376,Z1376⟩,(R u70 Z1951 70),Z2690⟩,⟨⟨Z735,Z3858,Z735,Z735⟩,Z1513,Z2183,(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 Z3268 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z1003 84),Z3959,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R (R Z1687 u105 105) u113 113),Z2394⟩,⟨⟨Z459,Z3491,Z459,Z459⟩,⟨(R u57 Z1231 57),Z4031,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1830,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3718,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1407,Z4117,Z1407,Z1407⟩,(R u71 Z2000 71),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3881,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1534,Z2252,Z2855⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3333,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z3977,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,(R u112 Z2418 112)⟩,⟨⟨Z495,Z3566,Z495,Z495⟩,⟨(R Z1293 u58 58),Z4064,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1863,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3774,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1433,Z4135,Z1433,Z1433⟩,Z2060,(R Z2777 u56 56)⟩,⟨⟨(R u84 Z872 84),Z3904,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1562,(R u112 Z2268 112),(R Z2911 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
