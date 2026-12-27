import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1821954 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 101716973625493) (lf 123710025162959) (lf 3457383)) (node (lf 101715631349911) (lf 1135011022429847708) (lf 1071984270166769830) (lf 138550679928886)) (node (lf 11476983971) (lf 129206509461699) (lf 9298240007368015970476) (lf 11476983971)) (node (lf 129205167022243) (lf 53332287348761) (lf 1720445434923434046) (lf 129205167022243))) (node (node (lf 1695919) (lf 105015642841239) (lf 9371954918370892693662) (lf 3441023)) (node (lf 102814874558611) (lf 1144019321196232862) (lf 15638257833) (lf 1867876)) (node (lf 125906229469349) (lf 15906611405) (lf 140203907735727) (lf 125906229469349)) (node (lf 15906349229) (lf 1558297154291458122) (lf 3219847) (lf 15906349229))) (node (node (lf 117110136283283) (lf 12416639129) (lf 15772475619) (lf 1376296)) (node (lf 14832378013) (lf 125908377247941) (lf 1071986469458690250) (lf 125358687682646)) (node (lf 127005875314855) (lf 7584096337) (lf 111225898279995991999184944) (lf 127005875314855)) (node (lf 16040583343) (lf 53332555767837) (lf 3522857) (lf 16040583343))) (node (node (lf 118207768879251) (lf 855787295844221098) (lf 1062977070778040516) (lf 125356405981236)) (node (lf 14966579351) (lf 126457663250626) (lf 132507057873069) (lf 126459138850916)) (node (lf 101716705222821) (lf 1761367) (lf 696373) (lf 101716705222821)) (node (lf 12148170899) (lf 139103053717661) (lf 3424599) (lf 12148170899)))) (node (node (node (lf 13020446866) (lf 828761849185206420) (lf 140202833862815) (lf 3391851)) (node (lf 119309428007061) (lf 34638576148511) (lf 7047274597) (lf 117660227125306)) (node (lf 15235113123) (lf 1053955576194228418) (lf 69826572574827) (lf 15235113123)) (node (lf 1417261) (lf 5973385241) (lf 140203773386943) (lf 1417261))) (node (node (lf 10134659219) (lf 855785096552431766) (lf 123709890961617) (lf 98966247473176)) (node (lf 120409073901723) (lf 13356277955) (lf 16175145129) (lf 2064508)) (node (lf 1026919682362613922) (lf 14966989007) (lf 140203773485263) (lf 1026919682362613922)) (node (lf 4228243495) (lf 121510733373595) (lf 3178765) (lf 4228243495))) (node (node (lf 117110136348821) (lf 12416524441) (lf 15772442787) (lf 123156577386536)) (node (lf 8117414157133615939732) (lf 1026937276964839618) (lf 1071985919098699946) (lf 138552827412566)) (node (lf 127005875364007) (lf 131955422773452) (lf 1085498367919587504) (lf 127005875364007)) (node (lf 62125695672361) (lf 123709890977949) (lf 3359031) (lf 62125695672361))) (node (node (lf 118209782145171) (lf 855786745484361882) (lf 1062977070777794724) (lf 138550545711156)) (node (lf 53328528777241) (lf 12101532535098593296392) (lf 139104127639757) (lf 139653278580836)) (node (lf 8560118009301034123400) (lf 12617996333166656798742) (lf 1769656) (lf 8560118009301034123400)) (node (lf 12550824099) (lf 9298167940976811278492) (lf 3359067) (lf 12550824099)))) (node (node (node (lf 147339658756124) (lf 1396149973103861798) (lf 140202699612367) (lf 3482023)) (node (lf 7969822186296669536392) (lf 140200551866551) (lf 7584161893) (lf 128655343566906)) (node (lf 10773348927599370608674) (lf 13758980293) (lf 69826438291503) (lf 10773348927599370608674)) (node (lf 11611234469) (lf 119311441764505) (lf 140203706269886) (lf 11611234469))) (node (node (lf 12013723795) (lf 31339772813337) (lf 1013431976714764448) (lf 125354526933016)) (node (lf 981886983818403986) (lf 15235342531) (lf 1630363545496281130) (lf 125358553464916)) (node (lf 56627600613411) (lf 16040714443) (lf 9372026984762366017742) (lf 56627600613411)) (node (lf 11879702695) (lf 999920078253801626) (lf 3375385) (lf 11879702695))) (node (node (lf 954862087519248530) (lf 105016045559979) (lf 128108474425541) (lf 131952670539816)) (node (lf 10805829787) (lf 5839118407) (lf 62129722712141) (lf 138553095848026)) (node (lf 1035927981531660455) (lf 121510599237781) (lf 1085497268139327664) (lf 1035927981531660455)) (node (lf 132503030849705) (lf 139103053766861) (lf 3522871) (lf 132503030849705))) (node (node (lf 963870386017198226) (lf 139100906021045) (lf 1612345848116068390) (lf 116560447045686)) (node (lf 123156108132504) (lf 58829979639883) (lf 132507057823917) (lf 139653412798566)) (node (lf 58827831861283) (lf 122060287959238) (lf 139104127525053) (lf 58827831861283)) (node (lf 11363464596172608667668) (lf 69825498701915) (lf 3375457) (lf 11363464596172608667668)))) (node (node (node (lf 13691617436) (lf 105015777091763) (lf 9371954918371161194702) (lf 3416479)) (node (lf 50031738724379) (lf 140200551833759) (lf 15638257893) (lf 1736788)) (node (lf 125905692565667) (lf 14832771277) (lf 140203907735783) (lf 125905692565667)) (node (lf 12685025453) (lf 123709622493337) (lf 70927023743073) (lf 12685025453))) (node (node (lf 29138736029715) (lf 101717107974297) (lf 15504023779) (lf 138548666662936)) (node (lf 12684861595) (lf 6778691653) (lf 130307900137643) (lf 138552693194836)) (node (lf 100616656707747) (lf 8781650092566125297862) (lf 9372026984762097385646) (lf 100616656707747)) (node (lf 12819226795) (lf 53332555817045) (lf 3178789) (lf 12819226795))) (node (node (lf 30238650343447) (lf 105015911276715) (lf 130307766132933) (lf 116560312827956)) (node (lf 10671579287) (lf 127007486173379) (lf 68727060930605) (lf 128657893703776)) (node (lf 89464347826477860678582280) (lf 120960776315028) (lf 1024085) (lf 89464347826477860678582280)) (node (lf 131953275027624) (lf 123709890928797) (lf 3457353) (lf 131953275027624))) (node (node (lf 84628054252196339615170568) (lf 139100905971869) (lf 131407277777095) (lf 125356540198966)) (node (lf 11208532131) (lf 120410282221763) (lf 139104127590573) (lf 138554572243056)) (node (lf 129205167038635) (lf 1777753) (lf 139104060407996) (lf 129205167038635)) (node (lf 103915996995733) (lf 123710025195735) (lf 3514795) (lf 103915996995733))))) (node (node (node (node (lf 1335443) (lf 103915996881045) (lf 140202833862871) (lf 3506535)) (node (lf 119309428007063) (lf 1135011022027194524) (lf 1071983720075411622) (lf 139650191573046)) (node (lf 12013854883) (lf 129207314800843) (lf 9298240007367613317292) (lf 12013854883)) (node (lf 837765199746654370) (lf 5973401625) (lf 1720445434923302974) (lf 837765199746654370))) (node (node (lf 13825851550) (lf 855785096552530086) (lf 106390194929471084095537232) (lf 3473791)) (node (lf 120407060603027) (lf 1144019320927797406) (lf 16175145189) (lf 1884262)) (node (lf 125906229502117) (lf 5436465227) (lf 140203773485287) (lf 125906229502117)) (node (lf 8707709976289488486564) (lf 1558297154291458074) (lf 3482023) (lf 8707709976289488486564))) (node (node (lf 99516339658901) (lf 101716973658265) (lf 15504007363) (lf 116559507521576)) (node (lf 12684861589) (lf 116561924366530) (lf 1071986469458690218) (lf 126458199326806)) (node (lf 100617059360931) (lf 132506252353743) (lf 111225898279995991730552880) (lf 100617059360931)) (node (lf 8781505959783715651750) (lf 123709890978005) (lf 3178801) (lf 8781505959783715651750))) (node (node (lf 118208171548823) (lf 855787295844221082) (lf 1062977070778040484) (lf 126455917625396)) (node (lf 14966841503) (lf 126458200178887) (lf 139104127639781) (lf 128658162139236)) (node (lf 128105521160357) (lf 1540282755513507910) (lf 15638143161) (lf 128105521160357)) (node (lf 12550856883) (lf 9298167940976811344076) (lf 3473751) (lf 12550856883)))) (node (node (node (lf 2751668233) (lf 846776247694688404) (lf 122610245099727) (lf 3375473)) (node (lf 6789122479188201341064) (lf 69823216705591) (lf 7584161895) (lf 123157785346106)) (node (lf 8338730055520019054755) (lf 1679437) (lf 69826572574823) (lf 8338730055520019054755)) (node (lf 3288703013) (lf 6510288921) (lf 17114710238) (lf 3288703013))) (node (node (lf 10403094675) (lf 855784546461073558) (lf 123709890961569) (lf 1245208)) (node (lf 120409073868947) (lf 13624713411) (lf 1080992019110461608) (lf 2080894)) (node (lf 1026919682631049378) (lf 16040730831) (lf 140203773485231) (lf 1026919682631049378)) (node (lf 7449468967) (lf 122610245001371) (lf 3195149) (lf 7449468967))) (node (node (lf 810733705035423890) (lf 833265998702641304) (lf 8634112179769926238370) (lf 125355600674856)) (node (lf 1302559) (lf 125358554316997) (lf 1941613) (lf 139652339056726)) (node (lf 819750800968704162) (lf 1744981) (lf 8892402629997261095088) (lf 819750800968704162)) (node (lf 1369121227842879528) (lf 121510733455565) (lf 3424567) (lf 1369121227842879528))) (node (node (lf 118209782210711) (lf 1548349) (lf 1892455) (lf 139650057355316)) (node (lf 123705863954585) (lf 12101532535098593280008) (lf 139104127639725) (lf 128658296356966)) (node (lf 8560118009301034107016) (lf 122610110881991) (lf 15571026104) (lf 8560118009301034107016)) (node (lf 12550824083) (lf 9298167940976408625308) (lf 3391835) (lf 12550824083)))) (node (node (node (lf 1417373) (lf 1396149973103861782) (lf 140202699612319) (lf 3449251)) (node (lf 7969822190145161576584) (lf 140200551866543) (lf 7047258153) (lf 131953878499386)) (node (lf 99517145063587) (lf 14832738507) (lf 140203907735787) (lf 99517145063587)) (node (lf 12684992683) (lf 15101272279) (lf 140203706269886) (lf 12684992683))) (node (node (lf 12013756563) (lf 31339772715033) (lf 1013431976714698912) (lf 126454038577176)) (node (lf 2214830107) (lf 15235375299) (lf 131407546245347) (lf 126458065109076)) (node (lf 56628003282983) (lf 14966972615) (lf 9372026984762366017710) (lf 56628003282983)) (node (lf 12819243183) (lf 120960977551514) (lf 3522841) (lf 12819243183))) (node (node (lf 954862087519273109) (lf 105016045559963) (lf 128108474425509) (lf 138549740404776)) (node (lf 10805829783) (lf 6912860231) (lf 62129722712109) (lf 139652607492186)) (node (lf 1035927981531652258) (lf 119311307415701) (lf 1859763) (lf 1035927981531652258)) (node (lf 132503030833321) (lf 139103053766813) (lf 3547567) (lf 132503030833321))) (node (node (lf 963870386419859607) (lf 139100906021037) (lf 131407277777123) (lf 117659958689846)) (node (lf 123156108116120) (lf 58829979607107) (lf 139104396091597) (lf 131957099724906)) (node (lf 102816082665643) (lf 122060287959190) (lf 16980476124) (lf 102816082665643)) (node (lf 101716973740197) (lf 69825498701911) (lf 3440993) (lf 101716973740197)))) (node (node (node (lf 148439304618014) (lf 101717107957911) (lf 8265145767599913156766) (lf 3359103)) (node (lf 50031738707987) (lf 860289795624386718) (lf 128108608659625) (lf 1753174)) (node (lf 125906229436579) (lf 15906513101) (lf 132507192058063) (lf 125906229436579)) (node (lf 15906250925) (lf 14564368537) (lf 70926889525345) (lf 15906250925))) (node (node (lf 99516071190675) (lf 12416639157) (lf 15772459235) (lf 139648178307096)) (node (lf 14832345243) (lf 117111747289283) (lf 131407411962059) (lf 139652204838996)) (node (lf 127004935774371) (lf 1712209) (lf 9372022478413690945710) (lf 127004935774371)) (node (lf 16040452267) (lf 68725987057755) (lf 3375401) (lf 16040452267))) (node (node (lf 47830836387863) (lf 105015911276699) (lf 130307766132901) (lf 117659824472116)) (node (lf 12819095707) (lf 127008023044291) (lf 132507057873125) (lf 131956428636256)) (node (lf 101716168335525) (lf 118761551593620) (lf 1024053) (lf 101716168335525)) (node (lf 12282405043) (lf 139103322218701) (lf 3490121) (lf 12282405043))) (node (node (lf 84628054252200188107210760) (lf 851282596235411612) (lf 1071984270166999238) (lf 126456051843126)) (node (lf 11476967587) (lf 129206375243971) (lf 9298240007368016167116) (lf 139654083887216)) (node (lf 102816082649251) (lf 53332287348821) (lf 139104060407996) (lf 102816082649251)) (node (lf 99517816152213) (lf 123710025195727) (lf 3359079) (lf 99517816152213))))) (node (node (node (node (lf 1597587) (lf 846777897163571364) (lf 123710025162911) (lf 3539303)) (node (lf 101715631349909) (lf 1564735) (lf 1908841) (lf 1523770)) (node (lf 15235080355) (lf 129207314768067) (lf 1957999) (lf 15235080355)) (node (lf 1053937981860438178) (lf 6510288981) (lf 14093889002892771967038) (lf 1053937981860438178))) (node (node (lf 1204243) (lf 855785096552530070) (lf 106390194929471084095537184) (lf 3506559)) (node (lf 120409073885339) (lf 9371806279240076607646) (lf 132506789388457) (lf 1917034)) (node (lf 810742502202319010) (lf 14027448523) (lf 131407411994831) (lf 810742502202319010)) (node (lf 1433647) (lf 122610379350219) (lf 3514795) (lf 1433647))) (node (node (lf 117108525703317) (lf 12416622761) (lf 15504007331) (lf 117659019165736)) (node (lf 14832345237) (lf 125358017388738) (lf 1071986469458493610) (lf 128657222615126)) (node (lf 127005338427555) (lf 132506252353741) (lf 132507057856721) (lf 127005338427555)) (node (lf 1450033) (lf 123709890977997) (lf 3211569) (lf 1450033))) (node (node (lf 118209782161559) (lf 855787295844155546) (lf 1044961022799544484) (lf 128654940913716)) (node (lf 8191210140627843104918) (lf 12101532535098593296452) (lf 130307900350669) (lf 131956697071716)) (node (lf 8560081976655523119240) (lf 1540282755513507862) (lf 1900760) (lf 8560081976655523119240)) (node (lf 12282388643) (lf 8265136760400524181660) (lf 3490135) (lf 12282388643)))) (node (node (node (lf 1245321) (lf 846777897163456660) (lf 140202699612375) (lf 3441009)) (node (lf 7969714099905612644488) (lf 105015911309487) (lf 62129454243881) (lf 125356808634426)) (node (lf 1351717) (lf 5436448843) (lf 69826438324327) (lf 1351717)) (node (lf 7315267629) (lf 123709622509781) (lf 17114710206) (lf 7315267629))) (node (node (lf 12013707411) (lf 1515577) (lf 1013431976714764496) (lf 116558433779736)) (node (lf 837756402579759250) (lf 15235326147) (lf 61030076604459) (lf 117661971955796)) (node (lf 1026919682631073957) (lf 13893198023) (lf 140203773452495) (lf 1026919682631073957)) (node (lf 7449600047) (lf 122060556427466) (lf 3162383) (lf 7449600047))) (node (node (lf 954848893111279762) (lf 1531963) (lf 1876069) (lf 126455112319016)) (node (lf 2214846487) (lf 1630279) (lf 62129722712165) (lf 123159932829786)) (node (lf 1035923583082487970) (lf 5704818709) (lf 1085498367919390896) (lf 1035923583082487970)) (node (lf 1369155862660497452) (lf 139103053766869) (lf 3473719) (lf 1369155862660497452))) (node (node (lf 819742003801809042) (lf 103916399665325) (lf 1612349146718330950) (lf 102266795671606)) (node (lf 88521290514584) (lf 1663051) (lf 139104396091621) (lf 131956831289446)) (node (lf 1400875) (lf 122610110881943) (lf 15571026104) (lf 1400875)) (node (lf 6863008549520194945170) (lf 1826911) (lf 3440987) (lf 6863008549520194945170)))) (node (node (node (lf 1679517) (lf 1396146674501730326) (lf 140202699579599) (lf 3187075)) (node (lf 7969822190145161560200) (lf 140200551866527) (lf 7584161833) (lf 138550948364346)) (node (lf 125905424130211) (lf 15906480331) (lf 132507192090831) (lf 125905424130211)) (node (lf 15906218155) (lf 14564384921) (lf 70927023841393) (lf 15906218155))) (node (node (lf 801725406134829203) (lf 31339638497305) (lf 1013431976446263456) (lf 128653061865496)) (node (lf 10805813403) (lf 1017924579749298371) (lf 131407546245323) (lf 128657088397396)) (node (lf 56628540153895) (lf 16040714439) (lf 8855513644349823500462) (lf 56628540153895)) (node (lf 16040468655) (lf 122060489179290) (lf 3162395) (lf 16040468655))) (node (node (lf 1237015) (lf 103916399648923) (lf 130307497681093) (lf 100067638165556)) (node (lf 12819112095) (lf 6912925767) (lf 68726792478821) (lf 125359358771296)) (node (lf 1384489) (lf 121510330671253) (lf 1851570) (lf 1384489)) (node (lf 97318457409704) (lf 123709890928845) (lf 3375433) (lf 97318457409704))) (node (node (lf 963870386419851410) (lf 139100906021021) (lf 128108608643271) (lf 119858981978166)) (node (lf 2885984291) (lf 113813212455107) (lf 139104396091565) (lf 138554169589866)) (node (lf 129204361732267) (lf 118761685827734) (lf 16980476092) (lf 129204361732267)) (node (lf 101716973740181) (lf 69825498701855) (lf 3473761) (lf 101716973740181)))) (node (node (node (lf 1433759) (lf 105015777091751) (lf 9371954918371161194654) (lf 3383707)) (node (lf 10404224882845128286226) (lf 1144019321196298414) (lf 16175145191) (lf 1785946)) (node (lf 99517413531813) (lf 14832738501) (lf 132507192058031) (lf 99517413531813)) (node (lf 12684992677) (lf 15101272217) (lf 3162371) (lf 12684992677))) (node (node (lf 117108257235091) (lf 101717107875993) (lf 15369789635) (lf 98967321215016)) (node (lf 10805813397) (lf 125907840311491) (lf 131407411962027) (lf 119861129461846)) (node (lf 100617059377319) (lf 6510223439) (lf 1974385) (lf 100617059377319)) (node (lf 12819226791) (lf 53332555816989) (lf 3408169) (lf 12819226791))) (node (node (lf 47832447000599) (lf 105015911211163) (lf 128108474179749) (lf 119858847760436)) (node (lf 14966579355) (lf 127008023109831) (lf 139104396091627) (lf 138553498501216)) (node (lf 128104447402149) (lf 120960574849172) (lf 827477) (lf 128104447402149)) (node (lf 12550840499) (lf 139103322218653) (lf 3359063) (lf 12550840499))) (node (node (lf 101715094462613) (lf 1135011022429913260) (lf 1071984270166999206) (lf 128655075131446)) (node (lf 12013838499) (lf 129207314784459) (lf 9298240007368016167084) (lf 139654889193596)) (node (lf 129204361715875) (lf 5973401685) (lf 2089087) (lf 129204361715875)) (node (lf 103916265447589) (lf 140202833862875) (lf 3408231) (lf 103916265447589))))) (node (node (node (node (lf 1597603) (lf 846777897163571348) (lf 140202833862863) (lf 3359083)) (node (lf 119307280490633) (lf 34638576148527) (lf 62129454243941) (lf 116560715481146)) (node (lf 12013887651) (lf 981897982156300482) (lf 62129856929895) (lf 12013887651)) (node (lf 1053944579064422562) (lf 53332287332377) (lf 1720444884026638398) (lf 1053944579064422562))) (node (node (lf 1812127763) (lf 828762948696850582) (lf 123710025212121) (lf 92369177608216)) (node (lf 102815008776339) (lf 5033730115) (lf 15638241449) (lf 1966192)) (node (lf 1026915284316102818) (lf 14027448519) (lf 131407411994799) (lf 1026915284316102818)) (node (lf 3288719399) (lf 122610379350171) (lf 3547567) (lf 3288719399))) (node (node (lf 117110136316053) (lf 12416622745) (lf 15772442819) (lf 119858042454056)) (node (lf 14832607389) (lf 125358554259650) (lf 1062978719843958954) (lf 131955757547606)) (node (lf 127005875298467) (lf 123159329751244) (lf 1085498367919587536) (lf 127005875298467)) (node (lf 62125695688745) (lf 139103322218715) (lf 3424565) (lf 62125695688745))) (node (node (lf 100615985488019) (lf 846779546229620890) (lf 1062975421309026468) (lf 131953475846196)) (node (lf 53328528793625) (lf 12101532535097922191368) (lf 130307900350637) (lf 138553766936676)) (node (lf 8560118005452542083208) (lf 1540279456911376406) (lf 1900728) (lf 8560118005452542083208)) (node (lf 12282388627) (lf 9298167940976811344028) (lf 3539287) (lf 12282388627)))) (node (node (node (lf 1376393) (lf 1499191) (lf 122610245099679) (lf 3457393)) (node (lf 7969822190145161576596) (lf 105015911309471) (lf 7047274537) (lf 126456320278586)) (node (lf 55528894308389) (lf 14027432139) (lf 69826438291535) (lf 55528894308389)) (node (lf 11879686315) (lf 14564384981) (lf 17114579134) (lf 11879686315))) (node (node (lf 10403111059) (lf 31339772813353) (lf 8302034753247350751392) (lf 123155503644696)) (node (lf 981871590655615122) (lf 13624729795) (lf 1630363545496281162) (lf 123159530176596)) (node (lf 1368103) (lf 14966972619) (lf 140203773452463) (lf 1368103)) (node (lf 11879702699) (lf 122060556427418) (lf 3211535) (lf 11879702699))) (node (node (lf 954862087250813074) (lf 105016045559987) (lf 130307766132963) (lf 128654135607336)) (node (lf 4228112407) (lf 6912794691) (lf 68727060930667) (lf 128657491050586)) (node (lf 1035927981128999074) (lf 121510599237829) (lf 1085498367650955440) (lf 1035927981128999074)) (node (lf 97318524526761) (lf 121510733455517) (lf 3506487) (lf 97318524526761))) (node (node (lf 963857191877664914) (lf 103916399665309) (lf 1612349146718330918) (lf 1490998)) (node (lf 123156108132508) (lf 58829979623499) (lf 132507057823949) (lf 138553901154406)) (node (lf 58827831877675) (lf 122609976533143) (lf 2072701) (lf 58827831877675)) (node (lf 1482805) (lf 53332690034775) (lf 3490139) (lf 1482805)))) (node (node (node (lf 1679533) (lf 11437260579666835849238) (lf 140202699579551) (lf 3219847)) (node (lf 1269787) (lf 140200551833775) (lf 132506789404901) (lf 139650460008506)) (node (lf 99517413499043) (lf 14027432133) (lf 132507192090799) (lf 99517413499043)) (node (lf 11879686309) (lf 15101272277) (lf 70927023841377) (lf 11879686309))) (node (node (lf 1220629) (lf 101717107974313) (lf 1013430876934635680) (lf 131951596797976)) (node (lf 10537361557) (lf 1613893) (lf 131407546245291) (lf 131955623329876)) (node (lf 56628540203047) (lf 16040845519) (lf 9372026984762365821102) (lf 56628540203047)) (node (lf 11745452199) (lf 1810525) (lf 3391779) (lf 11745452199))) (node (node (lf 30238247673875) (lf 103916399583387) (lf 125909316706469) (lf 1474612)) (node (lf 14966595743) (lf 118211393151171) (lf 68727060930661) (lf 126458870415456)) (node (lf 89464347826474012186542088) (lf 120960776315076) (lf 1024101) (lf 89464347826474012186542088)) (node (lf 131953275027628) (lf 139103322218709) (lf 3424585) (lf 131953275027628))) (node (node (lf 1253401) (lf 139100905971885) (lf 128108608643239) (lf 123157516910646)) (node (lf 1306066984232058915) (lf 120410416455883) (lf 139104127590605) (lf 139653681234026)) (node (lf 102815948431523) (lf 122060220711062) (lf 16980345020) (lf 102815948431523)) (node (lf 103915996995749) (lf 69825364451415) (lf 3490145) (lf 103915996995749)))) (node (node (node (lf 1695903) (lf 105015777091735) (lf 9371954918371161129118) (lf 3408255)) (node (lf 120407194837147) (lf 1144019321196298398) (lf 132506789404841) (lf 1835104)) (node (lf 125905692598437) (lf 15906480325) (lf 140203907735759) (lf 125905692598437)) (node (lf 15906218149) (lf 1008925627905638552) (lf 3195139) (lf 15906218149))) (node (node (lf 117108525670547) (lf 12416639145) (lf 15369789603) (lf 102265856147496)) (node (lf 12684894365) (lf 125908377182403) (lf 129207851638955) (lf 123159664394326)) (node (lf 127005338443943) (lf 7583965261) (lf 111225898279995991999184976) (lf 127005338443943)) (node (lf 16040452263) (lf 68725987057749) (lf 3457321) (lf 16040452263))) (node (node (lf 100615582834835) (lf 102816351084699) (lf 130307497435301) (lf 123157382692916)) (node (lf 12819095703) (lf 117661570228418) (lf 132507057873101) (lf 139653010145376)) (node (lf 101716705222823) (lf 990910679573102740) (lf 827445) (lf 101716705222823)) (node (lf 12148170915) (lf 139103053717709) (lf 3408215) (lf 12148170915))) (node (node (lf 119307280507029) (lf 1135011022429913244) (lf 1044962122311188646) (lf 131953610063926)) (node (lf 15235063971) (lf 120410416439491) (lf 8855504637150434525356) (lf 15235063971)) (node (lf 129205167055019) (lf 6510288983) (lf 1720445434923434078) (lf 129205167055019)) (node (lf 103916265447573) (lf 123710025195679) (lf 3424615) (lf 103916265447573))))))
set_option maxRecDepth 524288 in
private def p1821954 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c20c4893888e1552448c0e100dd223e3ef8214911b038403a488b888611ea3a3c7470db12226103820d03be049a26bc4cf09ae1b8a443c007020e0c1c264488591060fa41ab488386b603141ab487b879621ea440c069044921f615582bb10f921e600181e110f121fe00a80ac90fb13042fc85028bdf03ec2f746558c52090432a487b874a0f3c2fc801890f3010443bc209040e0674093487583ca079c004461d88760afc30cc305056917e62608195099117be0c881248bd7165c3e540f78c3203da2f4c6190bd5174e30e85e88b67174c2d945e58bf217ba2dbc5f90bc903de2db80f68fe300cc3f8484d8b362132431c48710c5217e0f2885e8f8711143e1413b888a04ea418c311106121ce253856a90e3031c1f58613802e0a0a308c3030759183e2a4832b0aa1182625c83b28b8f184c2e345f58c3218222e2c0dd04c5137e26f84e1003116b60bc8260803716b400d45a1832a06120d6c4030b1d06ae0d681ab0421072e30786110be900460e580110b4217123cfc79f04c121be081810104c121b60c8826090d714342bf48698302098240cc1eb1031219e206859290cb129c2b347fd8a7e17ee3fe85fa8e3f0c0415a45c184d2098405c871e89fb13c42e044fb89f6005c27e48638a1611ba430c6170cdd217e0a3822a89ff005400984fe90bb0f342bb885b875e0eb40d080b90e86006214fc0df01c61d5214ec29f003a0a7242cc05d07060d9a411c8230b01215e0dd818490ab0f841ef801890a70f6c1ee801890a3005400b827a909f038c150484d8682141c24584cf0a7d212e104820501860132424c31b068d211e25487d4908b1a842ae869890870dac3c584809083148441fc2930b1920f620b8415004520ee251846890730a642c748378ac2157c358483581be0dda419c005000e204230ac0b9076516b630a85ac90630aac184482f81861e12416c55f0d4120ae1c783589053148c2c5482783c61552411c8230c45209625f83b48baf184c2eb45d18ba61742411c59f08d91f3e002802f0f9d208625f8268903f00cc056481d8872206e0ed8554903300bc13148178a32162a40ac36308da204e2cf85e2902307b42aa480f86fe1f9a406c7e10afd202e308860e90130b54403c34105c920160f08554900710e4090849b08c91e9e28582d50f4e15fa2fbc5f90bed200600280ab0f9d1ffe182871304be0ed22f8c5dd0be1186e30d87fd8c3a182a3fdc53909811fe60ee82628fef011c04a47f58482024a3f9c50708d91fc60f885548fdf12f413447ed872a1eb23f5c13508dd1fa61c287e78682108a3f2c2110fc718842e5c6130b951f8631085ff8c2617fa3efc5e50bf2173a0f8c003000a112a087c10f03e11f7612380948fb701741b247d98a1215fa3ebc23f044d1f5612285668fa70f1c2bb47d186120eb23e7c30907691f36286846c8f970fcc2bf45c9868214fa2d8c50d08dd16be24e85668b53172430e85b08b3b16bc00d42c98b5200420b8c2d506c5026e0b7817107460e8404c809b05e60bbc2ce427f85560c44164427d84fe004c13e47c98aee15d41f087848f2f0d143cb47c7806201b23e2c14102d11f0e28e814508f91f063a183068f670b743d947bf863a0b0a3dec47f0a3a052a3ddc31d0591124e24984950922192a249c4930dc91ee621c84648927124c32847b78912124c326472987a61ca23dac1b50a8d176630885d88f67146c23d47b185161e4a3d7c19d00311eb612385688f57091c2b347a98a26162a3d3c76106c5178630985e08bbb18742ee44f384f209dc27947a585aa11b23d1c43b0aa913ce27980188f4317ec30e85d48f3f154c261479d85520b823cdc23b0ad51e6605582688b8313bc00c45a78b4e17023cbc4ef0aa11e1627987848f2b078c14882628f270fcc2c14791882a1e3e296858a8f1b15fc3b385f08f1706f40114789893a15923c3c23b0ad11e1627a80188f071c3c2dd45b58c2a16d23c0c30507651dfe2cf84708efb0b0400c45bf83b608ec11245a38b4616fa3bdc40b06060ed23bcc4f900311dde28c858c8eeb0e3c2b54773871e15a23b8c30507691dbe1e183ae8edb1484011476b83b608dc1134769848a15aa3b3c61d0c351d9620683768bb712642b245a58b4a176a3b1c4e30ae91d862f086130c411d7e14c829700451d760ed823b044d1d6e30e85fa8eb30c7400c4757818e0fa41898321098d1d0e18987428eab0e3c1b9475388ca118c18f84f100311d462328463063e0b0a3a7c3350e911d3626684b0827704ec250847e8e97135425746078c3a181a3a4c1c100451d1e28386d68e8b0c541d94743862a15ca3a0c255075d1cfe0b982648e7b0a5414980228e7710fc2aa47398a3e162a300c5cd0b3f184430040018b3e000239bc0ab075d1cd602e82128e6704d4108473188261cbe20880228e5b11042aa472b88ce118425381248e530f4400c472784ea1c32392c27504e60062391c1e90e4307ac004471f898613240d0871d862a006238dc2fd00311c6629587178a52008a2d7c5af0b5700442d0c5a10b551c56283846e8e27111c18284c68e231124004459d800200442ce86150b511c3e30e85c88e1b13ac27480188e170c0c384c4110759185e14585808b3f006c2cf86170b5d1c1e2d7801a8e0b0ab415584c08e0701941ba4701857e0d6a37fc0b70031) (ReplayFast.packedGroup 6 0x28c61f987d8945f078c1488222945b076c4258a15000626a2475c49511d528ae023824384860822514c1030295264e4c98604824f03ec0934a2784e215e209cc13904451e0e10a878302ad2896002804a94471f842c24a2183b6256a50fc2af05c1137626e8572916b0fcc1c087350fbe22d250ec3f702e121f615f887c943712642b349ed85aa27b42ea4a19860a0eb250bc48b13d1285610480291095284e073842494230ac41704a0f8156099a044c08900a517ae2cf86230bd5283624585c8941702ac1d94a09855a0b12503c2ad13912816437814a940700c42aa4a01808e0d624ffc4e5057a130419a82b493fb12a411f8566895f133425749378e0a24da336c66d0d2e237c34849a9844e26a411249fb818a1efc002804c93f3060426349f38412081406189f293ef09b4137801893eb077c21f8209040a118c23280c3063e27ce0d0801893e3038c01149ef89421da24f6c5dd06c527ae05280c893d30e0c46349e7887e119a4f2c38f06ad278e19080c7003127864ee83dd10a61e144efc2730ae927762bb857304ea1e124edc70d04f215da268c4d105de12ba4ecc43d087e00224ebc1df13ab0784004498393060eba4e9c0c300952746333865b09160b5440a89cf8a0e19924e6c58f112208aa319c9cd0422084c09a805d0c65273639986c29397031c05d826493930c7c16249c787ee15fa4e2c311060d270e05c80ac938306440c149bf817602ba4dec441090526ee103820b048a049a4dcc0ed086526de2208527131926d606c806e93670fdc1b249b187ee160a4d7c3ef06c925562508954935b0eb419b84c0935714a42088592935306f40a6449f893e11f24d3c17f04d126960e082a2934705fc149826893430614133499f81a601d24cec4a10ad5266e2b48565094e092a2d4c0790b5208524ccc14b0905265e0db8184932b04bc44749938ba208524c8c3ef101d263e1fe858e931b05fc261498b81c603741324989872615a20ebc16702d606c40eb4987872a261612485688fe70b543f9405b80b604c24c1c32f0765260606d829a92ff035c077497d871a0d624bdc4e709ca00624bcc047040d25de1b38975902611c24b9c7a105d125c613b827900311d662ba857304ee09e43ac496f8aea15cc23180c70f5d25b6139827510aa006418f857292d718541e685770ae609cc13a8969863e00624b3c263032609a24b2c7f904ce06e42d049638242118a4a6c3d70ae615dc0d0894d00320c6c4b0c42d086e035c076494d817e030c4a6495f852209824aec3130031256e11d822292b3036403649578886111400441a9842606a410a4955828208fc0b3495386b20d6c063877c915b154c456495186ea0ccc3ce494f866a1e724a6c3d706be10dc2188329062e0d224a4c9490d35252e116856892930fdc34e4947834209ea4a2c82b06b60f544a1c2a9058925061e18358927f21741ee8576927b15fc3ec850b0dd51de627b877892770f5c1ac4939855624de18882c4926b0b54172492d925a0b92499c39106b124c61e68358925f0b0c23344d98d4621ac35241c9839213642a0492d8bba17523fac065072a1fd2495c3bd001124a61a082ea924f0d042a14925905624441d74915922a0eb2491c4db08c12486233891f8bde131a1dec1e70aa902661de8098923b0ccc20f433f867e134429f491b83ca24662248554813302641d1491780160b9a48ac0dd0765244e1828008922302dc015804a921f1c342bc433d89c615e2168c33d05a20ba2187c30f068d24361dd869c8b6b0afc1ab42c98b6a0b22485c395026524262bb857509f21ca2483c43b08c5241608081829207102c011490185ba008a460c8c10d4923fe35285090d4d23f602e862691f710ec273846685d7002c175485b8aee216c2b9485d8e1a15d230ac3cd0aee15cc0d0885d0c2a138c27b80190172030c1d9835d11f30cbc4184615879a15dc2b981a110ba185406180190e860ecc01584d68c2b06841e6835d063e0b1400c82ab0c2923de284861691eb142c30b48f391ba1a82478c3410716108a477c6a511db15d42bb83e10e1923ae1a085090a7d23a61c7856491cf0e44099c06506e504c60998131000123962328461033e0492471c0650449238634e83f10d3d1f0627187c110aa15ca46fc1350b61237624c86a291b70d0437947c189f210ec2ba819d0326119c26184c7057e0cc43e048d9917e15fa46bc5f708451e36285878d0fd1235621d84e30ae615d4230831d11a7031c1f248d1800e03e43a848cf86c623362f8880e91970dfc1be86ae91931d842bf48c785aa2052462c28b0425230e19a82de91831f6435348bf8d46142c35348bd8872126423d48bb857e0ad245cc39b0ba709042b440cd8532008a04ec5d30c0e026e04d84b0804f033401380b301391b4e12085668d9b19741f7865a8d7b1b4c35e86cd07ee1afa35ec3f107e61af2369c6df0d960fbc369417582ea131245bc35b05520dd22e0c1810b8122d602e83689167051424148b189be1302457c021065e22b626485f9030518de31b884d0c6522ae07080729153229434248a7851619ba452c89d0cdd228e44e867f0fb219f2450c6f70df61bc444fc507095d135e06e80ac89ab135c37984d50dc92276145858291370d0400582e891330cdc29c8897803a108244ac449083b077c2aa4419883a)) (q (ReplayFast.packedGroup 6 0x8c0dc81c10f16001c5a0843f08ba130c08584d51062077c0f28aeb075a2cf405c83ed0af21b9c45984a307360e3c5a68b4f8dea1bbc36486f90c72204c3404b4d8ab6195a409c05d10251b9e1b582de843f087c2b444d580062bac5988358899b135426686e696832d045a5c449160d2d0600e800700062bac056801505892c26580800716822c2421f845d1692008c05480e3076220c417e82c2969307a40de8b4782f6042a5a2c295004516562ca86a6899b1bd426686f88c97192c37086e30cf227e43f088de9687160c2c08b170a162c62583c1c10372130a57ecafd160d2d0600382c3002a0c4459ecb3d167f038c06d83b0967b000c05683b29677007c59cc02105412cc605b80ac9603007c580802116620a8259bc4a3166b2c442ad8b338cc6196c32f866b0cce29b45964b3188220eb4198858a965f1fcc2fdc5fb10992cb6331865b0fe61992595c48302061552049c091012602f40284b0183d21cec5808007058a005c188831716552c8e59186fc96570eb419b84a9004207542a64b278dc61b0437082d50f992c7e371850d0dc12c060f4873b03d22c544c182530af22c0458f840b065e0fec4de8b26965304d44064b2789562c4454f8113848a044a588cb110df12c9612282049647155c3744b218aae1b9258fc007075a0bdc1624b1d8dce157c3344b1b8dfa1b241f986dc96072c0c3604b198dae0fcc3614b178df61b1c1f986da962b11142aa4b1385aa1b1231dc63b0d952c4637e86c90dea1b743778a6d0fe52c3e2868814961b1bec376880d0de52c2e16a86ec8c771bec37b86f113fe18ea0a8c15102152c2600382c6960f1b9c2ae86b88b37166c37d85970db5166e2ca859b0dbd2c1621f8a3496070fcc36a4b0183d21cec20881e9075a155417b8a0895ff166c34f4afd8aae1564358467d8cfe19f433d884d0ced2bee18b82c295f307744884af794c210ba52dc9f714b52bd606f80d904d12bce1e7882a8e0f0254439800e85130a1c144870695e317d42fe4aef88720dd41b9833314212bb618b831d086d13d613b84f50ae92bae4c1883107652ba61e689090ae6138c3bc80b901862b9e4c183b310620d720c7c54d0a8e06bc0c784a503a92b96291859295c7275c2aa4ae18aa6082224dc439093604543a84adf808e0e422e2c0dd03c609a42e28193030905260f380230292299a56ec5210b192b6e1ad888300952b661ae807f06ad127e28c849e95af0b6c004423d847a003c0464ad5851a0a3c0114ad383661532568c33701c61d220cdc54f0a8e066c0ea4acf860a060a55ec1db046e2af2480c14912020dda566c0c500992b2e00c82c106ad2b262218008958f0e6453c8358949714b452549f3824627cc2334ac58522164a534c3ff14d12b0e08180fd02c92b060ef8008957f21042c6851f00452af60a0822692d320ac4f280c312d11c6e1d783ad014a1c6a55dc4ab0f552ae61c783708b5b09cc2d64ab787ae15da55ac77908b2030c1af44f38f9213cc559c5750ae62ac61ef8970901b143440685b08227044c1024aaf8aee13cc2b948c388fa230c23f417d82fa008a556c3d70ae52aae16f8482955314bc2c64aa78aee15cc13a877885df0bbc2ce4aa584e62152551c0af0032036c1398aa182ee098254fc5570ab6198254ec33700452a6e28a8517004526fe133826101b626fa54cc0a500310f2e1e783cb00312a5e1f7817087230e441ad4a95808e2a4e0608358952325c42ba819f04152a3e1f6858e951b163450b822a95170c7c190835c92c704844b1846515130c7c4f948238a16122c4114a87886210d418c8348835b100c0d6858b052a1d3c1b84a85833a031c1404a838342067c1064a818e1a130a3b2c331076a1d941d68a7f817628c253ec02900d9171607185c49117154c23f888b14f706fc0a54a7987aa0f6400c4a7783ce000c3ae823b005221da511c37f02e1218e2858a2310c529d61e583b28307131c26081bb030529ce2608a73098922c628988b1098a1634539c4490372060a538c1db0476081a537c3d107a625c442e49db93b615ca536c6030b6e0dfc1f9817088e304d4247847090270b541c187f306d3204c1b44a6b865a0abc1834a6985fa00641e4809f075d299e034822a94cb00140374a638a5e164a518c0d91461298605e80ec94bf133c3324a5d81c6036c1d74a5b814a099a52cc50d0cc9295e06f803494ab05140114a53864a0c3a528c3490859293e1c98370949b0fec0114a4b8a5e008a524c3130611291e06f829a948b004c1f54a31805e02b2403c58f1462162a15cc49105720e1440349cf8cce273c3314a43827a088a520c0c3050528fe11f826902020532496c297125928f620a8a3b8a52162a496c52b0b19121e1bd848705aa0ae41a0892d02e128e60e0853482d306cc0b44a3181be1d3a50bc1bf004501ae035837285eb111c17a48818b3228c2299c2310e6914c60f3888087cf14c4010853287c70f8c00a83e693ff141c50b42f585ea27fa43ec2ad10f9221e2a9888685a30dfc16848af866e22ba3f9c48b0fe527e628685809167111445949bd889227e249dc52313790e361c6893a92bf078c4af48bb887a22ea482c1b71209287e1968a1e940f115450349c181f627024acc02f12b126d601789b4946f0a2c108484b8006046c4254a3583d21552519c7ab073d) (q (ReplayFast.packedGroup 6 0x11245c64929881a0dc2150c1dd15a10a7658381790986131c181853884b31ca4129c2731211093e12c824f03450866089825308a20864583892905422e5414e42a1800e0a840ba4937874a130419b8538925308641298451160e1174089831d125205d4253892f001e0d541a7855510ea0a9414d8a4701aa02344cd4929874a16242604611840a08340f0804c854b155444a89d482eb001418281748433094c22e845102260c7415b8b7501c6086415482bf054a184449483fb07920f1c2138023003206e40d981a304fa1e1c14e492981c624da308c4a709460fb41db828507f2184414e8379072a206c4948b998d561a7c2cc86a6925312145c585830c4218942eb85f712521abc35b8b8f91e218b2494c6a70ac218f432f89290c512e2e35d8b818ac219aa5a8c3c900312b4e071840b0f16008c0e08482854b094c10c82bf0552001c0028b7501c6044c1f6845d08a20c7420683fd0b1210442aa875f0f16008c5a881ed09062b4c3ac83eb018a031c5c042218ab22d3a10ccb7501c6044c129845d08a22e641e18355069e0f3410c84990442108459b82a504762da2110c40b0aaa0b8411083748433044c5cc834f06aa0f3c12983c316ea114420684a70ad2003c2aa821901c625fc5c74b7582262e2c5ba48238d6e1ab435d86b305aa208a5d1c20b040a08e40264ba1818a031c10542a5803e0a925cfc23716d12dd60898b99079e094c2288b39172a155440f8b7507692cb65968666973b1bd436486ef0fe61be25cdc1c10b152e66129845d08a2044c18e892e8217042c0044b9784722da25cac8750aa92e464028008971b00d40044253822629cc1e18b91171a038c49b8113063a250c539834f06ea2e44504825295a707045694b938d52165c34f42a580420a925c8c11314e60d3c1e1831d171a038c2c4840d08222d7c3c58b51004615a40d982970a9a0b140028007055a155424181ed048a12aa5c7c555172220140188b8e9723002403a81df171f02341254b8d82262dec5c5c005055605d25bdc113063a0b120bac17507692ce600f80db10620ed2539c113063a0b2a49bcb39084118461ba82538aaa0886110829c843f25c440841758176036c05641138226087c0ba893708a22c1c12982bf14ba29cc38542538c2205d410f86db04a52b464fb820a926f05d43088937043d29ce5bb8008926f24e4129470b8e6e0022308c113043e05d413fc73714320022129cad1098a09741d9417594ba087c0ba8451160e044c13f8b0704a50a86071827f915e008a129c611004505d60ba8a5d0542087c52e81750e16008a0bac21f038224dc0e0817514e5087e089827f043e094c15f870996822baa129c11304fe117410f825316f6114436d8709170f209c15145958e6e2dc41d64253804206e40d9883114160ecc0048253014a0af42ca4b7780460cbc5054b638c9e1bac3628b870c69237e37a86810dde237c3294b3d96ee1bf2347c37706e20e544ac466d841a2cc41d9463f8d1e19b431f492b97161aea36dc31105560b0a324c6db0dae1b6433b87150c91087e5bd827f08a22cf414e82a1004220c410f8579076602e41de80ac843f2cf4089829d04fe114410f82bf125516560d18018843f2d8c1f68b7b167a0a840de829d04fe117414284850946126410f8b8d0d52165434c8b911712160c5c786210bc20d8c16a86a297230df45c7c55b0cb52e363ae823b16d22e1403f878697170df43654b898dee1bec36586f105aa141c40a421f837a0a741fc821f0eba2de25c3c2d5122d2e160ed8a15044d2d8e5bd8b3d16c60a825c1c6f7099e1bea59ec27f08a2044c59e82bf15d615540198008967b2dec13f845d08a2044c59e83ed08221624206857310621e2c5af8483094615541d980331662135c05c875f03da2e061068247169e2dfe2ac88138d6a1ab433886b30c5a204c35b4b7d8d361a8c3f986a696f7007c4188b3e96f32de435c85610cd12de62ad85590cb12dde2ac86ba96eb20c45b9c02105352cf613f8451022615541d783ad00662dc2592c11d164909fe13f8113167a2baa5b8c2ab001109fe2b9827e96df2b5c1ba4b6983b608225abcb570761296652c866296cb1f8c2c34b5796620d6213fcb5704fe2974150829d16c62da41cb8b6506b12db6020800896d300845b4842096d701a40044b69871e2d9e3c38b0896cb2cc45754b6380422d8641883ac96bf0aa416f4b5d8dea14343774b5784fe044c57580db16960fb4208858907fa10343c58b510046036c59881b3052e15345ab82a9055a120c1ac839b16b72d645a74aff95fe1a9a5acc6a70aae18c633c86e30dc21b04409863096af002401983590fe2158c250887716ab195c5a9c55b0d512d4618b8346969724e41d649998942266235fc3850d7d2d261d98b4181560022580c25b0aa91c5609a871484ff2c0413f811307662cf6055825b00120ab42aa4b01960209fc59f82a104fe1c263848022966300ac5984b0184fe21fe1d9801d10fd166e2cd86fd0df2166436e421f803a008410f836d084121fe16382cb000a21fa26ac015002e0a02089cb0114ba008c26a8b3d1696044a59ec43f08ba2d22089c4d5160229740118aeb04a615e40f481b30382044c5844b1d8d5216562ca86aa96132a7c58e4113962a001c584811309552c262a68317058913565808b0914ba) (ReplayFast.packedGroup 6 0x150426786a482bb0ab415482bf0576006449584a1039e0f9c0ae89f7161124ae0b984ab0aaa09545ba81a3036a06c4241463f8d5618fc2df8b0890db2e4c355474197a22c222cac57309462eda12bc2d506fa205210cc9f704c105760b9815d034505f648a817d1776008a0a8c92b1711042e3dd810b137a08641d683af0b2a21b43a0883104ae2c540ce802104ba11442538150843315cc10c49ed8d821ba45938a6d0da923e653687a484331eec4de810b11f20ecc12a80a504322f3430982c482a3209c0a849bd82161eec08989bd0b2a21b40f48aa0937b23e45a481e904c20426084855482171eec4f689bd0e6e0eb41d7871b0e8202a40ce83030012112408549bd82261eec4de8b4902261eec4de882115331c842aa49ed8f76044c43489ed0e15295612f84c693db044c3dd886913da2d22500c4c704be15524f6c3ab0e42098a4dec9bd07560b1a410c55307562082434c1e910d10b1e0f482c692b329cc2bf486d875a0ebc1888a9890cf0ccc19b8482901307a42228a55168d1f662b086988dd720243d08b9c82bb05740e142c7830209a210cc7bb022607741638219063a0d541e589f710da0a8210cc2c70f7607745e9821906a6158c49c82090aaa282c07f800884331eec16381dd06b201045ec82c706b2010450087bb17a607740898939058a097453a86eb04320022375c40b05c21f644ac837484330adc3dd82c7144e2f4c5e08a0102260d6412e83ed127208644de8867095201042428b190b7e2c8c5c986a10d361bac2ab86530dde2ca434046eb8db218d41c586eb13da2d8a433c4ab048a15a210cc3ed122a0d640208a0103ba219c20887d90012289c4de821916b518c631886e497b32c540044bc1858e0e5c4a0804917821eec5e982c517ab0c5c4b042c797aa0b1a5ebc0a907fe0ec25eac7bb17a707745e64bd183ba15525e7c6a916f7156434c47d98b7e08ec3ec8b7a90472cf453988230b02156431085ff17392d1e5a38022978b104c0114ac1937a002240fc4c1177614e23ddc7bb0cf62f145848939058a0c745608563103d2c663ec806e912f008444b463f972618fc5d486a51152143458c4aff953e2c42560cba706b1207e00a831d103e135410383530ad118fe21786210bfe18fc2ab864a8cf32eac4d4464b8cf20a2c325467b95822ba457f45b1826a1902172c5d70bfe192417287cd0b6219ec58586c68cf7175c33d813505aa191231bc59b0c6e2c425abc55b0cd52bde5d38aeb1062007c5984325803e0c9457b47fb8692007c1948b568cfb2eec0be87fa8c6f1aac5398ba90c42188c2e585ff10161a6c324863f0cfa1a9445387350c6d2f36228855497972254004447382261eec5e5849912720b1400a831d103e1554239858c8f7718542b98575063a1eec394819d08a224ba5e5c11315822f345e58b08979b163c3b6c58d082610443b64bcb92720b142558015063a1354122881f174e081a43bc1db04762da42aa80ff10ed2f2644a8b6c958311442aa8ac116a92f1e2958022958320145604bc5858e2bfe22887bf0db611744978015103e1552465caff0d511afe46586bf0d590efe1df86ee9253082c10282470099207e1d98915103d219e4948867066a0b82404c6ef0d921be440486dc885f237c3f0842e9787076c4718a2c97830e645004bbf86e62ef619982e09147156c3314693899e1502348c8a30d261a42589c02f0011297e52f86668fb3038406c83b08d271f6434949ad831e130a0bec3031359042e0be810a9447076c11b8204926b02e440f48db86060fec1d6410b8986285c08542e58dd6236c58982e48a870ebc1d98411106106362a1818d0a7d19ee33b8673068224d433d46d78d661ab451186ae877f0efc36b4bbb898206ec2634bb9803a14e25dbc6a10aae1aa25a5c55b0cbd2c065a58aeb16020d62526c3ff14992ed65a58aeb06b2104c5984bad86ea2eae014800897531aac3e5c69b0f961a7a388c3750aaa01a43884ba7875a2c041d94b7b844600240a1802296030374598499f812a21e44cf8090885f1a5437786f50d02143430b4339876210bc0688b5684bb24e4162831d0759086656e802282c7155c3504113890a044c18e821916f60aac156825d1672058c22e82bf09461264253882716020ce45d482a294e729cc28585090dd529ce376850d0de50ce61db82850e52006405283c9076a2cf42cd83ed0b06093e31085ff0c9218942fb86990fd21a9a0b1c21916f6097459c82ad05520aac089831d14e60d541a783cd104e093c58082a3038206f424184ab0672058c2b4433985422c22127c21916f60ab40898a73104e0f2c12e8b3905520aac19c82a3095206cc2aa8b75049d0ce61498339175a162c195802296032eb45804b7b8432044c18e8bb117562dec228845d0932129c49783cb174e0a725d9c28d00452eae089831d176208645bd845108ba129c49783cb16722e9c4138bab0545240e4818ab89757044c18e8b7b08a211744978bab07952e9e14981d9174d2dd60ee8b749763128c1624baf837206cc0d149a1851a078c4d04a9d876a02ec1f5425d855a0aac2638b070e0a09741da80e315392eb6149872e96032c041da451f82f2131a19cc293052a008c208851f06712eae22e845104322ea60d98ba7849e155259cc0e316712e96391855496eb07a40944ad18aa6)))) (q (q (ReplayFast.packedGroup 6 0x53c0e1810b063a24bc36d8005076a02ec00c863f04a62de231fc9f703ba24a2127c643026a19c20a7c1c30226163c0a741cf823a08220a7c1c302160c740a7894315720f0c12783cd079e12140e787bb000a0aac15683b5015a007c40f892a839f070c085831d029e250c55c83c3049e0f341e583550226086457f83cb039e05e4389414f82160f2c0e18113057e1eec0a780ab001207a45e6424f8386042c18e84a312862ae4254893907860f341e58355079e044c24283b5049e1984518863e8cc32c2410cc2a103ba064410c424f8946070c085831d12862ae45d883c3079a12143828505049d19262ab8b030d55093e336886d1751073e1e581cf0aa611245a08966839f147c1d48720829f0ed40a7896703d62dc20e1c10b063a073c11e824f081a070a11ec4990595070e085831d039e0b2c12784110826044c08581c30b1a285c282898f063a073c10d83a707da1214228845d125e1afc0028007004614ac465872907a61d642ba84d712fe014410f86490d4a08f402a83698d360da4351423d8452158c11e869b0c5627fc35146498cc21b1a127c10b063a073c10d81c317320f1c58e421b89460b2a0e7c10b07860f340e18113039e1db446541cf82160f0c1e6886d0385064e0c984c68387086c0e1840b081a0fe40e7810b074a0fb418e83b7090a0b2c2288499094e2f3440f800f0c920f4c4bf824f10361fd45c589590c4a17dc39f87dd0ac2197c47886288fbb2e3c357473f8d6e1584333424f849e1aaa375c6510dda19fc09a8b0c8c93129c24c84850dd62de440d86488dd72cf41db848503c6093e12789588437042c1e6834f0386103c18e887f12860b145048375000a086c2aa447396421be21dfc6f90ab6199a10dc569043601b41238b088387073c08583ed0226070c4c783bf0e520f343ac857504e6064c23987130a861b5e35f86eb0dae15844e886628dd7178c2cf81c486d31e9416a83688cc31bb45858814877f042c18e86610596042c18e81130386263c33083eb018e03142098411039e0e941f682b7090a114422e8499179a24bc002800700462eec39f884d0d7e1bac0f683bf04191cfe4e581bb0b19198643f8bb68387042c18e81c3079a1cfc1654659906e19642ae86608e7f042c0e183c70e521f741568897079a073c1f68485093224dc44441c382160c740e182cb0e7e225c085831d0386250c0e7835507961f7400382ad111a12844de82e5133221dc58449bd8e7e042c1e587dd0386073c1f683b70e0a141444ccba90c4a17dc0b186dd0d92203c37c488d8e7e042c1e581c3039e121444c888d12572c4446fc55713da1b823eec10b074e044c3ee488d82160e9438284c502f21eea39fc1c302160c741e182ca8387073c08583a507da0c74089845109321cfc44c8897098221fc0e182c290ff042c1d38113057e0f2c3eec7bb0e43053c39089668e7f126422881cf02160e941f6848507860fec40f815112b218842ff8b7b1739073e085831d0226128c2548bb10596003c002834f079e0d541e683c30eda073c20788b7161221dc036897f0fb9073e08584a3063a0b2c1e183cd07960d545d88005095212741d38113090a1cfc0e78b0910ee223431f41cf839e259a39fc10b09460c7416583c31762127424287050a0a2ea4336c6210bfe1a6c3d286a28b2b06ec0db84828a8710442098aa90045135e139873e829f07a40bb82688217042c00282ab055a05740a783ac886312ac58485bf133105f61cb843082bb15e41d989150aaa09544e1414f8b2a042c15582ad02fa0014089814f02ba104420980230cda150c26b8015081a104c208898f07da0adc24282cb176a0de41cd8563112216345548a170dd608a45ac466d8826150c00289c3131e0aac20683ed055a001c15b848508ba0afc24c8bcd0d7e1bac336884d90362de2336c1ed0cda0efe1238b7e82bb053c2ca83ed02160aac156817d02260efc010801d02ba21fc2108afd090a117424c84a716f2192411d8bc28c932cf42cd842f0d22188431185ff1016192435286a7109a1a8a43fc15d077e0aac43f815d163a0fe41f68485093222260a8874192b2150631085ff0389057615682ab000a0afc0ae82bf072e2c021dfc3ed149a0b941df83e70387070c57e43e78816103c01141c3800e129c24c814d0b36070c5108b36877f293415682ab000a0afc0ae42e5866e14da0aec3ed076624545d38b0109ae270c579839b0ac6004c2aa815d09422bfc58881db16b105764448b08829f16540a788cb02160aac1d980a5122a044c0ae841100460b9457e845d057a2f3400c825504be068c0da858c85cb0ab415f8740839f077458441c596fa1a920aec14f02160aac1d980a50b2a0fb4156817d022607140ae8afd055a121424c84a7104e2cf446086210bfe2dec46f41c585560ecc052891507da008c19b840b038a2bf415684a7104e070a0e2c2ad0552001c15f82bb104e00644cc8aff095607744fb8b2483870ab4154800713322cf44ac86210c4a17dc24285ff0c920adc35f82e50dda1acc1df87e8829f1654089898f163a042c155891507f6008c156817d0226263c1d980a50b2a05740a784a715f9053e155891507f6008c4c783f9076602941f68afd055a001c2428499057a209c1f38151029e00644608a7302e6188431181c30bfe202c0e28b9d0d4e) (q (ReplayFast.packedGroup 6 0x10723a4c12315c22a0c2334545829e25ec36b41cf9666163a056c0d1179e0a042a2887f048a22d44358895048a1d2409881cf015a002243fc545048a2f3c068848510fe13ec0858b030ee627b42ab8b1090ff0914068887f116b24e412e810b075a0aec2818355150521fe3468245026202b45e581cf909a078402081cf079502b630c80ad05c521ae435858e8ebf29cc28386f68dd72c5c3754281979e08ec0ed875f029e129c098867910fe0f2c00c89e5109a0d5c1cd8281040a046c4d4800905f22c6233cc453089e19e23afc1db04762f3c06888b50e9215544b984fb03e2042c098875f0896041407f875d12b62da414c804700dd1d7e0ed8555015a0acc3af8a7f0b7d25ce2c7858b125a14a406648b5916a13ec0858b03090a25cc4cf8b1096070f0c1cb835692e725cc4cfc38f0f0d25ce2ab89ec916b076c11d88950b2e224c12e8009109a01041e5811d16d121ae2c58b7314711abe35786b4842f0b5409a82168d5f1abc59786ac909725cc236476f83be212a36bc43b08ce1b5c08d8b908ecb10ec40d474981a211762c787650b16117451e87488a8b12ac068c6a30a8a1ea435585450ede034434684a909461a140078b090b2e1a5434d864105aa229c315866f046622d434f4695808e091c1cd899e8d1b0e3c322421790b2017411982170bcd174e1ce85d28d030e743d6464b81f20022322cb8f06e5165e11d889503b621dc2aa89a9088e2eaa2a2c6a30ede151432284a3090a165c34a86fd0dea1b745ae864b16361b2416a837f1029192e37e838f0eaa2ae42b48055059a08b43e686050ba223145b386808b2f121425184a90c8a15143b785570dd21b8c34686d50b2e192c5848787071e2c0c59387e110d515163b783c3072e10b41ab854502151dbe2518afc82fb001403640d187861dbc1cb817d01a20d625c7c371143e29fa58fca590cd51d2e58f86e88c8b12a425184850b1e2c3439c858b0a0a1484011829901b60ed417686a3171e1b243a58644971f1aa43d2874b8bfa17d4352874b0d412e2e1e6885a8ecb162c3b2858e971313dc1e885728ecb1d9451c4a7f875a29fc1da46078c0e182a08cc4f90232119a5bfc69916fb158432b4b7582422e7a5b9c01f16e502b600f800505fe02b41da4b71803e007429a4b638342082a3b2c3350ec91f3e01787cf076a0c4c1d7419183221c4a411c3051432208c4de4b5b823e23ea5acc55308a608125a8c3cf079625ec47d819109852cf659e858e968f163c0e080cc967b070422e874f0eca008a598c32107592b9e14a89ad91e20022458c43b0a26136c4588ae7135903460688b30966f0c4c1da4b33875e0d7406d8b308bf30c0c2fc4abf85222afa165c3a705952c96129821a96431acc3d286ac961b1034585cacf0e72163c290845d00452c0614b858c88bb103406f80db08ba0ed257fc2930b820022573c7a908220d1a458c015002e22c2412c0ab104a1c82098c01302612b3e206858a916322c400c4aa180c20022458c2fd11612a761e685770ae609c44b8831f062a29be5d3835c94b71c341e987278e4e15da52bc1790e41291602289408c130294304898c8c2304743084a3194de276a2fcc5f90e3527ce4f983ca817f02f405f82068a9b155c364430f8a9a0c3c26245c3876a03142e1482f8372098a10bc5d1042d1f260b9826089bb0f343e484dd0ae61e1441780b915cd283e0f585548273079409c49f384da04740ee8204937b001c2238ace8c9307ac3248a57004510c622383050862145c0c3498d83ba296c00c492b815607ac324877b04d2103c0bf80228b8311240f485c091e307ac324471b87961c6a44cc9710af118662238618824f0644093488d81a202d605a80ec90ff005c4f9484d80820d7219ec84d02461ca419e484d833a138c21d811b12e20bf40c1483787fe0eba411c3b5017625ea33dc05f001119e60ed8467041210f421f86788263012433d4039807204c20a7c459029d1f761e583ae8e73104439c47bb85aa1b223b6c2590ae51cfe13987288e4307ac50746d7860a0ad42608335103d19ee1e5835c84370774055821b0e6d19861d783ad014a0be400c464981561cdc4b38263076a0f2c28a80c70b870c4c1f541138bde044c09245178a2e263228ac3c516a1117650f837688630c0c28a84c08543048c15042cb92ce0f2a0e6c01b0b860732129c0171489086e1da831313ee070e3fc826703720612089c19d04c9042e0e181130b1e053c085831d047a0f3c24c893903860ed410d8a31058a0014056801d003e2824003894315720f0c1e6849d076e044c12987050a0a166c44c86491635094e24e84a1093214dc218421b829e042c18e823d09320f341e58355022619820c3c02301520ed20a7c14f02160c7416581c30226163c0858721078e053c129867b03860aa41e982ab076a28c41bb831d0436129c00280ad003a0764003801f0e521174228881f030e068c4b88b3317161b5c2b086af07e61ab2390c2530cf60aac0a781c302160c740898721131e2a72390c10b063a070c0a7845d04a619ec15582a904361c842538007000a114424283b5017628c40568019003e007440f814d030e2c740ec81a304fa1d74355842f10461564343c8a70d0d1c865278a9c8d8725c45d14671914e1aaa322c6450d861fac339466d86821aba129c45d08a2) (ReplayFast.packedGroup 6 0xc445604b978946121c11d856b073e128c11d899f104e10f40ee8b9702422e7c4d44b97894608ec4cf8b9700760022588c93716fe18dc58885590d661abc35b4ac1857a0c745a4493796fe121c40fc1dd0f450bd621d84e505fa2eec40f867d126e0bd41da80ab15812f06233810b08c52ee639481790a3e0a741d4c3a904c9249e2458926976b008c209858e97632cc45d4c73d082228ea598c9a313562cc40114a7f92ce06124eeca7f13b92e8e247864091370b5444d4b9f80be2762491c4a312452e3e20982950b1d2d1648483c197121c92074c3c101d2109251fc1e30fad1ff628383410fe6122c3fe473f8ae61cfc2ba49a3947e07ac05589a2966302a41638ae7803a104c5738aff860a061a51fc52b02fe2bfc223895b860a13223c2c9dd07a20f4c39287850ae91ab60f18225147e08aa2b6c225045608fc0a6454d803a02a41d783b5062621c412983eb04ce0314324854d0612001c0c2454d860a0604004437d90821ce45e28841168a163a0b5c54d0d81059e342865702d618dc351816715060ff41f6856d163a236431085e10bfe1ab41be869a8fe31b6c40f46ad8d5a2cc435b456d95060ff4251856d12b505ae32b8bb7078e15dc4b8874313b62a0c1ff87f082cf2a0c1fe86aa82a704844cf816b02ce06c40a949238876248a243c4870d452d46208841316a12dde3528b678c821c5433744878fb21a645b38a8316ee0fb434d84870cbe18dc2ae86d4890f195c31b84870d4d1d963b2859696cf2d9c5bbc5590d512d9e27a865696a3008c5a1c29715b92cc62858af789161e924e1c1d115ed21262a788490a911fc61d987f11385121e24386a0965f092443249f5894627d2595c005000e07b2590c1e50aa92bde254854895d315f45a147cb97261f2a058c0030161199600186648cf3114433c45c581c61712244c4890f49291616d8a448e2b123438a4ad1888e2b424b4c9e312d1299e0f38a668f832ba43e04aa38a46162c1fe8441080e1634071878b0906008c0dc84c9160e0c54535421f8e4a087a304c6090031192605586488a8b11ac2a240b1954602c24a6c397129919960f386648cf310e433c41c383ba070a475c4451655171600e85c48b3316644754a91802e2a424b2c1dd12c92b4e21d8b508433005c10c4ab586aa2bda522c44315a515c62b88ab48937001c24d488b800e222a46ac7c111a90e661cc8a4486fb0df40b84aff8a562bfa58ccb770e6d05d60ba8a1892d306844b44a9786fe2a5a08cc43f02312c5e1e683568dcf0ccc37349fb86aa27ea49ac2551269271615589c493c706844f1490789c6241a430c43b09c611844308462867b10ec271833d08c52bee4ec881a957708ec557c39f0ad51a361ca856a8ccf0f1c33387d30ae60684346827a95072f3c42d8bcf015a0f441e98729108a24243bc819d12de11a421e87be94ff0f1c53f49f5921213b44fa8573087a1ca40ce819910762bec2a84a7f87a20f4c39487850aea0664518c5510c1e0d1a4fcc39f0ac927d65c484ed12dd27b631085cb118a19ba4f3c9d90aa91946247848b0ca1229e00688fb0d4a229c28689f90c4219bc32085ff091e1faa4cfc11b13e925ce18e8460916b0e7445a495b8e92003447d86ab114e085e351869b0cde18ac10b864091f7048412289f502d6059c0e881528adb0e74123856c816b10cc05a83b091f310ec26d846108c61b6c48f48b5849215b244fc43b09b6118423186db0246046c0c1487f82361d42430c6db0ff72eec4e084c68f6f2dcc2c9475f803e2dc42c980db16720ebc1da825306261404184843d08c11d2611d85668dd7157c331465587261592321c2310c5502de36e85570da9013601580b7009918463db86a08ac31574350445d86420c642a840ad815a1854056885b078e1bac251861108ba1afc05689090c6e129c0a7858f0b16141424287290ae2067447d89e708ce28e443585530662083c53f89a904821a9c32a86a30ac21afc32186ad0cda18b416a87488cab198c31e865b0cbe195416a83410e93002c42546eb8cb21844056858f0b1613d45188a3906620eb41e886c312e21bac511886a8dd702b430884f51462162c2c78a3906620eb43618abb10d608ec51646c387a21ca44b8819f0ae91a3605c83ae8c2302b4308863716fd199603489a88c8b138c36b463792122e244b845fb829e17ea308c659015a121433386650d1a18dc30886450d661574370464589ea28c4322468d815a13d435b855d0dc9199e1e387d30ae625c418a8b308c8b27b45cc86ab0a16191434488f90d15191628588610c4217fc2ae8b208c23091405682810c8a0f441e98729072a25c430846658c6e076c05685551462216c0f883d107a61ca408e86c28c6f02b425584f589ea1ca455745fb894e08ec33c881a86731fec19c40ad815a1a8a2a2c6670cbe2cb42fd8664815b1aa40568b4c85030ebc1d68a1f0d1d07ee37c850b0df9073e00f8bb882630c8428140ad979e02b40a78131039e04c4056814f05022f3c06883cb024623ec4354131979e02b40a78b030262129c14080d1090a1a342a281fb045a091c31b41fb81a202b45e7814f02621a342a284850502129c581859b0dd61d7c20e8749109a0d741d682ed001210f42aa81fb08ce2ea435284cb0c3e17d444f4749979e02b40a783cb0e920d442b4441d887e))) (q (ReplayFast.packedGroup 6 0x49c0618088870b2c142aa81dd024a118c0a7872a86db0c84280405380ca090428188e28023014c008808716fe13d41b68afd09460e140b483870d4510be3f188a8870f21b434286ab0946229a1c2c4a3113d0db60088b7f09ea021c0298a83081e102c1c28afd03b608ec251899f0ad60db44d4438589521da41b6874486f7001400382b310210cfe2548152843f077449480a5024f20bc13340ff93b21b0a029c6ab00221e14093808700a62dfc07f81dd0aaa21b4354821f02c506d62a88547036a075210fc13d07da1a8c3378641091e087a09ec43f0cfe2762093c08700221e1409e8bb681ff07742aa86090476199451680ff001210f443b8127009a0dea127c68f0769014e02980110952277457e418d83d22462029c087002212a40a989f500a6003447d818c834f0e141c5862c831b27d45bc413d8876248c26d86db0a2e28041f383b480a7078c11f882702e610f421f8009015601a42988035051e2b5458c840b0b8500463558011027a069c0298a8307da2e6435386a30ac206320d3c6ab0d4e04f40298b9915060fb4454862100221944311880b16fe17fc351850b049e15940a781a70d320cfc26586d7070d093e029801117322a0c1f6813d11521a8c2858651010e188c4058b7f08160dac31b8699067e132c12783878ab210ba127c89508761fc4127433f8a7e0d0434f424f887618645c841a7829e19145bb418d8d0e1ac4127886282d3091c346415384921a32008c011010e04f40a9800d15fa03a45bc4153872a2cbc3d68658802304f40298a8307da05a442285fb002103a6253824502a500460aa869f0d4e2e6435586990d2218942fb8623101629cc351862b070e03a4352848b06820cfc493880d031a069c00845fb894e21820b4c987010d04f604380531506103c205813d06da2dfc0b4875c827b04f45bf823b0bf612ac2b545fb847617ec2b5413d847e021c0298a83081e102c383839506da003409e84a710891d163b581698f1616fa09ec023027a05a41144707847e21cc422405380a62f3a328c6510dda1254326467f810e2c941404365887a002212cc23f10c905ee1da8a49075d05ce0f1828d1485014e34c80530ac101862ae86e880a701840b9843f087a154c31b817b010e0e54004825901561cdc505840b06da0c2401a801500a501860b9843f087a154c31b817b1732021c00480ab06ca0fb4205840f004608143838061049619fc2b54061887a10fc004806115dd1c1e055860900d20a3401a82630186014a1b2c37106e61f3c19683b482e71a64043855503d607a4413863702e60e540278365081e03c43b6877907a61d121b2c825050105ce3f28087104e15540f581e90c6e05ec5cc88ab07da05cc125856b090a0d945c04173810e2e640bd87e5104e15540f481eb11560fb420581730aaa07ac0f48009104e18dc0ae8779014a0ecc41888e50cff121435583658cde087e351864116521a920b9c7e5001e021c2aa81eb03d218dc41388ab07ce0fb40bd8b99076e0f441e98729043e0e9c028897f02e60994383808d050a08b402a869f0cfe0d94355467f8c4218942e585f704261fa433f415d82ba15e417c8724915700241b882af075a20961e8821f12111f96043855503d6209c31b84a7040a0e54027872304360a0420780f109de1de43a2c27513d513be2308579057a1c9210dc3d30e521de408f8462840b129c2b2417b810e13bc0ee88950f461554449821b001224ac05582050ef6103c56a8023134a05fc39089f704da0bf40bd84c489df13bc32c46c3946a002235cc19f02591abe1b88a1f075919f60d082828c13078c485824111c6102c56a458594b61cfa281c78b044d13be2778b78848710ec33e8243076513be17a843b09c61c945dc857887530ea428f44878fca1602121c0a512f5021e043869a84432e3c0114087810e2dfc121822082730a4409c42218d3e121c5bf8221010e13bc26686a10d46232c2ab86b889df077413885750aee13fc39486c3032a1c84494437b8406099a1b2ca730b0908160558825040a0ed2121c4f515f90886043848716fe22ac223844915fa086e138821b14ae002210dc729144e13a4304420585fa27da0bdc50302621d12043c487010e0df4043848716fe18dc0bd86af115610f421f836509de276412189d9087e07745708205007609b410d83ed04410d961b286988487091c121801704a6282c39b832f06110d96455843f090e2dfc043817b0c6e276434f837b0246121c0ee80ab0436070c1f68203006a01541b285e30b3e15645ce48ab890e2f445bf46b3802a1aca35cc6f90ffa1bd2359c0130a011abe2438b7f010e05ec0ee823b052228bc2df86af087a10fc4ec8bab015608644cb82688d5f209c24344ef8d661adc35786b882f718dc5d84087890e2dfc31b81dd126e2c442518b97010e13bc0bd843f13b202ac121896709e2048c129826d14ba2ebc58c424383ba086c05588ab038607fc01a417b83ba2b04121800702361d4c00a8ba104de02944c687f902f60a8c00f8309167d090e5608243155d2b0600981230ea52abe4fb8019014a070a277c0871622128c557424389de2b02043c69916fe18dc04385590df9021e588848716fe128c1238937172e07742b58379010e1a7c35183f30d4a1904286848f118d021e251812111f6021c1214ac188c2) (q (ReplayFast.packedGroup 6 0x61c1da851d014a11f41f581b106420c642a5421f875a0ebc054821f02e50d16478834509be0024052877087931e14129804d093a11fc23d851d142e06140548bd110e2099215cc6d90de60ae437143c592ae01321d4c1e916290d1631689b7004506fe23f847b037e14da1a1c441062a0f444008956862b013439b8956853b14dc4cc4281905a195a127c3d10e4a1ca41e9870d02f20ea209fc13f1089074e38687fe82e711fc50b847a82770b7c09d8008827f013421c849902e6209c582855503d6002456b847f08f6093c445813f06620c1429b4173809a126421c817303a6008412182b1009a12642b385db073e0eb41238b2f0da621c450241d382e623c40e9421f855e00220e9c04d0932159c2ed8439073e091c59786d303a6001c4728555057a0a020e9c43905be087c3a84173809a126421c81d304860ac4010843902e60a741d642b186620cb423d429d87a21c944138a04848711f419a847e83a7013424c81d30486013424c843907a21ca44138555042e0a061618b5f1115090e21c8737075e02943bc846308c213bc5af821f8c9611fa0e9c04d093205ce21c849b04361cdc004866109f213ba026c845010e01341fe8a83131e162c39e833102cf0ed4055825b13cd05461938434822f08fc0b9404d810e01341fc8a83149e05440ee85550562021c1fc8a8303ba293c1c986af143e0f141e48515076a27dc0558929022e00220a8c04d010e0fe4541813d16f103ae0f58798809b021c0a880eb010e27840268afc81ff26d413440b580ba18aa044c4a90ac9013604380eb0946022405a83fb07fe03fc0b38023053a01344d281b303721e5c2a484f1131901360e980a5009a13f410c8019068a1ed43cb41d383ba1fe413489f7035e1e5a0b3c087048603aa0b2c00711c903fe07580870112128c45a800d01d22dfa05ac08901d6128c04389e102ce02d40108343054623c40e9824302ca0f141e4851501fe0a020e9c343094622d40b283c90a2a13f40e9860e82cb10cc44683ae816b021c0758167016a02240b28243062a008c10f83c50792145440080fe843f1cdc213821f0236048c3308008884f27dc137834513710c56121829d89460a0612585668487128c1ce856482cb021c25188b5001a008c0e8879702ca0f2405283ae82cb074425184fd0032270c08f8a1702c902d649184db0db610c43df82c3068a10b41ce80b482cf128c04389e1003e00742b281670a0614ec1e4842909fa151a0b3c9230b8618b436d87bf167d022607584a3010e278412c87490aca159c47c816707f60ffc2138023051a0a7412188190111090e0f18827053a10f405582811415059e04380eb04b2174c25184f502ce00841a1819b066202d41e283c90a2a13f42a8819710761d4c15682c282cf021c07589e109ea2ecc478829c81d7021c07581518fb2059a075c08702a20f1c57e808702a20f1c28a80eb07920e941f6842b087605e44bd84c682a303ac1f6831502a2090c0438541102615743184541873a26141e0c4ab0ac90c56121858515f9054607583ed0a8205441e0854101d60fb40a88a730486021c1ff83fb0aee15cc2e9827504e21c9418a831b1416258444883790bf6194434d88c70dd61b822fdc1e3047e28fc3c582248a83078c04380eb07f6224c56a8827104211245a4442b8782054637886fb091605421e0cb1d0e81090e1e080eb07da10ac1218b1d0e8218ea140c30912ce0a0228bc43b104d10ae04383c1163a03ac1f6839d04861404328888887830f042bb42438f46063412181eb12250bd610b871d08c103fe091863e81d7021c09e8afd010e0bd41e280ff01d6145c2a082a30042200409e842a8a83145c1428087027a03fc58e8b05104e10f400480ab076a0bb42a085810de21b2c37d86f70dfa2e0c4508af10fe5160653985808a2f021c09e88f108572c14004843d06cb15540ee8b7885ff29cc2a0858085eb2c141d780a5075a1cdc075808700120bfc17c8349086603b41ce842c853b2c141b2882681ff021c09e843b01fe0f2428a897b0a3e0a745828305135903fe50c873701fd085e232819f08c103ae043813d01d62bf2102c0a9106d03ae043813d09ea03ac10282f508560a1410b80a9003e129c28183c50a2a047c28b442b815223c403880e508560eba17ac087027a13d407582f50b860b0c30485fb0c5b170c05488f1058e0022304c5c30876129c3a88b5b022a145438545c3803a007c57f4205810e13d407582050b8617ee14282168b8704f427a88f113b215540ee899a8a2f0ed459c8309087a1192281c0a9075d03ae043839d003e03ac5434501849221ca27ac0a903c60a3c4b38515106d0a0600a8282827b0f1c3e9873f04ea1c9418d8743086610b45eb839d01d9021e0438011081a2c2c0438011081a2a0c140813d15f90e1e00f854c870b0a442c74281881a162c2c2858f171e0a4451c874f0662093a09ec087002210345418b45160a0e1c140825309ea140409e850315ce008a09ec087002210345418b450502094c280836d030a0e144ec813d10e21c82281c7a31356096c3bd4501968a103414989a311e20db44ec838489eb021c008840d15060e1c5a284a709ea14045678331066a093a280c40d00460a4c2c744f5960a007c573875e870f2c145a2840d0522209c4788364811307ac0558023006a) (ReplayFast.packedGroup 6 0x12a442481d10045053e1be80cd0f522d4406687a907fa22c4289858d161a1ce40a781b903660c3c27083cb01a20d5c1cd832c81a324e450384c8819b033400f802108221ce42c7858b0e9e0cc448183ad078603440b382b886d70e6c4c242b99716232c075c4cd04790346066841117161ce42c58331075a0f0c00f80210b1e1d3c481886b015a1d2415c86a8819b03ac0668535178a162a066c37d161a03341cd856509ba03ac5e280d0819b03ac1b580cd16a2163a1b5c0eb044203ac0a7832d108e2ed41b2c29b0b12036c1da837b02f5053e2c5858d08260a6a075c14f01d6148456e81b31092128c1b2839b0f5a0a021b4c55f0cad0d960a780eb168614845678add03662124254832d8d361a8c31582e58c82074c3374229940e042a0a7c3c316060ff45b040eb81d6162c2c68acf052618541148293052e18540a7423d8d4e08f435240eb81d60e6c114824f92d62c5a114c39b0f5a2d52075c24f003a14140e08a17037603ac0f8858f081a22441728b210b7e08a4004823f16120afc472856315b50b960f8858f081a053a161c4a701d22b0c0f6424f803a14140e08a17037603ac0f8858f081a154c4e6814e83e30f3454e857712d6274c1ae414f87da093a075c58f081a0fb4075814f077a1854127414f8c2a163c20683ed03e200340a7825901d22d3c15cc55b0a8a198a0a7c1f10aa618542c7840d07da093c54680550052053c1bc82b8829f15940a7835a857319441b4424f91962d3c35386a5099e08f6351869f0ffa1a6a10dc4110f1d07fe1c0848d1135074e16a8135046601744c9847082e70b7c0b941bf8ea223940928017058506c629384c8828300d45c7814082db001c01182df0a5e22ca0a0c035028210440268023029314bc41f40bf817e03ba0a0c04d006a04b43c78022825b0a4c53140ab8a5a0b6423d40618f1e1cf201ac04d025a01842218445088200d405480e3027d00d60b681b1006a1e14026849d00c2110422284430aa604b4055840b12ae008c14681488157108444b800906660ca419b80ab1632120417b8253028207544d089e30a9500d60268061025a00d423b8957036206fc2058bb314cd06fe0268061006a05b44ab81b1025a225c58c8061009a110421c8957088a04b444b84a108ee29dc5bc872904e6074a0d8c04d00c205b44ab80ab088211142a981b1024e0134030843912ae2bf4138872504e60574394887083630a8c17b416d825a0fec02680610aa6255c0558023024e0134030843915fa0f1c392815d8e86282a01ac04d00c210e422284430aa604b40b6815d06660024011842101560dbc1b58127006a15ac0ff865882bb01340308441088a110c2a9812d02ba008419b8009090202ac17b83c5054505b6026806108821114221812d07f20fec16f815d82ba1e2c0d8848082bb05740118481001206dc075415d85ca06ec0758008827f00741964061827e018209ec333066e11ea030c04d075201341b28a0f027a04b41f6882702ba00741ff840f0152038c0048b99043614dc0df899909320b34157891507a21c944c5816d047a018435d421b849e1e020dfc365104e04b409e815d081e0ffc5cc804d141e002400e83ed0a6e06fc23e82cd055e052c35f891504360edc1e88725131605b411e86cb0dbe233c37d423d8d7e230435086210c3e175c2f085f5047a0ae4284874c85730ae435a423d86c61b1a0aec04d025a283c2aa83c90012008c1f5842115ae29142ca815d09ae099439483d30e4905760268a0f074e0eac0ae82b5063e08f21f5c3c70fa61c9449a83d385f20eca1e4c009079205cc1e382af0fa624d41d943c988422b5c0b9432d8e460bde53f8268830f06dc0dd847c827b04b4026802110ce0ccc19b847b094215544138a28825b013417b8441025a061c4ab412d825a04f402682f708721114221801f0042002405588f1076a0a8c198832d0792128423b8a7716110f2624083c5843a159a1c3c0a902f50d0e0bc84e109850c5647f86aa85ef04b409e8364825b01340968785062a1114220895701561cdc0c383b504a6008417b8342830f02ac0c38736868b00543094315825a04fe3c28364825b01340968021027e110c2228441001202ac39b83b506260c54129834387d606140638720862b04b409f804d088a110c00480ab076a1cdc189844100421c940e9c7210b421cfa0bbc17704cd04fe09f812d0042007c5c3412d809a04b422083c5062a02ac0c3cb37100104b60c3804d068a126425081d3070e07a4003804d17a20d0c404812d002e094c3e84387809a0d1424c84a103a6061c0f4804d17a20d0c01188090d7226da1a2c13f03a607a40c3804d043e0d0e5e8854c83a701340e9829d893221120e9c187027e013410f81d3037e02a45e88387076a0abc39141d38152074a10fc1730f161d3c23e41d397a20ebc1da887106260c141f58009018a07ac0938648830f01341a1813f009a0ea40c341b1838214da0c3ca0f030e1554413825b075e0ed41e981b100120abc14e81c1037a120a0d8c1d30011061e0048555043e096c1e983b503a60abc0df413f809a04fc24e878511e206c44ab87b30752061a0d8c13f0f0a23c4026849d12ae06c428d847b05b21b0a0d8c04d093a061c00381e90f86008c054826902020b7c23f41878f0a23c4026849d068a002410f83c9055e))))) (q (q (q (ReplayFast.packedGroup 6 0x75642481d503350e9e27f83a688ef076c0ef87c715ae11da05fc24703b61fd447180d5017d152621c88bd0a8f29ec23f4435885a10d42a2c0c101d9150e11f88728327278c0638447032515064f180c7088e119c0c9c31d0556064c00c453b857e0d744f184668a6f0fcc1f78683006619d224bc805083a2f4400482bf032216d2207c38f13ca0d64209849714fa103c1b843db87b607fa28ec50b0916146a068c0d11605146e2f587a4868f0e5c4a041d5868e005c0ea450980260fa2281c893172113d61dd86a889e318842e588c489df243435444e187721a7226ec427176d12ee33886848937077c58a4427883a126c21c849d0e921f542b3842705521ee424fc1f30aa9109e21c87bd084d05ee12380bf02f5126e21c8b90892f104c3ce801f14f912364b38a4104c505b61eb816c88fb19dc1f8867480db0d641ad831d058a001415488b700da11de070837087fb0dd41b880e107f9116601f80088867103453e443188da1a8a20dc8e10afd05de0f4817688270e3c2094411871e23a42b4836b094e1284122823f07f61044209c9510ea910461c783fd081b007c070840b8f3a2ae21feca7d00da0d6400283df05890fee1ad8adb005200141f5c755177a0dd21f2c05d070226ba0a7c39b029d0f6e2ea85dd152d0b3e1cb856480030b3c1698000834f069c1c4862e87a715d42b9827310a50ef607083ac856b154c15a43ad883600cc21043a786420f921b6c573063610da1b2c32b066e10d204ac049048e0e6c54a8094869f0f6c4b8421b88721264121840a8207040c2a9824308fa149c25a8915004500c61b88375082a105c0188009004614ac4434191887625ec2338123023625740c1412d832226f2055cad706ed00ce01980ab07fa013410d858b168e00cc02680ab07fa103440b81411546199c4c7898107d6126409683b484a7048c23141498a560d3a09dc43915c502ae05580330276013410d81490046104c40b88ca82932aa429781b311961274424413b806604ec0a4804d04360e9a0a4c413107104ee019804d02761a640a4858f0b1614bc4c083650ac10526019804d0276104c2a1829b07a6211209dc033028102ae1fd8033009a20a421883fb0066013440b813b0066013421c84990156090c0a48751077a192a09dc411004600cc026813b08621264096843907f60eb41da825306da027c4b98018829300cc0a08149009910c6019813b15f910ae25087d486fb2e84494413b806601341fd858f0856036c09d8365893210e44848b89075e278c4b7413b87f6163c21580db053200cc026858b0a4614143c788170282104442d8365076a1ca417682770aea132c2b086b50d6e1ac41be8491027612ba215c033009a0fec3c784110045109e21c849708f510461fd8033009a1036297858a881710e455543fb8826104401183d307d71584019869887a700cc02684130822126421c821f15510f4636a855f0cbd0df633686b682eb15dc0ba857285eb06144af4143852e050c0f2822a805b00b4004427d96e2036c2c9422185261f220f5c4390aa906f621d821682f7003c045417589fe251a0b6c96d0aed04ee303853e825b10e4158883108c21acc17a40d188b2042a064c439057e2c1454c40ab888602aa019c033081a012e3aa8807157100ce064837d00661104291804b02761044209812d00462d7c2ca88bd01a2130a09dc52308822b940a4817505be24ec23d88eb037a2662096c03300960324396852308821044209887b02da0d745d3802d1225012e064872d031a268c0f5827d00121cc457f403386fa0324110812d087212642aa804b07a20afc1e9814902f62d7c0b9803308fe007409d8a2887a71044209817287a3085c23283cb03e603f41ae802d03d9012e06484390aaa12641d48b4517a207ac00482bf042e119423088e50796056c15c835d093e1acc02543c983ea01060208555162a2b221e3c04112ad08860648a1b0259067e1e68bb6829314b43db412d825a067c54e8bb6825b04b406481490e6104b6064812d043608821e2c4a10acd0eae43c895686fb03241be841308220e9e011829715510e960f28b1486fb032410d8b470b150dee4da822a869f0a5c2c942c383ca1cea15cc39b0a0109f62088529060617e41da84471681097607780bd1525059e002800703da224a0a7c03d06b503c600680e8819b1a9428386a2819303340a780f1019224b411f85670e6202b2078c0cd0b0a2cc45d480cc8193033430a81670192163c2c580ad0a56159414d80db076a0ebc25d83cf069e0bd458440c9819a104420982b907fa053c1b5841301e218540b3827d001a03342c4829b04ba06e40d9843b0aaa21ec26184c9058625ec1d5802d0191097630a8b0902cf09740a780cd048a1f542b48865015a104420982e302ce0ae65e3858c829f03340a7892d0572163c4d58bc4857324b414c82b90e2e162a15cc2990e5d053e066814f0b0a2ec20a7c14f033f18545aa414f84ba03340a7819e84bb103459e858a833f163c2c689ab08262f1a0a7cb73019a2254171814f087618745c8414f829e0334255856502ce162c0ba852b04ba0a6c5238b33054a036c1a88ad082cf22542098589053606e40b3819f03a324e406884c4833f1864426800882cf0f2c1d2887b06a213142a9819f16c5053e06687390a261ea420983fd029e) (ReplayFast.packedGroup 6 0x130215ec4e306ee195448382bd07c60e3c2b587a303e603f40168723126218fa1f1c43b09c6118448388610db603ec48f42bd8876138c2308907057e0af415583e287fb190c32b43b9894e054c0784377882200ea1a7c38f00750d360ed81e115ae070a177c2f105dd0d2e0b0894c861718a432d8b1f13d1058614d869902c213cc140417185aa25d40b842eb871e0a1a169c22504462244001814c85370d2c01d42898aea2144269428786e20dd41fe80e114fa0d6a108c28b0e6907f61cb803a83f31634071858a836b008c1d685210b150666071858c80cf019c0044161894613b40fc85670ae615d4063819900320c7418c883b02c206d20fcc4ed094615442b285730852117451841f795da250a0ebca87002a030452841c38a8e11ea0dfc135090d00ee01d8844834f276c1a7893e82f7196c36683f3006619aa0b4c05d04661f6c3ef88c4811713a42a0403b96fe2f3c01d808b0fda05ea055c9d70f45022e01d81fd0a7a05a4006808b0476069c0908a2304ee02aa0d3c1a7011608ec01d866515f5069e40e808a834b0b6c57140ab8242075a045c03b02d2159c122822d007605ec32a80fb03fa14f431b81910aca0de40d284390ca21a7c04580ab07da1a9435185070c5619bc34286410d3a2d9c1a0800b026a17f4302884b0bd217d42e882d3013205bc26882110b560a220d2c49f0349022e0fe853d0d32194434f86ab09c2022a0d2c03b02f615940d28379032218dc122865501f607f429e84630ea2119426584f7056e0aa44b885490ca21a7c2bb83b701161aac05583ed0d4a1a8c283862b0d0a190434e8341013a175417540ab832203ec055858a834b001c21f887e82f705ec21f81df0236101c13c87790eb2119a0bdc499009a129c24280fb03fa14f434c817b045a08ec0c881c3034e07dc5cc86a50d46141c34f862b0cde1a14320869d16ce06941a082870bfa180c14285f50b4a2a3c26882eb069a06fa0fbc699034e126402684a703fa23740fb828509761a7c2c783ed0d4a1a745b383410772235c30141f78cde06960fe86990aba1a94479864108122d9a0bdc03b131200ec24c804d094e121407d81fd0d32069c0bd843b087a113c229867916b22b845d58971006e0c2c2b983b701161aac1be8a1106ee0fb420b8023034a1a94351869f037f141c315866f0d0a190434e8b670682002c11981350bfa212c2d485e90bea0b4c02c809902de1672045c1fd0a7a15f45cc84bb011505ee2aa81e102f60022045c1fd0a7a1a6453985810c4218942ff85f70d3e1a8c3f4808b0fd611f20bdc1e1037e05ec0fc8acd0aed05ee106817b04f21de42b941bf88b607dc2ba417b841a25c44f182bd08cd022e0fe86990c9a191c1f8878c80bf18842ff8b770d4500ee14d823b03b600ec25380438cf2155201dc29b0076070c55d403b83860a6c11d8659133e017c021803b0ef2002421e81bf08c20af400c405f8476076c5ba800f00be16fc04580d502f5017e02f89e68cb30a6c11d84a70b31186e23786a285370a6c2be81c303fa14f45cc869b0d3e1a641f9857d01f612ec3c986250bee07f43f483b90c6e1a72158c7fb0562271214dc29b0932176c0e18a328537070c07d81fd0a7a0a6c0c886ab0c960df4300ca390b16038c1d6429b84b208ec2cc87488383129c3ea40ab8b1e070414d823b06fa291c29a8439083a2014055429b8382159c24c8b710536166633c881a83fb1a9c4228bcf03fa2dfa269c57311a615d2204c6010e6507f627684a30eb207f20b7c4d302de12c2203c5750aee1de422d8ba08387094c13b82790ef2214c2b941918386138c4ed87630eb2031c0c842538aea15dc27c8852837f13e412940e7880e102203dc43911ca15240df82d916bd01e6440861b0b3100e611a807b00f2039c01c464b8b1e16345b88649866e0eb22bcc4a30e91150621d84e30ec615cc0638019033a150449743e388761fec271872507c615e2274c4e90ae61d0c18e85a08813102401146458f4a1f844e3463f8876118423187fb0bde18ee4e283310985032606488e482cb090c23f88c316be0592318c1dd04cd18be2c5858d108227c2146c28d134d02461cd8247008e0242151c8cd152d036e133826101b60a8a0e5c1cb08450f8e34c814107c603ec5be461d872e18741ac85b508b100a60148ada8c5b076c11d89a9003a037c0a68a2080ff267c0ed8b690c5a26a403f8029175628544ec82bf08c918b621c87b91512118a30eca7915951866231846102461df21ecc04907b20d6223bc43903d6201423b861c89072b5c24186190f1518760ef8b6e8c33038c41a4613813e0eca307cba715f20eca11cc23911c515160028ada885b1514216460981f2052a303c6ab00661a722fdc905099117e61e58a6e8bd7128412543dd8046101c51d43d387a61de41ee82750aed17761fb8b0e86fb2dcc2c683370b1d0c7e18f835684e30d5c1ac831f0dfd03ee138857706fa03ec0198035879a00d21bec2710aea15dc19081c303ba000c1be885d003225940158a9086fb004c06289ba81f709c42ba85770642070c0ee89bf032a215400c837d018a03ec4dd45d787ca19ba0e1c1dd04e215d42bb87630ef213e405d8ba10236070a2d0c4e3087624822c4c9b307ee23222c2c3f70f4d07f6234856703fa15d22b0c35b063a20aa2a6c1db12c5)) (q (ReplayFast.packedGroup 6 0xdd457784010f3a0b840038081000a02141c8803a800b023421b80c5000a022e1eb8b5481030d2418d80170e5501361c985690102022c1f6804c811700fc1c985010932174c02a856900fa022c1e9822d0cde1aac58e88d90c42172c10a85b10d45022e01f83930ad208b434284bb16aa0e3404586ab14e627b42c3403f87ea00fc0fe86810aca195c01d855b0d522ab42b88ab6809b0dc40a88a86807f0fd40fe85db051203b4026803f014a028c21d8b73160e039c06a40ed87ea07f42ed8289038a100c0d680ed06da2dc411a40ed88060fd40fe828900d6293c0768327086906b60fe81ac838b07f41fa85db0d460fd40fe8565094e12142ed82890d4e1a6c0e286a50c56190428382d50c06002c1c188150b6e212c1f68859067619bc21a801d16e20a641a343f585021a04350803b0aae0d2c354436d8b222dcc06a435f8e4a0d7c042836c87cf110441343998dc21d2c37483990da901ae202806a863b0c7450443dd871e090411d83fa874f1dfc2e643a596822e32030c061065218ba1ccc51b0d810d1e073859081b30d1c06c8002868f2c4c06c806e862f0e5c3c442dd8be20f92111c23b03b6088c3ae80df14c9051e11d81db028e0b72185c1db074a15542218b6c85bb088c3ae80df00d10b4e00a8bd4857b0e5c4f283d912c20c5c0f04293857a059203cc4cf00f1014e1ca8052814b029401f428d96d6104a13ec54d16ea267c121c43d16d908e6209835a844f23b455889da8437225c42782d283f70e6c2b541ed93ae082a0f3c3f5142507964bd861883c30d24193840106e1022e0b0808a81270c2c331405380a6024a017c033005d00c6019803083630584325413f90ea1c42057c0dd04f9029e028813e8143078c146400981420022028c0a7001100f601e8008805700ac0044025804a0022002c00500a101be00280ae8007000c0574069800601ba032c065082e10543c581b080cb019403481b18a622bea034c2990f150196010801f00ca1dbc0ed81b100d22854004812105ae053452588bc8363019400f876f03b6240443289a880cb076c11c8065052e20f41ca83728293008400e83ad0291061e36886dd07de1b220b9c4f51321051637c86fd0dde1b4431c86c907061612082c55b0cb9040e41e837080e3280c03840a38146138c5aa40a5925a0a641ee40a383821e8c0ef81e10012076c4bd803b00920afc1ad839b071e0cb2027c62b0c8208cc337404d807e0a5414983dc807f163c2c6852b01cd00462738033014a013c01f80a3009a0042051c4e7014a00fc02684990146013c03d89f8809b10ec082804c814710ec055830510460b6c1f3809f8b2a06c2026c555083a275201fc43b009a00ec27380a5020a2e541e5804f006625ec24c8555028a040c0f680a3007e1f741ac8af3013e10820a7c65f0ab61b720a2c3030a4a17ec121409f92f6027c30983af096a1b9c45e404d89b61a9c4bd8145009a0e6c0484145809a138c26d804f014a139c4bd84cb079604140a7814507ce24920a2c6a300661aac019859b030e05140b941878a16079436e414f89ce029408283cb0066138c26d804f12f60084170814f030e1bf436e86ef03f607963648a6d15ed061e45184e7014a04144bd83cb0066138c26d804f0b36132c0b9814516ad05ce34b868b0a3a1a220a7c38f15e6103c48d8bac828b142c0a28623101628345a541458afe185c1f683af124a028c1d382c30011041618282bf0bf1013e273851512f610ec0278003000a028c1d788db0c3a0fe41ff804d093205ca027c4e70a2a10ec027800914320c14526861d009a12640c381b0809f041402781df0f450416273851509ca10ec37f8347009a12640818554809f139c28a897b07660ebc46d8a69096a0fe40118105009a0e640278346820b001c0a2821a809f25ec05e84e70a2a236c27284db009e0e5c1a48436814b05044bd80a509ce0f2c1d9830501a71c8c3d140bf8aa6089c08289a8812b0f843bc409380ca09040078665017e024a048c045079e0d6203ac047048e0e6c00780950fee0244069814f0fda01d434a81e1058225e43d78208829f0244123839b0fee034c0a78adf00e904ce49c887d1392130203dc4990da6176c597849908720e6c3d5807b11a20592029c241072a04cc38182dd03ce038c0f2855300a5079e29883fc83cb0e5438182dd0266038c029874f03ca079c24143fd95ae0dbc42f421f81c6087a075c4ab016f0ff401d824f0066133427d842d01d612140858b03016e11cc5848245164629cc2e4860b0ece10a449e816b07da27944f980ac81d7093c0758245161103ae12783fd0076113c474842d01d5113e01d83970ad510b60198b1c88530fcc4ac43fd89421f541278b08878b0ff433743a78cee14dc3394365873609244ce412b894208fc1d2800d12aa1f140cb812a869b077c1a6424f807600d601a861483e3028c004415d845215aa01ac033006a0504127857707361c940ae81f084eb09241e2406180c2163a093c267024e06120ddcaa710aa13e44ef402f83c60a441c2858d066e2dc429a8a8d0376257c1348275005e02ba195c1610d4d0a2625185648117159404584aa846b03b41b2832b0859035607680d5150d075e3158657046a1902076ca8703ae03b20bac175074e0a22203c7c10323064404543e389c610ec50f85a1129e) (q (ReplayFast.packedGroup 6 0x9f65d787c884c70eb40118b9b0b1d08de01d82b90822121416781610c561a7c353869b05d60e2c24586a3087215542b3825903762cac116866f118601744ca87da839b03c40b081bc835703c40b086a109221a9a078c6a902c600ec0d582b916aa0424122831501e106ae0d581bd8d4e125432041ab8d52156c0adc657084e2e8c35141378b620852096c48f0cc5048601d835b110606b414c4109824227bc122880306a603b2071c1ab026e11ba061c4a5046e09f2054c6c90f760a4c3d0891681070f0c04183250611020e1e18338809b078c0418022800f007405480c3000e042402681dd05ee038c1da82b30aa90136127804d161101f603e85688213030c2e18305088e24541e581790a3e06844c54083851e0bda03ec08300fa0d6a061c0a901860ebc1e6804d0fba00cc391810902f2036c1368b088187042439180e301c20b2c061891482131c8c054801f070e038c1348109014d030e054826312ce0bf4163815b00310136054801d160a01341e587dd122a038c089835d025a0be41828019030a030c4c5412d960a034c0534113857e034c575404d8152013415f872301a62ce44b3404d960a02a409689670aa6077410b84a70226119c0d0804c825b00cc355812d01520a14071829f075e06f415e84990946073c56982fe837b007c10b81bd087a0e1a0c8c8d5094e06420c5c18b0399074e0e9862a8413196c32e82090c510bae34f81ed0d350ac6251829989fa1862149c48f0f4909761fb8168843f12ac2b3415381b20dd2032c4a702a60ee41228121062a01945c240db803a007c10f80da827b1284220852308f60a6409e411d835a1192023c0471456047456340d78736239c3fa80d704b901fe11d807f0f3509d616d817c823f047c22084e308c2241c07d833d0561047e271890708820bac2f784c30e26149c08f82750c11047e2208292822b045408f861c862b129c13e430b88762f02181c45906b90b7e15f8b94854b0e5c1444231846213c444e427588762e52102c1f1154a23b20f8c7270ae5056e06380c30c260c145c6412d87860812091c007089209d208dc19d01860062085c43b178204b45ca811b0aaa03f4016835b0216159208dc38f0c2a10ec5e087fb060604b416f839b05fa1aa40ad855b0cae048c08d801903e21f720adc43b17821fec181812d0066225c4e084c30a72126450d847f054a056c1254307897606fe320866f0d4622fc0df42eb8876241c27185ef08c218ec26342dd90aa09cc0f181791126209c133844900560d6a169c2bf01a507de02381f6857b21b40b08b98852f01f4209408d871e2ae41ba80e1011909e601e835884eb130c2638331060d087e56a8260843b09144394175857a033209ec58b043e1632066c1750d36141406686a704f205d418a821d027a232c019869d0d3e1aa427781ed06fe26442f985e106c6155c16688bd0d41052e31582dd02e504f6019858b0b1a0a1407183ad00420ccc09e837d090222f422280fb029609d41e8869b0c561a7432b82970bce175a14bc5d10a6619ba10ec505019a09e418a858b0b1a0a5c0718567004608741998480858b09040fd40f988ca03e447242998666162a105c38f10560c741ad417584f223fc06685050d5615942c5858d03f21e44421416d871e06b41ad8457041503561cb856907ae05b455b835f0695033647f8279053205d424c80cd053a1fb406a82eb108905d6355803f0a0a0a640fc858b075a03340ba829d89320a020bac0fb06f9033635581750d4e22e414e80cc82eb14140fc8b010b1620f41f6848502ea0964250823f0ad20de416282d3025e0c2c351850702e21b12185c6ed02e21b1a169c1db0fae088c034844b10350b16162855f139d05d614c85050b162c0441e803f049e05d416986a70e8e1a8c283864f0d9e1b141ed863485a711ac47942c58dc21b8c28386e482eb0a64282844d0b162c042c68291107a12ac0ba823506d105d601f824f073e1e1c0ba42bd807e0c5214cc27904ff12645db4279819a1a9a13bc1ad048711441ad4235861621da106c1e31126209c48d827f168202841d9898300462974410417d8726293c1ba840502f908261c18a1c8407244424641fd889a23cc2538b6683ef03b4091895306b6081c15f89d681db0824076820c83db0fbc1f9860683c3122435041c5869a07aa0a8c0c713c6071423381510ef9071621c80ed04120914123823b065a0e3c1ad84510ac9054609180ed041208b41368017089a031c4f1861917820fa4251803f094e23cc11d86a7163a1aac320850b0cde12ec0df40ed8aa614ec4eb408b81da215413b808a81db03b43bc804904f20d7422f82bf03d903b60a880ed035a119c101857a835b10fc121415186ba03b6160889881170f8442a87790246022c105855313ae039e15f84668117215409183e10ef20d542338119048501ae0358a4f080a039c04583d71611022e042839313ca25f4530843715da0782035c39301ce02140a880ed00d6298404581f713c905461c9894481db0e4c04280ed13f60b4c4a140ed872615a447480e7010a17ac1fd40e7810a0e4c4748569057a1e1c12283d50956029406ac475034902961c98a4f06ea1014046ca7d02fa0b141ad408587261eb4002c281072600142b2408181860992026c19504c9001624c83930a02003c2b4804d06e6) (ReplayFast.packedGroup 6 0x2d0c0ea4029800a041401d8397029e0de40ce809901e218e437786f50d9200e401482f105e6016a07ac469024a005c0cb8a31166a05d401980f481db08fc11d803b172a0afc076856311c9044601d843b01462e5426088bb066a0b8a00dc03b01320674074800501e2006c2538315022210ec05182df08c1044601d8543072e053c08886a90ab604860bd8092822300ec2a1839706f200cc4fe817501eb2d3437786c9030e231a014c6ef0d92061c0b8401b807602640ce80e9000a0bb40148397003610f445d82bf1036155441382e311ca008419a8333094622b42c58b3480372e5400d86790e9100e60ce8005013203c431c86ef0d921eec334800b06ce25dc2f185e70bb216cc17382d1054e00e2014c03b0ad603b443a8b95179a26a413b8029048503b601d843d057e206c2a240e9871e032c2a180e9087a0afc40d83fa81d321d45b589a8819f2db43168a648003000400dcb4d0035003620684128003033c000820f033a026400680e90c81033e0b1801b800a1aa2000c20f033a001404c803b02aa000435485570ab61a8432b84a3065a0e3c3ba812103ea115c2a981ad02da05444154001800a1aa40008155041e067404c82ed0076155c2ad86a10cae10ec051832d17a20e3c24b87fb03ea01240764001800a070c3538005176e001435481e9033a18ac07881750fd617fc30681c90c0a174409a82330e66085406786a5099e1a4c29f81c70646006c2dc80f10fd6156c22685fd0bea12c400080f5022107a604c86a283ab162c0ea8329033507362ad8a5e834b05d42e4860d0bfe2e742ad8b2c833b00145db803b02332d54083c39b048e07da071c03b01370e6c3d640058076001411381068097102438a40058132038c02580f7000a04640d88161050203ec5b9878706f205d404c869b05d61a8c07888c68097001414080e30076012c04c841102c20fb41c7824f02ea03c407d8ab30f0e1a1426589690aee0edc01d869d0cde23bc35186410fd617f42f485f50135038e0b08005023200ec071810701f61044127809901e21a9c5cc86ab02ea06742cf862308350676351803b071e05d4236846f059a04bc1b8837501c2107c59d8a2116ed04660b0803b07ae0e5c06a8ab70ae60d2c0d084ff0f5a09ea083c0050501038e12786bd0d56058404c80e2812b1af43a04005800a0254127803b00be1af404c803b00be1aac0b087c101c72e643a0405f87ae0e5c16782530ae215ca002c1cd02c2026401d80bf01c600140b0803b01320bb40e680bf01c60e3c20880950d56093c07882bd00be16844f2835b110605d442a8779023200f421e88bb05ae155423382cd165617bc0ce81070eaa018c06c802309ae0a142c08621026f17fc21841079316107a02fc0950076026417681cd017e038c15e81610d4e0e3c20886ab049e03c415f841300c62a8421f873b03d2041c25d8137034a0dc41f6833711b2132402f41a582c20b341f185810c4217fc35287cd0d4504de20f840a81c70e3c1fd8299179a104c20687c6817f00ec1c780cb0ad1025604a80be8197038c15f83dc817f00fc34f4095812a058401d87c1007e032c4b4817501321a8c05f869a81ef00fc0d881610c01032e04c86a3013200ec3e080950ae61a9442a819d02c2032c208838f01ee104c577846681ef00ec0258773045a23a404c82ed00aa0dbc45d80e30d4e19bc09b85cd0b3e07f2071c3dd05860a32065c69b007e00ec3e0816102ea02fe1b080f105aa0dfc1758814812b00ec2ba80950aed016621e867b017d015e00b85088003002c09a823301e21e0c0ab805900ae16f42dd875b0e1e11c43f580e3095a03dc000409d80220c2a04cc099053a027204cc03b013a126425081a5019608d424e8099035303ec5db409980760e3c5db804f00762a741138ab3099602620d2c0cb073600ea0b7c29106f61e52065c569013a127424c803b045a08ec12381f301f62a741138ab30996026414382b3034902660ba868500760d2c3378217057a0df413180cb0c561a9c352869f0d3a0bac34d83e500ba177c2f385e90bea174404c816f03520bba0f9c27f0139070e58e803f119502760e1809d176d070e0e1803b087215544eb82bf08ca07cc50d41f5807615544eb81f50e0107ee3f6838f08ed041608286d083bf10e40b241c3969a0274354411b8ca6156c31e409d82360a0401d809d048e07ea04ec7d502360acc2aa834d02361f54159855513ae0a7c0ef81c3055200ec04e835d03ea159a04ec11b0566155401d809d03ea0d442b5409d80760b3c127811b0faa0acc2aa89d7053e077c0e182a9059a0d6c1bc83b701f61a140b080f10076089c559817509960bac34f86a50c561a9c34e8641013a0d0400585d505d1072e1a081cb0b910b2e40585c90d4d0ace01d8553088a110c5b682b315222152159c03b06ba27242b9429f823600ec14f87d504690a7e08d8280851f0e04315411b823600ec1cd8564823700ec21c811b057e2e540e6828f05331044149c24b0ee90a3e0e6803b0872046c15f8b95078a093c16788c3025e19bc34f869b0c561a7402e888f07c9085e0ba86a701e21a7c34d862b0d3a19bc2e4828f07c9046e21c803b08c2085c23284f710aa0d7408d8576851f202c2f141cd811600ea0d5c03b087a10fc22a830281e306ac078803b011603c40d582370399)))) (q (q (ReplayFast.packedGroup 6 0x74148803f0b7e0894120820310560d7415683850b1a029c3244027801e007c14881e30752009c115814310de1ab405c80af0005009e007801d003e0a4401d81e3004a28bc51082410406009c4158068804f2dc40708ac4804b04040a2886e803b0a4401f803b0b1a0e140178205026614b432483bd10be1712007c0250d5200ec01b800f01f6009c00e869d02c20f9c0c3805b00be124c2b984cb019a1a9a01ec39b04f1009e1b2812a803b0094354803b07c20edc02f805b0d7a058401b83e702ea078c06b85550886061c34e86ab0d36271c30f85e90746025c00e80ef004e090433d803d0736023a013c0250d5205840c3803b006e0f9c0ba805b0d36017c34f885503120edc355869d049a01bc013405b804a00ec0f180d70aaa00dc22183e700be0e3c02d406f804a00ec01b83e70c56017c34f81e301ae1554221837907021a6c02dcb6b0eaa0dd42e2891c804f0fc44e386250bca0e841d185f70b12109421180b3004e0c341644037801e0094354803b006e0e3c102806f007500de00780250d5200ec01b841100de00ec01b80250d52017c06b800f03c615540c386ab00b60f7c50482dc80b700ec0f18893047e15ac2428117082205841ac835708b22eac487856d147e0a14128812f15d20744310850500b500de01286a900be035c007803b030e03ec0b086ab03c604a425582c503ae03a44498095027e21541ac8037122211645d580a1121e15b4135828515d218842e386570d42043c32040e98076078c2aa80fb08960ab41fd806e812b09cc2758179034609f40ec400f804a078c01d80d70aaa10e402f8095001e03a204ac0250d52078c2aa843902c21e8c0c3805f012a1aaa06bc1e30e76009435480cf81f60a02012c56f004a2eda061c5e90776013600083a0804b145c02680f3004a02a605480d7169902a62b786ab17261a7434f83f10e810096026869f0d561a741f884a30ade01345c980f300760094061823f0eea02a2012c03b094600941c7879b16990096355869d07e200ec25182c50ade01345c980f303c604b411d879b133e0de44d48055019e26d4103826f13ee13f4160835d0632063c2bf85830a0a0a142a58025035e0bda0c7c6210bc226bc34d412d81e61aac34e83f10ade01345c980a98ab600ec25182c50cc602a43b08208823715bc2ad8029025a046a079c19101e62a7a066c0cd031e065a079c03b085608d2026c03b072e1e1c5a6401f85221ddc079401d803e0074026413f904e06342238b6b177e04fa017c1f1005d06460f181ea830f15bc02f82bc81b70dfc24588c680df00bc12781e3030e21541f080b104e615542ba844b032a099c06d806e830f093c2b7805f005e1af40b086ab173225640c380fb0ae6132c0c8832a805f0584017419782ea1aac5cc89c70d3506460ba8b99031f188c40585c907a1061e2428567047e124a0bdc4db0876130c2608a53031d039e21e80e681630f84058414f866e073c20f40dd81ba053a0a2c14504d105de1be80f6823b1dd41c783fb06b6080408e409f8c1e0c142208a1906ba22bc154809f004505b60ed872c824b14ac41e403185820afc01980a30876155409280308247060443483450245044e1cb83c31606044c2da8b05168104461be8199036903ce08883848153078c2bf87a314b1026605e80f280bf1aa402f83d301aa211202fc6a9049e05dc3158685007e1aac0b0869d00be069c35280a90d42070404581bd0c821a641c48099009e19bc25d816d0932195412e869a813300fc35587870e920e4c47980990d3502a634e844d108a069c226816102ea05dc315803f0d5601ac1cb869b0ad21e1c1fb822d015219ba02fc17b0d422df402f869882f715740bb834b0d3105de3408281073a15a411685d3007e05844c283d30bb6101c0b8c4bb02db1a94353866f0d46012c320415185221702099c52f11d220f423c8ab8801b00341058447089200f2006c1510266003438c4151807e00cc02989e5002e0c4c09884c1177614a441e802300c61d52010c0210b25053e00e829505ed03261d48439093203220a2c0b901b1042e213816280230044085414183ba126425081410aaa08a41e383ab0ac60d6a092ca6b05c20cd4260412185ae1c7a058c3df10aa0f3439280b102ed035e1a78786800b2794002882a80a70e3c4f2888307d1003e1ca8543001e035c029411185222d0c55f80e101ba1ab2082c7c1032103fe15a87228043008400e83ac81eb142c245864481e308cc39940ed846608443f188f681530a2c5b2821081330b542ee4093899e072a023c04700e9016e2ff861a8073167c30d40058866104a000c0050d5200040b1401b872e1e1a000c0010cde0b0c00d402581fe16fa00dc19d000a026407882ed007603a400d823b022203b421e8025007200fc15281c3169a05145818941156a0f0c3844039829e00a4019828902ea0efc0e181a5039a18e437786c9030e27a2014c14f0d5604842ad86390dde1b245ae8b1b13d100960ce801b01da10f401282ed013200ec0748111000a08fc11d811b01e20de41cb8563029e00e4355802901ea0adc090855b0c721bbc5ae80a880530264002803b072e2cd421e8025033a03c427e81ab079e1af4014855b012500e6002803b072e053c1bc811b033a026407880330052156c32d86630c5205ec4f489d10a0a) (q (ReplayFast.packedGroup 6 0x5e02481ad0561003e00b86a901f60da400786a0802f058c007c03b001e06ec08c400f871e003c15f835b110610f45e88a24801f2c140074013871e0faa007c00f0e460e3c004801717560d6400c8013018e049a00cc0171756007400c82a1002e2eac1c7835b15421c8c0018021179a0a4a010c41116a9005e1c7800707d5003e1c78007160a00ac5898238800f003c01d8007002e0322007c281000f00ec0ee8007072e003c34e80411281003e001866f000e00fc3558017007601d402780fb062e070c004839700422304310861f0b9617a402683b7001e06a421c84990b6a230c09780248043001c01f86ab07ee1a6c007c03b000e0c5c001801700ea09d409d806a800f000c00b803b00ea077434f800f0d3a001c0a08555075223a41e3844300e60e92007c0fb001e1aa4436810b0d5600241f888c10186187a007c017000600ec03a80fb0d520774019869d001e070c34f8021077600240ba82eb037a1a94353862b0716024a011c3e50c5500860fd8555078e007a00bc03b002e03ec0848bb6803f0e3c036401796aa00ec0dd8280802b01ec1258a1a801f127428c8817108218bc030819b0b5e153c199815f0901002601d8021001e0634011801f0e46034c5d2800900562d0425e8261002a005c06a8a7904322c2200bc1a9002e0f7c58440178e4a0fa200ac01f01a606a40c6801f007a008c0158359002a2d0401080510e321a740018a9b01a614143378205072e0de435586a902d6166c00b4025842a02d434d4023801e0084014801f9126077400f4017806e162200ac021001e000c0c68025002e00540048028802b0e3c4418013002a111c15f82ab055202345dd837506e202440228ac70206018c19b841e802f00940c68021001e005c00c801d004e008c014c7230fde2e92011c18d004a005c00c801d004e00842828893088e0aec17d81dd13ca03fc090872b177629d45128a79059a0b6c01180630eaa0fb409286ab057a053c2bf833f0c42184409b40278056224c22382fb14a9005e012818d071e003c0bc801706ae20ac01485530e460aac28f4017801e0e3c012802704e605e400b8003005e259c2a987230a3e1c4c0c982af07d20dd403e817c805f003c1c78025004e09cc13682550f462c22013c17904c209942a987230a3e1c4c1578152804b0e3c010800f096612dc4b48bd104ca0094386897b1611009600989cb04e10086001802502f200842a981dd0e46009c1c7805900b6006444182bf05520234022802f1265016e190831e80b3130438282fb11060062013c0250042097c3918553001e1704013817f02f2000c02c84c10e0a0bec18080190046220c1cb839b00e2163420c80e5018202f41ae4059840a00843918067055200940bf805b0046097c2a9800f0b82009c001805906ba0d5c1cb839b00e20264034405980421c8c03382a9004a05fc02d802304be154c00785c1004e05e40018a790642016400c839b018201c4034c0e50b1a1062033c0250972008439188bb00420774140405b840a009425c80210e460774354805b10fa03fc16c80a302c5016e26d8b0880b30d5c442832106261302010c7a3019e008201bc05d0ab618a2017c8551611009e0bf8179000e1c6c1e58023065e260c5a4825f1125009600785c1004a009c2a9895b0e45009e4498b4104d1009600785c1004a009c014c893005609a2013c027004a003c2a981dd0e4613241558357073628944888080804f009400789cb0052006401381a10e1a098435481dd1699009e2e0879f098627dc3928553088e00ac2464025804e0094014c32106261312012c00f004e272c012402786ba0b4c0e84025803200945d28a81068621f41ae835b072e0fa2012c00f003208642a9843b0b5a2c22007c205001e096c010c6a90f46058a007c00f003f08145aa401d871e1582007c1dd1126000c0c68bd1103e2f245c680df001e007400f817904a226ea00fc631098a2a2c4fb401d8e322692007c4bf0c6227dc189831106b9000e0f1803b0006003c10687a3033d003e00e823b0006093c3548a9f000600cc12786a90076044c0f185550872003c00e823b0482032c08d401d80761dcc01d800303c6155400f800f003a159c21f843900660164127801f090a19e4014401f872e0574581401d8006093c354800f0076007411a8a9e803b000c12786a90066003c30888de801f000c11f8567094e12a425080ea8007078c0078291000608fc08b8139044a007417b80d9002602e417a401d801e0a440f18003047e089409c889300ce1c642c64003801e0a4401d81e3003a000c00f858d070a2154102833701ba09cc1108022803f000c00e800f052200fc0f18057003e031c0138a210b7e036413481b7029a1cb417b401f8522078c4af87950176036411581b7029a1cb40c24003803a003c00f8291007e00ec0f180b100ae00841d48025004e1e5405780bb0005009e0638282804b003c14881e3144200942df402190d211240c08756803b003c14881e3003a0084013815110d20b1c0c0871901722bd42df867d0245009e01d800f03c60084449801d052200fc2aa803d0e5a1e8c2cb820310560d740a48a09029a0d140b74021801e0a4401f803b03c6009c2aa802f00422dac15689e48043008458989b5055a2b62010c26912ce0bdc42b8020805f003c01d81e30aaa) (ReplayFast.packedGroup 6 0x136431085ff0d4a008c351850d0042021c2378557025e0e643ae8a210446005c03f89b5167629c41de8a8509aa0c241d84023890a128c2ab8b268037004c3548559001a004400186990036008c1c787730f0e08b40b84023800a004c00d801100061aa4006800f0476076c0548749043602b200dc0110d46004c35480110ab21a640118011001a001400d802680471aa400580330d3a0eec0e1866f000e07b40154013801a0044009866f004600641b086a3000e00ea011c0030026013c006801102c205c2009c1610022004a006c00d0075007e33780230015003e00282eb057a007a006c2270022001400682bd0386211c007400d801a00440128029005a003e00785790b2d00b635480330d3a0044351869b000a0bac00583bb00570a8c3534025801a0094014c1c1176d00360018011000a0e3c3b98787045a091400680090d560af41834025800a0bac00880e30eca007a010c00b0d3a004435186210bc22a5c34d401f8d56000c25d804f085e0092008c0210022007c1bb84990872071200fc845004200ac1c787730f0e0f2400f401180221a6c35480290932058a014c6a90ab223a434c40218d36004601d8021002200a401986ab000a0af4001802b001607b41b08685005a11040b6849b0aaa22944eb86250bee1a9c01783b7101d00be1828915013d00b60028033057a1aac00580b7049e13340ba87cb0c46124c1654011805200cc355800300560d8400580050d0a04242138011093205d412787cb0d5218843a485cb0cde013c35382110d4a01e431340298056002c34e8029005a19bc010802f0212126408f81c302961a9a017c029044e2eda011c5e1004500b6014844100560d840ed81470a0500a6014802b91720d9403a402980160a3c014400187ca177c35286a70bea0002014c02900aa00b455e802a805b00a405a866e805310ac014802b83b607ac11a40298d3a002c4d785e10be6179c2e885df0bea000c342866f009e231410986ab0d4a0a143bb86a702ea0004350808b038605ca000c001095d00860b084dc803b00cc34e80050d3e190435186570d36156c54b86a90bc605842ec86a7117207fc315401b8012004e11d87490b32087a004c1610d52156434c86a300121dca005c0050d3d00260058361000a08ec33780070011002e32b816116a50016001803f00be15bc2ac800b03861a6418b82a500260e5c2ad86a30c8215a432b822d048e08ec33784bb0e660cb42e680050b3e0f5423882cd0149002e02f85590d32000c342803f0d560e5c00e8317002615942b4822d0042006c123866f0976002c01285cb0c4222941f680ad1291009600186850cde18cc46288fd0d3500865a6805e803b017c012801d169a0e5c02f856f043a01ac0b5401d80be15bc1cb8025004200740128397007e1aac02f80030a860ae433784bb078a00a434e89b10c42172c2ad87350c5100a61cb800312820f0c5818115013a2ad2012c3f5089a0e5c001805f007e1aac353864100561a742ad8657020e18ac012869b005212ec0278477037d0096001868507ee03d41c180248057190435383f5072e00fc355805f00061a144a080d100561a6c2ad8657020e0f643cd81ad0c56079433780ed0d4900ae1cb8b0305820f0c2da8941000602141fc89250156020a014c05f169a0e5c0ed879b0476010a012c16911e61e6c337401d953e017a005c7730caa121400982a5062e000c342805f007e1aac107828b004a0f5454f8075014a0b34351862b0c8204d41d380f0801305841078009045a013c3ba807509462c22004c2bd02c21aa4355820f0ab600241078005076e18ac29e80030d0a0a2c34f86410716123c09a80f10016121c2e685cf0a22143c2d185f702ae05640f3818a80270e5c044400d807e00cc001838f001e004c208800d000a015c00e801f026203141aa83e907f60c4c44a8bc9088e060a00ec38f094e00c408e400d88220ae40064007800e1a6c00e84110c8100961c7835913ca0a5c002401d8d52156c320865700ca058a00cc00302ed001e0aa820f000e1a6c009c003071e004c21d80a300621554441835b08ce03f424b81670059004e1c783c1001f00fc00187a90a26044451e817b0b1a0e3c41e81b903660744187888309bd001e01f820f0006001c354800f03622dcc07b400f82c205d40b0815511d212ac1c7894b0ca204d4001820f08de18142e8808b042a01540098aef1065001e34d800f091e001a007c155041e156c315800980ea195a003c0770466002c1c7800702ea0a240b14007807e15bc019820f000a04d423786050b4e17440ab8215021a0154009841300a60c8407381628007009400e80030cde0064007800700121a6c35286a30ab61a7c32086a9045e05843538b670096167c1428623036222043554025807600645a9802507360074007800700120584013c69b05d61a9435180270d4d009600e8007001e002401286a902c21a6c17586a50d461a9c2b48249004f27fc31540258ab6006200ec0190ab6017a00cc0030032017c2ac86570d32077401280470039009600c805f0ab21a641cb86570ade008610e8bb6803b18ac00386a3001e1a6c00182e48033001c001800f0cde00640b086a90ab21a6c35186570d32211c03a81d30c81006600780070012006435386a50cae03ec35484cf0479006632b80fb0385))) (q (ReplayFast.packedGroup 4 0xe04009866f00ba002400282eb0cae0044001868504621aac019869d001a26bc2f185e106fa202c2f982630fce07e41db85050ae6132c2e48491046e1a8200ac01106d62cbc42240118022000c34280150d56004c00384bb000a0af4337800f0012002c32b869b0c821ec41178621037e172c24c8a37025e077a00ac0070026002400c801500210066351800916aa11ac0048281002f00cc0038013000a041400c40078076002400386a3071e006a003c00f0d4e002432b8361002619bc00280030d0a11ac24580070ab61aac15e86a9117e23d420886230c8204d401c401385361a6400b86a300260e3c004801b8bb60a0200bc013001211ac05f8280802700ec00486570026096441640138026002434d801d001e1a9c351800b03da1aac28580da8027002400884990872059416f80f880230024140400f82c200363548b4d001300240b086a9001e2dea004c0090f561214007800d02ea002400880050d321a8c3f6869b05d6095a007c09b00130024122800f0ee600ea007c009001a00440028847004d002600886a3000a002c00880130d52006c00480170cde003c019869d07762dec1758007003e17b402640178036004c354857902c5003e008801b03de003c0ad8610801f004400680130d52006c00486ab000a0af4007800305d6) (q (ReplayFast.packedGroup 2 0x1f64003869b001600543158381002619bc02e8005001e000c00682bd038600d434e89af06fa178c131859f03f2141400086a3002e0782000c009002600541e2866f000e1a6c315805d00160e044d785e70ba208540978011001e000c250813d00021a8421c88331185003600786a70016001c34d80150c56) (ReplayFast.packedGroup 0 0x90cae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821954 : (runProg 6 (evenMask 217) (s1821954,get4 s1821954 0) p1821954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h32 h58 h60 h96 h100 h105 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1821954 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1309,Z2413,Z3789⟩,⟨Z559,(R Z1531 u96 96),(R Z2645 u123 123),Z4075⟩,⟨(R u65 Z830 65),Z1890,Z2803,(R u65 Z830 65)⟩,⟨Z1048,Z2230,(R (R Z3233 u59 59) u61 61),Z1048⟩⟩,⟨⟨(R u71 Z313 71),Z1360,Z2433,Z3883⟩,⟨Z612,(R Z1584 u96 96),(R u124 Z2682 124),(R (R Z4095 u32 32) u96 96)⟩,⟨Z886,(R u70 Z1951 70),Z2841,Z886⟩,⟨(R u70 Z1103 70),(R (R Z2297 u41 41) u61 61),Z3320,(R u70 Z1103 70)⟩⟩,⟨⟨Z457,(R u124 Z1411 124),(R u121 Z2525 121),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u70 Z674 70),Z1736,(R Z2747 u125 125),Z4125⟩,⟨Z933,(R u36 Z2028 36),Z2881,Z933⟩,⟨(R u71 Z1156 71),Z2342,Z3515,(R u71 Z1156 71)⟩⟩,⟨⟨Z504,(R Z1476 u125 125),(R Z2588 u122 122),Z4056⟩,⟨(R u71 Z730 71),(R (R Z1795 u67 67) u100 100),Z2783,Z4147⟩,⟨Z988,Z2170,(R u58 (R u57 Z2956 57) 58),Z988⟩,⟨(R u121 Z1252 121),Z2374,Z3719,(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1319 u122 122),Z2418,Z3803⟩,⟨Z569,Z1546,(R u36 Z2650 36),Z4080⟩,⟨(R u65 Z837 65),(R Z1901 u69 69),Z2808,(R u65 Z837 65)⟩,⟨Z1057,(R u36 Z2238 36),Z3257,Z1057⟩⟩,⟨⟨(R u65 Z396 65),(R Z1373 u123 123),Z2472,Z4016⟩,⟨Z622,(R u65 Z1670 65),(R u124 Z2691 124),(R (R Z4100 u32 32) u96 96)⟩,⟨(R Z895 u66 66),(R u71 Z1993 71),Z2846,(R Z895 u66 66)⟩,⟨(R u7 Z1127 7),Z2311,Z3372,(R u7 Z1127 7)⟩⟩,⟨⟨Z466,(R u124 Z1421 124),(R u121 Z2532 121),Z4040⟩,⟨Z682,(R Z1744 u66 66),(R Z2752 u125 125),Z4130⟩,⟨Z942,(R (R Z2060 u72 72) u100 100),(R Z2907 u128 128),Z942⟩,⟨Z1176,Z2359,Z3572,Z1176⟩⟩,⟨⟨Z516,(R Z1480 u125 125),(R Z2593 u122 122),Z4061⟩,⟨Z752,(R u36 Z1824 36),Z2787,Z4152⟩,⟨Z1002,(R Z2195 u59 59),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z1002⟩,⟨(R u121 Z1260 121),Z2379,Z3733,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1344 u25 25) u59 59),Z2422,Z3830⟩,⟨Z577,Z1573,(R u36 Z2659 36),Z4085⟩,⟨(R Z870 u2 2),(R u70 Z1938 70),Z2824,(R Z870 u2 2)⟩,⟨(R u70 Z1089 70),Z2253,(R (R Z3262 u123 123) u128 128),(R u70 Z1089 70)⟩⟩,⟨⟨(R u65 Z408 65),Z1378,(R Z2484 u128 128),Z4025⟩,⟨(R Z631 u69 69),(R u65 Z1682 65),(R (R Z2722 u49 49) u61 61),Z4116⟩,⟨Z902,(R u71 Z2000 71),Z2853,Z902⟩,⟨(R u71 Z1142 71),(R Z2326 u125 125),Z3432,(R u71 Z1142 71)⟩⟩,⟨⟨(R Z472 u66 66),Z1456,Z2570,Z4044⟩,⟨(R u71 Z714 71),(R u36 Z1751 36),Z2756,Z4138⟩,⟨(R Z949 u67 67),Z2156,(R Z2911 u128 128),(R Z949 u67 67)⟩,⟨Z1196,Z2363,Z3579,Z1196⟩⟩,⟨⟨(R Z524 u67 67),Z1514,(R (R Z2618 u49 49) u59 59),Z4066⟩,⟨(R (R Z790 u72 72) u96 96),Z1866,Z2792,Z4157⟩,⟨Z1022,(R (R Z2217 u105 105) u123 123),Z3204,Z1022⟩,⟨(R Z1290 u25 25),Z2385,Z3758,(R Z1290 u25 25)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1349,Z2429,Z3875⟩,⟨Z590,Z1579,(R u124 Z2675 124),(R (R Z4091 u32 32) u96 96)⟩,⟨Z878,(R u70 Z1946 70),Z2837,Z878⟩,⟨(R u70 Z1097 70),Z2262,Z3272,(R u70 Z1097 70)⟩⟩,⟨⟨Z424,Z1404,(R u121 Z2516 121),Z4030⟩,⟨(R u70 Z667 70),(R u36 Z1707 36),Z2736,Z4121⟩,⟨Z926,Z2005,Z2857,Z926⟩,⟨(R u71 Z1150 71),Z2330,Z3488,(R u71 Z1150 71)⟩⟩,⟨⟨Z480,Z1465,Z2579,Z4052⟩,⟨(R u71 Z723 71),Z1784,Z2768,Z4142⟩,⟨Z976,(R (R Z2166 u105 105) u122 122),(R u58 (R u57 Z2952 57) 58),Z976⟩,⟨(R (R Z1214 u72 72) u96 96),Z2368,Z3656,(R (R Z1214 u72 72) u96 96)⟩⟩,⟨⟨Z551,Z1526,Z2626,Z4070⟩,⟨(R u65 Z821 65),Z1883,Z2797,Z4163⟩,⟨Z1039,Z2223,(R (R Z3209 u122 122) u125 125),Z1039⟩,⟨Z1301,Z2409,Z3763,Z1301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1312,Z2414,Z3791⟩,⟨Z563,(R Z1533 u96 96),(R Z2646 u123 123),Z4076⟩,⟨(R u65 Z832 65),Z1892,Z2805,(R u65 Z832 65)⟩,⟨(R Z1051 u69 69),(R u36 Z2232 36),(R (R Z3234 u59 59) u61 61),(R Z1051 u69 69)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1370 u123 123),Z2456,Z3884⟩,⟨Z613,(R Z1585 u96 96),(R u124 Z2684 124),(R (R Z4096 u32 32) u96 96)⟩,⟨Z889,(R u7 Z1962 7),Z2843,Z889⟩,⟨Z1105,(R (R Z2299 u41 41) u61 61),Z3335,Z1105⟩⟩,⟨⟨Z459,Z1415,(R u121 Z2528 121),Z4037⟩,⟨(R u70 Z676 70),(R (R Z1741 u66 66) u100 100),(R Z2748 u125 125),Z4126⟩,⟨Z935,Z2045,Z2884,Z935⟩,⟨Z1158,Z2356,Z3545,Z1158⟩⟩,⟨⟨Z507,(R Z1477 u125 125),(R Z2589 u122 122),Z4057⟩,⟨(R u71 Z732 71),(R (R Z1797 u67 67) u100 100),Z2784,Z4148⟩,⟨Z992,(R (R Z2191 u41 41) u59 59),(R u124 Z3098 124),Z992⟩,⟨(R u121 Z1255 121),Z2376,Z3721,(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z1320 u122 122),Z2419,Z3826⟩,⟨Z574,Z1547,(R u36 Z2653 36),Z4082⟩,⟨Z840,Z1905,Z2811,Z840⟩,⟨(R u6 Z1069 6),(R u36 Z2241 36),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u6 Z1069 6)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1374 u123 123),Z2474,(R (R Z4019 u32 32) u96 96)⟩,⟨Z625,(R u65 Z1673 65),(R Z2696 u100 100),(R (R Z4101 u32 32) u96 96)⟩,⟨(R Z896 u66 66),(R u71 Z1994 71),Z2847,(R Z896 u66 66)⟩,⟨(R u7 Z1129 7),Z2317,Z3373,(R u7 Z1129 7)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1422 u96 96),Z2537,Z4041⟩,⟨Z686,(R (R Z1745 u66 66) u100 100),Z2753,Z4131⟩,⟨(R Z945 u67 67),Z2117,Z2908,(R Z945 u67 67)⟩,⟨(R (R Z1184 u8 8) u32 32),Z2360,Z3575,(R (R Z1184 u8 8) u32 32)⟩⟩,⟨⟨Z519,Z1481,Z2594,Z4062⟩,⟨Z772,(R u36 Z1825 36),Z2788,Z4153⟩,⟨Z1003,Z2201,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z1003⟩,⟨(R u121 Z1261 121),Z2381,Z3735,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z1345 u25 25) u59 59),Z2424,Z3861⟩,⟨Z578,Z1575,(R u36 Z2663 36),Z4086⟩,⟨Z873,(R u70 Z1940 70),Z2834,Z873⟩,⟨(R u70 Z1091 70),(R u124 Z2255 124),(R (R Z3263 u123 123) u125 125),(R u70 Z1091 70)⟩⟩,⟨⟨(R u65 Z411 65),Z1383,(R Z2485 u128 128),Z4026⟩,⟨(R u6 Z635 6),(R u65 Z1685 65),Z2727,Z4117⟩,⟨Z905,(R u71 Z2002 71),Z2854,Z905⟩,⟨(R u71 Z1144 71),(R (R Z2327 u105 105) u125 125),Z3439,(R u71 Z1144 71)⟩⟩,⟨⟨(R Z473 u66 66),Z1457,Z2571,Z4046⟩,⟨(R u71 Z717 71),(R u36 Z1752 36),Z2757,Z4139⟩,⟨(R Z950 u67 67),Z2158,(R u121 Z2943 121),(R Z950 u67 67)⟩,⟨Z1202,Z2365,Z3620,Z1202⟩⟩,⟨⟨(R Z525 u67 67),Z1516,Z2621,Z4067⟩,⟨(R (R Z791 u72 72) u96 96),Z1869,Z2793,Z4158⟩,⟨Z1032,(R (R Z2219 u105 105) u123 123),(R (R (R Z3205 u122 122) u125 125) u128 128),Z1032⟩,⟨Z1297,Z2388,Z3760,Z1297⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1351,Z2430,Z3880⟩,⟨Z599,(R Z1581 u96 96),Z2677,(R (R Z4092 u32 32) u96 96)⟩,⟨Z880,(R u70 Z1947 70),Z2838,Z880⟩,⟨(R u70 Z1099 70),(R u124 Z2265 124),Z3278,(R u70 Z1099 70)⟩⟩,⟨⟨Z450,(R u124 Z1405 124),(R u121 Z2519 121),Z4031⟩,⟨(R u70 Z668 70),Z1724,Z2738,Z4122⟩,⟨Z928,Z2011,Z2858,Z928⟩,⟨(R u71 Z1152 71),Z2332,Z3508,(R u71 Z1152 71)⟩⟩,⟨⟨Z481,Z1466,Z2580,Z4053⟩,⟨(R u71 Z726 71),Z1786,Z2780,Z4143⟩,⟨Z979,(R (R Z2167 u105 105) u122 122),(R u58 (R u57 Z2953 57) 58),Z979⟩,⟨(R u121 Z1246 121),Z2369,Z3658,(R u121 Z1246 121)⟩⟩,⟨⟨Z552,(R Z1528 u96 96),(R Z2641 u123 123),Z4071⟩,⟨(R u65 Z824 65),Z1884,Z2800,Z4164⟩,⟨Z1041,Z2224,(R (R Z3210 u122 122) u128 128),Z1041⟩,⟨Z1303,Z2410,Z3784,Z1303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1317 u122 122),Z2415,Z3792⟩,⟨Z565,Z1534,Z2647,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u65 Z834 65),Z1895,Z2806,(R u65 Z834 65)⟩,⟨(R Z1053 u69 69),(R u36 Z2234 36),(R Z3236 u59 59),(R Z1053 u69 69)⟩⟩,⟨⟨Z368,(R Z1371 u123 123),Z2458,Z3885⟩,⟨Z616,Z1586,Z2686,(R (R Z4097 u32 32) u96 96)⟩,⟨(R Z892 u66 66),(R u71 Z1988 71),Z2844,(R Z892 u66 66)⟩,⟨Z1110,Z2304,Z3337,Z1110⟩⟩,⟨⟨Z460,(R u124 Z1416 124),(R u121 Z2529 121),Z4038⟩,⟨(R u70 Z677 70),(R (R Z1742 u66 66) u100 100),(R Z2750 u125 125),Z4127⟩,⟨Z937,Z2051,Z2897,Z937⟩,⟨Z1163,Z2357,Z3546,Z1163⟩⟩,⟨⟨Z510,(R Z1478 u125 125),(R Z2591 u122 122),Z4058⟩,⟨Z735,(R u36 Z1820 36),Z2785,Z4149⟩,⟨Z1000,(R (R Z2193 u41 41) u59 59),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z1000⟩,⟨(R u121 Z1257 121),Z2377,Z3722,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z1321 u122 122),Z2420,Z3828⟩,⟨Z575,Z1571,Z2654,Z4083⟩,⟨Z845,(R u6 Z1909 6),Z2817,Z845⟩,⟨(R u6 Z1073 6),Z2250,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u6 Z1073 6)⟩⟩,⟨⟨(R u65 Z402 65),Z1375,(R Z2482 u128 128),Z4021⟩,⟨(R Z627 u69 69),(R u65 Z1676 65),Z2716,Z4113⟩,⟨(R Z897 u66 66),(R u71 Z1997 71),Z2849,(R Z897 u66 66)⟩,⟨(R u7 Z1130 7),(R (R Z2323 u105 105) u125 125),Z3382,(R u7 Z1130 7)⟩⟩,⟨⟨(R Z469 u66 66),Z1428,Z2541,Z4042⟩,⟨(R u7 Z691 7),Z1746,Z2754,Z4132⟩,⟨(R Z947 u67 67),(R u58 Z2137 58),(R Z2909 u128 128),(R Z947 u67 67)⟩,⟨(R (R Z1187 u8 8) u32 32),Z2361,Z3577,(R (R Z1187 u8 8) u32 32)⟩⟩,⟨⟨(R Z521 u67 67),Z1512,(R (R Z2615 u49 49) u59 59),Z4063⟩,⟨(R (R Z786 u72 72) u96 96),Z1852,Z2790,Z4154⟩,⟨Z1004,Z2203,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z1004⟩,⟨Z1263,Z2382,Z3737,Z1263⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z1346 u25 25) u59 59),Z2425,Z3866⟩,⟨Z579,Z1576,(R u36 Z2666 36),Z4088⟩,⟨Z875,(R u70 Z1941 70),Z2835,Z875⟩,⟨(R u70 Z1093 70),(R u124 Z2259 124),Z3266,(R u70 Z1093 70)⟩⟩,⟨⟨(R Z417 u105 105),Z1389,(R Z2486 u128 128),Z4027⟩,⟨(R u70 Z661 70),(R Z1687 u105 105),Z2729,Z4118⟩,⟨Z907,(R u71 Z2003 71),Z2855,Z907⟩,⟨(R u71 Z1146 71),(R (R Z2328 u105 105) u125 125),Z3441,(R u71 Z1146 71)⟩⟩,⟨⟨Z474,Z1460,Z2573,Z4048⟩,⟨(R u71 Z720 71),(R u36 Z1754 36),Z2758,Z4140⟩,⟨Z951,Z2161,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z951⟩,⟨(R (R Z1210 u72 72) u96 96),Z2366,Z3652,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨(R Z526 u67 67),Z1517,Z2623,Z4068⟩,⟨(R u1 Z798 1),Z1879,Z2794,Z4160⟩,⟨Z1034,(R (R Z2220 u105 105) u123 123),(R (R (R Z3206 u122 122) u125 125) u128 128),Z1034⟩,⟨Z1298,Z2392,Z3761,Z1298⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1353,Z2431,Z3881⟩,⟨(R Z601 u5 5),(R Z1582 u96 96),(R u124 Z2678 124),(R (R Z4093 u32 32) u96 96)⟩,⟨Z882,(R u70 Z1949 70),Z2839,Z882⟩,⟨(R u70 Z1100 70),(R u124 Z2268 124),Z3317,(R u70 Z1100 70)⟩⟩,⟨⟨Z451,Z1409,(R u121 Z2522 121),Z4032⟩,⟨(R u70 Z670 70),Z1725,Z2739,Z4123⟩,⟨Z929,(R u36 Z2016 36),Z2859,Z929⟩,⟨(R u71 Z1153 71),Z2333,Z3509,(R u71 Z1153 71)⟩⟩,⟨⟨Z484,Z1468,Z2583,Z4054⟩,⟨(R u71 Z727 71),Z1789,Z2781,Z4145⟩,⟨Z981,(R (R Z2168 u105 105) u122 122),(R u58 (R u57 Z2954 57) 58),Z981⟩,⟨(R u121 Z1249 121),Z2371,Z3716,(R u121 Z1249 121)⟩⟩,⟨⟨Z556,(R Z1529 u96 96),(R Z2642 u123 123),Z4072⟩,⟨(R u65 Z826 65),Z1886,Z2801,Z4167⟩,⟨Z1043,(R u36 Z2225 36),Z3211,Z1043⟩,⟨Z1306,Z2411,Z3786,Z1306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1318 u122 122),Z2416,Z3801⟩,⟨Z568,Z1545,Z2648,Z4079⟩,⟨(R u65 Z835 65),(R Z1900 u69 69),Z2807,(R u65 Z835 65)⟩,⟨(R Z1056 u69 69),Z2236,(R (R Z3237 u59 59) u61 61),(R Z1056 u69 69)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1372 u123 123),Z2462,Z4015⟩,⟨Z618,(R u1 Z1647 1),(R u124 Z2688 124),(R (R Z4098 u32 32) u96 96)⟩,⟨(R Z894 u66 66),(R u71 Z1991 71),Z2845,(R Z894 u66 66)⟩,⟨(R u7 Z1116 7),Z2306,Z3339,(R u7 Z1116 7)⟩⟩,⟨⟨Z463,(R u124 Z1417 124),(R u121 Z2531 121),Z4039⟩,⟨(R u70 Z679 70),(R (R Z1743 u66 66) u100 100),(R Z2751 u125 125),Z4128⟩,⟨Z939,(R (R Z2059 u72 72) u100 100),(R Z2906 u128 128),Z939⟩,⟨Z1170,Z2358,Z3566,Z1170⟩⟩,⟨⟨Z512,(R Z1479 u125 125),(R Z2592 u122 122),Z4059⟩,⟨Z746,(R u36 Z1823 36),Z2786,Z4151⟩,⟨Z1001,(R (R Z2194 u41 41) u59 59),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z1001⟩,⟨(R u121 Z1258 121),Z2378,Z3724,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1322,Z2421,Z3829⟩,⟨Z576,Z1572,(R u36 Z2657 36),Z4084⟩,⟨Z860,(R u70 Z1935 70),Z2823,Z860⟩,⟨(R u70 Z1086 70),(R u124 Z2252 124),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u70 Z1086 70)⟩⟩,⟨⟨(R u65 Z405 65),Z1377,Z2483,Z4024⟩,⟨(R Z628 u69 69),(R u65 Z1679 65),(R (R Z2721 u49 49) u61 61),Z4115⟩,⟨Z898,(R u71 Z1999 71),Z2850,Z898⟩,⟨(R u71 Z1139 71),(R (R Z2325 u105 105) u125 125),Z3384,(R u71 Z1139 71)⟩⟩,⟨⟨(R Z471 u66 66),Z1455,Z2568,Z4043⟩,⟨(R u7 Z703 7),(R u36 Z1749 36),Z2755,Z4135⟩,⟨(R Z948 u67 67),Z2154,(R Z2910 u128 128),(R Z948 u67 67)⟩,⟨Z1190,Z2362,Z3578,Z1190⟩⟩,⟨⟨(R Z522 u67 67),Z1513,(R (R Z2616 u49 49) u59 59),(R (R Z4064 u32 32) u96 96)⟩,⟨(R (R Z789 u72 72) u96 96),Z1860,Z2791,Z4156⟩,⟨Z1013,Z2214,Z3158,Z1013⟩,⟨Z1269,Z2383,Z3739,Z1269⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1347 u59 59),Z2427,Z3868⟩,⟨Z580,Z1578,Z2674,Z4089⟩,⟨Z876,(R u70 Z1944 70),Z2836,Z876⟩,⟨(R u70 Z1095 70),(R u124 Z2261 124),Z3267,(R u70 Z1095 70)⟩⟩,⟨⟨Z421,Z1403,(R Z2487 u128 128),Z4028⟩,⟨(R u70 Z664 70),Z1693,Z2730,Z4119⟩,⟨Z916,(R u71 Z2004 71),Z2856,Z916⟩,⟨(R u71 Z1148 71),Z2329,Z3479,(R u71 Z1148 71)⟩⟩,⟨⟨Z477,Z1462,Z2577,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u71 Z721 71),Z1783,Z2764,Z4141⟩,⟨Z975,(R (R Z2164 u105 105) u122 122),(R u58 (R u57 Z2951 57) 58),Z975⟩,⟨(R (R Z1213 u72 72) u96 96),Z2367,Z3654,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨Z527,Z1525,Z2624,Z4069⟩,⟨(R (R Z814 u25 25) u49 49),Z1880,Z2796,Z4161⟩,⟨Z1035,(R (R Z2222 u105 105) u123 123),(R (R (R Z3207 u122 122) u125 125) u128 128),Z1035⟩,⟨Z1300,Z2394,Z3762,Z1300⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1354,Z2432,Z3882⟩,⟨Z610,(R Z1583 u96 96),Z2680,(R (R Z4094 u32 32) u96 96)⟩,⟨Z884,(R u70 Z1950 70),Z2840,Z884⟩,⟨(R u70 Z1102 70),(R Z2271 u100 100),Z3319,(R u70 Z1102 70)⟩⟩,⟨⟨Z454,(R u124 Z1410 124),(R u121 Z2523 121),Z4034⟩,⟨(R u70 Z673 70),Z1727,Z2745,Z4124⟩,⟨Z931,(R u36 Z2023 36),Z2880,Z931⟩,⟨(R u71 Z1155 71),Z2341,Z3512,(R u71 Z1155 71)⟩⟩,⟨⟨Z503,Z1471,Z2586,Z4055⟩,⟨(R u71 Z729 71),(R (R Z1794 u67 67) u100 100),Z2782,Z4146⟩,⟨Z982,(R Z2169 u122 122),(R u58 (R u57 Z2955 57) 58),Z982⟩,⟨(R u121 Z1251 121),Z2372,Z3718,(R u121 Z1251 121)⟩⟩,⟨⟨Z557,(R Z1530 u96 96),(R Z2644 u123 123),Z4073⟩,⟨(R u65 Z828 65),Z1889,Z2802,(R u65 Z828 65)⟩,⟨Z1045,(R u36 Z2228 36),(R (R Z3232 u59 59) u61 61),Z1045⟩,⟨Z1307,Z2412,Z3787,Z1307⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821954 ok1821954)
