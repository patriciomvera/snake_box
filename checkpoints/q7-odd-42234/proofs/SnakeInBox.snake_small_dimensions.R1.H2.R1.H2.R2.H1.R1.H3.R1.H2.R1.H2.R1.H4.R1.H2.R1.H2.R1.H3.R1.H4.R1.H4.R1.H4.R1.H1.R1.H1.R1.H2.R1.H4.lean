import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2479041 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 140204310388927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 837765199746654370) (lf 131956025983066) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 62129454243913)) (node (node (lf 1812127763) (lf 3277149) (lf 1812127763) (lf 1812127763)) (lf 12148170915) (lf 15906480325) (lf 132507057823949)) (node (node (lf 14832378013) (lf 17046757502) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 9224371956382669815962) (lf 132507192074417)) (node (node (lf 125906229502117) (lf 105565196386356) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697964) (lf 15504023779) (lf 545000433883349048))) (node (node (node (lf 73735) (lf 70926889590897) (lf 73735) (lf 73735)) (node (lf 15906218149) (lf 15704457322) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 128108608659625)) (node (node (lf 12147990677) (lf 1089608) (lf 12147990677) (lf 12147990677)) (lf 103916265447573) (lf 1712209) (lf 62129856929839)) (node (node (lf 10671579287) (lf 1187926) (lf 10671579287) (lf 10671579287)) (lf 4501284809600976371738) (lf 1810589) (lf 1007733)) (node (node (lf 88859811120685952352403462) (lf 125356540198966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 4280131069392286416932) (lf 16980599003))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (lf 16040452263) (lf 44535120453701) (lf 131407411962059)) (node (node (lf 252219172996677640) (lf 1187975) (lf 252219172996677640) (lf 252219172996677640)) (lf 105015777091751) (lf 1728659) (lf 132507192090799)) (node (node (lf 2617548835) (lf 17046839422) (lf 2617548835) (lf 2617548835)) (lf 9224227823600260169882) (lf 17114587343) (lf 2023603)) (node (node (lf 1384489) (lf 138550948364346) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 1892455) (lf 141304224768237))) (node (node (node (lf 1695879) (lf 3293455) (lf 1695879) (lf 1695879)) (lf 106114751766697) (lf 1053955576194228418) (lf 68726792478765)) (node (node (lf 981886983952629915) (lf 1106006) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 4353854987594686316566) (lf 9372026984762365821102)) (node (node (lf 55528088969251) (lf 98967321215016) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187757) (lf 2105565) (lf 8121147495)) (node (node (lf 8560118009301034123428) (lf 15704342600) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421857) (lf 131407143526567) (lf 4722938507100450308158)))) (node (node (node (node (lf 1204359) (lf 9445881521099734106302) (lf 1204359) (lf 1204359)) (node (lf 1053944579064422562) (lf 126459138850916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 57731273269289)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 7449862223) (lf 139104127590605)) (node (node (lf 8117414157133615939732) (lf 11275477032) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 1567303803656044572) (lf 132507057856689)) (node (node (lf 8412526040113556504708) (lf 125356405981236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808193998979228) (lf 15772475619) (lf 8523849851))) (node (node (node (lf 1122439) (lf 14167680482238152966208) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 138554572243056) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 1080992019110461608)) (node (node (lf 47830836387863) (lf 15301910628) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163571348) (lf 132505178595533) (lf 69826572574799)) (node (node (lf 14966579351) (lf 15302008932) (lf 14966579351) (lf 14966579351)) (lf 103916399648939) (lf 16980353181) (lf 1007735)) (node (node (lf 100617059377319) (lf 12214796342) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 128108474425509) (lf 17114816699))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (lf 62126769446959) (lf 468418346611146760) (lf 9224444023324234498250)) (node (node (lf 87421711769747) (lf 11275395112) (lf 87421711769747) (lf 87421711769747)) (lf 135802102669479) (lf 1728661) (lf 140203907735759)) (node (node (lf 11476967587) (lf 12482723864) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 1144036915530023070) (lf 1859795)) (node (node (lf 3837174995301750325256) (lf 119859653066816) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 7084410014100092207262) (lf 4353927054535982596134) (lf 141304224653533))) (node (node (node (lf 927837191354318982) (lf 3277089) (lf 927837191354318982) (lf 927837191354318982)) (lf 7084346957107568115856) (lf 1679437) (lf 68726792429645)) (node (node (lf 4093878299) (lf 15301927012) (lf 4093878299) (lf 4093878299)) (lf 66524279136309) (lf 122610379350171) (lf 70926084202605)) (node (node (lf 55528894341157) (lf 11274879016) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 2105553) (lf 8523800663)) (node (node (lf 8560118009301034107016) (lf 17046683720) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691323553) (lf 9076870068535266394310) (lf 141304358985951)))) (node (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 1597587) (lf 1597587)) (node (lf 11879686315) (lf 138553766936676) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 66527500738633)) (node (node (lf 14161240211) (lf 1106053) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 16040730831) (lf 8855504637150434525356)) (node (node (lf 6375612447) (lf 12215001142) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 14832853149) (lf 132506789224625)) (node (node (lf 56627600613411) (lf 12080578612) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244511) (lf 15772442787) (lf 8523833451))) (node (node (node (lf 40134926082057) (lf 17249067249) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702699) (lf 139654889193596) (lf 11879702699) (lf 11879702699)) (lf 56630151028807) (lf 1925227)) (node (node (lf 100615985488019) (lf 15704563818) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 1728595) (lf 61030076833839)) (node (node (lf 35736342749209) (lf 15704662122) (lf 35736342749209) (lf 35736342749209)) (lf 105015911276699) (lf 52232909938719) (lf 1007667)) (node (node (lf 127005338427555) (lf 12482838586) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372719) (lf 130307766132901) (lf 9372081034554964132026))) (node (node (node (lf 385041) (lf 3195149) (lf 385041) (lf 385041)) (lf 91882494649641645491191824) (lf 120410282221763) (lf 9224435015574619766954)) (node (node (lf 120407060603027) (lf 12214919222) (lf 120407060603027) (lf 120407060603027)) (lf 105015642742935) (lf 1613973) (lf 131407411994799)) (node (node (lf 12013854883) (lf 14630469656) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 14967087265) (lf 8389599349)) (node (node (lf 128104447402149) (lf 131954281152576) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588483047582) (lf 131407277777123) (lf 1153060609606910172))) (node (node (node (lf 663569) (lf 3162407) (lf 663569) (lf 663569)) (lf 1466419) (lf 14027432139) (lf 132507057873101)) (node (node (lf 6241361941) (lf 15704580202) (lf 6241361941) (lf 6241361941)) (lf 31339772715033) (lf 138003676356763) (lf 4722875450107926216752)) (node (node (lf 99517145063587) (lf 126455112319016) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 1859683) (lf 7986667575)) (node (node (lf 129204361732267) (lf 15704342614) (lf 129204361732267) (lf 129204361732267)) (lf 106115557171361) (lf 9076870068535266164902) (lf 141304358953151)))) (node (node (node (node (lf 1122437) (lf 70927023841345) (lf 1122437) (lf 1122437)) (node (lf 11879686309) (lf 15436021862) (lf 11879686309) (lf 11879686309)) (lf 8338874188302428700867) (lf 66528037642281)) (node (node (lf 29139004497941) (lf 12080685108) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447603) (lf 14966972615) (lf 1957999)) (node (node (lf 3468267126628559306774) (lf 12886089792) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105565532881064) (lf 139103053766861) (lf 9445818464107209818288)) (node (node (lf 56628540137507) (lf 105565330604086) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956063) (lf 4280131071041755430980) (lf 8255266875))) (node (node (node (lf 630801) (lf 141304224686273) (lf 630801) (lf 630801)) (lf 11745452199) (lf 127007486173379) (lf 130307900334283)) (node (node (lf 18143619768329) (lf 16912449541) (lf 18143619768329) (lf 18143619768329)) (lf 4353683833214512447510) (lf 6107586627) (lf 69826438291503)) (node (node (lf 12953329823) (lf 1187960) (lf 12953329823) (lf 12953329823)) (lf 9224227824150620029098) (lf 12913148743045081579550) (lf 4501537042519412064306)) (node (node (lf 8486285992611741450374) (lf 126456320278586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117023) (lf 1062977070778040484) (lf 4722929499901061333052))) (node (node (node (lf 1433745) (lf 3162383) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 129206509461699) (lf 68727060930667)) (node (node (lf 120409073901723) (lf 12886007872) (lf 120409073901723) (lf 120409073901723)) (lf 9076653869361651925142) (lf 531476438915366982) (lf 140203773452463)) (node (node (lf 8338730055520019054755) (lf 16107044888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311901) (lf 17248805073) (lf 8389566517)) (node (node (lf 128104984289445) (lf 704584) (lf 128104984289445) (lf 128104984289445)) (lf 4722659250934311747616) (lf 131407277777063) (lf 1153060608667254972))) (node (node (node (lf 1712273) (lf 3211569) (lf 1712273) (lf 1712273)) (lf 3959873587) (lf 14027432133) (lf 130307900350637)) (node (node (lf 12684861595) (lf 1106040) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 8191345281055680184474) (lf 132507192107217)) (node (node (lf 125906229436579) (lf 138549740404776) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472861) (lf 6778806307) (lf 139654554501302)) (node (node (lf 102816082649251) (lf 17046683734) (lf 102816082649251) (lf 102816082649251)) (lf 106115288670369) (lf 66527500755045) (lf 140204578824415))))) (node (node (node (node (node (lf 1204357) (lf 140204310257855) (lf 1204357) (lf 1204357)) (node (lf 1053937981860438178) (lf 14630715482) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 62129454243881)) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 15906611405) (lf 132507057823917)) (node (node (lf 12684861589) (lf 196625) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 1810525) (lf 132507191877809)) (node (node (lf 6641602578041397330052) (lf 12080185396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697948) (lf 15772459235) (lf 576527280676601912))) (node (node (node (lf 188423) (lf 70926889590849) (lf 188423) (lf 188423)) (node (lf 15906349229) (lf 138554169589866) (lf 15906349229) (lf 15906349229)) (lf 15369543875) (lf 132506789404841)) (node (node (lf 810733704834072708) (lf 1089622) (lf 810733704834072708) (lf 810733704834072708)) (lf 101716973625493) (lf 62127843418185) (lf 69826572574823)) (node (node (lf 12819095707) (lf 14630469649) (lf 12819095707) (lf 12819095707)) (lf 105016045559987) (lf 16980353229) (lf 958563)) (node (node (lf 96218610196643) (lf 126456051843126) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 4280131071041755185188) (lf 16980598971))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (lf 16040583343) (lf 57729259986953) (lf 131407411962027)) (node (node (lf 1269787) (lf 196615) (lf 1269787) (lf 1269787)) (lf 105015777091735) (lf 14698569923) (lf 140203907735783)) (node (node (lf 2886000675) (lf 11274616856) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 17114587295) (lf 2056419)) (node (node (lf 26940786663461) (lf 139650460008506) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 57731273252903) (lf 139105067180253))) (node (node (node (lf 1433759) (lf 3326223) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 1053962173398221003) (lf 68727060930661)) (node (node (lf 981886983818403986) (lf 14630469639) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558581) (lf 1794139) (lf 9372026984762097385646)) (node (node (lf 29140078370853) (lf 100066832859176) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187741) (lf 1810593) (lf 8121147479)) (node (node (lf 8560081976655523119240) (lf 16107044936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 135805726941383) (lf 4722938507100450177086)))) (node (node (node (node (lf 1335431) (lf 9445881521099733975230) (lf 1335431) (lf 1335431)) (node (lf 3288703013) (lf 128658162139236) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 66528037642341)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (lf 12550824099) (lf 14027448523) (lf 139104127590573)) (node (node (lf 1302559) (lf 12080021521) (lf 1302559) (lf 1302559)) (lf 106115288719541) (lf 1810651) (lf 132507057660081)) (node (node (lf 8412526040113757855876) (lf 126455917625396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 15504007363) (lf 8389615723))) (node (node (node (lf 1237127) (lf 141304359002353) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 139654083887216) (lf 7449485359) (lf 7449485359)) (lf 47833655337027) (lf 128108541542568)) (node (node (lf 47832447000599) (lf 15435874309) (lf 47832447000599) (lf 47832447000599)) (lf 828761849185206420) (lf 16174948559) (lf 69826572574767)) (node (node (lf 14966841503) (lf 15435874321) (lf 14966841503) (lf 14966841503)) (lf 103916399648923) (lf 1826911) (lf 974947)) (node (node (lf 127005338443943) (lf 138550679928886) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 130307497681093) (lf 16846250203))) (node (node (node (lf 1679533) (lf 3293443) (lf 1679533) (lf 1679533)) (lf 62126769446953) (lf 113813212455107) (lf 9224444023324234498218)) (node (node (lf 102815008792731) (lf 12080021511) (lf 102815008792731) (lf 102815008792731)) (lf 135802102669463) (lf 14832787653) (lf 140203907735727)) (node (node (lf 12013838499) (lf 12885426200) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 1827037) (lf 1859763)) (node (node (lf 3837174995301750308872) (lf 125357211287616) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9371810785588751548590) (lf 4353900032388126785574) (lf 141304224653501))) (node (node (node (lf 139273) (lf 3178789) (lf 139273) (lf 139273)) (lf 8855234388183685070992) (lf 5436448837) (lf 68726792429613)) (node (node (lf 2214830101) (lf 15435874311) (lf 2214830101) (lf 2214830101)) (lf 35737953558569) (lf 121510733373595) (lf 62129856946225)) (node (node (lf 88253503491431971867082756) (lf 11274993704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021045) (lf 1712289) (lf 8523800631)) (node (node (lf 1400875) (lf 14630469718) (lf 1400875) (lf 1400875)) (lf 141300197744817) (lf 9076870068535266394278) (lf 141304358985919)))) (node (node (node (node (lf 1597603) (lf 2105473) (lf 1597603) (lf 1597603)) (node (lf 11611234469) (lf 139653278580836) (lf 11611234469) (lf 11611234469)) (lf 14161600707) (lf 66527500738601)) (node (node (lf 7748434236364146507923) (lf 1187973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4279914871868140961828) (lf 13893198023) (lf 9298240007368015970476)) (node (node (lf 2080595991) (lf 12482723857) (lf 2080595991) (lf 2080595991)) (lf 105565532897460) (lf 14832853197) (lf 9445818464107210014928)) (node (node (lf 30239724216359) (lf 138550545711156) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 8634112179769926238370) (lf 8523833435))) (node (node (node (lf 79174032212100) (lf 141304358904001) (lf 79174032212100) (lf 79174032212100)) (lf 11879702695) (lf 56630687899719) (lf 138004750246123)) (node (node (lf 86871553228934) (lf 16107217008) (lf 86871553228934) (lf 86871553228934)) (lf 31339772698647) (lf 6107619411) (lf 69826438324303)) (node (node (lf 10625612834976808796176) (lf 16107044881) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 105015911211163) (lf 69825364451359) (lf 811091)) (node (node (lf 127005875298467) (lf 12482953274) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372703) (lf 128108474179749) (lf 2072701))) (node (node (node (lf 647185) (lf 3244301) (lf 647185) (lf 647185)) (lf 91882494649641645356941328) (lf 129206375243971) (lf 9224444022773874507946)) (node (node (lf 120409073885339) (lf 12482723847) (lf 120409073885339) (lf 120409073885339)) (lf 135802505322663) (lf 14832672917) (lf 140203773485263)) (node (node (lf 15235080355) (lf 15301640216) (lf 15235080355) (lf 15235080355)) (lf 35738221977645) (lf 1827025) (lf 8121131109)) (node (node (lf 101716705222823) (lf 12885884992) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 128108608643239) (lf 1153060609606910140))) (node (node (node (lf 1187977) (lf 3227943) (lf 1187977) (lf 1187977)) (lf 3691421747) (lf 13758980293) (lf 132507057873069)) (node (node (lf 6241624093) (lf 16107044871) (lf 6241624093) (lf 6241624093)) (lf 66524279136297) (lf 120410684874907) (lf 4722875450107657584688)) (node (node (lf 125905424130211) (lf 128654135607336) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138589) (lf 6913040483) (lf 17114783975)) (node (node (lf 102815948431523) (lf 16107044950) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728441) (lf 9076870067985174806694) (lf 141304358887647)))) (node (node (node (node (lf 1220741) (lf 70927023808625) (lf 1220741) (lf 1220741)) (node (lf 12685025453) (lf 138553901154406) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 62129453998121)) (node (node (lf 99516339626131) (lf 12214902838) (lf 99516339626131) (lf 99516339626131)) (lf 103915996995733) (lf 16040714439) (lf 62129856929895)) (node (node (lf 10805829787) (lf 589841) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 139103053766813) (lf 9445818464106941382832)) (node (node (lf 56628540203047) (lf 12214403126) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 4280131071041755430948) (lf 8255135803))) (node (node (node (lf 9887797121271134814212) (lf 17249050817) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 113263053914246) (lf 130307900334251)) (node (node (lf 31337759301641) (lf 16912523388) (lf 31337759301641) (lf 31337759301641)) (lf 4353710855362368028694) (lf 6107586579) (lf 132507192090855)) (node (node (lf 12953329821) (lf 16912449553) (lf 12953329821) (lf 12953329821)) (lf 9224227824150620029082) (lf 14967070927) (lf 2056439)) (node (node (lf 8486322021408760414342) (lf 128655343566906) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 105015911309487) (lf 1044961022799544484) (lf 4722929499901061201980))) (node (node (node (lf 1695889) (lf 3211535) (lf 1695889) (lf 1695889)) (lf 106114751783081) (lf 129207314800843) (lf 62129722712141)) (node (node (lf 120409073868947) (lf 589831) (lf 120409073868947) (lf 120409073868947)) (lf 9076626847213796245654) (lf 531476438915366934) (lf 9372026984762366017742)) (node (node (lf 1351717) (lf 983064) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 14966988961) (lf 7852564533)) (node (node (lf 128105521160357) (lf 14630469704) (lf 128105521160357) (lf 128105521160357)) (lf 4722659249834531618848) (lf 135805324288199) (lf 2089087))) (node (node (node (lf 1204243) (lf 3309873) (lf 1204243) (lf 1204243)) (lf 3691405347) (lf 14832771277) (lf 139104127639757)) (node (node (lf 14832345243) (lf 16912449543) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 9224371956933029675162) (lf 132507192107185)) (node (node (lf 99517413531813) (lf 139649252048936) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 7181492323) (lf 576527280676700264)) (node (node (lf 129204361715875) (lf 125358956118106) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 57731273498697) (lf 140204578824383))))) (node (node (node (node (node (lf 1335429) (lf 140203773386943) (lf 1335429) (lf 1335429)) (node (lf 1053944579064430763) (lf 138553095848026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602263833815416992) (lf 66527500755017)) (node (node (lf 10403094675) (lf 3342687) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 8707854109071898132676) (lf 139104396091597)) (node (node (lf 14832345237) (lf 1187864) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 68725718605901) (lf 141303419347177)) (node (node (lf 8412490009117514285188) (lf 12080300084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401632412) (lf 15369789635) (lf 576527280542384184))) (node (node (node (lf 319495) (lf 70926889525313) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 139653681234026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15369609413) (lf 132506789388457)) (node (node (lf 1237015) (lf 14630821978) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 12396576851988690042896) (lf 62129856897103)) (node (node (lf 14966579355) (lf 14630920282) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 16980353181) (lf 958547)) (node (node (lf 100616656707747) (lf 128655075131446) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 130307766132963) (lf 17114816747))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (lf 8781505959783715651750) (lf 468414498119122952) (lf 131407411765419)) (node (node (lf 50031738740763) (lf 1105944) (lf 50031738740763) (lf 50031738740763)) (lf 135802505339063) (lf 14698569875) (lf 132507192058063)) (node (node (lf 3422871587) (lf 12080021528) (lf 3422871587) (lf 3422871587)) (lf 35738222026805) (lf 140202699612367) (lf 2056403)) (node (node (lf 3837174995301750325284) (lf 12885491776) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551833775) (lf 61029808365607) (lf 139105067180221))) (node (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 1053962173263995074) (lf 68727060930637)) (node (node (lf 981886983952621714) (lf 14630838362) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772813353) (lf 122610379350227) (lf 9372022478413690945710)) (node (node (lf 55528357437477) (lf 102265856147496) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472891) (lf 17248788689) (lf 8121147447)) (node (node (lf 8560118005452542083208) (lf 983112) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389105) (lf 135805726941351) (lf 4722938504900890050622)))) (node (node (node (node (lf 1597575) (lf 9445881521099197104318) (lf 1597575) (lf 1597575)) (node (lf 4094009381) (lf 131956697071716) (lf 4094009381) (lf 4094009381)) (lf 14161584323) (lf 62129454227529)) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 14027448519) (lf 9298240007368016167116)) (node (node (lf 2214846487) (lf 12080783412) (lf 2214846487) (lf 2214846487)) (lf 101717107974313) (lf 14832853197) (lf 141303419314385)) (node (node (lf 1368103) (lf 128654940913716) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 15504007331) (lf 8389615707))) (node (node (node (lf 1368199) (lf 17249067261) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 16912449656) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 131957033582760)) (node (node (lf 47832446984211) (lf 15436128358) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 16174948557) (lf 69826438324327)) (node (node (lf 8191210140627843104918) (lf 15436226662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 52232909938767) (lf 1007715)) (node (node (lf 127005875314855) (lf 139650191573046) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405471) (lf 125909316706469) (lf 16846250171))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (lf 91880723694654925561987088) (lf 120410416455883) (lf 8781713157805590528170)) (node (node (lf 120407194837147) (lf 12080701492) (lf 120407194837147) (lf 120407194837147)) (lf 105015642841255) (lf 14832787605) (lf 140203773485287)) (node (node (lf 15235063971) (lf 589848) (lf 15235063971) (lf 15235063971)) (lf 68723570860085) (lf 14967087313) (lf 1728691)) (node (node (lf 97318121824421) (lf 126456722931776) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751548574) (lf 4353927054535982366758) (lf 141304224522429))) (node (node (node (lf 270353) (lf 3227941) (lf 270353) (lf 270353)) (lf 8855301943827497320592) (lf 6241755205) (lf 132507057873125)) (node (node (lf 4093911069) (lf 15436144742) (lf 4093911069) (lf 4093911069)) (lf 35737953558553) (lf 122610245066955) (lf 70926083956785)) (node (node (lf 88255274378863047984037892) (lf 119858042454056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021037) (lf 2105505) (lf 7986798679)) (node (node (lf 58827831877675) (lf 15301640278) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744801) (lf 8781695141208057757862) (lf 141304358953199)))) (node (node (node (node (lf 873787397950718084) (lf 70927023841401) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12684992683) (lf 128658296356966) (lf 12684992683) (lf 12684992683)) (lf 15235342531) (lf 57731139051561)) (node (node (lf 1220629) (lf 1089560) (lf 1220629) (lf 1220629)) (lf 4279914871868140961812) (lf 14966972619) (lf 9298226494919463764140)) (node (node (lf 6375596055) (lf 12483436602) (lf 6375596055) (lf 6375596055)) (lf 101717040857256) (lf 16980353243) (lf 9445818464107210014896)) (node (node (lf 56628003282983) (lf 139650057355316) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211743) (lf 1876069) (lf 8523833403))) (node (node (node (lf 237585) (lf 17249067201) (lf 237585) (lf 237585)) (lf 12819243183) (lf 56630687883331) (lf 131407546245323)) (node (node (lf 100065692762246) (lf 983045) (lf 100065692762246) (lf 100065692762246)) (lf 4353710855362368127014) (lf 5839151171) (lf 69826438324271)) (node (node (lf 106113677910173) (lf 16107315312) (lf 106113677910173) (lf 106113677910173)) (lf 102816351084699) (lf 69825364418639) (lf 811059)) (node (node (lf 127005875364007) (lf 119859250413626) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117047) (lf 130307497435301) (lf 70926889558125))) (node (node (node (lf 9961593105864873607174) (lf 3260685) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318524526761) (lf 129207314784459) (lf 1941613)) (node (node (lf 102815008776339) (lf 12483354682) (lf 102815008776339) (lf 102815008776339)) (lf 7010591510958326464662) (lf 120960373522580) (lf 140203773485231)) (node (node (lf 12013887651) (lf 15435874328) (lf 12013887651) (lf 12013887651)) (lf 68723839311925) (lf 2105567) (lf 8121131061)) (node (node (lf 128104984289447) (lf 138551351017536) (lf 128104984289447) (lf 128104984289447)) (lf 1581121) (lf 135805726957799) (lf 1153060609606779068))) (node (node (node (lf 1319057) (lf 3309863) (lf 1319057) (lf 1319057)) (lf 3959857203) (lf 14832738507) (lf 139104127639781)) (node (node (lf 10805813403) (lf 16107233392) (lf 10805813403) (lf 10805813403)) (lf 66524279136281) (lf 138003407790235) (lf 132507192107241)) (node (node (lf 99517413499043) (lf 131952670539816) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472885) (lf 7181475939) (lf 17114783927)) (node (node (lf 129204227498147) (lf 983126) (lf 129204227498147) (lf 129204227498147)) (lf 106115557105825) (lf 1908841) (lf 141304358887615)))) (node (node (node (node (lf 1351813) (lf 70927023808577) (lf 1351813) (lf 1351813)) (node (lf 15906250925) (lf 139653412798566) (lf 15906250925) (lf 15906250925)) (lf 55530236715075) (lf 66527500509225)) (node (node (lf 10537312403) (lf 12483338298) (lf 10537312403) (lf 10537312403)) (lf 99517816152213) (lf 16040845519) (lf 69826572574827)) (node (node (lf 10805829783) (lf 1187912) (lf 10805829783) (lf 10805829783)) (lf 4501284810151336230954) (lf 1810637) (lf 9445818463007429755056)) (node (node (lf 88858040197222780681601030) (lf 12214517814) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148511) (lf 3984965149814424109092) (lf 17114833147))) (node (node (node (lf 1417361) (lf 17248952513) (lf 1417361) (lf 1417361)) (lf 16040452267) (lf 126457193447558) (lf 138004616011947)) (node (node (lf 252215324504653832) (lf 17046683653) (lf 252215324504653832) (lf 252215324504653832)) (lf 4353710854812276670486) (lf 1794259) (lf 140203907735787)) (node (node (lf 864779649745649808) (lf 16912621692) (lf 864779649745649808) (lf 864779649745649808)) (lf 9224227824150619963546) (lf 17114587355) (lf 2023651)) (node (node (lf 8486322024707362447494) (lf 131953878499386) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309471) (lf 1062975421309026468) (lf 4722929499900524331068))) (node (node (node (lf 1302663) (lf 3244303) (lf 1302663) (lf 1302663)) (lf 132503030849705) (lf 129207314768067) (lf 68726792478821)) (node (node (lf 837756402579759250) (lf 1105992) (lf 837756402579759250) (lf 837756402579759250)) (lf 9076653869361651826838) (lf 531472590289027094) (lf 9372026984762366017710)) (node (node (lf 24741763391523) (lf 16912449560) (lf 24741763391523) (lf 24741763391523)) (lf 68723570810909) (lf 17248805025) (lf 2023543)) (node (node (lf 128105521225897) (lf 15301640264) (lf 128105521225897) (lf 128105521225897)) (lf 106115691421881) (lf 135805324288167) (lf 70927023726687))) (node (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 15906513101) (lf 139104127639725)) (node (node (lf 10805813397) (lf 16912539772) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 9224371956933029609626) (lf 141303419363561)) (node (node (lf 125905692598437) (lf 100067638165556) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 6913024067) (lf 4722911483303528562744)) (node (node (lf 129205167055019) (lf 126458467762266) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545776) (lf 57731273498665) (lf 140204578693311))))) (node (node (node (node (node (lf 1597573) (lf 9445881521099734106334) (lf 1597573) (lf 1597573)) (node (lf 1053944578930204834) (lf 139652607492186) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1597507) (lf 66527500754985)) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (lf 12282388643) (lf 6375989319) (lf 139104396091565)) (node (node (lf 14832607389) (lf 11274616849) (lf 14832607389) (lf 14832607389)) (lf 66524816023577) (lf 68725718605853) (lf 132507057856721)) (node (node (lf 8412526037914533249156) (lf 119858847760436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 15369789603) (lf 2056315))) (node (node (node (lf 581639) (lf 70926621089857) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 16107110512) (lf 3288719399) (lf 3288719399)) (lf 1026932878448541828) (lf 131957033582820)) (node (node (lf 47830433718291) (lf 15301640197) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163571364) (lf 12396716465226540220432) (lf 62129856897071)) (node (node (lf 12819095703) (lf 15301640209) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 16980353229) (lf 958515)) (node (node (lf 127004935774371) (lf 131953610063926) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 128108474425541) (lf 17114816731))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 468418346611163144) (lf 129207851638955)) (node (node (lf 10404368998033204142098) (lf 11274616839) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107859607) (lf 1728709) (lf 132507192058031)) (node (node (lf 11208532131) (lf 12214255640) (lf 11208532131) (lf 11208532131)) (lf 68723839311931) (lf 140202699612319) (lf 2056371)) (node (node (lf 3837174991453258285064) (lf 12885606464) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200551833759) (lf 4353927054535982596166) (lf 139105067049149))) (node (node (node (lf 1695919) (lf 3178785) (lf 1695919) (lf 1695919)) (lf 132504104607913) (lf 1053962173398212802) (lf 68727060930605)) (node (node (lf 1286173) (lf 15301640199) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 122610379350219) (lf 1974385)) (node (node (lf 55528894308389) (lf 105564391079976) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 14832771233) (lf 8523800679)) (node (node (lf 8560118009301034123400) (lf 16912449608) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389089) (lf 131407143297191) (lf 4686022498755334094910)))) (node (node (node (node (lf 1335443) (lf 9445881518900173848766) (lf 1335443) (lf 1335443)) (node (lf 3984766962290204688420) (lf 15301804132) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 15235326147) (lf 62129454227497)) (node (node (lf 12013756563) (lf 3211649) (lf 12013756563) (lf 12013756563)) (lf 6863008549520194945170) (lf 14966989007) (lf 9298240007368016167084)) (node (node (lf 4228128799) (lf 12214255633) (lf 4228128799) (lf 4228128799)) (lf 106115288719529) (lf 16980353243) (lf 141303419314353)) (node (node (lf 30239321546787) (lf 131953475846196) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 15772442819) (lf 8389615675))) (node (node (node (lf 1630343) (lf 141304359002305) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 17046683768) (lf 7449600047) (lf 7449600047)) (lf 47834058006599) (lf 131957033566376)) (node (node (lf 47832447049751) (lf 15704342533) (lf 47832447049751) (lf 47832447049751)) (lf 846777897163456660) (lf 1080978823360118928) (lf 61030076833871)) (node (node (lf 1318945) (lf 15704342545) (lf 1318945) (lf 1318945)) (lf 105015911276715) (lf 69825364451415) (lf 1007699)) (node (node (lf 100617059360931) (lf 105565599039546) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117051) (lf 130307766132933) (lf 16846119099))) (node (node (node (lf 253969) (lf 3178765) (lf 253969) (lf 253969)) (lf 91882494582086001678942224) (lf 129206509478091) (lf 9224444023324234301610)) (node (node (lf 102814874558611) (lf 12214255623) (lf 102814874558611) (lf 102814874558611)) (lf 105015642841239) (lf 1810629) (lf 131407411994831)) (node (node (lf 11476983971) (lf 704536) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 17248805085) (lf 1126035161941164210)) (node (node (lf 101716168335525) (lf 128655746220096) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751483038) (lf 4353927053985891008550) (lf 139104127525053))) (node (node (node (lf 401425) (lf 3309861) (lf 401425) (lf 401425)) (lf 8855301943827497287824) (lf 7315628109) (lf 139104396091627)) (node (node (lf 6241394717) (lf 15704342535) (lf 6241394717) (lf 6241394717)) (lf 66524816023607) (lf 122610245001371) (lf 4722875450107926216784)) (node (node (lf 95119098552483) (lf 125355600674856) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 1153043565163184288) (lf 7986798647)) (node (node (lf 102816082665643) (lf 15435874390) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171377) (lf 9076843046387410583718) (lf 141304358953183)))) (node (node (node (node (lf 303109) (lf 70927023841393) (lf 303109) (lf 303109)) (node (lf 15906218155) (lf 131956831289446) (lf 15906218155) (lf 15906218155)) (lf 15235375299) (lf 66528037642313)) (node (node (lf 29138736029715) (lf 11275378728) (lf 29138736029715) (lf 29138736029715)) (lf 4279896855820162596884) (lf 16040714443) (lf 9298240007367613317292)) (node (node (lf 6375858207) (lf 12885426193) (lf 6375858207) (lf 6375858207)) (lf 105565532897448) (lf 14832853149) (lf 8892402629997261095088)) (node (node (lf 56628540153895) (lf 102266795671606) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956087) (lf 57731139264549) (lf 8255266907))) (node (node (node (lf 368657) (lf 17249050865) (lf 368657) (lf 368657)) (lf 16040468655) (lf 56630687948871) (lf 131407546245291)) (node (node (lf 100066162565254) (lf 1089656) (lf 100066162565254) (lf 100066162565254)) (lf 4353710855362368126998) (lf 5839151123) (lf 69826438291535)) (node (node (lf 10805829789) (lf 983057) (lf 10805829789) (lf 10805829789)) (lf 7010609527555859234970) (lf 69825364418591) (lf 679987)) (node (node (lf 6715398561535624495238) (lf 125356808634426) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117039) (lf 1062977070778040516) (lf 4722929499901061333084))) (node (node (node (lf 1302673) (lf 3293453) (lf 1302673) (lf 1302673)) (lf 106114751783085) (lf 120410416439491) (lf 62129722712165)) (node (node (lf 120407194820755) (lf 12885426183) (lf 120407194820755) (lf 120407194820755)) (lf 9076653869361651925158) (lf 52232641470487) (lf 140203773452495)) (node (node (lf 15235113123) (lf 15704342552) (lf 15235113123) (lf 15235113123)) (lf 68723839311917) (lf 1826977) (lf 8389566565)) (node (node (lf 128105521160359) (lf 139650862661696) (lf 128105521160359) (lf 128105521160359)) (lf 4722659250934311747632) (lf 131407277777095) (lf 1139548160517701820))) (node (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (lf 3557187603) (lf 15906480331) (lf 130307900350669)) (node (node (lf 10537361557) (lf 983047) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 9224371956933029675210) (lf 141303419363565)) (node (node (lf 125905692565667) (lf 11275272232) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 6778806339) (lf 16577781943)) (node (node (lf 129205167038635) (lf 16912449622) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728433) (lf 62129454243941) (lf 141304358756543)))) (node (node (node (node (lf 1613957) (lf 70927023743041) (lf 1613957) (lf 1613957)) (node (lf 12684992677) (lf 131957099724906) (lf 12684992677) (lf 12684992677)) (lf 13758931139) (lf 132506789404901)) (node (node (lf 12147925139) (lf 12885991488) (lf 12147925139) (lf 12147925139)) (lf 103916265447589) (lf 8781650092566125297862) (lf 62129856929871)) (node (node (lf 12819112095) (lf 704529) (lf 12819112095) (lf 12819112095)) (lf 4501284810151336230938) (lf 2072797) (lf 974965)) (node (node (lf 88859811084653856798556166) (lf 119858981978166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 4280113054993776934948) (lf 16980599019))) (node (node (node (lf 1679505) (lf 1157564759124345024) (lf 1679505) (lf 1679505)) (lf 12819226791) (lf 126457663250566) (lf 130307900137643)) (node (node (lf 252219172996694024) (lf 17046741118) (lf 252219172996694024) (lf 252219172996694024)) (lf 105015777091763) (lf 1728707) (lf 132507192090831)) (node (node (lf 1335331) (lf 17046683665) (lf 1335331) (lf 1335331)) (lf 9224218816401005428890) (lf 14967070879) (lf 2023635)) (node (node (lf 8486322024707295297670) (lf 12483231802) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866551) (lf 1062977070777794724) (lf 4612235521360850026556))) (node (node (node (lf 1433735) (lf 3260687) (lf 1433735) (lf 1433735)) (lf 132504104607919) (lf 981897982156300482) (lf 68726792478797)) (node (node (lf 981871590655615122) (lf 704519) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653868811560468630) (lf 531476438915268630) (lf 8855513644349823500462)) (node (node (lf 29139809902627) (lf 17046683672) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 1810641) (lf 8523817079)) (node (node (lf 6789194545579406164104) (lf 15435874376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421873) (lf 128108608413863) (lf 4722938507100450308190))) (node (node (node (lf 3422724115) (lf 3342673) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 14832738501) (lf 139104396091621)) (node (node (lf 12684894365) (lf 17046683655) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 9224362949183415074970) (lf 132507192074449)) (node (node (lf 125906229469349) (lf 102266661453876) (lf 125906229469349) (lf 125906229469349)) (lf 7084401006900703232156) (lf 6913024035) (lf 576527280676700216)) (node (node (lf 129205167022243) (lf 128657491050586) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545760) (lf 66528037642343) (lf 140204310388959))))))
set_option maxRecDepth 524288 in
private def p2479041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25041c5839f08020d9448a4be380ee01d403981df03d206342fa87810ef6204c2028375121a0ba45e58911128206b44968be18d5a172255dc75300ee01d40b38613121a0dd45f087810ef60b8455d4be186ea01dc03a875f0eca2504488882f17bf0c2c2024bb782b624c42ba8595007e00f449e8695176e24825e0c3090f052eee3a9807700e62f7c2fa8bbb03d2204c170877e976f1d4c03b80730ec62edc4848bdf0bea2eec0f4881317812f7e03c807700e61e043bd82e1102620840ef81e9126a06343118719125a1a642e44bb78ea601dc03a86130f021dec17082f3102620545db4bdd8366056220ec41d085611125edc38d056d2f6632e87b897a32f4449a4bd78f32292a5eac0ab017d2f4e3a985750cae182c2cc485190a201525e8c07900ee00fc01e86c315661a5438b4bcf84e60ada5e6c7910d5a0e5c54d4bcb80ee01d417d82e9177a24625e4c09905292f1e3b08780978b0bec13a834514b12ace03c807710562aca427c84f00752eee03c80770bea182c5dd4bc3869a1eea5e0c2e115d5210e1c583389083210c4204bbf886613625decbb512212eee38e89349773182c49a4bb7922225045dac3b508052ece17f8aae976319643db4baf8aea0e0e32e859887030e0c0238380975b12f427d4add90722eac564868515b92eae3ea87d30a522c8a592c4ad16492ea618781ad03cd2b261bc8ac8974f11f423c85b6974b1b1c0d885ea97470c3c16b4b9f973e2e8629186890fa12e7e5718b9d8fa21f4c2928ac897372a4422f4b99900e202c1dc8a96972f033427c4b8397062e565ca89690c1e27725cac61b0c1a25ba5c9c6c70e352e2e361892c97072e0c5064b87970e1a243458b8a972322b44548b8f8b0216ea5c6cb870d0e1a145c5ca6d009a2e261bc87d4970f1f443e9837714d92e1617e803101812e0e4f1861512e92e065c089df0c2a25c25c0c5fb0bfa25a2536c51b14d92dfe1da879d10152df61ba82a896f718745bcc3050f052c3e0808483161d2dde13383fc96eb09840f44b73834607925b8c7610c0a1dea5b7c7950fc52db62fa877a96d71d544424b698eaa1df25b3c5f50ef92d9634c87de96c71d943be4b618ec61df25afc61d0f052d760c682b496b7087c0264b598c261df25abc6190ef92d561cb82b496a71dac1cb87e296a305fc31285b896830df41bd8b40969f1d8c2bd85ff169b10cc2e34b4b86022bea5a4c3010eaa2d125a3c17f0c4a160c33685b8968b1d7c5684b438ebe1dfa578c31115e12b561888ad496831a140264b3f84fe0d7c1534b3d8c2e1e0a59dc2f5110b1d943bf4863910a213602a884d10c52ce61a6831e955b1d645564b378e96192a59ac38b0fc52cae3b38b2a96670dac3eb47e58a561f92598c68100992cbe303877c965b0dd43ea4b2b8d6e1f7a594c6a30fbd2c9e3b1877a964b1a0438e4b238d0a2c3a590c775076a2b5a58fc5730b8d2c7621985a38ae6172a2cec59d0e46168a576c3a915d92c6e0d685ea95fb0a141df8afc96331da43f14b178496072a58ac49b0e352c4e36b8806962308fc0344b0f8d0e0132586c6a30fc1173e35685ce961709e415a4b098eca2c1e4118afe960b1d9457f4b0382560f42580c7e309121f8257fc7510efd2bf63d4833a95f71d543bf4af98ea22bd257bc6a90fbd2bd640a877e95e70dd418583fe95e3099c2014aef86d60cea576c28505b12bae3b1877e95d314bc3f14ae78d9212ac38c4ae5868e1eea571c68b00992b860a4820295bf1b0c4044add8a4e1f4256dc7a9075e296a56cc7a109f52b5e13e830b05b12b56133840495a71a642f54acd897a2b32568c81d0efd2b3e22e8500959b142c27d4acb84ce079a564c37700992b1e13e830d05b52b1640e87829587206c3c14ac18ea61e0255fc4310b8d21ce4448872957b0c2c16d4abb9026101255cc6750f3e1f4a55bc76d096614b421b84d8956b0c2c5584ab38d861c6a558c37508092abe3aa8780955b09d41a68292955720543be4aa988fe0132553c5730b352a9621284d1055a0dcc1b8804c952311d45484aa38b7616e4240868300992a5e24d8a9695431b6424d8068953f07fc3294a9d8d76194a54dc75f0fc12a6632e8a94952f090c0344a958eb20d5440c87b89527065c2e44a9188ee1f42547c74d065613ea546c58d0e9d2a2e2c3874e95131b244158806950f06640cd8845908a0002542c2ef0ef92a0e0ad85bc8117022c3a74a81812a0a5a53fc33b025613ea53ec0db09f529ee1d6833a94f302ac15b4a77832e0ad253ac0ab09b529ce19d8a718e822022537c7730b121d3a536c519009929ae1b78a5e94d3192c329822308ee013242dc23f02b1214642d88478076211c428484190820002533c58f08ba1942532c00100762104445884e94c7182c2cd4a6185de290a52fc67d0cf6013252ec45b0a8a13da52dc27f06be0cea52cc7550525295e2ff877a94ab1dac1cf87e094a7198c528c3550f7122363b685c6908b0154422888d10b5293e42d8054949b0bbc411877c949709e439c4785881e102c32447838f0a1c7c3c14a49834e17ba523c5ff0ec21df2522c1ad0bdd290e3a9860b0ef929064c585ff131d28fe17d8998947b266451dc30512c528e651b899905f625f251bc2e905de260251aca33141e28642fb8a26946728cc50485ff141928ce2fc860b142d) (q (ReplayFast.packedGroup 6 0x1e8c1b28b0f080934c624e848f0e3534be38a84910e3934b63aa8a469a57116c2c486cf0c9134a63c487e09a4f05f40f44d258a5e1f7a691c6550f71348631f84fe9a3f1dcc5db4d1d8cee192423985b69a37049419d4d19895a15ba587c7d3161e1f5268bc6710ce6013268ac1f70671216642c80549a27085c1014d118a821f22687c433185d34361ae87ba9a1702641ae829481e303c414a4d0982920ce242bc03b1106215a683c52f1a0b12cc26c4d038e9a0cea680c78b19ff19643dc4cfd8e2a11f438d4cfb8276100267cc7890f712cde59b833899ef07f419c4cf582920622679c151029e0ce2678c7430e96160c2c38203067133be1a187b899db084c19c4ceb831a0ae2674c55d07f5339e3b781990afe1722672c1ff067129660ad8a5899c70ba43be4ce18b8e1ccc26e4cdf82fe2cfa598c341067203e4534468f8d062cc2346c68d00961a3a608c091182133763d5864a99b715cc3b386a30b9133660d682d699af183c6044cd594aa1f841c9899899a7334c3b5877113f1334e4ce8769135933463b187651339333e50e876913dd33360d982de999701240238690879b2eb427b822301f22a4402643cb8e4a1c7c66142dd879a018c1e542d585ba1d0416a4b1b8eee2c6a664c3a7198f14dc3f14bf58b1a1ddc5fa4cc590361df2661c0ab09b9330621d848d09361c5a65fc3bd152d32f611e82029977148c292804c99730124025837e996f04ac1e74cb58cb21bba659c7a70f5e270a658ca070f5226d2657c76f195b15ec39c4cab803e16ea654c57b0b91329e13c8ca5871a0ad2651c1730b7132863b78a76993f00c42224c9d8ede171a588c02d1621326e36583c11011326612e86cb0e35325e13a8273132d325647c8068992712cc39c4c918ae615d450a4bd78ee22f5a42cc88b10b1323e13a8738991b102c2304c8b8036040c5914b4191522d044c44c89812a02f2643c01b003e1352642c7530ef5320e13a829299030efc16f4c7f8eda136263ec27314f131d63c58c7498f71e243db4c798d9a201a63bc79514a931d632e87b6968720543a88b4298e7027c1544c718f221f82637c647068131b604780dc989f1e8433a8c4e98d71604634c27d0e9d1586285856098cf143c2b04c6590561b0c3b98c5898c712cc60b4c61834e17aa62fc58318bb1eb43a74c598f3a201a2b0c561124130e62c0817f0c4216ea619c3930fc115862b08938979709d414a4ab18aea166a42ec85d00a9158649285610a5e2ac44a04b8b8bea2e2a407c43309b9203630b877a8f93203439d880e8ac331644928ab112821e4c5e58aeb18b21d8c2b0881b103a205449a8919127a1f242fa87808f9301e403b80750e3a1f243e7869908020e2c3f34be78c3e16da5e5cab112821d8c28f8bca956b0c1c17a83011232244455a890c97970b842b0893d102a30e45f34ab18ac22ac44828307177a2462558cab118b22baa558c56100f201dc5588c5d0bea147c49e8821126a24745c5c71b0c0a2e2a558c56105c22f2c4868c5f156224446198be797ce246262fc561127a208c48c8bbd1209317662c8c5b8ec61e0262cc7510a3e24f2606c07900ee17d46064c578966136a62ac6ad0fbd314e1cf87e298a31d4c2cd4ab38bea181430b892d156624d25bfc82f16fd2fc600880db17e12ec63c58bb0989f1d3422e8a67066a1402626c5b70bae1062625c2e9148d31260ad859a988f12cc53a4c458f1a1eda5e1c78f17852c261778b0895cb1e3c5724c438ea21dea620c75115d530fe0b381c6987b00c40e34c3b84fe0cea61cc78900ee01d459a8402986f0d5461ac7590f7530ce03b8075105e2ed2618c69b185f15ec2e34c2d84e60a4a615c285067130a604f82ac984f0c5c1554c1198221d3a612c75b02ce2a9a611c1670eb60a4a610c1670b3d190e32183408f9301e403b871b0f921c5a602c7911809307e32a8598983b09cc39c4c1b82ce0a4a60cc24b07ad16760b3859c982f15cc39c4c158b121922558c07700ea0b841778ab112312ad603b80751569304e6078918977f1db45df4c11801e00442c94c0f95d620744118941127a1d8c03c80770f022bac2fa8827126a303638d871d0d8619fc49685f912512ef603b807505c20bd45de4a758ee229d2605c24b0391302612586f0980f19742cd4c058d3a1f7a601c4c501b930062ba86570b352ffe1838bfd8c161e0a5fdc54b100d2fe63a1873b17ef06cc2f94bf5836617ba5f9c7a10a1e1f52531c75314c52fc6230850097df1e7441587d297db1e7441587d097d71e743e84be38b261d3a5e8c43317771ab42e34bb78f52202255dc279056d00f601e8938807f0c0c05e403d82b624c42ba8595007e00f455d8919176e24f434a882317d224b45dd875f17c62f444a04bbb8ea62eec3bd861312112fa63a98be58ec217e43bd4bb7957624643a9815b17ca2edc49685f90f022f9e1838904976f1d4c5f3878105c20bbc1828bb712212f9e3a9807700e617d4309860b121224d40f48ab305c22b444a04be58ec624825e8c7830bea182c5e84be38eca24443b0892d05c20c145dbc90900ee01cc0d681de9577056c498807700ea2edc55d890917c61d7c3b28941122220bc1878bb497c71d4c2ba807700ea01cc5f182e106220c3c3c0877f121a24442fa85f90c16204c13981e3125a24d40c68ab3056a) (ReplayFast.packedGroup 6 0x1a2c5364e078b0616e2702c14f040107160c681c49c07275c1c689ac9c032ac45124dff850e0a244644dfd80d601bc0e54dfb8aea27c21a4c34902c6320a6fcc59103ea33726fbc00d001200b26f8c5810cda37c26fac5830cf216f2224c031089137ce2c08df18c3e16e26f7c167190537a61bc8ac91522120427f8de909a90f363d087d5079a1f426f6ca5f0fa537ae24a8c8c9bd302146b94de7843e060a6f2c6bb0bd1378e34e8c7690931a8c63b44bb897621226f0c52914bd377e6d6877c9bbb24ac47588509bb718744ee4dd985fe1df26ebc61d0ef937560ad8bc49ba716ec2db8221030537464bb8dcb144d2e6e3cf8675173632ec3e84dcf832e2f825cdc68b0b061e7c3e9821f042a16f432586510846125c5cd4dcd9b5628b26e5c24b05ee0f5a6e4c39f056d371e24d843a9b8b12fc21184189b870e8c1d088509b8322dc49c8b9d144136fe45f8941144a2e744eb4dbd85fa320a6ddc5750e712e763cf8db70a52149c52f8b9c924b24940068009001621b26dcc7950f36281a6dbc79f0fa21f541bc8a5e9b6b06340e44db393e21b344f74db18686320a6d7cdaf060a0bec4b04daf92ce0bfc4c04dad9b5a0bcc17f897c9b5b258417489629b570bfc3bf4bf1868a2fc26d4c7950f2626d26d3c1f10c9d36961c6834707ad368e0ff8b309b4302841b982a89b3f02ac26f4d9d9b3a258c18489469b3b0bd417989429b37269432e89a09b331dec3af87651359365e509861312f53656347804d1b2710942de4d91847a09040ac4d8f836217ca6c6ca0f11c228826c5c1ff1a2e192a6c4cd170c91361e03384951b0b194c5c682009b071e3c3c589ba9b0333443bd4d7f8932125420c4d7d825202da6bdc78d0f1627fa5f0c57b0ece2f826bcc393073e26626b8cd711aef289432e8a129aeb314c4d38c05134935ce09280dc9ae328946b68a12870732441c14d6f918a221c6b6c5750b3135666ac8a1f0cba2832655c01d1955314e3b58c529ad7007400d82aa9ad316446b3c2810e9d359637e87050c91358e3c787891385358625f858f0e9d357e09480b29abb162c2f44d5b85520abc14081849ab319643318a0a9aaf000c002828e9aab0a0c260874e9aa71e343c789b49aa308443254d4f8816107c6994d4d8c5e17aa6a5c28f005600b416a4d49803a006c1574d47805e00b42f94d338c922e3434b4cdf8b7a2b0e0a48ac296c318645b04ccd82ce2ab260dc2ab0552087c0c24bf184ea0bdc60d4bd9871a0bac1eb4b9f88ba10625c6c649042e194a577c76f15552b0e1098182955709e41c682eb14ed240641c8d3291fb20ec5cf48f98bfe2b0a47ac7af17e123c63d08b8c91db209452948e18f162f622e7c7670b9d23763a88aaa802b22cc00a48d99146238246ac89f11b1234644d88d0917722ec46e48cd916e2352464c8bf1199231645888c89183228446248a591322302445c895111522264568888910f22a44434883912e220a438c89d10e121b6452886c91d31ddc66648e58f462bba034c89300d121864498860805300640144891803a337a019c019006501a64488068801b0034034400b801601a2004c00900d1005647a801491c3238400a48d991b20052468c8d10029237647e801491ab23e400a48cd92020052464c8f10029231646e80149183233400a488b918a0052444c8ed0029221e47480149107232400a487191aa0052436c8e500292186460801480bf017c00a405d80ba0052017c02f002900b60168014805300a400a406180c20052015c02b0029015644180548003220c0004853910e214a425c88710952126444884890bf22244364855911621c202ac86100a9214e42f80548077214c01d484b90aa00ea000c84b0001212642480009a8b17fc30289e2953f16443d68a9e954b007c5524b318f5a2cc2670c76d19c131362c58c4c950f00945434b0f80ea2c3a660c02f198130460478c109a8720845214bf1898a2fc25ccc02f17312e3641c8b8c94a71d5c5294a998f162a6259bc7ad166d342e3ac8d0a99931dac6644d1d8b063472662c75f198935063b88cc2968319fc5a04bd98eae2f625e6c81d17992d3e34d8b4e8b9f15ec2e74aab8ebe2aaa539c7a914e534fe3d187d49a7b1e743ea4cdb8bee336a65fc02f197d33361438ccc99eb1ddc69e4cd98eee33625e1c75917852bbe13f8aee98d71ddc6354c258bfa3092606c82b18192e962c68ba496d70ba45b54aa1805e2a82128c06f04a12a762c48a9c849f01bc127425380de094a099c06d02650936037824c82d7005c0b5416d802e05b20cfc025033d0676012819c834300940d044a580e21292544c79d151129763d58a5c894f01c42534a8f8e8e2a3a537c7a514dd2a563c48a9499bf084c67a4cb38622337a5bfc77516fd10ee017843a887b00bc21e443f805e10fa257c079095d028e00d80a284d701dc135426980ee09a2137c07704dd04f603a813c806700a40194a97805e2a5a059c02b016502de01580b6816b00ac05a41bd805a06f20dbc02d036d09b603b826c831700740c541bb805a06ea0dfc02d037d06e601681b894cf1eac5334427803e109a0c4c01d0311061600e8184830f00740c34183803a060a646c473191932c66598cb09a7b0a1466c4d3b80960e2269cc45b09ed34de1c587e098ff10cc29784b318fd34d633787d29a67))) (q (q (ReplayFast.packedGroup 6 0x2fbc75d829906460dfa655c007000600143618889119a1d8474b874b0dea32ac45485f90f013a5e0038005000623343a5801f003a1d443a988bb115219fc2de4af997f62be445f8e970d961b2403483b91d753a5e3a38741000e0014001880907160afc44d888b1d52228a57ccbfb05c2001c0028003119a1d7c74b8af911753a5e7588007000a000c4668bfb0e8e2cb43e887d5114a195433f866f1d2e22a4458830f1106184c7604eb1800e001400188cd1d62205428f88ba9d63001c0028003119a1d7c6abcbfb05c235260038005000623343a5877f0f061d4c2fa8cab11512fee0038005000623346a488a50eaa2fec45f875f1aae23547588ea3117620543bd4d57800e001400188cd0ebe1d5417d8ad097f735243a387411d763ad46ab801f00361d3426a87470e821b245fd4ec18eaa059c5584019803200747574eb1800e001400188cd0e96006400e85f5195622a43098eb09d7f1d545ac4ebd8256049419e4d5780d2326c1e28d56951315045444ebb8e8e1d04404880b1d731b2c3648eb78a8601a275ac3c3078e355a442c2ef11093ace28f84d49d63225c757c26703d13ab628187ba9a93228c6a4827d11363aa444a4eab8d961b240344ea9800e001400188cd0eca09c405582f5056d352613e889b04fe22746a48007000a000c46687470e820e2c1c6839f11aa22fc1ba8809101622ec36186cb0d921af43a8888900d222c42a3857b114621b42598bd68af31dbc15a45778aee15e44204ea7832e1dbc2e44ea584962f62751c74d0a3e321a746c4330af63a32750c8d104fa226274fc38d1d253a762fd8573111b10cc4464e9b8caa198c2de88a89d33125427f4e97800a000c1ba8365051d3a561768e938ee229e2748c13d0aae047c4054e8f86f61f543ec874704420a9a746c69b11193a2e33c867700993a2602480470d2929463ac8a509d0f1db426e4e7f8eda39fa742c4331a813a0e21a843710893a061bd837d00992aa63e987d106f60df45544b5b8fa61f442dc810716b539fe2198e7d8c12172a1e5c433079539ee1b6836f1976013424087d09cf30d541494e77867608541a04e6398760cfc11d8d129bcb05fc2dc4ab98eb62ae243ec59b0e6a0a4a377c7a9077e0ce2252c17f0cf219dc15382ab02060132220c5891bc9045e2b985f70ece1a8c2e38789102e1a8c3b387df090e110401387e11cee045c2fb85730cc61d5c73186ef10b221f42cc848708d61292220c6a30bee15cc40b86630eae1bbc22085989cef08b466d4e73856e08b415c4dcd896a10ac26e4277812e09dc14a4d858b6216cc2424bc98e8e1d2c6c243499b9a0d347328bc91b560d244ad4def801600340154bc99792256c4a982ff1bdd2f2617e8ccd1b56283a1a4c34913e92f0e35d85ea86930bf45e48bc3069a2ab40ad87950f720d2449b88f7116a1e5432a846f1be6370c7068a189b9b39947398dcd06860e4c6d588b71272274c5648685127222dc41b87950636370456e8de913ea256c3a18a0305fa14bc62a8a191cea37bc5074e75884a2f9a739cdcd072636ac4e988370a3e37044f287d90caa19fc50781670aea18542cd4e3b883638ea738c52f13d939be13284009cdb099438c4e6b8cfe27ea734c8370fa939964068943169625da6ebc3011285212e3518e62901b20347328dd71c3a39a4733884a9cd314bc4fa484b8f2a24dc45a884b12b5399640687951bae39943f14e6785fa256a732ce1d0f2a2bdc49b88f70f2a386449b88b5069a256c71886650f71397630e88dc849309241eb4e5984460dfa431c409084d14e64318538993b15ec3568c9c9ca31044727c4930875374629287d49573059c60045618f3e2ae433a85610fa120366e8897712ea20344b44dd19ba239446eb8e4f0636397470e8e5913e930fe0108025187e239a731c07100de1bca1d0c79507423932571c68915c539866fe8167124d397e55c89ff11622e1a72ecc051c3a370272dcc0514412ae655c85830cea007400f85bc9baf289c4f182ff1bad396649c88b70a5e37a45014ded8f3e37b272bc027004613725c3c7a1170d09460e581c7044e094255cc79f15720de447e4e5595921f52728ce511ba3395c72a8b5713a60e4c6e84e579caa289c6eb89e29cab0bfc17b89d29ca70d1460c4dd193a60d146e84e519076393e5168e1d1451136621985c70e661362726c6ab0fc1392e1a78e498cce1ee2723c197161506462bf81910b9139162058e4388e6109a720cdaf0ef938fe39e81f50c9538f670d84d49c77025426a434b8f3e0d2a71cc41b088938de23984fe9c6b0e4c5b74e338ae21ce2718c2fd17920d244234e2f8726372e1a28dca9c5b10a420c4e2b89261182710ce2109ed38a633685b69c4f187c2c0867f0b7138965108575141d196e05282b68947128c32d86ee9c470a1c2c8874e9c43049427f4e1f836a17ca70ec2ff16ad386e07b8085014503c613a80f0869719d43eb40f1869603c25e4c27506962f2270cc3a30742293a6e4c2791b91385e04e81089103181c46e4113921a0024006800b1149031e2fa85b88103044c04080c6909709d41a68bc30f7211bc1a48d0b0a13142442588809c2b002c4414e1380162332708c0a5017d383e3568a1882bf057c5324e0d8a6a2caa6f4c7a10a2a1f443ea84bd1bd20f32705c69918ed38263d087d50fa6) (ReplayFast.packedGroup 6 0xdfc61b8c878e7e135261bc79d1512326c03483c31571124600380050006233444d8765008a227c248886d1d9a22ec4118b4a8923226c7698007000a000c2958491117e14bc46c4491800e001400188cd0522011444f84911176208c3c68c368923010c020851f105a1e7464387d50e7e3aec1bf8e91101615bc1e083c3092201a2022c045116d32be3ac87b8808b32bc14c801b003a011444c835f05591ace35988589d67007c00e85f50c0e3aca6a4c613155d038e24985f2808b011445f8d49102a226c17480e29c930d6c7244ed1803e007431285be9a93226c6578045117e001c002800311761e8c1b28d49116620e4767c51f0fa9352617487550ed6206c6a44ecd803e006c762c5151c6712f426a4b7790722dda657c89b008a227444a8007000a000c46688bf073e09e43b582f51d9922b63108b8e91470e7c2a5c2791d25038e3a8876b0efd011644d82990036001c0028003003a01140718caf1176152c1c587fd075e0edc1dc880300d2228c44c83dd85560f7415648a38006001c002854510da228c2598771093222743c782790eb23b4445688c51c66361a456c2790e720ad42b8857b031a17cc456454b800600140038caf1176226c46687651d8a1d442a588131066352400a454b800600140038caf1176226c02288cd0ea23b143b2854b1d9e2022769cc471145152e3a280e3003e006c2a584d4995f226c6578ec5116d32be02280e3000620bc3ce8007000a2334657873f10120edc1dc854100d132be44d80e3008a001400180071d9222943aa876504e620bc3ce8299195e1d3c4048571075e0edc1dc889d00d21514451886d0f36324a657c007000a000c3b98caf1d6b2f1c44440e3808a226c0028003000e038c4528eb51da30ba445b4ecf995e1e0275aceb50f920e2c0028003000e038c45288cd112a1d941398ecd94f2228a75dc73f0e8a201a75ac0050006001c07188a5102620bc41988bb119a00543ac87651d8a35265c8877c81c70a6400d801d05560ab475a83dd0f91011644d8007000a000c02283b901c623346a48899106a150c4058773195e3b14764888911761d445e34eb58532006c00e82ab07e60ab25c8c5f5003e007430585ff17213ace5c788ac995f001c00280030e7a1dcc65788889d53151c27b4d49913601140718007000a000c466875505d21d941dc88350a86202c39e877311121e04657c01f003a17d42fc85bb11512ae62a1880a9163183c55c40e38f4e010400187a901c61fe402283b9027202d40964593877220d4405404591363b34365823d0daa1b646a48593008a001c00180051112005444d88cd1d8a17fc3928bc6808b22c40038003000a2224021801f0036011475a8caf0e923aa475986929d533aa40038003000a222475d88bb0a3e1f42765c8210ea21df2750c821148d32be0038003000a22244588ecb1d521dbc021801f008a00742de88cd0d263b2445287551959164e44d8ecd0d9608f41db86d9000e1b54022806708c222c40028d490b263a847658ea9195d3b2e14c8007000a000c3c5879911763b2c4384caf9152001c00180051112226c65788b69d4322a40038003000a22243b78015053212c4750874e9d631dbc1798b569d43001c00280030ffe3a844664d49800e000c00286d911121b5445886cb0086007c022801d0e861e7434985bd115235247584ecd80d21b2436b86d31162001c00180051112005446688a3169e2282761c76f032e3b0c15a4ecb875e0d9419c4ec98532006c00e8ec786ea0ab2762c29905c20ba47604ec385320b841728ec19ad6226275dc57b0f1622dc3b787510e713aa60038005000609e475483af10e13ad63b788b10af6001c0028003105e1fd445d88cd1d521d443c587389d631dbc2bd8007000a000c3c3879d0f5222ec44e875714953aa614c8007000a000c13c827310e22264751c35f06713526003800500061e9c6a44ea189620a64020801f0036001c0028003114612cc43684d50a2a140445d80dd1a860ce4174835f1131352643684b311b132be3a98cae85333a8c14c4b99905e2e6215fc82d18b10a66003800500060a6400a88cd1176208415f887104fe0a14452889b0eca0ba46a44af78a6a2bda74dc1ab1d2f096c1224d578e8e1d041d78835195714f440542bf8f1e0afc00380050006233414c801510421d443a687b70a06321a5fdc83b0fa92be60d483b105a90afe003800500060a6400a874b003e007474d4299853220f444f8af9057e204c74b8007000a000c3bf88cc95f3001c0028003119a0bec1778ea094ef07f432542bf8532001c0028003119a1d7c41888be8533001c0028003119a1d1c3a08bfb053229dc3af8765117e234415f880894ef0a6457c889f17f60b8474b8007000a000c46687470e821d2c65588bf100e20240958a771152355c75488230bea17e430988bb115a225c54485eb035601a2754c007000a000c3c088cc94ef2fec14c87410e8e32ac45f8809057e226c1c582e1000e001400182710e96007c00e85bb0c4a187c4418a77111132ae57c889f000e001400188cd103a355a14ccaf9113e2fec1708007000a000c4668299117e1d7c40e8d4898671e54619429997f60b8474b8007000a000c466874b003e007436188890ec232ac2de88a90bf21df457c889f17f6001c0028003119a010c02088231176)) (q (ReplayFast.packedGroup 6 0x37b43e18ae3110e1d4c24388c90f3a2cb42a887c910161dcc36f40e586ea20e407286870f87147c3ec40e580062254185831101ca20e41ba805d00be21843e187d90faa2c8c33f87470f3a1e8c0c283d3055a1f3e07e84008f87000c4308cba87f31e8c1e940e580062254466831110c223c441c837500ba0f9413283f901ca1e8c4728b2d01f6037a072c00300ba218407288a1164619fc37d81850f86028408447c38f861f3c08288c914e20ab2450c00310c222ca44ac00310c220e41ba805d005a00ac02f889504ce099445088b399761f62450c003164619fc0c28d5b054e04143a387d4912b000c41c837512020ff42028895161e2c8c3a380fd055122565f787d30e8e1cec16d83d290870ba45b14487802a1654305868d198a000c46287910d3a206c54d838b0ebe00b401582e105aa23441cf839705d221c446a88a504fe0d943d184868f9f05843e7827f04fa21c4468839f0a4a000c3af88c510c22c8c00a869d103631c23e7c0030f9e120c430852515c62c8c0268887002a08843a9860b054e0b8466241618006218433e8161197622ca0b0c0030cea221c46687530cde0054016802f112a058442188d51142290c523875d1112162436685f29167233433a866f002a210c46a88a102c2221c464875f148522a62c487770be52286183888a913f16243b985f2912b000c4308de090872184022c0030089121e001805f118a344c4218c708287050c0cf4299905a2faa0b2c5890d7617b20b0c8131036208441388c9117623543ce8b2c80d3137424384da808b20ec5ce404182ca0584532401b8006218440d8821104e232445d88d50f3a395200cc30f075233d2003c3b5000b0c3c16a40038006227c45b8895008a20740208775117d000e0028003000e006c76488a51116233418080070006001400c88a900363b244528ee711421d8c3088aae80870b843c04041912a006c75588b31026207445f879d151201a47618eb91011006e44a8007000a000c45d801b113e208c45b401b8006001400388bb112a006c45f8815116d006e0228003000a001c77380191152006c45288cd0ec60104170830f1a92220a020c045076a1dd444a88130532010c020800305b23adc1c383ff023a02ca773c007000a000c46c4d6b8eea0efc4188bb691331eb42c486d114ed22560228d6b112a00644548007000a000c7758899061a3b9a77ac6cd10113bce41588089de304840594eef8a5e3012776c6f90add3bae00c88a90eb6225400380050006233457588d89dd3188c58d4ee7919a220c3098782960f2c1c2e44ee58eb62fc2771c11700293b5e0dc82411dad3b7e2598ede80d301a40224edf8a5e136a76ec4ab0e253b462fa87829d6f011414c83bf0f522edc16b880b04823ada760c3bf176d2ba63c98ae89ad7001c0018005119a001c00180051ad63b0446c4ec38f3a20ac4054ec1803222a40028003000e22943ad8aeb112b0b840038005000623346b588a50602225275ac4331d0d35ae14c8d6a9d670ed466c4b01835a336411381de915b13dc248c49d0c9108b608781110fc5089e11a826c803f0d343dc401d90221bf44054019803e001c0028003003a08b44668227117620844598b01000e001400188cd045a089c45d88211166208c46a80191106124475987511d69089e003800500062334116801f003a3aac45982270cfe220c2de8df31d6612444448761115a3b0446a48ad8e7a3aac4598813008a207445f8a89115a01a61e283c700d13b0600d8aaf11493aae40980450532001c0028003104e206c46a88bf0eea1e745bf83b51d6e150c404824101660b7a116c22d116d2e4611f81b8968310ec2f94b07831a0b7a116c007000a000c116888309223acc3c148ad8e861cf40228299000a20244058eab0d9604a40dc82de913b2da4452489b9066227200dc0450532006c00e830b0555124614c82e105fe3b02116c007000a000c2488889045a1d8445287551136235400c801517221dea00cc045061e189400c489d876a202244dc0050006001c11688a50eaa12444448761112f0bec3bf489385f6291c00a422d808a0a6400d801d061a0aaa113c67f1da105161168226828305140a08292844f089c1eb4491803e007445640458532224c00d8007000a000c00e889b008a227c24888991dba23343b28ee311663b9445482ad113a225c7688b41160e22ea44ec0070006001477288a9119a3b74759889d0f052c0630f8b8e913b001c0028003119a124444c8ee511523b8c4598b01008a227c44d801d104622ec76f867f113a37cc13c8ec29dcb226c0018005000e23343a987651dba228430887809dc7001c0028003119a011444f88271dba2e443c14b01800e001400188cd09222264022889f11360e344388edf16013b862958b529dbf0a6400d801d06d60ab275bc5411d6d3b0e76188889dbb124444c829905c235aa1a9c27305c62d72105c3530526082c1eb4edb8c4617aa76cc1fd06813b5e11c864a8cb709cc171865a9dab090c1e84ed383fa0f041a04ecd86aa20641eb416384060cfa0afc16302bd30de34e8c7096032c2445d4491892222522cbc5970ef912460018007000a011444d88cd0922140c61b8ecc8a731f8c58085389d9b1d945a54c378522227c0218041003e006c00380050006204c413881d104622cc45f88bb1a7a) (ReplayFast.packedGroup 6 0x3cce1a38ea4949310ec524401f8eb2007a798c311054d3cbe3a887b69a9f1dcc3d4874e99c30a1462f4c018eca0bcc3be4bbd82a206da569c18d15a52e2e0a4818496b307fc3254aeb834a0b5a55dc08909f52a4e1c68aba84530f641ed8229049d25063ce882f165924f605589388e6b1cd42cd493984e60ae249ac3070f0524b61da8ba29253182c3a98c0092430254060491d8ae6172248cc14703092426182890892231dac2b985fd152524263a98b58920b07a40f38147031101e633787d080ef196460440738846353a02dc43319c101663718cdc80af003c06e403d80b200f449e8939124224743a8876300b6015c48c405b807a24f449089390ea2241402c830715d5016601e893d102624e44828921123a1d4440a88230ec620844a08919126a2ef43c0807900ee2e2a02bc07700e6016402b805b0ef62bfc2fa86050c221874170892d125224245d481e9122205fc17481129e571e243f14c838f5a30ea633c2ef0575316e3ba83b51015303e176827312192c5e1878cd8956b131406d87af09f52aa60bc82ac94f3186c0188303162d24c63c783470f71245634e8c32807b00f449c8813106e3caa486c39714f101d622e84f6807b24e455a8075007a248203ac939155225043af8f2f00f201d4633856f0a5619fc33a89351262206c602403d80f201d4633856f1552016c02b85490f421f5449c89290ea6243449c892900f201d4633856f1552016c02b85490f421f544a0875f1e5e1d4c1a18781181e182c48c893506ca19bc48a803d19052ace3058cc49553319c3ce87d5124224e45598aa9156b2ad44824aa992522aa43a98c5a95673cbc490805700b2016c49c87630cfe24d4482891d156a2acc609891906ea2abc0894c13904e1e0a522c62114892436486837518253cbe7978c6705313cbe633807900ea15bc02b805b0fa21e842a44f2b9076246449a8f2b12093cb62aa84fa9e570c1c3c1861712393ca641687d49e4f0b7c0eb82d89e4b036c19f4f238e961cf418782d887071d5c1c14f2181b613fa78fc24b1df53c7620784269a93103c6a44f1b8ec23c6630287808117023404545f18e7a17c278bc7770e9d3c5633b84210c92126c20c4ae187520c2c0238f1301ee03f452d833707f61eb41188ae1054d3c4e18582a89e23099c38a4e098c423822787c37910c13bd63b987a51de9390e3c28e4297230b6c5c882d89e1b1d9c6384f0b8f5a07fc3284f0385560a9c0818f029e1309fc1538f0786ce0da40264f058502161c15582a70b7216ec08184811e07088c026485b8b2218d4110885b16613c06145828d11a13bfe1e081fd0daa204439e864a9c9b08a47264efd8e761d0419d8341020e08540264efb904a1bc277cc5870b7912ee2418107009912e625c84ba9def13dc27c87af023603d406e4eeb9dce1e8c2928b8715460db43e94ee78f461f543e8836f15453b263cf886106fa1f5275cc7d50fb21d143a38eb789aa16d41564eab8c463a660d585ea9d1f20bc3ce86d9076e2022746c9110016002400688d09d1720e4133871c9d0339ec4ea881d146139ee40a882313ad32964ea89c1194a26aa72ac2830b121d041408bab04fa09fc5e48477081610442f485f3036e30e4704c6230d2d37de25e8e99175937be0468d5e91172414005800d0012222a60bc2730ee21d6c60b4c0d84e60b8c15a4bb98e9a1cfc16b82db024e02ca554cc0d1771000e0018aa89bdb000c73d4de980063a026f0c0031bdd2b8e0018ae29b6f000c7454da3800637b25cec0031739129600184a496b7000c5ad43cd80060f326cac0031c11362e0018df69b13000c6f44d5b800636525cdc0031735352e0018d8a9a8f000c6d1405f8006017a68bc0031b110176001805c8057000c0154cbb8006352a030c00300c100b6001802c805f000c0174bab8006351a587c003161d1a3e001868e970f000c65d4b3180062cc2591c003170d2b760018d169593000c5d54aa380062c8a536c00315b923f600188fc94d7000c56448f1800623c2534c00314d9297e0018aa2809b000c02648bf800629a2430c00314bd0a6e0018a6a8037233400187470a3e0a6c3ea8813003600b401787410e9621842f7888917d2221a14dc74d0a3e22fc00d829a90c31d1c28f88610faa006c45f874d0537352426a810305353526240842699eb109c26a4861919a17d440988608037006c4664abd8c023a3200dc51f117e1a2433f8015157a204c00d4beb8f26349214dc29b014522fe28f87470fa2204c45f8015119a2af60b0886094e311cc22f4a65843609b20b0c0030e821d2c016802f0bea17fc0b0490181f20372472c42509a922fe3a388b78a3e225641b87d090c31e0c430877b0ea21d5445d88a501ca09f446a82ef11a121863b188d88f871864305888302fe221a072c83b01c9121e109820082c317bc44440e5800603941ba805f112a0584188826b043a1f0a0b0c003112a03941ba805f10c2121c45b87470fa6058410e848304d60134348810502fe0aba45bc00310c20a9c10c8cba890f000c44a80e506ea017c43087d91b6e1f5474787470f3a09ac15388c902fe23344438753090d2256001837500ba00b4015805f112a147c3ea87470e762af41fcc79d07f122ce1ba83e7020203f43ea88a18e8e0aa244ac3750802233409d800301ca0dd402f806110c2)))) (q (q (ReplayFast.packedGroup 6 0x27bc26084bf11b2069c4b5861d13b1405680a85f5098212fc46c901713de2fd43a481b30e7e371c2f550178c0a276280ad00f0f05404e3a2873f0e921b5c40884990be5403e8078c8f1339403e17084c1097e23643a6873f201e261417f82fb12d6271c0d283a905ad403e17084c1097e23645dc82e1028e069459f896b060a271a647c2f5129d2d263a28815103620744fb89f314da271a568c73f09621d2425585530e0e1be421d8ebb0bd22b444e189b1137226cc80789b495a32b444c489cb12a62d245094ad19b721d4c64890130ebe2b446478944a0271d4c4ca8a1d04ea40463b0873895a31d4c3af8ad1191e2612568cad1139227144e6900f8a5e2efa568c75f060e2b42806c39315d1063e175827b031e2d52805c2e10ef940263ab87591311401e35f86c100114016802858f0b22220a802c7ab1fde194411e86bf1c293c3e787896f0c0e2822787c5f90c2625c201ec03d1e1d216e01e885a897700f425d4efd807a3bf2781c03d1e053c2601e8f089dd700f47754ee7807a3b9a782c03d1e092e6601e8b98808b00f40224003807a000a6f6c03d1bd937a601e8de89bc300f46f04ae3807a2b8a72fc03d1cbd36de01e8db69b4700f46d14b9d807a2e72252c03d09492d6e01e8b5a879b00f41e64d95807a36526c4c03d1b11356e01e8d5a973700f45cd4d4b807a352a6a3c03d1a8d345e01e8d16801700f40054009807a0022006c03d00191a3e01e868e997f00f465f4b87807a2e1a598c03d16612c8e01e8b2295bb00f456e4c8b807a322a564c03d15912a8e01e8aa294db00f453648fd807a23f2535c03d14d523c601e88f094d300f45344aa5807a2a92550c03d1541297e01e8a5e806700f40194a97807a2a5a026c03d009922fe01e88be90c300f4430429b807a0a6a597c761165d400e01e8d8b00120034005802f0bd940062b985f90b313ffe01e85170a2601327fec8270eaa0bec5234ffb8f3a1e845034c078aea301a7fcc21f03113fde2c6858b11993fd62c2858711993fce11082ac9c2700f40068e129fe3126424e8bf89fdf1eac3244c95807a15142a38c949fdb20247f5cf1505bd3fa601e8b870d253f9e3a48fe58902120c26a4fe3807a05fc6f285bb09023c0a586c71f0e422c327f0c7591cc92d8e17788250ea22d8a783c03d1e0d3f7e1118221055d3bb637b8eec9c2b00f40068e149eb700f43bb82db0bde3d6c2f54fdd8cb224c252bc76114ad3f6e410882313a13f663d483c1067208f44084d1b8256346a610c75b18413f5e12081b69fab00f428e852100993f4e28984fe9fa33f3c26284c311761e244644fcf9f9a28c43c68a069f9b1e243c98a049f9728a43c48a2a9f93056c6284fc78ca2192411e82009f8b00f40058009001a21c27e1c6490c9e16447e0c23b04013b2601e8ec90fa13efe4e7881d14413ef67408a2c9f7700f44098815173a264a73ec1971cf93ee6249841108bd3ede009845904053ed601e8455009a144406684fa9f670a3414588a49f63018c0338faf88763eb600880b29f571b644084f6d82423db207ec0fd02793e9e0958fa69f53187c2f54fa782462b627d2c0f50add3e8e069833e9f430bd44be486b907a3c4242ac85510d51d963b28a849f3f15047cec6c9100d3e6e12c87189f330ee41db81129f2f09942024f958a5e1f9a7c9c12b0add3e4601e87150e2609942568b8714d61f627c7c50318f50af61cf827905792d4e3c48b529f1b090c16b4f8b825204ac16c4f89807a156c09d8add0e313e1e1c989809f0b06a45d14f838a0631d27c0c1b50bd53dfe1cf87e69d2f051c74b818a9efb087c19c4f7b88661ab458f4f79807a117422a80d301b6013442d805e966b1e2459a49118d5a24427bbc52b18093dd63c487de9ee710cc58f4f7192fe09e44be4f6f88ea11827b6c08901b93dae01e80091bc13da60d482d69ecf040c1c44f65878a3d827b1c6d3100d3d8636a88089ebf090c36f4f5d807a002c006800911753d6e0938a969e2b09046c5c03d1b153afe3a88f14901b07044064c558ece315263ec58f1d7d2436176890c870718c41c14bbb85ce31f236ec767177517c601e80f7009917b62f885ec8db71b6c03386dc869307041a44f1590421dfa77dc6631df5010600b80409d07009c7414c558f2231526bac7951ae93afe2258f14921b1da4486487d8eb621f226cc76d09b1377617f8ebe80e7103c03948ab9156377266ac79519a93cce4128f3296ab1dac5aa4c7d8ee231f2724c7591c91210e3aa88429ceb1a0473a4e4b8f1e392a6c3c49d1b0d367e3b88d9e977715ec5dd4c758eae31d2786c6ad1e193aae3638eaa9da71eb47694ae98ed22ba27acc7691dbd363e2c68d8e98a71e546294c9b8f52326a785c5911e1534ae3d58d2a913f1b3444f4af9861e2be2377c2850ddd37162c28dc49c0b08e47024d498b563522243c149090d3d5e01e800b001200344444f558cc63d4e41289309ea300f40058009001a2352778c0891de13d3e01e8009001a002c5d54f4d92ee06b450c4b11807a2c426c5c00b1b153d2e0c185bc9a7f0d9469f4f4984f20ae27a3c30b076a0b5a7a2c39f16153d0e0c68b0a9e831d641aa8c2d85c630b279fc28b0e9d3cf60cb857b1cfd3cee3aa81129b571d546d54f398eea0a141df82d69e6f003c0514f358022037200fc78f003d) (q (ReplayFast.packedGroup 6 0x3ca26d8c30d04fa3c0a691ccad12960bbc4a34cad860e0bd44cc4c8f92ae0c1c4e74bfb8f321e5c4da4b0595922c143e987d117bb149c6f44bc5842a08125dcc171054d2d263ea87d1160b1a146f44a858bd6371c2f744cd82f216f2265c4cd13f2132c4fb8a8511ba2c144f9901713de1d2480c873f0bea17ac36284bf087617ba582c4cd13f2132c4fb875120463314542c2e1191e267454284c117712a16647899d098212fc5a488d8899b132c4fb84c1097e23645428b0509992d260d28cad12d52c164108bc4899b2a145a484cd13e6323c4ce83b51609133654284c1097e133446c4b49950a130425f88d916922f164f984cd90661d1439f84cd0d961b2400583b915712d2654284cb13ee1d4426084bf11b22d241db83b9001620d426686d7148e27ba5a4d023099627dc5828cd11d952c1654284cb13ee403c4d984c1097e23643a2873f160a007c4c288351642357c4054b058cb227c43a2873f106a13344058f65093a40c2542c4cb13ee1d444e3882317322a1441889f3148e132c4fb89c7150a20c44f9902316c6267426084bf11b227bc0d98a85106227cc26589f7138e208c80789b3068e1d4425e89eb0f361d143a487b919fe19544f88db30c92393c4544a85938e132c4fb8823201e26cc1a38751097a27ac3cd8d23099627dc80789b3097a27ac3cd84c1097e23644e38b4913e21d1439f8bc513e62a14405880704861b24582800a950b208c3a885410a86002c3658809046a0f1438a899d19a217d45424bc5938e208c1a3875119fd2c1641183c7133a0bbc5824b498e8a1cfc3188b490daa1af43698db3001627cc2ff854310160f1c5b1899c96931d143a48ebb0c9615042a187cb83f6002a265c4cb10262d244fc87cb173a271c41389f315a319bc559c51f05311f2e2658b4913f2204c81984bd13d6403c4d9879b098212fc46c87450e7e12c43a489f10f9627cc5368ac9138e147c54482990cfe1a1455189ed1bd203fc2ba898504ea2b442b78bf10a8625ac0058eab202227ba3e5c4cb169227e44099033098212fc46c874d0e8a1cfc3a48827138e147c14c87d50caa0de45358ae308fa27b42ba860b099a1f2c405849d0a86002c6248d908f970f84402856e899b1d1439f8ebb101204ac2a083b70015132e3a687450f962f144e384cb06ea0ab42668bfa8997261426585978602253a265d00f130a2f144e387cb0b2e27cc26589ed2066130425f88d90e9a1cfc3a48ab313f220bc5ce89f1148e27bc7478bdd02b2069c458896a97bb1d141028377042e1f4a559cab313e52f1626589ed0b2e27cc3058ab197321e0a3e5d00f1366056c3e5898515622f144e34ab18a3e1f2c26589ed0b2e27cc3059033201e26cc3a28ab117ba1f54417903e97bb26140ad8db095631f2c4c284c1097e23640a3815b099627b42cb89f30c1640cc3a687450e7e0bfc174896b133a2e8c5fd83e30fa22e7432a8ab113e11f2e26084bf11b205d40b88b8712d61f2c4e3894113f22f74656c309129d2f7626589ed0b2e27cc305903319891f2e26084bf11b205c44b584cb13da165c4f9860b16f1165e3a28bdd0d0a2a8c2948597130a37a47344597899627b45ee866f0d0e1d1453689c7206612f44f5900f13661e6c26084bf11b232b480c86130b2e1f2c4b54cad93660bec6568dd50b2f26cc3a684b10e9205641028d91047638744fc875f0b2d38763a2873f1de52f7628f8bdc995b1df43b08cd1036627ba5eec74511292e66183894e8b2f09d417d8bc50b2e1ce23e5c15b02e22f144c244cba01e26cc26084bf11b2132c0bc898502e625ac17f815b20661d140bb8b870e921cfc3a687cb1b621f5a3e5c179130a05cc4b582ff028e19fc2d889f3148e27bc2f585ef0f961d7c66889f915420f1c47482d702522e6418c47cb92d638744f944cba06612f44f5900f13661e6c258902d130a09d43e584cb0cea27c45ee89ef0ec232b25eec7cb099619fc4f9868b205a40cc80784c1097e23643a6873f0e922f740ac81a7036625ac6d68cd116ad2f760a78bdd0409132e3a287490fae132c2de4bdd80ce36445a047cba01e26cc81689852066130425f88d90e9a1d1439f87492042011c0838379138e0bec81a89f3204640e433a87cb17ba3ff44f78e5302b2081411d903d207f33144fc503d8e8a1cfc81dc6d91011394e17d81a71ca625aa5eec9b307160e4c1c689f9133a20244058d91093a08145ee86dea0731d14819902d130a4084083903513e6408c1bc89c705f6331481c50358cfe2252810d02d130a40cc3a2874915c640842de85b906ee132c4e387d1106e17d481a9039853227e281bc1b3034a18b281ac9f305f63312819c4c1097e23643a9875513da26140bc902da05a0dec1be9020a05b1d343a282ad205a133457187d6a01f130425f88d92066403c3a887530eaa27dc4f6898506d605e48168ae3205140ce409903313e6209c41089c713ee147c69f5033969227e440984c1097e23643a2873f2066407c4fb50339026326c41189c7075e2edc40586c92063150c005502f85b60f42816c74d01420ab2815c36306c20132814c7450e9216f421284cb0fae409e1b7902586da0132811c61713b140863a4804d1b272b8c6c9501fa0362b2480ec36d170d406e4158ee6a02b0c5c1534eeb906e3baa807d00f202a33443bf5019a02e) (ReplayFast.packedGroup 6 0x29f62628a7c9ba305fc18882ae91fb20ec6e888fc9e3301dc1808f18a133065435885c8a0df002c83750978cc6314284ac25b21270ec4201509184ce188c0f3508f8ea62f1a846c4bd1bee323427f5059945e0ba43aa90590eff01dc3bf50818a2a12f46ca87d10cea2b8c07c81031bee13fc64684d4a0b3204c413882113ae2c8c51850578e321c4c11882110c4a09a273dce7b13a6206451747eb8d9a1faa826c74f05020a0c0174cd18b02069c8404bef8b0217a42f98621036d25ae6d6878291db05ec15747eb8f4a20423f4c5f30bda160431747638b0218842f5407780ee33423b0c23f036d1d7e3ce882b160901de3b1875d00ee1d7c476904d130a25ac3f487610d86415c44d89c70fd62fbc418880897df1b0c1df83c5078e26cc82884990bd2187c77289ec8fd71d8c03b898511da25ac826858113da059c309858913e2415c3af87610d861d743f487eb05fe1cac38f859b0eba195432e89f710562fbc404834307160f141e383d720a2091c2478718a0af1d74826875f0ec21b0c3f4903d9062201a6d9c289050e006a3b0c7610ec623b44b589f30eba1d7c82687e90fd601dc4c28729157236cc2a09051036a0f14404882d106a27dc4e38a510caa19644f88589113e19246e5c411087536ce3ae88071022405c41a838b1366372c4e34ab9878e150c40847618ec623b44b589f30c321fa4826875f0ec21d7434c86d70db236cc82883c71572202c416883513ee41544e34ab98ebe1d8c82686d90dae150c82847fd824a0a141a08d1b042a080a3f5c8130fd61b5c36c9051078e2ae23f5c8131012201c1e283c70a8241423f4d04d0ebe1d8c3ae87430e8e1fac3fe87e90ff215042a190511a2217cc3fdcfb105bd1fae3b1875f0f4a27c43d489b30f3a27dc03b8985209a1fac36189f30cb2208400f47eb8fd61d7c3e488130ebe1d8c41889f30ec601dc4c2875f0f5226cc3ce89f7069a1e9482c89f08fd71d8c03b89850ebe1ea44d9879d13ee0d343d289f10e8623b4826875d0e3e1ca41e283b5078e1fec3f589c720a240f484685e9091a417482b508d869a1c7c39488e119fe27b430f89f2a1170a1c02e50398faa0de45714ef38f3a1b2c77948ed8ec21d8c47689ee96ff00cc0ef48ed8eba1d7c81c8763035a23b43a58edb13e6276430b8b7f129e0c043c148ed8ec61d743af903916fe06b449689c705f623b42c089ed13b218443c142bf8a820afa476c75d0ebe40e43b184cb211227dc0d68edb13e62dfc3b0871f0e520d544768b1b19fe36ca476c62111da27b2844c79d0e9d40e603b876313092dfe4098b7f078a0ed41e389c720a2208c36b854120712dfe40981ad16fe27cc3618edb0e8620225bfc813035a208441389f7138e1e745bf80071012150c8114edb8d863b6a843c45d1fdd421632c801e8ebf1d7c3b189f8a0e341b483850839e2a17ba522c5811489420631085eea0ff0c3c794507d87520cea83dc1ad061e188c83d4e39806238e283dcf5b162d41e64108a2aa0ef08d438c40778ebe1d8c03b89f8a0eb0c245af50738cae335a838c12b093a090c837c009001a2322836c49d0256090c005506b84c20812834c3b3162209f418583b11ed60b6a833c6d10d9e3daa832c6c50d8e3daa831c9d7104e28aa830cbc112bd417638d8713043a09a282dc85f00752ac641887c880ef2ac41e387630eba01dc4fb85430f3a20b4405407795620f1c3b1876113de3f7413e875d00ee271c56b830b0252047416b905b06e2417482fc6c310661f2282ec6b5106a100a82dc3ff07f620cc35a8219054d01de3b18ab1078e1d844f78fdd12d601dc2a1905a80ef208c3b1876113de1a643618db313e6186403b505b8ec62ac41e3875d0f92204480b87a513e21d8c4d9834720b620c44f9505b9046416638f872919fd415e67f89f29fbb09f41868cd895631d843b1875d15622c847ee838b077e0f144a789ef138e26cc828904f060e1b5c2a0896b207a0afc4fb834707ae1b5c1838247049627cc41884ab1da21c6a82ac6591e3d414e07f813ca0a30034004800b11b1413e13e830d1e513f76558827d0ec21d8c3ae82df1fba204c68889eea08b208c50d4d11836a362c36b8d109fbb09f43ae8ab105be2c843b1871f209a06d46c586d70a82405c3e49045136620b441889f1138e27dc7ee89f2a09b1d843b189eea0971b2478a50498c321e0a823c1e703ca086413650458f4a1b4c408504384fa0c347b44ab19562410c1e29044a0871d8c55880b300221d844f790230eba411c16385410aaa10ec8218808a08f09f481990458a823daa81ac21904d52ac63b1876113de408c8228ab1138e0ed481a504593b217d413e86110c3a27b44b58581061a3f8a558c75d0ec61d844f79023207a2ac2821c7430be54106246843aa07f09a4660503d9026208c81ccc5913ed40d641a87c8a06706d4818c3c505ad408e36b86d91ed540860c08f030b7940661a3831ea02f0efc3d488109f6b14fc7da501182a2052c0f1500f85060a0446446b5846609aa359c6b50d653ca60d6877705b53b2e38787050449394e1b983710099215625e820b975a13dc06981c388aa01320a2c355028a0f5c3ac82930416070c0cf885502d9171640c8789072e1dac2e287e09c9f1d143a48653171a381270ec4c3098a222268ac7ad06da34526e3c51f0f3a))) (q (q (ReplayFast.packedGroup 6 0x450473d80670876458e2f9877b2201458651186ad14352986031873b0e8629840088409016617cc563862a94c3018c83584bd00be33d4068804b11f229828aec53d22b9457e7ae88c5110e19743ab8d6ca2bb1e9c8adc4bd22b3391427b4d6f8a7635ba8abc00900292f4e5e988cca2ab20544664d6f801a00247098bd3918a221c5e98014947f2314443865d1add28de51b89a905c6274a51bca37147d454e3be8bcf1351454613e8b7ca29f151427b914d89861314030514b8a7600328a4c8390e31451e48087d6a28b45143ca8791137545164e187991449450e5098a2514562f4c517514180ee45045175079a0f228bc40b8a26a0d7021483551418ed227d26c1cd8313821e64511513f8986131402f513d9ab21ee289dc7a10f4e35c208bc117144d44e6880912780ee3902891c4790e31298639d874701ba3db40428ac7030a0ab247cc04900960e12169c2d3224a002c47c87af2246449c53051238b0e16cc89150c78fc6431a89bc175044944ae898911ca15b01dc73d90ad14221d4c88c50ad80ee42b2530c8f905a6449400583c10f5e423419387d7097a323427b852b07760eac11a824300260e2c213847914c244362aa871894c339ec885912b14c142b63a89118990b1f8c51748f985a64494005823b04862c4425e8c850b0e16cc66e90b7191a423427b90ad01f203d43eb8b11001608ec2c381590e82090c009843b1b1e0a1c1408cdd046a14f416e910d102610141708553221244d447c9079902a41e289ad107144d4436898910d0bea44d247cca3111f2286a89ad0fb143226fc5178a2113521ab452a5131a26244ce3a88759132144c65168755132544be4f38a23143627dc5a78a28a24b04ac0918bad09f21eac6464c85990a16443d59112a16f1d0c85b4c85a25e0b4c646912500c6004c0078427009211e406e908d09f214ac3c3823504860e2c2fa86270e32204c88080770fc601dc6428a12a25f0b4c12180630026003c213804901ba423439d843b1b1d446e6ac911b142144b634e8a54a2571f8c894c0770ed626a2892c7a7224a449e2c89112a24b1e9c0318013001e423406e8049084d448e145823f224307e40ac511f87820f0c005511da2161f8c6b8511b9446195c51451199a461df2530ca2f00ee284c4eb8a2b14c226b288bc077222e284a6b8cd711461442e857910aa22f25ec48489d6a22b358c3ca89c0a227090c11d864aa22320344c8510f92f628bc4ca82ff12f628745978a2ea21b358c885d0dd1461442641e8718a203436c51750ada15a43f6095812309f313e43a284fca15b002c58890ad047642de3a38158a15b003c0058b1101ba08ec27f874d02b141ae07b80dc85a70b4c85b90ad0b6614ec25e906b0f5634e2835c4bd00ca019c1e9858721f20f3c00790fd20d543fe880898ea0d700cc83550fd80ce01941e784ab107a15bc77b83e9092e1c62835c2870c5a40dc187815920d6077a87dc0770ef543e6143806700ca003c695877703661d3c0ac8ff1040a011c06e84f90926125c5fb50ad80ca0b4c25e8013001e109c024847301ba42b285bc4bd05a6019c032800f0f4e151452e84f71bee1134249849701ba011c07c80f5040a1f5c85b4b3984ea2ce22cec65d0b3942de3d384bd0026109c2c385b321f243ec2fa862d21fa1d041438807102643fc85b90f1220f2864882c9e52207288455e89f4a203262c4c2898d157a260a87fca2721e228a287ec74f02b21dd43f881d703aa10141e450fb8ee617cc0a8874ea1f3161c312861f21ee1d04143880710660f2287bc74f02b21dd40de50f58d364152879c6590de143a603b90e913e943c63a88d80a1df1e8453587d6a1db394c875c30b054d23e647c8a28a1d301dc3b68a18a1cf1f5c1f187d0a19f1e9c2a284fca15b14ec27c464f8f4e433a169c0670f5e0a2c3278df7097a0ccc85685870b66189430f82d2a1cb289451883831425438e21986dca18f40246b84ccfa18e333c4fc50e18ef6437e3a88753142143763c4879114453ef65108a0f145a301e3ab8c069cf739ec7de50db944243667868a189c1f383c51050d794161ab450450d59b5e1e0a869c9e7177e27da868c7511b312f865f08a18a19f151485850cd80ee3212865ca210706283a864ca170866278a667c767199d32466488a0b0af62822169c159037a0b4c3a750af8f121e2c512464fa15e0a2c3d78065215a161c2d98df7097a1094199832701a61d3c0ac804d0bba40dc327822504c218b2863c76d199d42b600990ad218d3776508899312f201dc6ee50c78f5e12f486150c5944624a450850c38a7613da860c5dd0e9d42fe5148a2d14462f4c50850bda17a1dc43b789eea17b26743b689a2a1770c9c3eb50af85161ebc85785870b6637dc25e842506660c9c0698d4f0c5a056402681d5044942e651490b7945a27dc4f38a1b169e288a85ac9f5086630c2859c07713521dc44fa4a4394862642589c773162542be2a287af215e42c625e84f6a15f004c856c44d084d290e03b897d131e262451b8a42a1570dbc02650a985c20ba416d8e8ca14f034c081833ea14b2a1c15a50a3902a1f8a771cee3110d428602684551a2d3e8e7838fa2a13f049c09083408c9f08fc1e842bd8ed60af2326c64f0e86193284ec04900960e1a6a5c7ad1a95426e03b85f9123901d63d584c300e9) (ReplayFast.packedGroup 6 0x1af48b84e438fa243bc7214d398f56131469c8008a323048c02e84c509f5390e3fb83ce923b247416e91250f56456c8c8801100121274721519185a60b7489284bd0f56391427f80dd0092011c78e8fc69f870b743d5853d22b5390e7218fc3084d247616e87ab0486390c48e5185937e28bc71a89d2a1fb1d543a98988822f283c5178a2d022e2862842c9a105ea254a7e1c04b1f8524761218da71f850b7616e87af123a1f5c193908c923b0b4c48e85b305ba42143d790fd0b4e0e2c21184bd211a298406d8331117623143a7878b0eba200c8b9c8c90a5645543f150e78fc62322530c7af14fa298427b50858f5e019c11d8235227e32341ee84ff00be0c9c069842123093c86004849507bb1ebc2628f20828b05040a242dd85ba0f743d090e69ccb26fc510908514590f8e6698a2f22fa1df21eec91d0b660b7421282d3084645cc87e83dd07c60f4c02f8c292262334c83c85f51cca18848c890b887c716cc21290ed226241e41c585f507c6464a8c7ca2513d228ac50e8b4f13f10f8e2d9842521da41e42fa8621228239921eec91d22e60b7487e85b30bea189430f83e307a6090c11a910d07b930a6729828318510f7687e83d300ce323466784bd071613dc268874707ba44c48cb91a5234e205451189ab13ee286c4bc8f3d13cd0f8e8b9891d0c3e333c6c182dd21fa0b4c1c583b107c614ac8aa87e30a7641ba876c27d21d90f8e16982dd0762082448e8425097a16cc8c7873b09ee4234646849709162984068804d1cda09941f18224a31f45cc48e861f199e12f416e90fd0b66169c169838b0bea2c643a3918f226246848d291a7102a286c4f391a993263c644ae51a79442279450c89f517a315ec5e851a5945e468e4f48995143a3c644af51a1a262464a8cfca231356286c6e78978a337334c8cd519d938628c44ca90c7003d466e6ef9110a33328844f28a1912ee26a479e89f4a32f44c46698ddf2201455629d906f001a00248aa8f5ca32b1b847a75111937e28bc8888976a32743ec880516580ee310a83cd079146228b440d8a289ccb44c48b289c1146239944c95191999e1dec4df8a21210b289c8428990a31f43b4185847322ee41ac27c518d938228c45168979132601dc4065165a2ca1dec4df8a2f1fc226428b2c07722ca462e5108659144d45ce16e891d0b660b4c3d383b7041212f4212908d22e61dcc40088030fe213dc646848b14c203440268e6d0c5a098411283e10add45ce3d3891d0b4e0b4c8b951879ca60ab28b9c53d16310b768b982dd20331e84278c5550fa10b768b990fd20320f3c0338c8d05a644fc11a823b047e090c16e891d0b66169c211842500be462421d84f10e760b1427f917701a2461a278c2890e9e13c404982c30be600cc88681df0c59462604f809d230f0e048c2c2250099460e4d98fe1130945fe03b877ca2e743f480c83cf00ce3234169913f047e090c16e891d0b4e0e2c2fa84f709f21d1c39d87a10846017c73d808905b60b848b685f30f064402863ca250cb228aa80cc91d0b4e0b4c1c587a7084612f484680c3218e1fdc40190810e9e360c138808f11aa22ec80c8870a18f1e9c8638775163143f60328c8d21f945c6257856ea2bf333c3bd50c789f613dc0918c8d1adf019c1e44b198e9e13ec27b808f14c12476169838b097a449448e87af211a036c19387d714c213dc58c83ab07520ebc669910b0a5614ec83791731eb92c6625e891d0f5e0b4c84680db14c213dc19387d701a60ccc892838b08362c646b783d11daa08d402f841f009a431c112512b832e39fa863ccd30a5617d473d910d0c5e05ec8954d6f8f5e17d41e0914f001a457a58cc52b07160eec1df910b0a7641bc7ae8f5120a2206458c4a61991a102c030491d897a24743d087d11c8a155427b491da24a0b4c1c5915d218e24746b783d314c2106c2958cd32286360c85f90790fc535be892841b076235bc8b8517784fa0aaa804d00922ed45c689284bd0c5e391427b84f90e8e45ac83f8626923b4574892891d22e20f4a7bdca0f144227944fa8f7b143145f64d682e913292476863915d1b0644941c583b1123a14ac29d906f00123d748a09173a146384a48ed0c7076220f48ae9125097a0e2c20d85f51c8a13dc27c87470e7645048be862b04ce0c3c8b9917f0ade442477b869901120b6c0c691812196284448e8a1aa303284c4fc89e91ee628728bfc47909560034213517d89ee20f48be856f1dee0fa400486c5221145f639d87430dfe12ac7a7517b8616306a8bcc6ad0fcd45de508875b132545d603b8afea2e7438488050c7a2ba4494169838b079e0b74121823f14c214ac8b9806722da360c20d8e7b228242fc313841b0bea1ddc2f987430b16431c846805f0112413c3175173a24a45741e7917194c208d4121910d8aa644328b7c73b0e8645ba892c0652249298625e8067048608fc64684f709f21d0c39d8a610c4e45be2f9916d881210ea8b5c089016545a63bd91679262274a8b2c07722c726fc00f899094c3018c39d8743046a08fc121915d0716106c2fa8a610762442441e914108f215ac2138011081203742f980f90c56101456a82e12262458c6b890cb13262abc51650cb902a432a8b1d1311b324402530c73b0e8608fc121915d05a60e2c2fa82dd1cf64504530913122ca10248b15165a262)) (q (ReplayFast.packedGroup 6 0x7a924c7ab1a561624722842723e63fbc7e980490da204948f05247a48e1fae3b987eaa48f16246958ef50a8e1fcc44f877319ba08e47a7514396ca450a6f0cde1248b06a48b582dea47f204491984f6a2bb081c8ae923ea48705ec153523fa236247420d85f5228248fc920ca0f1ada288291fd079247b17d4870523b907e15bc08d813ca47348148f64a43946e290a91bd1db0fbd48d68fd873b0e8e0c3416b81d1034a00b404191b2a2bb142c8ae5233892e32325fcc73b0e862fe45d552319b5a4812917c53b001548b629e84f6a457284c3a98a2ea453145441b8078a44f283c3ad8990a44b26bc1cb8996840f12f4103522385fe2372910c9bf1352314c517521b8b221f2c66e42078a16081c3d5921b23a20124025847323e613fc7108d73001e401c326820104ba443290fc7ab1c42115490a921d8a7e2eb290ac0cd01ae4854026521ba42e081a90cc4f723ea13fa90bce450c561aec2c48feea42b37e402e5213a0d60ab27b8cc971ee1081e25e8206a4231d3439f8def05bd482e16c82d7005606bc7b54207840e1e8444ac515112947d6092906aa197432c315830d2366074416a50cb8eee1d3c2e982de98231e848ad4383941e28841c18a2c840f30448fa91410a160b4c20d85f5084e01240258479040e482c3118c9123f2483c4098e7b04ce1c6434c90cb2401483e48e920d9b32479a905d1410a7614fc29585f50c5647e49038e7b2412002c8aa52098d8e097c8845207a40e36749025207937e314c4d45205923a1df2103d1410a76323429f852b228a106c2fa92050c56481c27f8d731eda47840078af904ba06a41038e7b048a1a643ef9180a40f450448e85f50e8e1cec8fd8f6b03522e8c16b8e7b05c244ec3be91eca40b1ddc90184ff1eda31b48f081b505bd480e3bb8747240637860048de11b160b7a901c6c7036a45ba8ffcb650e3147ee39d87471e4d47de4e0839f135547d68f9850b23ee3044169841b0bea109c8fa847919a647e48fd91ff0c46099c64891090d32480440a8a0f13ca27d47b98a18a403279c50d8b4d13ed47fe48e8baf23fb270451689ab13ee257413c839f1b3a3a4a5d7c815175d47ee2fa891d23f6366451651fb9b322ebe5078baf144147e648e8d70a3ef3044169850b22b6142c48e841b0bea1d1c89d91f51cf624742fa842711f213445f886231b0247b25f8c91d062e0aa46c089bf141e25dc4e98bf11321402e80582d8a3eb1cec3a38e45084e13e402484791eda0b7c16c81d70c5623a42ef85d9036a00b424f80d7001147ce722842708fe13da8f8c4f91eda3c9a8f7c9c1072627528f6ce7b23d726fc4e98393220147a64dd8393139d479e4df89a9073e4402608c2d30f4e304439f91e58a7a00728f1c25f0e3128fe2a28547123a28fa8f0c00901b9304616991e10f4e3914213862b009211e423f8fd30c9e3aa427b80dd00121b2c12e87190fde30428f0c7a70ee61b0c722842710122044024804b1fa61c3c2a3854501ba31b40078009040e09142e9874ea3bf0e344e551dd8fc2476e8ed86a30d3a28528edca170d5a287a8e6c27f2399058e1dd828502c547662ea874ea3af28a441389d49f7b056c3bd8fbca3ab0a1478b51d383ee19428e8c625084d473e3bd88cc9bf737ec4f651cd8516061a59cc27f1671472e3d7911303ee472666e865108b61b8a87ad0f51459471e19985009b2b29a41b68d94a1eb28844bb8a19144e43d44e951b5a36a26528c1d18313f147162d387731a56188453786cd22da2ef42f9433189860cc28e1c2f3165d47063a78d69050601728dfc77518d10cc63d5801108ba0cc28dec81d103627428ddd1310ef5463683c918ca37325e45d98992a36f041408382aca36b263c586898a9f8301947e051b3861a45da8d8c9b3015625226e8ce531ba146be0ac805ea35746ac8d6cfdb144e20944e951ab93aa28b44138a28a34327d44d489911776256a82ac977144e41544e9519393aa286c5148ffd132545ee13e917aa2b3049c091805d0512024a877c09300b90b7623f8e45084e12f428b850100220b72169c50b05a541de72982a89f87090c83b4fc180ce0f4a51fcf5d001a002c0048a3e9c870a1c1448060923b437c507875714590cc619885008feb09948a4433181f60b7609180dc85a70e2c16982dd0f561fd448e85a70b66444c6c38423224a38dc1988f2100c222ec46487891a710cc671b84bd0f56444c53e8855175a01840fb8327066233741128c5f0e0217543714e37897a1eac71b880510063374197874e9c6f12f43d58855175a07dc1988cdd1002317a6c3c34b06da0dbc192804d08e6194259ccf07055924763fa82dd0f5612f448e87d706da0dbc1938e37009924767e187f51672361c16e91250a5612f43d5838b1c8a247427f8699093a41c41998f5d0f1219442c48f570ece1f9a6c3c7f505ba090c722891c967312f416e87ab22b124763d58fef0c9a1d2419984fe8feb0b743d582d3123a169c2d991130846449421287f51c86247421182d3224a0b743d585a7222616cc21287f51b0e00247e2838b11761e3c59c8d398012384c03b91729673449416e891d0b4e0b4c2d98423084a14f43fac4bd0f56444c1c58bad09ee34e406180dd08b621c402380f901ea3f043eb8cdd11761e3c3fa83cf07a643b459c81128feb1eac27b845b0fea) (ReplayFast.packedGroup 6 0x2fe4058900aa18f081c754808700ca323421284af1c1541364e18a3113ae431c498500fa31e28ba803c12109f1382e41f82558a7e095427c4b979c421d1c27c8b9701ae046c026805d080208440ac4af58a7e13e2440cc051379021e75482070b66169c16987ab010e187c31284bd115a2bd4705900f1102337490d904d175a20f493348818d82401c746800b1eae41bc7ae8e15119a0bcc440500f9c16081c2d38ea9010e187c66785b3201d2bd610385a7084a3aa4043861f199e18942d982d31c1612f445687ab201e20f48768af519ba486c8268bad24cf499c736821504ca49a62ad8400a4cf08048b9c25f22192bd689886c1200e002c8378f5d1c2a044c46682ff15e9403e25e88ad0f56403c66e921b209a2eb4614c5550aa630a2826d2691ab607c48f0500f9cf61a643608f511f8a30cc8374e0b840e109444b80869853415c66e4c27945e1d4451848978f5614fc5d6921502361bf437f856e810f3aa410385b30b4e309c44b80870c42109494091730bea18846959267097a41e43d592870e8230a46b4900f209a498c4388e0b11a145ce2fa8d2b24ce12f483c87ab0e9e175490d928719a630a48c380a101ba21c402f88c9117623445d6878f22e54a0610385a71d52225c0438621084a1eac25e90790bea14fc5d692150baa47049435267897a41e43d5928725124052929d23b137d095608d856e810f3aa444b8c27040e16cc2d382d30bea18b421284bd115a095492990790f564a445d687790e9e021c25e87ab0ef21d3c4568cd324ce44c4147921b00161a6411b928b009a04ec1fd82e10efa4a02933ccd30f5635a4933900ea52312f445690790f5641ac6e8877922621d3c047828f24361a646cc9281937e28bc91dcc77135122b63d588ac84ab494c25e87ab218612bc91d87790e9e4a249408087810e00242ab8254a5030a3c93c8151243608dc9405253897a494a456c45b11594a2e0f8825784ae0892933d11510e2017c4689173873e45ca44bcea9040e16cc2d382d324ce225c25e84250c5a430c929928b24ee0a1c81b87cb02b149de015802d0009499e75490790f56081c2d386210eee12f4635874f226249dc8c644918f56116c2484cbb932a0bec4eb48978f56081c2d382d3112e18843bb84bd18d61d3c1438289063232ea44bcea9184e41e43d582070b66169c667862d097a10948619253095e488489884d12476155c12a8f51001600240898897119909563d5924909de042402681f104aa089291dc83f175a15bc07a923aa44309f418682a6984f3aa410385f524ce309c910862120f210947299287a262466a910cc2724ce3aa410385a70bea10947299131097a41e43d592530ef21d3c9438bad0a563664910528fa0f23662943c0f918d9309e93387ab040e16cc2d385f511f20e0494386211a5612f49448c26a51b3a944d452898e820a0414191c12511309e25e87ab0e9e175466e8215009a02846135287a4ce3aa410385a70bea4a1a5b1c9d716c626b2943c4bd070223e48619253250e0a04141928980be49e2943c4bd0f564a163bc874ea4cf1eac75482070b4e0b4c94292670c421ddc9438e5304fa0c2c23982d70bb21922943d0792262463425e874f24ef0a1c144928700ee2332933d2850f563aa410385b30b4e0b4c3169289213a12f486192532516499c3a0828724ed4a2e18780090352096c5bf5253a1861eac29f925309f54a263d58e5306e209f48d98473243219447e3873f029e2e8a943cdff050e0a244388fe11149430e3d5845b2185499e8d787cb042a499a8d7ccdd1e2a46bc37152858f56081c1c09285097a31aa942c381040e16cc31684d123653aa614c8ea8a5071e9c27d84ff0a8a3232940c0330626077a92cc9ef14ea2552845ca7512ad3e964ac89a721923502754c4bd1f4a151c92c928100ca1e9c75484fb08e6046c90a908b0fda45c2845cfa50a8e1e9c169820725021fac2d385f50e9e202c8e082712116204c89890e9106a4a0c88c8a2ca50743c44df89f513a626a44c8895b071a28dc74952818a8e01943d38c8d216149662a380650f4e0b4c00e873f1d5213ec2398c8d0d7a48527d2c7a7040e169c16985f5097a109429e8bad09ee49f49408a5d0fd612bc87492830eea493c92c80dd106a3e92927c00901a2493c0265283897a29743d38bad0bea1d3c4058811011e204c36a92751c254a063d3853d09ee49f491f905b0eba1dcc3ba881321724a043a889e5143227d44d483cb12b54a063bd9134a4ff266c4d389a3134a2d3c4ce527d8a7a20c482d927b8d7a1f2292cd25924f3384c0058f5d1ea23a345b18014a4ef31a4144830f197549d66218f5ca4e70bec57dc07715f549c62198e7ca4df266c5df89a2a4db286c5b889e6a4d71d346c8913e8f9f040c3e75269808e0344933c05f0401416e64692330a8a1f220b5d05b02d5499613c89a8a4c73d3c6c78baaa0331d6c14a4c11810600aa103c2070a2a40646084207897a081a8aec3110555081e103915d0c4d4926324823d0ca14576924915ca4c30ba41808946a4bf28e43be4ee380123d747ab800b1dc641ba92ec1f100be496e0d18158a4af002492b52598daa486c02f52579eba3d5c0058887002a198c800525582de0562929c0630dc64852928c0630dc5493e36a81f119b9493606b805ca1170a24845524b8cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x321604387af05a609fc642847f09a63ffc7838ced1671321625e80870f5e13448cd91f3084e11e40258e451c420f74599827f05a6106c2fa8ee30a76432c8c2853d21664624311921723f232140c28c1b055a0d7c18b4c858a7a442c29d852b0016482473d90ad13a626a41cb8c84a31f272c32e89cea31342cc48e85f50c5e41e48c791cea30b0b4c25e80870f5e13448cd827f1c8a0f7477190cb23e63884599891d083617d487486270c5646148c481711e160aac8ae91f905c239ec3be90d4a33716cc8cbc425167132d634d8cb4a31f09fc2c68171034e43e28c4c8cd1182017c444915516e1461629e801d0e7e13da46cc01511b22d3c462513b8016068c87c512d801606bc87c5121919a017c030805d24ad436e4e990db072e26a288bce7b222e28ba87cd121001543564d489d3072e4402863c7af1e1601848035059a3b6442c3ef50079fde3f6e92486e29f0f49fc4d44ee3a00e02ca754c05f00c201747714ea5836a0b5a721c7ab142628c43ab913a9b670e7c7494d9998222e426bac6a30b992f1e3ab893095572aac4d4496b9ac61eea391ca1b13ee279c6878a22810f142c04342079fb6475a0dec05d24f1021e10387230c42187c75481bd228a021c3d087d10fae0d0c40985a70bea20ec25e8425211a35946f480c31ee22f1c4b589bf1af20c7a391cea9037a021c3d087d10e4635d26c0cc3313a535d65178813107647aa391cea9199e081c04387a10fa21f5c40985f5106e20ec2128de90e461dec3aa91b51f0e25fa0dec207010e169c0de861f0c4235d44bb8a27008a26fc3d087d706861f4440989d3097a35949464d75837a081c310861f010e169c2fa87a10fae0d0c3e88813107612f42128de91aca449c3aa898f12fe26044b08ea512f935963bb8db30e9d2f1e25e87a11456265482c89ad1bfe3c5a0dec2071d52021c3d087d10fae204c2fa8ccf037a18942128a6b178e26fc50c8a2f144e274c64ec6a318652f1e3d087d10fae29ac6f48ccf10261c8c64e8bc70eaa26041c991b4993b26e44de897f1ffa26ba5e3c7a10fa2333c409877a95ff333c92f4723932a32ec5b441bd999e1e843e887d7102616cc2d385f50c5a23c437e8d6519ba11cc10a8de9097a356c07c8ad90a5643548c240879d52081c2fa8087037a187c3128aff16c61c8c51089e5143226a44fa843319391c8e5b18ccf178e1c8c3a88bf99436288c3569200978f2d8c6cc881523f92d8e5178a1d12f626b461382f3178d2c3651089771432373c4d44aff9d52081c0de8087084a187c31285b30bea2c3457f8b63145e288450c89f521c627925b1cccf16c62f4640a8b97943627dc4f38bd114452d8e8988ccf12f62c664ca82ff0f012bfe2fa85b30c3e18942128b0d2262333c58c8aff0bea187c2d98425161a2d86898915e9633333c517897b132a0bfc5b44b0d999e43b473d8b0d23d61dec3a889d5126a2572586ce7b20152bfe4df897722020d244c842558fc609548f448819b163dac16a42558d5a36020dec0871d52081c0de825489eb0aac1f782ac84ab41e42fa84f504aa41e46c185b30b4e17d444089bf144228bc513912d13512206669907915fe2c344409130961b334c83c8b19110322045864b19a0f2466a586c4bd154a1d043a3828116312bfe83c8a2b12f626b44fc8c2705e62d82440c52b1aea22044dd42558bea095227ac621201e479c27a8af58ea228a450d91f7161913d683c920d201d095612a8cd320f226fc5108a2f144e24544e9425599a641e412a928f0ea2270451489d5122a288a12aca2b16c628c20decea920f206f404382070b660b4c2fa914104aa188421284f521da44c43bd8e6489eb403c8a090790bea47ac27a92350fd344c45b644f5a28241e4846906b236646ea12acea920f2450410385b3084a0954876913116da4442137c08900550956754820705a6169c2d98087037a12f43168777228241e42fa825504de14ec87c80611822022427c9233092617cc163917722624354888426f8c5a1ddc8a090791b0632348b69195036a1fa434c916b016613e4144852b05ae0b843ef8af484ab081c16985a70b663aa404381bd084a12f4316877720f2106c2fa88e904aa09bc8ca82090a76390c0308b1905b20b7c8c482e10bbe176404984f5093e12843c189e512ee11244ad4af5a0f228bc57f8a3084ab23a43bb81b500be0a2416f41bd810e3aa410385b30b4e0b4c0328063191a2fe430f8625084a431c0de8af5097a14fc41e813904aa2e5c3888e53062a100a57ac20717f2189430f8ea9010e019464685f50b4e16cc86384bd1c421d1c57a8e7b00c606f466780d700ba05645e290152262465c7018e4123cd380e70189c2a18f019464684bd1c421d1c2128e0b0c3e401c2d982d30bea0b6417090c721da44c466791a50f02469a863c065191a382c80382d3097a38843a382d905c2187c73d8ccf0bea402c3c191a6a017333c5178c270ef5382e39f873b1c41095641e82549b0326e41c989cc97f3021c0328c8d200e3aa410385b305a617d483c84bd084a3884257874717f218848fd900f1c16479c55291311b01401e094900697f3021c16982071d5210942d990c717f216cc2fa8065191a12f4710874720f22a949434bf980ca323425e8e2121da44c4316873b0e8e019403186e120f217d48a0916d2222) (q (ReplayFast.packedGroup 6 0x2a3e0d180870f5e321416985f518422a3c8e8847307ba1f5c46688a5226201dc6144c2185163392547c18b0c56169e38081a3031612f4642808705a617d42d385b3115a30843128ea919da11cc813853d06531ebc67684ef166e22b402c834103ee07f4026810306522a3c7904329999e44c44668c2911490166146832900be0162754c7af06963aa429e8ddfa2621ebc667900709de0cec1468fb3119a30a65a9877c984316cc2d387010346062c25e80870f5e321416985f518520d2c6108ddf1d530a2c0ff8cf302b1377e898853d199e1ebc75484ef1bbe0cea754d1310f5e0f747109005119a37644524c298b4e1c040d1818b097a021c3d78c8505a617d4610853d199e33b423984ef166e409c6148de1a262377e14682851bbd30a667684ef0f5e0d040fb8645009a0d8c6144ced8f5e13fc19686509843062c3164b37851633b2547c1290125224e2a3828d01b63b4c79047018346062c25e80870f5e3214169841b14fa13dc27d820b215211cc22d80d903ee44c4449870123a22a3c19c828b119a017c92b4a8f83ee03643d78a7d151e087c59b91af0b223aa259bd13101b21ebc77f92571c251c064498c85034642a489880870f5e12f410581f709f6036427b845b03160b4c2fa862911aa333c6108339166e4734380822498431ebc53e8a8f06c2087c39185911a8e364400548d58d7a204439e8cdc912732140d190a92262021c3d784bd041607dc53e818b05a6169c2d98c210c4a224c19c822505160a1413088cd1112005451c8a4691271ebc27b845b09f6036410581f719ba3c5453e8a8f06c2497492a88d51c263d5c44981129843021c0d187af097a082c0fb85a719ba16cc64290a9226229f40c582d318420ce4112828b050a1c0446688891106234475880149843068c04387af097a13dc22d84fb01b2082c0fb85a719ba3c542d98c85215244c453e85f5151e0d8462f919b0eba1c8e72088cc8347021c3d791b510261f440d1436d84d21c620d1c0870f5e12f48ec8deb09fe034c71091b5102637840c581a3199e3084145836d05a617d473d853b001607e412f833906c2013423c87190d3246047bd88150e4546d66f080871dd646d28e2ccbb0ef946d625e80870f5e47646f58e2118420a2c16991c51bc246d48e8847900960db40d18c85010e1ebc25e91d91bd613fc069852b0316106c2fa838904ce43948858ccf16cb2d9488451d9810e0db425e87af23e540268048e40a3af069416b81db02b1471619c864f83f248ba0d1cc2106da12f404382d3250603646f091b51c8a193c00586cb03f2068c12e8244a36b0db40c5862aa34b1b2c41991e29bc30db40c5862697c31dd46f0436d810e0db4775818b0b4e16cc610836d0c4a469404387af097a0a2c3a78c8505a617d45f08deb1c421de429d912c97c344c43d7828b0e9e1d748e281f323360ce40c683611cf639045108be1145d469604384bd0a7a0a2c3d784f7238a32340f9806721ed0db604387af097a169c610828b0e9e16cc0c58c8505a646d48d287d706da471429d853f225a1de28d2c7af0b4e0a2c3a7875d0b6646948e28deb1c42475c29d90f8a3af40dc3bc51c58f5e13dc27d847301a601328d2d07922620a2c2fa81f323360ce481b834306c2469287ace4121e946d604387af097a308464282d3245a4a0c06987af0b4e0a2c3a787750eba17d4239905b009a204c0f9833906860db41b09131234b497c877ca21144e34045164c21897a021c3d78c8505a617d45308deb07ba388446688a500be1d545a980770a7a1df440987d122a92d4e015802d05c20ba416a88d08317021c3d782d3031634ac44c8b5321de308414581ff0016461606c8340a1df188c90b4c218316162425e80870f5e0b4c610918521de006c3a751858b121d042ea87d71a2a19241b78473009943be3d790eea15312f404387af234a082a610c18b18422d4c04388990b1234ac25e87af190a17d480490791c8a109c7e983dd1c423fbc32888cd114a00b401585d5066a01dc854877ca1df0a343a750cb80ee3762610cd2b05a610ec9234b538316162425e808705a62d4c1458d470baa317a5a9c18b010e2d4c1a5836d06de2f4e212804c96a712f40c5808711321ebc2c491d5238a188430f8d2b190a0b4c2fa907917a6308423984ef21961d0419d8341042a01341b1810316a604a48774b538a5641bc7468f5d16a63d42865d0792262334c62f828d1bbd30868988cd307ba377a5e9c4bd0316021c44c87af0b1247548e2861f20f232148988cd30c4217d453e8dde831712f486580870f5e2f4c8f98e451c4217d4642862307ba3084213804b031646d2610c41b114a221c46288830aea30825e9d0cb097a021c3d782d3211a036406d8bd30c5e46148f951cf8b1a3cfa8ddc499093a17ca8c2c1a70b1a0a2c3d7853b001646140fc81d923b209125e9c41b17a546d629d9189851646162c690f90362002a865c4bd010e1ebc64282d30b4e16cc30f8621211a109406c80db01a601348c490cb0e9e17748cd9185234b0db43eb519b83e605628c2d0cb0f5e01848c251898f5e1dcc29e923ea1971d0414590caa30b41e489891d519a617d43a785dd21f2377e6ef88cca27707441224cab902632aa865c05f00c201748ca4e1da15a233446cc8c111b23872856c74d0e9244ea676c1ff0681) (ReplayFast.packedGroup 6 0x25dc2ce899099cb3dc48fb82b513552fe648e91410bea35c46488f7b102a2fe2207c2550e46068c043840b0986004416984ff1c4235cc480853d01ea29cc73d4255810e0954672840e8e57446c48e872b00ee1664507440f8f4e450429f853b001a108c3d5873b0f0e14ac20784090836189c31781ab228617ca672c2550f4e021c0d187470e761eac211840f08120b4c20d85f51a5a390c29d853f001a17d46c1862319c9360e8a085f50c5648e490782e11ed134b604382550346108c169853b0a7e00343d587a7081e102420d85f51a5a188c67291f89a5b17d43158ced241e47e2676c73b0e8e3e1212ac53d04a933a63b9903a8707477c4db4255810e102c207818b0846095420d891d0bea45043bd838284ab0b4c04381a30986102c710840f031613fc00889011ae603d42118a73081217d412a8623222e3396295853b001a45043639207190b1ddc70f42559b0614ac20d85f5199e09548724b6580ee4812539c83d0a76100412f800c9487075c122425584aa1f7a3bec257145e1c3e513881f13a5095e8de90628347068c04387af0816130c27f80d304ad0e0e5108a0f144e195c92042578fae107c81241a3810e102c3d784c309fe034c710801305a6068c40987230a7a39ec8aa825f04ae482423c855b2056100212bc383002614f48aa87231cf6097c40982d3083e18ac026902b04ae076c1fe43838a7a004c2d98421009a095e73d91552056095a0d1c53d010e102c20787af0316130c27f8e2103460e0a2d3cf0706710e0e20d8423123a446c2fa838300ee49021c1c423083642fc48e911b221633bc069841f009a108c317841b123a446c16985f5070649043d7853b001a07bc19c82850efa09fc521438384c214ec006825703b633a41fe425783de095a195c423010d068e043840b081e1ebc0c584c31c4213fc16981a30706169c38786fd0816130c3d784ff065a0cac710840f0a762d9400645a78706188c30f80d30f5e0b4c2fa8a730b4d30a64d4839713a5169e3d7840f098647542d38991145a28845078a8f92ee1c060b38c068b4f334c918438381a6169c19684230706107c78343838bea106c38786fd05a60e0c20f902a87070e0c66790090e0214ec00681a9048929ce13f8339083e29cc02645a78e1e1bf416985a70a760034547841f00992a3e0f7913b0449169e2d3862a94e707bc8a545a78b66108429d804d001a07bc76541a3810e102c20787af0316130c27f80d31c4214ac20482d3083617d4211891d0346188c547827f0b4e3c1c1b3835f08f2445c53986c70e3208cc2f9875d0eee30a44e989a9072e4472614d205147b28f45dec2ef05e6259a539c00d04d223522d3c40f067229cc11885a694e7004c5398202951f068c31180870816130c3d784ff1c42103c0c5842301a60b4c547853b001a1b1c5de804b08f2478c1c44bbd8346021c261840b0f5e388427f80d3081e062c211862305a62a3c29d800d0d8e0cb4195804d04362d968608244951f004c0c3840f08122a3c026847923aa2d943638719046208cc19c87410be52d96009800d040606dc19c874123752a3e2078a7304b2169c1124a73801a235410883390e820a145de91ba8347021c20584c30f5e13fc710840f0316108c06981a304fe333c88587af0a560b4c20d85f50c5614ec006825d0b4e0ce478390e508f247fa46ac48f093a1c620d1c0870816130c3d78e21084614ac29d800d199e2474043840b081e1ebc0c5910b098613fc069801105a6106c2fa862b04ba068c2d383390706439446a870116ca11e481548d58bea06a43be82e11dc60b52380c383199e247492f45a783de08f4891804c834718ac12e8ccf123a442c20d85f506560a1419a91f90346089402684791ef61df45b28a38834724742fa81db07fa497c86d418b8986388445692490019021e25e80870f5e0b4c0d1818b0e02169c46a820b21520d848d548d590261ebc3e887238a7a41e22d3c8130f5e1f6483c85a719561f2427b87410c8a0ce2380c18b034612f404387af05a61c0439184fb041642a4196836111aa39ea391c2d3010e12f40d1818b0e02204c3d78ce50e460f7427f8e2100be0cb432687d10d7a4552391c8130f5e11cc6f6902b0a7a39ea380c8130f5e30843ec85a714fa082c46688bb03ee205446a88c88b4f1ebc61085a707ba388402f853d22a9169e3d78c21102613bc19d833d051a07f4322805d14e645520c5c1a3031612f40438c8505a617d438085a719ca1c8c5478ced18520f7446688a5111200545a98d2c99db106c6768473204e3394898832911264482547c18b0b4e1c8c169808703461c0467287af190a106c5478c290fae0f748989120951f062c2d3872305a6021c0d1870119ca12f43d78c85083622b454783dd200e3fbc46688a50fe61d543ec9120951f068c0c585a70e460b4c043870119ca1ebc642841b09de1f5c19d9131051a4482391c2d3010e068c3808ce5190a17d439191d108e60f7446688a500ee2d4c5b44723951e0b4c04381a30e0233940c584bd190a17d43914ce58f5e3c2c2778b368e471c8c39e874b18520f7446688a5005a00ac16f8c6f90862342614c74b0f5e13bc637472399da11cc813913118521af44498cdd21d21c8c0fb8363009930a68988ced09de1ebc6678de1068207dc0fe8645009a0d8c391921f1e41))) (q (q (ReplayFast.packedGroup 6 0x3fbe7f784c3098a23327f7cb671a6e23326efc3350b06139483c8ccf010e3fbc13f85bd030205e425e8b67224614ac248900708aa139c2778f0719ee346c61d8f211eba0e2c3c490e686531244803845d09de13b4273845520f22cdc1948dde9fdf44c42728eada0f2402269bc28d01b6418c53e85012396444c22a845b009a44840044b6788ba10647f7849b200d2d3e78581ff02b2116c66e82410dc50cd62729079066a436a444cccf16da28ba2d4cd370b790cd688584e520f2333c19a9059222e09fc8ed8b4f0b52161c2c28749221e2d9c1708f0900963ab4444510f8ea242fc45d5059866a021c2de84e51a6d3e6e7ff84d49d5b09fc06d8f9b14f934de0bf862c866b442c2729079199e0cd488b874b23b6442c83c8ccf1a6e2d3e5a78ff49a6f1d2c8ed910b11122d3e69b90629113161c2c280611112231402e805f11822d3c00a433589ca476c8859079199e416469b910f09ca021c756874d05160a342de817d03b2074419a88cd1ffe455219ac74d066a3ffc27d4335851a0a2c3a686db01a6036419a804d048a452c8b74eada21e021c75691430b7a05cc7ff8a7d119a4606261915589f613dc069845100993bf628187b69d5b443c898910b09ca41e42fa91431bb205cc77e83410672036c06983431d5201348aa84c31d5a44ba8aac8a524ee31ba77ec203227e1d3c831915509f6140423a8efca2ab080c89f9154a2df23040308015111223145a7cb4f20a13ab62288eaca2ab034c026820300be452e2288fff09ed450e887808702fa16f2756cead09ed445e2959236a0c7036c8318a7ca0b314ac83c8ccf20b1443e272862c9bb3021c2de4bd186c233cc8cd44e5810e18945e8858321a64394272906f0a7e160c86990e520de450c2c190d321ca41bc06c8dd9166e452a6eccc27075a39ec88744e597a2160c87290d30c4a021c88b8dd9227603640958129166e06e48aa827f187616f473b84e4a2ab04ac8a5c5bd1cdf2b0c73781829bb3445c5e8858321ca189404385f51bb209fc2de818102f206e48a5812b0252346c272c3691e0e0a7c850845505aa1bfc242877909ca1d3a8a5c58321ca434c6678f5d22aa310a6ecc58321ca434c6678cdf14ce14fc898800b0012044c8aa8dd91105445e5e8858321ca434c3128087222e44ec8a5914384fe16f40c08179228544860939120a297160c86990e5227616f406c85831586299c328914b08aa2154561914b030601341458107067d452e10f8177067e0a34466513b8012384a88bcbd10b06021c2fa91170b7a06040bc913b102a3ffc53e914780ea22ea89dc27f199e44ec8a1d1430986131402e514381b2317c10585010ef211541de8efca277160c87290d324e9448e7ff820aa2430414049511797a2160c87290d3218220547ae80d915993c061428f00a1cb1b040fe8cdc99ef444c67b4f7d9efa060a869c45b0d7e3fba5e8c625010e17d45e8852b21a643944098e7b0a7614fc8378b630776097c14291170962142c26a8557221a100411e835f223b386c1a05117943a27a45df89f8a1cb434c86dc5f52015434e5e88ccf0bea436c8d390d3102639ec40a853b0a7e0d7c7ae8557081f0eac20750d38a56333c8698c431435434e3bd87250ea2434a86dc625199e17d48d385f5199e430440a91b8a18317d45b04bc197821dea85fc27f097a003c06d8a7d013e3e6c28981811671418e73b8ffe97a312f43128ccf010e17d42858acd14fa13dc26a8e1b20c62f44854c97b184e257c184878097a3333c2fa8bd12049418e7fa85bd030205e42f8903b88a22332812c6250bea40245e0c75112f22f044ae5009999e2db2802c45700c13ef622b800c9f6732f482b4f9b8a0211d47838f6998760cfc11d82029def20548cf4ecb9cda0132754c21f071139be10f833c9c87130c00680d90a01387e36587c89bc3274c1aa89909af335e47014bcd9376270c4dc89af179a265a6c6ce6f0099360e2b384009ae732a42e6843313c12fc636d843d093e41bc0058f5720a2476c5f845a7967209fc10985a69ae315ec2e54bf19182343c46240598f5e474c0fb84eb08b62fc473b8059067934b6815833c99cb1db46874bf98d963e6a043c50b010d1c8e3918a2c97e30a2c0f98340975f14ec29f800c8e57333c91b440f84be1002169c7ab031509563d087d083471eac9244087810e068c12a840b098613dc03a84230bea106c3d087a720f21cac88d891d21c2490212ac0870816130c0d184f70f421e9c03a80111dee0b4c20d85f504aa204c73d856f081e11e43888e53080644c41709141084635c48988781175e28b2539c747061a0aa22cec267061e0fea195c901242509560d180870022102c2618ef709ee1e8419584f90f4e004c03a8a6105a6167403180cd0412450448e85f5083e013412a83430ef623866c68a2c8e4723845074255923a17d47de82548b3b13e427b87a10f4e1cec3a38a611dee106c2fa890120d6037420780471c863b8c2ce8623030a2fc4156831905b116768a0891d0bea1dec8f64255844a3b2c12a440f907a100412ac7110add068e043840b098600440d182550f4213fc710914684ab068c0438255081e1c8c3d387ab084639ec29f853b001a097c8a0881305a6106c2fa8bf90c46482490186c708f2156c8fc916f14e6100c0c68e5305c2339440a8a21141e) (ReplayFast.packedGroup 6 0x193c235866d0b0618942d78115145a25dc4c889bf1cce2a0a556c84d10fe1112541ca83155904562358625199e17d45b08e7b1f7620545d98978822304540884709829e3b5a253c2ff06122512235c625199e17d45f88709215228ba088c111017d1116222844708d6129a384c5f5172e17d43844bf18bea402c66785f517e22e5a621d1ef1e192fc666785f5234e2a562fa8c428b5f16bc0434a5b8e1246e45164709902a469a36dcd0f13e9193e66785f500b216c432790790db619dc6db867917e2296c0698d39050a333c83c8bf10caa3ffc3848a2f145a2a544c84709999e41e45f891310e12471269cd02b1bbd1c26898883f2326034c83c8655199e1e24384852b19de236619f863f11b11c2606984f90e12116c07f917097e3034c13f8f07236e0cfc384863f0a56236252dc0590db636dc33c86770c9e44c406990790caa333c52d8a2f145a26447c78bf120561c2429588d90c7e116c6968ebd075644ea5f8ca2f152b2a544e94a5b81a641e466785f514b640ac7ff87090a56236431f845b08ba34b419f8ebd07160eac1458f5d1a721e2483748d987ba13fc3a684c3067e0cec0ff838b1fa2439a384c20b09f21d3431f833e8db7193c02c85b10b4a1c24709827f0db6442c83c8ccf0bea18b48078db108ee120c23e83dd11b22bfc88084f717e20e2c39f84c323ae233246cd11711b1384e38480590b4a384a46cc3dd09f213dc06c84c3087a127c85688d89c2709fc25e92849b5b476c54d472b86c2085c19c47098c9e1c243958aff8a5641e46678a271cb628ba395d1311d591c26327862d0db601642d887090d2611dc241847d07ba13e427b80d9098610f424f8e1c8e131c241b08059042e139402385af097a142c05184d48e13442c327907900b2333c2fa870915fe403c7098693009211dc241847d071236b45f8852b0e552fc61ee828509f213dc06c873f09860ccc9228bf09c27085c1118dac95ff193c2fa8afe9b5b442c83c8ccf050a0ce4807838b23b92bfe898910b20f2296c5138a2d1442378467f4a5ba26241e457f4709a26241e466785f521e9193e02c85b10b5e169433686250d061a0434787050e12034c327902b0fde377c6d6827f14b63da468d83ab245d377e142907c9b5b40ac0698d3702560eac25e8fff09fe37dc00684609a6f0c541fe464f81a617d43f78d3704fe3c1c7b48d1b0c9e0cfa69bc0d31a6e0a146d6833b1a36058c8968fff1bed36b625d8d95820638ca69bd1311cf6333c69b8e41185330a45174d37a26239ec89c4ae781fe15ba3f7c0d30e1b3ffc5d644a9a4e227d219ac73d0c4a0c8c19a83c3077e0f040048328866b20c445243238e7a47920ddc33500b2021c2fa85bd064605e40dd83c1077e0ebc1e184a91e4229f2254cc6f149906ee04385bd064605e40c0827f066a01642548f0706be0a7c573870d090a06ec1a08203227e1d3c3f784fa83773c1c226835f02f2036c06c832d09e646fc0dd4ae780b22b9c1a082031f6644fc23884fe95cf036c06c832d18de06ec3ba8c9b110106ee31285f503762934365805f048a11443888d84949b42f47ae8e8d1c263d443a88a4c895309fc7b4833901b6034c1018c6f009a44fc02f8451087e1062191c0870b7a0cd4312805915860c8c0c184a91062060c0078ac315ce0f041df83af064e0ca413490cf0d92122c38c4ae7828e0a2c1a080d301b23aa469b800b0a8a2b9a69bc6cb04be0912254c28b010e12a419c833f0e1a1fc4069874f009a13cc24243238c4a2b0c02c821f02ee13943778c6f06460ca61e083af07860ca2637d005229d0ca68988e8d1eae384c70a8f5d1ea20bcc1944323958614f419148a58a8a3e7219ac05910620cd244ec9e7086627da19ac0870b7a0cd4452889c96a71b2438c489d913a3ffa573c6c90f9122763128ac300b2086410f817715ce227427283c10786384a19ac0870b7a0cd4452c1811ffd0cd602c9131066912a6145833f0672034c1e083af223e013413486c909521c6244ecac31cde13a419143358c4a2b0c29e8fff0432087c27286ef1b5a0c8c1e083af07862b9c7ae8e151eae3d44194c823165d0c8e19c87410039016604383290646160c2de833509de22745b3805914d20d2c1b7804d08aa0f7486340598b06087c8e58059069522762c186250dfa2b0c66e44ef9b2a1f42191c32309de403a191c4ef0652333c191889d144e28847fa850f0fa229f44098f76913b0c8c3a483290a1e1f4459987d7113a0c9c796489d9026333c2fa8f250b0e16144528b5311390c8e19480870b7a0c8c69b817302fa29a43e887d706de01346ef8f2511991f961de83bb00150c8e27783290646204c59191bc86470ca404385bd066a13bc8ed8ccf0bea34dc0b9817d03a2076c53487d10fae20ec1b7804d1bbe31bc1c5832706461f9453e919115b2017c015873f205d31be6378f258aaa29f2637c06100ba017c452888118dd377e261915508a215646c24d3789de18b25a7c50f0fad13be775832889cb0a347924335966606045344329810e17d427283350b062d3c2778ddf16ce232414684c501b634dc248900708aa0ca4889812b20dd2d9e2618b6689df3fbc248900708aa13bc22e88cd051a4164194c3291e0e0cea82cd113025644ea5a7c58305163c2c0ff8b4f08aa116c66e8177009a1b8c0699113166d)) (q (ReplayFast.packedGroup 6 0x2e5c4c884d7137e351c7ff870d00ea13dc22a804d019a03444668ead0caa007a6a3c0590a563cb226bc991145a1e2429585f510aa19cc1318d471c1a3c844d4836104e630a451b91530e72135c4fa4b97897a1eac29580591e4a3ffc03a84f723e62e5a792cbcd0a563c9402c8f2d8ce6391a792cb0d10a936c634c8c32961b19cc6d848978a162c34719906b01422b7444b4f2183ee1eac272816f11993bde1b3817b04fe0a9a67cc66b069e33e2771c06108c13b5e02c8ccf24793ab62c890d300161b0490d4e6f907a2b52723c4bd00961eac2858acd00ea225c8358cf482df05bc0fa82249c83163c22e8b8c9c3b20f409c8ad49c2b115478548558f562152709c7ab1bee11543284e0d8f56163c22e90d321ca390a6fbc27f1f460132586c4ad161936c61b3826303ee05ec11248d98f5e09fc78388d89b5b23c44e94d81943228843568f749a8f0a1425e87ab1a8e33fc6c086bf0d82366689d8d9581b239dc3864d819a7223342c790869a8f1eac1de83bb2276116c35f91c70c9934563d58d149a7316441458d469a2b3c2c6108d0388aa40aa67fc28d20c5338e35b84370b8d310e1de83bb227521567ff8854984f07d489b4c1f84fe3c1c5b14bcd80b218aa5d9c0091c292e7e5b18d1521552e466f487d696c71eac5b14b8b95ba3b2a5b3c6c104be0eac7c4840096c70cec19c80d316312d3e338808716192d26335835719f116662c78b9e88df11bc2cc4b239ca609f41d48ae106722c660fb804c961b19c422a850d09092bfe3d5922895eb11542424abb8bea106c60f808694b7084c5c54a558f42143c41b8b488e1f0d943ec446b906e1f6208ac11b01ea04f202cc0590f0e1d1c3d587af0f4204545188c27144a11ac83c8a2b233a1c3c0bf8cff209a0d0c798470f8c5a11ae02c81150f421cec3a387430b5e17d4312846b1cf629545b1830b112a1c3c7ff86671b421a3c0268d5b090a05e422888c894ab01643d081150c4a25ec6138a2f199e17d458c446b822a18944bd8a2f0bea418208ac0590f421eac39d87470e8616bc2fa811520f239ec312846b14aa2c3444a830b0e1e3ffc6d086670d1e01346ad848502f240ea52ac6250b5e17d440a8ef7061622543878fff1b42199c347804d1ab612140bc8451117511ae6678a5a822b01643d081150f5611ac3d7873b0e8e1d0c2d7862d1cca2bfc0bf85bd23ce0c3491091b30e1236c43878373097611dc27c8f6d20d60ecc793446b80b21ebc08a89bf0f421eac39d87470e861e1c2d785f50c4a2c342358a5506161c3c6d08fff0cce01346ad8179172223342288ee294ab1eac3d791ea88d725dc50c8a210d5a333c898899106921f8208ac0590f421ebc3d587470e861e1c2d78ccf0bea11ac55d8af5022a0c440bf870f0b7a0aac15386930976040c23b8a550f5e1eac39d87470f0e36b491b838b0a5647c252ad1db21a2270452a89aa95eb18b455dc0590f42409244ac83d061612b438884ab1ca641a41fe477ba0d20b62387c04b20411c266d888f92441193e1828307128511ae02c85f50f421ebc3d5915f0ea2286c6218a22822b01643d090c080b304543278059022a16bc384846b02fe1c3c571868b15051c3e5a785bd1bd216142c385191192199e04f8e3288d701644eb846b145628bc50e8ffd13291296333877a80b3045402c88131646070c12b870e80b316bc08a84a50cea160c2de80590e1205cc0be8fc714d211541a58d9500991dee0c08a690695199e10f86750b0605e46f484551f8d129608a864f094a01644df846b23b6333c6c044a5894a016408a85af0cce09f4384830d02fe0aac910837d1bd22b8c28c85bd0e7a1d242c28587243230442268f27158e3e9c588470988d618b2333c46b0bea333c3bd875521fd129623591db00b2494c23591db00b20454252864f90762c8a252cccf19aa2f3202cc1150b5e0164571868b1506045402c8ae306de146c069846b0cea1a2c2fa84a5050a0cfc19d823b077a058c6fb800a894b333c25288fd21a9129632787210949193e2528791131a338c4d244a59b5a48dc295838b1a062b62235c115038719fc44a4115838604545158c27145e287483c8a56838716bc57a8bb30e12070c13e830d0949070e23587091432333c2d7811520f228b432789bf144e1a8c5d99131132227d449b88f7116a44543f08e0d1c32070c1a68cf88387160c32a86670cca16f4423817302fa039c0e18fc68e132bd45d9858308d6045483c8a2d199e193c4df8fe1132209f450c8a270d4644542d787e118661f7c1c589d30a560c2c5f88b671a721c240c0817905ae0b547ff88cd0e7e2aea5d9c46b143204548828a2695eb11ac50c8115144e1a8c32789bf20f248ea235c64f022a41e42d785f508d62bd45d98751097a36640bf91b3013e25743c1830713aa43b4289921908ee11442de8587117512960bf8583094a16f26ccc1150c5934e613e85bd05561cf42c285871b312bd608a90790c9e2bd45d94bf18b6219dc781457d8afa171a384ced70e1206bc8e44bb3822a3ab23f4c0fb0a0111ae667811520f21fa208ac64f0b5e11ac2c1866d022a2ecc5188625145e19b42d7897b132a270c1a682750b0616f417f8a58822b11ac33685830c9e16bc08a8bb38b7a06040bc8fc7172f1154541804c96c30e7c1798e46950712f40508f9a822b) (ReplayFast.packedGroup 6 0x225a0f5cb6d008607ac41989f521d2283c50c82dd0a7a2d362b98b4c85bb2db45168a0f03d6010c1dc83b7227620cc64a8ead0f4e229439e8fc9144219744df878f123a0b7477e8e4685bb0b748ad4fc995ba434a525ca4b135107ae021883121d214f45b687a70bea12f42858acd03d613dc5108e450db61a647dfc7c90246391a5a6c5f50f921a645a689e49f771e9c3ba83c7078a229489d41eb8d7a26fc51689d3068e1e3c3d387c9100e3ab41c5873d0eea2b7466e89a903d609e418e4fb3a0d638ca44dc77511353e9e2cc8e469f47002c00688869ecb0efc7b24f9d8a1e406a7cdc775202d2db60218dad16da14f47c4c50f1f113dce34c86cb1eae002c004800d20a223047b988869f1f019403386c907921f227c4cf890e7e0f327c4cc590dea2fb27bbc775114a3dda5b6c91d00ee2db27bdc3c510113dde3ba8807003a1b2c7bac3c71eb93d963ba801c9e4b14f42888f21827615ba756c5171d593b9e1e08d3900bd3b5e3ba8f649d5b12f43d384fb019a456c723c4bd0f4e13ec83584d49b5b20c4021418b8b1e11740c54da799ba1d2c1a04a83808e2a0a64ec741055116661dc85470f910166261859880870164021862694cf07dc64e8a67119136260ad89289b03143c69f8d889a43145425e87a10faa1f441b58de9090211dc687d2191c6532760fb84e49807036c0304bcd843e086c0ef4b4f90c21f5a564c9cd05f6262a55dc0d31a4237da52ac83b17e521ee31f8158909b2e3442a466783fe056212ac59102b105be17d894481bb28a44ea8c9d1381010e02187a10a2a2b9c41b85150f4221ea021c043179a037402c922b145e333c2fa816f0f022134285853b0a7e41bc4af82f5135a0ec457c8ced1e42357c8b5908d0ccd037652a88f10086095452a8059245628bc667862b01ba21364ca895f0bea0c043c040dd907a142c25e8a310bea257c55d8e5306e612b42b7813907c21e0417a89ad01ba0044333923523e5037606e884c95770c4470e8e6f0276142c5098a1d0ae617d455d866701ba2b343a387ab054e35dc62442558086295402c922b145e1ebc12a88130a1612f45d684f70c56391413391a301b20d7c18883fd1c663bdc1d585f1089a41ba12ac04304aa2b244ca4aff8602257a564ca2f199e2d2c4af4255808628c452a805904fe0d7c28582551aee284c50e8573145e17d431583111f920a9a52ac16f0f422b242878a5510261c1c3e84a55999e010c02c922b145e17d48e28a5502dd2b26564816e95cf1f5438287d6959320dc5f948898516466a12ac7af14fa01d446481ff0516308419f812301a62b74756416f9cf60164021922b111102e6145833e8087333c05c8043143205bc12a88f10a561e8440989d30a1e2bfc4df8795072601e48bc8fbe84ab2b240b780b91026143c12a87078e0e2b9c55142558a1e095257fc50f1dcd2b260b780b910262fca521c23b067505be02c80430172204c66785f51cf62b240b7862b1ef6142c25e853f0a7644ec12f89f50f562d3c3608b8b1ca626444ad910d15ba03e427f863f15fe290c2014aff87160ec4601416f8086016466785f51ef602e473d805902de2b2605c8e7b00b2010c50c88130bea2bfc4fa862b13ca00cc56490e314412b2629f853b2276097c4ad89f515922e2c4c8840508020c3c1c58c03977626a25c5c25f0d823e2257fc0b9008639ec02c8a19199e17d43158aff14421ab436dc9e50db6286257fc0330a1612f43d590c300ea2b2427d91f315d7386c71944fd89ee300c27e4ac984ce2d3c7908e6f1c3a2c4409d84450099010e05c8813008623663d088978a2a2b2443dc0790fa22a8c64580f9211a38ca021c0b9102a016466785f5123a39ec50d89e7008627dc43d8a2322c2343a43dc9e7169e394c8d4484d816647ec566416f8f562d3c566902b1ca603e41c38add1c8d010e05c8e7b102a333c4098059123a28443158267143615cc2fa816f0a7614fc7ae8043080a0ff412192011f1245820b7c0b9102a39ec02c8ccf123a2844315816f22c2286c2b985f5240105be40a895d13ce286c28584bd0f5601d456691f302de225c426416f8f56099c53e816f10f521fe34383770fb121ee3d78a7d169e01d4105804d205622ec3a680d303fe0cfa426cf19132505be0238add02de451a26bcadd0d82369a222c31102f6077a05cc0b9088a21345108a19199e135c4df86ad186636b2426c44501721e8402c8ccf109a435c77589b714da30cc4e5484d8ea6402226bc0b90a1e20dc773444595fe02e666784d701723b5c6c08a2c84530a1c57540b9979a3b5c66784d7145a1e2405c89bf0fbe1f8c71a8c530d320e2c79240b9979a3b5c4f28a1900b227d45a785f5199e135c50788d9132210cc5168789165624dc47b81c10dce1f7c3f186990d720e2c5c5895b13a6378417c8399109a015443f887b088a137c05c82290cd632ba46ccb0d11b13cb68158b629717099c41e902b080215ac09d8b8a91b33ffc3d58ccf183e37dc0268333150623640434f2593a626a41878267169e20f420183fd027604e40268b8b0066087c25581df0352362a790cb4f1a8d2e5e1318b969a8f099c188883d1ca60ff25a7c4ad169d2e5e1888371107a0ff226bc5f51dae135c5108a190d5a279466786da89af3b5c5168059141e28642b9852b123a2f3466787ab097a)))) (q (q (ReplayFast.packedGroup 6 0x120c7f44fd3897a3f4a7d5c7731f5537263a9900095c31dac6e4490984fa2b82459c07712110fb61f688b29bdb1e8c6f64e5f9076397a6d5c0771b55352e2c88d4a969701dc5a54aaf80ee2aba840c0770f0135e618d8d7890ff20e443f4aab90662aaa75dc5871d7533b61d88cec83871e840e144e58f5e1392610c7ad18412cde3d68b36946f0a4451b507d8e9249aa83bc30b22a141c624c843a948b1ddc52250638f4242027dbc0671f6d2cce3d18b329d1f1dcc7474e758b0239d22b0c83b0ac141863ed9114900b20148384a71881629c225dc22309754166036806f07b5381e33a8e06a09b1a94527503ba4b2268a817c4770d2140960bf92209e0b05e47825021873e2eea80dc2190e39405e0ad8c2ca017492424386508393065c0e450098c522042802c0ab05e20ada661c43319853a561c682791d2917f62fe8c0688f7120c23d871c9fc318244b74af58f422bd45c84c19904a30627dfc06524a13e9e24186969acf161c6b34fa3a3b61a6c5124f8995de26aa7b2c00b22ad3bf62458471095d3ab610c821b05592db60528e8689fb1eac024804b08aa143477f84fc969b00247d148f584fa41a490544ef903230ca194c0650092143422684fc803b00741948ead0c4d11be10c821f08010c8e1db83b90646002c004800d10420052194c01d0652204c02187a70d7a201c3e4877511ea16bc7b243cd897a14541e6401d803a010c23780430652204c7c4801d80860ca42778efd003a3e9c409862b0b5e1e9c5a68f74803b204c5b6882300393e9e77e862500860ca440988f5897a1e9c28584f71c8a23d47c78f750d961bfc7234f758f4e3d943e448f58a1612f43d38aab1f4e1bfc3648e46803b1e9c3ba8c5b11ea007445283c71ea129362568e528db726f441089c08b333e742cc4517942e208450d44ef943228842bd8efd0db618ac4bb80430652204c4fa90e914321e9c2fa85af13ca10cc28b8a4d09dd1b6e0218329102643a42fa8625097a1e9c2858acd0db613dc34c8e451f7d3bf6194881300861e9c31385af1eca3dd47ce87c8865317d40dd83291dfa289c5108fe113c93ff641a91669feb142c27b4fef82fa08927f0ca1921d242d27afc9bf22ce28b254ac3b7077244ea194c1bb00862a54194846e9d771a2c0bb85bc9adf06042de4bf3892e1182480c17f236511be3d3882d0a1e11bc7ce8ebb0e7e13145f9880b120235bc7af4ebb8a1e20b41e64d6f892e13e2314c0651add12961838944865312f454a81bb065218a433a858300861e9c2d785bd094a2b0c32884550a2a398e1a58ad9043e29a607c804c86532a5402183290b5e19d47318a69053111be287882d1d760f32236c46d08dd3f460bd92209f93125c36f4fb38936125c20c80609f3b019403186de9eef20d462d4a959dfa06ec54a90b89eeb142c44b4f658a1629f277fcfff1f6a13da77ec32903763ab62d780430f4e18b425e8e631ffe1c3471984f708aa17c2731c17d1be9383690d924f00bd36b622d8b8c9ae31dd440582431ee933fe45f821507091bd61888171055d0cd61889076865306ec3134323876e0ee47ae41eba2b6225a0ddc0430a7a010c0f5833506520c8c31287a71eca36b467f81bb0f4e160c35e866d0de933fe0f5832313ca286402183351b5a27d421987a71eca26a485e862512ee1b244528ebb0e7a1fa4510857b1cf91bd677f8e0d0c9644ec0ff87ee866b010c29e83348a2f1e9c36488a50f921dd442689a91442065c6b844a98dea286219ac3231432010c0f585af066a28842bd89e50c4a25dc3d38517149a42f425489a895571b2c1db87c8949b1dd447a801d078e44ea47ac775078a007237ad0bd1555145e1918a19008607ac2d78335144215ec4f2862512ee1e9c6d688a521d227d43ba843309df39f44d443358f4e1af44268ab08647010c29e832286531e9c33f84ee864707ac19a851683770c8c0dd86810d1e1bd447a80d30f92201c194911f0e823c1c731432399fe010c3d38f650bea1cf42c285870646326c3f783af149933fe02187a71eca17d43828833037616142c383230fde0f04526c00914991fbe3d383c319fe017219ac0430f4e1fbc19a84ef905613ba19ac0430f4e1fbc7568f650bea06ec19a83231dfa42fc1d783c1078629323f7c6830fde1a3a77ec0431d5a1e9c2c28587066a42fc0304ead8f4e160c35e866d0c9607dc42a4517808614f40f580430f4e070c0f585af00861e9c28b8dad0f922d3637f8b4c9c8f13ec2b78bad823603d48f04b4d8a162b34719856f023641aa426c6bd0cda213228bc0431b5a01dc0f586250b5e1e9c53e85170d1e2d3454a8a1b144625e44f389f7086615ec5b68e7d13552db63d38f76952b01dc54a4b4d8d7a213253ecbad1c66048c83548979f662eb2426c5832226192c24385bc83d7010c0f58f9d008614f45b681eb141e286402187a71eca42f44268833075e2d344fa484d96da010c3d381eb1eca42f450c8a0f109a27d44188b4c909b2db402187a703d60f041e1913b0d9236b44528ebb0e7a1d0442647e98f4e116c7e487e914b9213602183c1078644ec3d382dd1442010c1e083c3227628b450787a71f0629f45d684f718de034c1938333089a0134426817521ee466c0eb82a6909b28b45078a210cba1e2c4c88de1195d0b7622d884c83d7010c0f5882b0f4e) (q (ReplayFast.packedGroup 6 0x16347fb80151176208487840e39f7a1dcc51f8d8f034e1b5c0714a3f98de479400a44e58ee613946a7858d0ba23b8c408847721751396145801a87bb1dcc25e87a709ca36547228a3f0a8a151c1ee91b522da1b0c8b590031aba3c7402f80db1fa536562c084231e7e479c3a74a3f8f4e3eac8f98e451fd2390a1eec4e508361dcc3d385450a8e37ac88f916d22d6162c2c08d4923b60f7402f8015110e2334801860b0fe61f4451f44e58ee612f43d3853d1f560ac46ca86c310220f0c8018fe909ca1e9c27b8ab520c5139680184bd1ffe473c03080db0a02122c24985ed036e098c38b822309c93fa63b9858b2375365629e87730f4e3fa48f442b18f4e3eac3b982b11f360efc14286d71b2a30728f4c7a71f561dcc25e850b159a13dc55a80d91f7a418c88f88c122762d3423080150c2247944168a90a3cb44ec48e8f5d2243208487d50638ee647927f4c4bd0b023cfc2db91210e9e3fa483191e7851a46028f2d1670b1a31ba8f1ca21141e197451651e18c22184c4b451df83561d8a8eed02b0671476e28985151e3a1a34043916aa3b309fc59c836704260cfa7b7c7a71022048c7b7850108223572804c6d72011475e77882dea3a70f1440842f785ee250a545c2871515300e25e87a70a8a1b4c22d82dd0a02163c60151d19c8a352432951cd92aa27bc4dc8e951345472e3d38545162547261db8ce8a38f1f3c05151c5a25610cc3998d409d331b4474c51bd887645aa8b7c6d10ca5363e009800b08761b646c7511f8b1a0a2c005911f0db245ba7d5c3c11f5546ee36b84390bd146e6031805d051a15f28dacba5001546be4ea8397135546a624c849d0bd115f62be8340a34f08dc11985eaa34708e411e85eaa33f27b44d08bbb12a546760fb86730c9534ee0248d3aa337116c3678a9ea327125c2498bf6a323130c2629180a31b45ac5888a970bd5461612186e0a30300b401785eea2e3262413989a0a107420c931516f8f5e17ac0d8814f230a400a8b5c5ef1e2a17a28b3c497092617a28afc5eb093617ba272c21709c9456e3d78a4309ca0a2c02f4fe1895614ec38d826507d23ffc2b74b8197023f844ee515799f61a3a7f0cfe1141145563a0873d03fa2cc28a9cef1068144e64fc89ad227226528a8c0131ba5453e40c8c54a2972ad40fc81ef20c6017a8a3c13b0211450e2c181f71b6e194289ccbbb12bd44de01981e8a25b44842db847700990f6640b8d2884173ffc105422d845a0f62891c4bb067d44862dd82210b6d44665158663142523be02480470d2d22be120865290a322bc477892f10a1229e45388e7124e214288bc4830d2522061e78880a22b09740d481e69f133e244e04f3f8b0e3cfa521ca43067d443e38e8713046e09a2886c6ad0af6182475351058cba2632880c25d03cd43e66c59046984b30944b24f6f8a023dbc27d4bcf806202fa171c2e3179d43de111838899ef087c67b50f588b6453427f47ef9dce002c88f87eea1cf01240238692a1cb160c13f81790ccd438e023818114bd23261ee88c8a18315ec8604df78cee37da640c5bd010e16e260ecd8b001a3dac7468f01190115f673b8202886b1db421a857c8b8b09cc17185c5183943861e1880aa1b7009c0118e86a17f0f0c3f74ee79dce0a3406d8ed28fdf036459b80630a8e1fbc22e8e429dcf1ebc36a81fd1dce163c22e8652992b1f8c3ef838b0d3234e260ec78918391e3e3c787951461229641987a721b6229464a8a95217d436e3d388331016229454a50d783d2079411981be9c53160c71450d58502017a845d08b1349434e4a98a751341434616a90cf85ae431e14480b29f1327547c4897896ab20f412f866d0d821c522e2c5c516a94306300888c9ec30edc7b050bf8d96202285ac38b16152306004800d00162302852c5830cda444a147c01100260a3a7ddc7a70eea3eec4054abb8f562aea6c3c6751b0d3a5e74b81888e0f1c1438347fd82561ff242dc28b10b538be40f8e2e969320645a450638f5e460278cc7551e313e8e3738fa285a711741694bf78eee2fda76bc7a51dad3b263cf8ec892130da44844b9ba0c62e6a5d0c837160923f641d88fd174229aa056c76d056e02bc05690a495772aec0264e378b0638da594c769165103763b380dc9b0f1eb46c350078f56401a74bc8911d2d3fb63ba8fec95ef1da457b48f5861623d2383c4bb0e0d35ce3b68d72978301dc5e04f6984fe3da25e8c28b17a132ae6559078a15b01dc88c50ab80c649125b4c07716d12b9640c8ae49ef344c48c647fd80c61ff275fc63f1ef1216e0ff885a981f01dc75f4b8b8ee2303a2aec55d17151fa62a287e886470c8c1034cf98eae33e2671c76919c52d263ab8b4899ef1eb467b4e438f5e390a2d3c04b0b4d42a603b90e0a14f0a2c87c50a18f56428284cc57b2131082e3d6820aa12f182c84b4fb58f563ed27c8c83d1f21425603b880e96af01dc5ab4d4380ee350a792c8351e49135e02384d69b5b1eac6d64ee78daa3b9a2c9c5430b25111613084449f4717047d1489391262ad2169c58f05a5423e3d691d29d4b1ddc7524df78f5e37da452c7a7114931be3d38c6e96471eb459147f58d0e1fd2198c33100e92ae63ba8ab89db71dcc76d40798f3e01e2846c7af214d2fde2c68bf6a0671dd48195087861e4252800c5f9211d24b63ba892c9fd3) (ReplayFast.packedGroup 6 0x12f43d3850b159a297403a84f708aa06f435e88310376300c403873d0b322f843f7c66d1c1a2e5a2ccd19d10a906f6061853d0a1601d43d38acd011e12f460e85990fde0074449850b0fde12f43d380c30b0646fc29e84f708aa01d452e8acd112e06f436a832a837b12f4061850b14ba1e9c29e84f708aa12bc03a82dd011e00240058f571c8e351441a81bc8657160c7068db70b6a034486a832a8fdf030c3d384bd0a7a13dc22a8855183e19e471b4599983a030c29e850b00ea1e9c566808f097a166400e87ef11273bfc06b867916d601723f7c0c3097a142c52e87ef0daa044c5a5888a8fdf1e9c25e853d0a16023c16e91310186297435288a51eae1dd48e945998a7a0b7489880c30a1601d425e8a5d0f4e2b340478ee7112603643f785991eae044c6258014983b023c51a853d05ba42a2601c07509ee13ec22a80cd15ba48525f0c4bd00ea47cc44b4b9d8c2243ea5cbc5b9090e192a575c1811be92b26369845b153e300a53ec4bd15d522964ef8a171316268c30b8842900320bc5ce4599983a1dd474643958c0a1e0a0dfc5ff1085030e29e80c31026023c0df8599072a44d22ccc7a7097a142c27b8acd1556166400e8be08b332aac28587a7097a13dc56683af1aae03643e4927d1f7a1b245f9800b1c66012c1018ea31c350e5629e850b0186204c0df87a7159a12f427b83cd011e16641ca906b14fa145c85c85f19042278c4ac8f19131d06fe3d384bd0a7a142c27b8acd0186204c1e6808f2356365470f84ad095600742308c8d0026105c7ba86cb0df21c0c7de80cd0246013440580330eea38cc2db81bf1c3624742f8919902f6078a2f8cd230792151e5309080879341144e640c38f4e12f429e850b09ee2b3404780c3106a3ddc1e489e5144228644fa89a90af62af451381bb114a2aac6c78ac90d9248cc400912b1c8e38cc6378977095a2e5c2f843c9818620d43d384bd0a7a142c27b8acd011e0f240dd8aab0a8e2f8656486c924662eb47238897095a1c0c06683b9009a10041b88c6e959320d43d384bd0a1613dc7ba87c91fc232322a3c8350f4e0ebc06c80d324fa151a1e4c7a70a7a030c7bb8835097a142c27b82dd159a023c2cc839520d60f2453ec89708e6416c9198c8d1ca6201c2458c9d07ce15ba352cd4521f50e5641a87a7097a142c27b8acd075e036c6ab87c920b6125c36f84d5229608dc19c835f238d030e3d3853d159a030c16e808f072a27945108a19145a27d44e9878b157a289c4188e1f1f7626fc4d4834704f20e3418f43958f4e12f429e850b09ee0b740478be1003a0e5435288311b2a12b42558c8d08c22a0c53e8417009a202c8718775123a2922352d0b915922714352894c959342e43a88b71139a2554352c30722e90e563d384bd0a7a142c27b8acd072a36542558c8d1c790e5629e82dd2262023c1ca89c524e6260a1cad12f16e22b248ba405b886602ac6a08dcd00b61ccc39b84b70d4a172c7498395150d2f86047853d05ba387c5f090b904fe1e9c25e850b09ee39641b38e430eea3e6c7ec8fc89cb3023c29e82dd1c3e2f8485c87a7159a3bc413f80d301b212f428584f7009a113472187751f360efc7f54e438ea2292270fc7a7159a036425e850b09ee20c46ca84ad095611847de83c11c3d365641887a7159a142c08ac1150add2f8625e853d0a161e9c56684f701b22f847218d9497c31dd41428f9b077e125c78a82d717c20c62721ca3922e93666302917e9b2b14f416e9131011e49b26c7c8a50e8220cc55587a7075e1f243648d989a4f09846934d5d84c605ec0f44c6f897a1e9c575caeb09f5151e3e4880b0a8e1cf48964b6b8b0e05dc2dc4a618bf218144ee454780ee1b243658f73169a17e47ab43dd84c607a41108716879344c47c383c914ae2dac4c543c9942e278c514860521e10ac617d877e8147332c72c408f897a1e9c047850b0a7a2b3452e80750fd6048c21d8b11113d023e1588773097a1e9c29e808f014616043a783c90a160b741ee84f687931dcc3d386c3100e20442a385eb10660b341e443dd8b02459c64685b721ce44b2051c08f0a7a0ac43b984bd0f4e142c56682dd09ee391453e880b1022204c41888350d321b5c88d889701ae24740518b8321521392051c0a307ba10442f781ad1ebe2926691877e947f185c4ee43c98ee6204480483c90b164632306cdaf0efd0f263b988110792402411f843b0bd9151e3b980651edd15163068a0e87bb028c524805c81c728a43058a108147162c2c6805c811f142c07185af0f4e1dcc25e85810e9e188430f85f50a7a0ac427b84fb011e29f444b8e331016204406688130d320f7402e8451009a0b742c980a3030216f432a8bc109cb289c4bb8c0913a50f76009814b17e611dc2de40e38a7a1dcc3d380e30d8640f2071c50b01c507ae8628a2881c717d429e82b1097a1e9c27b84fb05ba446c48e81eb01c6204c41a90fb1ebd0b7641683cc81c718bc2fa87730f4e472c403880b0ba2048c00480e283d71e9c03181ea85631dcc3d382b10b121b3477383dd05ba1fac1e18f4e87bb1dcc2a285471e9d0ac615887a70d861dcc29e903c85631dcc25e87a70a7a0ac42c08f3f0a161e9c3b984bd0e9e09fc1468a6109f638cc06980a285630f74317853d05621e9c7d585f5097a142c56684f7156a03647de84e501c6))) (q (q (ReplayFast.packedGroup 6 0x2f5e0058009001a005489d80e51eba2316410816090e319f4837801d124a12cc7b58d8b000e3a34438862311823d5c21991d290e319f4837801d124a12cc7b58d8b000e3a3489d800b001a0024017888b0156230484a8f570d8617b2436c81b14ad19f6005800d0012473c438867d10d90596311816490e344ec005800d001200bc0148d8b096647348e3881b102a3d9445d862304ce110477580e50bde2ea44628871022615c4746875517ad47362978793001a002c00491e911760114462913b00ee002c0068009005e30148e686231ec947a60b0913aa39f23047ab91cf0cfb44ec33e8d8111e305847ae467da27600340058009103620547b288f111750a6e3ce88fc82630a6c33e4119818a04c41c88531015204628f3c92523cb1e4c82e51db876a0b528e9cd411115473e63f89249597147c03c48f59b8e147c111829891070b845fe47c3904645fa0b0c751001a002c00480291b1645d487d82e10bea05847a891cf060a0bec7ab8883022617e40f2817f1699058687d85f505c2003400580090052362c0b08f5714ae181c7b28acb110505862fa82e1001a002c00480291ed6362c47a88832122079400a87c302c2044c1748f2911a123d6006800b001236ac179811311a21ddc47a51cf801a002c004917516120c1417d88d10eee2b1a8e6cd8b18aa1f7c7ab86990bd9472e02e806100be2074411906f11762fb633f8bec9a6b20e469a51c78e7620747a8800d0016002440d88151eca29b445d51b5932620844c7433d88f211fc2b74337867a1d1c19b519f84fa3f8a652cca5138209e44d54fd79fae17ba8ccc9af104e208c4de8ba113813ade3a0873f01423ada8b4c30912bd456625f842309aa12ec2de514b8c264202897c3111ded23260c588c89247248c00e893ea25b20ec69f8b8702f62cfa892c78d135a00744cf505d8a5e2ca260ac7a51829380e21d904100ce41726bcce031af248926cdcd9b135535de6bb8a30a23f27ec502865d13fd446e256910ea0bb1b1482e4b93a34e2e4a86ac76b0fc1431626384d122b124b60d4892c9ecf39dc7b3833a99ab335491287e0a17f1e443c989fea177490c02650b9904e2ff233ec7d50cfa2e1a02dc76f00b5418e0c0804ca0b71cec3a180130863051c542442d885a10c4422501d8f461f4c80e87d0a08b459c23048af9c0a22ba81ec1e703ca09840c450098b022c6c52283b3152d3ff63a5874d08313fde222804c808700740214ff38356096c0f34feb942228a4516860b215123b672988ed00993f863a3874319b206b47ad459f82b6402c2b8859e9fb33a045d0825680b7180402d4fc984fe0aa478480a1044201327dec1510e8e1d043a6874b22be17ac36886351c42002a7ddcdc70532040c5714af589a203dc70d886115e93eae17a8bfc9f5326543058aae821b043c08682b69b0320ec6c04fa185da256a6a8c6731aa21c527c3c1810b7131e63b98c789ecb00347b24ac79ed6362c5634f7b8c4237922e1c0ab0572170c26e4f758c0e3a9a7b9c65f0cc200ea7b7c775077e202a462c00d0012002c4624f5f92ce0c244a54f4f944234045134f4380ee171a792c2f30c0e420277fc6cb18951a0e34187169df3160430f85e89dcf069c76d4885910a26aa771c83324f539660a781b69c8f01dc5118a290bfe32a271bc58d1835084e10982029c3f06b43b14e17871a3d0a706c6170c3225a26fac545144e28fe506861113c5151651f854513c937662fc87649b7716047d44a3f8c1628fa6cacc8d2259363e52f817d009928ee1778a3a8f331e646dd4d578b022d02563c113158e2eca655c6751bb2381a637c3fd080640ac729822301fe0e1a625c7751ef5307653089df17c318445044bad94ea256a5cbc57517ad1dc613c87710e712c7e1258978949742cc52540a38faa028c3e84ac9a2da374a52ecd4513be185c50b4a3981a2385a49ecbe91311233610186ee914b3c3c8bf48978eea0f140d7828705bd224e4858e61120d1fbe8e689cc8fd312ec7f947a794222c7c50d478b93ee25744c989ab060224f22ccca371472264229ecafb13150f369308fa112890e0e4c889bf003e28b2198cf9d02462042195c1791df10c8e3c5913c85bb264c42189aa837b16046a741bb93420e0c8cf40d7931e182c4c440c38ea6023e30590fa803b030c00e86bd037a06ec29e84bd0f4e142c56684fd1062297403a8c03100e3dd489d873d23e619b4706401d837a14f406184bd0f4e13f428582dd14ba12bc00e88132356391c1db86d50f910076285808f0a7a06f400e81bb018612f43d3832301ae14f406184bd037a13f42858a5d095e1e9c19180631c8e20d40dd808f21d20b7451689e51432289c30089bf141e247433191688647030c29e84bd037a13f42858a5d095e06ec16e8a2d0f4e2b3403a89bf22761b541918583112e383419586551b6e44c44988f2513a50c8e0dd84bd0186142c3d3853d05ba28b403a8a27037a26fc507891d23e6198c7fe8f7481af01d427b84fb08aa033406b804d1b6e2dac46641bd8376030c7738ac9217e44ea0ddc53d0186023c25e87a70376204c0de86bd0f92201c39e87e90b32007427e8f750662142c56691f3224a1fba0dec53d0376204c1e680c3097a1e9c8d5850b159a297427b832308aa32ac3e484af0e821b542b78f2d175906ee29e80c3011e) (ReplayFast.packedGroup 6 0x2f0c4d689d705de2a765188c4113f105965e189ad0c461aec12b8a2f153a099c12e89d705de059400384ab203a1c4a0b2ca9d04c61aec3118e4f178626b4517826713ae0bbc12b85891b4a05942f5873f0e763d8c324901d8cda19bc7b5c91d0efd393e33884ad0e2536965e189ad145e2a7413389d705de098c12386230d76095c2c48da51c9e19bc5c3864b0c921c4c3ec8e0508e2409a727ca2f135a275c5848a309b4b275c4d6879f0f5a28c46d289c2953b188c35d8257145e1c54336866f123a19b4509889193d2184459389f884af1624409825720f239ec35d862304ce3c4467e871b0cda2b7433984ab0276393c0b285eb0e7610ec0098411153a3dac003823b15e200cc44881e29ed7018c7b282009c9f095c83c8e7b0d7628bc40986231e2219b456e813b04ce1c6c255867319fa2f0c0c681ab000e3d944e18e05203a12ec0818e4f0e7e1cec8e884d49c9f1aec3118f1115ba040c25d81a70ce6099c67e813b0e3612ac0d580071eca16242f48f6b1c9e45b426a501d935a099c03b8e1d080245f485a4f6b8b123ee48c88f629ecb40ac1d684009ec73ed47dc4257902616243cf82570d76188c6a88b8700f1095e517804504ad2f0e3bb81ad0c462f0a363c6c70d8a001a7aec83b14d60ffa5e1c58917853d5e2c487ad1a2d3d4641a91c89d0308441354d7981420132675c75122fd074e0e989c6972f18448bf41d383a62e5c3a889d50f461e843ce8d7913922ba44eb4b979492074e4a589c51d021ea44d7879d235600744e487a503a626043aa899904e6348c39d874300ee271c5cb80ab096642544e589cd0c3e1b0c67585ea9d03252c0e989811332095c7408eeb1af22eec4e34b97803a27244e384b3172e273a0e9c1d304ae3a047758d79135e252c4cc82791a463a4c4e34e8d828e06da0e9c9c51026348c3ce89d523561d440e989671b47187484041d3938a1cec3a387431b4617d430886051396273461c8fe30d863b6c0e985e90e3610248204da38f3a27543a88d232101362e10f8df29a93272c3a98d0f8c224202001c79d000635248df4bb3970e2cca5bccfff1a1d24e601180251272233a117c7df045e1f8a5a6c0070a823d8a582c7a3203a2b8c292836f0fa923c62c186750f3e1f442db847f88fe2d6a462c6e90dd60f6a460c3c7000d22ee3cf87d50a4a368a443c64d117e1c6420b84ab08bd19f686989ec82c318a4404849d1015044e03383d081cb0e2c574401581422182004ca85082617ba003c0090016003489d80e520de0584003801500523d444138b04805300a45a6800b001a002401788bb01ca0a6c837402f801a00240058007002a231489d402981ca41bc0058009001a001c00a91cd02c2044c89d400781ca41bc005800d001200bc0148f570ee605840038bb322761b0c4608ef90c3a221c089c753210103960038bb32276002c00680090fb623c48e38815103a22ec7a8867d01ca044c17f8d8b16f2452c4434d8ba27623c440d8f65238e00a47ab800b001a002401785890d76498a5bcc0291eae1604005800d001200bc841861f23292d86309870091e344ec4788007176644ec006800b00122d847a880e51b56044a5b0c007176644ec1828b05800e2ecc89d8b5f118100a689d8007176623447a883050c0e00a4562906e91a3001c5d9913b0c0e003400580090cfa234445d80e502262b1e17f908091a319f4014906f000e2ecc89d8607102a43ea445c07716c105860038bb322763dac006800b1b16002418281611ea12206416829917ba1f4a014c029227623c40148007176644ec303888116f23d42440c00d0012002c00d879d000e2ecc89d8f6b0cfa20bc5eb80151d6223441da8fec8053001c5d9913b0c0e3dac006800b1b1600240148f510cfa42040b0c2e105e6476c4684029800e2ecc89d800d001600241ea8305104622ec3ce8ac7155e044a003d13b0016003400480071ea205845a680291046209c45d851f23963d921cac7731e7500a60148b0515f644ea014c02920de0074492913b022622047468f5d072a1dcc7ab9051111612cc055909511813d76014906f000e3d4489d800d001600244118ac70f3a22ea1cacd8b00160034004802f02c22d3479d8f57160a44ec1ca88c09e7718842c085ee910300a483781c111012c16014906f000e3d440e0913b001a002c00482ef05f63cea0b0c0071ea244ec58281609e7722044684b05a2761d4c005800d001200a483780071ea22c1400a8827239a43ea136c21d04d92c16014906f0f3a20ac5828113000e3d4489d82fb22762304780c611155d2b1e7a8913b001a002c0048823104e22ec5d08f6482c305847ae48818eea2b1a098c131203905864118160805344ec0038f51103a1f6c006800b0012058445d802905de1dfc3c191cf0ea61d542fa8b4d022605fc70386e51c4e1b82014c00b001a002489d80071ea220740b088bb0fb600a47b588d11e7622047808f291eae3bac828801521f2010c8f351cf80160034004913b005e362c3c185f50bda3d5c30288c09e7744ec170830d1e761dfa5ebc79d14d9001e003905090e30bd4840467da276003400580090ea21d5445d80e50225001e89d800d001600247b58d8b0cfa41bc0038e8d10e200545eb811305d22abc8e6d13b00160034004802f1b1617d430585ff169a3d5c2c087730bdd)) (q (ReplayFast.packedGroup 6 0x41a613e90ea9faf3f5c2f4506586ea414e41d87d8a0a3092c18183d6a07b1504003501d903e30ca7fec21904d12f9e2c08be69fcb0a04141805c9f933f941bd837d15c63f227f2c79d105a3e7a7efc837170e443c3ec84ad1bd13f265c382989f3f1f4c3ea868b170d026e04d805c9f271a2c7c34f218a823c827b1c0a51eb13ca61ff8405046a09aa790c543000d0c7e3938721063d3b6638f8c7082ab1ebc8ad8a4302aa0a36146805c962b10ec8208b149bff12640948006953b3b646ff8a9d07ba28bc1708a1319b326543ad8d0f13d10f760d6862319b23ca40938f5b20ca16342f6904100660f740c481e4953b06b4311830d1fc228bc4af8a9d0066424254ec9d7060e2e847ec8a9c9db306b4311858b1db20c3413e8f5b1fb93b664f480131426265479089d7145e184476c4f21835a188c187803320793b663ad82fb21013b26009858d15093abe53884970c953a668af85ef150a45b48a846bf8d7e1b040034e219f6a3882089c0650225395613f833e9c9f3f545be4e1d89763bb2705c7450e92192c24b86509c13192c329847708bd38061878aec9bf71eb41dd8ed89b4b019403383ce97bb3b245ee88ba82c7058c19d4d7f867e0ce409183d09a0f0e5c5744c5387860f040034bd386761cac07d804c9757027402e4ab580ea2ad402e4acf89862b3a05cc7ad03fe02e25bec83d1e4123461dc83b711a12dd641887450e7e3e7a5a0c3e120a52b965168a2f13a62b944df4a558b7216dc0c08bd2947f41e48bf486784420612417d1a922d500f6310803c83c307844fd468d834e056233dc3ad067118f636785df8da2001a2edc3ad000d175e2f5915f0dc117564af82f51359151626284c300b913264d3846385ea256222ccda90fbd07863058a00807b16047f140158622195400a801b090211dc23e84831872116401e8685128219ec1ba82a702e201742c584bf083200cc21c806103c23fcc003883b02723e4c1ff41e188520c441ba82a702b617d40ec912d14aa20ec1fe838b03c2284c9158e0083c307844f689f51bf631420f0ccd303c2341c501881b14010cd634e8a2683c32dd457489fb13fe017e4948a00807b005400d84810906116461c84770622017c1af8335034e05c42c682ab02b20784346863d099229bc213874f0eee00f20f0c62304ce078222cc09f0982135219ac05f06be005400d84811872120c23b831100ba162c25f8419066a10e4152803300c211643118eae88b31a34537803d084f1eac90c40618eee41a47ee403da0f200f45ba405f802a006c2408c3908ee0c4415482a7013e05c402e858b097e106403084390bb617d431181d90e9e1a343d687a50f5641e4213800702720fec1d9805e884f41e4676805fa1522dd202ec05d00bd018600a84bf0036120461c831108ee162c241841900663fcc21c80071c3a1a34537907900c21ddc7058427145e257c51889ad13f20bd46204427807a256c50189a913ea0f4e0558f58807b00f4854407390ce04ca030c68d14de41e448e874f0f5a3f843d58b7500b343ec01ec545147d006e1888da11ca642ea00ac3110e961d041408283002a46041e9801b007a108c2408e8911da0a745a0403d803600541e9874d062230e43468267007a120c26a829d226d00f600d801507a630e43468e89062201340198d5c803700541e9874105060a043a591810e8e0c44536801b187201643488221007901662418058807b1754348401b8622108c2408ccb0d2208845a040158e8e0c443118621003612040308015199613444764015802a00f2030c6210902109c311868d1c1201cc2ec80330889006e310862305060a043a387410e9a1d2c00d804b08ee120c26a829d0066016434684591ffa470402fc06100be001a22cc6210c461a3418885df0bae077c12d8e5480b31d1c016c83b1659006e3108623050609f413f82810622394c016868d0d22006c1308033088a177c2ec8ffd00b211646c0846288b33f0441d83fc80b31d043a6874b003a20bc2318d7f18b100b631086230bea0a0c14087470e8200f40508861009a00cc48e84450356177c01680591ffa1164003859304fa41e413f90fb16eb28bc50189a9137e1bd64fa852f18a50f4e01e829d05021d040508861013e1624188918116820f4c37a4b4189021bd602685d580662dd21e9c7410b123a643a6804b08ee395420c85e70066079201ec58907a61bd419a87411d3200f47f285d4866b0c4415483350976218e24084d48deb1cfc3a684c1097e45740b891808bab0c447ef8dd1066a1a5c35d8e54807b0f4c1888fdf0b121e7c33a8861007a19ec5c38b7d055e327437a8fc90e9a0a0c00d848709aa10248e885ef0d9e073478a81350212048c1fd43d386223f7c4318da50baa2004430803d0cf62e1c83b82af02123f240ec83fb02460f4a2eac8630c42188c1888fdf0b123e9c34b8bab09021b3c31985d509aa001c6aa874d097e45740b8805c90c7188431183111fbe162403386d10356218c7d386970902135439f84bf1681218e7ef8589007a19ec5c38b7d193a1d342f9886309a9369609c8311000e1b3c5d5879f10c200f41f68b7d01ea1bd461d8283003611645e44bab8c42188c1888fdf0b123e9c34b8e550902457426a81710e7e130425f8baa98071eac06684fe84af1eac6014165945e095c0b2883d106e) (ReplayFast.packedGroup 6 0x3f825b9ca27137e1ea43d687af145e28845018b4d94fa27d2318ca190e761d0c2fa861b1e9a17ba2e9c5d30366037c3a745c58eb239e2191c76f0b890bb6318832281130074044405b85da016a57ac51515e9232600e88c88f1701dc3c54a67803a299a59ac79121f12c8e3a8914a866304941984b1f90462da2566c01d200d2aee3038dce94fb1da47774a5781aa46e251ccc4f0465044e1408112946f1aec7ab487b8ed22faa40fc51f1f7513061428dfa85131b3460a40df897e0a2204fc28701bd017604f805c819f033c02e40c98192017206ac0d500b9036e06d805c8123024402e428989820172042c08500b9037e144805c811b023402e407b80f60172008c01101bd003e00780de8167003c059478f92ba25e483a89e68e1b0c1c4ae46a580ee319a31bc6750cda28b450d89f712ba18dc10385af135619d40058a05096602ac27646378cea19b45148a1b1b6e19dc516895d0bfe24d452b8bc113aa44c40508dd08a7b1e9441a853c8b5f204c83c8ed70f4a316a29eced718b513b684a89e6898b08cc62f428381fe03d405c40b5a35e28c2045c08b016906be85e903b24de136c5df80ab129905563d28ed7078e2d32089c17902b103466aa8d6100b9027629084d4812710148e483fe801719d400e81050cda195483c8093070619e47ff84bd21860b240038675012644c43368db70f5604140058155098a00cc021801d20f2044c02e80d1013a2b3426a85550aae16d451c8381035e129c14190871bad0a0e17090d71b3906be52b853c822719e47ff84bd21860b2400380930cda19d400584c500860074089814b09d9044e6db86791ffe12f486182830592001c3d585830e9e044c0d744ed806641e414384ed16e60c4c12d901089db38345e042c99ffe1eac71042838c7e300c3e540938cf204140aa84bd0016010c7ff87ab003a36dc33b8583150602842da809300ba0a047828d67055a1de407c82c910f613fa049c0a1097a007406882831aaa3c0c04982cb0ef1131600e90791452289c50b82f78ea21a92146c0d100b906c63c78d63138106be0fd800f003a002c66786750cda41e408285830ef206bc0ac817922623de4888801d2306018c05981b107620bdc8ba41b185aa0b84620411382e6496a005c28d0cf23ffc3d58db70b0612f486181b11806044c00541b18cf23ffc25e90c31b6e0a3400987ab0b063ed431f8635001606c42628a8314fa41c46ab85ed0e8216c40ac44c58b0616bc2da8fbd02b10a3633c8fff020a1eac6db8583097a430c0aa805d01a2027427f8acd1c663ed431a90710b5e001c64291bd1afa1d040494155897a1eac22e842316f1044e3e5916e820b044c0828db701a6007433c86750cda160c83c8fff0a7e14ec00381fd098a13b422e863504662cc46fd908d162205545158a2f132a26b414680b780ba02dc049428da14e05cc421861912f50556089853f0a7636dc06986791ffe001c262845d046607f42c1863516622c4433b815520560d0c8468dfb09da00748a081050cea19b483c852b051a28a44c989ab13aa28dc05b809300ba429c0b98b1f103d13163d58491227e13fa248cb3720da2a7a146c7ab08ba18fc1198b350681044e6db80d30f5619e438641059b6e034c3d586790cee3c1c08980b90c7e04142808acf098a0172082c679022618dc6db80d30cee3c1c05c87ab04fe290c00e8d1b000e453408290f50932317c6598b23236e3a342d885ed0ef1044e2c18df71c2504162c1827f003a45342488c5f0cee36dc7838c1f1576041464e82c5022508ce145828c82030ea43d183651a7e04043e94083a39a394c1b8877505ae2c841fa82330d6a3c8462d8fdd045207343e4833d0e861d143d28f9d1e2a3ecc04182aaa39b1dd416b83fd04660a9c0e690348203120c1ff83fd020208740264ac180ee184c5604bef99a22fba8e5c375002a1f4a8e4c2352069471e00a8f7a98bb09fc62e4fcb94521e347e5801d1401305e2598c16a3831e8c098519586e60fea8c0c12b231931ce3a58c732301464636385eca303162c2c6805ca2f301246658b90a2d7040c10f82a506fd33a66748f20a2bb35ec8ae8a2286df0f047904089850a0efc7b78809093a3e7436f8fed047a1bbc1a0836f0112037a85fd0bf144a1e5c5034e0b83fe1d343a481590b62382a40fc397103e0f5a17bd16b12960bdc4a2516ba2d60bf417c8966a2d726041818960a2bb1e5c5024d5f8da61b540034cc3a17e1f7a56fc77315bd250e66189428ac70b6416b8d5f001e06e21bbc56306ed2c3e5878404a2b71ccc25989db12da267c89589fca2a32674259899e910f085410d88868f3312cc3cc513b80ca018c372512d95123b0c77f88c09de7024c02e4ec39de63c847614c59901204ac62c4c25984a25fa887c3b9080102c64e18275132900ae058802a97f72fec4dd879b13fd43e61cf9178984725f44d08c2312c511fe23f87d0a17709041198714a16b09f41da877505ae42d479087c920be1b2478a81b90272051c20190ed0e0614742b750b59556155c81e50939dfe316a841c21d170d41de12f83b708050fde38b83f70e2525ce4b9865d12dd2f4e24184bb17a5375e6eb89609f2f1cec19c437786ee2e1a694c6991a510dde1bb8f96a07b097c8494c5b8eea316c2c9903c88d7147c2354f178b123c5a5a7c79f169d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e446f4804d1fca1d0c3ec81811f260a9c40985f505c21e0c4e94529936613542128423172237a44e28fe511421f6415682e1102605fc4e98b5f12cd134e2948b8715c6060426982ad0e963f9475dc4230b79134e5c381810a522b8c26985bd1d7621c2781c04b0d123d2a777c7a906813b163d783409cf319fc5594e63904642b272ecf2121c2001a6e8c17d03c51a9e353904c97c702445f147578eae3d521b7c7a9176e0dbc4034c4b900e312c7904dcf8f3a0afc62c8c4b000d366e09c80069aef45b45c74d599f4a27ca686c7a9050a454c7f649dd8812374a32ecf811aa917de09c83ff08060dc413544db806217da1ccc65d13b902a625985310152136a116c399045919764b987b323c62f8432e918f0f6b208c854465d8f66478c32e8a610f661ed485449e18a0e343232ec9730cb91ed63d991e312e627847878dd10f6a42024f0c7b323c620546bb801d223e204c6ac86551cba4694555852b0ab6278484384b31b3629d46e74e5d8caa35643d991e3102a35dc1338b530f6a204c4b9802f02720ee420182e113ba2f848404b5389562d4a5dac31104ce0ed48498ced0eea09f45da8d5505ae04e48254e33861642d24b9c7b312e6478a6fbc8310f52326c790880692e737dc4b9918f0f662c246cd4df78f66356471986c31aee20547318e5d12e6366c32a883d027239e4133871d095a45d417082e9080a394c6fb4e798f6638cc6ac86c31aee20546e891749c6739747194e218a863882731ce5d1ab219547094e5d9ab21ecc3118dd10bea368e3a8908092e7356432a87b313ba398c6d18d771cf225cc3118ee904ce3b742c58cc092e725cc6e88e5c9cf33b146d1c7b31b460ed48c791e3104639e48ba4da39ab2368c4188ade9b4727743d991e3123a398c6ac87431dd2368a76ec623035a17b272ece5d23c5398e3d98d590d8635dc73191e29d8b463c3d991e31cf235dc747c81922e939e61838dce9ccb1b1c58885ec9cc720543d991751ba206b43d98dd105c235646e78033060e42448c74be194c22f825a9c83316a5285638a8d2f0dc91976504865d142938ce3d986551ab2478c4ee891d107a3c446d1cdd11b4625ca709c83d0d8e3b747094e218772417a709c6c7005e097c38a49e193e219744f649dd93c219744ee4dfb87620ecc003477b84fa1dea6f2c0670d9235526e8cde51b9e37444b94df7a20a26226f2c97912ba374618491e29b9f255c32e89529acf20f472983ff07fa04ec132804c9aab3c843e44d1f85e62b02655c8330d860ebc68f4c5b8ee61b0c30f8df3106636ec85d8e8c984b3094090800e984b09bc0908010976b20d45da4c1f8272443a565c837159530563cf8a6c97ff1d5487d4bfb9eb60b5a589c62310d514ce29983990fc52ade41191749377049c05949979ad201724b2c147030517de84c85f689c302942704949a33e240478288718b0a01722fbc43309661db426e8ab701522ab22a8c9bf12ca2f5c4de879d11fa26dc4a48e8f137220b41db806300ce26ec32b85f710e2265c3ba8c4b1e2a2c4c2a887d507e2433c8ed4b13a10e2bcc612487192ca252474788708bef1e744b288fd12923a3c5eb89bd1eee17dc4cb49498f3a25944168c5b132e2c4c4df887197ae26f43ce88fd0bef25244db8753137217dc4384b139e421dcc58985931f8926be30b917e92cb26c44df89af0a3e0a645fd897f0eaa0bec5ff867f136e18444b290fa97ff26bc57a89bc97f726fc3ce8ba123323f244de80c3136d2bd6413877e89fb145427e8ad9983e2fea28ac9c1036200746a944fd8a3e1e1c27e89c3105a14543e844fd937e2b6441b84fc95b314543c38da90a1e1f4228ac045137e1e1c28a8887138619bc27e48878eea305228ac675136e26fc4cb8d550cde26f485c89ae80f3007433786bd00f214945c38523110e22ea27ec795137a206c3ed91451b5241843c384bd0a2a2ffc3e88ad909fa160c65584250aaa398a27ec5150fa2062c02289af097a26dc30584fd084e359c22a82fb15e913f628a84bd19ea155427e4d67884e2da422a8af5972225fa56cc515097a3b142aa856915ea2b625ffc045135e002c4db8bff129135561778045135d1226244822b10b1346e7f282ac998f0ed418783fc993b2c9433f8a6b1be61f640be8b86936740b40bc80de92cb00744da881312920f541838c67132e147c14c867f136e26cc8d884b3158226c44b2909502c226e2633c79d0eea44b2627c399198d31363109009162d307e00e9144982b20b40aa8ed716e73c8440541618f3a1dcc63286230d862b7c0b08c591e4246045888c990b1641042f6419f90ea067a3b8d0fd224d1a362c5858d182118ce6db8a5489371d1c3a181730d190e0e09c856e86370e0c24d8a2f0f3a1e945b9831b0c6628643b88e648ff700546f247718bea289c4f2861b182a25da319ca270c6318044f2438393ea289c24d8a2f0f3a28b43d28a210cb217d45b9831b141e28d45ca891d0aea18c44d48fe1061a0e0a318c01d140612cc5b987870ee1126e3ed85f5144e1cec3a387450e8627946fa86010c3628644bb8c1f16363d34318849b150a45b42088c4d0c66175c8c287fa983f1f6c8a08b73144e26a41cf8c1f13ea1eac5748a02983f30dc5104c158e8e1d0c0bf8c391bca134421282ad0f8a088c3494beb805603247794b79861e) (q (ReplayFast.packedGroup 6 0x135420d859e810f05943058a2a80eb01d44ca8a2f13f2257c1808c4080eb021c199850b05a6082c3d58075013605ec80584551ca604d204dc50b066601d42a288ad010e0c4416987ab119241bc0d184551ca60abc945809b009901d604383330a16082c0b882d31fca01d416481f080eb14fc03a41f1a436364483740878666142c10587b3145e25ec0438a2b0c32191c4ca81f100860ca4213825722d228fa213c2d31fca1ecc51587ab145e15c43a485830b22430c50988c920de1794213809b08aa0134729928b0dc7056c84b45e598360b8451f432983e22874517820b12f6021c51586190c8e265428583330ea23efc16486e31e2a179419485830b221904758842722f626b2194c1f1010e082c199850b145e25ec51586190c8e26547df82c90dc608dc11e82d31fca2b3422a8e53065208946c88134865328bc105897b010e28ac30c8647132a07c4199850b1f7e0b2456684551ca61b8c11b823d04863c5402182d3100a0ca4509872b02690ca60ad81f1010e28bc5158329143920167298a2f0226309c509804d0276220c8ca45e5847a28bc3a4854520fa044c0ad8a13065315cc84b42c985a63f943d5845b218614ec27c8749065241ac805918683e30ccc28582d3145e25ec0438a2b0c32191c4ca8fe50f56162469581f10da2001c29f8805097a0b2446484fb02ea048409181590bca28bc51586190c8e26543a88ad7180226b2402c3331a5607c436880070a7e142c3d58645216107c61998d2b0b1228bc4bd80871456186432389950a160b4c3d5864919ba115472988050e7e2154464906f03e204d2464d24d0a7e13ea42acdf905921f2a402c5890f5633741698fe50e9e15140a4814f1902353212bc7ab0c9211547298cdd05a616e43958149026b013404d8134810f25ec1998a2f100a162435d8cdd010e265456186470bea16e46cb4087900a162419986bb19ba34ac28580871bf207c42a280070a7e095a043c8050b120ccc3d586bb0c9211542858087214104d61469146810f2a0c0508087026a384a402ca2f0ea228744bd8a2f0c0e3ed44af4135809a394c066813502111cae2c18f868c8f1d44865463b84fa3c4a31ccfe500350cce199800b142628bc0b287b321510cce517800b142628ac193c60b22c9082e3d58647145e232432a800b1426082c3a6828504fe08cc8be845d064e140c27f80d315ba2ff451543279e5e28ba105c8c90f56082c3a4858f0b2218e431d80db224613fa105c8c90caa1eac3238a2f0ea2082c0fe83ab19de0ce2105c8c90f560c9c2a2820b17a63cb455a845509fe2ebc06d420b864e15143d583ad20de116c1058b8d0ca60c9419983e39ffe29fa105c45b0a8a23243d588050a02082c85780da864f23240058a2f0ea207fc5338a9f1a0641bc35f919b093a28ac50e8a330e560ea44d68eb112f6142c27c832707c605c4798472b91921eac39588549a070eb406c8ec494cf18d422d85db1a712326464828b0b2234547859145075a116c83748c98f56299c2a28d631ffe08cc06d88c91a0629fa857c45d1c821cac4028ff49fa707dc19f4a6786c2299a6b1c58f08ba433c169464793d228bc3d98fcf215e1e1c6b186470016284c30890a894f70c4459f464794f6163c2c880db0c8e23247e98fff2056299a323c58f0b22036c3a5864708aa40ac19f4a7ba3d2451486b845508b640ac53d8006a1af3c2c86b51e984660a2c22e90d69ec30c1c8bf4e1d84c20132464cf0b119101d63d584bd00ea13dc7f28455003534c62558d2f0e3634c470e47f98d7e192a017c8351ec200ba19ec8350db21fe436b8007027215bc19e84aea3cf1e9441a87730d9a2022017c7a5106a20242c986d3005d476e3b991d3a3be35528e6d1cd11ed474655586c91dda04e4017518d89564632422c8f7116a21128e7ca03104627228e6c82311ad472641887c911a22d4c255826507d23f542b748099012201c1db8f2098971dd462551b99c42384a8dbc7a50b061af432551b18812127a8d7c73d0e86202a8ccc6251e2146068d49180902f205c925518f8c463c428c2c5b9230717d455751599ac201728a9c60519d545360198d26a29722640034a7b8f5e036453d51458756068c22a8f2c9d731f6475c913f81422b8a601c545020e040c601845d1de544b63d7850b01b2487288fc0130b224182882c21f020601327edcfdb0c913abe2c18e070cea2b0c2db8eaf0ca143e63d682330e9d43860ad8f40a1af1eb446490cfa11e3ffa85dc1391ec942d6091800ea13309fc06881ff211b22fc05c50618c96194424b845ea09b3644371504b86720ef41dd8006a0771dac638502d8c3630226b6c41b1ad94046033916c9c6f1d2c2c6858b00ba38da803c58b0b1a0172627c769189d3e8e7d18a1c9f8b286c514869b144528fe51990df147d3ef604d8ef282cb16546cb85f902ca287253fca7f148613ec27f8495000d29fe06c8a7e9f7718747dac30921013ece2118fe49eab0aac7aa82ae8a531d443a9875513aa272c29489808bbf2cdc69c919b01b2177a7d2c601103643ec3908b289ef310cc6cf4f578b0a45627aac74b22b23f92294c52909a72e1c1bd84d28a5326cc2948f4b95c602841be84d50b6a108c68d45298a52252c7a588710b7a05fc15289670fb2274c4099075138921c62c388709e9714a405084250846) (ReplayFast.packedGroup 6 0x13c0288053006a229c0b2890b00de2abc308891a82cb240c060890700de01ac0368165124e24844804165920601bc035806d1c220304483806f00a601440278039006a00dc8279001115501be037890f05ea240a037c2e112060c04183890b122e0594169806e80e31a24832406f926609f4060890700a601440278039006a00dc03781ad189a0b94453893f1036030a037c93303e209f4060890700a601440278039006a00dc455806f127e20d429e83b510a201c40418cc680e301c41ba893b104232d2037c93300de01c440d86f2888f1b1403044418c4a2c92169c83d0182241c5da893f088224ec40a875104ce246c01990fb0182111c48341658182241c169893304ce246c0198165088f17d43028ba912550596060890705a624cc220893b0ea21a640b290fa888320f413381c906ea05ec5ef8333970e04ec551906482cb0304483826704fa0bcc49f8165102a04ec49d8aa31f222e848a4873b11290b4e060890704fa1a64179893f03e20b4a179c835076a24b46aa42d38d320304483806b00e21a74351892f125606b43bb85890be610a4223891a83e3185c48d41658c8e245c40980c1120e2b545da837505a5052e3cf8886818324dc0f8814b009e014401b8053006a00e406088ab126e181c179816511ba24ea179c14b009e014401b8053006a00e406088ab126e181c499881b109505960a5893700ee013c028803700a600d401c80c1115605944858ba11dd61e7c48988510d5a0bcc48b881d18650bce0a5803700a600e40288035009e05944858ba10f3e214449b80c111562aec487860710aa072613e837521d5059649b87550522052c0278051006e014c01a8039018222ac30381c122fe207448b8dfd1126056c47e867f0e8646120a5c93705e6242c49f81651266072449d882b009e014401b8053006a00e406088ab0c0e319c0a542f3927e059449981c90ebe24ea0e4c04f00a200dc02980350072030445589370c0e1d440e48ac71215072649b860b1046245c4098165126624fc0278051006e014c01a8039018222ac30381c100de01ac719890f05e60722172c77504fa3d1a0b2c165127624dc0f8893710421d440278051006e014c01a80390182291c4554165927e013c028803700a600d401c893702ca3f2445382e50666245a172c93f02ca061e28f894082cb013c028803700a600d401c80c1115624dc30381c112160bfc0b284411125059649b875505fe17920a5c90f009e014401b8053006a00e406088ab00de01ac17281c8818324dc2cf89171246242c0e08755018224cc30c8827224d0306491890b0b3e245c44180c10c1e052a060c9231216167c48b88830182052e49d835510464162060c923038203040a581650c3e1d2c6e985b50e8e20dc23f41659246242c060803700a600e40288035009e059442881c1030d167e491890b018200dc029803900a200d4027816510a2070449b8a331266167c0c3c8a716c224ec337814b030d167e49b859f146624cc491890b126e1d5444180c10e8e1d0451c867f127623248bf4a39946624cc30f8923121624dc3aa888301821d1c3a0874b038237cc0a5818322fe012c40988c916b624ea519c923121624dc3aa88830c3239842208b569193204c4108815119224ca491c903018209f4487888300d601b405f80ab123d232649f86c31011220e060893705fe0bcc485827d121d0306060893690ab056c6fe40c192361874060815b03e237f2406caf3100b11bc0c144f580ee1f7a220c821104e206c27a893a818300dc029803900a200d4027816510a203044858937100a24ec5b08927126e167c49b80c112160bfc3aa880512761104499861f0b0201bc03588dd127e1dcc3618db50bd52016060890b126e183e30789330cdf0bfc01b80530072014401a804f1c4e229c0b386131bf9183e3aa82ff0c3239845ab8827103613d648b829b127d030649b84f5012a240c035806d0612030227ac903061213d430784f512060c248ba44f58c8e245c27a8ec7127513d632389171026240c184803700a600e40288035009e2054410893f12663884363918709ea33f430f8ac1114d191e411893b103a209c49f875f1265183e49d82ad06860dd482c891685930e643db416582ca24ec164860b8c16459449b460b8b3e24da2f2d17f0b3f187448d42c992760b2448b8823126d0b2649b88150591109e33684271c5111064108b56884f162435d864b19ba193439d84731f721102126c7551989059612689270b12059433a84271f262ecc7038f930cea16dc3cf900b08e62e1c5c84427838205941268927126e01dc47888130b1219d42db8e070f3e242c7578ac30eaa138c695864b0ca2248c35d86d108e6203400389130a1e14fc51c8d87173d09361268933084e011448b8827126d109e49b824d1266183c3a981f122fd0cce18290b8849b05940e089370ea6184c12688131072245c182917e849b162435d879f0cde192c32487150e263544118847104d229ac69a4165849a24dc01b8039009e0144029803502ca229c3a983298bea4202169c93f102a24ea164d1e7127d095e17f8aae82cb246c30f8165049b07c449b41659266059449b420b8b1217cc83382da83e30c2448141a380d601c4223416596be204c4108b9b127504d6726824c80eb28bc03a85830b12284c5f48a1c8137))) (q (q (ReplayFast.packedGroup 6 0x240e34085be91ff05c453d48fb9e0e290a47bcdd9143523ce1de857c91d707dc69648e781b2018c3d78e77067615f4601838891c728bc509909b14390cd619a8a20898b3cfc2628a5684ab07fc12a48df8f5e151406d84fe91b720cc1da87c891af198432f884e86471d6419148d38e7640e43e84845a2b610cc4a191c51cfa15ec4ab4539a0560ff201ac0351089008601080350a71136e010803509b51a9e01080350d4d122601a80210911057e01a802102bd10b601080350859016e01a805a82d700d40b548cf806a3dca056c0350159232e01a8021155915de01085768d67008401a86b28973008425c4041804200d402048c9806a3a0a463c0351c61230e01080351c3122ce01a80211b85142601a850880030084000484180422102455c021006a293a42ec021006a217242cc03500422162429c021006a214a02ac021006a015242bc03510ad00ee01a803a908f00d4423484f806a213a453c035150d225635f8d1691271824446488393aa25e44598a108cdf47846ed896e8c1725cc3db45158f5a3c2c23a911e86db019c36484ab06d9132e38c8fc304d105d62cd8a12829b204c0a68175028e05e40b882811faa14545ee866f0efa371c559836b1bd20df414f916b08fa1204643862f0f3a42242588e910c1615bc764852b226a06bc265460b85b6182c16b466f9026145469081751faa051c0bc81710502004c3af8ba10e8a1cec2fe86850fb20a7c337885585b626ec16b466f83a619bc501884b93ea26a43ffc95b07a628ba337c81d135a284c68f897a83a7074c4e945fd9faa35e467a4515a35639ec0ba8fd5102605340a3817902e20a0400985150ee61b0c2f9843b20820194033854116ea09a42b78a6f0e323a2409e4515a35605e448e8e7b102605c40ad8b810a2a212c2fe87ff104619bc4d547ff93ea279450c89a9238a256a2fec17102b605e44098e7b2356145442586a50ffe28842fe8a188fff204c73d91ab0d4a05c40ad81790a2a212c1e488230ffe288a425c977104625e23ffc17902e22e0448e815b0ffe42042feca0f0bfa28b23ffc303060a256a28acb81123a274c4ea866f13321454352c7750d7a3b5c0aa8d548cdf2ef4840460b878e02ca2cfd265137d14564e689cb12ce17f44e7446f8ca61254704432186be320a18ec59f0a290af64199076838f08c474040e9a1022e544ba8ac11419020618e832101d202020e1c7892249009e202821d1e51008647b81c711f61d4433788d7038623ac46d8021004e232c00a88c70c3a420447b81c311d6008433788d7004e232c00a88c70612230a013c2bd004e23cc33788d708de231c13381c311d6188c47b807700662ea449c42bd857a23da237c8db11ee071c47d87510c3a2b1a013c8db11ee071c47d8751004d008646d88f7038e23ec3a88021004f208430b87fe8047185c662402191e623dc0e388fb00ee008c0138021102a23fc00e88e311be12cc26e402191b6008447b88e70c22071c8544021838623ac30f884b0d4a16042db84231be639d446d81c711f619bc46b88f71c2604e4237804d0042009472988c31696232a010c15b02e605e44638021119500965d580c90211008647b802500421874305446f8cde235c09c8065107a070c475861f0b02099410f90e302fa11bc2028dfb0629212e0e388fb0cde235c47b81c311d620548dc88fe8d4b070c47585810c3e133c2db41c7838e19bc46b829b11fe360447180231eb2237a0e3c1c711ce23dc30888da838f071c46588f711ce1d4c47b9081057b0c0446141c7838e231c28f866f11ae070c475801520c9071e33788d71076147c69f88d311ce23dc01280210046184c46183090d4a232c1ba894111fe071c0ad906905791a9647b830911ce23dc3098c3e8cdf23dc33788cf05de212c47d8077004a008c49c86a51526232c1cb88d311fe21461b58dc6909723dc33788cf05de0f548e6884b11ee3104265484b87aa473447b866f119e0bbc03b81c311d6009401186a505722a4c1cb827111a623fc0de81f111ce2ff4479466f8cde23fc00e88e311be12cc47b80771cad19be33788c711ee207446d8b7b11ed19be461884b11ee207418388f7169619bc465484b91ce23dc46d8611103a24d446147ff964e237a3cdc2670c46327215ec2bd119d1a36188862502fe099c89b466f8042008c4808095017a230a0e1c1c311bd191e211809e8c1f22fc0ff8cfe8387183c47b866f11f61a3400e88ff0eda009401381c31aea23ca0e1c8f70cde23ec346876d004a009c0e186468d1b17fc2fc88f30386239a337c8f7003a23fc3a8881516e2236a323c5a311cd183e47184b321b5182e17f81c68bcb09f40d68fdd061a413c7ad868d0551167e6a9879b140911fe0ff81f701aa032c229804c85a7018c032904b1afd00d601a893683e31dcc03541a3907a100438d813900dd059633f8a6b08d5030636b82be80df12ac00340098e920022036c4d309aa10942118de91a3501ae3d488311bee326c3648e5c80a721c426a40518d0a29aa027c7ff17a6474201cc0cf009900d648f8903006a243c037806b00da2f5201ac06f02ca242c3aa877f006a245c409881d1046209c49f893b18ce24ca01ac91f006a0304483830f123600cc01c892b035a29148488429126607c40d140398c0a10cc0d14037902a1dfa01ac0370072) (ReplayFast.packedGroup 6 0x164c30988089a071dcc41a87471a063d442c986138dae001a199c05f140620846ed405f940a0dd402f8dc7140d017e1998a0310360ccc502805f0392267c6fc89fb14063eac4a84333940a017c0e4899f1bf227ec1ba8a0117421d1c153831112da347c501405f940a37e40ad89fb008a27fc501805f02b601144ff8df913f615d41ba8a03066625b430987530b361954235433386ea39bc0bd83329bf320ec42a4071809a2e1c0384b23964627ea6ecd175173b2e745008dd91406376e3a889eb164e276a5cecdd11bb2280c3a8895105ea0c244cf896d128627ec5ce89da9bb337445018813104220548e78a01140e2ed44cf82f512a137464c38a031b970c044a84b278c2e2c9a6e1ca0322ea36e66b78a029b6b280c4118eeb140936a68bf8d9790263552443cc27067102263d1882d0eea221c1b7808910161b647904d87a2fe360630b89da9aa749cc501424f90ee093a5bdcb7b1aa535ee2fc89fa9aeb35d45014d79803a280c3a888271aeb45fc6b7c30712a1346e50188210c320c146754c5d93f600745094c238516199a5e8c77f22c52e063638dba965b468c10142d185a23d6a4d2c3111a3526868d591311bc243ba4cecbd100991fee2c087fb1a45258e4d9806d09a221c42de494784ce0ff456a8f11023e1b1a3adc1af134a1d6c4d086e7003a45444ce89471336267c4d48963134618142198f190d621abc4be875f13561d448408bbf1d0e14c405dc0bb119526863ad81af134a26744cd89a912c62c544d149639062251c4cd89a90ee61b0c59689ab0ea23eec4b186231702202478889a1002a0f348404b8193521d444cc882314912cb60f8883113522acc6e38b810ebe2f5c33f8343079a05846114b158c0a33924d0c73b0e8620c44cd89a90bea181430e89a312c61b0c71082671d5617a458a91bb000d1d6e4cd89a9134e185c6b7899b1352185c3ce882d0a3e2684413899905362cb41e6875b210126864d48c5d0536030c4d04c5d9352185c4a3893513312e063ce875f1056407c7b848019fca03420d7cc5d12c626a44cd81af0c2e18144d389a30c4620c45c041af928e26a40d78cad100226ac559882d0cea2f746b9d0fd210120064d481af13321d4473141af8f4a20044d5802f0e8226a44cd91e7134618143a8801d22a226744a381af0a563c6484090f112fa0b844108da1134e1af456e91c898bb26a462e899b128e2b2c4d587511f7534d63b98dba98bb31744d089a9134e186469a86751adf26ac6a6c751224134d64d389a903822acc6ce8c0f13552e062c487730f4a2e0262ec947133626a43a98fba9677025c14b46eb945a26ac59d895c8d4f09f478b464f8b1231721edd0331fd2001a1ebc64f1ebd043e37586a707ae043c1ed4b7b8f663f3c6bd88310d7a2dea695cef1066d348625584ad107a351c7298ad5023e04ec5888ff69a3705fc7f18fb30b75014668a8d21106210040288d151062348420084bb1a561b2c5558a1908060b8468d85f50aa61c6a695c8311e423bb46aa4d219062097c37d8d549a37368c50d4bb5976a38ca68ac3af13720ed44d18279071628644aa89ef05ea3a4a681c7410e8e2022221c44300e533fe18584ad095637ec6b347f58fea2e1a677c83d0c4a099c8ab8f109937326c3264cdd8f5a450a15bd1671b9501f603e82b699b7012c88d426d84da07a2595cb2b045d331e1a888b2996b336c50d453381aa0cea117c533045e22aa12ac1a504a9327635590d49937116c0034c879ec623a2641c2391cb132061df8d38987f1ea403183c30af92aa62c2840b0b6d0a061408aa8984f03e4612419f8f523dba000c001033d303621982b389ba0acc2d14c039b7236a44e14c01a1fa489a5f4c9c5103a27a25efc5050a0e211a5eac813140627248e7881d140a319c5034b7b9f9e45741b78b7b179f45546aa460f8b22183a5e6d109095612b485d80068d531aa44554bbd9a72037a5d9c76b18192e7e5618f7c972b02945e74b8198f2460477a4b7b8f663f3c8ae8d5307860f0400386d30f1a0efc4cf83af13921e1c390873d0ee61fc450191cf13fa0bbc8e1896d1bb227ec5bd8a471f952dee33686250c92122c3894b7184fe3a8a5b0c9a912b627d474289e4833b2174439819c93e332a46b989f0959b1dcc03386d91aad10c62c084310b71109e30f8426958f15a42b58092955b1d143a18a8d809210947818f3709a901ce05e80bf10b203ac0394a8794d6414a541ce7502c921561ba8926823b1cec3a380fd023e047416c4287850e2152537c0df09a918ce2c1863294cf0a045464a4f8b121b3c3294a3f80ce018c8de475b93421d6c4be4a3992e63592519c2a509a9245e269890f122d273e19a8c3293770dd400a91cb0fb21d1c293801a92e71ddc06f81b3001125be39f896701bd240e2128902843b08746e84967834e3b22341c0470d06086452f49498eee17aa4a1c62512830c344a4493fa0c643b2460c3c5118124ee0d28bcc927302ac84a49378142461a499c0a110e235bc02644cd8e92133406f492f8c9e1e0c5af861712e924ae8b585bc924f134c75c49238c2e260a490c4250909247e11080130309246e2c88650922f2e4421289b309a6135405088710b7a0604152804d0fb2244e2b48484921f134c4d98f4a91b32364735490b9fca2a92483c7771c3d23ce14288f3000d)) (q (ReplayFast.packedGroup 6 0x361c50141df8fe6281c40986990a5613d4501405f9f9a1f7a014c49d048604ac014402380be37441f280231402017c4c389fd140617fc0ef4023849a281c1f28a010046280c02f89870c261b343c38ffb196227fc502834d0cb22084657452396324182126ca0300be261c6e583e5049a280223fc6f90df620f43428aa314d6149409d84010ade090c223c12b093a001a1f2c9db00be261c5018dcb07ca280c4fd861100be2abc4c34441907a346454343e5907a008c501805f130e1d541f2861d0c0a25b44fe86c30f36281c5028815173a1dfa1f2ca0300be261c1f28a05150627f478c895087ef099c22043e5973a017c0ef898687bf09bc16f4257907a1f245b38d548047095c502805f130e280c4ed83df0c22008c4fd43df973a077e5578a028047017c4c38257140a077c50089db107a008c50186050c3a27f44b68951169620548ed8a0684af077c500883d00460ca412b89fb11fa397c33f87471f22466430f83df14d61f1c256871907de097c4698ffb13fa25b45018abb0ac6267a1efc67f107a0f7c22342578046077c5008329107a095c1f283df0ab61c2c20043e584ae077c500883d0046280c3fa87d9154604ec1ff840105c2099c560896c84af077c500883d1406017c4c38a6b095a1a141fb87190bea099c12b896c865320f41948a6b0a4612b4342856f07ea1c62194c83d06520f7c551870b19f50f7e256883d1f222a1c3888d82865320f43fa87d916fa2a8a01cc1fd03ee11fc003844f1f6e00e20efc1df140a0f7c5038b9d06510f7e50181df140a008c02f89870eaa20d46aa83b9940620845ce86e7148e0f7c5ab89fd035625b21dbc5530f91077e02f898703be267c50182e913b60cce30b8aae83bf20ec501805f130e1d544a8830103be25b430c825b056b3314503425b8eea373a0efc9511076008c02f803303be355415a8a0683bf0c3c199804b19da096c0d488fd1d2e077a199c83b14d63d741fe813b1c390ad6501881b00be261c1808b3d13b5008e501805f130e372c15a8a0700462814194cb431405008e199805f130e280c41d8023065228048c1871a86530ad4503824d87ca280a011c2b5140e0e2c501805f130e008c6fd899f065229ac256824d14010ca602f89871076280c1db83291402276c0b28f0113f50ede291847d0fb10dde1d585da8653280c40d83290d3a40ea194ca031cbe2ff44fd40239406017c4c387550956280401189da856b0ccc1c5805f130e0ed41d783b9076e3c8464b8007056a1e74022861313fe27f41948a010d361e7430989fd13d60a6c4fd8e9d13b50ca63ce883509562d4c38d87f50e0e2b9a15ac99f106a280c02f89870eaa01dc50282b5031a0ddc1ef83290e350f7e5018a0110422d5c523917f12da27f40f087730ec50dde50184ab1402276c41089ae8667280c02f89870eaa0fac11a83df06660ddc1dc8007095628044ed86170c162814410917e8c171e743058d3c86ef281c501833306ee28041f2c05f130e09366c0824c86ef017c4c38a0304ce1c44385896d13b63e4430e922314090cce1ef83eb14060ccc500837713f607841f28d4314090f961f28ffb0faa182e84187d287cb2804501805f049a261a1bbc33314020e2c5018377140a158447e8e5f053642fc7fd869d10362a6a1bbc3331402303c501433387be08d41f5838b140601dc133896d066614ac7908a0706ee0ea460183e513f6111c8518a04888f1fd433f87d887cb2b045014377866608d4790812b0a9214ac1c58fc1140e280c03b8eeb140a3f3c851433384ce25b41f483e507d6280c02f89870ade0ddc5028333140e20546d543338716280c46d83af133e325c3058ca1158206344fe8d3513f5017e501805f173a0ccc500883d088e20545038bb515e227f436187731a062cbc1db8b7b04ce0f941ef896d054e3a346dd8b2296f72bc44fe8a0300be111c40a8a07066628043618d7a965f0ccc500883d1406017c2238815140e2bc44fe86c3165d2bc61998a01107a280c02f8447102a281c5da899f16f61a6436586bd0d9227fc46880070af604e45788f7512d92dee1998a01107a280c02f8447102a281c5da899f173a2dec30583331402280c02f8447102a281c41e8bb5133e065c4b682671af737f4501805f173a368a5bdc333140220f4501805f088e20545038b2f973a1d446aa825f1bfa4202223c05f173a280c3a88df912da111c59789fc8c17280c03b838b075e2c2c4da44479bf20ccc500883d088e281c5da805f16f6280c3a891e70d861dcc7108d03155635ec12f8f211aaa0f941ef83e9054e15bc74685031b76182a6bdc3331402111c50386c300be37f46bd4aab907a12ac25680071ca62aac1db825f24d137e62238a070666280441e82671bf227f436187731c42184c3118cfd0e861c6c8c68d469bf3276c02f8b9d22a6280a6bdca0311bb1d445ce917e888f017c5ce8a031bf2267c46e8a031c220ccc5008a0304ce37f422389fd0d1a35ea703ce07140537e61998a01107a017c5bd8a031c321a6454d8c77071626d41af8e331c6237e2719c26706220ff2718ce111405386602f8b9d1406386446e4e1f8cd2211a70cc3331402280c6fe82671c2325b4703c61d13b537f62fa8333140220f4501871b13b618740198d2112d937e6501805f173a237268fc10d0265184e3b988351ea2) (ReplayFast.packedGroup 6 0x18d41a09113225a001a083c01d03621e1c083850109f215140ff891b097602e2083c787003a06c411981070922111e7ff88de820f07dc73b833f0486088c3288749088e1402006c01d03621e1c22e84c3159e13fc7ff8e41093a163c0fb908f04460cdc75e82430019010e00e81b10f0e034c275804301b6163c289404389d600740d880d901a628c43c3828b03fe164454f891b0d7e120c25d800b145201345b18a11044222240c68b11233632d2014c895003a06c401480db09d62a7a014c511003a06c43c3802903fe164484640298f0e1514497802913aa0074021907903621c84516800709822212021c01d036222541198787020e352c56e80db12a2001c0fe88991b4e010c11a87150aca1c5a083c1b10f0e041c07d8a43017225440034895803a06c43c3858f08ba25b4069851381b222543c3801d036225b4475851292db1e1c567801d036225b47208ffe92db3ffc5d78d6303ee088c121833691d7036406984c308ba163c08291432492013463e80068a2741e47f542b18a8a43d427f837708aa11741198f2c805300740d8878705623ffc014851311d50ac62a2801d03621e1c3908a2d09fe115422e823314fe40ac78389d51cf60ac44c94951946243747e787870a8a24be22d853b0a01245e516890f12ba27541838831120a245c50d49258d96001a48bcf1b13cd243e898894321bd2416361862316361d0c62545298a52274a46cc8d911bb12944c048d985f62d2c4a548d395f62652466c5831b6e148a422c01d00451fde14e91588427052410946438f5a08cc32190f88fe707fc25d85148fd7357c76a47c788e61352014c4bd0f5a0ddc87a845b0a263ffc280902b03ee00a419f874b1b591d9e02380f911991c1e7ce81291f351be63d4814f19e6309c77746d98b22308a34ec2850f5a3c5a32ccac31d520cda305c81910f5176e032806311e517363b38b2a8ab3098c112406d89aa01b421285b5172101fe2c88b5880fb01fc03e452590e216b48cb40538e92134c212805289eb163477344598b0a3aea15ad0e10b71050e1d787ea8103050c040424d86be09fc15682a9062206120f0c0f9001d05560928c3e80bf1dd43d281551015008e01189c9049a261c02f8a05239e354a02fc24d130e008c4e48a0300be28044138d5280bf0ad40f08a07105a371c47a8ab30a3e280c12689db00be008c03b8c6718ca2fb45658aa30e0e267c4fe80ff13d615bc0198313108a1c2c482424d856a078450380231392280c1268823104e28143af8a00849b0ad422c824d1401116615a81e1140e280c3af8458860b3c1c21285bd02f20a9453741e180462724501881d03c209364ed8b3d140506762e6857f0339078601189c9140209344fd81e1133e0c144b68943130e280c40e8d5288b345d4502430580462724501881d16be276a126c9db140618443a98023049a27220f0c9db1406078430b802313920bbc56241e19406008c4e482ef103a276c50081e1140a20dc6a9898717421d0c3bf87830ea617d418289fb11b216e21dcc2ad055205fc18b43059406184470389fb02fe25b20f0ca030ea2008c4e482ef1689051602e831880bf017c5ce8a03004627240a28e8f140d017e50280231392280c0a28a07103a017c29580771dd607820a2c05f004627245018831028a267c1778305130e1d544ed90810efe2c2430e8605140a25b44fe8db502c10c165018023139205144cf82ef00be1d7c22c414580be20c4790814500462724633877517aa28146a98987208625b45ce8a030ea2381c8bf405f87720c145038a0300462724500882700be149441684f48a4b281c50180231392209c12d84f59bb228121dcca03133e0c145038f211402017c27a8a050ea20ee227aca03004627241778305140e280441384f4860b28044f5852b14060c144fe8fa513b50c1601189c9028a0c142928a051406280441385590ea61d544fd8987121e16047bd892f13b50c1650182ef060a0bec4cf896d1fba261a2acca0300462bd44e445259406008c4e48a01104e376a1f2c7150ab21c5a11fc2852096077e6138340828b04ac0ef80670a92280c01189c9047e28040ef805f10060f144cf82ef0a4a25b41f28a030046272441391df028a27f450285ff1af1149650180231392280441382ef1a36281427ac14507cb42e44fd423f93b6280c02f81df07ca1fdc11f89fb0ea60f144cf802313920bbc687423f9406008c4e483c5133e0bbc1e089b5047e08d469a89fd15de25b431287150cfe116650291cf22e90f9629580231392280c03b8a07103a078450180231392281c40e852b1dd601dc1c58fcd0fc5078671a89b483bf04ac0118f21124a32dc50383d1092a077c0f08a00849b20746ba41e180462724501881d1dd6370c50241df849a280c02f86e7056a077c30c81e10bfe25b448389fc856b008c6dc89c8849b280c3a887530eaa28144fd89870f46245a0efc2b51405017e01189c91406017c5038f210d961b6450089fd104e17fc0ef88dd1409077e5008a030bfe008c4e48827028a27ec3a98d74828b008c4e48fc91aa6261a02fc0231392280c40e86990a5601dc02f845882630d545d982730289017e01189c91406207434c852b00ee017c0ef87a30262008c4e48a03103a1a6429580771985077e01189c9140635bc3f981df1f9e20dc39088131402)))) (q (q (ReplayFast.packedGroup 6 0x17fc3c3880b102616f40a3817905be0b720a1c73d0e9216442c780d50c8503ee4d58075210102de119853280eb28b417782e913aa0d7c4c940438b2a002c011878d1f9e00343668a1b145a1af47e585ff0d321ca43d3800b1f9e003436680230f1a227450d400d80163f3c18e80750f0e010c006858f01f50036006807500160c747e782331da63c82006c00b0f0e0c740068043020a1cf405b41058c9600e432440b780ea002c18e8fcf0aaa0dba03ac00b00461e3405b8a11145a0c747e787871f3626ac082873d0b1220444038a1b075e204c2fc807513a9041600580230f1a3f3c18e8f9b1356010c0068a2d0f0e192c3248039020a0bbc17489d515b6264a082c00b02863f3c011878d016e284408287c88287002c18e80230f1a3f3c7cd89ab145a0e2c1d789d505de27dc3988e9312b9041640980230f1a28b47e78bfd10623f2a05bc00b1f9e0c740828f9b0f0e010c2c1864b001a192401c81b114e2102c23980650466148c0a1881106761cfc08180b682871e1c00580430b0619240d8831d14e2122c011878d028627545168fcf020a3e6c4d582ef0c961c840df800b001a1e1c02185830c920c740d8840b0466095a0d8c7870016010c2c18649063a192c0fe8fcf03620f0c003848b065e04147cd8143001a070c12bc0df18bd070e011878d13aa28b44d582ef1f9e1c840dfc7730fe2286c82b8fcb2356291a0d8c00b00461e340a189d5145a3f3c18e81051f3626ac02185830e421f2440985b70bea1d920a1c1050016008c3c68fcf063a1e1c02185830c92192c00680390a7a26ac56d8993075e28b43e481431dc6204c50d81bf1f950416005831d1f9e1e1c021858301f7192c0fe8f208087002c011878d1f9e1e1c02186370c26002c011878d008619b47e580fb145a185c4f340fb8016008c3c680430cda28b44ea870d23561c848bf404380160c747e78043010f3e6c2aa81048087002c011878d145a021c07189ab01f6010c0d882f512b906c600580230f1a28b47e787211b51010e00580230f1a021c4d580fb145a038c18e8fcf0e4245545db8813106a010a0c5cf21102103ee00580230f1a28b4071831d1f9e1c841d789d523561d92043c00b00461e345088a2d063a3f3c07d8813020a26ac6fb87731436021c4ea82ef0bf2041e3909080810f021c56e41058eea3b0207dc00b063a3f3c6b5800b063a3f3c0f8800b00461e34508800b00461e345168a1b0bf226ac56e831d1f9e1c840438042816b20c45e7806a810f0ebc1b1825680eb1c843b240438eca2752006c00b00461e34516831d1f9e1e1c390801303fe16446408a9f00fe34e42378e091356122c23b83af13aa010c05c87f3117e3c1c07f800d00ea28444778ddd09ea23da03ac00b00260c740ff87870b22382454f8fcf1a720ebc02180b900461e3403f84771e0e264c4ea8493071632044d587290c6e0d4c44f40438016008c3c6831d1f9e32044d58a2d1a720ebc4ea82ef153e1e1c00981ff0b22382424983c1091611bc03f8721216a03ec141800d008619b431b8fcb0ee62fbc5ab89788087122c0058fcf063a42d407d828311de00a6418856e801b204c2b7400b8f0e00740d8800d01b200a411980db03fe16440058653166201fc75f845b06ee1f941e8400b803a06c4006802901b607fc3c3804309d6002c48d4043803a06c400680d90d7e3f2c02184e3005208cc06d8087016a12f403a85910e5a430c00386e31b21021e06c80d30a16021a021c00d003a06c401480db046603640698043020e021e0828f0b09e6021a083c00d008600740d880d90d7e3f2c03a802901b6164411980d309c61e1c39680b5097a021c32a863509ee41b424e85df209a056c53140878b223854456804d000e33dc6c84075945e1e24516400b801600740d8800d01b21afc83c86990052036c02184bb1f4e1e24610822100ea1fac36c818d0366238a014c029003a041c51784e30f0e06c400688eb016a021c069872109d2062c56e907921f5041e3c48787003a06c400688eb145a034c021818b15ba038c83c872121f502d6508878918b900a63c3845d09863fd2006c00d003a06c43c3823300520cfc05c81f70a8a0f8a014c107003a06c43c380b5088e00740d8810700521e2405a8e7b145e1e1c4ca82b100fe120c00581c31426021c42142b1803a06c40838029016a34ec15882330f0e142c55a90f505c61304003812b0252239a171c78721ea2ad42a2801d0f1226544eb82330e52070c192804d02063bcc0528129000e07f41a0838b05c50c963c3801d0f1226544eb8a2f03ee088c32585831426021c58f42b1803a00a43c48a2f020e06c43c3832522fa32ec24183611ffe0ac2192c01d020e06c43c3835f088d00a6516832513aa1c3400e83251cf6041c0d887870052111e1b38f0706d211543078446864b041c00e81b1016b0d848158455153e111a014c107003a06c41198787016a1304241854500523bcc0818f6721ee0c941de8c9a805300740d88107090613043c3802b000e00a487a4483953e2cdc22d87e4816b27544c98343020e00740d882330e4202d44d5848309222a7c22d9017003a06c459b86d9225a2c42248c01d036208cc39485450cb63bca241c993145a1e1c0818f6716d243dc192864b0b12160c5308a1a820f00740d882330f0e041c22d86410c8a) (q (ReplayFast.packedGroup 6 0x415a045c7731df2187c15b408780161eea03dc66d236d01d641886a480873c847bb400d801a0efc14287a90eea0074021806300ea0b7c44b8239036a0ce41a08be301f2004203ac043003a1ea403383bf010e08fa021c0431e42067a021c2850f520efc03d833b0686003440988e1050a00741df80430f5201d437c8f3900f60cec1f9881305c21dd407d81570e9e022c0069175110501ee142801d077e010c3d480750df23ce4170877501f6055c3a7808b0292048461290a7009203dc8098b3900f6003448e849d0d92067c40988a5145a20d44d0408b8122022c57e4091877e1dd41148def033e204c1708285003a1be45d1800d068623848ba891701c62d92045c3bf0eea0a1400e86f923ad01d62be8107110d010e00683bf050a1ea43ba801d05be010c0d681a50afa05541988be30ece0042021c775050a0efc16f87a900861d3c0a981b90bc201ea021c775050a0efc16c82e105be00343d4801d008606e40a78cf300ea0d041a18125033e204c470891d1149010e1df88e901bd00361df82850f521dd404582df008633cc3778afd0472344c109800d037216046a785bd081a0242006c08b050a0efc3ba82df0f52010c67986ef0472344c101804b008e08440cd82d905c200341868e01235645d44d0419b850a0efc3ba82df0f52066c7938d8f0e92161426280070d923e6c247871680870a141df877501160b7c3d48043029e08e4196857c80871dd414283bf01160b6416f87a902aa010c1118693090206fc47481ad03ae06c45c741bf803a1ea414283bf0eea05541a0833100ea03e400880910386010c32a8343001a002c3a781bf23561ee20dfc7750f520a14021801d077e01d41a080f9002202440ef808b05b20b7c79183f3037e34320efc5a50e9d070e021822302aa1a4c2409117050a0efc3d483410eea022c16c800d003a44cc14f82a11fce13542dd80df03ae0cc403a40438116010c0e181d78eea0a141df82df0f5217640da818a8387022c0aa8285077e1dd40218f270c59010e0aa8285077e0d0c3ba808b05b20b840068043061a380489891ab22ea3d3a021c155050a0efc3d483410eea022c16f81bf03860cc478a80431fd9070e14283bf0eea022c3d482d911d216040d885b8837f0efc14287a90eea0074032806700ea06e436b858123523e6a0d8c29f173d066e3d4877503721b0c77c861f1f3612643fe900282ab1dd4035408b877e0a143d4801d0116077c19c408b811600743d48285077e041c043c23d010d050e82a8a20820f15f410180471849022e1df82850f52007407d81f9011503ee84f807481170a1400e83bf0df23ce41708587001a1ea43ba81f300d63c847cd819f1eee1a64409808b061a02cc090870706763f541828ec90caa17d48ba84e481171dd403587a91e423ddc7cd808b1f3a02ca045c285003a0efc37c8f390632004c36b843b072901ee7908f9a801b003404340438aaa3e6a006c00d077e0a143d4804300f6022c2be823d1ddd022e00e8c25008e03e465e86ee80f71a6451683bf050a1dd416f818d1e2a1b2436b8e471435010e00683bf050a1ea43ba801d00ea053c02182de80eb0ce40f08340808702cc006c3bf050a1ea43ba801d00ca018c0068129024208fc7cd8d7111e6084c0ab881300261be479c80431f3a01d421d8cd080eb28a41708a2d209225e2021c6f70dfa16e2006c3bf050a1ea43ba82df001a3e6c3fe8125029e3bba006c775050a0efc16f818d145a01dc51187a90d32003452b81a511d225e450d8607195100363ba8285077e0b7c03187a90026161461f80cb001a179c2ec84230b6e344c19c8223009a11dc6e2400d80ca1ea4142801302aa35c43ba83bf05be018c36f81b91066245a005c00b22ba0074885400b8e5a1ca400580231f9e0c743c68a2d001a1a646af86cd0d7a0f0c50d8fcb0bfe010c1428775160e002c011878d1f9e00343668a2d14361cbc05284ed13ed010e03d800b00461e347e7800d0d9a0c746af83c30286010c50886370d7a3f2c50d86d5145a1e1c39089ab00ea022c13f8c3b0672032c08d81f7009a10842de817f12f209ac75888130802081a045c00b00461e344d5800b00461e344c9800b00461e3451682e9001a3f3c3668a1b0d7a3f2c2ff810680eb01ec25f800b00461e344d5808b063a01d41a1807b0016008c3c680431422108c00580230f1a3f3c4c9800d0d9a0c746af83c30286010c5088637145a1cc452c85bc811701ec00580230f1a0c740068fcf1abe0f0c0a1804314221b3450d8a2d0d7a3f2c2ff86990e5a3c1c21084531c5a3d0a03dc00b00461e347e7800d0d9a0c746af83c30286010c50886370daa06c459b80fb0116066c03d89aa833708cc16f82d90372075c0e785b880f7002c011878d13ee0c747e7800d1abe0f0c0d88b3700f61b3450d8a2d0d7a3f2c2ff810b0d3222e439687290b92171c673819b1191022e07d800b063a1e1c7e7800d1abe0f0c0d88b37028600ac04540fb80160c747e7800d1abe0f0c0d882330f0e0cec011878d0d9a286c51686bd1f9617fc390877501f506c6005831d0466008c3c68fcf001a1b346af8043142218dc3c381250242032c08d80d5119a07fc28a8f0b08e206c43f6856e8363002c7e7800d0da60c74011878d0d9a357c1e181430086284431b8f0b14e2286c51686bd1f96) (ReplayFast.packedGroup 6 0xcc51f85b504d9070e06b898112c2264430c8daf1825030e4c880d71302209c061401d8d9a1dcc41682bf003a3bd20cdc9911316066c4c482392001066e4c580d7130226440cd81c31cf2264c46e88231b32260a131c57b0d5e2afa104c62504c62dac38a820902fa1562104c23d0411070e73c9130833715144c981c301ae26044c882390335017e02f8ed71e41151687f882d173508e606b88dd1321035e2a489910aba0ed42a2898f01ae08e42be8d03162e258430c84a722fd035e2a2855d0536035a2bec5450386152487d89908a8b15f441a855d076a0bbc2a2856512c215244c884a7210115f641a855d076a0bbc2a2856512c215f44c84565861e099c6768d9b0805157641a89910b4a15741e685650b9225844c186110c0a26244c587730d86474a2e4c991079a15f42b2455d8aba263c49189908b4b26441e685650b4a16be491898e8b4b17d47cc883513221b24255871b04ce25842bec61d130515762ae85658a9242044c8455d879a264206bc0d70a9226441da877521f6420411c82e10f3a096c0218593048243422a4d131053630022a2c3b51066379229fc6c911b50bae51d89a905d625da29dd0b313522c2c4df453396222e02291c7770b1a06cc5fd451b89da2e8228cc8451cf613b47ec425383fa0eda0a9c07702a504d609a825289b71db426d44c58f5a4262041c30b0105120e31184c4867b1b0c19e416184ae0582238c62109050b3e2388c00820b01fc082406d936601b2161c2c3059d0f8e8ef83e281130efc0444517808e3372271c4e30a9113fe27187b0801f138c007401189c60042232c4e308c9117e271845e88cf138c23340e189c60382011c4ff004513de27b802289f713ec0114515a49a008a06dc0db00450a36146802289cf139c011445788ae008a289c51b00450336066802281a7034c01140d981b2008a228c4510045144628c80228a1f14fc011450d8a76008a285c51100451406287802289f3143401144f58a16008a22dc45b00451136226802288bb1174011445588aa008a279c545004512f625e802289db1e8401144eb8f5e008a274c7ab0045139641287b30016294a1aac75906aa021e3d9808682a717ec0a944db8c12136a041c27d0105135e2c08e98821f1ba4087422f8f2608ba262c311128d130e1d28c9c8863004c218433d867a184a25fc0630bed12463bb865c82c320c40b0448f9c0610f2245c7930b99120e4a087fa869f0d3c6634471955a44c21b6c83106d9082e3bb820a88df1ddc2e944478f1e28b220ad12919a910363c58a2c83d707ac51640dda3560372205c8c11fd904163d6810485a318946c7406d89a601b2167c2cf05a10fce04f8bea85a719ec16943e3920e2fba0afc76f1669005e00b815e82d7005c0b543dd80964762145c3b11f090956145825481133bac04443d18b02471a1e4c76b1e8900be3d2802e80131cfc00443c190622ed21dbc28520950d4e41a8c1e86630c2c3bd432f8b0238da196c7771f010c96186919e863b1e7462c42ef9066424a174c31111d90b8e310900885bb16248b742b78f5a467203fc7ad00fd00e60ff803885671b0c69a42b197d22792141c6790e55096e416825a8227161c089426b8b5e46aa12bc82b18cd08fe2c08f7a847346d44c840d781ae2642103c3c91431038e0718a2c83f71b6c4df41e18a2e28620efccbb145d075e6478a20838729044c8411f823e2d020dfcdd712ed06c63ba9030835f2604180894a816b1b1c05a419f89f2008a0a4c501004504ae5938982816b188c0d687771dba1d8c58d84150e960f72048ca1918aa288203dca29145a21b450d40798066078a03ac2b70bd1014635e807b00ea1e94418805115a201e405a8adf029204aa03cc07900a201d404881f10257286c4e689a316122862048c07900a220c403a86bd0c5200744e680790d7a20c402880750c52007450c89a305de01e40288a19079245d450d401d8f4a00742c48c7902563c84588823b113e45bc2088e0880f301443d2883100ea01ec0488c5300f205220cdc82319d5054e2598c0d2101052600e8023123a002c8598153029229840abc91d2101054e0a989ab1352266453087b482a742cc00e802302a6298417789cb138a271c21984b30565054e00e8023123a002c85981498b3e27d46318a0e820f348c4d48fa113a503f6749895a81f726a45d689f48123014435e883100f601942a08b75095602442b7813d01fa012426a8cf51c8a46c2048c6bd00a201d441885411f1e1e94403873d233a3f52045cd9d2101014604580510f4a184c68a88d109561af44188809100601ec39e862b0e2635447278adc811701443d286131a2a234425586bd10622024401826716a62b743398e4e80a301ec4188045123a002c35e87a510121cf43098075003a008c77180b51aaa157412f82bd08020b8404584d70ca6192468b88af03f601441b98189062a00cc0d781e30bea42044fa8991182e283a045c8310d7a3554771855d04be10042a087a510121cfc00e8a7122e62b7425d87cf09a901ee35e87a5003a160c336807b0c9220c4048919901163b8c6aa84950a8646945388aab19bd022e35e87a51062024440485830cda19240458d1510064722048c8310f4a160c35e866d0c9201ec00e9057095629c404890a5000e0f0c426409190621af4336807b076e))) (q (q (ReplayFast.packedGroup 6 0x9be03382851e2a08f416f8337002209ba09fc97707520a1441e8bcd000e1b140dc82df172a2792073c73b033219542ae91e30b3228b41d48285144222d4133826504be0e0c07388cf027e060c1018df3066e06e48eb413f870604ec12f8743075222d409f84b90d26001c06583370212084c26885bc8d2712ac5be852b1fe228644fa83df977e27921c1c59904ce097c13283a9107a013425683df08420cdc0078125070510863a182131ab50f7e39d8743050a060c1018df30b7a0cdc0dc842107bd16661d48285107a0c2c1af8909167e0ffc1fe82a9030205e409c825f04062dc419b84eb002202122bcc4ab0a1a15ba288c4eb01b2143c19d874d09f5133e18a83fe896f187c8c844a98a022cca208c40f000d042e8c5883d0732288445a86550d32383c30f8e130e2a1c4c0858265095a1acc02680e711ad0e76312883d04ce04e45928f6485cf0b9c4ad4379882238aa15ac0ab152506664d486550d260de44e9839d03320ad473a861f1be608fc2c2817905d63f9402e83b913ea42cc783895b015626fc2cf8bda856b06641ce869313ca26a432a8a19056a167c104897712b647144fa42b5833219544d4869306f20e744e982b5137e0e344ad81070cf50ad650c89d3135208244bb82eb032e0ad442289f509662d8215aca19135230a42bc42098c4a14420ccca210caa26a43498379073a12c4516865f0cc2274c2ca89e5116a26442cc84b7145e20c415a89bf07023d040ad8df3143242f42548ca712ee0664312820902da240c026886f01ce215a15ac9a903e201ac4fa8a190e7a3cf44bb8625056912de4d482730caa0e5c40c85c502b637cc86c44b1956622dc517865709d90e761bc8a210caa462c5138a2d156628bc6698c290efa30da1bcc69313ca19541ce918b145a2acc28f88fd10762a1c3ec855906ea0de451787430e8a10942db84d513ea3cdc63f8f030c4228621cec6550d260e745f389e5135228844fa895b099e11ac516865f0dc61b542358a2d0e4a12c439b84b3096a12dc42284f509aa025436d893313211b6e1738d0b052e056c00b8df30db625da267c95b13ea133c2598845145e1b548158e53137e40844c846d58e6627d441e8e75143244ac36a44cf92b627d42678e750dc51b561fb8976899f256c4fa81652056394c51689bf13220b9c4518d41145e10cc3528a18873b1a4c4f289a9116a19542128165145a27d4859895b0156133c1a1902b1ca626fc2cf899122620b9c4518e931e923734517839d108a1a942598277143201a445344cf9352256c4fa80ab216627942678df3143210cc8e284dd12ee12cc42286da899f256c4fa84cf09a210940b28a2d135216cc36f8265009a04ec08486d5145e211435284b30dc73a1450c46d58b6626a4055842502ca28b436a8e131eb2033236fc83d1a5e1c742b58401080a2a541bb82e1145e228c4df46db907a189413391990066285412081e28dab1f6c212883d0b6616b436a826723320b4450a824319f51b5650c89a9144244344bb46bd89663a12352c61f23711a4e32a91e30cba0c7233dce9313e9197645b84ed1566212a32dc9a90caf27d4322c3d312b5190e64989f48c8316043b986210b0e241c0d68a450b6e1b5c2048aa11182027c31bc02b05bd11d60a484fb08ea4112314c4211e05175e3bb81ad0bad01e613380788bd7334c6148c70891b18942c343eb8c4a13ac38e8a150e2a090c11e83370672034c3a58ba705a10eae73a861f0b0a12348158df30bd60eb41d586c71d1a46448208cc107d61c4a2f5c61f0b0a08cc2c085b71be617ac8b6862920b63422314c585046616047eb873b173e0cec0678a548bd7019c3628e8d04263e5c2f5448da05637cc30f858107521ddc51f843104260cdc06a80cf0d8e46f40268ef9091a1a0a2c3c587194516162c284230b6d183e63f89f48b7f2ba44fa4513897a4752288c17f16a214942df41738a2614420a3cc33137d02360a38173063202322fbcc37144d178613989bf001a26a22efce35137d174e27685328b9b1d143a184251466356a288c5110099172672a8a4304251696031821305a515f648889a887770a1475583bb036a0c6416b455d90721c3a2acc4ed0fa61f442888a6a8a8b1d1c3e8453389ee47d401144a590623552209ce0d12ea18744f1431d9442289c32b8a0e857f20b40e14159978a0562046c287011a0b6a147c0d71302264425289911306030c4c7861704721e0a061c19b0186162c3b980d71302264403b806b106225fc14789051db6166470b897c851f066c36182390186162c0098773132225844c1861d057e187c4ee8ef88473066c061858b00261dcc06b89811322209c411898f13261b0c035879d1d86095c0b0828f0ec21d3c20985f28187066c3b980d713022644061898f0d8601ac41882391046264c5448ec304ae0c740b085990a66300425dc66f210108e6061898f1062066c3b986c301ae26444c1823912c2187415f861f091e3be215fc0d70ee2264211cc19b0ee6030c4c7806b12fe20c402880d7130226440b08905132616644be8f71071a08e44c4826d87322f1a11cc07716ba0aca061c99101ae260441380c31306185c89890fa83871dcc674880a8187035c0cd87730dce030c4c481c30f3a18844168581160a3e7c65c8b5b09762b8c08186210b0225bc51c84d50626) (ReplayFast.packedGroup 6 0x66432a88451062095c79086c923c6355438c87130c3e1894265804b0432116421e8465093d024604b86550216153c2a6851f1faa478c0ca809117f23c82048c52b1cf602420cac61f203637ca048c091145d04be2af87188217025c0cc865509ea147c290851d23c6288404c89f513ca1e5c4ad810b145e450473d8d2482171b9c41888c1156246bc36182d10222286204cc6990132383c51780c991822ac204cc77717ce45b477c40978216025c7ea82650332147c8f1852109ea0264510865513ea12cc0ca8a2f0a5e0324097821f04de15c452f410b812e06644f284f5013214fc16580e7886228ba04bc099033219544ad80e7021604e413183b11bf60f841f484ab08d644248f18699152e125c6e2809f1242025a131c10b027220f404c89e5033219541318257065228bc2ac86c70863183c50c4263944219548f1810b027228b425c8a190af602640cc89f508620654131443193ea288432a91e3021604e451684b9143215ec04c81990a7e098e1318a2e885b22344fa410b813220f40738199144219542b7844119fe12ac8f18a2d1bf627d40ca8a2f021610b4137857b14321ddc30f8be71be610c48b68a45100910b641e856f095637ec256895b0802097c38880970b0a027a097c83d0e3a34bc2b3812e87eb13e41f8c50b00990dc60198d2700990d06019911514290b2e255883d0caa1b143fa87130c3e478a137c9f5013220f40cc8a210caa065451782cb04de0dd467f8e5306e60dc48f1851d1cea10942e689e50ade2864266813909aa31fc83584fa84df19545108199013227d40ca8a2f04de147c7ea91e31b16098a137c2cb0caa28840cc809913ea0654517826f150e478c131861f0eee2f9c6f982cf886245b410f8a45030509be6fd883d095a42742b7832904de04e436342cba0561474073426f9bf620f41948a6b0a3e22dc37284ad08821d1c39d856307e20b5a131ce0f1432066451089e50866223444985cf0bea25dc0c6830f04ce00cc0f341959bf620f4373884505de417c4ad85651432053e4f2811189b625da04cc1990caa02648f1811114d904be6fd84008223095c3d189bf09da1cec3a38a0f107a04446fd856509c625dc09c812915e60b644c88c0105c209d40b38293068611aa088c95b0f4626fc41e84ab11aa127413387f512ee2a1c83287d9059e26441a181671b7902660cc8655013220f42ac89f5096623f43a182570a5603247c881910b6e16e46fd856509c645b409c913b17ea203204cc6e71442026430f8625143225dc4f2895b0222211426d89f4822328b404c861f143218944bb8a2f021627940a78a20813328b441e8199144219540888a19032237ec04c86990d5a0f94517825f094902660cc8655107a06446fd8a21145a044450c865f0cc2002c29588b5025e001c12f871d0e2a256c67f854d0ab61b2c4f289912262039c843903d080228bc66789bf12ee0b841a1860904c61f9c459809917950646255849d0e2504be50c85430a1e09bc5174111907a16047098777230204e40948ad711d2038440285b881c306b400240c98c3e0fd204bc83d15b2288445a80c907160ed46fd8a2f09562df42b7893f009a04bc1f489911cda34bc36285f50c4a28646678ca90dba25dc4f287e70322065417e8031170a044404b842c819320f451080c901c2067c163800708c204e4200856f0e222aa2163c83d0956125c5be8eca81c320f4070800709562df402682651cda0ff4362830f143209162cc8976829f15ec096c89313e9038641e86e7027210042ce83ff0ade04b44bb870305960b1c4f28dbb13ea136c50c40c9907a053c0708139019210042b78a2f0e061292070c00701c212ac5be40c9907a04e4200856f04ca1c4402689e50b0a27d482080c918fe2fd450c414f907a053c09c80cd1b19053e41e800709562df40268f6d00ae3cd41328e6d09e60ff43628bf3061e06e427b873b05bd039e41e81990caa0a141d4855d23c628b40068a2f0216039c275814f0a22377c19c80d3048a013413281ef03e62f3400384f3093a125c27b424587520a14275814f0672377c41e8a21009612b409f823d12ee080c3498cf323ad053e275855d001a0ea41428a21205604fc4bb8693029e0d04778824487df11340034245895a20f416c82df07de0fc42b182450add1a4e3bb8a190b3327d4210c9e507ef15ec449413f907a0fda073c6550aba06640068a2f23c6039c210855d001a0a1441e813f189a1894133828b1429158e12f82410e3104fe81584ad0aba003451789f5096614bc09f920907eb0f7c50c413f8b3226444ad897705fa40ac256855d001a28b441e85630ade04bc09c83f107ea04fc0598aec8ac740ac1d48285107a09141f78aed0ac604a425cc61f1c2509162568b250e32235430f86e4829f40ac256836107520a1441e823d0406053c14382df07e202cc094856e847b097c11e871881cf066432a855d23c6003451783a9050a256c51080e71bbe0ce4122826504be080c679842123ad09161d4883d080204ec09c800f048a10863bb8383943209be4fa81f9896614bc1ef40e7833219542ae91e3075220f44ad8a210e76039c200813b02720914007833703e607e42104245875220f41fe830f12ee0b842008139027604bc09f826f221212b402681ef048a063438a861f143227942bd8e7f13e9)) (q (ReplayFast.packedGroup 6 0xf363b485350799165e7078e9d143116360d982868b0f12f423985719c3615a62aa84fa88e712f426a855508e613da2b3c79d1101158e4d487db19a63dfc4df412d9432147c4f286ad0af6098c33f8a87027e04b44bb426393ca283c2fd86ad04c5157e4bd8ac1142503de28084bd169e0d2c07b855d9c8a13522adc4ed0fa21f5411184f709f62a44534454f88b613da10ec0a1047e188461c84250846013402e81a7043915167f28bb900b90abe274900b0a660aba29fc74d1772037a190c4e908aa1942092c747004613dc0928c6c820b0414190451589d60d7c220889906ee001c06c8c3a8a23034c2718d4b01b513be1cf8b6e89c713a422e858f0c9113862c68c6089bf1d2c2c780db067d128622084551f8e008c27b81250941136e6f189be8997116c1bb436184c20d840fb8fee894b1eb49248f0b000e13cc28784f6887b1eb422d85171e1610f205bc8990b1213a403f864908b6117422a8377000e40ac05b44658d561aa2220c5890d9e11021e6c42f09bd0b9e23283cd05ce2642250c0070f960b7224bc817137d119e516800b0f6d11961e689a888c320cc1338f111a5e2492220c45b0c9110f61fa84f3085b116c1c1c50d09ed0db63ce8612863b034c01142ff8c0617fc4bb429385220bfc0df42458eea42220ccc59713e904867d18a2a81230ddc19d40478caa0664023831d231628b45598a2f0122048450c83351442289c4fa90c113c9048655988fd0efa274c28f8a2f066a289c2c087770b8228bc09089771e9a18848af817c824327943eb81c10c36092c04b80df136612f44b9801313221bcc71784a1137e40a48138d852326119a04bc5810eee35946358a8b1bce1162048cab3145e0cd451387430e8a1e8c4df824522820244033809712ee2acc517851f0242264471789d3151a2a1a048cab3228228bc19a851f144e05f44bb8121132238bc4e98a870092012c21280910b7904865598a2f0a3e0482122c9e509da2acc073417d8b022914310916d0b6d02462c08777107637ec04880710a8a25940c18d5705be1b8403180b28243419406ad01d13a5025e2c086410c42175a048c01320ca18a454340478caa066404b809101aa05f45108a190af627d487480470a5627942198121145e211441887750a823c8425988c10d963bfc3a3824512ee18242e5818d09c20b7a122c62504ba1c52090ca190a5607445168a21229e274a023c0d521d2288432a8199012e0244090817d03a228640238813106228bc7078245145e28b44e98655028e18944fa89d30c1613ac27b858715520b5a023c0d50caa066404b8091024205f40e88a2d13a60e0c4df8347085a28bc1348743008e18945a885b9132244c40ad82750526026617c895a808f066432a8097012203540be812103a228b41c189bf085a28bc4bb89f5143228844f283f701320194255836d008e15ba216d0e913a604f670784ee808f011c09e4383a1d207445108a19001a28bc73d8e0f13ea27942198c2f0bea27d42c289e50c1225dc2c3887b05af13ac06d84fa823f230408f84ab005109a63ba880b18961b2446041d1906e1f442768b0515b2095c5178e0f04ae28bc4e98837160a26fc1c98ccf1f2a27d20c8c8370a8a1f6412b8ba1166637a46d281910c56336a0c8c73b0956019c18682d70322285446a81d104d1064618684ab03aa07340c88269a36604742b742638af610b211ac1a9106e2e846f4830d0e7612b47e182d682fb06648f18257145e195445b84ed01aa0e0a090c655012e02443a281990242048c06a8a2f1c1e05de0ca84bc828b08d412183e48247204c3e88e7a82431d1439f883116ea3bfc4608b7281ab098c8f18441024205dc06f809704c6478c22085810c3e19540cc846101aa01948b68be681ab19540cc80970122098c8f1861f088216042308121008e438c0be81770eee3be4361806517ce323403285810eee161404f802b0e9e048c06a8ef3033e051427f8c4305b1035628a80d509fd048e28781252302196427f4121888219540cc809704c6478c2c0861f08c2018c109843d012209a43618be71cea25cc0268121026e2fd4232412180ca32343bb85e70812027c3a78123077a048419b412389fe143c0cf80cd1eda048c16f44658b0a0092134c5810c3e11840318ee904d21c542b4871688c31b1c774832d000e12ac7fe87168883098c8f186551be5048609082de887b19540cc809704c6087c8f143e98c3e16043bb86c71dd23be4196916d087240fa10fc61f0b021ddc73a858512e637cc04f821f220a1d3c026905b150a28fc1f981ad04d2001c36384ab0e2d098e0cc87770122025c32a8257106e1f6408585451dd622dc3a1874509da098c6f4837b095a39d413782cb0542135420f916d06520c341678cda8653001c3638c84859f188c3bb8063178a09a438c85d9216e431431b42cb855604742b78f8b09c509be1bd8777053e09bc3118919050e0612137cfe11fbd098e32a88b709da066404b8091106e1f640858eeb13ea12cc12b9141145e26fc3bb82630c3e389c1678be684c7264413a8a210f22389410dcc010e71086627687d08217019c25586c50e321c4c10d862304d1024628f80910956025c0cc865523c6042c03386c50b02187c48387170d0609a2085c10b012e39ec5178e0f09ea065643d89f4821702442558067012e) (ReplayFast.packedGroup 6 0x37d41be852921010df6413838d09290b6e029806d00061df41588ba10a36074c137884a80a701b428f881300a6249a137c81d142648ac6874147942648ac448406d80da11e40a381db8eea1e7413e8de90a4e0df4416856704b6120423e8e910ade15042a188c108163c549088fad0166304426a414788f201b46f4852700a6051c00181db17421cec6f484ad0d0a146c41b827d05b61e0c137810b0cde0c34165442f885e14b46824495937a25644d3854b13e511e623c875f03b511e60368de90a4e014c0a381db0a3629243928753245627b4297867c83b701b46f4852700a6076a239d193149d0e0e0118deb09f501b628f806c86d70f0c00841db9bea051c0018782832317d43378a61061a17940c889de80db01b40a3800303621e0c0e7c5f51bea250420941a588ae0e0a036c06d0e8e1d0c0a38003039e249c1dc87c10349073e03687450e761d1c3a1814700060dac2358aa30d0a1a1c05085fd114213541568409062e073c0ed85ef05b501b60a380030fae2e84036836b9bea1e0a036d13f00d90b6e3bf87830ea6298450441a581423b4452a414793a606940a38bdd05b60dac6f487cd029626fc3cf8bdd145e0e4c56589f5144e11cc57484bc88e71a9c50c91e508aa14cc23942db834a256c0a3827d13a627945658a270a3e2d3c05082ad0552056c1868a7912ed051e28f89d3034a0b6c0a3836b137e0df46f4827d13ca27d423c88450f3a1dd44168ab304b612cc23e8e910ade14ac24e8543177e102c8118a1888f3274c5179141139d014e6f4836b13661a242128053125613520a3c4791b8e28bc19a9141028e283c6e38a2f066a288451387a322f21254254d07312ed12563d18dc704fa0c342cc922102e20aa42a28f690b4a004425444799b8e28bc19a8a27008e40944bb8397a05a279216dc9d30ebe3bac28d8237945e26fc1c985be83632e843a2883704fa11ac493868715461a1405085fd055a29cc48f41a583622f744168c29145e147c3cf81a5046e02845a7836b1bd227d457484bd08aa14ca11bc82d145e147c4fa8ae9097a13542aa8e4509ed08d614486cd00e9089e6b08997055906c64d481b1145e21442a881e593a6256c0ecce9513e906c651089a913a644a41cb85f71352195c28d41a589a63f2451781a50f3e0d2c33a806d06d645ac4b141a59442069451389a913a644a41cb8c36834b26a433f84b0832317d47f08be082f7253418389c48007064400181a507ae05ec0bf81d91bea0c1c86689ca82f705ec02582e1020e06941eb80330362064413e8b0103ca1a244b141e58066189c16d81e5035229920ecc1a5032225641eb894d0c2e000c0bf90cd12a506c60c8851f02f601240d2810704fa0b841538b4f02b6075c1eb817f03620c1c4ac892912a506c64e88929139505ee0d2810704fa0b846f482a9054e0284026817b07ad064628f810704fa0b8441b81911bd20aa43ec80a11545064628f8ba10e761d7c565851b106e041c13e82e10092012c25686850fb217340d882cb021606420d8c8370fb22e8439d875f04fa09bc0c881b10dca09047c641b18e261c640ec862a8007041c13e82e110262f741138de906f6149c0d89177029a037c26a8425090211e400181850fa21df411a826f03221b9438981d90e3106c61138de90a4e0df4409810704fa0b8411b877d0f3a1dd4559825b08fa3a442b785410a863c8478a81b0846f089c1528de90a4e069428c8813020e09f4170875f0929089e083827d05c20aa405084f0834b041c13e82e113a6256c18189770b32089c170810713a606944ad830312ee180c2e7827d009213c420b91770a021d7c122825b200e0b6c11b8a648a03041c17089d30b9e06944ad830312ee180c02484f1082e45dc28f881304fa1df428d8495974212b4342873b023a13442b782cb092a1212278c51f10261f646e38aa30ef9105e28f89f513ca204c1b5916b09aa120400187d10efa28bc276826f0a5e12cc5df8a18834b274c083827d05c2256c18189770b320694113cde9009a028415441a585c2041c4e9895b060625dc3018599170e09f40d282a909aa0dac24089bf156613c20d2c1a5020e274c4ad830312ee173c28080a5209e286417089e5044e371c517860f0951089e4df8dc709e1069611384d10349089e1b589bf22d60124170810713a6256c18189770b9e1404052904f0b3209f46458861144e2884113875d0eea24545174227814a0b6411382db8066189c0f441a5820e274c4ad830312ee16645c382e10b9e1404052827d0ba21cf43a182db0fa2069402e8417122517461b589bf05c2041c4e9895b060625dc2e884f08c071cfc30145d184fa1dd4301824489e3274c517839313ea28bc08389d30b9e2ba427845cf92b60c0c4bb890102fe409443880a11b2637a2280c501020e173c4bb884513ca27d425985d11d6a3d322e8c2e1020e1dd4019827d0c0609143af81b1208e189c2e8825a8c07037c2f3c1a5050d173e4e9830312b5140628089f48b3b114402e459986f63f42280ca2f1eb213c6517876913a60b842768501097a13c4050895b060625dc5d08a27095226fc2998393186e28845a784551bd112a605084bd0a0213b41b58ef709521f5402684770a6b155427b44f1897a1404276810704fa0b8415484d51bd2391424084f109ed0bae1758a3d13a5))))) (q (q (q (ReplayFast.packedGroup 6 0x51e11a80031076147c69f825b028e09bc1738f7105120b3c40d89ad13f2257c50e89e9096624e20a3c25b146a051c1738d72828f000c022825b192228d411a883b0a3e34fc016837520ca1d1c32a823905320b84153815b0baa206c6288a0b00ee051c4948e7118090a6611c80770f06206c91587808473269c231823884b7000c41d851f1a7e096c13782e71ee20a2417382cf1036265419989e8851328ac4d389bd13e636cc4ac426f90aa000a12dc235000620ec28f8d3f008a096c1378c0105ce1dfc40d8fa9142509be6008f7100ee283450f89bd0f3227ca12dc0031076147c69f89bb1706367411c87831036157a11cca2b134e26f41cf8494846b000c41d851f1a7e011427684bd0ab223f47678223205e29ac2e9886283bf1dd42a08f211182410a0ddc27d061a00f20d7c50f0ff1058606c850f09f5048e4bb82ff181103fe5238a2a818315d453140a3838218b204bc4c1000d0236287800680bf1e5427e4053831a3cea00ec4f305ad000e0298813011a4704001809700be3dc4173801d04722e6c3ad80a313a626fc4fa8e9f12b5028e17381ba812f02340298acb0ef90236029881301462c1400181230472147c6e388f517da32e41bf80ff0182023487482e70eb6105c52e8aae811b048c6e380531026028c58280030a3e2fb440f829904b6023404b40c18a3e2fb43ce881f0532371c15f8773018216043b984af0ade150c7909181162216c47ab8acc8147048c00181df141e27944fa80a3143243a42fd843302c2095c173837c82c328846188a268147014c28f8a0f13a6000c11c879d10260afc0d7855101463b940b0897683bf000c029812304720b6c0ef823504ae3bac0ddc1bb20021fba11ac1df0246014c001823905b6087e51a8aae83bf048c3ce80531026147c001823905b60afc0d780a302c207463378aae835f1dcc62986d706dd048e029877d0562147c11a867f08d6048c25889a9043e0742091c0530a3e1df433f812308d6000c0ef8529035e074c10f8f1b1399077e0018053103a26540ef875504de3c6c50e426f80a61df4775881d1386000c4ca8dd51c4d08d611a826f04c728845178263143109be13782350006014c0d782b117c235ca137c053056208d45f08003180220740ef9080846b000c60080530efa3bac56c881304de274c4c88a0f145e26fc7128ee504ea0e4c4bb8235116e19743a184ed1dd245044fa86991f2908d6311896f154608d48a0864284df000c6008053056209bc0d78d0f139509be0298003056220740ef826e846b147c27682fb1d9d027e2c186cd0c960a243b982351ca2188444f8ac31906116404f846e812f1a2c5c38096854318844b34249871e0922122c49308bd08de77289768433163c229864882df115401181598a22036435f414b8c4602260d385ec80a7000c28f821900a6095c6e3808911ea0a6412d814b197201343488103012e023606f80130e9a1d243ba84c7011a16ec6c8903702b1025e26a84230b56027c122405380a62b2c10c851f0006025c33f846b116e087c27681d102c6234c57d80f79306261463f898a812f014c7758097097a03dc11b89d2812f000c0298eeb0a3e03dc4e98a2f132227d450789bf04ea0d141c9809715d21354722816e83cb27a46878a1282df3bac28f800309da008c73488b701f21a1c1bf40f7800603dc0b1c1af060e05ba07bcc010efd025e4c8809512b60be480c406d931e2d2c4ac4053a28207944e98a2f13ea014c25e852f0bbe27d425e80df0a5e1e4c43d8c950669014e00181e5145e274c8a082190a3e014c03689bf072627d457489bf09da0e4c3ca8a27203a1f8c19a86a30a5619d41a58a190a9e05f404b406d93a626fc1c989f515d203dc165405393ea289c51787a300a6085450c91e500d9014e4fa8a27145e450402991e50a5e286434e8e5a80a71e8c28f805305421f5c665816283cb000c46c81e4842b16048ea406d960a1e8c28f80530fae01b40698ae281ef1e7c28f800301ee0bec65c837f10c208543e8837b0ae2135217dc10301f21354722802281ef1e7c28f88bb0a6a03dc2b442a1a3821e7c28f805305422d3a165c51f000613b40518555059601b216dc2fb035d0b4e4c28995131a29f44c74163850a0b4c025848109aa386c79b816285a70a140268217067e0edc1698e1b19ea00440d24219843242cc00182e705b60df620589a885b7086416d80030a3e2fb4600837c85b742cc10c800305ce0b6c4d484178006102e4fa89e512b602ac42284b3051e09cc3ce880f1d2628641c582be86f7391478e8650865309cc486895a8433147c1948acb106e3bac56c821913a626a4517884b1dc20dea10cc00308161c943aa8c01132a25f44a289850cfe29d429782188817000c1bec2e70efd0dee25e855a86530b6c614800323410b6e00182cf85ce0792165c4f71c361572150c4bd01a615a20f2cafb0b5e1e0a0edc4bd020603e4085c38309a901b625e856880a712f4276851f204e161c5488ded1c7a008a001c1e50006076c6e3400380da1df4158851b000628bc21881e500a601b43be8ba10e8a06c46f48003082e204c25687c506f61cec3a1851b1dd609f428f8bdd02160b2c150830d09aa3f7c20f916d059e0ca2001c06d0562014c001826f1a910796029806d10262f7400182db0ebe21442a8875b03ca) (q (ReplayFast.packedGroup 6 0x2c44228077123a324c4f642cb897a13d427484f685630a1c0e88a0914c20ac215fc4eb097a024c15f84cb00450afe3d6816f012640ac696833b03ee08cc026845d0a16008a158c0031422284c40a8b6482df13ac27c867102dd0a3e1df877521563b4a143c28703a20a3c60e8aae847308cc8ee420d801619ac3dc820d0b35079641e86bf0e261c54255817283a3000c0f28813047228444c488151046208450989cb141a01bc0e84289800601448f391aa84730a1c14781e5102608e44118289053637d4557429b8ee61b0c311890500de074c4038f210aa63262037c6230d861dcc3098e2104ce1d0c38d8eab00dd0a2614381d1051d08e6001891d04710a1e0f28287102a3362143c003050e18444f3428780062abc4c9426f8d8620cc8c74257800627da11cc0031a1e279a11ac4eb0882452a0b0c4eb02c108b63378cea844304242ab84fa8437117432941f98006103205bc655016e0e620c3c623030d07960018f6a839319bc8bf41b18956062609d8042830f19541cc86bb10d503ce079859b08da0834284417384be001a0b2c00b045905663808a2082af0b841738eb30525009e0198026816f1aec05b412d800609d42f040f786b605a443e40b58006055a058c003051e45c413a800d136d024e0698add02b101c60168976808b13dc22e801c80870d8c144402d907a099c18782990169009e13386231751002e00580038086009c0168003030e334c03880928007009c001804505364502016c0272166095c8a040278126000c41d826f0006024c47e84ed0e761d1c3c3883b0ac20a6c021851f01ee29ac0b28a87005a1a2c5718a2f13ea04ec19a852f004e02c418a40f78126147c00188fd0e8a1d0c0218a8c804f000c04988fd1076010c3e2802681631f9c7ac838b014a0b7c35a84008127000c41d8043008a024c4bb8187145e147c69f895b137e02c4060c9a90b3e0e7c178867a8163000c1ba883b1d9e1cec28f90650086072418582210161024e0228093005902c64338919050d024e5d087470e8a000c1ba80430a3e11ac43f8aa30d0a02842fe891f05590116001883b0086300402280b112ee26445078dc11c4a024c001883b0a3e34fc4df804312ee059c022804714da1d144ad82fd04ea0a5c71d85a0816302c402181211ae502c6021866e812722c4513405f9e1e1e02021c003008645041b690e88087000c021805f05360ac202fc0430126017c01981f880bf024c021800300be2f5c1738c0103ca28ba049c04300be062412b80c1192248ac0b9812d13f2010c07b8ad9096602c439c405f80863bac0498043006607e4173805f036227b44c28f0113b107e6001883906ea2e8456a8e3307da348409c8aa31f860fe20d8c1b10a5e12cc0608ad9012630047b88739211615d486941b182e6010a0c4c003061e099c3118b79000620e40c48a6b0d0a11ec3e84189800620e458740f780060c3c1b283a916ed024e001830f00be010c1338a6d182a1d0c3a3873b09da41ec28f8c1d10fe04b460080f7012625540afc301210104b600183750361024e2f38c1d03122dfc0c689f10d5a0644840405f8086000c60a8a210f2227d441c8a6d0e861cec3d184ed137e14bc02f89a9073e024c50c862313760b9c2b18ad30a75024e4fa84ed0a5e1e8c4df8043000630540af8a2080bf000c0218a6d0e8e1d0c60a907b0259010e001802d0086017c14d8a2e80bf1f6c021802d13ea030451089e500be024c4d486450469024e0168a190182000c019823880bf00b455e8a26808700b4001809300be28bc3ce804282033a744f2405f805a017c50c89f503f208d2049c02d141e017c50c857313ea26a40608a21012628bc42284b30f2e061c4c882730435024e016805f1432030451089f50f2200b4513869b000620ec15f405f805a024c4c8800310760b2c1878101137e09d41b68a2f00be30044fa80c11c4a324c11a42cb805a000c1b68a2f107627d40608a21066a1e4415fc2350a3e14bc69f85628563000c41c862511e219fc8cc879b056106460c8898c8563000c133883908fe28547458243095a29ac6c18a86825b000c0968a20853304e41d9840282e7000c41c84ed0ab21a1c551817317110a261bb8400843f06341e440e98d4648ea016c02d01d2061e0c3800281d3000c016829b005a0a3c001821f05261524074421f800600b43ce821f00871dd40218593125a431c57c421f85ce00b4147821f005a0db4001425b88460a3211cc30f0b0218847f985d683230c044ab40818f2a21241e48ae104f20e7c04041478a9e13ec06c80068243129c0df4093800620ec4dd4071800620ec1ba81c906160604049813b00e103060228002805b000c01688fd0e8e20ec1378147046a01141ea80c1189a297412d81911b7e27e450e812119ca27a20c8ca5d10362ffc07b40c1800600b441d826f046a011420980c1032226544f4895f12f61d547dd4191903608e43aa82d28183104c4c7875505264202016c02d0322030457f8994818337d4060802d180208e640d90fa832337d40168d72818300b44c78df5155e0c044ac402d828e08d400180451076147c69f8ad907aa00b41ba9065039219540ad8221032208e4648825b051236fc0608a128513206c62889ed20ba282212dca2b13e6278c63f8a16847309f4001830b039226ec31785230309) (ReplayFast.packedGroup 6 0x5668a08039816200e402889911c4a04b4422847f001501c641882ef076a1d1c2b286c905e500e600180b1145e264450784c700720564409847b026a009c03889a9137e09cc0d88e250016061a0acc039000602c45178991141e05640b48167026905a651780ad815a274a0b3c0b1070e26440ac855513a505660588a0f107a04d401389a900e226fc0d8818712b627d40558ede80e302c401389a900e227d209ac9770c2a279201cc0030162283c50c85fb13c9000e0588991141e0e1c00189d30ab2000c05889d3145e264401c80ad93520ca44fa4039815a02c41c38a0f132228bc00189d31bc211ec3738039137e04d44bb81670862195402385890d761eb43248e5113ca22a40c68c3d12b504d60588003070e26444e9847b0aaa02b6058800313a628bc4c88a0f070e22d450c857313ea04d44d48c2904e60c8c25a8ce3015904d60588a2f000611ec45a8387141e26444e98de10dce00e409a89f5143226fc26380970a5e10c404385070472122a04bc4bd09ea025a09ac0b1070e274c4c88135141d025e0b0809300f2025a09aca99144100e613a839316de3b341f685c502ca1224115816702d2093a001c0b1145e000c26080390cb602c45178003098204d40d189bf132200b41d4897702b21aec69c80df0d3905665078159070d068e05889f5034626a4038c0b100e1068e05883871322283c016855c826b02c450c8a2f0006130401c83df13e900e640980b11322283c1c38039144204d45478187816227d427a84bd13220e1c1338623004e26a407e89bf02c21b1c7098cfd0e360d14255821706ee3a6c00340fd84e60e7c07e4135807202c470780b1143227d4712888d13c900e627a84bd0162264450783870a1201e44fa89bf007228642ae80b1004e03de4d480719146256a01cc0b1141e0e1c4c889bf0aba02c4507857313ea204c4f284331d3a172c3ee818d003e26a47bc895a803f099c1878dfb16fe0b541fe829901663fe2001c3d5016228bc4c88a0f070e27d40018047144203dc00f8a27066a301422086f10a6e11ac42c8877116204d200fc0b11322283c1c38a21098e007c297887b0d32383c0388039137d007e0588991141e0e1c5108047097a13d400f8551137e0584363803980722a3a065c3a9185500e641e80b11322099c3118027231e256c67e89a9068a2eec815821707163a6c0d1401f8b2e2792001c0b113ea28bc4c88a0f070e22d4263801f144e045c33180f7030e0714123897702ce21f41ae80391352000c282821e80730e1c5078a270cc6091c4bb816710fa0d0c3d68589116a131c1d482851bbe0ce40fb803912b609442348417009a032c31e42518cc621f41ae84b301ee213c128840b167615da128c6630e69091e1c38a0f144e198c07b88b5098e00644d480030a0a141c10fc84710f6103423241c58f5a162425e84f502c201e431e800706ee455416e418781620e1c5078991145e007c24b8a2680f313a4216401f816227d41ea8991141e0e1c26386e7003e01e4297818700e226fc0d8897713ca03c41c3816710fa0d7407b88b5108e21e4128803112b506c635d883d04ce188c8c7871b03622b72038c991070e13bc79589a9069201c20c3c6bb0b1220f45078387098e19540c3897702ce33344df87ad11320adc03f8649179a3f5406f8e511c8a091c0e289a904e62a0426a41c58d76071445440798162264450783870a1226fc1a6851b10fa056c0b389770c46009c10f80788a37283c1c381870ab903c628282d6803f02c44fa8991143203c400f89bf07be142627a82be81e302c450c89f501e20f7e29780b113ea12cc1ef40f18162283c1c3899109ea0afc4df834d0cd219ac263851b132226fc45a80f10a11157666689768ab712cc205455989ca289a2aacbc3008e10c216ec1fd05ba117487c45519322007e00f838688cf458c1c3421f843e26a2005c00b0c85000e00184668a9f002c4f044ff800613fa03dc00300f50036001800c8a97000c487454980061baa261c00b0985150e00188ee8a83000c39142c980160b2229dc003113904d600581348043002c010453580063f12296c00b189d09ae001826a888f000c223452980062b9220ac00b0829149e0018c6e8a3f002c525451b801630d228cc0031a75081e001820683d7000c0f5451180063e22280c00b21a9038e00180e289fb000c87341fb800607ea0f0c00303c1037600180dc89e3000c8d544ed80061c22269c0031781132e0019160898f000c48e44c1800641e208bc003022d12c600191f6895f002c89e449d800642a224ac00323dd124e00188f888ff000c898447b800639ea23cc003194911b60058b2888d7002c726446380163922220c00b15ed10c60058a50882f000c699440d80163322205c00b0e710fe600587de87db002c3f043c9800620fa1c7c00314450e2600189aa870f000c5164385800627521c0c00313250dfe001895c86fb000c514437b8006286a1bac00314610dbe00189e686db000c1c3436580060e021adc00307110d2e0018384868b000c34a433f80061a5a199c00314210bee00587bc85af002c3db42d380161ee2167c00b0f7d0ac60018978850f000c4e042398cd6387a058c003123a07441438a11141202c47508a0c828f1eb427a82cb028e117422a81fd047102c6001800b050e0ac402881d11922))) (q (q (ReplayFast.packedGroup 6 0x14144148071111e25dc463895a819f033c01c8001076a1dd436185810c3e0acc82f89071df246a40d98ac8819f11fc0008071015b4204127895513be3eec4b84001a282000203ac815035d008624a8ae904ad0006010800108f603f403a80ad132101d623d847f14910086000803900ea187c2c0877700420a1406783bd01ee0c6429182d91ba6108c01540f780ca1ddc73a861f0b020b4458d81ad02fa148409b82df02523bb2067c001007201d42c0877700420eec30f89730d3a0a1423d8e750d8e001c4a489071df212ac0d984390d06374c596804d07d2033c5d586551de60b0c19b834301ed03f61ba9175145d03de23f80f705a60e1a07bc47f0c19008601c80750002187c4b9877708f639d42c0802101ee0b4458d8a451786148436284ff22da1d3c26a8b8f04e202540ad847f052e1dfc4c840f78c3e056427f8182800301d401c8e75004220f407b813902ca00041ce83ad2056133a000c039004201d407b8165109600e4010807501ee0594000847f04561dfa000c039004201d407b81650002264407e8a2e800307047b880750b8211fc05881af102a22f44ca89f913d226b44af89c3227202ac1cd834d04ee3d246e681410001059609c8065107a39d430f85810eee00b40b284d702b213fc0d98f650756374c37d916d0bd1059630f802d030503de41e803900ea39d430f8581004205a40b2818920560eac34785210276103c07b80070e162df42958499235212dc3a0873b0eee320c19c838b046209640b3895b13ea311c4d4425993f226b4623895e82cf059c40a838104e60e22118c47f0efe16fc517418982ca00e403a80210c3e05a427f81830312212c115cf7108fe06bc10fc81513d225ec0f2cfbb12bd06be1ba84b102cd0626010847f0efe28bc4df89f5135214bc27741838b021ddc4b98a8b0e9e191c6e94165807201d4363883d1cea187c2c0802712de099c168918f0e36148432a84ab000e06240d58f71232245b426a87cf0716059489c8167132203f64df89f501fa26a20b3c81504ae0dfc749838882cb11fc5e88548828b252c78c89c481ef101420083a9062901d603a802101cf039c4f2404380860dd2066c88b0711031e4dc8605136101d6010847f03ca00dc021c37b04ae31fc1b74021807200842c0861f00862644517807502ca05144fa89d312b6143c5c589a9018e12f40b340758042010c1c38991137e28bc4ad807513ea228c4d487770072019413a861f0b02033423d89d31866171434c815b1aee17a2066c777097a143c30f8581107a03dc06681390766135c0d98dd3100a108c26883f314bd01d60218387137e00e4010861f08fe01d4281850b0d1e384c294407580421b1c0218a2f0072187c2c0895b030626a41968075000d060e45189f480eb00e430f8581095614344fa88a313521ddc4a4890700ea17a40d9819f08720a34341818314bd010e01c802108fe010c0b28220828b12f427a80330d8e0594275861f0b0206bc003832d062606c40ac821f028a034c18e81db00ea1d04521421f89d613ec27b80d31b2906c60d59100835f13ac30f85810956143427d8e7501a61a0c02641458c3e160434783e5028a469c12c82310e820d6c19c41a3907a142c1b185790821059641e84eb1cea12f427a81b1042a40ac0b083770d8e001c677825f1a6d010e021837513f2059423d8c4082cb010c4fc89c30072008430f847f01ee257c4f48fbb12f6009c4d680ab1e920634066852b0a1e367c2149190808700840d78043050e095c23f836f06fe3eec158802711460e22066c4f5107a39d42c082d1027615e413384bd0c3e059439d81db09f613dc20080cd06f239920b2c58105a2187c7558007019a067c82280751dda2aa207bc61f084e19b45aa84871be5031e14284eb0b0619b4049843d018e310c0038e77166e0fd42798160818f1b0453b4097907a1894133829902d1010e23f8036804300e423f804308f6087c1c38a2f1bc2008404b804705a500861c38de113a600e44f28a19132226fc1b28275072617140ad8ecd02ca30cc11580211c1e10cc2c1866d01ee031c0d1425186f60dbc12b84cb162a0e3a127c6070c0a25a204bc4f5097a058404b85830cda1afc3bc84e321f1088623d877e843f010c0d7c47b016103de31284f5097a160c33684e91c5212342c2842505a22eac1468220808700e4021821f137e28bc50c89e513ea10cc07b89770c121b7451081a389d219b42c1897713ca13d425e895b193e106c26a85bd1c362b0c0d784fa81ef068c07b421f88fe087c123c37b046f3c6c1b7421f88fe02c440a81e5943a3c6c4f4404389ea0afc021883d09ea12f427581610362001c12f818906ee1a3c0f287791e7e0c5420183fd205615ac2ab8425090a114400e41e5907a13ac0d884f5097a0584003825f03120ea4142883d0d1e07942568425047a447426a41e5a05601340f783b6836313d425e84ab0a1a2df427b868f089a0b1a021c267027e20f481583eb0d1e04ec2bc80428347099c312813f09ea0c3c0c3813b06e1061e41e85791bf6100a0b4c66d03c903c646b80f1109d059e3bb84eb01b2176c009847482b3109c5618df0816311fc3bf409189d6024c0a4845d08b608cc04840398162264450780390eba056403589bf21d2059c4e9823721d220c448290b282cf20c41c3806f0ab9) (ReplayFast.packedGroup 6 0xa14001800d0f520efc3ba88451ac2025c06f8c8118422cdc369851901f2117c016400b824228bc0008a2714321a8c00183c9199e27d40ab8001000613c41fc887b0a5612f427a84eb09ee13ec77e81148013231408780ef108d000e036800305ce002c0048d03028a013c4bb40098016000c173806d145e27d400b804f12ee0b8c0048f6301c1005e0368001145e002c00182e7144e26441c38a0f009e25dc00c84968017000c173806d132211fc50c8017108a14f4510812d0af6002a00bc06d0006333c027814112ed000e03683871322000c05686130f5226fc1a691e70002462c23f82cf00da000c05686130f5226fc00080d708fe26441c3834d002e42cc3a291e7025a462c2818467052a025426a8423067a051a00bc00300da000405683871322184c3d489bf069a479c8c5847f059e000c422806d000202b406b89f5096627941c389910c261ea44df834d0e8a479c8c58d030ee6289c23f85030a0e14144ad82770aa2014c4bb861b00622f2c04a84d50836327c224842b0dda005c0e54147876a365c0da8acc80a731344d480ab1a823d24214805281af01b44c88003015a479c0968a210002340c4228a2708fe283c71288b112ee27d425980d7028b0ed458b40d7a166102a056c06d143227d40008a27015a288455e89e4815b01b40018a1913ea14f44d48845096602064f28055886635044ad4003a28201540368a2f13ea0004260887b0006051c0368055145e27d429784b30102000434c833501ae03ea040c0550006051c00084c100da28bc23f9111137e27d4297887b09de1a6448389a880ab01b40a38003000228bc02a8335010213ac51084c1144e12f427a812b1352301429584fb01a6386c26a8425084640ac0268233003a07cc0a2833881030004260806d145e11fc88889bf18ee00244d44055828e071403689f50006051c00084c1145e289c23f9111137e070405683a108820154429887510ca002404089a8800700046fa800282cb13e42c1867708aa10f4252414780da28bc0008a2714321a8c4fa814112ee0bfc0a3815f884228820a3c06d12b6055c5178001144e286435184c113ca47148f284d9135212f429583a9028d050603689f502ae000408b8a2f144e286435184c113ca18048f284bd09ea13ac26c852b09f6034c70d8abd09aa288421281410099056655e8a2082af28bc0008a2714321a8c260847f222226fc0e08c7713ca1804219888d015a0e84220819c828b0e2c28041418cf20d8206bc7ad07522ef410a406d824201b406b8d0302ae00040a0837d08fe0dbc30b9080828301b442280b1104200044f984b30242184c3d481fb03a2340c03b847f2102104c62689a712b202ac6a08f49085206341ca406d800213040368145000213040a041458002130405840098c4216043bb81ad05c629145bc8a85000a00247288ef11f5a143c0a441418602000423f819912b22c9c4a6412b89d616042894121824200041be837b0bfe0e0423f815f06fd048600081210256078209fc47f210104ae00085f0824302c4090898b06022552036c06d130a11fc09541378a7a0032090c06d0bfe11fc87d40fd88ba3712061c16100f2001a036c00100d902b629b83a316dd025e3ba8ce1001900b628b804c803f29748bf40018002007c0168071132100b60008163003f007c00082e7005a06fc027c4a71cce264200fc001003e030c02782db00e302644e9400ba1d2002a027c01f018600041738071037e0a4c733401f80020b9c170804f1322256c17e82f912ee274c133883d003e025c09f8625068220f43478527027637ec6988404803f013c4c8800112b60be44e982fd12ee27d450c8a2f199e283c4f28597141e27d421985fb107a00041738c7f0b4612f427a818d00f2007a027c00105ce0b8402789950702262c40a812102c6099c41e80fd012e04fc3128191015a3c341c5840307fa04ec8a6836c81fb013c4ca8381102a24f44c5404f80020c044aa895f00020c0414982db129e0b9c170804f012e06443568b15129902b61d48538809f0004180837f102a11fc5f2895280730d44283896a800300e4000804f0eba02b436185810c3e0acc77c90b3120e20c424883b5078e0b0416683db091d02b6874804f800200e402780ad13a604dc36187730b02187c1598ef9031a07c44df8ca701fa26a209bc0ad0002014451080c3025a211423f8a190af6002a056c04f000200e405686c30ee6160430f82b31df2063409b80fd03f104de00088310d8600e42c0861f01ee1dcc77c80fd156e074a07ec8310d8603dc3a3890509220c6424783c707b503de3b981c32302201a067c48f1fd22302056c47f048e013c00080c30162208c0a28206809f000406180510072033c02789f5135204b403782b3031a0ae4055895a80df2114259895b0dc62792027c0cf000200e423f804f046e0dec159818d03f1013e0678001106600e4027806f0d4a3884347813b062a0af47908007095614845be404f88fe02b401c80cf07aa0004061884508fe013c7b880f713de268c4ef8955096602ac26e8e7300d202a42219080809f04fc31283af0f5201ac1ce902b0e8211840278cee81ef11fc7b880f70966276478c894e81ef420430289d91336170c4a640cf8002014400683d5018621143ed86e708fe033c1c388b5008e26fc1a682d3059e)) (q (ReplayFast.packedGroup 6 0xec27f8fd5027613542118fe5004a1d3c75b84b8807700040c1861f0b021dcc41982b3007605b20c1c0010c3e16044d2416d836e018c5558b9281af000473a8e530c3e046402680a10502035a0abc61f02321aec2138df11c52381424390110bd903360b680cd1bea055a066c0cd0cde368a066c16d019a2adc0b940cd803e03343a888310f860a6a0bec30b076a0b9425f8d1082db05b46fa8da282db03343a8801f028612ea0b4c38b0a56417a06ec50701b9050e000801504dd03360668df5028503fe000877718d103ce2ba80f2819b05a423d80cd07321d440b680ff126205ce4e28611139505b60b4847b19d505a63a8816d043e05a20b6c001003e188c133801522ea204c38e8a4d090505a606683990ea20b4c1a181c90002007c00a883d090503fe4d88611136d03363a8801f01fe03320b1c001061a180c8df40ff82c6014407f4163803e1d440b180cd9bea059c8bf4061800200543bb827d00c20a2c00d86cf0096113c32680cd0401059e14484c082c7007c028875102c6087c00f816304590496000830b04fa368435d883d19fe04c49048e6d22f60804026805d08a61932038c0011fca117403883730249058e00086bb002a2c4a0abd1ad19d5051e00084e90d4d050e2608cea828312f42748589009613e425041318eee163208cc0010b02438a063c34305a500ee000827d0d861dcc44d830b1642236c3a19033025237fc417401f803e0dec1bf803b018e0df42ff811906f614ec12b8845096604c46a083888263000442284b316da2c8208cc4f10f050336000830d0bcd007e3a880c7003e07846a29080803f1d4400f80c78076031c14380cd02620ac41bf836f00620dec303838500a20e3c373884504ae14ec1fb86b10d5e0464465413f9f760dba098c0c706f600ec1bf802d027e0e241b7860504ae0f2c840402d805a0cca066c001018e0dec01d8051071e15ec1e08389019a0ac41b7912b04ad0336000837b0d1a131c2a340c7807603340988da3018e026c09f87ef00ee18144a689c513360ad44ec413f8c4a0004418832503be1d0c134413180020334346809b1b4504b61e0800081bb0d4416740cd983a368a01dc0cd025a0dec1ba80dd025a03341bd803b027e1444000803b019a04b41bd847b06ea04c409fc00112860ac4303813988f61e0a098cb4709961052096c0cd01ff1d4411040cd81fe0dd4066812d09820dec1be91e504ad04b607f803b019a0dec07e825706de0dfc35e8388819b03fc1bd80cd06fa17fc087c4c10f05033601d80ff050e00041bd868d05620dd405180cc81ff1d445a18a1d021e03fa090c00104fa0c2c6d08057127d043e0008b4300761a34084c97b0ea207944f440ff898203fa02bc4250b0619dc084404989f2012402b40718002117415740578b0613a4038845500ae36dc7ed405780ca143402b819e821300042d48a5481fb000441e827d061633fc6d0868f127e109428e84cd06561354242887100ba112c2de8dfb054a0ffc1fe813902e503be00080e10d1e035c009832b02f2242a06bc001097a13d407080d70d1e014c26a887101dd014e0008425084616cc02940ef800213d425e85bd09aa24cc02e84ad08a23612070c00109ea12f409d83730142042426a828104b5035e000868f14aa1d2c43884d50b5a2a92058c00109ea12f42c184e91ad201e4400843f01f902b6000883d0616012409d850b1ace15e46fd40a3800233fc185827d097a368427a868f127e109419584850b3a135204fc00100e224fa04dc24f13be18744b8409988ba0a3204bc451033d01c6025858309d236dc22a8fc680a73f9402e9186809f000427484bd09ea0b2c22e84550bfa33d433989971c7e017201dc03b066600b41bd403ba2ea20545098a1d005b17e405a4017800213a425e84f908aa14cc04d82aa8017000467f883d06160a6432a83990d7e1c62004c00104fa13a47118d6100ba45ea001c2910003000c005899113a60264005899100020e1c00189d309e210c4004800b007628bc01683870002195400b918a8077000c005800109e2013c01d831b001200b402985f50305013e016859500161f6c000800313a626441c380090b8213c423f89a9185204c201dc47f0006002c3ed802d00a6013c000914109e200ec888406d89e6030a01dc2850f5a00243bb8581000604ac0c1874f1ac211bc06f86d903fe382c2d883b700761942029c00b0fb6450400485810c422c6c34c8053137e0a140d68777148a32fc16f80a513ea3d6409540538006002c4e9800109e230ca027c00b070e000c0008335028500b6000800b144e0e1c00189d3005a2642005c00302c6002c000898f124604fa01dc51908bd005e3d2809e8017000c16d800109e202c2004c12108fe002c0cd8009217a0e1c00189d30002289c50c89a904e621144fa84b309ca283c6f088b509e2118c218854f0caa462c33285830076217c205857f185a056c0b680a30b710026005819b0242002400180708013048450c8001144e18c400581210002289c1c3800313a6066c0048017005b139450740098016211409089f50002289c1c380031bc2274c0cd84f108fe26fc124895b04ee046409089f521d228640008a27070e000c6f089d3116a002c0cd884509e211fc231843106aa153c3328009108e213c21a88ab108210dc2bf85c6802f) (ReplayFast.packedGroup 6 0x75656b800083a70c2c00040a1814200020e8c29d0001073e13e800083970a9c00041b9855a00020cfc2a90001067613f8000830f0d9c000418186d200020bfc35f000105f614f800082f70a8c0004179830200020b8c1790001054e0bf8000828b05c400040bb86220002054c30d000101661fa8058811f11ec8bf4059800213ac13f809300b2023a052c00109d609fc586809300b20fd4047c4f30046030c22a88fa80b300040498058810700040b8825480b307fc05c85911e0e19c4190401f8002007c170808307ae041c0e58083014a023c2788058814b020c0c3801e811f023c028801f010606740eb86e7020e0f5c422807702f618448b28813104624144a589cd138e12cc74e842f086602a2041c001011e007c17080a51b3a0ed417280bb106a0f040a88083080618b478281b90482155c3e440bb8002023c052801f1b3a060c33783c11a9a067a052c001014a007c05d84710d1a05f40e084c91a8a353205dc0a5011e007c05d8143038213248428821064d02ee26380a5011e007c0be90850eb6023c422801f05ea25340a9894e814b00040478775003e0b841da822905ca2c840528901128201740ea8fad106a0a62052c00104fa023c59080a5028a211405d837b04ae12cc29d8e8681770004047827d028a0f0459080a5108a02ec0f0882113e612cc8648e868177000413e8145078228d48b2408f803e023c1eb8001003e023c08382e10176072e0bf8901204a13b422c80a10066017449d834a817702ec2608059898e01620cfc959061225d2047c08f0176130400f81830ea2104c87d4121800204c413e8da1127e109406f84d500ba1ddc2288dc5087237ec1988ea51de237fc0cf403999f231ec01c8505108d023e00081cb024202ec260801f08e2131c842808f0991072e00081211fba0ecc13e907f03761ddc05d84c1003e0b8403085e71f5a30448d98df502b645940f54121824202ec260801f02fa0bdc0e041218002072c05d84c10242073c807916504a1072e05d8a35098e130487d41a9800200542c4814100360ba428580708177007c05d81a9020d02ee0d4801f1b3a000405d862304ce20f40198d21002a1c720e4cfbd000107061c482f506fd06a600f81a901760f5c0dfc0010c463f748278da5024e3ebc73241a98176007c01380fd0cde02d40c1881509a5049656e812483070ac4184837e8177007c05d81070176007c0c183d6830f0e14183837e8307000405d801f1286060c0c385f9033b254c18389ca830f02ec2a5847b21f5060e4aa8307139902ee00f82e101760dfc18482f505620e241bd837506de095c63f8075800209f400d851d0c06099c41e8299030e155c0c18af9000e11340cf84f720d61cec03a418381663bc47d68c110f8e067a05dc0bb0ea2007c05a8815013643ea046c50d011905f64aa82f5134503360008e531a8e39bc7e082431b3502ee000868d003e02ec2ea8815019902ee00f818302fa27e40008a1d0d1a284c67f827d05c236844f48e9d00022874219895f0d1a284c2fc84b304ce1b9c03b869922122b7451286af01531ac405480bb2129060e000868d04ce002c3a8817d143a284c000801f05c2099c41e829904fa13d400d81870aae007c17086030bf23724553841b02b613545bf906b03520fbc0cf417d8002205434680cd8ea2307487d40b5a2d225ea03ac63b07c22b5a012c00115ba1154805853322ed00860008fe508ba1d2c27482671792086c3248b8d115e08ec33885270e0a079a00fc077003e0094143802100ea211412b80b509e20f54681836f019a05441c48279007a0ac41bf80ab006202f405f80eb00d20436739810d033901a62598068807b0004188803c82a3340c0a2817c819b131c0719080816b01d4012801f0ee6008440980770d860dbc05a80cd0b020acc30f8ef9031a11e40a3c6c301ee1d1c4828491091e0f1c16083da816b0dbc0a182b10c3a02d4159803b0366054203ac021004a0a1c1ba8147071209e403a414780421304012847b01fa0dbc066c4c71a1e0cca010c02506de008459e837c80430094010801f019a01dc159818d028e11e40a8c0010566060c01d8c5b02f205443478681126d051e000814706dd06de000823f002a06da010c02500420df459e836e828f06ec0df4113897a051a010c02506ea007c06681130382009401041c186de060c0dfcb5f0561044e0668001003e00940ab836f0c3e04642c08e75097a0134050850b09aa108c0da828103b61cec5d2820516be126c15840cf80021ddc0ab861f0232160473a84bd009a028428584d5084606d40d98281174a2f1408940cd804a131c1998b9706dd0096000801f019a16040129175102611ec8d688230ee6187c3618ef901ee074c0dd80cf092106de00081bb047e30e427e8481084600cc0268fe5043a088c1dc41b580023f941468ef307061cec822819f235204a48de41af87a20002012c001004a03343a8801f07a2104c840419d90a621a468f417d800220d40be419980020cac2db85bd099a2bac7ea84d500ba24cc15182a508a606620cdc00109aa16cc211890a83332b1c6c241918002160452a84bd09d205042998189009a117402981f5132e17740894189800212f4575893307e213520b6c97b0c3a27a2012c001003e03340ab861f0232160473a80d71ca60134050828101be)))) (q (q (ReplayFast.packedGroup 6 0x1401681bb030604e4016800502ea007c09581d3075204dc73a8290805b0424016847b01fb0e1449a837e805b04241bd837f000a007c09f84c101fa0e241b782570d7a00b209fc109000a007c0fa8446821300148b2881508f6007c0fa8108826f067401e817f0eee074c1d4821f053e0a5403b8aed1d4a05c481a8c1104060fec19b811b002102d600f819d0c3e016473a8119062e088402680a1033d028e3d681f309e606cc12c4093833a00f43d68581084e187c33686bb190638a416e86490bda34743c28244811f08843d6819d011d024627584f908a213da047c1eb0672034c58c407b897a1eb40b284f50442073203bc04b02f2085202cc1530c4a0824481868f0087028411b402d897a028c3bc82e5058e0a4c17384d4801701640c387ad033a024c7e98058800b002c199837f000a0df40168385060e42e2016c01f005a010c02fc7a90c25010e016800b000a0df426384c100860ccc00f816f052e36241c7402d803e002c1bd805f026e0704016405f80160014263807b06e9010e158818316ad001600f800503e2002c1bf8043000a002c1bf84c7010604fc158400580160dfc1bd8005070a0c1c016c00b0059010e1c28307098e023a002c00b0122131c00f807702fe001400683af1066070415e805e800b00140058042800b002c1bf84c7108a0784005801f0666001440980a50562060c56040a582fe12f427a81df09d60aac15e80db034a0dda002c00b012221141ba84cb003e13ac1bd8333000a0ac4015909b032e0e22002c01f001613ac2638005038245fa048c00b06fe01441ba8091014a05d405a40a5801601441bf84c7014a078623d8f6107090296005809100a20dd400f87ad06fe029401580b587120f4c12b40a580a2007c3d68251000a0aac14b824d0ef20b32048c051003e019405284bd057e05fc05a80910a16139c51b41c389e242b2005c01f03c21ea400581ff093a204c8d683af038508663b987a9108a06742c4807f0d9a03442a18d3905160f0c00741ff83c2002c0f8801e83c3002c263849d102a11ec260895f010627a47dd897a83bf13ac0ce8a43011a13ea08ac3c90229073603c82530185069e2c4819d028a069c33341cb94b634aa0c5c4bd09d606740bf80bb0556006c13a84f905aa134422884850aa613da0bec4bd09d602a406591d504fa13e41104175803e06743d685890eee03440ff81b3026211cc36c817d076d05be2c487ad033a05fc05d82ab0036005413a82e301a20b5426884530432178c20c410b802a0b72065c4bd09d61ddc07f82a70552162c06d810a80cb007c05280648107007c0bf8015107a0ada005c4c70016020c065801f02de022e006808a82df2084028826b03c225d479289a682ab1ea40ce8233077e1dd461080df044d020e00580830197002c2694083902a020a05ac4bd0f5a06740bf802b0ef20b941138a5b03bd020e4bd8a13016a2b02032c7ad033a12f40b78093044209dc19d8a5b0466072c1628226805705fc0658a5b0529002e263801f00160194015882309e2252c0aa8cad210100ae032800b098e007c015800d215900ae032800b098e007c52487a9033a02a40418163077e1dd4147858f05b2062c0158d5e80cb002c23d849c8017007c0ce817f01760aac14b820104ea0b54032800b108a1ea414383af00220a8c031821280170194648801f052e056c00584c7093a20540ba4065803e067400d817f01760aac13a82d5083e0b8c10087ad0b1e35842298419000a1de442282870022019421f4005803e02ec14b817f0752377c7788005039a0ff42b683fa80170e6424e88210016014417484f08017205423d800b22310ba642289f30966007c09b8d5884eb09d4126400b8732007c12887ad04ce0aac14b824d059a002c3bc40a5814a007a03fc7730f5206742c486cd00fe0342173c4f90a1608dc0bc804c85cb067427584bd0e9d0116275804483bf164426f400183be00020ddc1bb00010b8e29f800085bf172400042098412000216ec5150001089e1138000820b041400042dba04a000216ac5450001087610e800085a7200400040d181a20002168c64f00010b363fb800085972d1c00042c78a4a0002161c30500010af67198000849b093400042b78906000215ac3b900010abe67f8000855b2aac00042ab91fe0002154d00700010a9e5338000854b24fc00042a396e2000214fc63b00010a061408000853b250c000414d829a000214dc63900010a662fe8000852f29ec0004295a0d20002141c28300010a4e43880008523359c000428d9eaa0002145c4c500010a261978000850f2b6c00042858c66000202ec05d000109fe7f2800084fb31cc000427994aa000213bce550001005600a8000847f08fc000401b8036000213ad12f000105ae75b80008007000c0b5427392020002138cead000109be3f4800084bf0f74000425b9aba000212cd0e500010956222800084a32c34000424f9dee0002124cbf10001091e2d38000848745ec0004241a442000211dd1b3000108de59c8000846740540004231a0860002116d0ed000108ae82780008453394c00042239fba0002110cf070001087e4848000842b3c2400042079e0a0002100cda1000107ee6b4800083f3306c00041f5996600020f9cc6b000107ae61d800083cf31a400041e5987200020ebcb3f0001) (q (ReplayFast.packedGroup 6 0x131c62285070a0a0104603403580ba001406f8a0f098e35b426a402d81ca088a003c005004e11ec4e98021145e256c5078001005626a46698107185227d405589e50066001c4bb80310c2a02f415d818f083a0f34296807d032600d2003c001005612f427a81610d8e13ac003801d028a052c8c48e51093213da00ec0051852334c25e847b145e007406d8062800f000431184f5097a0694003825d035606c40f1919102f6102426a401d801e12f41108f2b0a56024400e4027800a0084517895b107a00b44fa852f0966009c53a89a8804f05fc000802703a60ea414a813107fa09940c2402d801e0014000802102fe283c26381c5097a13d405b80371c4a077c09a80550e7a015c6248161005a13ac41e800103ae4624286857909ee0f9c226899c80af12f427a8161005a05fc0ef84eb107a067406d81a506ee001c19c840f03de01342ab809080ab13ac25e82e5054e01da027c00f000a007c5108a0f098e0b240798540806f00540c5402b8eee12f4275811305ca0a9c06582a90b1613e428580db04be0132010c00512b626fc01089d30056001451789bf0042274c23d800113ea00dc8068112806f0014007802984da283a010c005004225dc4df8a2f12b603040108001039e074c10082890262037c12180ff00ba00a409284fe80530abc00084f500520ec46fd808d0d8a10e422b849e805300040e9877703aa0a447788fad0252025a010c005137e256c01489d3004200ae0ec89a8805300043118267004e005441e886b0e3a12b40664021837e000200bc9f52166156a004cd0713e90006002800113522794004884513ea12cc02a8a188003001450c89f500022794004884500a22884373829d0222256a000c005001221144fa84b321d228644ad8001135202ac00b4001801e001426380090042274c0288047001a26fc1a382cf000a0024028895b108a27d45108a190dce140c0a780050012014400688310042288450c80a9000209a44f280330056056c120823b0206047c08e834b156200a437f825a805700140078a0f0bf6301a012c9f5096600140404021800a27d4004812d00de26a200bc80f13c9002600280e7000a005c4fa8009143201644bb802102be002c00bc005145e26fc00b89d308f6333c6198021800a28bc4fa800914321a6470785830cda0b2c274864912ee11544f281890c1210cc20d8c9f12b5005e0778009800a005c0048a19199e00144fa8a2f08f621ec00284c7141e28bc23d89d3001e2d2435b86b9004a0b5c043835900410096007801f0a0e1414423800513ea14bc1174021800a003c00f89f5047214b44554017800a27d400b8a19141e28bc0058e0f000a040200bc005001211ec4e98a2f137e0e4c4fa8ae9000a00244e989bf002e11ec5178ccf1c6a14ac6d8804e802f00140078a2f199e04f2004c00501ce001441e8a0f145e286400484eb001602945108977005615f2004c009000a098a004c005145e00243bc89a913ea13d425e8a19141e15cc27481fb13ca00cc2fd912b12ee02ec00b874b004201c433880cc801300144fa8a0f13ca165c0e98075015a13d425e800900f21cf46fd80250521005e00280bb141e131c00d8671002d009627484bd09f2009200fc0051169003e1c38005800a003c00f837d01c6186403282b0803f00dc0078005003e0164158861d06dd00de0078005066618441b7400f803e0674007806b000a015c2098e75044217d40088281033e0b843a880df037a00dc0b640778b16036a035c0570cde001202bc06500ae37d40024065803e054c007823f03ca120411b80330439015e00f8059001e007c0f8805708f61d44524805708f60194007800502e62a74111838b15d22e648ba406580ae007c007806502fa11ec721406389d6067452181eb160613ea02bc083001d00b609d81a2801f001452e800f000a007c02c809a80230284149868f04f1003e60e800580ae0dfc0168005003e067400881bd0ee6037c021836f05420034158800f016a13c483a40578ea200b4002801f033a00440de877301be0a840458043833a06f406f817100fe19dc0218db68023004402b806309e203f202bc01104ae001400f805700b200441bd802d001a0e24158837f238a0dba031c01106f6007c01687a9000a0ebc0fa809305460ac40e3809d071e003429a857b1d4e0e22008c01f005a015c0068751001e070c00f802d000a016400882210d021474035873d0585004600f8005005a003418b80770f5221140ce82b5046602840b8801105be0dac04240118f5221140ce83390676080c04280630021015e007802d000a007c0ce858300a203d408282b50142015c1428db7009a05e40fb8077044a07740aa41058f5206741df87751842034207ac2210302015a007c005003e07d401687a9075e0a8c04981c7050e05fc422883506a6100407a800f0022037c02e82471faa2394026409d875e0a1c0bf87a9033a160c61080d1013a04146af87ed0236443a04ec583033a05fc61080d11b6e2f4c0b54093805a20cc028801f0f520ebc1518287108a001404980f502361a3c0078011055a08f4101805d048d024e0bf819d0802103c1328cf1042606e40508d5a805b042409581c10272042409581c1000a00b4087801f03ea05fc0ce861f1cea024c08c804d01420eac14081b90b6a037c04e412b8212) (ReplayFast.packedGroup 6 0x226406c8165011a08846bf80b903ee13cc0194011800a0074008865a803b002c0e28015800a003c004801512ee26fc01189d3003a3ccc4d4401d800a002c007801d0d9a1e9455c81cf137e008c4e983470ee600544bb858901a2256c05988e9071600a2011c00b001e00743b9802e803b00240078005137e00544bb801d1352008c79989d280470014517801d1352008c00286568047002c00d84bd09ea03846db82850322066a00ec00f000a26fc0088a2f13a60e4c1a3801512ee00a44ad4011801600040e981cf003600542c4801102620924029819880370004005801d0432002c0078005001226fc00e801b141d007600289f5003a26a43ff8022803b000400a862f003a00b6005877712e60b42011c01d000a002c004800f038a274c011838b002a25dc01584bd09ea0bac0618c19068600b2019c3f5008900b600586d1001600043d6819d0b1222640fe8a430436194c06d845510b60cfa011c001000a0024007801512ee092c5c18a0f00461a6477d40238016023c27c819d0b122cc469c81fd00d9007600580090002001400e8a2f02ce27d4220800513ea28bc5748009000a003c00f89bf145e283c33184c70072230a00ec00b000a26fc517811319a6167c0058005002a27d408989a9073e25dc802895a802b002c2c480150ee61e94366801d0c4207941f184e108120b4a00ec0010016005410c8005137e002400780050016283c00a801ba3ce009a00ac0050016006c00a81bb1095006e00a800b09d208fc6db81af03ca06ec31084bd08460284285827f056a03e427d80231afa41c431a808903910056000800b000a28bc00a801b003a059c4fa816f18522ba200ec001001600140b38223071616fa00dc00b000200144df8015145e059c00d86f51351006e00581cf0456088c0d680a9024e082c00d8fb1079d006e030800a802b0004002800b001e005451781670056042c6698c291a52002c00a810b0056069c27984e90b1213d400e80c303fa086a00ac00f001200144df8a0f004e002c25e80bb002a06a401981410142006c14d804d03a2138c13082550bb207a2009c5c100170014004801f13ea286400989a90016274c4ad805b13c9004e004800513ca28648818001000a00240168775143227943008013039e1e942c180d102c605c44fa89770c5a10cc4ad8e390b7500b6000800f0012001450c8a2f0d46002c4e984f1005a26fc01a918b024600240028001002628644f28a2f005a26fc3518601001613c4054815304e60b6c1278177042a0a4c7ea89f50586183c26c847d08ee13ac2958115029100d600080050012004c00584f1143227d48f2807a805b00240028a19145e1a8c667800b01a900a600080050012274c2789050802700040078009000a002c2788a19098e283c08b8a350cc615cc4f2801313ea2af4510859b02b600a44df80c702a900a60078009000a002c01340138002001408b80130152189c4f28a19141e28d40058033208e06348748b1d13e9009e3ab89d2804b1d5c4df40138eea0f14118400b8012001488380051432004c4d4800b004a2112009c53d0017000400280090016286451786a309820652008c1d3039e0804142400b800a28644f2800b13ea00140ac800880170004002811700161de4058400b800200140048117001618b414184e9098228bc50c81d3040e27d427983f508da14ac02284fb09ee026404f400b800200240028a19145e045c26081f5137e03a40008005022e054c0fa8049045900260008005144d001e28f89be8003001400080070b02187c08c801100123f544fa800b0966004c3b986c3056607c44188ef901ee051c3a289a909aa256c53a916d0a563e3a009c00513ea002c00489d3145e11ec00980219a0e26a2009c00b000e000430f81191faa002473a804d002216043bb897303ce13542118a8503660fcc1f4866d0b6a08dc27f400b800e000430f81191faa002473a804d0022160425e801300161354211827f036a0ad410381db062e1cec4b3400b8002001c00581568027000400385810eee187c4b981cf0e9e13ac0674009800a00040038e750c3e004406b822905020a7c01d884a800f001400489a9000e00044ad801313a6041c0f889bf0b3e0e3433d4013800a00244d48007108a256c0008cab0286167c4bb82f113ea12cc749816901f50026003805100021b0c006812d0042004c0d98bf7208210ec0338831189600240a690b7040a085c1088718804300140078007108a27d4028800d137e04b44e98347008e28844ad8a0f098e00040048813120a25dc4f286150042101c01380950052029c01682cf001e141c2828040805b301c00740278042001c0048001102624140e786c3004e3f54138826f0e32153425580c8805300c401f402798961d0c06f81cf0ee607e426a84090be632141608d548043001c09680df00120004409890500a200340e786c300ba008414c8cf504e209bc09740218096124c0c281b8801300140078007025a274c028800d005226fa003c005145e009c4e9847b000e008400489a880430014003802708f628bc00089f5004203946434021800a003c5078001004e11ec01080df0d3a28847c18005141e28bc010802708f6001c4fa89e5000200b44bb861501be1a745108047006a256c7ac80a7000a101c5078615000a003c0238a21141e))) (q (q (ReplayFast.packedGroup 5 0x24007801b137e00944e980211761009600a80091ea6003a010c0190002002c002800f001227d44df815112b626a472580208047043405f40218012006c007801f003a141428386a10d3e12cc427800780422162001c011001e131c16480190022001400e8007001a42cc4fa84b31c4a131c20580010032004400e80050036003c2828507000e00344d48e251bea283c263827b004608340018c06800f0044002801d1c4a27d425984c7000e000400c8009001e002c00289bf141e05440134023800a0054004802513a6008c66b8a0e804b006402f800a8047004400c8009001e001401189d3141e00a4859800d004900a6004801b0002003c0088019000a007400f802313a627d4350869f141e131c3ab8c75095e26fc283850506ae003442789a910b214c40578005003a315c4fa4023800a002400f800f003a006c00c800b0d421a7c50784c718ea141c30987a9137e392c0788859001600640008005003a256c0a889a913ea12cc010c53114e9007642280198002002400d8005145e008400080110036001400c8a2f066a13042f580010022001400d8009003a008c4fa81f512ee0f5400c89a9145e0cd426089e512b6110401880ab05e200a476c84c3074e01ca014c0010022001400780090036008c517801d03ea25dc4f289f5066a006466984c1180a14dc4d4895b05e202ac018844107aa31c41d28853017e21a468080ed0265008e00080050012006c00c89a9145e130426d401d800a0044000801b003228bc19a84c10bd6002c0008005002a004400e89bf098200dc5c1804e803b0024002801b000200644d48a2f0982378a00cc011001600140008015001200744e98019037625dc517833509820e5a00ec0110002002c0118019026e007200cc0010022002c0028009001e00644e9802904460e2c517833522820f62014c011000a000400d8009141e28bc19a84c10951006600e800b0eee074c57683a902fe00640e582948047002c015801d803a0004002801b001228bc010c4c11699007600e80010022002c0028009001e00540dd8977145e0cd44f2861b00423c7c4e940218016073c0e98201054a13e4090401d800a26fc00880050012007c00780010036131c5178335098227d48a089e51bea11042518c37069e0bb200dc011000a288200ac011001e0004002918a8023002c00d801500860004002800b02ce28bc00889d313ea0074010800b00021ddc00a87ad033a006c2c4802d01a240dc12c401d800a002c5178011002a1eb40ce801b0146007433b8db70442023c0698a43017209dc58184f30c7e052200ec00b000a006c00a80a3145e00443d6819d046a) (ReplayFast.packedGroup 4 0x7400a800d0006004c00889e513ea42cc4ad80ab004a00f44bb803105e20374011401180220004002800d003a389400b400d801a0004002859e8033003400289be801b00343d480188027000400289a8801b002c00386130031002600380191a06002a000c007001600040a880188007000c0048825001d001e001800109e1000e008800100320014005800313ca004c003819d001a1ea40de89a9036e037c4fa897702e2184c175895b062e02ac0188c890519004e00880010012002c00289e50006186c0db8976800f00440058001000a006c0078009137e000c4fa8007036e25dc01389d3049600a4879801b001e005400483470d3e1a8442e88ab10e6004c17d801d001e007c5ef4013801e000400580110036005400280130012000c0db897704960d1c4f281ed17b2083c4ad815d060600c40d08c0a8053003c00e8347018a0e4418f402780220064002800b0002000c0db89770e4e1c7c4f283d502a226a44ad80ab00620bc40128021817a02fc075810c800f006c00780091762007400880150012003c00c80010016001401089bf0006141c28281b712ee3c7c4e9815112b6167c005801500020064002800f0012007c4fa8f1f13a6054485989a9015600941788e4b109e001c0c982b8804b01a400e4007803a12cc0034021800a)) (q (ReplayFast.packedGroup 2 0x340078005000e002c0014007801600340128008800300140008031000d003e002800105e2004a005c005001202ac0094005800a256a004c00513e9001e00289e4800300040028976800300040048007007a002a000c4c70001003638f800080070034001802100250006004800700020014005800f0032) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479041 : (runProg 6 (evenMask 217) (s2479041,get4 s2479041 0) p2479041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h106 h108 h112 h122 h181
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u107 := (R u112 (R u108 (R u106 Z2250 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2260 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2261 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2262 106) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2479041 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3255,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1051 u69 69),Z4136,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,Z2653⟩,⟨⟨(R u1 Z379 1),Z3746,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1251 121),(R u70 Z1950 70),Z2791⟩,⟨⟨(R u70 Z674 70),Z3978,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,Z2328,Z2892⟩,⟨⟨Z889,Z4050,Z889,Z889⟩,Z1529,(R u121 Z2516 121),(R (R Z3076 u44 44) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3275,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1102 70),(R Z4159 u124 124),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,Z2677⟩,⟨⟨(R u106 Z466 106),(R Z3916 u100 100),(R u106 Z466 106),(R u106 Z466 106)⟩,Z1307,Z2011,Z2810⟩,⟨⟨(R u71 Z723 71),(R Z3996 u107 107),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1454 u157 157),(R u112 (R u106 Z2368 106) 112),(R u57 Z2915 57)⟩,⟨⟨Z924,Z4070,Z924,Z924⟩,Z1549,(R Z2566 u178 178),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1155 71),Z1800,Z2738⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3942,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1353,(R u121 (R u106 Z2100 106) 121),Z2836⟩,⟨⟨(R u1 Z795 1),Z4014,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1480,(R u112 Z2416 112),(R u121 Z2938 121)⟩,⟨⟨Z951,Z4088,Z951,Z951⟩,Z1575,Z2594,Z3186⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3388,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1200,(R Z1901 u69 69),Z2762⟩,⟨⟨(R Z630 u69 69),(R Z3960 u107 107),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,(R Z2196 u171 171),Z2856⟩,⟨⟨Z849,Z4032,Z849,Z849⟩,Z1509,(R u112 (R u108 Z2473 108) 112),(R u57 Z3001 57)⟩,⟨⟨Z999,(R Z4108 u100 100),Z999,Z999⟩,Z1616,Z2633,(R Z3233 u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3259,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1056 u69 69),Z4147,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),Z2657⟩,⟨⟨(R u65 Z405 65),Z3854,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1258 121),(R u7 Z1978 7),Z2796⟩,⟨⟨Z682,Z3982,Z682,Z682⟩,Z1395,(R (R Z2351 u42 42) u48 48),Z2898⟩,⟨⟨Z896,Z4056,Z896,Z896⟩,Z1533,(R u121 Z2525 121),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3289 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1118 7),Z4163,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,(R Z2695 u124 124)⟩,⟨⟨Z481,Z3926,Z481,Z481⟩,(R Z1318 u122 122),Z2040,Z2814⟩,⟨⟨(R u71 Z730 71),Z4002,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1459,(R u106 Z2374 106),(R u57 Z2919 57)⟩,⟨⟨Z929,(R Z4074 u124 124),Z929,Z929⟩,Z1561,Z2571,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1172,(R (R Z1825 u44 44) u164 164),Z2747⟩,⟨⟨Z607,Z3946,Z607,Z607⟩,Z1357,(R u108 (R u106 Z2147 106) 108),Z2840⟩,⟨⟨(R u65 Z824 65),(R Z4018 u76 76),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,(R Z2434 u107 107),(R u121 Z2942 121)⟩,⟨⟨(R Z976 u148 148),Z4093,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1581,(R Z2616 u179 179),Z3198⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3472,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1210,Z1905,Z2770⟩,⟨⟨(R u6 Z641 6),Z3966,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1379,Z2306,Z2861⟩,⟨⟨Z863,(R Z4036 u100 100),Z863,Z863⟩,Z1513,(R u112 (R u108 Z2478 108) 112),(R u57 Z3011 57)⟩,⟨⟨Z1003,(R Z4112 u100 100),Z1003,Z1003⟩,Z1621,Z2641,Z3240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3263,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1086 70),Z4151,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),Z2661⟩,⟨⟨(R u65 Z412 65),Z3898,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1269,(R u71 Z1994 71),Z2802⟩,⟨⟨(R u7 Z695 7),Z3986,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,(R u112 Z2359 112),Z2904⟩,⟨⟨Z902,(R Z4060 u124 124),Z902,Z902⟩,Z1537,(R u121 Z2532 121),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z161,(R u112 Z3298 112),Z161,Z161⟩,⟨(R u71 Z1139 71),Z4167,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1752,Z2700⟩,⟨⟨Z512,Z3930,Z512,Z512⟩,Z1322,Z2064,Z2819⟩,⟨⟨Z745,Z4006,Z745,Z745⟩,Z1466,Z2395,(R u57 Z2925 57)⟩,⟨⟨Z937,(R Z4078 u100 100),Z937,Z937⟩,Z1565,Z2580,Z3155⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3373,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1187,Z1883,Z2751⟩,⟨⟨Z613,Z3950,Z613,Z613⟩,Z1365,(R u108 (R u106 Z2158 106) 108),Z2845⟩,⟨⟨(R u65 Z832 65),(R Z4023 u76 76),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1491,(R u112 Z2465 112),(R u57 Z2947 57)⟩,⟨⟨Z981,Z4098,Z981,Z981⟩,Z1585,Z2621,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3498,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1216,(R u70 Z1935 70),Z2782⟩,⟨⟨(R u6 Z651 6),Z3970,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1383,Z2318,(R Z2881 u184 184)⟩,⟨⟨Z873,Z4042,Z873,Z873⟩,Z1518,Z2488,(R u57 Z3015 57)⟩,⟨⟨Z1034,(R Z4127 u107 107),Z1034,Z1034⟩,Z1625,Z2645,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3268,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1095 70),(R Z4155 u124 124),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1687,Z2665⟩,⟨⟨Z433,Z3908,Z433,Z433⟩,Z1296,(R u71 Z2002 71),Z2806⟩,⟨⟨(R Z709 u143 143),Z3990,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1427 u76 76) u124 124),Z2363,Z2909⟩,⟨⟨Z913,Z4064,Z913,Z913⟩,Z1544,(R Z2562 u178 178),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3305,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1148 71),Z1784,Z2732⟩,⟨⟨Z532,Z3935,Z532,Z532⟩,(R Z1346 u155 155),(R u57 Z2081 57),Z2824⟩,⟨⟨(R u112 Z775 112),(R Z4010 u124 124),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1476,(R Z2404 u48 48),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z947,Z4084,Z947,Z947⟩,Z1570,(R Z2589 u122 122),(R Z3180 u190 190)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3382,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1193,Z1890,Z2755⟩,⟨⟨Z622,Z3954,Z622,Z622⟩,Z1371,(R (R Z2191 u44 44) u171 171),Z2850⟩,⟨⟨Z840,(R Z4028 u76 76),Z840,Z840⟩,Z1497,(R u112 Z2469 112),(R u57 Z2953 57)⟩,⟨⟨Z990,(R (R Z4103 u100 100) u107 107),Z990,Z990⟩,(R Z1610 u160 160),Z2627,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3546,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1229 57),(R u70 Z1944 70),Z2786⟩,⟨⟨(R u70 Z667 70),(R Z3974 u124 124),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,Z2324,Z2888⟩,⟨⟨Z880,Z4046,Z880,Z880⟩,Z1523,(R u57 Z2497 57),(R (R Z3050 u107 107) u124 124)⟩,⟨⟨Z1041,(R Z4131 u107 107),Z1041,Z1041⟩,Z1630,Z2649,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3256,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1053 u69 69),(R Z4137 u124 124),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,Z2654⟩,⟨⟨(R u65 Z396 65),Z3756,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1252 121),(R u70 Z1951 70),Z2792⟩,⟨⟨(R u70 Z676 70),(R Z3979 u76 76),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,Z2329,Z2895⟩,⟨⟨Z892,(R Z4051 u100 100),Z892,Z892⟩,Z1530,(R u121 Z2519 121),(R (R Z3077 u44 44) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3277,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1103 70),Z4160,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u106 Z1727 106),Z2680⟩,⟨⟨(R Z468 u76 76),(R Z3920 u107 107),(R Z468 u76 76),(R Z468 u76 76)⟩,Z1309,Z2023,Z2811⟩,⟨⟨(R u71 Z726 71),Z3997,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1455,(R u112 Z2369 112),(R u57 Z2916 57)⟩,⟨⟨Z925,Z4071,Z925,Z925⟩,Z1550,(R Z2567 u178 178),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1156 71),Z1809,Z2739⟩,⟨⟨Z580,(R Z3943 u76 76),Z580,Z580⟩,Z1354,(R u121 Z2107 121),Z2837⟩,⟨⟨(R u1 Z804 1),(R Z4015 u76 76),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R u112 Z2418 112),(R u121 Z2939 121)⟩,⟨⟨Z952,Z4089,Z952,Z952⟩,Z1576,Z2604,Z3192⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3390,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,(R Z1902 u69 69),Z2764⟩,⟨⟨(R Z631 u69 69),Z3961,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1376,Z2276,Z2857⟩,⟨⟨Z856,Z4033,Z856,Z856⟩,Z1510,(R u112 (R u108 Z2474 108) 112),(R u57 Z3002 57)⟩,⟨⟨Z1000,(R Z4109 u100 100),Z1000,Z1000⟩,Z1617,Z2637,(R Z3234 u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3260,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1069 6),Z4148,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),Z2658⟩,⟨⟨(R u65 Z408 65),Z3866,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1260 121),(R u71 Z1988 71),Z2797⟩,⟨⟨Z686,Z3983,Z686,Z686⟩,Z1402,(R u112 (R u106 Z2356 106) 112),Z2901⟩,⟨⟨Z897,Z4057,Z897,Z897⟩,Z1534,(R u121 Z2528 121),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3292,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1120 7),Z4164,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1748,(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z484,Z3927,Z484,Z484⟩,(R Z1319 u122 122),(R u112 Z2045 112),Z2815⟩,⟨⟨(R u71 Z732 71),Z4003,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1460,Z2382,(R u57 Z2920 57)⟩,⟨⟨Z931,Z4075,Z931,Z931⟩,Z1562,Z2573,(R u121 Z3148 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3325,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1181,Z1879,Z2748⟩,⟨⟨Z609,Z3947,Z609,Z609⟩,Z1358,(R u106 Z2148 106),Z2841⟩,⟨⟨(R u65 Z826 65),(R Z4019 u76 76),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,(R u112 (R u108 Z2462 108) 112),(R u121 Z2943 121)⟩,⟨⟨(R Z977 u148 148),Z4095,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1582,(R Z2618 u179 179),Z3199⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3488,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1212,(R u6 Z1918 6),Z2771⟩,⟨⟨(R u6 Z644 6),Z3967,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1380,Z2311,Z2863⟩,⟨⟨Z866,(R Z4038 u107 107),Z866,Z866⟩,Z1514,(R u112 (R u108 Z2479 108) 112),(R u57 Z3012 57)⟩,⟨⟨Z1004,(R Z4123 u107 107),Z1004,Z1004⟩,Z1622,Z2642,Z3241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3264,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1089 70),Z4152,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1681 65),Z2662⟩,⟨⟨Z417,Z3902,Z417,Z417⟩,(R Z1291 u154 154),(R u71 Z1997 71),Z2803⟩,⟨⟨(R u7 Z697 7),Z3987,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1424 u76 76) u124 124),(R u106 Z2360 106),Z2906⟩,⟨⟨Z903,Z4061,Z903,Z903⟩,Z1538,Z2537,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3299,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u71 Z1142 71),Z1754,Z2728⟩,⟨⟨(R (R Z522 u76 76) u107 107),Z3932,(R (R Z522 u76 76) u107 107),(R (R Z522 u76 76) u107 107)⟩,Z1330,(R u57 Z2076 57),Z2820⟩,⟨⟨(R Z763 u48 48),Z4007,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1468,Z2398,(R u57 Z2926 57)⟩,⟨⟨Z939,(R Z4080 u107 107),Z939,Z939⟩,Z1566,Z2583,Z3158⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3375,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1189,Z1884,Z2752⟩,⟨⟨Z616,Z3951,Z616,Z616⟩,Z1366,(R u106 Z2161 106),Z2846⟩,⟨⟨(R u65 Z834 65),(R Z4025 u76 76),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1492,(R u112 (R u108 Z2466 108) 112),(R u57 Z2948 57)⟩,⟨⟨Z982,(R Z4099 u124 124),Z982,Z982⟩,Z1586,Z2624,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3501,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1220 57),(R u70 Z1938 70),Z2783⟩,⟨⟨(R u6 Z653 6),Z3971,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1384,Z2320,(R Z2884 u184 184)⟩,⟨⟨Z875,Z4043,Z875,Z875⟩,Z1519,(R u57 Z2490 57),(R u121 Z3036 121)⟩,⟨⟨Z1035,(R Z4128 u107 107),Z1035,Z1035⟩,Z1626,Z2646,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3269,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1097 70),Z4156,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,Z2666⟩,⟨⟨Z453,Z3910,Z453,Z453⟩,Z1301,(R u71 Z2003 71),Z2807⟩,⟨⟨(R u71 Z714 71),(R Z3991 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2365,Z2910⟩,⟨⟨Z916,(R Z4065 u100 100),Z916,Z916⟩,Z1545,(R Z2563 u178 178),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u112 Z3306 112),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),(R (R Z1794 u100 100) u107 107),Z2733⟩,⟨⟨Z535,Z3936,Z535,Z535⟩,(R Z1347 u155 155),(R u57 Z2083 57),Z2833⟩,⟨⟨(R u112 Z781 112),Z4011,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1477,(R u112 Z2410 112),(R u121 Z2935 121)⟩,⟨⟨Z948,Z4085,Z948,Z948⟩,Z1571,(R Z2591 u122 122),(R Z3181 u190 190)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3384,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1194,Z1892,Z2756⟩,⟨⟨Z625,(R Z3955 u100 100),Z625,Z625⟩,Z1372,(R (R Z2193 u44 44) u171 171),Z2853⟩,⟨⟨Z845,(R (R Z4029 u76 76) u124 124),Z845,Z845⟩,Z1499,(R u112 Z2470 112),(R u57 Z2955 57)⟩,⟨⟨Z992,(R Z4104 u100 100),Z992,Z992⟩,(R Z1613 u160 160),Z2628,Z3211⟩⟩,⟨⟨⟨Z368,Z3550,Z368,Z368⟩,(R u57 Z1231 57),(R u70 Z1946 70),Z2787⟩,⟨⟨(R u70 Z668 70),Z3975,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,Z2325,Z2889⟩,⟨⟨Z882,Z4047,Z882,Z882⟩,Z1525,(R u57 Z2499 57),(R (R Z3073 u44 44) u188 188)⟩,⟨⟨Z1043,Z4133,Z1043,Z1043⟩,Z1634,Z2650,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3257,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1054 u69 69),Z4138,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1639,Z2655⟩,⟨⟨(R u65 Z399 65),Z3757,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1255 121),Z1952,Z2793⟩,⟨⟨(R u70 Z677 70),(R Z3980 u76 76),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,Z2337,Z2896⟩,⟨⟨Z894,(R Z4053 u107 107),Z894,Z894⟩,Z1531,(R u121 Z2522 121),(R (R Z3078 u44 44) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3279,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z4161,Z1105,Z1105⟩,(R u106 Z1736 106),Z2686⟩,⟨⟨Z474,Z3922,Z474,Z474⟩,Z1312,(R Z2033 u48 48),Z2812⟩,⟨⟨(R u71 Z727 71),Z3998,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,(R u112 Z2371 112),(R u57 Z2917 57)⟩,⟨⟨Z926,Z4072,Z926,Z926⟩,Z1552,Z2568,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1158,(R (R Z1823 u44 44) u164 164),Z2742⟩,⟨⟨Z596,(R Z3944 u76 76),Z596,Z596⟩,Z1355,(R u121 Z2109 121),Z2838⟩,⟨⟨(R u1 Z806 1),(R Z4016 u76 76),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1482,Z2422,(R u121 Z2940 121)⟩,⟨⟨(R Z973 u148 148),(R Z4090 u100 100),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1578,Z2607,Z3193⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1204,(R Z1903 u69 69),Z2767⟩,⟨⟨(R Z632 u69 69),Z3962,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1377,Z2303,Z2858⟩,⟨⟨Z858,Z4034,Z858,Z858⟩,Z1511,(R u112 Z2475 112),(R u57 Z3003 57)⟩,⟨⟨Z1001,(R (R Z4110 u100 100) u124 124),Z1001,Z1001⟩,Z1618,Z2638,(R Z3236 u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3261,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1074 6),Z4149,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1675 65),Z2659⟩,⟨⟨(R u65 Z409 65),Z3868,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1261 121),(R u71 Z1991 71),Z2800⟩,⟨⟨(R u7 Z691 7),Z3984,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1403,(R u112 Z2357 112),Z2902⟩,⟨⟨Z898,Z4058,Z898,Z898⟩,Z1535,(R u121 Z2529 121),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u112 Z3293 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1127 7),(R Z4165 u124 124),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,(R (R Z2698 u100 100) u124 124)⟩,⟨⟨Z490,Z3928,Z490,Z490⟩,(R Z1320 u122 122),(R u112 Z2051 112),Z2817⟩,⟨⟨Z735,Z4004,Z735,Z735⟩,Z1462,Z2393,(R u57 Z2923 57)⟩,⟨⟨Z933,Z4076,Z933,Z933⟩,Z1563,Z2577,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3328,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1184,Z1880,Z2749⟩,⟨⟨Z610,Z3948,Z610,Z610⟩,Z1359,(R u106 Z2150 106),Z2843⟩,⟨⟨(R u65 Z828 65),(R (R Z4020 u76 76) u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1488,(R u112 Z2463 112),(R u121 Z2944 121)⟩,⟨⟨Z978,Z4096,Z978,Z978⟩,Z1583,(R Z2619 u179 179),Z3200⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3491,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1213,(R u6 Z1923 6),Z2780⟩,⟨⟨(R u6 Z647 6),Z3968,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1381,Z2313,Z2879⟩,⟨⟨Z868,Z4039,Z868,Z868⟩,Z1516,(R u112 (R u108 Z2480 108) 112),(R u57 Z3013 57)⟩,⟨⟨Z1013,(R Z4125 u107 107),Z1013,Z1013⟩,Z1623,Z2643,Z3242⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3265,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1091 70),Z4153,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1682 65),Z2663⟩,⟨⟨Z421,(R Z3904 u76 76),Z421,Z421⟩,(R Z1292 u154 154),(R u71 Z1999 71),Z2804⟩,⟨⟨(R u7 Z704 7),Z3988,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1425 u76 76) u124 124),(R u106 Z2361 106),Z2907⟩,⟨⟨Z905,Z4062,Z905,Z905⟩,Z1540,Z2541,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u112 Z3300 112),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1144 71),Z1760,Z2729⟩,⟨⟨(R (R Z524 u76 76) u107 107),(R Z3933 u124 124),(R (R Z524 u76 76) u107 107),(R (R Z524 u76 76) u107 107)⟩,(R Z1344 u155 155),(R u57 Z2078 57),Z2821⟩,⟨⟨Z768,Z4008,Z768,Z768⟩,Z1471,Z2399,(R u57 Z2927 57)⟩,⟨⟨Z942,Z4081,Z942,Z942⟩,Z1567,Z2586,Z3169⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3376,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1190,Z1886,Z2753⟩,⟨⟨Z618,Z3952,Z618,Z618⟩,Z1369,(R (R u106 Z2168 106) u122 122),Z2847⟩,⟨⟨(R u65 Z835 65),(R Z4026 u76 76),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1494,(R u112 (R u108 Z2467 108) 112),(R u57 Z2950 57)⟩,⟨⟨Z984,Z4100,Z984,Z984⟩,Z1587,Z2625,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3505,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1223 57),(R u70 Z1940 70),Z2784⟩,⟨⟨(R u70 Z661 70),Z3972,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1385,Z2322,Z2886⟩,⟨⟨Z876,Z4044,Z876,Z876⟩,Z1520,(R u57 Z2493 57),(R u121 Z3038 121)⟩,⟨⟨Z1037,(R (R Z4129 u107 107) u124 124),Z1037,Z1037⟩,Z1627,Z2647,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3271,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1099 70),Z4157,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1696,Z2667⟩,⟨⟨(R u106 Z454 106),Z3912,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1303,(R u71 Z2004 71),Z2808⟩,⟨⟨(R u71 Z717 71),(R Z3992 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u157 157),(R u112 (R u106 Z2366 106) 112),Z2911⟩,⟨⟨Z919,(R Z4067 u107 107),Z919,Z919⟩,Z1546,(R Z2564 u178 178),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u112 Z3310 112),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1152 71),(R (R Z1796 u100 100) u107 107),Z2735⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3937,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R Z1348 u155 155),(R u121 (R u106 Z2096 106) 121),Z2834⟩,⟨⟨(R Z786 u76 76),Z4012,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1478,(R u112 Z2411 112),(R u121 Z2936 121)⟩,⟨⟨Z949,Z4086,Z949,Z949⟩,Z1572,(R Z2592 u122 122),(R Z3182 u190 190)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3385,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1196,Z1895,Z2758⟩,⟨⟨(R Z627 u69 69),(R Z3956 u100 100),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1373,(R (R Z2194 u44 44) u171 171),Z2854⟩,⟨⟨Z846,(R Z4030 u76 76),Z846,Z846⟩,Z1500,(R u112 Z2471 112),Z2999⟩,⟨⟨Z995,(R Z4106 u100 100),Z995,Z995⟩,Z1614,Z2629,Z3219⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3689,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1246 121),(R u70 Z1947 70),Z2788⟩,⟨⟨(R u70 Z670 70),Z3976,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,Z2326,Z2890⟩,⟨⟨Z884,Z4048,Z884,Z884⟩,Z1526,(R u57 Z2502 57),(R Z3074 u188 188)⟩,⟨⟨Z1045,Z4134,Z1045,Z1045⟩,Z1635,Z2651,Z3253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3258,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1055 u69 69),Z4139,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1640,Z2656⟩,⟨⟨(R u65 Z402 65),Z3823,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1257 121),(R u7 Z1976 7),Z2794⟩,⟨⟨(R u70 Z679 70),Z3981,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1394,Z2339,Z2897⟩,⟨⟨Z895,Z4054,Z895,Z895⟩,Z1532,(R u121 Z2523 121),Z3105⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3282,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1116 7),(R Z4162 u124 124),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1742 u100 100),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z478,Z3925,Z478,Z478⟩,(R Z1317 u122 122),(R Z2035 u48 48),Z2813⟩,⟨⟨(R u71 Z729 71),Z4001,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R u106 Z2372 106),(R u57 Z2918 57)⟩,⟨⟨Z928,Z4073,Z928,Z928⟩,Z1553,Z2570,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,(R (R Z1824 u44 44) u164 164),Z2745⟩,⟨⟨(R Z602 u5 5),Z3945,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1356,(R u108 (R u106 Z2145 106) 108),Z2839⟩,⟨⟨(R u65 Z821 65),(R Z4017 u76 76),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1485,Z2424,(R u121 Z2941 121)⟩,⟨⟨(R Z975 u148 148),(R Z4092 u107 107),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1579,(R Z2615 u179 179),Z3194⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3469,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1207,(R Z1904 u69 69),Z2768⟩,⟨⟨Z633,Z3965,Z633,Z633⟩,Z1378,Z2304,Z2859⟩,⟨⟨Z860,Z4035,Z860,Z860⟩,Z1512,(R u112 Z2476 112),(R u57 Z3010 57)⟩,⟨⟨Z1002,(R Z4111 u100 100),Z1002,Z1002⟩,Z1619,Z2639,(R Z3237 u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3262,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1079 u150 150),(R Z4150 u124 124),(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1676 65),Z2660⟩,⟨⟨(R u65 Z411 65),Z3888,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1263,(R u71 Z1993 71),Z2801⟩,⟨⟨(R u7 Z694 7),Z3985,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1406,(R u112 Z2358 112),Z2903⟩,⟨⟨Z900,Z4059,Z900,Z900⟩,Z1536,(R u121 Z2531 121),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3294,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1130 7),(R Z4166 u124 124),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1751,(R (R Z2699 u100 100) u124 124)⟩,⟨⟨Z493,Z3929,Z493,Z493⟩,(R Z1321 u122 122),(R Z2060 u100 100),Z2818⟩,⟨⟨Z739,Z4005,Z739,Z739⟩,Z1465,Z2394,(R u57 Z2924 57)⟩,⟨⟨Z935,Z4077,Z935,Z935⟩,Z1564,Z2579,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3372,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1186,Z1881,Z2750⟩,⟨⟨Z612,Z3949,Z612,Z612⟩,Z1360,(R u108 (R u106 Z2154 106) 108),Z2844⟩,⟨⟨(R u65 Z830 65),(R (R Z4022 u76 76) u107 107),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R u112 Z2464 112),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z979,Z4097,Z979,Z979⟩,Z1584,(R Z2620 u179 179),Z3204⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3495,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1214,(R u6 Z1925 6),Z2781⟩,⟨⟨(R u6 Z648 6),Z3969,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1382,Z2317,(R Z2880 u184 184)⟩,⟨⟨Z872,Z4041,Z872,Z872⟩,Z1517,(R u112 Z2485 112),(R u57 Z3014 57)⟩,⟨⟨Z1032,(R Z4126 u107 107),Z1032,Z1032⟩,Z1624,Z2644,Z3243⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3266,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1093 70),Z4154,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1685 65),Z2664⟩,⟨⟨Z424,Z3906,Z424,Z424⟩,(R Z1293 u154 154),(R u71 Z2000 71),Z2805⟩,⟨⟨(R u7 Z706 7),Z3989,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1426 u76 76) u124 124),(R u106 Z2362 106),Z2908⟩,⟨⟨Z907,Z4063,Z907,Z907⟩,Z1541,Z2545,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u112 Z3304 112),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1146 71),Z1763,Z2730⟩,⟨⟨(R (R Z525 u76 76) u107 107),(R Z3934 u124 124),(R (R Z525 u76 76) u107 107),(R (R Z525 u76 76) u107 107)⟩,(R Z1345 u155 155),(R u57 Z2080 57),Z2823⟩,⟨⟨(R u112 Z769 112),(R Z4009 u124 124),(R u112 Z769 112),(R u112 Z769 112)⟩,Z1475,Z2401,(R u57 Z2928 57)⟩,⟨⟨Z945,Z4083,Z945,Z945⟩,Z1569,(R Z2588 u122 122),(R Z3179 u190 190)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3378,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1191,Z1889,Z2754⟩,⟨⟨Z619,Z3953,Z619,Z619⟩,Z1370,Z2183,Z2849⟩,⟨⟨(R u65 Z837 65),(R Z4027 u76 76),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1496,(R u112 (R u108 Z2468 108) 112),(R u57 Z2951 57)⟩,⟨⟨Z986,Z4101,Z986,Z986⟩,(R Z1609 u160 160),Z2626,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1226 57),(R u70 Z1941 70),Z2785⟩,⟨⟨(R u70 Z664 70),(R Z3973 u124 124),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,Z2323,Z2887⟩,⟨⟨Z878,(R Z4045 u124 124),Z878,Z878⟩,Z1522,(R u57 Z2496 57),(R u121 Z3040 121)⟩,⟨⟨Z1039,(R Z4130 u107 107),Z1039,Z1039⟩,Z1628,Z2648,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3273,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1100 70),Z4158,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u106 Z1724 106),Z2674⟩,⟨⟨(R u106 Z457 106),Z3914,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1306,Z2005,Z2809⟩,⟨⟨(R u71 Z720 71),(R Z3995 u107 107),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u157 157),(R u112 (R u106 Z2367 106) 112),(R u57 Z2914 57)⟩,⟨⟨Z921,Z4068,Z921,Z921⟩,Z1547,(R Z2565 u178 178),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3312 u124 124),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1153 71),(R (R Z1797 u100 100) u107 107),Z2736⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3938,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1349,(R u121 (R u106 Z2098 106) 121),Z2835⟩,⟨⟨Z792,Z4013,Z792,Z792⟩,Z1479,(R u112 Z2412 112),(R u121 Z2937 121)⟩,⟨⟨Z950,(R Z4087 u124 124),Z950,Z950⟩,Z1573,(R Z2593 u122 122),(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3386,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1198,(R Z1900 u69 69),Z2761⟩,⟨⟨(R Z628 u69 69),(R Z3959 u107 107),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1374,(R (R Z2195 u44 44) u171 171),Z2855⟩,⟨⟨Z847,(R Z4031 u76 76),Z847,Z847⟩,Z1508,(R u112 (R u108 Z2472 108) 112),(R u57 Z3000 57)⟩,⟨⟨Z998,(R Z4107 u100 100),Z998,Z998⟩,Z1615,Z2630,(R Z3232 u191 191)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3696,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1249 121),(R u70 Z1949 70),Z2790⟩,⟨⟨(R u70 Z673 70),Z3977,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,Z2327,Z2891⟩,⟨⟨Z886,Z4049,Z886,Z886⟩,Z1528,(R u57 Z2503 57),(R (R Z3075 u44 44) u188 188)⟩,⟨⟨Z1048,Z4135,Z1048,Z1048⟩,Z1636,Z2652,Z3254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479041 ok2479041)
