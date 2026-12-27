import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2476674 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 140754603065534) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 12215001142) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 139103322218653)) (node (node (lf 663569) (lf 3490073) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 136351522422836) (lf 15906218155) (lf 15906218155)) (lf 15503909063) (lf 9445746397716005126304)) (node (node (lf 101715631349911) (lf 3342673) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 138553498501216) (lf 105015777091751) (lf 105015777091751)) (lf 5436465227) (lf 1630363545496010794)) (node (node (lf 10671579287) (lf 1089553) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 66526426882073) (lf 141303419363505))) (node (node (node (lf 1122437) (lf 141304224686273) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678582308) (lf 15436226662) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238511067168) (lf 52232909938767)) (node (node (lf 29139004465171) (lf 3375401) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 116560715481146) (lf 11879702695) (lf 11879702695)) (lf 15638077637) (lf 1062977070777794724)) (node (node (lf 32437673631771) (lf 3277151) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023607) (lf 139654889193596) (lf 66524816023607) (lf 66524816023607)) (lf 1712209) (lf 68727060930605)) (node (node (lf 123705863954589) (lf 15301910628) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311901) (lf 14564368537) (lf 2072757))) (node (node (node (lf 6198790635083801870468) (lf 3293443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 119856968712216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602263833815416992) (lf 140202699612375)) (node (node (lf 7822230220957885309060) (lf 3473717) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446953) (lf 131954281152576) (lf 62126769446953) (lf 62126769446953)) (lf 50033081278531) (lf 57731273498665)) (node (node (lf 837756402579759250) (lf 3441003) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 51133264076821) (lf 69826572574823)) (node (node (lf 11476967587) (lf 12214919222) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 122060556427418) (lf 8121032761))) (node (node (node (lf 385041) (lf 3293453) (lf 385041) (lf 385041)) (node (lf 102266259734699) (lf 125355600674856) (lf 102266259734699) (lf 102266259734699)) (lf 13758931139) (lf 12986944728738600517712)) (node (node (lf 118209782210711) (lf 3522881) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855301943827497287824) (lf 126458199326806) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7315529805) (lf 136904835915945)) (node (node (lf 12684894365) (lf 3506553) (lf 12684894365) (lf 12684894365)) (lf 9150449853405433594024) (lf 1761367) (lf 1080995317645164718)) (node (node (lf 99517145063587) (lf 15436144742) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 68725718556749) (lf 1711436585126035516)))) (node (node (node (node (lf 1204359) (lf 141304359002361) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 12886089792) (lf 100617059360931) (lf 100617059360931)) (lf 7084410014100092207262) (lf 9298167940976811278492)) (node (node (lf 1712273) (lf 3277083) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 105565330604086) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 59930430971973)) (node (node (lf 88520954912905) (lf 3473749) (lf 88520954912905) (lf 88520954912905)) (node (lf 104465954168998) (lf 136354743648356) (lf 104465954168998) (lf 104465954168998)) (lf 7449862223) (lf 7584194661)) (node (node (lf 14966579351) (lf 12080021509) (lf 14966579351) (lf 14966579351)) (lf 35738222026797) (lf 66526963769369) (lf 9445818464107210014928))) (node (node (node (lf 73735) (lf 141303956119745) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 16644186232) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744829) (lf 69825364451359)) (node (node (lf 46731190542357) (lf 3506473) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 14564335753) (lf 13208364209916567142438)) (node (node (lf 50031738740763) (lf 3440993) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542169) (lf 12396716465226540220432) (lf 132507057823917)) (node (node (lf 106113677893785) (lf 16643981317) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 16711884953) (lf 1135043460841767092))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1450199766641705027) (lf 140202699579599)) (node (node (lf 30238650327059) (lf 3359035) (lf 30238650327059) (lf 30238650327059)) (node (lf 106114751783085) (lf 117661971955796) (lf 106114751783085) (lf 106114751783085)) (lf 120410416455883) (lf 66528037642341)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (lf 101717107875993) (lf 1531272257522401300) (lf 7449927727)) (node (node (lf 29139809902627) (lf 12886007872) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 53332555817045) (lf 17249018041))) (node (node (node (lf 1433745) (lf 3244303) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 138549740404776) (lf 3288703019) (lf 3288703019)) (lf 14295867589) (lf 12986944727638820388896)) (node (node (lf 7896026205551422750854) (lf 3227973) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1387141674337476644) (lf 139652339056726) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14027432139) (lf 16712016101)) (node (node (lf 1302559) (lf 3375485) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 122609976533143) (lf 62129856913489)) (node (node (lf 6641602578041397330052) (lf 16644104312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405495) (lf 123709890977997) (lf 141304224522429)))) (node (node (node (node (lf 1597587) (lf 141304358969585) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 14362484822) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588483047582) (lf 53332690034775)) (node (node (lf 1234000593027235859) (lf 3178785) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (lf 15637995717) (lf 1603340847951945764)) (node (node (lf 101715631349897) (lf 3408215) (lf 101715631349897) (lf 101715631349897)) (node (lf 104465886920854) (lf 136354877866086) (lf 104465886920854) (lf 104465886920854)) (lf 16040730831) (lf 7315693645)) (node (node (lf 35736342749209) (lf 12483338298) (lf 35736342749209) (lf 35736342749209)) (lf 33539064504349) (lf 119311441764505) (lf 9445818464106941382832))) (node (node (node (lf 1122439) (lf 9482770506746634698944) (lf 1122439) (lf 1122439)) (node (lf 101716705222823) (lf 17046839422) (lf 101716705222823) (lf 101716705222823)) (lf 141300197728441) (lf 140202833862875)) (node (node (lf 99516071190675) (lf 3309867) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 1044949476048404616) (lf 130857454854342)) (node (node (lf 102815008792731) (lf 3391845) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 16174948559) (lf 1135039063399366828)) (node (node (lf 7084274890716363292816) (lf 17046741118) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399665325) (lf 52232909840411) (lf 991287))) (node (node (node (lf 1286277) (lf 3383707) (lf 1286277) (lf 1286277)) (node (lf 3959791659) (lf 98967321215016) (lf 3959791659) (lf 3959791659)) (lf 111063963566275) (lf 9371954918370892693662)) (node (node (lf 100615582834835) (lf 3522875) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 126458065109076) (lf 132504104607919) (lf 132504104607919)) (lf 119860593524939) (lf 132506789404901)) (node (node (lf 6241361941) (lf 3457393) (lf 6241361941) (lf 6241361941)) (lf 106115288703129) (lf 14832836821) (lf 132507192058063)) (node (node (lf 29140078370853) (lf 14362402902) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244527) (lf 51133398294605) (lf 141303956185273))) (node (node (node (lf 1695879) (lf 3424531) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 105565196386356) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 141302345490649)) (node (node (lf 48930482233353) (lf 3227975) (lf 48930482233353) (lf 48930482233353)) (node (lf 11363464596172608667668) (lf 131956025983066) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432133) (lf 136905372803241)) (node (node (lf 6375596059) (lf 3473789) (lf 6375596059) (lf 6375596059)) (lf 1414164371814563866) (lf 999917878962077846) (lf 13577312605488510992464)) (node (node (lf 8412526040113757855876) (lf 17046757502) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691372719) (lf 139103053766869) (lf 8523735103)))) (node (node (node (node (lf 73733) (lf 141304358904001) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 15033573472) (lf 1384489) (lf 1384489)) (lf 96716463925156082222497824) (lf 69825498701911)) (node (node (lf 84672462880915) (lf 3457315) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (lf 15638143175) (lf 15906709733)) (node (node (lf 7969822186296669536392) (lf 3391835) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813337) (lf 138554572243056) (lf 31339772813337) (lf 31339772813337)) (lf 14966972615) (lf 68727060930661)) (node (node (lf 53330676293661) (lf 14362386518) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977645) (lf 16711885015) (lf 2040021))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 102264782405656) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545776) (lf 123710025162911)) (node (node (lf 117110136316053) (lf 3309873) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446959) (lf 119859653066816) (lf 62126769446959) (lf 62126769446959)) (lf 1663051) (lf 130857387475110)) (node (node (lf 102815008776339) (lf 3539301) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 132506252353741) (lf 7584211047)) (node (node (lf 1335331) (lf 11275395112) (lf 1335331) (lf 1335331)) (lf 106115557138605) (lf 121510733373595) (lf 843863))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 116559507521576) (lf 102816082665643) (lf 102816082665643)) (lf 55531042021443) (lf 53332689952801)) (node (node (lf 118209782161559) (lf 3350935) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607913) (lf 139652204838996) (lf 132504104607913) (lf 132504104607913)) (lf 5436448843) (lf 136905372803303)) (node (node (lf 10537361557) (lf 3408249) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 121510330671253) (lf 140203773452495)) (node (node (lf 88253503491431971867082756) (lf 15033491552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211743) (lf 53332555767885) (lf 208915598770268))) (node (node (node (lf 927837191354318982) (lf 3227927) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307651620) (lf 123157382692916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14430036163) (lf 123709890896033)) (node (node (lf 84628054252200188107194376) (lf 3342667) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 846777897163456660) (lf 125359358771296) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 7449976907)) (node (node (lf 10805829787) (lf 3383707) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 66526426882133) (lf 13577312604388730732592)) (node (node (lf 30239724216359) (lf 11275477032) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117023) (lf 123709890928845) (lf 141304358887615))))) (node (node (node (node (node (lf 1204357) (lf 140754602934462) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 12482723857) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 9298167940976811344076)) (node (node (lf 1187977) (lf 3522841) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 138550545711156) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 9445746397715736690848)) (node (node (lf 119307817394327) (lf 3375445) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091735) (lf 139653010145376) (lf 105015777091735) (lf 105015777091735)) (lf 6376005711) (lf 199018852991018)) (node (node (lf 12819095707) (lf 1187973) (lf 12819095707) (lf 12819095707)) (lf 104466155389082) (lf 66526963769429) (lf 132507057660081))) (node (node (node (lf 1220741) (lf 141304224555201) (lf 1220741) (lf 1220741)) (node (lf 89464347826474012186542088) (lf 16107044881) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208974138999439392) (lf 69825364451415)) (node (node (lf 46731190509587) (lf 3408169) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819243183) (lf 117660227125306) (lf 12819243183) (lf 12819243183)) (lf 14027366537) (lf 1892455)) (node (node (lf 50029859676187) (lf 3318163) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136297) (lf 62128917192783) (lf 68726792429613)) (node (node (lf 106113677910169) (lf 15435874309) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 16711950553) (lf 1876181))) (node (node (node (lf 237585) (lf 3326211) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 123155503644696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 122610245099679)) (node (node (lf 1237015) (lf 3506485) (lf 1237015) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 136352327729216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6107553867) (lf 66528037642343)) (node (node (lf 981871590655615122) (lf 3457387) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719529) (lf 48933972254741) (lf 62129856897071)) (node (node (lf 11476983971) (lf 12482723847) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 120960977551514) (lf 1693419987324829752))) (node (node (node (lf 647185) (lf 3326221) (lf 647185) (lf 647185)) (node (lf 102266125508770) (lf 126455112319016) (lf 102266125508770) (lf 102266125508770)) (lf 14295802051) (lf 12986944728738600517664)) (node (node (lf 6715326495144419672198) (lf 3547567) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 15638257833)) (node (node (lf 14832378013) (lf 3539321) (lf 14832378013) (lf 14832378013)) (lf 9150449853405433594008) (lf 6376054807) (lf 1144046262788145326)) (node (node (lf 125905424130211) (lf 16107044871) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 68725718556701) (lf 1711436585126035516)))) (node (node (node (node (lf 1335431) (lf 141304359002353) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 14227767313) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751548590) (lf 9298154428528259072156)) (node (node (lf 1204243) (lf 3440925) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 116560447045686) (lf 15906218149) (lf 15906218149)) (lf 8486466157489704943750) (lf 57731139018789)) (node (node (lf 101715094446217) (lf 3490133) (lf 101715094446217) (lf 101715094446217)) (node (lf 104465954168982) (lf 138553766936676) (lf 104465954168982) (lf 104465954168982)) (lf 14027448523) (lf 8389533805)) (node (node (lf 14966841503) (lf 12080685108) (lf 14966841503) (lf 14966841503)) (lf 35738222026781) (lf 123709622509781) (lf 9445818464107210014896))) (node (node (node (lf 188423) (lf 141303419248833) (lf 188423) (lf 188423)) (node (lf 101716168335525) (lf 16912449553) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744801) (lf 105785658228184424395685918)) (node (node (lf 46732801155093) (lf 3522857) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (lf 15638077577) (lf 131407277777095)) (node (node (lf 50031738707987) (lf 3490145) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023605) (lf 12396716473473078755344) (lf 139104396091597)) (node (node (lf 123705863938201) (lf 16644087928) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 9150593986187843240088) (lf 1040505))) (node (node (node (lf 1286289) (lf 3482023) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 136349643374616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 140202699579551)) (node (node (lf 84022336846697872777953286) (lf 3391803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030849709) (lf 119860995244116) (lf 132503030849709) (lf 132503030849709)) (lf 120410282221763) (lf 62129454227497)) (node (node (lf 6241361947) (lf 3375473) (lf 6241361947) (lf 6241361947)) (lf 136901614297257) (lf 1531274456545656852) (lf 8523735119)) (node (node (lf 55528088969251) (lf 14227767303) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808193998979228) (lf 53332555817037) (lf 16712016089))) (node (node (node (lf 1695889) (lf 3260687) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 139649252048936) (lf 3020251173) (lf 3020251173)) (lf 15369609413) (lf 123710025212113)) (node (node (lf 1253401) (lf 3342661) (lf 1253401) (lf 1253401)) (node (lf 1387141674337476628) (lf 123159932829786) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 13758980293) (lf 136904835899561)) (node (node (lf 2214846491) (lf 3391869) (lf 2214846491) (lf 2214846491)) (lf 1414164371881812010) (lf 122060287959238) (lf 62129856716849)) (node (node (lf 8412490009117514285188) (lf 16912449543) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405487) (lf 139103322218715) (lf 1153060608667254972)))) (node (node (node (node (lf 1597603) (lf 141304358969569) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 14630469649) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371806279240076607646) (lf 53332690034767)) (node (node (lf 10134659219) (lf 3211553) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 125356540198966) (lf 3288719403) (lf 3288719403)) (lf 13356277897) (lf 1603338648727093284)) (node (node (lf 6789122479188201341064) (lf 3424599) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515577) (lf 138553901154406) (lf 1515577) (lf 1515577)) (lf 13893198023) (lf 7315693613)) (node (node (lf 53328528793625) (lf 12885991488) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 15101272279) (lf 9445818463007429755056))) (node (node (node (lf 1237127) (lf 9482770504547611443392) (lf 1237127) (lf 1237127)) (node (lf 97318121824393) (lf 92369177608216) (lf 97318121824393) (lf 97318121824393)) (lf 106115557105825) (lf 123710025195679)) (node (node (lf 117108257235091) (lf 3440941) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 139650460008506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044953874094915720) (lf 130857454854310)) (node (node (lf 120407194837147) (lf 3424613) (lf 120407194837147) (lf 120407194837147)) (lf 35737953443865) (lf 132506252353743) (lf 1135039063399170220)) (node (node (lf 8264866511433774596240) (lf 10200743943) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665309) (lf 1558297154291458122) (lf 1040487))) (node (node (node (lf 1417349) (lf 3178761) (lf 1417349) (lf 1417349)) (node (lf 3959808043) (lf 100066832859176) (lf 3959808043) (lf 3959808043)) (lf 1613893) (lf 9371950412022486253726)) (node (node (lf 118207768879251) (lf 3277117) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751766697) (lf 131955623329876) (lf 106114751766697) (lf 106114751766697)) (lf 119860459299010) (lf 136904835916005)) (node (node (lf 6241624093) (lf 3482023) (lf 6241624093) (lf 6241624093)) (lf 136902151184565) (lf 14564368581) (lf 132507192058031)) (node (node (lf 55528357437477) (lf 14630469639) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 68725718605909) (lf 1153058409375531192))) (node (node (node (lf 1433759) (lf 3522835) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 116560312827956) (lf 4094009381) (lf 4094009381)) (lf 12027664488512300269574) (lf 141302345490641)) (node (node (lf 84628054252200188107210772) (lf 3162443) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916265447589) (lf 136354072559706) (lf 103916265447589) (lf 103916265447589)) (lf 14832771277) (lf 16175145129)) (node (node (lf 6375596055) (lf 3506557) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 122060220711062) (lf 13577312605488510992432)) (node (node (lf 1368103) (lf 10200743953) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 121510733455517) (lf 8523604031)))) (node (node (node (node (lf 172037) (lf 141304358772929) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 15301640209) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238779568176) (lf 53332690001951)) (node (node (lf 1220629) (lf 3227941) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 138550679928886) (lf 4228243495) (lf 4228243495)) (lf 14564253833) (lf 15638241477)) (node (node (lf 7969822190145161576584) (lf 3440987) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279136309) (lf 139654083887216) (lf 66524279136309) (lf 66524279136309)) (lf 16040714439) (lf 62129722662989)) (node (node (lf 53330676293657) (lf 14630821978) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 14564384921) (lf 2039989))) (node (node (node (lf 9739988966106397196292) (lf 3195139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160357) (lf 105563317338136) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545760) (lf 140202833862863)) (node (node (lf 6641530511650192507012) (lf 3375413) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605737) (lf 123158187999296) (lf 35737416605737) (lf 35737416605737)) (lf 50033081294923) (lf 1908841)) (node (node (lf 120407194820755) (lf 3424615) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719541) (lf 16175079633) (lf 8523751535)) (node (node (lf 2885984291) (lf 12080021511) (lf 2885984291) (lf 2885984291)) (lf 106115557138589) (lf 122610245001371) (lf 843831))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 117659019165736) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 53332555800657)) (node (node (lf 100615985488019) (lf 3408193) (lf 100615985488019) (lf 100615985488019)) (node (lf 7084346957107568115856) (lf 119861129461846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5167996997) (lf 16175145191)) (node (node (lf 12684861595) (lf 3424633) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 14832803989) (lf 140203773452463)) (node (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956079) (lf 68725987057749) (lf 208915598770236))) (node (node (node (lf 139273) (lf 3375385) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 125356405981236) (lf 11879686315) (lf 11879686315)) (lf 15503777987) (lf 141302345441441)) (node (node (lf 88520954929301) (lf 3440973) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499191) (lf 126458870415456) (lf 1499191) (lf 1499191)) (lf 15906611405) (lf 7449976875)) (node (node (lf 10805829783) (lf 3408255) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 48934106603545) (lf 141303419363565)) (node (node (lf 88858040197222780681601030) (lf 12080021521) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 139103322218709) (lf 141304358756543))))) (node (node (node (node (node (lf 1335429) (lf 1153061708313116862) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 12483436602) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833775) (lf 8265136760400524181660)) (node (node (lf 1319057) (lf 3162395) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 139650057355316) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 9445746396616225063072)) (node (node (lf 101715094462601) (lf 3391829) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 126459138850916) (lf 101717107859607) (lf 101717107859607)) (lf 7449747535) (lf 199018987208746)) (node (node (lf 14966579355) (lf 10201636888) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 53332287332377) (lf 141303419314353))) (node (node (node (lf 1351813) (lf 141303956250849) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 16107315312) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691421873) (lf 52232909938719)) (node (node (lf 46732801122323) (lf 3424553) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 119859250413626) (lf 16040468655) (lf 16040468655)) (lf 15638143173) (lf 7449944167)) (node (node (lf 32437539397651) (lf 3375457) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136281) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 123705863954585) (lf 15436128358) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 15101272217) (lf 1876149))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 125354526933016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 47830433718291) (lf 3522869) (lf 47830433718291) (lf 47830433718291)) (node (lf 91882494582086001678942224) (lf 138551351017536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6107521091) (lf 62129454243881)) (node (node (lf 1286173) (lf 3506539) (lf 1286173) (lf 1286173)) (lf 106115288719513) (lf 1531274456747122756) (lf 8523735143)) (node (node (lf 93469629776035) (lf 12483354682) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697948) (lf 122060489179290) (lf 17249018089))) (node (node (node (lf 9961593105864873607174) (lf 3162383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102266259726498) (lf 131952670539816) (lf 102266259726498) (lf 102266259726498)) (lf 15369543875) (lf 12986944728738600452128)) (node (node (lf 7895918115861830975622) (lf 3457347) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638464533) (lf 136353804124246) (lf 31339638464533) (lf 31339638464533)) (lf 7315628109) (lf 16175145189)) (node (node (lf 12684861589) (lf 3187075) (lf 12684861589) (lf 12684861589)) (lf 9150449853405299277976) (lf 12617996333166656798742) (lf 1144045712428351662)) (node (node (lf 99517413531813) (lf 16107233392) (lf 99517413531813) (lf 99517413531813)) (lf 96114251527134608588390430) (lf 105180088500219139439820828) (lf 17249050845)))) (node (node (node (node (lf 1597575) (lf 141304359002337) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 14228267092) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751548574) (lf 9298167940976408625308)) (node (node (lf 1543675923) (lf 3490077) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 117659958689846) (lf 15906349229) (lf 15906349229)) (lf 14027382981) (lf 59930162274341)) (node (node (lf 119307280490633) (lf 3539285) (lf 119307280490633) (lf 119307280490633)) (node (lf 101167352037526) (lf 139653278580836) (lf 101167352037526) (lf 101167352037526)) (lf 14027448519) (lf 7584194605)) (node (node (lf 8191210140627843104918) (lf 12214255621) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 14564384981) (lf 8892402629997261095088))) (node (node (node (lf 319495) (lf 9482770506747171700960) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 16912621692) (lf 92919941079177) (lf 92919941079177)) (lf 106115557171377) (lf 123710025195735)) (node (node (lf 46732801187861) (lf 3162411) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 131953878499386) (lf 12819226791) (lf 12819226791)) (lf 1044953874766020804) (lf 131407277777063)) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 14027448525) (lf 139104396091565)) (node (node (lf 123708011454621) (lf 16912523388) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 1794139) (lf 991335))) (node (node (node (lf 1417361) (lf 3514795) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 138548666662936) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 8265145767599913156766)) (node (node (lf 84023517546408279781031942) (lf 3440955) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751783081) (lf 123159530176596) (lf 106114751783081) (lf 106114751783081)) (lf 120410416439491) (lf 66527500738601)) (node (node (lf 2214830101) (lf 3408241) (lf 2214830101) (lf 2214830101)) (lf 136901614297241) (lf 12544200349672429617172) (lf 8523735087)) (node (node (lf 29140078338083) (lf 14228185172) (lf 29140078338083) (lf 29140078338083)) (lf 1564735) (lf 68725987057755) (lf 16712016057))) (node (node (node (lf 1302663) (lf 3293455) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 100067638165556) (lf 7315234859) (lf 7315234859)) (lf 15369674949) (lf 141302345490653)) (node (node (lf 18143619768341) (lf 3162439) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387139475112755220) (lf 125358956118106) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14832738507) (lf 15638241449)) (node (node (lf 4228128799) (lf 3416479) (lf 4228128799) (lf 4228128799)) (lf 1414164371881811994) (lf 122060287959190) (lf 62129722695761)) (node (node (lf 8412526037914533249156) (lf 16912539772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405471) (lf 123709890977949) (lf 2089087)))) (node (node (node (node (lf 873787397950718084) (lf 141304358969537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707362447494) (lf 14630920282) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1581121) (lf 69825498701915)) (node (node (lf 10403094675) (lf 3277089) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 126456051843126) (lf 3288719399) (lf 3288719399)) (lf 14564335815) (lf 1603340847750348836)) (node (node (lf 7969714099905612644488) (lf 3490135) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558581) (lf 139653412798566) (lf 35737953558581) (lf 35737953558581)) (lf 14966972619) (lf 8389501005)) (node (node (lf 53330676293663) (lf 14228168788) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 136904298930391) (lf 2072825))) (node (node (node (lf 1368199) (lf 9482761497348356702400) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 98966247473176) (lf 128104984289447) (lf 128104984289447)) (lf 106115288670369) (lf 123710025162959)) (node (node (lf 99516339658901) (lf 3457325) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (lf 1044953874766020744) (lf 127558852591782)) (node (node (lf 120407060603027) (lf 3457381) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023593) (lf 15101206733) (lf 1135037413527748780)) (node (node (lf 8265006124671624773776) (lf 10201653272) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021045) (lf 1558297154291458074) (lf 1040471))) (node (node (node (lf 1679493) (lf 3211529) (lf 1679493) (lf 1679493)) (node (lf 3959775267) (lf 102265856147496) (lf 3959775267) (lf 3959775267)) (lf 46734412128323) (lf 1843297)) (node (node (lf 100615985504407) (lf 3277119) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833321) (lf 136353669906516) (lf 132503030833321) (lf 132503030833321)) (lf 119860593516738) (lf 15638257893)) (node (node (lf 85837127663781805736280084) (lf 3539313) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101716973658265) (lf 14564368533) (lf 140203907735759)) (node (node (lf 55528894308389) (lf 14630838362) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 51133398294557) (lf 2072701))) (node (node (node (lf 1695903) (lf 3162391) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 117659824472116) (lf 7315234853) (lf 7315234853)) (lf 12027736546106338197510) (lf 123710025113761)) (node (node (lf 84628054252196339615170568) (lf 3195211) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685090997) (lf 138553095848026) (lf 12685090997) (lf 12685090997)) (lf 15906513101) (lf 16712016041)) (node (node (lf 6375858207) (lf 3539325) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 1777753) (lf 13577312605488510795824)) (node (node (lf 25841275035683) (lf 10201735192) (lf 25841275035683) (lf 25841275035683)) (lf 140200686117047) (lf 139103053766861) (lf 1720444884026638398)))) (node (node (node (node (lf 303109) (lf 141304224751841) (lf 303109) (lf 303109)) (node (lf 57727649128485) (lf 15302008932) (lf 57727649128485) (lf 57727649128485)) (lf 11806208975238779568160) (lf 69825498701903)) (node (node (lf 29138736029715) (lf 3326245) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (lf 15637995657) (lf 128108474179749)) (node (node (lf 7969822190145161560200) (lf 3490139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558569) (lf 138555109113976) (lf 35737953558569) (lf 35737953558569)) (lf 16040845519) (lf 62129722662957)) (node (node (lf 87045020344130017658339344) (lf 15033475168) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311925) (lf 136903762043033) (lf 2072805))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716705222793) (lf 116558433779736) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595480224) (lf 140202833862815)) (node (node (lf 7822122132367603810436) (lf 3391797) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 125357211287616) (lf 62125695672361) (lf 62125695672361)) (lf 50032947060803) (lf 62129454243941)) (node (node (lf 120409073901723) (lf 3359083) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974313) (lf 8855446076609906966672) (lf 7584211023)) (node (node (lf 1306066984232058915) (lf 12080701492) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139101174472877) (lf 122060556427466) (lf 712759))) (node (node (node (lf 918828892453732484) (lf 3244301) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 119858042454056) (lf 102816082649251) (lf 102816082649251)) (lf 11953868503918561476612) (lf 53332555735073)) (node (node (lf 118208171532435) (lf 3440961) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855234388183685070992) (lf 123159664394326) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436448837) (lf 132506789404841)) (node (node (lf 14832345243) (lf 3449251) (lf 14832345243) (lf 14832345243)) (lf 136902151184537) (lf 14295802005) (lf 1144046262788341966)) (node (node (lf 88255274414894044026257412) (lf 15301927012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956063) (lf 53332555767837) (lf 208915598639164))) (node (node (node (lf 270353) (lf 3408153) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 126455917625396) (lf 11611234469) (lf 11611234469)) (lf 14430101703) (lf 9445746397716005191888)) (node (node (lf 101715094462613) (lf 3178833) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228325431) (lf 131956428636256) (lf 4228325431) (lf 4228325431)) (lf 8707854109071898132676) (lf 199018987487306)) (node (node (lf 12819112095) (lf 1089543) (lf 12819112095) (lf 12819112095)) (lf 104466222637210) (lf 66526963769431) (lf 141303419363561)) (node (node (lf 96218610196643) (lf 12080783412) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309471) (lf 123709890928797) (lf 140203773386943))))) (node (node (node (node (node (lf 1597573) (lf 140203706269886) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 12885426193) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833759) (lf 9298167940976811344028)) (node (node (lf 1450129) (lf 3244315) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 102266795671606) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 1876069)) (node (node (lf 119309428007063) (lf 3424597) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642742935) (lf 131956697071716) (lf 105015642742935) (lf 105015642742935)) (lf 7449731147) (lf 1941613)) (node (node (lf 12819095703) (lf 11275378728) (lf 12819095703) (lf 12819095703)) (lf 35738222026805) (lf 66526426865689) (lf 132506789224625))) (node (node (node (lf 1613957) (lf 141303956250817) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 16643981329) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421857) (lf 69825364451407)) (node (node (lf 29139004497941) (lf 3457321) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (lf 15637979273) (lf 7449927751)) (node (node (lf 50031738724379) (lf 3408225) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542185) (lf 12396644407632502292496) (lf 132507057823949)) (node (node (lf 123708011454623) (lf 16107217008) (lf 123708011454623) (lf 123708011454623)) (lf 95509714816837451367415836) (lf 136904298930329) (lf 1745077))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 126454038577176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 47830836387863) (lf 3424567) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524526761) (lf 139650862661696) (lf 97318524526761) (lf 97318524526761)) (lf 12175256455500821782594) (lf 66527500754985)) (node (node (lf 2214830107) (lf 3539307) (lf 2214830107) (lf 2214830107)) (lf 136902151184567) (lf 1531274456747122708) (lf 7449927759)) (node (node (lf 1351717) (lf 12885426183) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 1810525) (lf 17249018073))) (node (node (node (lf 1302673) (lf 3211535) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (lf 125907840311491) (lf 12986944728738332016672)) (node (node (lf 7896026205551489900678) (lf 3178821) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33538661720085) (lf 138552827412566) (lf 33538661720085) (lf 33538661720085)) (lf 100344827939109294114947140) (lf 132506789388457)) (node (node (lf 14832607389) (lf 3219847) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 122610110881943) (lf 1974385)) (node (node (lf 125905692598437) (lf 16643981319) (lf 125905692598437) (lf 125905692598437)) (lf 96114251522628260181950494) (lf 123709890978005) (lf 17249050813)))) (node (node (node (node (lf 1335443) (lf 141304359002305) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 14362001425) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588751483038) (lf 1826911)) (node (node (lf 1812111379) (lf 3408159) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 119858981978166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564253893) (lf 1603340847951945796)) (node (node (lf 119309428007061) (lf 3359063) (lf 119309428007061) (lf 119309428007061)) (node (lf 855785096552431766) (lf 131956831289446) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966989007) (lf 8389501029)) (node (node (lf 1318945) (lf 12214902838) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 136903762043093) (lf 9445818464107209818288))) (node (node (node (lf 581639) (lf 9482770506747171700928) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 17046683665) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171361) (lf 123710025195727)) (node (node (lf 86321931657363) (lf 3195179) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (lf 972891882010476680) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 3375461) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 15101206735) (lf 1135039063399366860)) (node (node (lf 123708011454617) (lf 17046683653) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472891) (lf 52233044189259) (lf 991319))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 32438613270563) (lf 139648178307096) (lf 32438613270563) (lf 32438613270563)) (lf 13624729795) (lf 9371954918371161129118)) (node (node (lf 87421443301523) (lf 3506491) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849705) (lf 125358553464916) (lf 132503030849705) (lf 132503030849705)) (lf 113263389532354) (lf 66528037642281)) (node (node (lf 6241394717) (lf 3441009) (lf 6241394717) (lf 6241394717)) (lf 106115288703145) (lf 121510599237829) (lf 140203907735783)) (node (node (lf 55528894275619) (lf 14362001415) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244535) (lf 53332555816989) (lf 16711884985))) (node (node (node (lf 1433735) (lf 3326223) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 102266661453876) (lf 3288703013) (lf 3288703013)) (lf 8412670172895966150788) (lf 123710025212065)) (node (node (lf 48930482233365) (lf 3211591) (lf 48930482233365) (lf 48930482233365)) (node (lf 1387141674136010772) (lf 126458467762266) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 15906480331) (lf 16712081641)) (node (node (lf 4228112411) (lf 3441021) (lf 4228112411) (lf 4228112411)) (lf 1414163272302936090) (lf 118761685827734) (lf 62129454063665)) (node (node (lf 8412526040113556504708) (lf 17046683655) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117051) (lf 121510733455565) (lf 8523735135)))) (node (node (node (node (lf 1089541) (lf 141304358904033) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 15033171985) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356228145) (lf 53332690034719)) (node (node (lf 10403111059) (lf 3359011) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 131953610063926) (lf 4228259887) (lf 4228259887)) (lf 14027382921) (lf 13134568226422339960868)) (node (node (lf 7969822190145161576596) (lf 3359067) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772813353) (lf 136355548954736) (lf 31339772813353) (lf 31339772813353)) (lf 16040714443) (lf 8389500973)) (node (node (lf 35736342732825) (lf 14362001413) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 123709622509721) (lf 2040037))) (node (node (node (lf 1630343) (lf 3162371) (lf 1630343) (lf 1630343)) (node (lf 128105521160359) (lf 100065759117336) (lf 128105521160359) (lf 128105521160359)) (lf 7121298999747529801888) (lf 140202833862871)) (node (node (lf 117108525703317) (lf 3178801) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 117660629778496) (lf 62125695688745) (lf 62125695688745)) (lf 1044953874766004360) (lf 1071984270166769830)) (node (node (lf 120409073885339) (lf 3506533) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023577) (lf 16174948557) (lf 1957999)) (node (node (lf 8265006124671624741008) (lf 11274616839) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021037) (lf 122610379350171) (lf 1040439))) (node (node (node (lf 1417373) (lf 3227913) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 105564391079976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505150531) (lf 53332690018337)) (node (node (lf 118208171548823) (lf 3309887) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607917) (lf 138552693194836) (lf 132504104607917) (lf 132504104607917)) (lf 1679437) (lf 128108608659625)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 14832804037) (lf 140203907735727)) (node (node (lf 55528894341157) (lf 15033171975) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211759) (lf 68725718605853) (lf 68726792364093))) (node (node (node (lf 1695919) (lf 3211543) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 119858847760436) (lf 7315365933) (lf 7315365933)) (lf 13893165251) (lf 141302345474265)) (node (node (lf 84628054252200188107210760) (lf 3293515) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058213) (lf 139652607492186) (lf 12685058213) (lf 12685058213)) (lf 14832738501) (lf 9150666052579048063144)) (node (node (lf 86441664369572614550798358) (lf 3359103) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911211163) (lf 53332287348821) (lf 13577312605488242360368)) (node (node (lf 56627600613411) (lf 11274616849) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117039) (lf 139103053766813) (lf 141304358887647)))) (node (node (node (node (lf 565253) (lf 141304224686305) (lf 565253) (lf 565253)) (node (lf 57727649128457) (lf 15435874321) (lf 57727649128457) (lf 57727649128457)) (lf 11806208975238779502624) (lf 69825498701855)) (node (node (lf 46730922074131) (lf 3227943) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702699) (lf 105565599039546) (lf 11879702699) (lf 11879702699)) (lf 14564335813) (lf 15369543845)) (node (node (lf 1269787) (lf 3277149) (lf 1269787) (lf 1269787)) (node (lf 35737953558553) (lf 139654620758136) (lf 35737953558553) (lf 35737953558553)) (lf 8781650092566125297862) (lf 68727060930637)) (node (node (lf 87046200935750735069642768) (lf 15301640197) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311917) (lf 15101272277) (lf 2072789))) (node (node (node (lf 11342651529) (lf 3227907) (lf 11342651529) (lf 11342651529)) (node (lf 128105521225897) (lf 117657945423896) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933327044768) (lf 122610245099727)) (node (node (lf 7822230220957683957892) (lf 3424565) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446957) (lf 126456722931776) (lf 62126769446957) (lf 62126769446957)) (lf 6107537483) (lf 66527500755045)) (node (node (lf 120409073868947) (lf 3391851) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 1744981) (lf 7584210991)) (node (node (lf 11208532131) (lf 12214255623) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 999920078253801626) (lf 2039929))) (node (node (node (lf 253969) (lf 3260685) (lf 253969) (lf 253969)) (node (lf 95669055742114) (lf 123156577386536) (lf 95669055742114) (lf 95669055742114)) (lf 11953940561512599404548) (lf 53332287299617)) (node (node (lf 118209782145171) (lf 3473729) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855301943827497320592) (lf 125358687682646) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6241787981) (lf 16712016103)) (node (node (lf 10805813397) (lf 3473785) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 990910679573102740) (lf 1144046262788341934)) (node (node (lf 95119098552483) (lf 15435874311) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 68725987057693) (lf 1711436585126035516))) (node (node (node (lf 401425) (lf 3424537) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 131953475846196) (lf 12684992683) (lf 12684992683)) (lf 15503843527) (lf 8302034753247350751392)) (node (node (lf 119307280507029) (lf 3211601) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437260579666835849238) (lf 136354475212896) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1695823) (lf 199018987487274)) (node (node (lf 14966595743) (lf 1106053) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 53332287348761) (lf 141303419363537)) (node (node (lf 100616656707747) (lf 12214255633) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866551) (lf 139103322218701) (lf 140754603065566))))))
set_option maxRecDepth 524288 in
private def p2476674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb45104b8186560e1c17448478f2a28a43ce8a1d108e1aec3648a2518da24c6044808710162e02423c79d143a1e844fe87951452022404387ab0f6228c45008c8718d6256442389310d221c1c3848a250db6202c3c94c6b8f4227f43ca8c6b1451321e0438083038e07544fc86e3040e0912641c6e30d6131ae19587c2917b31543cf8a0d0f3a28743d089fd0f2a28a42ba8c6b070a1f9c45e8c6c90b3216402448bd990e25644238087010a22f4640843f06260bac17480ab03aa27d41ac89f898d7315463587951905321e043808318ea1aec36686bf13f228846258c7e990b1b6c3c84c8394521eac5188c8187ea31fe3d88a0098d71e545148087010a10f44078c6c98ab31545068c618f3228a42c68c5e98ab318450c8a2d0bb631ac3cb87a5145227f463f8a0918aa31b263fc39d065631f40558c7b13e931565168c610a7e28642ed8c6b0f2e28a43d289fd18aa01ac0348067009e01340258c7b13ea16ac19880ab18fa0e141c98a0507de0dec1be825f001e004c0a184cf0c8216f263ec7dd109325bc42488bf05d531ee2cd8c5e98f31c2c59bcb3712b531de1248207140131d63e1832b06360cbc3d587ad141228044fc8a31144231ce1fa8c71840e3112635cc61143228b42ed8a1d0e1e31ac514879b13fa1f644b78849120e15d42d489f518df02ac2a34c6b945a2874387804f009a1cd46308a190bb6022404387d912d625bc423884912b224cc63586bb0d7e1b245108a250f1a1d3c636c7ab146131ae50e85750112020c3e1868f0f5a1ebc2298a21142212042cd84b113ea31a6371833913f1319e3d78a2898c3318441cc5a3145120de41c883698cb164c5084c638e1e1f6262ac04f009615443068c55145231862c98c5f8f5e284262dcc5b140131763648a2498ab013c0258c5498b70fd421f4c59873a1f7262bc0ab05d531562a887950b461832629c25104aa16d42d981270256131425f8b4e98a307546268b990d21313e1ea87f4989b02ac0ea832d05d90f1622684eb08dd0f0e1e2805707852fe629c8bf898970d0c1dfc20704910ef61df83bc98931d4c623c20b0d6531161a1830898871ffc40183f916d5305e2448c16988313ec02e86010e6930fe2438c3f0d6215cc3a9875101c201e261fc013090e1ac435a8753042130f62cc85a315b930ee27b846e98731d4c3c84c37810a02245088a190b2a1a0a61acadf0d7a2b82619c04d009e022439a8792892b15b424a857296a717dc5a94c3187ee1d5c4024c2f8eaa14c43c84c2d87ea200a615c359035e046a614c5a50d05309e23f86b09817302c45e4c258b2215ba611c6db0d6530863c982a50f11307e42389270cc530760fe8246983711f42b84c1988fe305e3a886b0982b00fc08d4c13841a0c32608cb9d12b1303e12582a1048d303601f8118981725b4451491392ba244a487c979121d2356435894911a9302638587da980f1204602c5930ae121be2408572908b0194422886e98070e4c1b64c01920a25b44934bff827e0e0a393c72700b922ae42788aa914b25744524bfd97ea1f725fdc72b0f252fe63938792914f1cac4534bf787ea2eca5facb35117d2fce59a890697e30fa41854bef840e1aca5f6c3ff06f92fae3248be98eb21ffa5f3c4810d612f96103893497c72f6c43e4be1855a01e25efc84912512f7646d8bdb92da22f25ecc62d0ad92e3e00e801b0f362e3a5ebc96d1261229e396805c910324b4440484b914e212c2104bd59092256a442c96511092f4e4ad895d11b92f46240856e979f0ebc1be4bcd8e321af43484bcb88620df25e4c3b506f9212e42588de978f0d041854bc5871a1f725e1c84b114d2f0637a8ba6977f0d0c1874bbd8e9e20025ddc513099d2ee64ac8bb792da25aa5dac3ef16912ece19d830a976314ec3414baf86862eb61fa830e9757162c31b856c9753179c2e048c5909e23125d3c5990fa50ef61de805c974b25b445e82ec926b0cf4186484d909a242a484c93512a624225d1c2ed1743242c5cfc92d11852e764b6890497371a4c5cccb5711812e5e4bc8976972b19042b94b938b9a1f725c8c5330d01227e4ab889e971f0bb44c448c997162622428c85111912e363a786b69717007400d82ec971312045c14b8792be1f0a5c2c4810d6923c64ab88f0970716342b74b818e9e1e425bfc6db0d6d2df636f86b496f70e4c1744b798526095a479c8f312ca239a5b5c51b16d52dde3ad851b00f12dd638486fe96e7080437086b496e31c3c37e4b6f8dfa2db64b4893d92f224f25b5c2b100f12da640887fe96cf1ce457d4b6584b20dfa5b1c75516c3202c3ff4b5f948602ac53c4b3d967a00025aec40316b7192c4034b59827e17025abc84b12692d562ba856b16492d3600081d716992d4e2fa805c96a320244014867838e071242dc867107b012441e885a906f20dc0004b4f80022d36024883712ca21625a5c86512ca23f25a4c3a906f92d1e38c8b45873a1f6a5a1c4810ad52d0623b8b3f899a114259ec0651076259c4334b3b90ce019259cc11f0136026259bc7d9166b21244b74b3381b215ba598c2070d692cbe01f8246965b0cac5444b2b86360c845384b298d862c2458886bd162d1b0e5948b050d862c1a594c6bf0d922c3a592cb25164e2b242be8acc964f160c2bc8adc964b2b54572857715fd2c8e0a0800300b9) (ReplayFast.packedGroup 6 0xcc07140e580660392073c03301cd085601a8214842300d410840e9806603a2060c02301810b7e04382de83e300940f841b5810a06d210bc035042d084e01a821288df009c23741ef804a07ba0f5c02503d507b601281ec83d300940f44d43810a350a6b0c0231ac134262758d08878b009c1e24d8b8b2a15aa6c4c27b05bd361e0cd8329083936160b3860d1b07016c1e54d8189121ae26bfc51d0a1e1e426bec78b0a221e4a6a7c7ab15a934ce69983e915160fbc6a7494392a6250a6bdc03f023935e63dd8ad0917f257445f493f92da24fa6bbc157087535d63de8ac89ae71194228496b92d625626b8c18506f9219643280649adf0a0412f4d6d8c6e200a6b5c5df074a1f726b4c0a7074a0baa6a6c15105d52186024892310c1352e2e68aca89eb1e2c27a879092232edc48847318e621dc2699cd33151635341ad8d4a9acf06b421e48d591aa019241dc83b000135962e68cd491d3255c4744d4d9a662a2c3de8d4c9ac71bd42d487d29ac302540ac80be9abf07040f74d5d807e044a6adc27d04bd35660e1837a9aaf00fc2d4811a9aab17343ec4d538f7a2a2a4b5c96d12d61f6a6a8c737100d35365648d33151635345e08d4a9a9b34cc5458d4d1a9f1edc56c4d4d9a662a2c40a8d4b8f622b525a5c529169601926a4c53b0f25351e1c284389a8b19044034d4382f2055c0d94d41870a1f6a69bc7191a6134ce50689cd06862fc418482031a662b5469b8ad9040e34fe3d98ad09a7b20a469dc6f50fa534de40a8d369a731ecc56c4d379002200c28e818900f134d6415853b0f2134ce1a18309040e1eb45684d318ee61cc63ed8729976e2532393c7290e4d1cbe397805b0e6122de161806510ca22da476c96511d934be10383089a5b1b2c65a4d2b9a561edc3de8ae89a572a343da8a9c9a532a1c693c7bd154534963d787b11519348e58a87b515c134861068310881b11fc35a440b881a01cc2054d1f87fa2daa1bcc3791a3b0aac12f46018bfe180402e4429886210a418443c180b2016c1e04d1b8316103a68cc5770a89345e1f980d506152f8601a8be09a2b1d5c20088009a270b3c3ab87909a23101c4014d0f83aa342c6684d0d93d201e2432c96510c9342e5cc82e89a1311342674d07900e1ffc1f788349a0b151448486929a070ffc1884cfd90121ffa66bc2c10ef1333635e868e997b1f645f98544920f25744834ca18f3228325cfcb350d2124ce4ae89328c0b2e7c51487950c0921fe4ae887e8c0b18145cf8a291422012c027858f0b2a183261bc409100d18165cf8a290f32319c5cf8a290c0a280404480850096013c306868310263332302ca2d14222e7c514860518ce171c67e86550bce165461b8a0d19ae20a44fa8a090f8a1e6c4fe839d01560ca462c896f12ba22fc1788cbd038e32844fc4d01865233fe4248c5899fb2e7c514804b009e1e643064b9f973e2842679c58d1685332e2c98682995703645004b9f908e319c665481d8022025c470460598ce0224042804b009e2e7c67986050c16318440e8cab146133ee405874f0ffd33e622984b699e71e7c6794cf58dc6312a679cc6701122e7c042804b009e18243418cf318ce2e7c3cc8cf50ad533de5ea87c299971eb4665856a99eb28a43d68cca99e72844677c7af0f6a28a44098a3098cb1eb436a8a2092a3254c4a8481d903a1a0a608cc110a8931864068682973f31846778c649217242c5cf82ea99e3114c2a24cef98c220e63d7883899db1b943c9486990d20192630c04b009e318430247258112021c35d872492b7066c331895b0f8531de19c8c7713f133ae4078c2c925724b44954ce98e121a42673cb6d0dfd339623d8450999f004409f88e098cf319c66787991451338e385877299c32054043808507ea0d1c21f4cdf87261f72667cccf18bd33760e1825e99b71f740ea8975118a0ba24bbc97712f2252a66ac70b0fb1333e66a8cce99b32edc4934cd7810a020c06c834d02353356633804f009618dc320879f0c11334e06c8c2492631eb451086db126133460ea869098cf013c0258c6719a218dc320860499a3319c667ca311956330e5188cc9198533363db8a30999712045104cc98112020c24086df0b3212d2663c5851975331605582ec99871ecc51048c792ba231a49dc95d1275330617685430d25307e06c811a920b307c4824bdf88a612ba392c7910f261d3c3928a210d7e28724adcbdf12b532fe1c287dc997b1e543cb8a2d143a0e740ea82f09977066c3314c67809e012c633860d18be32e63ca8a2898cf28446338a11009e012c3da8a310c621e543054cb784be0e0a65ac2c10ee532ce043808306960efa658c34b061931de043808306260c9463b4c978d761b2435f8c96995f083435c4cad841a1ad2655c7ab1451238626785c4909f213c4704ca98eca1e42653c5db0a8e32965f987e099471f8459acb351265328604380830696092a10dc21b0835327e38787e0993b176c3ec4c9b8bba151a64cc71108b61a3a64bca21191e289264ac70f0fb5324e38486c90d1d20ee4b3883a9923066442dc85b00c9323e0448087009e01343a789310e6a1e32646c27304de108a645c7ad145132263878b4487b306541ec8420990f1bcc3c94c5b810e0214195831b18b6282262ac0a705d522f61c3841c908f15d462a8795145222f4504884718d7)) (q (ReplayFast.packedGroup 6 0x352a731ca4515262b7c71b8b048d271b043494e618016236272fc85d113632540ed4e5d8016245272dc9731cb324ac331474b8e96219272bc46d0d41395606c81189ca70ba46f88e5183922d3a727c0ad05dd39362ce8dfc9c9702942a34e498dde1f4a714c8651c522cea723c6db17cd38a642c8e291075391624086b89c871cec57e4e418b3215b271fc865167621a441f88591c1638a271ec0ad014a216442e883710ae07dc01d82229c3b0e1c70e4e3b958e0f3c54e4e399216151a71bc0d91c6538d6718820d0ae618fc7094e338b362f42718c20d0912384a717c73b162d38b603d807f044d38ae08f85c09c5311542a24e278dca1e2a712c0d91c47166c2b64e218aee151a70fc599096d0ade3b98771056e36ca70ec0ab1b0e2f741754e1b8a26113c2674e19870e065420e4e178722385605682ea9c27003400480349c231c6c29287709c1f075434b4e0d8a2a3422705c5dd0bb220f2704c32f1be12e8e0558ba31c0f16146374e05815628ca701c0d91711380650f89df10b537fe2c88dfd81b215b26fdc5210cc137e610e841a9bef0b0420d4df5868a37ce06c830a9be30e3c6f7c1d105d137b6160897e9bd70d1c55d4de98e8a2c3a6f3cc5306d5379616083270835378e1f183e110b509e60e983890576094413c4de181860c2a6efc12b169d377657c8adf0c222bb250aca15001a002400588ca8003117c00088ea9bb7223c49e8c530dfd376656c87b51591375e3da8ada9bab2c346e9c7b515bd09e638982789ba3067442188949b9f17646e6c45b0a89372e53b861114e937265668acb0c222b226e3c5c90a8d3716483891a9b87370c19a832b14a1370e52b832f14e10c8e6e18323065e29b26e1ca510636294a6e0c387135936fe6df8dc115d6188c56e4dc18c2a186456d4dbf96062ba43088af69b7b2bfc2e68af29b771924325800c9b73143c28c84b49b6f0f3c1c6841a9b6b295c3658ac09b671494291885a893f127c252878c9b6324543d8891c97732ee464a4daf9b5e294c19c8a369b5f0c941918a329b5b1c3c5494dab830a050a6d4cb0d0d9a29aa6d3c2ab055e07126d2c20b0d71368e36d86b09b43146428a84509b3f00dc019856e81cf06240734d9d8f6e28da6cdc519091536663db8d978f662a526cac70f1619364e39c86fc9b2306140a04d8f8e1e1a3a6c6c68f11c5357e385870f160d343e58a8cb38f762a72653c0730ca12f3e038806d0ca127c60c480e493db11a425749e988c612ba4e8c57d13a1279636586cf161115f62be8add0b02290a4f0c0df061515f62be8589147d277648b857d1291276666f87d90e3229ea4eac6b309321ae24e8caff15ca15fc52549cd87261c644dc89c997ea1f6a4e2c0590281270601b80350d7125e60e08978937b28d41a68a6c937307545bd49b595260d3452249ad864e0754174499b879e0c7420d497f83360ccc211497984fa07a24b6c1d30d21259e3608d0e92cb15dc6534015934e00524a4c999129124b64ca892c9247264c491491d931e247248cc9ad1231245e4ce8916922b26ac48a48fb936223ea47bc98b11ed23d64c288f491cb269447248e39342238a46cc98711b123464c888d09197266c465495d87d22f3a03cc98300f100c6010803092af00946af4953853e32ca020c021008100ee03d803a807b01ec01e403b805200ea01ec029007901e64bf8078801b003403c400b801601e2004c00900f100564f280149293274400a492d939a0052491c9c9002924764e08014923327b400a491793b2005248ac9e9002923ee4f8801491ef26f400a48f5936a0052472c9e10029238e4ee801491b326e400a48d1938a0052465c9d5002901be037801480db01b400a4037806e005201ac035002900c6018801480e301c400a403380660052024c8d90091000646c8000913b236444e406592460192420c923108122d649188f690bf252442f48439292210a41fc957107d226e4ab889a90f3255c43c485792ae215a459c96711e922be4b388ae915b2594456487592ca21d2048c95d012122664b68918912f25b4465486d92f221b2447c979122d218e4718862911b238c468488391c6220a0aac92d02a9222e496891c90e724b448a444992a6112213cc95304f106f64a981bc89cf23ec273444991ca112213cc8b504f121c64598278837b22640de486d912e06f20bbc88f02ed0556446815490d7222c0aa409190e20242431c87301210196436806490bf21ac032404990c6012242ec85d0091210e42f80488003210c00048419082000241fc83f000130fe0068c3e988700dc6214c33810e30ca6b1c35f1ac5347e01b8d1e9aaf0d7c6ab4d17868a345a6c4c6c119a11c964058724986320646184c5b8626316a5bbc03716ed0b1603f82c4833b01f40ce419f80fa067a161c07f0585077600e81dc83b300740ec41db803a076a066c02b0199032e01580ca83f700b40fd4473805e11ca23ac02f08e9117e00f845e88bb007c22e45278102149a01dc019007514a604085288a570204295403d803200f26afc27d1abd32ce0438d8898771b846594b79804e30ea245c037091514f6044853c8177008c05d40bd804602f205fc023017d0b7604382dc85b7021c16d42e1810e0b820d8c085036106de04281b6808300c4020426984d22de20d9c08503652dae01b8b6a81c7) (q (ReplayFast.packedGroup 6 0x33fc4c280d70042008c08a80511e7e3c6c7984f5780a2008c01085911ea70454798cf150ad9086e4c7821b1e613d3636e86b29bcf25a4428888f1bcd086e67f89851e7e3c6c10d8003000e001432088cb133a263c4c983151ea626542e48f57135616743ca87971e9a24644d0835f073a336c46c4f5380a2009c01180550b221e7c304855e8437086c4c787b10f7626ac4d28f7519f9086e79f8f1b00a206d467f898505c6014c0038005000624641e58fa90b363cfc78d8cff130a263c0118021000e00140018f4d022a030c7b88f3f13260e7478d899d19fe26144c78007000a000c3cc835f132a23642ed8c59062a25bc4ba88bf118e213c174821b05fd3c6e7a989b10006001c0028f1b129218dc67f89851f5e263c3d887bb1356269440987ff1eeb1d647ba4fa99e7e264c4c78053000e001400183cd079e23447d4837a9f5f165c0118021034a035c08a4fad856210427d5c25f070139460e88e509c2b0e6c70a48bd862a0f3c45e4fa99a3a201a7b1c02700421bcc7b14fa7804e008c2c5855e9f4b091c4c34fa387960df267fc007000a000c67f8f57122933fe4c78f3f13260c540038005000633fc4ce879512323e7c7d0c79912593e7e1ce8f3d8156176c2c28e3898df0aac1c1490b815615ec4858c6e99ff263c7bf80eb000e001400185950f32265467f85c70f2a24642e98f3d119533fe79f899300060014003879512320e744c78315015633fa7cec96f18b13cfe4c78f3f1e613cde3d98f369f37209c7244f9990523e5e2d187d29f2b1cec5ba4f9384221ae27c8c47f0d711c861d187209f1f0d6476e4f8b804e008429d8593096d3e0e01e80f891a7210c4694edd8046008476e4f3f931e3e2c79f83f707f201e43248f7e9e7f000c00280071e7e263c7c188009f1b111c2634f8b9e7e263c0028003000e1ffc7c1c8151ee13cfe4c78007000a000c79f8f831ee13e262ed8cd49f0f168408a4f85807a03d27c1c3f9102a200c3258f7e9f0302ac7774f7f8f7a2662793c0731e4d3cfe7bf875b000e000c0028f3e9eff01e4003800500061d6479fcf3f11c93df615282dc9c330f4c70c4f7b901a1ffa7bcc2cd05653dde31888029eeb1d6c03c4f7384060fc41874f718f6224527b7c74f1c8d3db63d589b09ed71c3c4d04f698f5a23927b3c3f517793d9642a803a9ec714ec25b4f618c762d8a7afc63d00f13d763d789149eb71ebc4cc4f598f5624527abc7b1131d3d563ab875500f13d4e3db898e9ea31bd47a44f4f8d621ad43a982109e9b01440118021023a046406b81b49e971b7c79a4f4980a60084012824704960a8416f4f4797860b041104f458d76001c00280031052204c4128993136200543d98719168a26944b786e11e873c0446c4f418046008472a4f3f8f76263a79ec62d0b823b9c5ec49c993920baa79dc96f0fb53ce679a89b093370b044cd4f378dbe269279ac7b311c93cce0ea86cb05823afc46e841a9e631edc4d84f2f823a04640bd81b49d17009c010805509663a2c25b4f2d8aee3cae0cd890518dd3ca636f86b29e4f01d43b04f25902a248a791c81510053c863da89989e3f1ed44d845158a2a170a78ec0230042068c06a81129e371ef44c74f198306102278bc59912913c560bf81b49e27075c3484f1180b2015c39a4f0f8dde12da786c5c91c0d3c2e29d84b49e13112c2454f078af631ba782c37d04fe0e0a781c2c10d9e1dda780c1d51d7d3bfe365873b0d1e3bf66968bd712993aae2938eab11fd065e1d0819708453bee3ed87d907420e7c26f8ebc92ef313c4bb8d2c9df305fc0d84ef787fe0dea22ec4db08b93bd650c800b0012245a779c5c10b8a059c276805c969b073c5a64ef187461c8c3ed4eef8726174c71c4eed8c923bae3ac88069dd3206c6b64ee78302038a772c2070696091a771c09d05d53b8601f84b29dbf002c00680329dbb06bc08e4edb8b4620941a38e489db314ec3424ed78a721a1276ac6c914c13b4e3cc8797159d3b4614282dc9d9f1c643b84ecd9d3e2562765c969111e16ca764c88d12e93b1e15c841a98af0ca462b4ec591822d5c6744ec38d9633a2760c6390c6a384a716ce2d03aa286a75fc9330d21319e75f80850112319c3424ebf810a02243414ce983aa33a275ec5271d7701244804e4f8722393a707c45b0e36383a75cc7090d1d3ade2e885449d6b0cbc1938ac29bef0e1c6fb4eb38b262d0a390c7210fb53ac62298d189d5f33643ec4ead8666066c2104eab92da20f2754ccd90cc93a9e72d8cde9d4b215c42e4151833205443314ea388a6324a73ece7d033d3a8604d81189d3f2edc6044e9d97ea337a74dc32d18ad3a6615e87210ee53a5e040807d0cc93a5666f8cd90cc136ce0408db29c3b0ca470e4e938dbe2f9a748c59916853a3e44789249d1b0f546f2c3871bc93a2e286853c977701645dd4e819d0216f2744c48712293a0e2e78e829d0f0f54742c3871b0d3a0e09385b49d0306142e14e7f833a39f642f88949cf734242e14e798cce137c3314e77841e1ae273acdfd148d39ce10483088177056404a80ba9ce3225c46d4e6f8b1a15aa736c159012a050422684eb00ea133a735c6d517cd35361c88d4c98ab0e4462a43958aea160c5928dfd149509b61ca87db04da0daa734c38d03361072733c9fd0012003400588f69ccb1c3c53d4d4b8bb6) (ReplayFast.packedGroup 6 0x3c8e02880030fa610fc0bd8fbc9c7b16447a040259326001c00280031e5e245471e8025002a3d2446c8f1f1fb2268436487c312be25447ad8007000a000c00a82c11fb22684364802700423c8c0038005000612047b44f23896214843848778804b3d744c88993000a000c003802511ee0e1c79789151fb2268479189951e3e086c7b88fbf1f760c2c184895917b6370417589870156080c7a289849f7f001400180071e5e24547b68fc90435009602980510046009417c87a1078d3dc671e8007000a000c7978915004e008429884b108fa3d6a7aece3d004e008c0108007000a000c0128f7105f223dc7ae89491f1626747df8fe30a6211f42584fbf800e00140018f2f122a3c8c4ca89931e3e086c7dd830b12c222047df4fe384360ff41fd80789ebb001c00280031e5e3d727b8c21b1ee23f8c4d883ff10160c2c400880303123d527fac5330f113f8e003800500063cbc7ac4fbf8436001c0028003018603647df88f49fc3066c0794f71800e00140018f2f122a3db40018005000e246479789151fb2268410d83ff1f7625645db8f709c7b001c00280031e5e24547ec89a11e3e008c01286bb0f8625645db8e3d1fc13d1606a80789c7b3c7c003800500063cbc48a86bb0f86257c5e1895917b62f5c791899513263d144d38e3d0de6261a71ec6bb1fb2268400380050006075436d88e50d26116c22c8fd9134207544c0897d002e0bb46f780ab1c793d1678f8007000a000c79789150d761f0c4ac8bd71fb226847a28ce911b13d163b38007000a000c79789151ed2086c0298021004a3f8a797c007000a000c7d38f2f133a001400180070f3623dc4c98f1f1fb226847fa89b11fee20947a280151e923d0c36588d89fef3c7c797899d1fea26c42d18f370fa53d0e7ec89a1000e001400187b30e322d1c4d2896f1dca3d0a7fac0050006001c3cd88f71fb226844098f5f1322168c3e986ef002a273437a89869ebf086c1ff88010612200c1578f5e9e5f195479780050006001c3cd88f71e4626544c98f1f1fe73e7c7d34fef93e2200a7d3c79512313c5e003800500061ed478b4f2f930a16a4028802300423cba7d2c66319b23162791c7991e453ce61ff88009e473f644d080050006001c3d388f713263c7c48a8f231e723e9c2e385fb123231644b78bd50f861eb43d586bb0d9226944d88b5b134d3ce6003800500063d6c48a4f23800e000c00289151e4623d44c9899d1e72001400180070f4e23dc78f8fd91342086c185830d079a1e7c48c839d1b0e23745ea87c30f5a1b344d28207130d3ce64ce80070006001479188f50f4e23dc4c98f1f1fb2268410d8021004a3ce41e683070f3e24641ce8d8711ba2f543e186bb0d9a3e9279cc003000e00143d38fbb1e723fae3cf89189fcb202c4014f39800a000c00388f71e72264a7ddcf1f1fb2268410d87c30f5a1b344d28d2f130d3ce61ce8fd917722682791cf230b223d6a791c21b1e823d6a790c8151f853c7e7f289ab1e723c7c7908feb1e4626c278fc3131eea266410d8fbb07ea3c7a7bacfef04353ce60028003000e3f944d5879b11ee23d41968329130e248c7728f751e713fbe2ce8f409f770014001800706261e6c47b821b00a2008c0108993064e261c7f78fba9e430c4c10d830b01b23c8279acee51e693eee0298021004a090412386f11fa13dd610d83f5000a000c003879b11ee23d41968f239e46261a78ec0051eea3eea081c21b1e3a0fd4185881500a61f4c0818801087e3d547be4ff18a3a01e27f7c307022604640be85a70369322664489189e47001c00180050626086c69788e51e463fb63dc89989f6f20447db4f2384360c4c18482030616001400180070f3623dc06c80e111ea01e419486491e46248a7f5c31304360c2c0028003000e1e6c47b8327065a248c4c28f1d01b226643da89b1102a1ee44d28f7510013b9610d8021004a1b847724fe58626086c0298021004a1eb44d28feb1fca261c1038241048e0a8c36e8fe905bd3f967f5821b000e001400183351fca248a7f5c21b0f5a26941898007000a000c697830b11b20ce44c287af01b225227f4c21b0f5a1eac4d289b11fcf0fd46974fe587ea3db27f1c2071a5e3f441204fe193161e8417c8f7112313f7e28b84ce9fb33f64003800500061e5c48a821b0f5a1ebc3d589a5129226c47ef831101c23dd435c8569100d3f7e0018007000a1e5c48a87af12921eb44d28fd90f5626c4776821b041e01e43258fdd81c2201c7edc6af0ae53f66003800500061e5c48a821b0f5a1ebc3d589a5129226c4202840700f23dd47ebc4890c923f5635c8fd3860e15ca7e8c2a305bd1df6403877d10053f3e1a28fcd81b22fc25ecc0d90b2e2f625adc21b0e9e1acc1078c1700f2101c5ad4fcb90323d9a7e4c405080e01e27e3c07301c93f161ff8fc38f6626c27e0c2ad04253efe0cd80ab01e53ef608180e50b2a06ca7ddc2af04253ee6160839d1a613ede40a8f489f6b2edc46d4fb3868a06bc21b4fb184260c427d7c8191f530fd44004f8f8e721dca7bfc575000e0014001899913ba16047c78984852b0a6c14a841a931f19a428185288437086c4c5898f0f621e6c4d54f71870a32527afc63b1ebd3cfe2e987dc9e63174c2a3421b931e086c7bf4def873237ba78dc40106f533fe2ed8cde843733fc4c2859b0436)))) (q (q (ReplayFast.packedGroup 6 0x1c0028fd91342086c0128017130a0cfc47b834911b207541a28993069a245478f86cd0f8625645ed8b8111a22edc02889a507fe040c4d38bbd10163222081c003000e00147ec89a10436009400b8985067e23dc1a488d9069a245478f86cd018b1f0c4ac8bd719d1005e062801680f3202c40040178e463c7c00380050006009410d807913160d0448a8fd913420cf446c86cd0f86257c4a88959176e0cec4c98051134a260400b891917720e843d3899502062cdc46585e1133a20f447f852b19ae269c36d8f8b1eb52cde08180791316000c00280071232009410d8f1f068224547ec89a1067a23643668b370f8514ae7ec89a11302005c2958efb0a0a34b2081c003000a001c0814bb98006001400389191e3e009410d807913160d0448a8fd913420cf446c86cd16472ee43e147239e3e001c0028003004a086c03c898b068224547ec89a1067a236436687c312b22edc19d8993018a2464391839f0fb5031603c87a1131501e60018007000a031449680eb164601e47f54b5b8302039203ccfd913420e7403c896f192901e60128051134a0b8c20a8079000e00140018d41134e1e6448a83650f5e1b743d5894916b626c26a0cbd500a2269478f8fd91342001c0028003174a26ac77288d91a3b1b2c7804ba58d921f0a5c6c6dd17dd2c8e0038005000603144968007000a000c4918feb1e3e001c0028003004a086c1a389151fb226841a188d90d9a1f0c4ac8bd703aa01e434840c59fb226840128f1f0436001c0028003018a248c1a38343122a2364366897d8f8625645ed8c4c818b02ac7ec89a105c603ac02889a5004a3c7c0138021000e00140018415018a0e6459188c117b62d5c46d895912fa23641b282bb12fe26742d186df096e14ec5c68014818b031420a802505c603ac10c83650f9e02ac7ec89a11e3e03140ea8051134a105401282e301d608641b280070006001436f82ed11822d5c0138021096e2e344d3853b1fe626725c6cfd91d8626824c1c6df004e008424085990965031602889a51e3e261c4be895912c22204062497d800e0014001821b004a0d2c48a8051134a081c78f8fd913421f0c3d786bb0d9225243d589a709022e344d840c5930e02ac7ec89a11302009c0108007000a005c0018bdb05da38540e7897d08b6116441e80c510aa1b8c4a4803d090203e4259819b130525f65ce8548818b26044be801710b220f441b8855018a3e12591c39903ae0bc2028c007000a000c10d802500a20d2c78b405180a23fb246ac8d507cd237e7ec89a103aa009c0108007000a000c3ca87cf12320e7417888c116ae362438c89a70a763c3a465c007000a000c2ed80558f4e24b2028c0511f85014e0ea8ba480a3232c028821b1fb226840038005000623643608f4113261a8c78f805307fe190479a8803100e1cdc7aa8f1d002a0c4406c88f51646267446f8055070a347477b48df9e3e3f644d08007000a000c46e88df17aa25443e18d2d13561c6440489189647001c002800310263c5a4c8c95f12a234b2028c8cb0436001c002800311b200940288f5c9307164c4ce4055800e001400188d9033625fc20e82c1079a269c79a8f55100d01467a089931322086c7ec89a10d82009478f898300a60144003800500aa000c6e088c317b621344ac87c313560d343cc88f5132a02ac2cc87b30a8e26c42e386410b8215b40c08b229197001c0028003004a3c7c4658d411322086c003800500061eb44d58341069a1e6447b88f5132a3e047d34f23870e259a6a0c21b1f8a000c00380050d46009410d80511e6a050c6a08f231ebb262c1a08f169e47001c002800311b23f644d08f23173236226a0c00300a21a8c79a8143000e00144658fd91342236436080251e3e086c6a088f71e46230c5ed884d12b21f0c4d5834d0f3223d44ca80ab1e623e9a6a0c003000e00147ec89a10f423502791c007000a000c46c80251e3e3f644d0821b03aa3c8c1a6879911ea265405582f11e8b0e141be4f41804a086c003800500060d1c78b4f358436001403980e11f613c8e003800500063c5e3d689149d1703841884d418e1e2462081c91900f33f647b54025804a086c003800500063c5c4d883f506160c247918103122a01e46a088011006062478e4d4184360fd400380050006206440d8f691d16009c01080551a82201c35787590a7a12c26a0c5671eb501e6012821b1e2e26c41fa8007000a000c7918103122a0c2c1848fd91a82206437b820f0d5a201c0c480791dda3d6a6a0c02504363c5c4d883f5000e00140018f411e46040c48a8fbb12b22edc1848d41134e1b6c79a4d4184360fd41848fd91342014c3b387190dee083c16e8d410871040e002821b07ea0c2440a81030dbe3cd610982af1001040e40a821b07ea0c2c00181030fa616647f74f238436009478b89b107ea0c2c0018f2313561bd47db8d6317823fba791cfe900493c5e003800500063c5c7ac8007000a000c79a4f179e823f644d080251e3e086c0298007000a000c46c8f45002a1ecc4d287ab13561e6c79b88f7139a23441f48bf10612083c16e8f2310523c5c7454f45804a001c00280031eb23c5c7cd4f41804a001c002800312323d044d887951eb13d0610d83f519d63d040c4830a9e83086c1fa8ceb101e0c2440082af1fe13cbe21d84370f0a20b271ece3d0435) (q (ReplayFast.packedGroup 6 0x288435e87190d1e114c3918089010612dc645806900ce01ac37a879b1f1627e261dc6f5096d2f7e65c895598d6013e3028a1918be28a402786e30db627e451283391f7e25645eb895517be28a24aacc5f187628a2027cc5f145225547db8a3101d61a1c3028a190112020c63b804f0e9e33e262fcc5f0f3627f2027c6050112020c02786b117ce11ec2d5846f096d317e4aa8fb714621a1c3028a190112020c6648a290662317c4fc86e3191e33e651286c91f7e1c244ac8bd70d1e211c67c4cc98d0e0224041804f0dbe211c7de84b698bf255450686cd1f6224e45c3c8c5189925567db8a310c0a2864034806700d61e6451485891992255462f820713f21b343d38e671f622d5c5c34fb183aa3edc5188089010e33a43488a250e0e1d3c7d84cc999922802670c795145931a61fa8c4498bf0c4c19c833713f23f9c504495592aa28a4634860514323edc5188c23144a25545148fbf12b22f5c61d8fb71462308c5efca250112020c4238bdf192530ee2408c5e92ab3edc5188c23144a181450c806900ce01ac6708c3b0dbe28244fc86b305821b2c39b87090ee6253c4aa8933109e3ab41e68309068233a47334fbf8b122e92664c7bd0f6233245084c238e9e308a67ac087010633d27dec4b5089611ba784c6d90d6109de7878f09096909c613882770845380e3028a190b0616245068e0313e93d9641e8f64999333245144fb78f561ecc3da8a291f6e28827ddc20d03e207127cfc3291f3d3ede6648a109f631b6c3c64f59849609240df81ee98d331a463b4cc38b5e1bf2633c3a10bc61f724d8c0850106012c08e811b012602fa41cc2b9136118163028cc31072319a677c1c30705330e677860498db1c2c7dc42f181560bc2302ca110c0a28a47ac8813198518163028a11011202142c9867f0c6e31b27d3c38d0fb514261cf841a8a07140c284877096631b5c5984f8b83aa399a7c2c1930cc508de188823706153dfe09f83809eeb25bc6314f71920e151a7b6c70f0d213dae08780c09d770e7417545299d7614a27adc7191eb6363a7b4c5db197b1c2c65e4f638ba61f627afcfb508393d7609f85c29eb72d5c4b887d89eb316546334f57887e0fbc1e44f55810a020c034806700d6046c08a83550136399c7a8c39d13913d2625a8f09096d3d0e1f48f4302b22d227a1c7a500ae0fa419d82f906120dec1be81c302ae07ac11484369e830b643c54f37876a0dea79ac7090df93c863d98ab29e3f0c347e0830a9e3b004405e4f17920e152277dc3b107660172779c04109613b96158841300ea1d8a76fc6430276170276ec4fb02ce0172760c2530e093a7629d859f0cf9395636e8e3d840a1aca71ac3f9137e27fc4c6880110061cdc307864b0c8e061431e8a8d151e2a443dc85cd152a1d3c54b870b0fb225c44b489431bb61bfc5438e31849a0e0a709c80f17d634f46208d9f8c9635061fc88029a7b203c644c75b18bb0fdc4004c419402002c004800d12392f3e29d882b0d091a5e00f801d0d2d2d4e3598b530d612ee623d803696a711ec10680368a2b14542e04b4d8aee02b45a68b4f9802151a47ac9f50016003400488f4969b06642ee8662966f200c4f8831093831ef44e049dd94fa1eec53649c18f762b82392c72518b926c615f885a8007000c77949ab80063b024d3c0031dbd26960018e309343000c709499d800638d2037c00300dd26660018bce80db000c0364033800600ca038c00300e100d60018034932b000c6cf4037800600da4c9c00313811c9e00187268c03000c300498b80063102453c003114d0ef600183bc930f000c5a9405d800601724c2c8e708bd260e0b3815d06fd260627784ce91bf056c0a048cb9eb223ea3f1c265051d1c8e38c86908a570e743f1421b88b611645a640518d2225b4028405583a601460e58b4e804f0d0c1f48d2e8047168c7cd402181c20c2a00bc34b000f1bc43e9400587ea3ba2001c21b000e00140018017004e262c0108341067e245447a858700a90086013898b002e15d410d80230042001c00280030f361e9c48a89950b0e15e44c28e551291009e00b8575004e0c4c02889ab0a5626143cc89950e46267476e8993064e261c7b18f508a5714ac4cc80511356001c00280030af63e82295c05113560c4c2ba8007000a000c3cc8f75132a23d4391832d065226744c38d3d1245014618985750436008c0108007000a000c195832f0662248c4c389851caa3dfa013c0170aea086c01380230042001c002800300a214ac48a85870b0615e44c2899d1292036408a88cb134a12042b88675095d232e003800500063c5c295c051002e15d410d8007000a000c391899d0a56261c772834b11ca3d8c37a8f491e421f4a391c21b000e001400185850aee26144a4834d1ee914ae7ec89a1002e15d40038005000614ac3ca89190e461f4c3778f37002a26c44e68f5f11a11c8e7ec89a1000e00140018829102620944c989b1002a1b2c7a1452b80a2005c10d8007000a000c1a6834711ea264c2bd80ab1292260c46f88e481e303c42114051800e0014001892d00a21e644d54051800600140038017125a01443d587ad13621ebc4d28949020718dc67940518436001c0028003133a1e6448a89dd0b12261471e80d9068a3d5a012ce9d16f5005e10d8007000a000c0128017130a0d3448a8f6d0006) (ReplayFast.packedGroup 6 0x2a044fe8ac3108e101c1ff8aaf141a308c58b8a1114ce1b8c5f78b770d6928465848dc113ca3b12506c7af07fe2abc2038ac30f722c440f980890e4a1d6423f81d51d6a37043588da311821aec7a38b16908f1ebc3de89f908321ee45888b1d13fa2b0c3d08a810f3a1584185830903e61c9475a8a111432211c0758a01812e2d6a4fec04b1a7a0fd44078ceb06160c244008189041a1d644d044198f5e1ef44fc8a01163a1ebc3d08a810f3e2b543ce8b0913521ee45888a27062627f40ea8a0d01d60d145618a19079a0ffc1808aaf18460e1c6e08b17118222ec5ed89e505822d5c5e1885111b610643488e0f044e0db40a3871d1ec928663d7879d16121e84540879f15aa1ee45888a11101a202c57f8b1713ca3b144d48a271bde385416081d50e1233a449c8bd7115625341138cd7007614947524a119612075440087370e9e2c5c4f28ce9125e24e449e88c516ea0ba46e0824d070a0dec5574a0d84321e84540879f15aa1e7458483651496203c6268f6711822c5c5ab89e519d127f602587af0f422a043cf8ad50f722c44189856114ce1c9430283430dc6292c56186b50d662ddc20389fd062220343fb87e50fce060457f837d0b822abc57983870b92242a504c04b0012003400589929403012c3d787bd13f21ee43cb87990f2a0d043e4834b0f9e1f341a68b0b15ae2c4c5418a69149a01042bd8c4d0156230c426854908a612cc4fe840706022ddc35949fd8096200c4008b770d5e062418849f995361e5454c48478f422a043ce8b0903aa202c3f38b1706fa27941608aaf0442302c6e0472594ce081c5884605869a0d2452d87af14cd0e9e05980988113012c5f0408380162682035c7bf0f3e1eb403540698f7e0c9c32a803b044e228c5e18bdb12be1ebc3e1858305d20e74034806b0f3e2c4c71b8ae680d72b4471b8b2480d328f43cf8a4c80cf2c843da8ae6809701ac03380690c0a28640258a1d1422399c041879d0f4628b450685db0e4a3e72043c883121902162ed8ba28107020c514804b0f2e2872041ca09010627e43d887ad140233d4510408380d601a40338a111cce28243028a190112021c4fe8c65145a0e9c3838085141a160c0418c750d9e1eac5128a3110321e4a041c60514320e9c3838085141a176c0258a1d12b22e74041869f99e21a82041c04b143a0224041869f108e12da632c04b0f3a287262fc33b07ea0c2262dc48119592e7e2ed8d189423012c3d28a1c940b1d3c73549fd8096319450e49f5873a26c618a82e893370654648496b87fe0c22498c0d9067e0c32469c01102810e9e3028a19010a28342ed83a70e4b181450c804b143a1e5c514806b00d2019c3d28e670bb6241c3d787b114221eb45008e07144238dc4fa4723920e0e9e4b787d886ab0e4c4e4435181560c6417540ff871a266a062c3930fb5021602587a31439013e36a86b28097012c3cc804b0f363edc518804b01fe20245168605143228342ed8811144a021440a8a09018a013c4fa806900ce01ac73389b10a560d7c4b78d1d13f103fe025835118be012c3cc8351145a2894025808500d601a403380ff1cce031402789f50c0a286450689b10bb60d741af8a0913f214ac0ea86cb173d0d463ca804a81ff1e6c02540c580961c3c6704085809e27d42d4804b809e27d451487b114021ebc50880d90f5a28847018fb714620314025880f1412202c51280ff00d2019c035808506260cfc1a487c31cce27e44ac895f03aa0b045ed8bc31702088450281f31a05021602789f514521ec450087af142203640428083108e046a0f5c1c103d5013646983a680970314514804f13ea18141a88767106a1c8c062860506a21d9c41a8a29009e27d402587b10f5e28047e68a1080970d54062860506a21d9c41a8a291f6e28c40438085009a012c1e48c81086d0d56062860506a21d9c41a8a29009e27d47db8a310f621ebc5008a1101b22fda1a8ca25145a1c3c1a88fb71462031440c8a0901fe28a43d887ad0f5e28045108a111c061b744fc833517be1f0c62d89fc86a33edc5188a290d0e1eb46478a20858b16842af40ff94523edc5188687192d03165148fb71462031435d86c90e4a0b12062ca29009e27d47db8a31010e02140628a2d01fe0d541a88c81087d0d56498870f14120d544fc833518b61f0a498c6051432160c4b54355809e27d41aa89310642280402789f50f5a1ebc5108a1118d7081c06c830c9263013c4fa89310f861c3c62dc959176e181450c87d90bb625ae3d38a0c81ff28b43878fb7146201a4033806b1cce316c07f8a09073a25ac5ef89f9009e27d43e187af0aea1ec45088cab1ea92f7e1ce8f011e7503fe7db8a31009e27d407f8723868a31fa07fc087010a01340258f570881031651487a101fe27e43cf8a0d00d601a40338e670e4628943028a191f6e28c462d8583018903fe02789f501fe0d2463f40ff8f422f7c63f879f01fd30ce0ff830881ff013c4fa89b101fe0c341038c6a97bf013c4fa8085010631ec08e493186aa181450c80850aea160c6bd80b914191c8e7db893114610b166198a24809f2f7c516870f0c0a28640278a210e462d5c3d68a2912e21f642ed8ca0852f10742118297058925561f788008e472f7c3918a251f6e28c44aa881118bf1bbc619c687186525564aa8a288e47211c5ef8a2d009e))) (q (ReplayFast.packedGroup 6 0x24cc7808bcd14a6071c65cc03f04952cbe3dd8309152629b45488a9713f22a2c54485db0d7a1c647cf852b146e25bc4998f01179a294c0e38b2e971f28643e387c90f8a204440a88130f761e643cb87950f361efc39b87f7171e32ac1848a9314da2a4454b89f91516310454486bd0e323ee41528f9f14a628dc01f824899570abc0414b8f971e2b9c54d8ca181c215b25c7cb8f0ada038406b8a6d15222a2c5448c979f3e28da5c7ca8d159229d456e8ab7061603547cf8a3e94331eec3cc87970f2a1e6c400880314322b7c5468ac915ce29d45c782af0e1e020c0c4830b06960d3452d8c97147d020e0258082971f012c3cd8a1914ea1e54573879915921eec546879715be200c400830906220d2c1a6818914b62cdc51f86c1001231443ab8d5e9433200c40087bb0f321e5c3ca879b19221d5c1578b8f16162b5c5418a9b16321af4184870906960d3450c8a68971f200415787570f761e643cb879b171e357c5838ad314fe2a5c184834b069a29945248c978d823142648c04b0c9636ec0058009188200d40198310971f1d9c40186411ada200439b87bb0f321e5c3cd82ab055e357c5c78c8115222be453c8309168e37aa640cd4b0fb12e3e3cb87671abe183c3dd879912de25a4499893b111e325c6508d4b192232045058b8f154132863cb879b15222be453c83091b120d2c52f4c918f2e25bc49d8c9712e624ac4b4888f12661d9c6af860f0f76176c6408c911d2e2e3a64bc02f005a276c35e86a8971f25a43dd8b8f131a376c5474b8f92de22fc49989690f2e1e6c184831306962e3c6ed8aed14ee362452e4c918f2e1e6c5548a8714de3624184834b14a93206307838306f6047c0ad85b51b562a3c04b8310981f28943cc87970f2a2b4457089a313be287c5898c0f0e6e32046b6880315f6183c32586410bb627f457787570556357c3ec8969111e376c2da8aab023e0e0a640cc0f0f2e2c143ca8b13144a2b843cc8ad10f3629f4409881510221f1c3fb8c8115f62afc587856d0ad62a545a3839d1f3e25bc5238479117e035c06988e5136227f4645c1c71b4d303e3cb8b050f2a2c4c5128ae10f322b443cd8a7d1002201c409881510221f143e4864b15f62afc58789fd168e0e747cf896f148e22fc6f98a951362071c0ea8a63007e303a512c7970f361ef43dc8419144a29f454a8b0519162004403881510221f2455f8b0f06120c2c5a38719031225bc4fe82031a3a298a645c7bd0f722a543cc8ad10f3629f451284191902200c6458b0f0eae27f431e818915f60c2c1a68347191f291c7cf8abe99171ee420c8a250f7a2a5464088030e6e1e5c582879915a21e6c53e871919162bec31e89fd055e0c241a5834714c62afc3658fb899171c643dc8a1f13be1ef454a85db0aee1f644b78933120e151c7258e071a3202b4523821b0b520d3434886bb0fa532063cc8ad10f3629f440988150f922bec55f830906163e7c1578a4701aa27f24adc7091dfd0e5629f83948ebf16244ad475d8e263c4a303c75d00ee1d7a301c60300b2181a63fc0811d5531ee1938f3280ab007402a421b803a086a1cac585072931de03e8e7e98eb268c700495b866e256a632c3271e45309e1938dee98171d4c72a4be186863dca22ec44708b92d6e04b8ee6944b1ee43cc8ad112ca1064512851b0a3a14443aa8803161e204c3e287c715f6176c2bb8cbd1463114c2564a258f721e6c53e8797160a1e645688965083220044038813102a1f1440887c70a32143c57d8abf161e176c5a3896f120e3ac425649658f361e643cb84190f721ef41e68965152a2b445828a7d080e0fd420283ff157e2aac4fe8a2514622c3c5b488110c762bec67f8e1d12de291c45f8dc11ac6298a518c7b9083225943de8a95144a101c20289fd0f3629f41fa8abf073a0ffc5558797160a1e645688a1f1346277c1e68b4712d22144447836b14621ffc307863b0c8a2bec57785db18a528c63dc89650f3629f43cb8b050f7a2a541fa8abf07fe2aac20c8b4712de22fc6e08a63120e101c20289fd0f322b441e688130f8a1f1c57d85db1c3a34645238a2d88a600fc514c4b30a1a12da512c407080a27f43cd8a7d07ea2afc1ce83ff15561e5c582879915a20f343fc87fd0a2e1d545878b4712de25a445f88511b820db4531811f0696358c37a85c50fa6291c577857506523e024fec04b0016002400688e492cb1e6c3cc879708321ef42b089fd15262a2c53689650e6e1d643ad874f0ff21ff46208a971c6a100c0c18a891a522d1c4b78971117e250c6e08b7114a612e46b185c5146e2a3c194857b1f0125963cd87bd13fa29b43cc8a8b0f2e2a4c1e684190ac2289451483f9080605f40c58187151234a43ff8b69073a204c3e487c7152e2a4438c8e1d12ca28dc04d8116945302247944a2594221ffc3e28c269423146450849a193422822510c7991da629645508ad3143b0c9c4e64a118dbe1ac24d0c6df184d211e025800b0012003449144198f721ef43d789f90832211c3ca8b1313fa012c3ca879b15061e6456b879716160c2c1848d2f041e08345348a110eb21d3c4d08b1901aa1c243658a1998a22932508c04b1002201c3e281890d6214644d049fd880e101436f89fd141b309c50449fd80961d645bb80890d69211e02584190f5e1ef44fc87b916222c743ce87a11612) (q (ReplayFast.packedGroup 6 0x26f63cd879515061e6453985db1f912626307879b0f2a2a0c3cb8a7b0e1e27ec4c4879914e626ec0c58185116629e42ed8c6312e225a44a186ff0f6a093453a83830c8629bc6ed8a7691671e6c7db863914e922be3cd87671eaa22bc28e88b30c0e1d8c36f8073055e1ad42408a751f6e1942459cf55115e147430787370f361e5454189fb13121e64539879714f626ec3fe8fc514f2176c4d88c630eb625c44b48e671286223c323818516ea29dc1268c53070629ba457c79b115e22cc50c8813137a29d2459c79b150a3d543b38607115e168c5a18fc2915f3d543b3879b115e2a1430387b51d2229d2457c79b0f2a2a0c53c879714f61e6453985db18c625cc495896f120e131c53a88731d623dca263c5991ecd05562ed8c6312e2250c5ba8b7112d2223c4a8896f126625cc3878f5b19321a443b8877308b206ec1358523052636cc59d88af116620ec13484c70256028c74183970cb205527aac79b1eaa29f43d989b115093f163cd8a191f6e29d27aac79b1f8a3d545424fc994f2174c7db8a770c5a29d27aacf551f9220047ecc6df1f9b062c35986b10a3202227e4c7970f3629ec3ca8a830f3229cc40987c514f21ac42ed8c6312e63a4c49588729eab1e6c7e28a850ffe201c3e28f550d613f163cd8e931f871ed453a4f79837e3de40f84fbd85120dea7dbc79b1f7a1ed454288131f6d3f0610581c49f7b1e6c7de8fc10f6a2a127e0c51d0c7a1d6c7334fbd8f361ee453e4fb78f361ed4542896510013ec602586ef0a76168c7cd867d06ba0d6c0208f0f096a112c5bc4f8b8dde168c2564f739f163dcc4de87c50f8e12b27c5c811137b259440148738f361e6453987951506176c53a884d0aee151c43984711f16198c2b289bd01da16a451a4f8b8f361ed4542860f0f3626c44b287bd1006201c53687c90d5e0c224dec09b0cc615940c780ed0f7a030c51a89bd022d3dce3cd8795150629fc3cc8a730bb619543cb8a7b0e3214846f78a771aaa33647ab4f67968626c27abc5770c2219827aac79b0902259453a4f4795561eec5434f339552075452a4a218f322882795c5c50b7a05740a04f29895a113c2454f2380ae183277fcaad0e322aa2773c0ab06a93b1604b81409d57012c4018b8f0ffd3a5e5388a6d146a29bc73fc31f079e39a272ac04b0012269a71acad1191f29f46478afa9443288455a4d4b9a962b342e98aea9c1f124c24b84fc9c0713b42674e0184ba0dea6f7cdeb0b8a16f40ae84f30c1937ae28584e90a79379e1e285c50b7a057427b860c9b5716147954cf984060c22606c0ab06523f820dbc1b5036e057c6064cf582ca0f2a678c34b0706070c1094ce9831232aa664c2b10ec1325e3248a30981f012c005800d00122462512c4b3096a13c42374a199026303c6b649b18f2a28641e6896513622b9c58987bb15360fd41ff8a2d158a2ac45128b011026303a512c6490f361e54541879915ae325c6fe8a24992f1e6c3ca8a830f322b5c2ce8a259c3a29324d8ca251362192464b87ff0a3616642b54c978c921f1c518c47d0ad526c65128a19146226c455f83f907ee27f24d8c797143228945188b050f322b443cd8a7d079a0e744d8881310221fec3e287c90f8e2bec587856d1f3e1c6463d8187148e298c04489fd007e30d6151824893631e6c50c8a25146229f45168a95073a1e5c582879915a2303c57d85db1f3e3164523896f117e26c40ea8a6306be2f02607c04b0b2a18dc2b687ff0ad62e3e0c38b6a946328b43cc879b0f7629b45458a31011231041fb82b1054610045448a87171e2a4431b88130ffd2e3e3cd8a6d0f322a2c3cb8a931f3e33fc51b896f126622fc6e08a5306be2f0440887c5152e090c0e38bcc94630fe40c3864b151215b42ca859d192e2a42516c04b080e1014044800b001a00244ca89a70f9e0c32512c04b1432259457087bb151a101c2028a25001600340048948944b28644b28ae10f762a341fa8ab70f3629d43cc8ac90f2e2b7c51287550a36144438787f915c6338461a8b4712de24cc34784531ac61bd42568a3f1f3e30f2512ca1912ca1e64564879b14ea2b843dd8a8d07ea2adc1ff8aa3144a1e5c56f87ff16d2204c3e287c715c6338456e8c350bb63e7c7ad8a2d147d28961ce8a0f139e265c1e6860f0c76191456e8adb0bb6379c67f4a198f321e5c3ca8a2514322cbc56f8ac915ce2e3c31d85190a3a143c56e88010bb620443e287c714622b8a5c7ca250f2a28645978ae70f322b243cb8adf1006201c40988110f8a1f1c28d851115ba2b8c2ed8a31986a28c47ad4b2f8c92200c40387c70a3615aa50cca250f321e5c3ca879b0f7e303c3dd8a191026205440887c50f922e3c4038b2f19922c2c5738b0115ae2a0c54d8ac50c8232446f98af5040629342e48a69066607545d14cc980961efc3cd87970f32303c5128a191026205440887c50f922cbc5c788070f8e332418581890106080c6af8ce914ea29fc53c8a7b14e637cc2b486bd0bb601047ad8453096533a63cc879719c237cc6748a5714762b0455e8ab50d7a3142674c79919e233a452c4cf1968a25bc49987971b123b4c1ce8b4512de24cc45f8d891d362912674ca5f1f3e28ca670cadf156e2b8c52d839d0e320c9c4b34cc98f762a4c5368a8d15222a5c5458a891922176c35e87191f3e14ac1508a3712de) (ReplayFast.packedGroup 6 0x2b7c2298f5a87631aec3d78a5b156e1e9c40387af15920cd43df863b0c8a2b745928adb0b921f0c4ac8b9d0a8a114c6d0410d846608b465b83b1067e1ebc3df8bf7061a0c2c82a81f3041e08341e68407006a022424287590d621aec1e38aa3156e296c19a810d0f4e2b24255863b0c8a2b745928adb0b921f0c4ac87a1208e2b9a255c7bf0956368c3d0884b906a1ffa255ca5b156e0cd435886bb1b4616945718119022e0b0401c818f10960892086c7af017232dc119833f061a083c116820d006a0c2c2038089090a0f1c564809b0f7e043431d86451b422b7459287a515b6114c56f87a10b923c5c7ba8ae6821b1ebc05c8cb704660cfc186820f045a083401a830b080e022424283c71592026c5fb8ab720aa296c19a87590d6204342ba8da30b4a40ec2528ae315ba2b7c2288ba5099a256456d8b9d1b8d043665b8233067e415418681f3041e0c2c203822d041a00d40448485078e1ebc1d88aa317ee2adc05c810d016a1d6408d81b5207614bc28f83c5095d04363d78a5b066a1d6424286b10d761efc01c810d021212ac6d1903b15c62b7c16082250e12228c5e18bb712be3e9c3e18ae718c22c921e3cdbb0ae508e65e987c284671eb43d78ae1196e0cfc6f98407080a27f43248e24845b32dc1d8833f0f5a1ebc3df800f01a202c45fb830d0616101c044906115c23c7c32480991bfa15cc2cb850d0a3619ec11c822d04660be40ad87a10ffe20d41e390170f19418619f80d1061a0c2c65b8407011210145fb83b10f5e081c8308ab714b60cd419f80d1061a0c2c203808908fe02c40688099023e2fdc19f830d06161014203808920c22adc5518759040e0f3452d87a11b462b9c571838d05820db4738841a8cf704640898157036a19ec3ff5061934a19242b94cb78f561eb458a87af1c6e2ba21d8c7ad0f561ebc1d88ae91c6e2c521d8c33f07fe25ac1858df301aa0344570820f041a020c3ac905f0c8a41841d883b3028632da830cef717da050c02b825ea0bf0ffc403505d960a1ee456f474d85420b723a5c74d0e95416e1a28bf0a0b30fe440050579a2a20043aa8e54a0ab081c186505387760ee402e4bdd88362f741745051869a0d2c020504f8b1e15aa826c80d1ad90c963d687b115290c861928a3b064228da192c337064a2a2277cc6851df219f2825c385070e2fb45555049880a3fe2823cbb7178941165db8b929d5b0b047565043849a07125c0c1c703c22e0453a50418eb6200281fcae10f662ba281ec3ad0756017281dc6d5141940e625f885aa06f32543878ce69dbb0fa418446c784b60dea35fc6bf14c21b1c58246bf8d7e1b34531404b80963b72779c04b1de5000e02580029357012c4d549a78096269a4d2c04b13492676025899c8017012c005400980960022006c04b001936ee0258dba8e4f012c3934d1f8096347a300c04b0c0130fe0258c3e9317012c4c548a78096229a621c04b18850ef602583bc930f012c4c34b7780962dda020c04b00812dae0258b6a80bb012c02e5035a0662c2c3ca8b08a0671e743cb8b1ca0631d1454087a5161140be36d8751205b11fc35b502b8096020c004800d001600dc35b50298e9e308c358847f0111307e1a48c1ea04f012c2f985ef00b940965d586370b16037c07088070ad6146c72a900505560e0c0ad8142a0470d246f9502186523b8a80fc8171ad93976025800d1cb9343602586450c8e343280dc04b2036192c3248008a03b309c41e501b8096192c324800b1b76245280cc80119560c4277dc04b1df5405e146828b05f140567da8fa68a5319840a88528a027176c631501180961b7c25884ad0b520102807c56b0ae6166c0714e61809600347304b8f80960c3435a8b8f0d6540363948770a017145c804c5c5172a16f4803c15d1d894016200837b0556201a6b8c18b1ae1400e15782108bfb0b04365877909ba1a3a2fcc04b0bf217f402e48d18096002c004800d11a1001e1ad8827000d4006009825e9fff1b843594863907a20ec051812510c52e163718b849ffb037c1884ffb83c6369a7fcc75b100d3b160c08ec49fdf062c7f74ff78da21aca7f7c1830b813fae3a28a811fd61eac5424fed864a29b27f5c74515023fac7f686490f5e29d27f6cfed1ccf101c2028e669fd73fb420384051cce3fbc3ac8fea9fdf1d147f78a809fdb1d147f68a809fe7335453f4ff1835e1a0a7f7c7ad14f93fb63d88a6c9fd71d1454087b10f5a1ebc5368a7d14ea3f562448fd49fd31d543ff4fe785961e3a337c66f08793f8e025878b0f120b5c29c8601077a1faa7f0c0dd00d909de13b823d809608f40204fc986be35ea7e2c0cf00d93ede09d8d2100d93dce4a887729eab0d1c784c18903160c2a4dec203188922be0ca8db28e8b1e6c4578a7f0e8a20444de89b10e9e1b647e688009d63093437f49bd8f3622bc53f874513132da4459c74f13611d163cd8a851f861d142cc879b150a2d0c75848738402091a3a2c79b150a22bc53f8f551ee61e6c4c4874514fa3d544578a7f0db21ac44de879515061e5c53d870f116629e43ec89731256391c43949899eaa1e6c4578a7f1f8a262473387b30a323c2453e48b38f363edc4598a750c6a399a7e2cf550f3622bc53f8f738f361ecc3db8a7d14da1b647b3c20f0d653d563cd88af14fe1cdc28e89891cce1d4c758c7b314f9))))) (q (q (q (ReplayFast.packedGroup 6 0xffc1e6819717ee04343d787bf043e28fc55b89d115ba0cdc5f28a5b1d5a2b8c1da874f0ffe183c2e58ae70f3e2b2445b864515b6172443c48b7801a002400589488b970cdc5518e69192e237456d8bd50c8a1f0c35d902a876b0cdc3d78aa3079a1fe43fd8cfb15ce0e347348c9711ba236c56d8bd5176e225c3e18bc506da1aec2e3811f0a2a40aa10fc0f1080a065c10f87f90ff628242448572843f065c5fb80f1080a0f34086821f061a24d418983b50ffe2dac3ac874f078e3bd400488471cc2002c47a8ead00290ed60cb80f1043e0c341898bf7080a0ffc1e6810d0c1e1ff432486411b7640ac77a800911a2211c00588f5142a1aec64b875f123217243cf892c843f022432483ba81e3065c185833d06260c440f98bf7021a1ebc10f83b5041e020c3ac863b20be20141dd8aa3101a205c51f8ab714b62b9c571870b071a1b3c1608fa712de25d44528bd5109e089407887c2876b1eb43d78a4715c22afc5318637175641345688b130b0e407c4038b0f0e6e1b3c16087c312be1c2c7b9421f832e0c2c19e8313062207cc5fb810d05c61eb43d7821f0c1e172c5238ae1157e298c57d86490c82020c6558aef05220a9c0cd85890f5a1ec43d78801116e2c4c07b83b506f522de0cd858913be268c4058f37161e2aac75686cf05820f4c3e1875f12be25844b185cf178624ac42782210cce32346d945cb8c1e07cc3df820f010613fc3ac86490c8a28fc4cb8a0f139e2adc52d89d115ba2b6c0cd8801116e1f544058ae31d5a1b3c16087c30ebe257c4b185cf0b962f0c427822108463234026883d07a60f4459d48b795ba2adc57385cd10f309c43af421f832e0c2c19e831306222fdc086821f041e3bac04143bb841e26942b942718d76283210fc7ad0f7e291c55f8afb045a09c207bc5cd0b12066c50f89df15560e3464b8b9307a60f444b7897312ea21fc5ea892b109e1f0c33184230c26087c43480f701f221e404680cc84e3200c40388350eaa32aa116c5890336298c4ef89a31fca201c5878737055e3ab436782c104261f0c0e1895f12c63cdc4a8884f15561dcc781842307a60f44138838b1b65065e08687ad0f7e08b406f8f17148e065c57d85891c560eec45b8abf03364184307864115de0ed41be811f20c6173480b50638cc63a3c2da43b5870a0ed472d8b12a0c3200c82f85fd208d22de19d8b4907520c246a1837b1ab210dc15387c184f6097a1ddc7ad1e2e2aac715819715f6287c4ef89a3021a291c11680df07760c4c3e0833706720c2455f8a630f423dd40ff8b13134e00cc27f864909063964587870b100e1cdc28b9065201225c44b48aef12a2250c2e687730dfe376c14982510c2e22da72cc8190bfa20121ddce2b032e3c5c11680df021a1eb472c8abf06760c2483088190bfa20143248e55054210e421f83bb0365418678b87ad021a065c7158e59157e0cec3d08b130612291c57d8589045a2c3c8308959176e41943209062a0cb201c655851b0a2e4024831cd6515dd41863e187a50d8539663d68f171c560434523819715f608b406f87bf082a418c72c8aef0c82418272cc7ad1e2e065c57d810d148e16240cd822d01be38ac83187a1082a1eb45558afb0f7e2c4c41a838d1726173440189730c1e3962831c19b0f5a16242fe8d4515de2aac40388010c1e202c589838d1cb72e4c2e68e5aa0c31e84822c83510053ab62c486cf04723ab2715c7ad1e2e065c57d810d148e08b406f83cd07fe10141fa8aab134e2afc3248337208a41845b18b13071a39a464b88db15de2edc44b8bc506da171c71550618f7e411e3d08834a08b1eb455f8337134e19245558eab0ffe145c8048aef192e405e3d08b12992f0e34734904511b5065e11680df0c6e065c40b87ff0bfb1d5c3aa89a6832f08b42c9822d192e1eb478b8b0f045a18dc32a810d148e3954202904d1eea2c4c53185fd157e065c3d28b0498ff39542028cab100d17f619d881b061232ac40241978e320ce436787ad13460b0480b896f12e225d44998951109e17f466b8d2d032e141463f50178fb63e9c1c2900515550b7e124824705060b7a7bac33d19f13c5e11684ab1c8a08b406f8307041e3bb44d34ecd976e3552116c7ad0f5e2b84255822d0d7608ce359820f141908b611987af0f5a2b84255822d080a0c1c72a85190d7108b608687af147e3b3455b83370466039404987ad15c212ac3d08ae71eea2b7478b88010f4a19c440b866d15be2b8c7ad871908a61f642af822c9e2f18c456d85d31e2d3dd6307875f0bb63c5e3d38ac89d9b08cc307810d01ca024c3d787ad15c228fc3df83f518e20cec3d08a5b17a62b9c19c8e550c7619144e88add15b617343e1895912c22edc49587dd0cc60e140c782f9086e3f2c14182dc87633b343e1423384661ebc3d683b115c133de37186b6876312ac35c8307100d08ce3d787ad15c211fc8248e54845b2b244b7858719ed043619f8cb7045a08cc08680d509562f4c4d383b100e208347c843b1821a0354116833f196e08cc5e989a7090a0ec2630c54717e633525e9c20f080a0c221d8c233196e043406a84ab0d72081c1d844ab8eb21d6c72a43b18466043465b86b9060e201c65b8233021a035406c86b10d720c1c107822d134e0ec43d787a70c8a2b6c31d8add0f422b9c35d8ac90b923f2c3d28da115c6) (ReplayFast.packedGroup 6 0x4363848c50817b1eb43d587af017a2ba458a84810f5602f43d78ae9066e08b430787ad162a04345278991029e077447d80df1ffa15bc5d9820f135615d45638b0303362e2456c875f00120614321809915ee026c2e489050a8d1d7e307863f0a3a2bdc73585c91b521d7a0eec22d133a06243d587ad017a2c543d78ae91322053c53581dd0c6a003410783090d721ad419d873703721b545638b1b161a1c24696894f129a24cc50ac93f19263cd422984b908a1077611687af0f5602f4574899d0ace06243d68b15021a293c4c8814f14d60ce40208b030b122754006820f0d6a1b543d081dc93ab16243d587ad162a1ebc574850f0c7e14746d089e915ee391c735845315b22c6c58685c918223efa4cec7ab0f5a02f458a87af15d20cdc4c8814f045a183c0868a4f062215bc5d9820f0aea2b1c4d58b0303362674358851d001a190c57b8b8915b217243af86631b52249c232889908a212e42d9499d949e2c0c30786bb0d5a1d7c5c484a515b236842e48a090c862bda4c8c7ab021a02f43d78ae9045a062c4c88089060e1eb458a820f133a2bdc1038337123e15bc35887ab149e1ebc57486351606162453583390c1e1eb458a86bb0f8625645ce88991712129456c8da10b9223ec2a38b390b6926463d580bd045a0cdc48f87ad0d722c5248fc18b0a3a0ac42e5c009001a23ea19bc22d0f561eb405e8b150f5e2ba4106833717ca053c2b483b90d710cde3d580bd14d61eac05e87af15d21eb458a8337041a08b42408cad0d721b5436d87370a3a2c3458d83b91a420c240c48e550676369c56381c70e123bf434843b98a3a062c158800a866f1aec62d422d8f561eb405e8b150f5e2ba4240822d0f561eb405e8b150f5e2ba40868a4f1646172c5638337123e23ec2b9856b030e0c1c1dc85750d721ad458d82b10d761b5472a87c3161a145c4ac845117ae3a8a48fc7ab021a02f42e58ac7045a1eb458a87af15d232b44c88be50ae21eac52783cd0f5a2c543d78ae9123e1b6c58d491f94d60cdc756891e93231eac3d680bd162a083435c8737195a1aec2e58ac7045a1ebc574818707722c6c36a8b0d142a1c244a68d2d170a29aa2e5c7af0f5602f4574822d0f5a2c5419d89910daa172a4c8cfd3171d172e05e87ab161a1ebc57487ad162a08b41f985cb16362644367810d149e0ce438f8b2319e62b642c387c312b2285403885730ad60c1c4ea84a50a2e1142591c0df0ae5285649f8bd7041a1ae439b870916ea1a441268866932302f43d587af15d21eb458a894994d624d61038b84923f164c581471f87e6022419d83f10d7f395418645e5801623d22e5c57307730c1c0dc86b8845b1eac3d680bd162a1ebc574814f14d612043d2856b1b521e9c3d08ad9164215d405e87ab161a043452783390f5e2ba43e18959176e164c8098b0283bb2c840a78da9161a29ac18486b906761cdc0dc8ac71636357c4c887c283731d443a98e5481ef038443740f18f221e2414382da817b1eb40788407017a03843258bf7062203dc7ee8abe81ef03c420380bd01c20c2c19e8313062207cc5fb864b00e6043417187ad0f7e03dc11683b91006201c41a873707622eac52389a3143e298c1098b0f15a21b3c16081b90b0e1f0c4ac895f176e25445e18c671d321dcc110871f0e320774269c89b10b90ee6203864b1fba2c4a116c40701c20c2c19e83130622192c82688070762291c1168afa8763192c0708fda81ef03c420380bd0c960384185833d0f5a03dc1d88a6281ef03c420380bd01c2192c80f80f70aea15b207bc0f1080e02f432587ad077203dc1d88afa877303c420380bd0c960384185833d062201cc82f874f04260bd46ac40f781e2101c05e864b0f5a03dc1d88aaa81ef03c420380bd0c9604343d680f70762291a07bc7ad01e2101c05e80e106160c4c19e864b1fca134c07b83b889a735143a78b13071a1e9458286bf16450ee6203864b07622bba07bc0f1080e02f43258fe501c20c2c18987ad07721eb43d887af076203da1dccb1307631d3c40340bd8f5e02f43d08ae6843f1d3c03c4197815236ca05ec0f1080e1ebc3d68ae1029e04340cb8ab717660cec0c480db02f60c2405e83850772087c136c74f1032201210fc7af147e296c19c87bf15c61d34367843f103627441d840bd887610dc40c874d00ae0a0c17c87a70179065e3d780f1080e1eb4570814f14b6043451f87bf043e065c30781850c7a191c4e88add15b6066c2e68663124e2edc5e287dd1e8a2a8a10fc7af0f5a2b8439b874f15c61b3c38582c11a621dcc1c2838d129a2a8c49f8eb106f5065e0788407100d053e19e8d2e81e304343d687af032e2fdc07883cd07fe101410f85cb147e265c5708a0f139e2adc55188b717ca0cdc27f87590c76010452d8f7b15ce0e340a789350836236c5db8897178a3e9c136836d09ca052c421891f08fe1d6426986bb0d61134e31d87590caa1f0c2ba85871592179429789e913da16b4269851e926b1d6415a82c115c6205c2998c84829f0e344ac8963176e225c4278bc51f4e09b41b5841b083a053c27282930322216a2e5c21f01e210140cb86370b9621e460288f5890e1224004803690f3083400587591b01172e31b87ad13fa11f460243b582c206c210fc0f1080a065c3d687af043e2b844fe864908fa15ca10fc0f1080a)) (q (ReplayFast.packedGroup 6 0x78c1888407116e1d647c841e383ba03340f189350f5e2b243cf8ae7040e25245718605079a0ffc1fa830315462adc5c783870dae2b7c5a3896f12d222fc4288b8120860daa302c1dd019a078c49a87af15921e7c573820712922b8c6388ab70c0a32b459886b90d762b7c39b88668c0b003c0ee80cd03c624d410c8d2f0c0a27c43d78c71156e2b243cf820712922b8c3df86e317de1cdc44188351d55220e00787af03ba1e8c56f86c910ce2b9c4068b3690cf1c241ce8b47206e25bc12688671d7d0cae0078073080a2f4c690860501c9078e05e87af126a29d2066c0bd0f5a1ebc0668a75126a29f2066c1dd0f5e033419581e3126a31cc55b41e3819a0cc419581dd0f5a1ebc5708abf148e0fd481140cd83ba1eb43d789d515c2033406180d901c2037c523858711061b0c58981e315f63e7c55f83f51cb22ce458741e38f5a07744ea87af15c2033406c8a470b0e030c07088830d862c4c05580df000a2afc1ce82eb1392230c5ed8707109a25642a385491e621f0c2e384530d122bbc35d8b050b7a1a842c981e30ad6113c0194b398156161c2ed8c60910702ac31b86490c822bec4fe8aef040617242a38ba3121a071c4418c0d01ea2afc01c834304830b3412046c38f5a1ebc57080d9148e02ac2c380e1018607746758abf0d862aac1c382eb118621344408547181a03cc2e38afb031e41347bd880d080a1a042888e548d871eb40ee8ceb157e161c3d78ae107fe41347f28afb181a22044b087c30f3a1b0a474cb230c9623a243ac00d09060f1a066c7af0f5a275457081dd1672033447281ff175e0de4188830d157e0ffc20283491556002c52383870c9211f42c380ab05d615c45ca88c30b262bbc4268dc715f503363d787ad13aa2b840ee8bd1180a192c2b6859315f6101c3d787ad13aa2b840b4808b04321ec481189e1148e0d0c2c38abf033603342e385c91dbe2bba066c0ab1c0e243444180f31f06033443a8852980b002423e88e897a310141018ffc96731ebc3d68ae103ba11e42b78573078e2e542cd85930c1e2f845778a4715f62afc2e48daa93ab07743d782070dc624d44ce8b390eb622dc203831103ba1ebc49a82070dc6267459c875b116e101c3a78ae30186062406a8a3f01561ad46228ab713d22b9c75587af101a2b744ea8ba58f3a2b7a59cc2070dc61aca4f4c70b1ea127562c38c0d1f3e2204573896110162e9457149a7880e036c188499d8eb240b24bec40701aa0c3a4a4c74f1e99247e2438036920b038425548e99646192400445e586f20c447fe84ab120a00ca1bcc4071d15077605e87ab150a1eb458a87af15d20774563832b06f223a406c80e101be293c2f2820f040e08344d28083008223ec2b5863513aa2c0a2f2c8e90f561eb458a87af15d203641bc81dd017a1efc2408b850ad61ae41b285e5061123a61bc87ab0f5a2c543d78bd115d11d7e1ce841c86f31eac3d68b150f5e2ba4240837889d3122468f83fb07fa28221bcc0bd0f562a140ee8ac70f5a2c543d78ae906f2030c06c8567149e25242ba87ab0f5a2c543d78ae919e6164c56c8b031f3e3034590887d17b631344ce43798aea02f43d58a8503ba2b1c19587ad162a1ebc574857306f22c342cd8b89149e2b642748a6b1b5225f2274c6e309d117961dc891e89d3081c65686b7123e0c421bcc7af0f562ba43d68b151c6e1eac3d68b1516621ebc5748573017a07743df83650daa2f9c35a851d1e1232aa139c6d70d69077613987ab0f5a2c5436d81dc84e702f43d58a850f5a2c54274820714d60cbc106820f03ba30143d78ae9182e1ac40418d1701c20fcc52780410ade15cc18589ab030a190c5818af706f2026447d85e51b5209cc5c48ad88bcb119422884b10a6e13421bcc575150a15547b58ad900ae05942e4837917462acc0ea8f81167113a60ee8c050f561eb458a87af15d213a42f2875f0b961d4c35c475f8f561eb48178b148bcb1ae43a88753001513a607083f306210bb624483f307e217920eec7ab0f5a2c543d78ae90ebe077406f8b8883bb1eac3d78ae90f5a2c543af8b89180a1eac3d78ae90f5a2c543af88e901c20bb447d84e9041e081c041804103b913a64748b85008233cc2c6846303ba27a42288deb09d218b426842ed8f561eb458a87af15d2038460280bd0ebe23a4527820d195a2e143d587ad162a1ae439b87af15d20bb46d389a7135f147467942ed8f5629ac35d8a8506622c6c51787ad162a26bc0e386d5161a07c4761870904ce24bc49c8b5717ae24f4462895f129a3cd41768fbf0ee2140405384d91d7930163d587af15d21eb42408b1493231c643ec48e981b230941a289908ebf1eac58d8ad9180a1eac3d68b150f5e2ba43af80d9149e252436782728ebf1eac3d68b150ebe29ac3678273196e293a139c0bd0f562a141978a2f0f5a2c544d787af15d202ac2c387c312b22e745ed85470a923a6c6268cc509c6054c139885d11d22c3424086d508be32b422188fa980b1eac05e8a850f5a2c543d78ae90116037c3af8a6b065e1b3c71b8a4f008202ac2c387c312b22e745ed8549180a31342298b03161a12042c986d5096530164f78a2f0a8e152417682eb0bb6054c10d8b39964226763ce8b0c9323121c60988fa920b121c35c475f8686415219bc3e906f908b65c78c7083bb33cc2c6850f13d1) (q (ReplayFast.packedGroup 6 0x3c0c26f865d08460e6c3cf883d0f3a2b4442a8b0503aa3134034421d83c607743d6821d16260a6c58782bd9fca1014438429b85361eb40f181dd043a2c4c6758abf057a2bec3d78ae1097602f453e80cd14c60cbc36782c10f86258c42782e685371eb40f181dd043a2c4c6758abf0f5e2b8414d8aef017a29f40668a63065e0e1482583871556417c802813d13fa146c28b85730b7a1b0c2f88ad0843b1eb40ee81e3057a2bec3d78ae1097602f453e80cd14c60cbc10e8abf185a206458786cf18f21f0a10ec7ad03c60af410e8afa857b07743d6829b15de078c05e8a7d019a298c3d78ae117b200145238abf057a2c4c1ce8c5912de22fc4d68e9b12f90af682685eb1ef63fbc20285bd0a2e27f214dc7ad05362bec0f180bd14fa0334531832f0f5e2b840ee8659162641344068ceb079a0ffc20284bd157e2aac4388a47070e2c3c6fb88dd0f3e0af232cc7ad05362bec3d78ae1017a29f40ee865912b22edc62c8005157d19663d6829b15f6078c05e8a7d019a298c19787af15c2077432c8b0f0d9e1f0c2ba870d148e036425e881b157e0e7462c82c112de25d445288bf109e0bac20d842301360f340c78311022a07cc01c82248e1b29f4531832f0f8615d43df80eb0b0e2b445d5856b08fa03844fe8c7f080a0c2400283648cb3078c05e87ad14fa033453187af15c2077440b8005157e0e7462c896f117e26b458284bd148e3a6c14b44bd81b2165c2b88d6d0ffe101c5b542bd917e3a6c568429b83c602f43d68a7d019a298c19787af15c2077425d82bd0c2e0a6c25e8abf07ea19644ac87c30d9e258458746598f5a07740f182bd0c2e0a6c25e8abf176e30b440c8cd5161d12f63d681e3043b1ebc57084bb017a29f40668a63065e0e7462c896f12ea22fc5ea884f05d21f0c10e82e792fe3894523429b8f5a07740f187af15c212ec05e8a7d019a298c19789df13462c4c6758abf05360a442028fe5100e2c3c39b86cf05821f0c4ac895f12c62f6c4a8884f184e3c0c6d986590736108a14dc7ad03c607745898ceb157e1ebc57084bb017a29f40668a63065e21c458786cf0f86258c427829b100e417c1e68de515550a6e19787ad161e1b3c3e1895917b6309c4b1884f12be2f0c4a88b9d0582277c4d187af15c21cdc7818659084610841cd8db305360884173854715a22ce43b042bd8f5a1ebc57081e3097602f453e80cd14c60cbc0ee82bd097a291c38687c30d9e2c3c4388b131822249c331819b157e0fd44b0c819100521c67f28b63080e27f2386c95912c230444958b130cc633ac0cd8abe897b1eb43d78ae103c6389225dc5750b1239d215ec1e3017a1eb453e80cd14c60cbc3d78ae103ba101415e891b11322f544938c13148e37fc56885830f861b3c5878757100d0af62028291143e277c4d185b50b66047c25d8aab1d0604a44038757161e130c62984bf18ea0e3c0e88df1057a1c3445f887089771014637905e83c702f43d68a7d019a298c19787af15c2077430786370c9619243208afb13fa2bbc148840503c62c4c2e68c1111b6249c4ac8c13148e03646fa8abf073a31644b78969117e223c61382eb05d216d42d9808f0292072408f84bb155630141c144bb943e277c4d18e19097a130425d8e52897b287c4ef89a310d231d425e883e9827162433186610f86066c29086bb0d9e2afc587875710320b443c84c11976e22643ee8cdf0b6a0e14555811f17d9078e0ee87ad0f5e2b84324864b13fa101431b8afb017a29f40668a63065e01e458786cf03c6203c4008cab1702291c2c487c312b22f5c761879d16092e0606c8345061d078e3d681dd0f5e2b843208aef0c6e2bec0f187ad017a29f40ee87af15c2192432589fd080a2afc0668a6300f22c3c31b8afb0d9e0a443208aef0c1e2e043b74c05854e0c425e8c6cf065e1f0c4ac896117b622644958c270b6a198c330814702d636ca5c0c32f0f5a160c5c087c280f31d5c03c4b8192b225845ce8bdb113224ac2a28c271c2a16d42d986630cc2136c0b5850118e925f658282978f462b420f1c5c90edd03360ee80bd0f5a1ebc10c80cd03c629f457089a3143e2b444be860f0c6e192c324864115f627f457784050406408c6348a47157e0a5c3cf8b12852f0e742e682970fb925f64be87af0f5a03340f18ad115c202f453e81dd1bfe291c1988b810b1a2ce42b680e101be27f463f88e518d22afc3cf8b13100e0e743d68757161e30244b788bf19160ba25c0c7ad03c61ebc57080cd15a20774202840713fa2ce62c68a3092fb1eb406681e315a21ebc57081dd167225f42028dbb1cdd25f63d681e303ba1ebc570897d157e2e046dd8baf840631a25c0c7ad03c61ebc57080cd15a22ce4737497d92fa1eb406681e30edf1e7c568429783361624198896f12e625d445f8bd51256213c17582e90f8639e43338c8d0846029c430876f11720a5a4bec41503c61eb40ee87af15c20334568897d148e2ce400880bd14fa1efc589839d1702183c31b864115f62bbc2c4819b1cb52e062b98807100615ac070858b0bfa20d259cc7ad03c61ebc23c8ae0966f080c18849d5880a101c006497d81b237fc1a48dbb1293080c1874883869225f2433c6e31339181631d8f7a86571b8c12141e383ba081c0f186e30d6a2fbc5bb89a708f601b20f1c7af03ba24d410382190656) (ReplayFast.packedGroup 6 0x2f542e68f5b137e27fc4c6858308b611647b887c301360c4c17c838507522a1c294836c81df1ec403480bd152e294c3d58a9d1a4a0c943ad85051a8a2a3c14889bf131a19642f2880d100e2a443078279150e1e7c54585830b922f445368f37054e03ba13cc7ab0f6201a454e83250eb6349405e8a9714a61b3c19a86590bca203454885fd0cba1414403860f152635145478291137e263413c87c30b061e7c5454279858225644af89631132254413c884f1d06335c45784208cbb2a4c3848a968bcb179432cc7b100d214143d58a9d20820c922fec7b100d234943d58a9d064a1d6c73545e58f6201a405e84150a0a1eac54e83250eb634943df88350afb18dc40345418dae1aca294c1271bbd14163d880690f562a7415683250eb63914692429b890233da11cc96f2025078e35d8be6819b192c06641dd99e62e2432586491ca903be03483250d7201a46928481064903363248082817b01a43d883251a4a1eac7b78a9c80d718dc67d40698f5e02f40ee80cd00d2078c53a8997141e296c197806b0ece1d3c077860f1f5e2adc14d88011016205c5738add073a08e456f86d10d661ac41078519116e191c56d85cd18b225bc4b48973117e223c4958c2705d616cc282866109b2140429445058f7e1e8c59242398f5e02f40f18a7503ba01ac034874f1f5e2adc0668a5b01de0a6c400880b04722b9a14dc74f080a101c45b85191b4509c640c880084731b3411c40ef8f5e078c0ee806900d61d3c4038405080e1ffc40c8ab719f62b9c0668a5b017a29d413880ef15be08e63878bde81df01a40ee806b0e9e201c2028407207501ae3d781dd00d2078c0668a5b017a29d41978ae3047201ac403905f079a10141fa840715462adc1c382c117ba075481d8ade80d7078c3d78ae300d603bc3848ade82db03441b240ef80d61ebc0f18ae30f3a1c2c573406b83c61ebc05e8a75019a296c57186cf065e03bc573806b0f8625645eb8cd1174903be282896f0f5e078c0778add03ba02f453a816d053501ae0f180ef164e01ac2be450581de1ebc06681e314b62b8c36780bd14ea0cbc3df893317aa1f0c59287a319a22b7a14dc0c50fb63554551838515b635c432288b682db1f5407782390f5e03340f18a5b15c61b3c0ee8069017a29d419787bf00ee01cc10784050c9a200441a816d0f8625645db80c50fb62a8c1c2896b17da0c441a2813f01c905b62be834517a503be11c87af019a078c52d8ae30d9e077405e8a75065e273c5078655056e0a6c31d88b705221014400880d10362b9c55b839d05821c2c5a28fb9139225bc4b8897517aa254442787c319ae106c2118505029a03bc0b68e7c85371ffc403905f1ef6206c1e68aa315ce0a6c55b42b7880e18f440342398f5e03340f18a5b15c61b3c05e8a7500d2077439b87590eb622dc203823910060adc406881b15ce31b455b42b783c61ebc571823903ba01a43ad8759116e05a439b80cd14b61b3c05e8a75065e273c507899715ba15046758ae70e160adc3e18d170af90ade4ac895f176e25446b58721056d15060ee87af03c601a43ad8759116e101c571823910061cdc0668a5b017a29d43df8ab7106a2e9425dcec30e123bf211cc1dd0f5e078c034875b0eb222dc20381690e6e033452d80bd14ea273c50789970c1e191c31e8189030a2b6c56e8d2109762b9c13f8aa304722e9213fc185070635c413f825e8977273c50789970e1617346aa897112d2250c6ed86ff1c622a8a11cc6cf1d861c24497893917ae223c462894d1d06382415b41e380d203340ee80bd0f62078c32482390ff61fdc6488297841e0c442f285691b4908e60f186490c9608e44008405141108e60f186490eb61ff464841e3852e08e43ff874f03c50a5e0078b23052e101420388f4852f2c8c40386af1ff908e611c8807120a348448f85728473101420387f910f223d4504807110ea087618386b883c72fac61688030ffe27546e183cd07fe10142038e67120a2dac46888790012211c2b888d9002a37dc2ba86cf047101a63d68297161e01a4589821d03c61ebc57080cd03ba02f43df84bb203e201c4018afb0eae1d5440c85db13fa2b440708dff09bf0d9418544bb83c608742e387ad03ba1ebc570806916260a5c58784df15de170408f80bd14fa12ec3eb85bd019a298c19783cd07fe10141fa840715562afc4fe836d0a26233444b856b117e2f5446d857505d237e43e144df8b9a174c57d8ad1102e407c5d587ff080e037c2fe44bb8b7a170425c811f0976201c401873710321bf455f894312e22d1225dc3cd07fe2aac173c393018a0af6764836c852f1eb40348b13043a171c0f180bd14fa0334531832f0f5e2b840ee86cf057a0a5c55f800515f612ec2e687c315de25642de8d45176e24fc25c873718121f5c37e42978f5a02f453e806916260e7414b896f18110a5e05e87ad14fa01a4589839d019a298c367821d065e22fc5ea82eb135a1f0c5828541052d0af61e683ff07ea2aac55f829b8726379474f88da80d308740f180bd0f5a29f40668a63065e07746758abf057a2c3c3678069079a0ffc55583871bca237445f8bd505d61f0c2a0876e80d31eb40f181dd19d62afc0668a63057a2c3c16086cf043a02f453e832f143e268c3d78ae1209a201c57d873709761f0c4ac895f12c62f6c4a8884f184e)))) (q (q (ReplayFast.packedGroup 6 0x21e63d98b1090eb19144388513094a15ac439c3ff0cb1211e10a86ef042a1b9410a83c50db6211a438c6450b79211e2de863f0c8a20ce3eb823580722c7a10ac2350f3208523d5cb130f762a6a215c7ab15bd08ee58d8ae30c322bf210ac2350dd208d411d801308a611bc1e2805900b613c425284a709221b7c37a821508551f5e3d98d22842b18bc31f85c306ee08543cd81f0842b01dc10a46c396062b642bb8ae8842b071410a83e9060e0c0478a879502361b2436187c28e1b1c3457442358d3608d22fec5fd162d1f0e59087218f662c4a361c5e50d851c365818b9f15b117f656a8f6915fd17963dc8d228abb1ecc587442b8c0e147a11ac23b0a2a08d42dd850b094a157433e867f085617922aec23b0e4214541bb8373046a144c2dd84c9026e0174252856b0a2e1e7c35d870d0dee15740ef828f056a0b4c2fe47b195ca186457f42358e4214541b9813706ee08ec2de863f0a321474234805d0e1a1bdc0ef828f046a0712390c23b078a124439047ab8c322be2390c5bd0b8618fc317851d06ee0dcc38687210fd620cc1f486588e431bdc39081e10f511dbe2ed8af88e4307140ff8d2a8e1b1c340df86b88e1b07141068d2a8b97353c56c423b802619142e5823b0dd2004c32285cb04761e6432286cf878a16f2364c6c90d9e28f42bf8acc8d9f15dc2bd8a428d932b745648585147d1b0e56e8ac91ed22b8a32fc9c1151a1ee454a45cb8b7a13242e5423b8d3608ea32ec7ad162508ee11d83730a2908ee11d86450b7a145c3ff465b80722c7232cc03915321ef4572455d8f4e379a11dc64507de0ffc03a800f106a16f426485130a160f1428a859f0ad61e9c2ae84a706ee04dc33f80e900ba06c408c8361047e08ec14745fd80722a045888b09162e2c74561839d0e7234da2f2c4c90026172c3e2882e8b971e7c2bec69b08dd14160c3818107050f960c0809701d10f1e02c805b0791088e0ea832704450c9600585ca864320ac76b427989e213dc3424225859a0fc421f416f85b21b7412440698a2a39ea01cc0690f6200e206ec1e110e502f629d8c28809b14ec3404039809a1eac1928d25153a02f401c8cf3151502f6324864b188100e66928325090234942b58d250b3615cc69280bd152e1eac54e83250072384c54d80dd15261c643648575137e27fc4c68b5b02de1f644b7859317aa2a443e18daf0dc61ac439b84ab02d205520b7c5c70ba6170454740dd8aea02f454b8d250f562a7419280391c262a6c026816f044a2d6c13c80dd06420da45298daf0d9e1f0c4ac8bb7127e39ac39b870b19aa1bf42e385d3097216fc5474369840209ca190c04d064a1eac54e8d251c262a6c112827907f202f454b803304221cdc3858ee91522176c2328cd508a225c425c829b92861bf213cc0e30956003c108c6b10d721b5c10842258b3634920b7c5731a4900e669280391522164c2b58d24807301a4692832500721b8c5f380691a4a0c943d88481009a1eac54e87591882192c06e873700722a2405e8a97170a080448e83c701ae28dc190816f15263efc4ac8bd7142905be3d587b100d22a7402683251a4a12041e380c3017a2a5c0b781dd1516160c23287a508a229b425c8c0d0dfa24f443d416f8e121c2c0b78a9281bb03742b940398f6201a41928d250f562a7402681dd1516160c05e8a971512294c367833505821f0c4af895104f22a4c38487b100d202f454b8a530d9e2a241928d250f562a7402681dd1516160c19a87c312be2f0c160848112a209e4549829b03e6089401c80cd12b22f5c66b87730d1e148439b8453100e12bc1e6859b1d5a28da14dc7b100d202f454b86cf0b060cd43e1895f12a20b0419287090ee61cdc35c42799cd61cdc3b9870b02df1e7454d40ef83ca0be2026c7b100d21eac54e8d25064a1d6c0268205053501363d587b100d22a7419280bd152e34940268a891c262a6c38580690f621eac54e8d25064a1d6c2828d45151e09e4548804d1512384c54d80bd152e03bc52986cf052226fc4ff8d5512e225a44a8888f02de05d4281815282df01a43d887ab153a3494192875b0a0a35145478279152201345448e13153617340778291137e27fc2d985b5098605bc0a9c06511ae0f92026c7b100d214143d58a9d064a1d6c40080bd082a09e43df88350f561ec40348a9d064a1d6c692804d1cd62a4a026c7ab0f6201a454e83250eb61414403860f0faa02f454b8a5305820cd413c8a9101de1b3c6928d45151e0a444df89ff131a1c242be88dd123624a44a78cd70a4a0da43e1895917ae1a4476181d30bca06541e984230cc6054c02645e58a4636cc0328e8307cd0da63d88069017a2a5c13c8a910a46294c160833501de1eac54e8d25064a1d6c2828d45151e0a444df89ff0cb6197c2da842302de0da446a43e791ae0f9a2bec7b100d202f454b86cf12662f5476187c314da160c2f242798f6201a428287ab153a0c943ad857d1a4903be28287ab0f6201a454e83250eb634940778a8904f218dc40d880484f31ec40348d250f562a7419280ef15121d6c2828d45151e2a4473587b100d234943d58a9d064a384c54d80bd152e294c3678a930e3235544b789330d2233440e981cb14da09e42f2c7a7151509e603487b1152602f454b8d250f562a741928e1315361c646aa896f12661a440e3896910a2) (q (ReplayFast.packedGroup 6 0x18fc63fc00b18fd37963208dc316d61ffa6efcae71b8f1ef454d487382be129424888731b8719042b54daf830e39526d4c3ff0cbd348e68f8d2319bd35ae5578cdf15011ff62f6805c8bfb35ac2fe87d882bf057c3fe8da18f2e1b5443c8d818c8223526b5ccdf1fe5353e15887fe82bf1ff425284910daa057a2bcc5870af228fa0afc79702bd349640d8ff098db299c58b8a8118da2b0a691cec906d5347e1c9838d14e1343e5548bc5157933de01c8958996f15ac5ea4c9380723432648c4050cb11ff63fe85570429319e4c68c9298231b6c46a49d580ea060c68485c492b32c2458e8f5b162d1ff610a83c509222de40088c9112b217143ca87fd031630444afcc050019235e16b88d692b308545bc8491078a114c4ea8cb703162564633800c92b31aec60886ef0dea1b7c4ac89290f660fc4531895f1609304615682b1182132de10a83c509222de425289d50ad631842b58bd513ab004464885c50ffb062c3fe86410c8a02244ea86b90cbd324e5eb8bb70fb22f42648c15d0306050262dc46b00b930a61f4890488172d6420585bc97072abc58e8b1717562a024ccc5730ad616745ad458f95662c84542858f0189241601c8b27163d21c63b18a088f0b2abc58b8a810e160b9a33dc36d155d17f63858aac8b1f1c2c58d4413870e0db21e0c0390bf9045608a830302390ee63d98abe860301dc20442158d3608541dc830100d204fc20585bd07820fac1f483ef1a5618fc19287b718810f061e08301042a01a409f840b0b7a0ee4209858f0f0a10422c7c5bd080221c43208b2d1881104e1fd83ff082618bc31683250f6a22da209c7990826118c4cc44138c7e30a2205cd09089a01c2180c3c10f3e0f041dc82150602102c482858f082619ec5c1862d1a552e0e1dc858f082601dc32883b90b1e104c1568ee51c8a24a22c7cb830772163c62d4c8b9e6629ba2c7c3f10b1e31fa5c1c3f10772322c5c185e4991733cc36f8bd4990b18b45ea458f87e218fc2c78c6e98ff18fc63cc00d001226525c1c4a50ada120e2b58e5501be120c01b440b86020f041dc8215081e102c33d8b830c5a316e3cc8bd4984b1ae42f24b8380ee194424884631706037c03749058dde0c04469478588c601ba1dcc075077119ee03b8d090b79145604b80e486030f0410a83cd08a61aec034811f03060c0432286410a2a003400488d1181e238c387868f125e21443d38c031fd51456202851486030f0403482150b7a34242758517089a142c03b851300e2099425284a7012e04d42b5805d0f4e1e643ff87850cb2060c04a83f5109619fc0d8867b06020d2435c86f68f0b1e14379881903da0f0c14746cf83da0a3a1e0c905078208546128c790d9e316a419c6e11f251b3e6128c790d9e0f144198c7f001a18fc6304c7f878a1b7c37a85c3027e1f340198f1e91f73d2c47d4c79984a0f1441985bd180a31be0048c2980723972612c3c5106612441ff8871188239545ca8b2d8f7a22da482c3c105620ab420083fb12092cae5958a99062a2b0a595cb2b16590f061e083c51066309461489c50b7a319e31f8c0518c31b7c2f24c29878a170a612c3c510e2170c4e2c00d001227142374c1380722452602c63f17a9235e410878e8783235c3ca83c50b86235c2de83c1055a0ac46094bd58072309458f48d38db621e21e0c07307ee1fec3f587a10782056c469846e91af0f142de8bd5180a30a446b4c5b8dbe24a2614c3f1055a0ac4482c4911851025604a890498531ae449448d7878a170c2de8c05094a047c15682b109221aec60986df0dea2564423840b00e601dc1e686510f3615bc3a280d90e421ecc46b4c258f6a2b92609c49118231ae443c4c05880a190432c86df0cbd2f7659285fd8bfa2c725eac2a3056212843c787fb0db61bbc43c4bd196163ae458c4bc39abe1f6a50fcabd073a29ea130c9331b1d085610a83b904c2002a46bcaab11ae39c460143b98316060c50f426187721e641304ba585822af24acc95907e224a2130cba504c221e25d5c70b01892e9615884911b4926366af898d16152c9e01c87b71531098610a8261077234242de8a158c8214563cc86588773085428a83b90d3a2854005813d0316287e68485be942b0ab44e0c25d0389268e200840300150ee628a8215078a12442de818b0772002c20083fb1b4a24a24c6c709163125fe58b897d9612299c4ad8ac292c71ecc582495f961e256c55f4515842a257c34e8d090a2a25f40c5896292fb16fc09989638016022415481c492bf004c23783c500b214524acca6b16422c3458a8ab3158e2c6c1608739071a34da494cd991a1d23d6415878e90f300e443ac879163d211e31685e48a2b1454419c18b030616fa28ac00f108d098620384050015085610a887511ea1294248846d00ea01dc209800f0a2a050402b82610f4e20cc3718fba906720cc2b585e4923b20ac74e490582b2050247ac8750c8a16f42898517094a15ac3cc88d5195e19620afc56b11a902fe08c811b02be02fa46bcafb15562afc53e8e85148d235601c88a515c9212e1fa884a915f1294248856a90eb1a6c43a48a580721ee4588476f8ede2b3a43ac21500ea0f14007801308de0164423c1410b8520ce31f85e4842b085437788328bcb179481f4833908e085443a863f0db620ca423c215108e21d436d8b391065) (ReplayFast.packedGroup 6 0x1bac5e1870b166a3632205c8cb06620bdc0af879511b2102c36384ea91b3114c7068f5d1d0230947bb864511b2380400548d98d7623dc48c89170dde005437588e31eb6176c7d046eb802a1c2c03786bb0da61bac472876111b21ce44008fb91e4930967068e8111f635641bd825d0016146428e863f184923ee7068f5d11f534665868d8f1641232e4658d1910f139663ab88191cb134664658de89a1f2c746c78b0889d716f42e084eb026e017264ac13d0705232e198815f192a01a409e813f1a1e34644654da78a32147435c4d1980d204dc234805d04b60dec1448e970389343e75c86450922304c005875b1b49325636a833105ee11bc1e2849100b61b8c7ae8e810b7a07c464a88cb180a27064e0820b001532563228c1313821ab46d241c584b60712633c70b19ce30224adc803100219146d38760845f08bc159492380de01c4036887090e73eac569482f873a302217bc7a705ed1aae3878abc85ef0bdc34d8b7885ef12943cd82f68b7f26341e0868f16ae2f5c4b8894d192a29a45898b191a322b121e0c98d160a2c2c5838a61157a1dbc39c82c118ce3f6a17bc4910662057c4398f5d1a1e1b6c1e08c130b7e2f542b5863f05ed16fe03a8073027a1d8c1c181c30d710f0668786db0f4216fc0af84530d560f022dfc69b1a1e1b6c237805b06621e840af88731eba16fc81f882f07520dec491806f04bd248e1d4837b0b7e35640e089c10c5e16f2417c6e30db6114c41782351cc218bc17b88d911c600544ad892285ef002c105825d13820bdc1bd503f9ed63a2a687cd0f10f140ee0058209138116fe09e86330b7d27064e0800a90e71a6c1e2433190e61e541984f2f9e5e0392653c077194d40b6037807100da0c92198c8730f320cc280bd0171fa7083c1844fbf94d62a147e98ac686633efc5cd887308a61aec37786df205a408c3e187b3161e2c1456883311eb540b64398fbf0dbe11bc02c83c516f22e6c0af903b12520d1c816503b90e63efc36f84a508de01641e284a116f22e6c0af8929202e40b61858ec50b85408e5868b2116362b6458185db1eb539b673a8e6d00d1405e3e8834d1df12e6e43990170dbe2e6a80bc79510e52e6e439879917353fce5828a63157e370453e4ff1966a1a3a7f7cb131fd71ee45734fdd8f762a4a68cc7391a592e6e0af88731eee114c35d8fbf08de124402c805b094a1bbc37a8dc3173620543cd880310020f1c3238f7d087210f41ae81b297373ddc5cd8d058f36287650e8aa919162a9c5508d051545287650e8acf15ae3d6c5694a1d943a34645858a6915ce2a0c0ea8d049a333e444b789071a322b7c7ad8ae2943b287457e4d058aee34125cdcf771e9a1e6c5cd8acf15ae2b445698a59156a29cc7e9c71918c92e6e7d58a1d0bb62c2c5348ac5150607545cd8dc0943b2c0457c8a5f14f2287455d4bd1931a0cc47d58fd30bb629a45628bd105821ce45eb8fdb929a1dca7e9cb0115f2297c55d8b67071a0b0469b4fbf8dd221ca7ddc33115a13ebe7748ae69f572c642ed8afc86630cc45894f7790263dda439c8730daa3e4a355cdc30d5635127c9cde910f13e463ee8d1f14de316454f4efd9a3e3bf45374f8381aa39527b9c7d90e162ab45e28ac09ed718b42de40fd861203f4188430f810639541874f698c5a22ba7a8c097006538ee71d8ab29e9b2ac455385db15413d2e55583d5157d3cbe0c48f2e8f631ec458f4f2f830216fa11fcf2f047e10f27a2c2c9051d3c5e0198035177d3c0e14283c88b0317042e186451a1115e62bc8ae515aa15ec52545798af22b242c08a3c9dfb0e7454f4d7782b635da775c20906213ba656e85db1591134e26981d89dcb3b945454ba5974a29826d2ca091b4a264a049c09300653b961e78ab48663176c57d431b86360cc451b432593fa1ecc19241df83be071274fcf8702320d640da4e2b827601b26fcc719018921ce71288731c56124425286f702be3b9474f80691dd206145ea87a7171237e4762809700ae00cc0f88da71b493ba62488cb7894a32da74fc46f078a016474f4ee59d72370c6498edf8eb63b5e35c8ebd841e196275cc8071d4616f2745c4531d153ac6316856a9d5b031453c48739852124425286e310e53a8e28b8d089d3f170c762856f17a93a662b780df12093a5e10689049d170f142de863107832c941e04bcf834e2f3a73dc39306dd05b6188830902da00ca73ac5bd1cea170a73cc30b061200cc1048e549ceb061404a4e6f8ea60b4447a4e6b841e0c426c7cd8f16ae09864b88c948473098411c4e6795fe292c2c28ad49c5738ac4694e61894a128433e4e5b95620f545624e5985a21e3a729c009028139162f38b789c571b6c6f4c4a51a1f1244439cdc311a90dde6318d0e86e73a5c53c415f9c5611940af42158e7637a20afce2b08c6057c71589d5089611340098873042a13dc25086ef0dea1b7c1b9860706ee015c3ca860d1c8a0fec4944e45801a37de317851e86ef017409b81671c2624a21b9c01308020fbc6fb82e10b8a05741bb837300ba0a3c3cd81ec9c5721cc37482151c4b13dc2ab846e9c270fec7d54e0988a61aec67b4df7880219140064c298dc621e2439c87302be30a46fb4df999e62e2431f8e549bef057c43984a5120a0fec2488df717a927560c589d49bef37dc2088187031615c26fbc3fd0ad6))) (q (ReplayFast.packedGroup 6 0x37f44988df30c7e190c044424183fa090268ccec508f22382682c5e90a6a19f267bc2a906f932de0068ef4990b40f41f5843c98c30d0c61989e11e2d30a6040807d0cd11d763ae8b351de1309603884ce98272aac5e28abe922f24b42ed89168e3f0ff41fd86c68a130cec23e84790e3e278473c42bb857614220f5c27d03d530464158bd1835e02f25cdc3af0fd52d960bc8b5182ae06c25a0c5930cf928762f38e9c938b07547b647fd927e2edc63187fd16e125fe06f897d88f200da4afc0d10065256e2b984990ad924661c9836a865f0cbc19c8a34922340f419b48e5899e3d72471c91118b1237e3228fe891a71d5440248af87fa0fec005415f827e057c5ac486d8b8216f409b84cb00b91ff62e384b90b791fde09f8b591e0a0df42e290270922059c276860c80073c1400141c5875635640e2400380060df23e6cb4100e11b1e0048e5c892317a43fe41e99f7a07a20fbc1c903ee21b21e0c4cd001907b602d8f2282bf17142768efb06fa0e04154825e823b0a241e5410d823a1b7c0f6810d02be124440187e502be07b4248877d021a171c1e08e088b97003409e85c4892312440f68cb687831b5408ec1ed02be04747c98b5107810ede4b18b0c823b04741db81ed02be172c1e08f771bcd0f060f683c08b9704741db810d092207b40af8de710f2128446a45bf9a1e15f6561839d150114562e58212876f1ba41db44a580722c443dd8a98876f37a41db44a19ada19dc6e143b78dd221e2198c7bb15210bde33c843c823b0cc425082f703da0434248904f0662057c40188150fa2179c81385590be6153c2538f05027a06d408e85150616197a198c2f703da124482785e485ef04342f385f1204e07b427b815f10f20bdc23183311e0a04fc609825b06f640f482242f790f2057c0f6877c859300dc019857083db07b408685b709ee057c22986bb05920bdc31686410c7e190c2be84a509221ba436f856f1caa0edc3ca86c6876f16fc1db89868b7f18340b3837c8b0340f41bf42f783da1e5417b815f03da3ddc164810d0b6e13dc2e384530d761604306805702c6059c6d086f50f9a0df4682458185ee0434813815f0b6e3c14250c46317350bde63081ec85931bbc0f6c7f70c8204342c0898705ee16fc250844b002613dc229846510f21b8c4238039162e2c7c4be83bd05920a3c3d081ec908f0aac15386b88fef0bdc225803911aa2f5432c8d0d0eb639da2e5c2a71231128625088d2876f0edc5b244a1821a16044c382f70c8a191c40584a1001a1d5c7f3458185ee04342e384530d7616042328cf68b03304432088d28afb118c17b444d9e0225ba17bc10d02be0cc427b857d045f16dc7829026821b0bdc226810d0f2a08bc2de43c1915e179211fc34d1e5d08be11782f7021a00440af84530d7608fc2e58f770b02191c3208d9111be015c0ab846508c61bd436f87cd0f3626341e0868f1272231450e8f4d17a23fcc52c8a7318ca2ad23e6c815087a3df440045cb847e08bc17b810d08a61aec23185cb08ca1b7c363d0230d8e1e6c3e187b315560e4c53e45cb8dbe211a2dfc63f0c8600321a9c51d0ec50b1e3178633001908fe11f82f7089a170c09b8e81045e04340af82c706a619142df800c86a70b1c11f82f7089a170c09b822f021a057c1a985bf88c6119437a84530d76118436f805d0b7e09641c2837a86a71bd42268e81001a18fc0098d2b0f9a1fda163c2f7089a170c09b8e81021a057c4718645102a00341a986f50b96004c0f682c691c70bdc2268e81021a057c47287c50f9a238c34e42c788c20b1a47dca910bb62a2a472c00d0c7e1bd40098d2b068e1fde18486df04250d4e1d483530d3908fe17b844d1d0218bc006815f021a3ddc2e18137047e1134740862f001a3ddc31685c3026e12843e585e5202e34aa11fc4530d7620a42e5823f0dc20d6c1668d470d8d08fe2e580130f3608fa34ec37b053e10e211fc1ed0dbe172c22986bb0d8e11841c2823e8b971a7423382c7a07a08fe472805c845f1bbc086c2f7089a16f417b844b089a0044117823f0b863a0446f87eb0f3e1a6c3d0810d0c8a19043fb89c51dae2352086c2c70d76172c43c86e300722c245338b1715022f54482810d1c6e292a163c80b11a508fe17b823f0c820b1c2328c24858f256c11fc2f7089a170c1178e8102be114c23288d3047e30a411a803912fd08fe0088d9102ae015c46f844b047e1bdc5ea8f69105a10f47be874d0d7108fe642882d047d08be17b844d0b8604dc47d869b1d02112c0af895f0c8a19040068edf00f21bdc230805d076e0b1c3f587f7045d257e17b846112bd301653981d514b1257e17b844d0b8604dc47d8e8102be01741db837b04b2257a47dc2f711f619042328c05184b118c7454c0591f6256e3208c1092330a8414748fb85ee11342e181371d02118c2308465180a00340af805d04b21ea477d837a91ef0eac472c2591e89238e230903c9197080c159422f84b208bc14746eb83aa299a275c50f0a3a1e3a205cae3078b1ef454b42f791960bdc2de869b0f320f1217bc8cb0f2a0cc42058e0d1d020e1446582f702be13ac37586450016236434d86df0f8a256c14486f503e123664088d148dd7232c20583850dbe114c35d86e90d8f34643e187b31b1e2c12275ce0d1eba114c35d88f700e2246447d86ef002a) (q (ReplayFast.packedGroup 6 0x26442d1865f04ee32a640985e497630d2c1a08ef484ef02f409087d30f360d2c67040bd932220947d88fdd1322209409082770b2a15b429d80bd0d0619f40b1817b036109de7ee8bb1069a26440908fe71fb609da5d8c9911fba3f9c0908bb1017b209429d80bd0cfa044478784b5089639125d8c121176209de412853b0d0619f40b181b100ea01cc13b8ca8976320947bb8b690eae10240be8bb09fcf168c4c84fdd932220940908f969fb720947bb8b6911be101420389d89f7f25d44278e7e94f71ee456e4991936226424eeca9f157a347c64f49d9801200347958fdf00b213b40a085c093232eec53d89d916262b447dd899112de241c3cd8a7d0bca24a470389dc93b329ec2f287c312521ecc3cd8f211c9a2b6458d8a85149e176c7038bf313b13dee2d4803f1bce37bc25b4bbb95f61ecc5814a7b8bca29ec2cc856d0ad617042de8ec5089e2eea7a5c347125129ee2e38a7b104e17943e189291c9a1e6c7c8896f120e38d43d98ad91606293c7038a849a1f1b047b64a7b8f361d1453d85e50f8624a47268e350f662b645638c1396062e9e7cf8a4e94f704842f28929068e2e9a3e8caab16262c5457d8abf1e96291c6098fb51cd1048609087950fa129c65518ac915ba2adc70e8a3e94a32b7c53a8ab70976296a51bca7b14a234b453848b980223f7c2e2481d81be3c7a3e8c7d1117229f43e88121146e1f445898aab103a048435d86f5161e1c64062896f126633445314a378dd22c124eece4d148d1f4609086e90fa1256e18b832d146d1f4609087990fa121ce3de8a528fa322e440e81211a1e1f447bd86f512b616642b58eab102620543d58fdd13ba3d1c43987191c0225bc4998d890f76294a7bdc65f0fa3343c09088b9103a22347bd812112b6166406f80e10ad611f423c8eab1caa0b243e884051ce53dee7f586f519c31ee46708a7490e72ab4532887314fe2b040ea83270049343e09086f51a1d3bd63d987c316362acc7df8b0c9a1f343c4944e5b96321d045904d9195622b5c5908b01149a2b145418e5b1c39343e45c881d02421aec3e187b30bca2c6c56c8b0d14d62a14726871918a2293a664c06d00e201bc4704959a01a1f6245cc79b0241223640a8c2c903b1bbc09045f7837e00d22f5cff120250afe3ff82bf1005105e5b186c6869f0c5c54042bf9e4a3322090c05100722c5c15f8b1d0e16048458888d512b60b0c25c8d93128625c43d28b82858716f480385c4857f1e74090c0391622014443c86bb0dee0484161812110f233ac2524121807221e402885ad0d762c5c55786f704322b0c09085eb15fe2c2438482bf0e6e2c444f389a9069e17042de879f023e12e428b8ad51b261d844a08947127e0a4449988bf111a253434887730ee209bc47c841307a6105c70b8db2869f01442d686bb00722c5c55786f704322b0c09087a10b5a1aec01c8051162e2abc37b8219158604842fb85f510f217ac15f8f2715020d3c40e88d4869f16b435d8051162e1bdc10c81210be22b542e38aff072a23544ad80c301b2292c6c8887d18190afe01c80510dee21e435d82bf069e203c3ff434f96220b0e58e841516122c5c3848739155e08642d687fd129a1dcc15a82c30b8e17042de84b916e225044a1893312e22f345c18c09038e0d3c1c282f9012a0fe40bc843685872c5c39c8b090e121dcc3b88b1d12b2335426e896f12e224cc4a18bcd1b262dd413782c2913b02b445c42bf90f2014401c8aaf0b5a1aec58b86f704322b0c090889d16121c2458882bf0b8216f408f84b91b26251c446841311f31e84540489d879a201a15fc0390b5a1aec0288b17155e1bdc10c8ac3024221e43f287fe83b31dcc49e894a82432c243848b110e72289c4f389a9163a3e9c1c68d3712de25c46878c670e860afc4998951128609545e687711b2613742808f8d11f22274024884503b20f4c09082e69a330fdc1fc86c6857b0e347d383cf057922d642582b71dea201a3a1c2b90e8634da2f5cf7b0bd620342de85171992200a161c50104a622d4161481d9e4a2072180c075060120764ad8d190b3620740714fab880a201a7d0ca91151629b47038a369f27145c3b04f7d8a36145c22880709ed3206c6164f458b2e038a797c81b1a813c9628d900a9e4712e46c94dc388fa370a425c84b100d3c5e0be8187023526465878b051f76264268cc95b1a32370a76fc2d3086d014637280509d3b05e40ab8e529d0313b42e2405190f2360402888791dbe1292028c87900a2202c740405190f2014440c8e819d3a2352028c87900a2205c74088d4943b205c50e405180722abc58e8ac3071a2c2451389e7135221e435d8aff11aa1294320877d079a3c5c56a85db072a0ddc687870f12de25a422c845b1266241c42886f30a8e0db4533808f0292014278bc03910f2129446a86410efa101c2028b390d8d3bd620286c6943b18c450e4ef187fe415c80c4edf87fe1df274ec6411d393b5e6e08a589d3b37a44ad88df0efa1d5c6d748e19ca600344704e819ada3a042c98de49d2f10144004e8b957a3e9c5544e818c82061c4ad437786ee3d343b7870f1f4e2ad48098aba9cbb06b43404e0986b210fa700cd1f0fb537a632087fe9b43034c01948b9814a086a45acf8d116a22e26c8cb9d1c0d1626348821b0d1d161e2c485871599363609f80709a8f) (ReplayFast.packedGroup 6 0xc9641485a3204a32a481141c592ae01740e288f7205a37dc1925063a0c60dea83bc6c5196937de2978477078237da838c909199941ae55b90698f7a2a22399c73320c541864bc900ba0c204727deca0107053eee16d827b050a0dea7a5c28b03dd3c7e248886c87030a0483183809cf3402c5744e7396b2097412c886d00dd32c61a58cb101120c2a6cbcd971539390618a8c7c861f26c41874d3987de200a35fc07520010c3e81480bf061e02f431f86431a721afc4944d399e960c94494859918260fc418583090ad2080c15080410a7a1f1469c46bf904e0d1c6098ded01061afa6f6c2d107e234e2187c30f1251267e4cf89db1436216a6c8c037006615ca670ca831536293463fc31919892ec603a8073027a01b42e5825f09da1602187c0bf07d240a41a38bf101c227841848bb10c7e15a41878e79054e0dec1c1903d0b7611842284bb1817e0fa41a3902917e203842cc897f146239cc0054721949e03063d98a46817f24a43ca879b205202fc05e86430c7e03046098bb10f661c82609c0d9069a37b46f940c18f2a1e6c81480bf017a190c31f834b1826080c18680d90181304e207830e932b0b3c3e8c20304911c8655f8a63148e3eec19987d0818333846c840bf92521e543cb879b0e8a02fc37790290b32390478f80411f7a31fc1fd80c1132a11e425984530e422c545638a6b16422c341ce90688e43304c3904995944a26542b48eea9f7b1e5c3cd87950b3225fc5189001115e40ec4ab8fbd03e141a63608d8e99ef33dc1c050458f261e2415282da9c8340a44948e3b8b320d2c71d8e4120de28c477ac0e11ca91dbe3ee87db0e1e1dba71ace35157939160f790449c83390471dc34b20de31fc1a5906f20e138d63ec8c591cc9351e2b5856d20d211f4835453d896a12cc278853c817f02fc4944c8f956638ec56c8e45160520765538acd1576290c53c838718ad127655a8a3d063e2a2a05fcc8f20521e54418881d0f361f0c05f8e350f2e3bd205fc59901b20d3405f856f093a1f4a40ec795106241cc81440bf9a8e03641a6881d017d41ae5ad8e038b8a380c2e04c8f92521e5441890290f361e5c68190731e3e323c58a8ac7161a2c6c535906b1509323e10a896320ea1ecc647507595062b1458c84bb14d141ce1a58bc0a0e318fc3218567010632c263fc63f0c8631fa837c3fb19f141b63848d2ca0d71ce425d40c1827e3c7c06f83fb01320df40b280c097c72f8c60650698ad615b4227906796b61712832c28903e1418e14683ca9e3f393406c834d1be618fc4578f1e9bdb02241864d39887e10e40d9c161036534c636282c10e7234c2681cd3915a11cce02c80570e6531060418e551a0631025d3cf0504bd10865d38b2087af0e746f642b987ae0ae4210499190a6216401d81d1044d063e0c78990a0c304dc1c1505d8c8e100c401505785721dca678c30b19e20c42827cda910054006039813d0b8217142768d8503da0e0480084cea097335458b4fef9032412c46f8d0d1a323fba825c8191006237c68c50458496091c1508216a0871ef4549503f880a3fc2814d00711a925261a48948a04b0d6c69d42a98de20aa276cc5a31db1408e0208f4898432094377853b1841405e55e8c5714891c8e3918f06a01b0d742d48f9aa0171ef454e500987ee3fc2496c009001a24b2803c9b10bc93fc64088fef8eae2002496c00b12593fae1c38c571b8228ca2c4ce4b0b11226e6d9866683b7216442e88371136029417582ef064e076a7bcc3d308252fee29b8bfa993702b464d4f13815a151a38ec71d1e253a7e01f8e9e9a470b8c6914f439ef207ba40ec00f10390a5e202829684ff062c13f43b387663d0a74fc5a11d3d3de64ab8f789f9315dc7e447438d7a1d0a34ec3eb0d390a5e3ad829684ff01cc13f4fb1904e3ec2510ca210e892d362ee8b4c9cdb15647364c0d8b0a30327abc5c91ead3f9e32090089fc720ac7f14fdd87fe4092797c6db20510e5632a83949a8f0cfc6a348d78c7a3cba396c72d11ad08961a18224897b18dc25e4f8b8a763e2a4d2c20f1349077e31681de96570b8c5954f8d89b63e323ebc7ed0fad012e146804a99730d6465c4fdb80fa01fc2114fc9815a177471c4f47832a198a4bfc5990ada25fc2b54e45949e2a1470e8ac6817b1e5405e4a7194e229d205ec7970179354e408892899c3304c5d8cbb115b1304e3d98e3497632b1c5428c1316412d4666f8bf31e0d26462d48fc8876f169c154c35f0fa509de18088068413354c56440bd932202f410481df0f8508267f780bd9322048413b859503be02f44148f4b0fa502f64c8827703be362c2ca856d041202f41db41df8b2a15b40ef8d8a84132aac79081df90263aaa05ec277132202f409081df161e2b4455f8719071a3e9c4b788bf0412204c4948e4d148e315c3a242098b2a391450c892883bf09dc4c88d8b08f211f42ca856d017a04846708813125239345d880df01c20b241928e790f36082415182a91dea09240ef8497092219fc5a885c099c309dc4c88595017a04843e98a19176224a2654c8290b4e0d743e94277932209dc41481210cbe0d1c7cb427784ee417254ac7b9160909de4c88a9515563c8440985a304ee3d1a54ac9910b4602f40908ce1161e2afc5708719071a1f6c4b788bf0f7a2a546548e458fa61e6c1a58ff299c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ec0c580bd124601cc03a8763174d16ee3ca80bd0dbe1b4a2c0c5bb09961602369c0bd03e22ee44c1887109220a944bf823f0f361b4c4e0820b07060dec3cb85b70b7640f4397906506b6383c12446d3817a07c45dc86d2847f07c405e823f0db22ee459f8c490016190c0c581891a4234aa59fc0bd03e208fc13f86d90f362ee43ca8983167e00d40048c1989222ffa59fc6d91772260c008800d167e1d4c24882a5104a1e5c3c58f1120c52ee628c851d0d6108fe3ca823e974f1b7c64a423f847e07c405e879b12461b7c5d3807303161d8c64a4ba79306002c4e0825d20163062491c0bd0dbe248a59fc651123e25fa491c923047e07c405e8e3b167e01cc653849113062ffc48f4b3f817a08fc0f88871027a062c508cba707050b1e31982c7001200d2491c0bd047e07c431986d3930625fc438849117fe2ee2152c2a505421aca248c2a705561aca11fc0bd03e2147450841f1847e02f40f886d30db220943a88533038a1e443c48287092216f23e5d07516151b4e05e86df017a08fc0f886d30f2e004c20681c5040216f4712852f16e51b4e05e823f03e201dc3ca87cb1a0a1b4c397810d1332248c09f87f70b8a0fa428b8b3e9a0b02f40e285c5027e01c424286b10a22311665488290b4612d481280408f971f2c36f80bc8f9708fc3ca80bd03e21e6c3df840d038a16f42e285c7027e01c4622848508a21ac422987371a0a1d143cb87cb131a1f644b78971126622fc4a88d33073a360c58d8a6b1a5a2c326c1c7b51baa26b452d4d33957a36d43474d05840e34aa2e5d017159d07c605e81f10db2172c0098c49001621b609e8e028b9708fc05e81f10db2104401a8f1f10da34142e58d09089e3e2a682c6d900e609644c1837a90db02f40f886d9047e104443680351e3e2094142804b1a9130660df81c10d6613cc1bd41f1983208fc05e86df0026380c09e800b041609744e087970f361e5471d8983192a0a941bd8d05051220a40f8835b0492126c3e94d058026333c26785bd0b8a17b409e8fc6988b247c6c54c19817a1b7c05e8e3b08222ee23e5d0752069104609f8c4516b108fe05e84110db23064624823f00ea1f2a670c6af0f19333e02c8d82983302f420886d9047e1d440e286b10b8a12146c6423f88221e5411f80bd0db2306235fc1ed0c1a097c0b38f7e88231e5420886bf017a1e5c36f8de71bde02f4206820116e5119e28b8513195d104635f8077047e02f420883e908ce145c0e28b3f8a2620ca233c6bf017a1e542de85c503da04dc09f805d00e22cfc233848508a1104611f86bf0f2a1e6c03b807508221e5c59f813f16b207b46c28e12988b3a046674c1993060fb43cd90008d7f08fc05e86bf07da0fac43846bf817a1b7c3ca823f017a260c3cd86be930725fc0448b6b0d6513ce1588762847f08fc05e86d9183213ca3e5c751141913ce05e86d909e61f2c3ca87f7017a1b6401a886d03da2ec423d897e89e702f436c84f30f9731240058003827a000a279c7950fee02f436c803510da1f2c22785cb0b8a1d4c09b86b30c1a0a8427d84f30f1900d601a80370d6921b62de85c1027a25fc22780368f971e540f680bd0db21ad435887531956097c09e879b1b0a0dfa11fc0bd13061e543fb823f10da01d4244856b0ae61674071834706121e5c3e5820d1bce3df4358486d817a260c11f879b0f2e21b4001813d10e2270412e820b06f60eac5c281f090db02f43ca823f0fee401a11fc0bd13061e543fb823f10da1e5c59f8c450dbe1032622c01316f23564100903d09e62dce23f9010967f02f44918de71333121459f486d8f2a1fdc4368999017921b605e87950fee248c36f847b1c7508fe05e8b5910da3f04491847f047d26666828d2a91f723ec7d0486d93061e545ac80bd0b7a170425c813d10e239cc4368923099e1e6c1bd89c10416016c3cb8385038e07c47a18d33188a1b8439b8f7b081626645b98f3516192dce79a8dd2933325044a188bf12e22f0c670486d9ce621b41d5837a930702f43cb8b7313321e543fb8de71c8601d4244856b0ae6260c2ce80e30f9632b24c1c1ed1246247c22884ed0c1a260c423825e93332d642de85c1204612247e08517133232bc6c8502396b217043cd8795026e04f44388e7306f604744e09007923e15ac3e58e3a9f8f04744e04b739c8601dc03a8797017a1b7c23f8a0d0a223f1c3ca87f7200e004c5b98b792021401e6f387cc9f8f390c05e847f16b23f04038823f847e34aa7e0c07700ea0f042de423f841a32bc69083090a2e08fa721c0bd0f2a1e6c3fb90010dbe390c6c2837b10e238ec12e8bb89c8702f436f8003026e1e543cd90010fee21c471d8e7308f600dc1bd811d1f8138ee35a86b1055e1d8a6d4ce4316053256359820b038632548154d058dbe2d4c1068d2106121d8c1a68fc6965b0d2c697497f8d6a32ac35841c58a2e144c35840bd838a0c3c31880bd1eee077c6d448af88061004303cb2d1881071618781c5200e18b405e41c58f2e1e6c3ca830f0bca18b42ca856d115e181c4148a311f62341472a83eb0389181e2f2830f0b2a18b4518856d0c0e24a2457c13d030e000a303c79b0f2a25fc71d80e1115e40ec4bc906106f5071681e80030fee0dec09e81370c0e1cbc0e24cb19bee395465843b7904a1bc41db4df7869641ba47bc5130959) (ReplayFast.packedGroup 6 0x129c24984a306c239dc3c687070072042e5408aaf16122b0c5888c6514cd039e3d381090c8a191c10580090216004411785b70b8e1e643cf86410c1e15442ad8099058a274407385c300a2366c256852100722bfc5408aaf1d2a2c722e1c20f18450b16105810b0b6e156c04c87990c82034432c410b82121914323820b00121d5c18d86450416191c0048771058a04243ab8011001e19043cc8a15080a126450080930b86157c267810b00b614dc0288d9b04c612c413280408933101424c4771802204243cf813f1eba10041be84cf0a6e13bc72c8cce8be31d3c5bf45bf80722abc58e8e431f8115562028eea84171e641058c928a6b0d2401f899489bf3a7c1b081168637206462e420b8212082c18d449982ae137a0fec2cf00ae3c443c684a91c8a07f4124420b98461b6c10586be86371e646c042e193f638b44fb4265859e232a130c03f1e9105663668a6482af101459b410d86363fb451a410b8aaa042c04c80e71cee083c83a410b9b4a264c24c8c4682131e6413085e70c62167c5d487a30f3e16f4397810908a611a47518d09021a01d403b852f0a2619f433f84b51036055c0d8805d0f4e00fc17081c5021609940a0410b9652417c3d580390b7d042613086310bce16f43cc87a30f3e26345d4859f0abe1e9c04d81590176042404a8ec5034a235c60a81830cfe201c29a8fdf08f6042c01c8a81163a15f459589c8821703f418586ad021612ca084c2610bce18c42de87a709721e643d1879f131a04248168039162e2c74588857d0e722f0a084c631175204f42cf85e70abe1e9c05d85bd10e226642f884cf0a5e11fc33f8109095d17c63188871099214d46868a0884c31e9c3d187710f3214fc2d687850b8e17c44c68039162e2c245408b1d155e2e0c1c98971128609845948b110e72364c642850111e509863cc803916122a0458b87850be21dc45c1896f12663b0c53389711286263413086a31e86354442587250e6e1d6437e86c70972101c1618803177e20d26a8c79904c233cc32c4c258a26113c70147858ee209843cc85bd0b8212e408f879f131a00e45408b1d155e1e141c983cd1aa22f0a60acf270306201a5b6c35918291f363e684cb00ba3094099800c89970164265806d02811ff67398f1a8ee31e8c13087990a7e16b401c8b1715fe2c24384879f163a2db45948b110e721ff44a687710a4623cc2e385bd09722f0c1c28f931a0d23ce66a8f5b12e2250c4798b7096db1e6458e8b1710e2341c39b87590d8e04f42e085c50b8e12e466a8b6d16e13e3682f865897871bf45b68bc29a1b21c45bb800b192a12ba130c7a304c1270638589711286364a130c7a70f3200e45848a81162e343432082610b8e17c458e8c6312de24cc7618a6711aa16063ad8e3c84c31e6401c8b0915022c5c686864104c21e7c5c1896f12663b0c53388d50eb61e6471e8d0c84c31e6401c86411a1a1e7c130875b11a909863cc8b09162e1c246868401163a098432088d50f32343420086470c8a20044e08581106909865ff8f5d027e093425c837d0e060e144a182609383245471e900120ca2702479c45d11e63e32271c4e309ba198271ec6e31c7941d624c86b2a0c31bdc77942c581660b122c0c46308f61ae422882a70b0140ee19f830aa05b206c69c4f93a00a3e4a738ca810cf639c46c3501787fe405a811cd450ef6200a16ac2d503ca092a45cc13f082222e42e2850b0f1a09ec1428f7ea02f0bec82f8f050eae1d5409e8c40a0171ebc5734db1801636c2803c4291ded4006005825d13460dea781c43b1e0610fa591c405129109de3208077091209dc59184669f8f04ec7014fc195860af454c4f7d80ea36327bdc2d3086e08ac1474f739ee6377a132c00f078609927a1c75b1ff21ffc1fb88349d1726345db893f1e3e2dc47454f1f96323cd45854ead90323222740cead154d26664cc800c845f10041174e4396121c3c58e4e3b80722c5a5cccdc117323b0a709c2c3099e380c02c8ec49c1f081435b4d8d900e060c70185c5089e1ac2419c073100e060c70185c50026113c41942778eb209da6c5c74f16d133f61ce8cfc9b0b101473546cf880a4102132c2650d9d119e79583c108ce30926c1ca01062134ce3228647001934161ce8e4090930e742958315109133f6424852a994f24cc5e64c95801200340184c858e721cc263dc719152530d63658f5a88130c0420480891869306656e89dd8f7a2a4246ec7b9116d0dce46e896f06e614ac4ee4ba78c8a2fa2303c6d90c0d2cfe40a86471a81248e103834b171e34ba242c1f1090a191c201800291cb04f4457c4030b75181e3a7902a890b02f436f81f1090a191405e88af0c0e00242008c18915f002c4d1875b19291b4e20090408c0f07c424286450c8202f430386bf8eb601bc23d86b0890b1b4c0f880bd10e21afc36f84848d7f02f40f88871001e04fc5ac80090b8a1d642648cfd0d7d21c62008ff8890b02f424281f100161d64506448583e202f401a848513063fe400644858eb2121435846d383e23ddc05e863110262fa40ef88ae8ceb333c6c288e4858f261c6c2423f8e1231ea0f8c23f058e07c43218f551a5516ee0398a1089eb312400542c7847e02f42dd86d9104e07c45dc897f058e120432842c7977213d400582c689eb1d4c1688c3909ea19d464245bb83e2)) (q (ReplayFast.packedGroup 6 0xe45728b1d06ee25bc32c8913041e36142f880c308e2159209ac757080204fc5ff837d053e3bec29b878d009613bc7ae409581ce191432082c518921afc0088141012a1964107840502d902566248757059e081405b81b5026a09141958363092e101413280950f1906d63ab895703de0acc14587fb0f1505060088069080204fc03c867519ed045601c8ad481cf190403480e7017a12143cb811515c605045838aad15c62b0453f81b514ca1ef46e08a97117e1b3c4b7880906ee2c620fecadf0d96296a08ac06901ce12143cb81150c8202f43cd81fd0d7606d43ad822e847f36d455e41fd955206d43658a54822b039c3cb8069090a02f4320811515c62b0455681fd028305041e241fd960e2b8c53f81b514ca1ef40ea8dc1152e23043678b57101226343484115822a01a40738485017a19043cd875b0dbe07f40da822f9ece41ac11783cf0f7a29d456f8a5b070e08fa117ca9314da2e6452941fd954e29bc5548709036a3ccc3488b5712e2404c55888090d9e34a20dac75b0211045603480e7017a190408a414186822f4a08ac75b0dbe3d9c1044109840a3ffa073c64111aa19040738659208e1b3a073c64111aa19043ad80e700722c5c5408aaf15860e1c084810b96123af402741098eb6042c4608b571d860422085c75b135a0422073c75b00d21904592860f0802200441a879d00722c5c57f8a8115ca2b0c5848ad5169a042c4f280e682171d6c084ce3d14cd039e3848a2713523b0c0ea8327058224dc49c884d115623146e7822718a2309c7b240b78dc6383a04ac28104c501a60848a1d0f4e01a43cc8109058a1e7c04a846d08d202dc618881901ce042c2de85c50be6409c16b8c2f1ca62754401410b90323a8c6848531185e1e2416b873481cf0f0408440b7812a11a4231846d00d204243cf8799021639b408a874f1d461d5c3aa85bd0b8a0b0c74e85f31ca6039c05b89d51992050413081ff0621050601f8f86822b042c3cc879f00d207f42e381150952201a08ac09503fa153c2f9810b1cda11a4231846d00d21e6408482c50f3e201c4ea81b50282101408a88e10926128c01f851f01ce16e44ce8467060e0e9a0a0c3011c2605020fec09502161e7c3cc80690b7a1704684811f167207f475c83cd070200e41178afe8703402c58e41fd80d202542de8d09021214c403b80750a26042c3cf846d0f320b142d084b5007e2834073410b812a118c03481090f32042c75187570eaa16f42e28411204e04f480b8db0821702542348799021201a4162905f021617cc813855906c207f40a0840883fb417c084879f03fa100472a8b3907ca03a41c088b883fb417c3fb8d4501d1042e034905f012a1e6408482c50b7a34240e284a4812b01a4084810b03fa025440c85510eaa154c2f985ef1a8223822a9c1090eaa17044b0818313b1154608484df90321ffa05bcfc711c1025605b80950bde17cc0fe810b00d204243cc826109be201c3a7875511c223542c68ca089bf07f404a85c7016e1e643cf84a9879a00e4253caff15022abc58e8ac3149635ac7da8e848637081c4ce42618f3201a420440b78f46168404a85ef0be607f408580690f320424162879f016e37fc18d88e1080e201c401874f0efe0984073431b8a6212dc256803f08fe039a05bc5a1012a17bc2f981fd021601a43cc8109058a1e7c05b874f0eaa039c470831b007e12dc3bf88031d5605f42ad8f86816f07f408580690f320424162879f186e3df4073831b016e060c24ccc250b8902de0348806812b07f4084879f0786042c0348799058a16f42e080950176157c2c68a01016e12643aa89d90276060c401831106161dec3c0836503fe08ac3f187cc893301a42e081090f320b140fe85bd012a047c3cf8807079a00e457f8b1d045f2b0c2be8e71149502de03485c10f3207f43d1811f0f3e16fa04ac5a10abe08bc05b80951d8a060c2b68803100e1dfc3a78f2883fb01a408487a303fa0f0640c8d3883fb1e6408480690782409c80b81fd0813102432c43c1821601a43cc879f0b7a17045ac813d078212647ef851700b6333c00584a704be3bda24cc1090f320b14034810b093216347c641fd80d21e6408482c50b4212a40fe813d08060d842e28803184a1dfc25644a9882204fc11785c483fb01a40848799058a042c2d08499204e405c2f985c70f3e07f21b0c403100d07f62d081b5094e14c425b803f03fa2ce41b0809b01d2045a0fec03903f9129e0068db0893316f42e08b59027a0f04117800b099e00dc64a853713d908be29888f682171e64084879f00d201dc3ab8c31045e3eac08580111c06047c3d185be881316346a34141836a168426f410b8f461e6408482c50eae042c0398069045e3cac2f98141184a1ac47d58c310f3e039c18d80e3172a196218dc5a11dc108be08480690eae100440341fd95022c747218ac3165633f2085c069021230c43ab807300ee1e64162879f0b7a17043d18807054610142008f2f012a157c2d0836301ce07f42048141095200444c0878c81cf00e4721810a80d31e9c073855700d1082e246878c826b081401f824480d304243228647041600243ab831b02121914323820b0012039c03481350f3e1dc404b811f1c1a39d43cc846d0eae3c542a9822f093216fa162c6db00a108be234805d059611b47c381171d3e) (q (ReplayFast.packedGroup 6 0x2e547f380d71496099c3b08fef15863efc5e2426789722bfc58e834106c62c5c7c4870b16dd099601c8051155e000c00a80310d8e0e3c6a28aff00d22b540798b1d0bb60e9c3b08fef15862f141c683cf12d221441b6811f093103ce01c8051155e01a456a8aff000600540798f251a8a1ffc1e6880f15860f9423e8b9501b2292c70e88f8832f225c20940f38072000c01880150d8e0e3c6a28fe50ec203cc07083b1172a34844d38e8881e700e400a800300621b1c1c78803101e2b0c6a28fe50ec22c5c39b87d500a22bfc81a8a9902d201a456a89e713520f042408a4b172a3f9c2c2831f0336030c5ad84b90b823cd42e38987128225144a3826710fe24ac42780f30cd20ae40cb405180d200e456a8aff000600c400a805107fe417c401873704ca2c742ed83610eaa146c58b8835172a3e2438580d912de25c4525890712861bfc1268ef70752381c540426587fe200c82f82650a2e1f942de4265a0be1b1c162815f87620de2028c15f0d0e00e457f806915aa0acc58e85db000600c400a82651fde2b0c1b087551a8a0f343d290310afa2cac62c8975109e106c15a8051058e1292028c4110a26143402885c50f1a04dc39342658566000c00a8d0704ca01d428b851b059d099600a8d07006209943b0415f80722c241598003002a0b0c7f7836100ea11f40da815e86c300e4018801506c21b1a161c06900722b541598b1d15fe404c4b88943000600c400a8d070e6e2dc425c85c5027a04fc363851b201d0ace01c8aff000600c400a82c30f3a0aca167c5c5027e403a159cb09162e1c241598b950ad60b3c363859b07910b3e06182cf158601a456a840316ba04f482e80d70e6e17142e08bc9149612e43f48a8106fe3034126887d127e1c02159c41108fa0aca208c489090e21b4363440980ea122413b84c91fcd0b1e36886b082bf057c007900e82bf00c400a806900e22d640f6825f02be0b1c7bf43e59e4a0c046a243c9a01e2d6c5ac85c50fca145c6f443c58b0e28f42c18a428783035c71143a78902000a1c7c187030612645ca438995263cd454b4361827a23940098e0284cb000c00a803108220d846a280690682099409e8e030b82004c0f68bb086c3100c4d1800d1b21099672a8b771729074e5668ab514e63a1451e400380d200c400a826506c200e457f8ad515ca2c742ed800320522abc1b1865910961d6436381d315022d4468b8a4a8007000c46a4381997206fc10b41d386c6212c3ac83f500d20cec0a781d3061216ac02086ad06ef1abc29e436f906e20fc42c888704a20e3c097836e86c71d3c26f436191aa0054018826500720d0432c84070d8e1d6442584071e5d0d0640388030e9e20d2195c13d08060df2167c80f1a710b1682f83ff1fca1d82161c80b20ba105a159c76106c21b1a132c8d5002a0994407880317d200e468c4265802a33ec71d8659000601a4592803915ca1e74584826511f10a3605485468503373c4848c9884cb2abc561806915aa1a8c01880151732299c39282650652292c44181610d8d0996561838715fe3f244f389a9040e05843638169080e220c4038a4b0e6e066c70e8c5707a223044618943110224ac5ba8c0d04a2158c44d42619662081c117888316ed08be103854083a7035481d4161840e219a001c0150062196417d905f07fe1d640018c4082b3050458b8159160d05064f28ed514cd00c603b8069006202f400a8ff900e61b7c4c1410b84c22a9a018c07300ee0054034810b00722bfc5728ad502822c7401883f71fde3fe44018807162e2c4465582ab1f121c2c4b889431b2612e40b090071ffa3caa0b0c3f71ff21292018c141002a05842028039158601a40a08ad515fe2c742ed801502c210045578bc512d221441c683cd06da047c20082ad056201cc03b8e03006212920b0c803100e1d5c41a4141802a05041fb8160828300e41328aaf002a05040858ae500d22b5457f807300ee2b0c0e98fab080a1d6c65581211ffa3cac1178deb1a12113c5ca80c301b2292c25880411eea2a041c38be318ad074e01c8265002a042c57281d3094906d600881b483a701cc03b81d284cb00542008803100e0aac13287e71ded099600a826390e21292130cb0115222aec57c870f057908be03b8e130aaa01ba0e9cff90eb60ab40188e1309022e520dac479201d042e2b0810b11a90586407880282831d5c5b0410b8ac2005404acc911ff102361c4883c8063004435c844f1e550056034860f0c821914323808d125a34cc45b8009196e002c01880370aee025405e8607002a0504607891719aa32f44b9845312561b7c08541418f2a0252085cdfb09610256649808d80d2025404680bd102a3222046c641011a2352073c439087e40f4829828d02c20f22046c641011a00e4572408d80d2025469e875b1d5a1904592860f01ce1ebc4f38a27162e2bfc5ee8b1d0e16176c3ec896f12e624cc48389131256151c27186610cc6148c0a6808d0282022c2c08a67021605b622c86cb00aa3db20a0c75b188e1afa046ca2713ce26a435186bb0dc61b545338b091eda11640e9805510b20234476811588ea1592073c0690229025603480e70eae025405e8ff10db23f3204ac641012a235209ac5db1f21025632080e70eae02543688ebd0d650256034864101ce183c04a87a1058a312435f8135164a) (ReplayFast.packedGroup 6 0x1e543a28b0d12462c8454e8147105220945638b1b062a2d1c38c835512ea026c055884f149e063c45e4147817a248c69580bd03e22acc3ca874512462a74590839315b22c0c2ed8cdf12de22fc1a88a4f028e38cc06b848112fd051e05e863f168504861af835b06960d5c09081f1191e0d2c0908a9d0f7a2ba4099c0bd0c5a3aca090c357150a2b641a58a9d06be293c055835b158e2bdc3ca8b21073a174c720410b8f2a2c82079c329073a174c4854095954a031453b408b955e0d5454040698dae25fa001c121012a000c318881300d202f45d380ff090a042c04580f2824302540018631102601a405e8ba701fe121459f80f2821702543cb800300d202542428631017a1e547bb881301fe3c6409081330ffe362c0ef85c509721e6c68f810a826702543cb8069012a1214001863110261ffc05e8d8b0e6e2ab43858a9f0b8a12e45e1879b073a04ca090c003012a1e540ef8dde812b048404a8039028e237c58b4147812a04845d38075000618c43b381471ada1ffc15f8de50a2e146c0f681f2828f02540908ba711a9048604a80390006205c40d880d162e2b0c58e870b028e04840c98aaf08123e9c5888dc312e219dc4a18f231ed504860a381790006206c04a80750c620f9409f8120828f235401c8003101a2c7440b8b170e16206c561809509fe289c4f386310caa1d6440383cd0cb20ffc557838d1f4e25a44ba8851109e058453382c10836107c199836d06d6094c0b581471cf905b63858c9902da1a3a09dc52119ad025601c8095000618c4363813b03060e3c6b6418380720254363813b0116196209dc09500721b1c0018631102e206c4068b1715862c74385818302f20e3c08f8c15030204ec09e8b95155e247c15e8d211531060e46a80390006206c561880d163a205c58b870b00d2076c5578fa712ea213c4b8894312a225bc45f838d15aa02543638169144e26a431886550cb222d439b818314ce0b04696877504c63ad470a8c57184e108c0cf88930dfa136441e4263807240c20c1c407040e220c0a781831495076e01c8003101a2c7440b8b170e1602543638631027a100c0ed89711286201c39b8e310dfd08264b889510d7632d43718a6681e7000c31880f283e72e542cb906683db0ffc401412188fa04820c9c0030c62064a0edcc09070a0caa0c9c3ff20be145c28d84a11ed505c61c38e1703b502560018631012a03fc46a8d4f1ad903fe3ad87fe812b01cc0018631102e206c406809500722c7458b8ac30e1605e408f80ff155e3e9c15e89711532250c2028fab1ff20abc5888ffd1b2612e479540ff812a000c4068039163a205c58b870b10362b0c0348ad50c62100443880ff02e23514588896f12e22f6439b88bf12a2292c8029077070a299c7ba818398ae2a020bcc0030c62170424c86770ad505c6001863104c504ce68f8a6e8243000c3188b951e8a15aa04ac09511a903fe001863119aa30242e383850ff9025600186310129025e0d18e088117191c68840158eae3a5a001c0030f2e0052018c38d01fe3ed43ef401580d2000c05e80151d22000c03480bd0dbe12140458031167e005404b88030ffe1d3c0c183cd13aa37bc24c84b1202200fc3cd896514e1042e4c6873712ca2f0c5734097812e1fe40458003102200c459f8069090a02f400a8de71bde04cc09085c70b82047c0858faf0412176c6e3413380ea04cc7098fb71c0504ce36f847b12464042090c00310220054034808b1bde379c04b898d00622cfc03a8485017a04847098e03023e05e4835879b0f921f1c6b081171a52377c1b982bd120e23ea090c7370dbe204423d8451095a12e42d48e8b11b641ac60c8d291ee625c44a18f1f071239fc5b88a44812f000c0188015100e101c03a8069017a20cc6c64031812e000c0348485017a00c400a8be901e7003400580f2812f025c0018069017a00c43fc89a081e700247018f2b0012132c2674097800601a405e8031002a201c3ac8009001a002c36f803481171e5400140518f7a28fa001c03915fe01a456a80f3163a176c0288aaf000600c400a81331e4a35141e681ed172a3f9c25c84cd01162c440908097162e3fbc56183e5178a0e3447480d906060c1c4ba89151496129c427819b1cd2107c19982b514ce0784121409793823e22045c133000601440f68fe709922e5406180151e4a35141e68075007203cc58e806915aa2bfc018827706c60fd458b8a991f1225bc463808b0d0e084435c836903e640c4533831705fd022e034803915aa03cc57f8b1d002a000c099805103da3f9c264807504ee0d8c58b8f8912e624ac4b8894312de241c499870b1e4a35141fa84b90ad615d45ca83cd09fe176c5578a2713ce26a45848f35201e166c381873f0116025c525825504a2170430681451c7e064c33486630ed214940b88f6d0bd60b9c0b684d283db000c23e8133807201440348ad515fe000c01880150d8e0e3c6a2873704ca2a641ca80e1172a15b41d381210ec21d9c7f79023158604cc5848479091e380c350813b0bee0de2099c06901e600e457f8ad5163a176c0288aaf178a25cc495897112860e340b48a2713ce000c00a903716e2094c25c83c10b7a171452581ed0266066c02e866909ae14045a542658006005401880390d8e0e3c6a2873715fe01a456a80f3163a176c0288aaf04ca)))) (q (q (ReplayFast.packedGroup 6 0x133616883f7087d132e3878a608967126440044b18eaa417a253cc2d11ae129a10bc2170d6112a641187ea894f18ec00444a394ea372c30c80031509128614182da88ef18ec23b44998a3a03ba23bc63d001111d644588ce88e714640c4800880a70c9c029446d9d961f62235c7b7151d115e41d84571079119e3ff88011a2a062c00442f1873a0bc2227c34317e1103e03a8077081d11163cc8ad888831cdc749443797ae2e742c4441f97d6107c213c4030802002220fcbeb100641043258008882f3d8c209cbf31e6110462e68ecb1aa910364158e5c88130fe41fb8008876b109c1da43ed890e0ec62b58635041315bc133856a82f705ec33f40e3878a15e41d885750ade15ac307818907ca18b431a863707da002407183c9108e24d473b86db0e6e13cc7e9833b00722c5c5848ad5163e2bcc5338ac30e1225dc1048aaf1ec63cdc58e43c5878a399a1f6c57507623a642bc43e58daa0f265dc897e876312042bc43a78fb22c821cacb0d15f21854576438f9e62174c652407187da0022037c6b3081a1d8a036c06d00e201bc0044381a07a0fb421e436986ba16743e9436195aa174c579423f8ea61d4400441fd935615ca04ac98d0bfa02542e68e8082c311fc6d141418d762fbc1b08b5317ce28340a0840701b60c2c5e38347069a200411f8003102620240b0837306f20e040fe83890b9a15fc1b44389948a1b2c519438195f21b2c52f437995da1b2c52e43698c220da44b7897112e622fc4a8892b0cc2198c3b4876d033628dc5228a33073a26b21b9cb0b0d9629a21b4c1771c6905865788ae314fe292457e8b190afe18440cd85cd1f4905061b48141040e05844d3800886d32c5c58386cd06d229940048207134d0da6366816114c90d8635d8f6686af206c64442dd8c92192c24080b7001109ee13d82dc86ab0cfc6f94341902e18dc4024333958e000c55c431b880a101c18d80088657223c4b441b7807e37f406c8c1f02fe06da18fc64b0c920022181c8290fa50c0662b835115110bfe203800885ab0b8c1c382e90b963fac60242d38602200428e8802859f2b2c7108ada859307046ad4197807e30ea0bbc7191aa9031e271854481071ce483b40378b922e8a004c00918dd003616c86f31a69002e094819107a61894063819702ed0026005800d001200dc04182c916fa27f2164c8dd058b16640058c78857f168c15f42c397ae2f6c66042bf8dde3c2a159c0b5136109f60b3860a84ef2b642ed8b2084cf15a40c4897e84cb1664131c4810dbe15ac5dc897f031215ba120d0151b6d085e80186b4837338cc72380d7037100d65988487040e1b5c206822f1ffa00d46908ffb1de906c633e868302c606c2108c51b0969081626187470df907ce41485a3204907c65098003145d07be30c8611153a000c54741e59d7e3cea046c38b0119078656e8ae70b9a2b6a0efc44b1e9d076e6d68a9a838b365459041a995da1c3c57a4193947e2b7465d8ab6831f2b142e98ab481f30a9461c4087810e03e20c1c7b515b905be31b867c82cb3c1467a837c8227075436587191d7d03ee45f8c5715b103a6222847281bb352c57a8b010b922b5a05ccdfd061a0c2c31c8635011102d63708922815f07142674097831203ba049cbef16620fcc5b54069807e0d640f982d902de312c65c8083034601a4145827d05123dec78b83f90b3634aa034c03f00d20b641ac816f1972080404981a3189607cc02e81ef015e17dc23d8465096202d404b8441030e059408940b58efe0842057c359015e060a049c05900b614dc0f7846b0e4e3384258406980d216a42cd8093016a2f9432c40b583be01a2058c359007e0e04124406981260d6401f8119185602d45b680b1034603ec0c9818f035203a406e80e90326024c5b681a3007e0d6408c80b90dc601a40f9800d1449037606e8f49096614f427882d500b903a6049803f06b2046405880fb16da068c0c9818f035203a401b41a98ae211e4164419381f6024c60d8193016a00fc371847f096a14b402e81e505a632e20c9c2e30e8a235207dc093007e03ec6dc86e30dea21e45fb84a481f7024c5b681a3007e0d6408c80b1185603bc0c7897d007e024c5b681a3185603ea0c7c1e10482002a07dc56f01df1934001865081d3003423d8be10cbd033e324856a816b0d6405a81a91af5024e04986f5019e03a406c84a481d3033c04980dd8dea2352069c00310f1024e04980d7019e035432f4093819e07c404980ef0f36034c72a847d11a9034e0f880ef019e0d6401f82cd197209240f08203031e034c23c85691b21024e06781f106b200fc05c80b1016a03ec0c9809301ba12cc23b84791caa03a416687d08327004c0f087a5183a002c0c9847d14490376049846120a6017416981da819f07c41ac803f0dc607cc0678e5508fe03bc25a80b10a222fbc5f380e8819f1b8c1ac803f01ba07c40678187034601b46bd847b016a12d425984f120a63b7c02e41f18b52166c0f88bd483e70814166824883e3077c2cd85a918e619620efc59b0b5223520edc1db049210dc183821683b701dc03982cd0492022421b40ef86b200fc6bd84b5096606a4278905301de01720c7c21700ee01cc0c74193806603a40f081ff048d063e245801101d1060e06781a31ab905e6288851d0d05051e09087d315b202f40f887971566) (q (ReplayFast.packedGroup 6 0x35c242dc7d5066a1fdc2bd8f810352000c6ea43f987f209b2426c7071abe211c759484b847e16e406f4847905618d431c883b847e0024168878a90670d2463543c98ade15ac06b83c8904708fc3c648098e1e2be23fec7170e1e267a3fbc70f15bd0ce63878ace866b0cd419c898d201a1fa601c8e428fcb0fc41f98008866b1f945348ac5066a0c9c3f347e589961c3c55e8335064e40c219cc7e50fc6132c19683390fcf1d1472147e594d2293419c8e43065a1e6c54147e38e1e29123e8c47710090d8e40c874f0f12143c1b147cf8db614c43c447cd90321d3c4aa47c787660cec1f48bf116921eae3d58181001d1eae7a881810021144e0d3851289c3198433184e113351e165c783088f030e7479f420997ce12041048b42876312041d845bf8a7620ac07c823f1419129e3c085bf094d0c0e1a383028b7f1e041328d26863b1e5c3c287c70f021b643e68a390f562aa454f879515621e6455085bf1406270c1ce8315063a316468283bb14aa25bc44e83b7120e2a9c5cf850d15451eae3c08a87060e1eaa3e6c7810f9a129e253826515451f363cc8aa10f8e2a7c3cd8a6f01561e5455885bf1a091f1e3e387810db21e6455085bf0f36209c0038a6f0fa61e5c645835d068e28e45438c7f118621341328f0715451f1e2cc8aa30f7a129a3d7c18701c916fe2df8799154116fe29f85bf0caa1e547a645bf954e1e042d187951562174c5528003156616fc2408eb08f57129c55147858f3629ba3c0caab13623c823b8c1af068a10fa325c6370ad518c60bb897112a2020a2adc3f5068610e2019c20d0065129e2ad8a870f2a1e5c3a28aa90c62204c253864b207e11dc4018b69080e1d54468464b953e2ac4556811314aa0d2c2d18d3a894f204c1a384a707ea3a5c15783088c631e6455087951562156c543864b0ba62a9405e87710f022a7c1a388290b4618c23b8ca870f322a843ca8ab10ba62a9405e80b50b8e156c41286d90ee20d342d387d28ee31b644128041057e168c29d8ed908fe19f407c817f11a1192e3cc8aa10f2a2ac43a287970ab62a1c3b88a391e0e241c4b78c590c963b6c54f47718ab62a1c1a685a70ee22a7c3c088251c911e063ca8ab10f2e2aa43a28aad1e42044c55580b514a91dc64148f210c762aaa325ceff0fb1156e543877100722abc3ea87991e9a2a843cb8aa90e8a2a9c3258aa30ab62acc32787b314722aac32f80b5121a2e1c52a464b8f2e2aa43a287b50f722acc555800312ca02d45528a550bfa2a7c40a888d068e20047aa84ab0615156e00187450f321e6c32583f5145a2a7c3248c5912de241c726855a8c971e5c55487990f362cbc3c0830b0f9e1f242b6864b20311e060018aa501b203842ad88d1120e40fc4b781771559193e3cc834d060e167406c8df3017a15bc6fe85190316193a3bfc61f1f091dee36b809318e11dc6558879500722aba0dbc3490b3606da3b6c47710051d8e348868f039e115a3a9c0c51d9224621d8c59307611d1e2cb8dfc810f021c2a342d5882a0b52277c73b09dd077e00981de8e3b061460a42f186520bc20a3c003028d16ee03685ba82871af438e40bf800602fa09cc0031fb901b609c806c81bf037c03640b3816601b209fc13f00d900460088142801f003c0a140e5801e039239ac18f157103361aa80d91262101c2028089019a1c0623e859b0ae11b3631b88348d8f17247a346bf8156105a35ccaf51602184457346b5865200922c1c58315a119de6dd856a8ceb2b5c5658aa1147a2ad464b8acc84ef09dc581465f8bb6381a328cab315b2293c5358a85065a3b9a326c9e1186601b2323c5610caa1844323823a8173036405c464780062bc2306c12910b50c7618e860c8c8b0d3431d464186ba18ee2d486318dbe1f4a306c39d19b50eee5fe82e8860f0d342ce8dfd16660c1c4f0860c860f167459984891bfa062c60942ed85da0fcc35a83c9060e0eea306c91f0ad234822f7c18b1305034606885ef1635034601c8b1701a226c22fec5cd0bef0e7462c8bf5135903460688039162e1b7c05a850d0815034601c8b170dbe000c5788a650f2a1e5c3cc87450a1a2c645838ad315c6102c2e9896501a229246268ba11e0d034636f834d0616034406a84ab16a517ce13289b08bdf00e458b87b30f6a2c3c1328ae28abb1bd458d850d0ab909a647388eb115a219402482690c2e3a0a0f7ca9103de2a322f5c7990b9514362868be68b9702f400185c304ca02f22e1c0b51a5516fe3da8aa28b73121c35840ff90062fa407f85b7880600222d7c6370ffd044e5a3811312dd16ae2098c5888431084563432b865616d22c4c5d30049161e3248fe8826304c41c14583948e2bbc57d8f0d14f916061008b848ab72a945508a391e1a29ba1a9c0cd06a504d65628ab5026a2aea2acc4c32071153e2a78ac68aaf37142d9455386160c244f8800f042515462ff83bc8a9f1ed455b454180ea01cc3b2453d83aa00da03ccf6100f2005417f4099813201b203cc07908ee3f9229bc80103161ffa28fc00901de1d5c5b4451387f210f206dc15d06f900ce06d80328a1b166436f84811d22082628e820889e320544aa44ef8e121b2c65a894d127e3cd44a58b970fea2edc2d78c63007212ec3d0879b163912ee01c84bb09bf1d1454044d990060fe400444d780e637b2269c015094d) (ReplayFast.packedGroup 6 0x21ca3afc59d0b6e085439b875f14d61ef43878a528edb1e5c57c475f8ebe1b4c068876d0f2e410a3b6c1130e891dae3de8a8e8ebf1b4c20a87d50b6e1aac2ce82150e6e1c3e35b8f67141a1f242038f09100d1b4e2ce80d1042a1cdc3df86d30e1e16e43ca8ac50e8a02d481a86b10d663d9c5068a69173211ec10684070b76129a3a6c31b029d1c3e2db810a8dd3110469546d38f7e1ef44fc46cf90ca05b44c246b790023f343ff40318e1600c2355c79708161d12220c4410b3b03442db89b10b3919961948737073a066c3af8423079a1dac40386058c1e19922dcc8151f5116de39d80d083230f740c8875e842b1e5410a45ab865a27322cec7391629085606886e90dbe167410a86f50d761ce458a8b0514c6000c0bc8aef16ce05dc4b78933138a1d122cecb130e722c621dfce5b16250d461c98350850b1b8c1df416587ea0d140d7877108760a143a68308817702ec0b243338c221864199452f8fda09942a7451f8f3212121f2ce330b36035c1f2856a838b11dc0e244cb8b3a301a257c7b30226298a205cb21158e2c3458d811314d50ce606887b718f505e63cb84cb02f211dc3ad89b084830e141c9837b094d05e626582411026168c81280030f321e5440188d718860ac4004852f02f219f469281ad0082182c27b84ae8483090419c89b084831d143ca8799099616ac1588a190b46204c25389b10e9e1d6436f898d00121f4c20383130816259455b8a8d15922b9c4f482410156147a2d5c813100516761588dae8483296c57182c1048115fe38c8fa68997132c4d8451f9ac628fa200c8010ffe100423b44f58c0a14dc74b80088997204c4008fd90ffd11ce7de901888cf3d9c3e84395a0821db219cc81301fe1b4c23b42c581a2129c3f680671ba63f0c38c80c50f6a25bc68e8a5a83b71d540e2c5b7100502fe3ea80bf0072390c0e287e30e1e219a0e2c7d50072390c0ed82c5038a1e6419c85850af6202450c87f683b71f5401c8e4303b621c2108c2110ec9076e3ea80391c8602fc29f80bd0352174c0ed86ab072a02ac2d543958faa00e43f342b38c723282152cf5f0fb909e602c853909ee3be20edc7d50072390c3cd87d50072390c15287d50072390c16281c51cca02fc6af88270caa0acc25384f111b20fbc69c875504f2147c3fb8097030a33c43de81da858b1ecc16242a5854a202208cc0b302310c7641582d90a76321a162c0bf0b390a96387884c84f340242c38d9f058902fe3ea827903b6357c05f874f110502fe3ea827903b6220c6af87d50072390c36c870710221e241528809072a0c7405f8744872b204407f850f08cd0a966af87d50072390c36c870710221e2c152839487f3205c68a839588ee1ffa1b4c63519e50d8e31e83f883fb32bc2dc80df03f90cd636e82070d6d07f635b820f03f909e66af827902c31d440b0427986c61fdc6af86db0faa09e423d836884f309e43ea8d5f066a1fa44128644866b0e546af86db10120cd43cd834d1cca0c2c05f898307fa129a19ac7d50fd109e63ea87e304f21fa41b187f710121e6c7328799017e129c6af87d50672176c32f890712de1ed462c81c50f9a1aaa13cc3350082357c38387d50a7611cc01c8e431842168c412879900123c3c0bf827908dd11ce6af833500821f543f4853b0b4620943cc86ce872b0d8c3ea83351abe1b6c383839508e211fc23d84cb0d5613d43f18041140200e4721879b1cca15fc61085a30a7620943cc84730d9f3c3c5bc867c8aff030c3fb87d51012025c2bf8e03035218442e688e30ac913d606a84f512bd132e1ca847f06c61fdc3ea8d5f0db61c1c3f286cf10b6062426546cf8fee357c3ea8097099709b4367439586c61fdc3ea8d5f0db60da6358874f0d9d0d8e6af86db090232b41b180e110950d8e3ea84810ade16643f443358faa1c1c6af82a306961fa2151c207205e1b6c6979055030e002411f82a3132a02dc24b878c85671f5405f87e882e31e2c6be8764817f357c377865505c60acc05f86ab02e21f8c3ea833507261e6479e833882e3357c41387d5066a132c1b487f70d9e357c41383690fee1f543838003035221fc1b1883b0e9e416205fc7d505660cd426583930caa357c05f81a90b9a2e4c1dd896f12d2007413a81d5039222fc44789db14361c544368799067205c426285b30c1e362c1ca486d8faa0cd4433879905a902fe3ea8003038a1ed43db87f703b61e6405f459d8e1e2c1205fc4150caa0ce405f8f9f060e1f8a159c7d5056607143da87f710da1aac2ce85eb035121b63ea82b3038a357c378870705b2209c00387930f3215d429083390b96176c0d486151d290ace6af88110de21c1c15986ab11663d02159c7d5000606a42ce87f70f7a0acc0ed459d8b3a220419487e28b3b357c3ea859d10da0aa40ed881111071edc0e248819abe1bc42e683930b3231f43cc833901561f8c6b1886d0412354a43fc8090b9a39941c98e650776075454a48718f320ce2367c7b50389181e36c88110d9e1d3c6c58bbd0f12101c2878606909b357c38388710db2213442d48718faa2c1443887bb03b521c676d8d5e90db0edc15488110c9d219e58280eb0faa1eec3d989b5038a357c40885a91c91216e415823f1fea20ea426c84d1abe20ac383879b19521e6473287e3067207cc7d880230a76216c3c9831d085a))) (q (ReplayFast.packedGroup 6 0x2f6c5db8df915a61b6465481f3147a186c1968a58867304d44148023017a2f6c5db8351067237e47cb86d901a10ce609a8023017a2f6c1a88797176e0e4c7cc86d90dc2298474d80c51ba629145ec833886a30e4c189835b06ba0bac30d80ab0f2e291209ac023017a165c5ed8bb707261f541718367026a2ad41a88df915821b6441285a30fa60c4c17589b90156295c25a8a3a86a31e5c55e40238b2e2edc3ea80230e6a337a011cbb70b4e16745ed8bb707260d442db802306260d6c30d87970b7d186e1c982eb16f60b8c4dc8e051809008e5db859d06a20e4c3cb85bf1bf2008c5db839315a6174c64f45bf976e3cfc56745b7872632a436c80d1018a3cfc38c8ed286a32f6c5db835119521e5c36c8aed1bf22bc21a8cacb072629041a88e9b151e02d452e45a78faa037466f459d976e0e4c3d98ad11e7e2bba2cbcbb7168a1e5c05f4595976e20bc068458f8f6631d218bc317141600e43cc8a2689f72edc5d5447b8f6628ba18bcbb719be14fc5ed85db0ba6285c5098039144e02f423d80ab13e60c5c271c79714350c5e2d38bdb176e0b8c25a89f71372370418b8a0713fe1b7c18144b58dc20edc65480d10e32380223dc06300c2017c0238043008a0e4c1778797133e07542f589f688df000c4e941f784aa07da225c05b00ae182a222c1e71cad034e36880d288831b74069440b8a46184c33043bf8c2e1b1a1b9c0d90622083c1b9800887033f4c7c1830a86e7165c159431b8f662bba15fc7b314c502163cb808482230c6c0bb408594d62c343cd8a8502220214563879516421e6413b85f6810b0afc5358b0d0f362a140ea81111606293c19687950f322c840428ad88637329c4b742bfa01a03ea10ac4a703bf0e4c63e41ab834e0e02088c1df02221bbc07d411183562c542d18111060632ca0efc82501f506ae07d818f8dbe168c085853b201a1e5c62280410b7e11ec25b8e25179d044608885210b46042c0bc87990f361e543cb87450356085410481df0a3e1aac2db80d10f6a37545738adb14b61b2c38c873112b20e740c7427995ea2ae452e87191f7108563ca87450f2e1e643df80bd1a061c84055840b0772085458c8a69077e40d41b982c10eee014c4a64215873a08545328b0715e2075479f8bf505e108561ce84af160a29845d28aed0e821b1479f87290eed06ae0bc85a30fa60d3449485a30fa60d340bc81aa84030dec1fe83fb0011077e16286aa822304442d187d302f2042482881ab02f224a2084c5a3096e12d422581088223168c3e98179022212dc828892902f2168c0d5c2091a55044602c85a30fa6042c0bc84f71df20d3407d8d99076234aa085c6ef104a14ec100810b00b613e4822410b84021e6408585a30dde20943e9853b03be3b6433e8111034a06ac6dc82bf0012112c610872708dd077e10085a30dde20943e9810b069a05e43cb8e2503be24a2100c7990216168c37788250fa614ec3ca8f8b1e1e044434286830a321e5c100827901f20024319821484f31bbc412853b0b461f4c0858f0f02221a1410087970f321e5405e82158c16015c78890448403016c27d9044821714ec41286ef0b46010415f84b7089609e4084c7970f3211ba07dc79506361e6c542810912de24cc58d80fb03e6085453540fb8f362a1410080fb15d234ac05a87b9162903ee3cc831b0f362a14084896f126603ec085859516363b0c53586f5024202e4104892881f72c6c5908a851266293c3cb8b0d1d8629ac0f98ac7073a03ea18dc799063629ac37a8b030f362a14590810912e624ac4b7890715b217ac57b8f0d149e16a4208819795d21c347ab84530a42065a208c5a90412193c494431b8f362a1458d810912de24cc10acec302150426084844482171e5c586410982162c6c38587d50a7e1f642e98af7090a1e6c2c74033888216dc019817915d21ef401981790b6e085454e8109068e3e62084c03302f216dc084859d06360e9e3cd8a84863705e454e87d5016a08063cb840a821316dc0198179021500ce220803302121e545734109806611042db8ae90b3a085439b87d102121c3c54641098f3611040198ab70212296c0688a7502261e5c56f4109888200cc55b8add0b6e2ba40018adb0b9a03442ce82150e6e0c6c2d4835f007e04243a282df0d622834682820108f63f14750431b956e2ba451f879b15ba000c56d85cd14ea20bc4b989751256213c33240338636167401980b50dd10c6e10a859d00660c6c36980d1074e08542ce8033033a1cdc3e89068874f1d1400187991a960674171882f12de25cc483892b0f7a2a3c5458fa10aee15147ab85a9007e114c29084b6863700cc2ce82151b5227740cec31b165900ce369859d042a1cdc3af816b006636a43e88aba82d71c2c0684033842a16dc068859d08821b4c3af87710fce1f5439b873f0e7a1e6438789ef145e2b1c13b83a715b21b0c4b7896912e632f449989071226223c49584530a8e05ac24284110c36217c44a80330a4219a40a6819d01d61e6c3284033868e40445b9847b0fca3f4c184830b00660022208c3470cc214848088b7308e21f946f0856482d732f451789ef0e7a1cfc39b87e31b7e10447ab84e30b6a198c2628769011e05240b586ce8fcf1d7c2ce85b7042a1cdc3de8a9d0fa22a223f1caf715721f4640a86b68ee31cdc5358a570b72) (q (ReplayFast.packedGroup 6 0x9ea03ec81b035e13345e8407b8c6a18e4004402f98620022016c23f046500ae37184810b360f22014c07d005600bc09089cf0052243c01689d70f32272c2bb807a805b04844e78179025d00a607c89df0dbe04844e78029005621ec01689c7026a07cc3cd85a30f3232a44db89bb0606272c4d9895b015615ec07a4135805a271c48180f913be275c09a80030f3620544e989bb0f32272c7868641136504d609089cf025f1ed44f7402d8242273c01687bd137d00b620a896901f2277c01687950f3602d44f589bb02161e5c5a289e30e32276a016c9d70e8a1e644e588a112d2240c09089cf01f2277c01680290f2e276c05a8795136e27ac11185db173e1a24295407b8aca1ed403d846f13dd048607c826513bd03e603e86a30f6626c44f74081868a0fd46f9407f8c92234a03ec03913cd01ee3118611000e05e44eb40638daa0822030c6db01f1017e2518a78808f1e5457940458bc2373201ec04300323a9401e404380fe017c030804500c6010c0238c7500f61ee4507407b8072289c3cc8a0b0072289c03f80bd142604bc50b85c900f6281c03e80810f2a1d14515839d18b204844b98a2f12561814263412f8072289c02f8061008a018c021804700fe051c63a407b8072289c03d89f706b604bc5178815178104be02f8061008a018c02180470b1e01fe03f8039144e01ec4fb80b5026901fe01c8a27025e28bc01c8a2700f627dc370807f046b204407dc74f0d6d01fe5118039144e28bc03d89f70dc201fc0ce8be701f627fa03fc039144e05e450b800300fe020439b870b0eea25345db8799190107f624083e483e314cc6bf867c838b14cc004404b8de614ec6898477001a0c7416c87550012069c289804b0d01065e40b83f91a2a1d540e2414b891e15ca090c07d010218542e68ea90fb901ee03d8a2700be018402280630086011c09087ad18e901ee097805f00c201140318043008e048463a807b028f05e423d407b80be018402280630086011c0908c7508f6285c3f681f10b9a01ec511805f00c201140318043008e048463a86c501021e5c4cf871912b200cc03dc05f00c201140318043008e048463a821900f601f40a38a070f2e1d143cd8799133e282c05e81d50d82284c2e9900d13e60cb405582e1010e228c2ba8bdb1f3631fc1a389fe828f1d141ce83271fb6236c5db84150faa048410c8c5902161e6405e80dc826b1edc4ff4121824200e45134121824204be3ca8a2a824304841328a0f13f6051c50b812f0269051e097821900fe02040c78a2300661dd44a789331d86138a09ac1350f32282a09ac5770bb63abc614412f80c6018402f804700861e5c3fe412180721e6c51340fb8f7a283a073cd770f55034e4c78662810b08d4003c0070b461e6407d8007010a2094090400781f6034c58180850f2a001c3cc8ad901ce0e9c3cc80d3010a1bc43ca8277000e2b1c5908c59082225cc495896f120e034c04286f10f32051c57b8ad90f2a2c840cb8b0281cf10843a240d38b32179404280b51cf103161a883c7046a00e4069835109f62c5c5db83c7018a04d43ea890510f208fc0738aff19fe2b541518a67045e390a073c0d306a213ec58b83c710f208fc4828bd5096a07f44d286b281a704d45db8351078e034c06283930fba139444b8ac307aa09d418b801d1806052c421888917b605a40738a4b06523b8c62b812f15aa16b43da8dbd15ca162c159890481cf04d45db8351078e039c57f8cff15aa1edc1518a9914ce2f54419887881cf01d41a883c701ce2f54482837310f1039e1e380d300e60d9c68d8187078e0d445ea8c0710f1034e1a884fb00722c5c0698135078e225c5db83930fba11042ce89190376039c0ea8b0917aa241443c86d105da37d22cec0d300720d441e383df15320d141ef8a99079a37cc5ea444186a213ec58b889717b60e4c3ea82e306ce05142ef814b1a9a2bfc1b68313105606bc1e68f0281cf04d45db80c504ea0e4c3ee84e5062e007472f40d389f6034401c8bb706a21f5407380c507261f7409a8707038e36f457f80d319fe2b5472b8e42854707543d18b0881cf0d4401c8a4b01ce0d441c9813503aa2c245ed8e9b0b39039e1a8803905461f54171836714ce1104415834301cd11061a88b2681a7034c22086eb161112d61a88135078e12d453386dd10f112d60ea8b090da221e2151c2a300720d444f384ff026a007418b8bb7072603143ee84e504ea16dc57985d71bc612d22dbc0d3017d0a8e299882b026a071c5db8393018a1f7438385c71afa1e2416b851d017e103462d86a081cf0b643f280e7063904d601c83c706a22c7c593835107262f6c1778135054616dc52580ab0b3b1e8c56a42a3878e0d4458f8bb7072603145ed87070b3a0ba418983270f66299c1518b108b6f0f1c1a8839317b604d42ce82e906262b0c5ea88790da2305c3f28df28b4f037c04c459d89f60342266c4cd08ed0f1e5db80c507261f74001835100720d843d180be81cf10e41e380e68b2f279c4d48b3c87ef20043ff83f708ed0d8e1b1885a896b0d444d489e7062e225c48c8c0304a6049c30643518f2e04d2090c6f102421f4a19ccbb90bdd04d65db80bf0189008e3cc8bb7004604d419c8cff0ed90ce65db868700460e4c3b7413580462edc1c98ed30d0e1dba011c3391da60ce409a8023017a) (ReplayFast.packedGroup 6 0x2b5c35c8f2d15cd05d60bc8b0100061e6413280dd15ae1ae45738175149a1ef454d879b15063cb456283470b720fd43ac8215100505d60fd8d630f2e18ec3cd86b706ba1d3c0ba4215812e0c2a0fdc6df136105d601987ca81ff3b4421d40e9963a2c5c588873918cd017e3cb879b01d2183c10a80ff000e205469c84a703f61c2c01980030f32352c66a897112861bfc1288253008e1bf42d884bf098625a4428896f117e372420a805f180605d40a982fd0606232470b8274842b1e6410a87ed1b7e16b4242879b094e017c1c987970ede02fc2e5842b12de25c44b482690f6a1fcc3f78dd903aa24cc45f894310a2265c56e82e70ea61bf4727869505de187c047825509b6111c1b74215800e183c4c440ff885607ec3f68dbf0bd609a436580330f6a265c56e861f02aa1e646ec40e981fe08546df881103f603a41348047044600cc38587971bba34b44a68bb7127e330c3ec41fb860a2bf20f7c15b0f5503a610a80e90f2e3772074c1ef0492086410a804701fe36fc40882230f36034402f87190d7a2d1c1ce896f12e21d0c499893b12a233345e68503039e1ee456e8617062e23c407487bb049207ec01986a883df1e6c10a8dbf01fe20440688223008e017c417896f117e09e40f7831517163aec4fa897112860e7438580330f7a1bf463384bf098a09ac0dd829b05771e64564429b814a02b42bb42798dc2067210ac0031a5609e43cd821484f31e6405a830e842b1e6410a40ff8f321e6c14d80ff0c1e09e410ac2690446000c2428007094e3bf41ea87b51bb2265c56e8a751dd233fc30f861d06a20c9c10a82a51a4625bc46d82bb029a029432b825304aa241c1e4429b8bd6183c07f8279931236fa11dc2ff100503fe11d80ff1361092657d824915c109a652f824914b508ee3cb823b000e36fc01985eb0f6a1e6c52840ff8006011c01980ff094e09a4111860f10062fa417f81ef1f4e0af44b885b1053503fe28f860f1b7e03fc827426984d21c2c57e42698e160c12124c6190c22001c0018046848f1ee457d424190061ffc3aa8408845b0d0c103822c83531ce46c986ff1c221dcc134845c823300fc1a481a900ba28a423181db03fe257c08c41db848e0a0c12441a988d214b425b40f19b72025c077817f0235025636d874f00c203c2023c0470e8a06a40198af10f2e2bb418d81790faa0de41678a5d05c63b0c13c892f16ae24f44b88b75012a302412683ef048106a61bc82cf14ba1e5c576879515ea1e6c53b81db157206a45ef41db8f3629dc1678a5d201a2904196879715da07543ca8af5063620441bc89c5127223145bd84a703b61f34302860c86f31e5c167837915e20c6c52e8aed10221aec36080fb15dd011e0238af486b71c642268df8835723d4299853903560022073c34717e20fa40738336808f1efc023431b800e186c3d9826515dd0b3e3ca835b15de1e6416780dd02f20c6a1adc799059e03740bc8648859f0b3c3cc8aca863711ac00342cf86b629046b1835b14820b3c578881106362bbc01585c286370b3c57888110c910b3e3ca8af506362bac1ad8a410f2e2bb429f87190aba2bbc3d98007102a2ae43a2852b12de24cc4838bcd199a12d442482cf036e2a3a2aec35b148215740158ada8abb02d43b5446b816a11aa1adc35b0f3629da2a6c7b5000d0d6e1ad858515d60c6e0bc80070f6e2a3c05a831a86b71e541ad896f15ea1e5c2ce435b8f2a2bd432383a50c460d6c055879715da24cc4838f071c96153456d821b0dea14345e08aef102a209c5e6855c8c8f1e5457a86230c8e0c6454780b515de1f744b789071e0e2b6c83988150c931ecc0034647815638e2311c0ab15723dc47ce461b9bae001a0f4c97903d1076e25388d903b61ffa306ca8f0f762bba302c3ff1002147481f8ef10312061467845ef80ee01cc07741fb862e227c0fd404f8eb6013a254c3bd0951099e7238cf317121b6c3a8826683c3094c128852880632a3455b8ae714b607840184049809223aa2f0c6491671177e1ff8d8317d90c163238ae281330c1404c42ff880a0bfa2ebcc17047e3d9c00445bf832a13322dbc0331c5d167605f87d88b2f0364591901a8b1f20641fa88048af71c5c38a8274869f2bfc57287b10c22000c57943238646299c1a78a988aef0dcc13a4559860609d2021c0430b2d13860218dd0805300a402184e084d300a402182688a53010c01485588a27010c0148762811b010c04644378052010c21b4457808600a422b44fb808600a4728436f808600a41b744e58052010c71f416d8052010c0b6400180520002271c043132113360148043107112d602180291139054e021802902a5128e01480430a5111ee01480430e950556021802902a911be014804310c51106021901c884300a40218dda80ab00a40218054843700a4021821a8823010c70543e5805231da1e4c029008638a21e3c0291b650ede0148840874f00a441f4373805220da199c02900862cea18bc029008621a2181c04300522192170c02900862112151c0290086217a032c0290086019214fc04310c10126021804884f7010c42e4277808620f213ac04310b108ce014804318a5088e55d8333156d051e1db900d021504d63ab8340825f1694779412194ce2c2458e8e431622328c68740f9861a1ebc184402f9032161c01740f5853e))))) (q (q (q (ReplayFast.packedGroup 6 0x16ca078c72d0c0102e63cc80b881cf042c56940c1806234fa05cc1790062340a02ac0090c6a06c2028c1a501aa046a018c7970062168c0bc853f00a2209437787d300aa042c1a58d2b01ce014202ac6ef0a76051c0f98fb10212010431a863901e2387a028c051094e00c429f8179000e01540998047017207cc132874507263cfc068896f0f660afc4998b050d9609e205cc0310a7e0154099804702f21e6c02884a7000e3bf479f896f117e02e43d982651fe502e60288745006214fc02a8133008e05e42d1879b1dfa001c79f896f117e05fc1dc8c5701821edc1af80b91b2d05fe0bc8007005602d41808d9c80ab1f5401881790f3601440c182c5000d0146018853f090a01440bf8187105201520c3c03102f234aa0bfc03102f201440bf81838b8617920bfc0310faa14fc028817f01a2061c0c18744830f00c40bc854c83072b7c52d8113156d05fe24285a3028e14ec412879b021205fc33e86830362112c5b2816302fa3e8a0bfc5a3028e209437787d303061e6c24281790ca635c40bf8ccf04fa3b620c1c53b00ea06c46bf823d1b710426377853b031e3ec4622851906490146073805081e3042400484f91841039e018826502f224a42d186ef104a1f4c83983470215014601885a302f2001c028826502ea1edc6cb82b31961014601885a304c61d1429f8485008e174c0188179000e039c1dc8051160e17dc53240e7806220a429f848502f224a402ac34707d2039c185830907560eb43d58383054e3372028c4af12c500ce280850712b100c616787970f36091c05f82650062015400180470306176c29f8745190225bc4838fa11e1a0142018c6df0b52082412381870dbe16a411a803100660d7c01f80f1100e3fe43ac837705bd061e40a86408067060c12386df046a034402a80330f36176c3cb80bf14a216744b889510f7a294c5448d2d1525045e4088bbc80631e5c3cd8055048e000c0c185db0a7e1f5436f8265046a00cc05f80d1190225bc48380310c76358c1ae896514a100c636f85a9046a03441328003102a1fe43e486b10d6611fc044840302fa061c25381171aae00c404d8e2080ab091c1678055069a064c17e87fb0c750bf60c98055069a0b3c17e87c517720e0217ec2cf0c8a01520c9c2cf00aa0d3412381930eb20a5e17f83808327091c0c982cf2092091c16784071341064e403824680ab0b3c12380550326067614b831e8327091c167805501db064c076880683271d643ad815f001103b67ea82fe80ab1e6c0c185db048e0b3c17e805501da000c0238f3f01a205dc3cb8a1e81db1f64383860680ab091c17e8797059e091c02a80d110221d3c36c86b680ab060c2ed8973125614fc364805f032619842908663048e000c023896f120e151c4b4888f0b6a05242d98545088e136c229808f122624cc167805501da0c142b24055948a1c6436f819d071228cc02a8690860b11c436f819d20210bf61fa8347102a0b9e4018f0909650b3e4d8824684d7204430281ec848f14fc17e84a7090a011c3a2826b048e060c00385db0f660b9c1678f9f1e1a2afc483882712de32fc07342e7800e1ed43a2879704d6091c0c185db016a0b9c12380b5000e1ed429f82fd094e121402387450f2e060c1828dd5147e296c196853c860b09ac36c850c85fb1d1413582470306001c2ed8cff12de241c70387b5059e1b6417e850d147d0bf612381830bb61d140038cff12de241c703826b059e02d43da879705cf193c6ea8a5b0bee403429742cf800e1ecc3eb864f148d09ae1678183048e09ac4b789070e8a176c3ea8e0705ce193c132872085cf1e5c3cd80070bca02d416242cf8a7e060c123826b12d2223c0038485008e18542ed85b5023e16cc25c896f120e1e6c3a28f0d059e0d1c5f88edd07d224441c181c305ce193c4af85e508c23392173c0070f661ed40238f0d0a7e160c1328a3e859f0bec00387b50f2e1ecc73180470e8a1e6c3ea8831059e17f41738583016a28ca173c64f069a18ec2f242cf9476193c2a7426b8f2e09aa14dcb970fe909e638c8cd0825b023c0a4812c848f091c494426b8bb61672123c2651a5508665db859c83071e5c3cd853f04321b7c05e8af915f6352c5dd81830661086657c853f043202f457d8bbb066214fc6a5879b0307060c57e87190a7e29e453d824712de2d1c3f08abb072609aa123ca79126622fc6c48a5f20e6131c40a81b7063e37dc40e421983062bf457c87190a7e08646a58247187a16a4521879b0e4629e2135c269094d091e1328add0a9a2be40c18afd048e1e6c0ce8a7914be044c55d8347102a1f4a123c2651831086613281830faa000c003853f0431060e0c185990dde082457d83310f36060c29f86ef0b32082405e824716be290c6a5874504d6209c55d839d1a0109ae0c1853f0dde166410480bd1a961e5c57c874520e61f4c52f83470bee2aea123c6ef0b32082457d87bb15220d3432788110fa5060e56e82470dde060c11a8b0284d313c440a834703da3b745f8851d19d1092626284bf04a215da111c79500cd063e0f9818e82eb18d4518406780ce09940ba4219890a172c3cd82c480a71a4c2a18052842b01b41be41fb88f609d20bac1750f85019e0338175936207ec0ba85a90412106457341758f3629345418175102a2b140fd81791602000c3cc850d01ba) (ReplayFast.packedGroup 6 0x58e00383ff06160c44655901920be10c4366405987fe0e0c0ad8385009e0c4405e872702c6060c0c38179063e06fc3be80590d41061e05e804f02c6056c39383ff06160c442aa82af0542061c37281a98f1a1a8424f848d0add061e17981e88307065c1ff8311030605e415785ef20bd060e003819707fe0e0c08f83110006004c69081bf01fe01d40c2848b0efa1a8422987a316aa052a0bcc2130e9e0b1c368905f0a3209fc8154163800e056c3938197023e0e141ff830b0622055c19e82370692113c11586a10796114c06a89d105be052e00180471a961f744b78969120e223c2a28dc90b69035618f8059829615b2027c3ff0006013c0f7837a809f03541ff8003020201dc15582a720be3ce402c837d0852013c1fc85ef01be1e942b48ccf09a235ca027c00700060ffc06a810105563ce4153805906fa10a482f88350c6e001c02788d480b3000c1ff80d502020aac82f80771ea21eac02c84d102c617bc2b48d7282c70354001811f07fe0404153896b05563ce482f860f017a065c31b881b0f46280419f81078072001c0018047162e15f41b0832b181104160038c6c8203284412f80570f5503561ff800301b6097406a40db8a0a03fa06ac7a5049a041423b8f6920be096c00183ff04d225ac0b180d50202041c06d800882c70934082819708ee3da44a9905f0382096c05e8163000e000c1ff826912d60d94255815f04e61b5c2ef824504d6125c24d817a82c7001c085c0390351041600180bd020a417c39b810b01c200243aa8039000e36f458b8cd50e16339a085c00707fe000c134896b020a417c0f688d5000e1d3c255883503022f2a082c00307fe09a44b58189063e002424c80e5068a041408380c10dca36e207fc37b06360e0a06dc35f04d6036c0078bec81cf1a843d281e88183001c4008247100d02f6003865a81730d0403f87570011014601f86f30692000c29d85a508ee0144341867d096e058c27b810b0c1502d63a78b8c80cf001c4d48aaf0256049c1a8403181fe10fa011c3350661001e003802302f220540188183068e017e1fa82e71006005c18482af063d00c63cc80230be6088c0188d7480471e643ca8067006237643ca8376800f008c003879500ce00c415d4007800e039a011c007030609943ca836e800f061c00340178ffe3a5c18f4007802e001c3cc8378800f1a8c00b800701821e643ca80671a062884263834b20e61fec67c831e802f005c2f289b1002f001c06080b50f2a019c0188a20800f005c36c82350046001c00b879500ce00c43cd80c1094e1edc0c1879914e62ad46ec80c507aa0c1c46d81d2802f1e643ca806700621e6c01180c1094e1efc53980bd01ba2b4455a8bc512de22fc3d9835710220aa405c8a3d0652017c3cb801705a9017e3ca806700622ad4011879b14e602f406e80c1094e2f144b788bf0f7e2b443d983570552166402f42a98b5220443ca806700620304253879705523b5c56740b980ce0e24018849c80bf008c01880c1094e2ad45e28973125602e451e819b0d92017c331439d833216fa0f0c6ff03c21bf21c4c0670062008c06084a71dca19d2076c19d01d9039e3de818281731e54011806700621e645664023804602e40bc80070f6e02d40c14023844600c43cc80c1094e2ad452c879b14e605e4003802311b63a34073436f80ce00c43cc8d7881831e641b780c103061e5403380311af10dbe3cc836e8703073c1a8436f830e09940608d7503050d7e28e85110cfd09ae0b383ca84d3070c0f78d58822f35543ed8a79073a2aea060c7990f2a019c0188117156a09a406082651bb1045e060835f0f2a019c0188ed314b21d140898ad3022e1b64286836e81831e54033803104d6030455a426b8f2a019c01882691a0503063ca806700623b4c1af8a590e8a1efc0898ad3018209ac1ab40c18182019a08bc3ff022e09aa1bcc26515a10dde033803104ca340a1b7c067006237621afc79500ce00c41af80b51a050d7e1ff8b2d13610c560ca83dd08390ae6266831508460ae41cc855886bb129c5574357800e2c7a1a8c4c5097e15da087c73f20ad026606c8dfd0ae6121c2748df306223484087809900da26921a6c47d00110cd669e831e8663203c69e8be909b10a8e1518920836b06d46d0402f903200bc18f875718b900be40c8d41005d0c9626b831e8637056c007430f830a22ba182c46308a10c061fa880f175a06240a342fd8a760bde2c981b085bf1bb422240958a76205c04a42cf8f1619cc3c642c5840207be0f78382857f14ec372878884fb20ac13e83bd0bfe14e4395868108661e3a13ec82b04f209f445387831acd09f629c882b1fc612a43c382f684f320ac07887eb081a229a038c3eb00e1098e40d835711ae0fdc3ac800882171684379810a848f11dc41a418f83de0dea0a8c151031d08f640b84bc82673f945b182fe812f0ffc3aa8499012e061409941f38006011e023803915e506a62be80e882f706240bd41a580ca0f9a0c9c18300722a620c7c3c70ccd061e018822283071e643df8a8b006227e2047c5b50b66023c26284bf09f505fe10281a8828f12cc616413384fe33bc188411b99f61d3c5de83350a320bfa08cc4810be100762c981188033006400e82268233120436d8cad07da037c2b740b98172088a085c1190a6a0022084c4bf0ba2)) (q (ReplayFast.packedGroup 6 0x9ce01c812080f3202c03c426b82fa0ed2134c03902ad076e01f86e303b509962e2804684bb262c33e41db840e0a140ed8fd11a5d01463798535102e014212dc0d91291001e003832282b3001c0ac4247800e0d3a074c00701d1091600385968087001c0214237800e2d52071c00701c508d600383c48117001c0454231800e4182115c0071c85088e003871e8433001c68c4215800e15f2109c007164d07fe003890483df001c59541ed800e21e20f4c00710e9074e0038bd48383001c33d41bf800e2e0a0d2c0070af106760038d6a831f001c32c4187800e22920c1c0070e4905e60038eb482c7001c4f2415f800e27420adc00706c9055e0038a668297001c57f4121800e26a208bc0071585042e0038a98820f001c4164101800e2c7207fc007106903f60038ae481df001c59240e7800e2b5206ec0071495036e0038b10819f001c58440c1800e1bda05fc007165102ee00388791cd62412059c0070949025e23e82ff062101b60038aff163a2abc64b8a4a80b33e9c6aa8aa68007001c0018047069e2c746de85b2809f001c32d8039000e02fc00183ff00b202ec04b80db049a09a4059804f008e2c5c0608c69019e056403640cf88ee3da2060c007162e03042be873718cd02fe003800307fe016405d809704d225ac05987c7067e0bd40608bed0bbe060418f800903da146c0678593106902ee02c83ff000601dc16282a712d602fc05d833f05ea177a05dc007020e000c02c83ff00ee0b14155905f017e17bc40d86710cda0a9c4b5804f01661ea405d855f08a603741a4815901cd03760038107000601641ff8077058a0aac82f80bf0bde0a9c40d896b049a02cc2ef8365070a03bc06e865d01d103be3718490817703f405d40dd800e041c001805907fe01dc16282ab20be02fc2f7881b049a02cc08540bf800e000c02c83ff00ee0b1415382ab20be041c0598637106a31a401c81208167001c02c804f0006011c0cb80b30f8e1e9c06e80bf0eae417c30785ef01b200e458e8e4315fe2b0c5258ad51d9a249c66340bf87fe000c04b826912d60cfc17a8bed0bbe060418f84b1001102ce003805901de013c3d480bd016602fc3aa800901c2235205fc00700b2013c3d480bd016603bc08040b3817e065c1ff8003008e01dc0838757058a206482f824d04ba02cc2f7897101be15a44a1870309720c12077c19707fe000c3a7905f031206742f780ef012e09a46d340b3817e045a02cc039000e0ffc1888059040e299c0278e4316122c741078d211422047c00180b302b22c5c07f905f03da1cdc090881b1586041469687a7129a0d8410c4121800e2c5c02781590006011c03687c7106903fe003804f00b20ffc188820f1a42284408f8b1d1c8602cc58b820702b2000c023827f08ee0c7c03684990f8e0302059c0070006011c0cb874f15fe36f482f8d550c1e0caa02cc00707fe0c2c188804f000601640e18d5903fe0e0c07f838505ea1c740cb80bd00722c246de8a67150207540904059800e02cc1ff83111422084c22780590e3a0304004851b0a3a15cc46a40b3800e013c1ff830b0622000c03981070aaa055c15782a720be0dec1c1843105ea056c1b28ccf0f520044059814b0bde065c33686711652157c22980e78072039a0a5c00319a6164431b8f530c12124c2af410780e601dc1ff80031e72406415582c48203417c18f88d481cf001c58e8b090afa363a06ac007163a40dc5844097942204040c7405987fe013c185833d089e0c440ff80e7046208dc0cb80d504fe0c7c04b805901dd039e7888d6f20c50356003844f032e0ffc1858349067a0c441038313009e0d9c17d905f0e6e1d540048169017a00e42be80070006011c3f68b1d1612390c5888ac315fe36f452587db206e066c4b882a512860a6410281a480db001c58e8b0914ce2bfc5408d65166a271202cc50f0f19013e00380591dee0ffc0278311054e0b246ac8d6f17da047c18580bd0f461e94036819702f208dc1a4844f0d420f1422980d5029600e42be406d800e1e9402c8ef707fe013c1888d59054e097c1648d6f049a02f40368515089e042a036c0070f4601645f6811f07fe013c1888ef7054e02f4001804700da00243ac905f0c1e11dc6a585b5111625cc01c904a80db0ffc027831100b23bdc6ac82a704be016c0018075042a0c3c268905f0d5e35ca02cc3ff009e0c4402c81c3054e0dd4508405987fe013c185831100b201b40738d21040e083c083816300121e941878733086207b2073c06d00b20ffc1c1804f06160c4438e86990f4a1ccc227843120b6057c0b1847280db0164027806d01ce041e1ff830b06221ab41078f3908620302073c007009e01641ff806d046e0e0c0ad811f06160c4405e80030e3a03fc008821300ee0abc34d901909aa417c21888350c1e19b433984fd0f463bec083406d80b20ffc1c1815b009e0c2c18880bd00da055c103833d0692113c115871d0796030435080090a3a146c229857305be001c00185790072001c58b8361197a2b52036c00700b20ffc1c18385009e0c2c18880bd02c601b438e9019086200e458b8a6715862c443858d3080db0ffc027831102c60e0c690820f01ce0024232806c82c70ffc001807500ee03fc10987591772417a0afc3ff07060c44001815f01fe058c03b8eed0425057e38e815f16b9) (q (ReplayFast.packedGroup 6 0x1c1c11b822b07d220ac19b837b001e0b5c168825f1ab20224188843503022804004807b1721003e1f4882b087a06b40d3800f07d220ac21e81a7035a0a84713807719560aac188837f00223d42150c82b00121b946be42718da21a1c073854b08a61a8481881c705dd090618c80dc845307fc017818e80d701ac10cc36f02d640ca035c06b045607fc0598a05031d01ae01480b303fe01ac0c741b58c4e0c0a038c6d106c500a6014807106d506a61228dfe802f203c67583f5002e0a9c5c0412d8296331c08b40998b36036404c87010aaa1d8417f8806823316c4760812c809316cc2da84c508be052402440fb8b663a3c3314071805204641ab80fb00e1025e0f985c90c1e0c7c2da85b31d060a44094852880e307cc067814b0e0e1e943d190352062039c2e686e500e2071c04b8117042a3e7c1dd80dd205202cc189817901b20c2c186815705fe08a41228755092a1e3204bc02f205101c60f987a301ce052c2e686a108a6025c3ab9029005e0c7c08b8c591f3e25bc06e80b3120e01c42a240978f46025c40c824104e21e242878218812f1a8422981f301ce052c2e6811718b23e7c4b780dd205202cc48380d90a8a15d4038856f063e025c15081a881f704641ab81f30052033c0a587070f4a1e8c81a903101ce056c0b585cd0da21d3c07d8819022e08540c38c59077625bc0e389070d3d046601481192061056e11a81fd01dd0466014836b0052033c3f6811906ba056c3688125182e07fc2eb822301c201cc6908308815f09941a084ed015d004e0098c3f0646175a092c7ed03a50466014812501ce052c08c85db2069046601480cf02b61b5408c802902b60dac3f681d307ce07fa08cc15b0052033c36a81210296185408c81170fda06d409281ff03a6055c014815b01ce40d4176816b1bea0f140fd83719f0203720dac029036a0dae0b5903482330e1c08c406f840e01ba0dac029019e1fb40ad809303690c262dd8a11090e06040c2857281271b5c0e981ff0126081c2eb80e1177d06d60ad8029024a1fb40da80cf0f4a137c07387ed0ea207fc14dc1170fda052c14d835d044600d40e9429b87aa38743da80dd106603f20dacb8d03fd056e3f681ec824b00a43d180ce813337f42b683c1036902261f4837b1dba1a7421c8d590f8101c62ba8dfd01dd00a604481ed0d0e08ac09283770a7e022403881d300520aa411a402983a6052c2e483570c2a0d7438981210132240c5ce8b97111e249c2d985b503fe1be4261811f12ba045c3fa83db005102662e4854703fe38dc06e80ab07fd01c604481d30d0e08ac3d0868706de0ddc0fd822b024a0d74044870709be01c408b81ff0132037405d83f9038221f45ce8bdb053502ee60583fb041e056c184409983fe026406c83f907f602ea154ce3703fd01c641083af1c8e0aa411f8071066304f41be429b81560ca4662868d0a9108de4108b9a83f714fc0dc82348383052c06e886f01863032092c68706ee02241ab836f04561c4c388814b0536183c12386150c3e18743d084df03da0e5409288bf07ee07fa092c4df024223344a0812506d60dc41c881fa824b137c1b3853f0296048412982550666104413b8145015a0e440e0811f024a0d0413280430662110c02e84cf1fbe142c244872d046e061c71c439587be0fac085437186e21c1408f84b904c90a6e343822b06de02241bb839505360ffe3d084de87f30c8c10b8008876b17245a78cc685370a6c0e987371c8d0a6e0ff835703a60ed41ab829b11760fde71b83e381ba31341f0c93502ad0ed6389814b02420f841f183eb0b9238dc06e83b51e1a14a42ab43b58b920ed448d8e8287d71b6c1f3c5d701ef0c8c07b43c586260cb46f980dc877338dc06e43b5815a241c45f854b0d1a393a1d6c32d01b90a362ee828c872b02240f643898f66036a1bcc7b501f90dde343822b032b1e7c073418b833206542ac418789be07bc0bc8b8d02ad02361b58371011a04a4199411987aa04644bd87f50df61be41b584750b65046644b889904660daa044c68704560dbc044874f030e03f400a80b28113202c38388010a6e02240c590288113202c00a85870166022408c41878d0e0dbc3a781868317202c67d821f0bde062c1548008864b02042c7833b10320a94192437585fe1d647eb413386b61e84099436f81a21c240674365901a0e521b0c5451802331a099c35b0f4a00e41154015901604cc00a831e86bf0f4c094836c86b700e426f43558eaa163a1a9c31f01c2120a1a7c6db0f0905d60ba8008855b24c4156835485330a6403d87468237202c08d434b8b5a182a007c5ad001d00462d68010868f16b430140478b7a011a1a0c5c1008d0cd67158046827f04fc0234137826e011a09ec13d008d0cc62fa80468647190c023431b8c66011a187c62f008d0c1e3168046860b17b402342f58bd2011a179c5e7008d085e31f8046811f132402340138026121c10b401b8036023a00cc01909c50b9e34b851285bf1cec25d416d8d9605b216ac6cb06b5051e1fa814683230ca40c8424190320902097c12f0959059640d8164803f007c22b40698dc601a2000c01f00010b161f889bc85771b8c3a6422d8dc608b2025c81900950aa63a887ce854f0abc1a942a59032134a049c6d701250a66379853482eb164c0ba42858e9e3fda13fc80d09e9) (ReplayFast.packedGroup 6 0x1b5c1178035056201ba0b7c4270eb210020a6c391029a0baa0b3c015205105760948f788237001c193832902ae037408d811c828b0f44763413d85ce0cca09bc06902ad04ce0c586690cce173c13b80f082630a8c315411d8692076a086c58b0c6e043208cc159057602fa086c56d1d5615aa07cc7b306ad03c630b833281cb056406bccf303ba1d6c16e40b18022048437e82490dfd02861ae80110dfa04840f0806707160db203bc6f3048501760d1805c800f02cc03b800700d300ac0c7405b80d201d402d403f807e1bcc7ac828b049501de0c9810d0482137a039c1210606010c050827480d7008c059405d81ae166c5b6405b8de60b6403b8531104602c2026c0390023004410c40479fa604da014c2ff209900460358029009a011c0088593102e0acc0b780b90a660bfa008c01103d9011e0089028805b1ed404a83568023004402e822b005a04640f381570da21e9426f81790506016c383802900d603c403982c900ea071c0728101009a047470d80f90f460804023813101cd03e636880f9059d04c62c4835c823b00a4035805d045603e416341198e0e00a4035801100ba08ac01680f90da203c40398b8d05b614ec3c640f1847e2e347b380090a6612843c6402d80ba08ac035802d00ba08ac383810100221e9410a84df0da21a8403581170052046415b8ff7058e061c1ab820d091a03c43c6835d056a0f5406288db08350466035802901f31d3c09740f180e601ac1fe811881cb017411586d1009a004403580290e0e03943d286a10786013c1ab802d00e60ff407880f9195a0466184837881f312343578311091e05ea078c6d1171a0b1c7dd820a81cb0174115806b005a01ac008805d051201cc16480e505c604ca072c07507860f2c1118130805b1b44016405d805201ac03c812e809b01340b081ed005201340358707102e01e43aa82bf04550136014804d0cd619b4383805d0c6e01ec31c80e50c020b2c078878e81cb01ac072822a80bb013403580292052074c03c84770e9e08ac1078ff6809b01ac014804d00ba0d5a026c37900d600a4026822b00f2023e00e81ec80af121c228404d80d600a4383804d00ae007440f80790eca0afa02bc06b005200442c980730e8e207c29d81b0809b01ac0148057001201c402681ec80af00a4035805703da017640b823a80af01ac070816900e6023c01487070022015c02e81010b8e045c09080f9028a06840ae857b031a22141e6822306ea0d741ab838d178a11ec4b7897112d2241c45f8943172e214413887f506da04640da40f98da2015c02e81010d0e171c08b834b09ee1a843d29031038e0b2408e87470402037435a835c80af016c02b834b01f204d62c982b281f307cc072c07103d9023e09e802880e31b442eb404d85fe04d2008c181002200a44158071009a023c3838029105601c43f5822b0022069c0d7800f06ba03e43439031035e037441587eb020214ec33e8575063a055c1968f8103e607b2038c08f002200a4035807100f203940d3867904f203c611f81ec81cb00a4038860105ae01ac03c808f105610f43f280f103d901c6014806b0e0e08ac0728071025f00740e9405d85ea0c1402e40e584560044014806b0e0e40a4372882b0a761e4c168831d1822010415f82a50b260842047c011005220ac383808f01ca1544115853b0dca164c3c984330d050396035808f005200740728029105601ac38382a5025e0fc42128170825f0394035808f005220ac383812f0f121e2c29982d1085a04de0108008825f1c1c014806b054a03944158541026e0044035812f0011039637280e4825f0d540f640e5811e0044014882b04560ef429c8b40811f0044014882b0e0e0394299812f011e1a041158c1104d610cc1de8bfb04fa398428b84fc825f1c1c01480e502ce04bc3728551045504be299882b1afa1e2416c82d70a36017427b812e81e300a4299882b0e0e1d4407887890da208aa0c0c0e70052060409ec5fb0279060607380290022247209ec7a30455039603587e50022074c1369028811f20ac340843319d90046014806b0e0e0044115807903a620ac03d83f105a2023c33787ea811f01e41de85391cde07b2008c79d0dca01ac3838029105603940808011011e002409bc2d11a910396299851d0f11023e415863d0a820afa008c85b0672211c039831b030a06245d98d2109be1e8c78480111422345c073831306e20d72008c7a31a2e0692007c029105601ac38383e9046e08ac007801106620cdc1bd8137011e017416b82590356002428e8517008d023e1f4801106f60cc4415853903020024187808f008d004611b804f07d220ac81e853900220e0c09e80e514020c1c0e1804704be023c00440e58a7220ac1858311085a10bc12f80e50d01003e383823700d608ac014800f046e013c41581ad0ef61b9c16c82c502e106b681e8539105606b40e1825f00f62d0212fc2d1055e1e3a0e1d03d0a720fa44158edd062210bc19085670d0106b681e882b035a0b443728bf8835b40f429c8237009e20ac0d68681034e10cc15041ada07a0fa441580e5085a2fc42a9818901f31b4442d40e58a722fe43c784eb0da21d92008d03d0a720eac1f4882b0302097c00881c301f20c4421780e503121a020c0c2d105561e3a008c3ab04be01ec0e18681085e3b72007c02900d6)))) (q (q (ReplayFast.packedGroup 6 0xc4c03085750de601ac18e82d9034a00347a5828b1866262c0f887e48097005c01c80db09be033c029807902ae004c26f80110202039c0f985d30096085403b80ab2052037414c80b280f3004c008810112ce0e4c03c407785d62fd43f0400d85b200344158343010a01dc1018cab00f628c2035c03f063901860098039002e039c26f810100a607cc40b801100d6001c027835d07260e3c055806101b901ae40b806b002607cc0808eef00f3065c1ae406b815603740598061897a40a2029c01703d900fe16c8359007d00c61d285e3015a31f2011c3a303ae079200bc0170046005c0dc81d28047205c3a786db0b4a14ec03087910f1211dc143825c802f004c0c481f306b6065c00b80390202039c06e801106ba174c055839308261f8200bc8170e9e16bc0d24015860e3aca009c7a10f3a00e403580dd0046004c00a81ed0166005c8144023807201ac06e801300a6005403c880f04c6008c69e818f068a0fd40a381a3006101e601c806b00df037401b81fe80d700e40ca803909be014c0ab80cf002605640088c5080271e84009806f03d9004e00a82290026031c01bce3703a5004e3ea803901ba40d401c81950072137c029815703aa0cb4035814b002a08a401b81f303da004c0e9406b802a08a403c812f03d9017613380da8027058436d848112fe004c6568323066a02ba029c01500ba063c0e9902904c6014a02ec05d002a08a4043818080bb032c02e810f03d9017600a805d00d5032e00a80cb0046043e49a81fe819700540f680050165021e0178014810b069c1f9843e80bb0054675880f07ea200428e80531e4e1d8424c825b059a08940d9855a80a700541a18ceb0046081c18040478fca011a024c0d9009201745f0834c8093166c59940158f3a0052014c5c9081601241c38121021e00a2024c3bf02ba2144492403b836e40a2014ce39028a029429483c709ca010c0998455120e139a00cc5c90a8e19540908247016e012200ac0850f421e7c0148039003208d4077803b002a00f60dc80b28077052c07380ef046a033c08b835b01a200ec06d80bf007a253405981b702ae0b0408a403d81b6039c0778235022e0d6c5eb80b3036e014c0ab403b81a21614067811701da05c4015810b02ae05640ea82c1007a228c46d894d0442089c1ec81f90076214c00883030a46335a01ec1d505850066042803d003201be0b380b2807b00e40678019010a07cc014879f01ce045c3d0835b01a202fc059803d02f20ca413480dd0196249c4a681b70296172420583bf01b601bc09080fd048e2d342668114807b1e7c04281f30f420d6c01c8117019e00a40a58019017e02cc07385c90196228c46d89272052043c0a580d103e617242058117077e036c0378121099a021c01e827b01ba215c01d81b702ae0754113406f8e36116c838806e810f050c0eb83991a1500f62e4819b015600dc0438c8d03aa00f208ac0111f1d032e042879f03e61e841ad8039019e00a40a58019017e039c2e48b9d030a004421b4019810a00e408b87a106b6046c042802900721e7c3d0835b0032031e405821f0e9e14dc797401983e6052c07385c9019e045c063887d1146236c493894d019603b407e8247169a3cb400c80dd023a056200cc14b01a217242058117077e048407e82471e5a3d5c33180dd0a4a0e7408e815703aa089c00c822100760c0c14a8855073209da065c1f30296039c2e48117021e032c0ac818f005603740e0860f0259043e056839b1c71032e085814b01a207cc07385c908160efc067818f02420044140810f099a0ae4181819b003203740158156818f034435181f302961724067811702422e745ed818500de3c34725854501ba086c22c80c705f604740ab81590582110442a887711de03b401d80fd048e089c45088a9121e24ac1df840b01960452063c0cf04362f5c0088691015301a40ac4029810a02a40639029010a031c03c827f1e4e203431b84bd0052144417b40a981660214406836501520b4c0c78637099616ba054c80d02de0d9204cc1f30296036c068811702421ce4140818b03320e2c05480dd055a0c7c04c418b8b92062c4938925127e108430b81e0831717241df840b031502a62e48127051a02a4483886a8317078426681d881e3184c07840c784fe0d943ac82fe810b1e7404240b78bb2031a042c0b70072052c3cf80e7010a17241ab8615022e0e240e987a109be36ac15480dc81f7052c07385c9022e066c1da812d06c203ec04d892708a612e444c80570db612042da8cad023e169a042c08503d902ee0db8156810b00e404280b70f3e039c1ab821303a61e8426f818b10fa236c71b84df0296045c06e81c11d0e0fe405d835c8317033c0738bdb03720f8a0bdc71312d902160f6879d007202143da80fd03fe24d43d0817a816f07b405b8189825e07fa0c2c5d51e2502de3ce80b680a707540294171822e0ca40f7817901ba04740ab40b782e2074c01c811706ae0344067835d016e137c5cc81570426060649a81ec816f05c40e98039019e0d5c08b835d0b6e0344008821303da02dc0ab89770c1e3aca05bc14f016e103c27940b7890202dc03d8eb282e302140e987a103da05c40bdc0d10072045c06782df02ad05c624085931d661604371863900f60fb42b780b71ea2037c1558fad070501be22d8eb6806b) (q (ReplayFast.packedGroup 6 0x25a444785b502921e8c073829b0036055a007c03902960d5c03c861503fe074c0f6806d00e205a426f804b082a024c0ab807700de039c01881fb00f63f3c00786bf01b901ee02585cd09be04841ae819d018a00947c08ea712de249c0e884e1120e02da03cc1ff03a607b403680f700e101de3d1806d801a00bc036805504c6025402a8817016a04340c74055902e40a4059858b097a0acc05c83f5080a0152036c02f00bb074c04781fe80ab071402a404387d20dea017c0390296012c02881f30b9a137c067800d00ba16744b7897112d222fc4a18851111e01b40178117042a17f41dd8157039e035c00881f30096036c05982050d4a00f40d486ff16e20d7406e8253098a0574810804280db052c02581f30b9a0484123818f000616d401e835d16f6049c09581d7070100be036802f01c901b601780be80bb00e40a5804b00a207cc2e684df019e003402e8117042a31641dd896903ae073c447806d048e063c00185b5007a019a036c04b029607cc2e683bb03ae17f40ab80d70022012c0a581f30b9a31644b8894312de22fc49985fd02ae036c0598205035200f406e806d06ba40846b483d107a604f202ec0390296012c02881f30b9a137c067800d002216743ae896f12e225a449989511286223c668869102ae073c02e82472052063c00185b5004e019a02ec4df00221a440e78cd102ae1a3c025875d0a7e00bc06880d7002207cc09080db01661ce401e817f0dfe094c1ae40518072052c26f80cf009604841ab8051022e085402e80d103d21c645a3811312de25c44b9897502ae22fc4a8892b109e0c540ff81d313920ba441981d701ba066c6c380a70fe21fcc1ed83c702a23b3c2ba86bb0411017600681d304ce07b2028c1d3007201440f4805d021e056202ec0390096033c02880d10e32013c0f4835709be01dc1ae807902ae07540f2838500ba0fa47e7833706f6350c07a843c80f3033c0f4807706ba009c0ff4077809603444e6810f02ad01763db810a80a300e400680f900b9004e009805080df004c1a3406d802601b2001c013000501ae00980d480d3004c0744061802608aa02dc0130179014e00981be809f004c083404b80260402024c01301fd00fe00983c2802f004c397400d801a00e406784df01a2005c0f480bf007e001c00983130202039c0f985d3019e036c38c87d912de24cc4838bcd1b120b940ab90291e62012408b832901ba09143a381b6809315d41fa80490c9a08d423c864a807f0344009810101ce07cc2e980db0e32137c7ad87d912de24cc5e684b5011602cc01ec013009d005e0098039019e040400680d10e32005c073814b0bb61f644b7890709be00f40f98f0d01ba00fc08b811300b6055a01fc0130072005c0a580e7019e040400680d10e32176c3ec896f120e137c01e81f31e1a037401f80a90026040406e87190296176c3ec896f1e0204da01fc0130072005c0a580e7019e040400680d10e32176c3ec896f09be00f4639815702b23c0201ec0130072039c08080cf001a034400b814b09be00f408b8f9f022603740ab802b03a500f6006803d02b207fc49a81d2802f00fc003803909be003400b8159040e05c449a8c6903a5005e009803f000e003401c80d109be033c080804b002e0fd40278c7106ba055c0b285ab01b9005e009804b002e001a025c039001a05c426f403f802600e40678101001a034438c80e709be00fc0f985d30fb225bc48388bf00a6056413181170096037402dc11d00d1014e0098039019e040400680d10e32039c01f81f30ba61f644b7893309be3d6c34884b51392098c10a403f8d46003401c80d1007e05640b181ff03a6060c5c2404b8ba602ac178868b0a9500fe0098039019e040400680d10e32039c26f803d022e08545a381e512de24cc45f868f096a0baa01ec1ff0026005e01c80cf09be0034068801712de24cc0808719019e074c66883e0802f0d5c0ff801302021c646fc87db06ba0e141f4801706f624bc126893d1f29005e0098101004e27140ab400d801a00e426f8017000e00fc08b8179007a0ca40ab80dd036e40a43a78186807f004c00b800705f600e408080e7001a052c2ed84df0242105401f87ed03e6013c008835d07261f844b78969120e2144447865f01ba02041238003046610842da8507123204a414e8152807f07b400b8007007200de26f822d02ae0cb401b80dc802f004c01c810101ce00340a585db09be033c0908017022e085462c896f12e2241c4a18f9f01ba00f40f9803118fa0eec05284b5039e075c11c854506a203bc5b881b90d4a036a01ec0130072045c006814b0202137c07385db18b225bc7cf80dd126600440678357007a036c6c487b503fe055c0db80fc807b00e400684df0026045c0a5810101ce3e7c03740178072039c0068017046a03bc01f8081007900fe01c800d01ce005c11a80ef055207b200bc4df002e00fc059801303e60404027835d1f0203740409028807f07b400bc0130202052c2ed84df019e005c0f987cd00220d741c98f810fc203744b7803f117e26e40ab4017802e137a01fc22d007e016a00bc1ff002604040a585db019e16744b788bf03a60aa41f1400d8096001c01c801709be003408b81790652055c06e82992051003602583130072137c00b800d02ae0cb40f6807d01b90036415804b000e) (ReplayFast.packedGroup 6 0x340fe800680271e8c006c00b0026063a005c03900060d5c0f9800f01a2012c0008215022e137c0908007001600f41ae80c511b603b40a280fd0f46039c79f85d3006203cc4b7896903be009406e88bf10a2223c052826102ba055c1608df10392108c0068655033e224418183730c4213042d9400d8072039c26f804b06ba031449388db00060d5c0f9800f01a2000408b8007029605ac0ad8028801700e4001835703e6003c068804b0002045c26f8121000e033c38c8113168e055c4b78971117e250c00c80fd001a047401e80dd06ba002c62a81e10e6e0502006c03900060d5c01e80010072045c00780d109be012c0678b4712de085445f82eb05d2075c0e781c70072012c0008117001e034426f80cf168e0d744b4885100060d5c0f9803f12de24cc38c868f08a6026c4b88943005e003400b801b056a167c2af85f9051e093438180671cf5006e01c804b0002085408b800f01a2137c5a38975109e05144b4885100060d5c0f9815d12e225444b788bf0e32048469b84230ef21cf40a684dd0ab100660768006802700e4017800d00060d5c0818006800704941098039001e000400986bb01a2045c26f804b000e006400d81571c6e000c06e88db07ae0ec40a54019800e003c49a81588027084c00980190037001c00787ed0069006601c804b0002003c2db8104800700e40014013801e00e4068804b0002085408b84df000e003401780cf0b160da438c8113168e079401182b31392055c4b78975039e002404d8833126622fc427829101ba1a3c0c88d691dc6114c00f855f0666171c1798627006611b2003c0b3205200e40258001042a045c0f6835b03e6001c073878112de22fc00986370e8e315c06e4013801e000401c804b03da0d6c08b81f3000e039c3c0897112a225bc48380db01a2052c786816b01ba020c05d4007800200e408b81ed06b6001c0bc832902ae06a406e40078072036c00780d10096000410a81ed06b607cc02f81390c6e0d746ff80dd02d601a4029808b0e7209544b8809d014e250c05840038002045c26f804b001e1652000c00f0072000c00380010032006c639815702ca004a00dc1d3007600668148003000e000400281ec8003000c00380390032018c3bd801b00a2000c003803d082a00e426f800f01a2018c343805103e6006402e80eb0f4603bc0738003000e09840ab80fd048e052c02585cd02420d740298e951d4e25bc4b889690a4a148c483888f173e326c7988e4b0b6a16cc22382e5025200041f284e103ea093c0de4063803200e40a5800f0006001c068804b019e01440f9817712de24cc639800f01a2033c26f8ec302ad017600180ed000d01460e980190077000c0038039126a38dc00dc01302ad00668148003000e07b41fa8313007200640738df30072052c02581f30b9a000c00384df01ba3c34483803d12de067200cc7a30072052c0f690290072137c067800f01a207cc02580db022207540ab800d0006001c1fa83130c9a163400d803a8007014402e826300ba01440f9800f0072034426f804b029600bc2e6868702d635544b7896912e6241c447892b00be039c0ad8e07197a392c06e81fd048e000c00c8109098a0e8c00081cd0775017e3d1802e80bb014481480b3000a02cc01c80db00a207cc00780d109be0484025814b0b9a05ac01e8d5501161ce41ae897112d20e4c4a1842100d2364c102861704a6094412a84bf098a01ca028c03909be012c007805103a607fc0f6805d1c6e03743d180e7015605ac00a84170aea018a02ec1ed03fe074c028800f00720d5c06884df0096003406783690e321f9402e835d004e055c0ac81d519a207944978385127a0dec1268f9480bb033c068804b05aa08b40ab4051801e00e426f804b029601440f681d303fe01741ae8fcf01ba1e8c073865f120e25bc0b58c9c80bb074c0ff814b00960e4c3d180e71e7a0ee202ccd550fb2174c566403b975e19da01bc5d306561f62009c32f075a137a007c013001e001c01b8039022e061c26f832706521d3c0ab80dd1066074a01bc00f000e004c7e58039001e004c01b80068027003c00381ed06b600ec02c803902f2045c0ab83290026037202cc03b03da003c15280068077003c003835b00b200e40bc811702ae0ca401d80dc80b307b400780070626206402f405584aa0e9a00dc47908fa1f94630400f80da003c0f9835b0072004402a86a30e9e1b441428059031e00f4117818306ba006c40b846707ea025200dc04b0726052c12385cd0fbe25bc4b488bf111e0ba41758e830035016603a80558072003c1ad81f300da40a4059803d00b201dc40b863700aa01740384077807201b4007835b00b2037402580b3007a0d741c9801103e6052c2e687df12de241c703807680b302cc814823d007202cc8148081022e012c01e835d018a236c1c980db002204840f9814b00b227242e68e1912de25c44b48907117e250c10287a301ce38540f086a70e9202ec18b80a503ee309c1d383c90a52150c22440759ede003a038c07100e901de3d180e680df14ec17e806f02fa407a038c57505660bf202ec81907ea01c405c400f80ba003a03ac04b06ba137c06e8f8101cd01c60d3882b0a7601be31c8cca801f01b401c81d303fe07b402584df06ae052c038807500f2173430a800f022e085462c8c7d0776))) (q (ReplayFast.packedGroup 6 0x256426e8975000203f41ae80150841002601e818e8003001c01c80050022016c000800d0016033c240800f02b2005c06b858100361d643ad80e7063e00242e985730b3a32f47f0897108a633944a184b91e69003e026805b001a001401c82730022002c067801301ce174c2ce89591eb625bc4b884dd08b224cc4a889431eda338c5ba8f35052609bc00781bb09860d9c01e8257021622c4032829f076e032409180a30121003e02d8011001a013400782730072033c00980e70ba616744b789331eda002c4b8895119c609bc4a18b7505263d6c22c895909ba25d44b4856106ba108428182550032149c09888ff02e611ba00cc05b04e60034008861702a9002e00380050e6e002c033818f002f078c000400b801a00140008039009a016c00882730026039c06785d30b3a25bc49989750e7e1cf464c8f5b1eda116400580fd031e00f4031835d02ae05ec0e584a3006e00562b1862508de0cca005c039000e0014000801301ce1cdc005835d083e005402486371d65002e0068039009a016c00882730026039c06785d30b3a25bc499801702163d6c22c8c9912d2214439f873d0032045c00582bd079e0c5c09580550119006601c800500020064131814a8033004402d800d0072000400980e7019e174c2ce896f1266120448387370032037402e8f31051a027c0b68c8302ad0066006800100720014026805b002209cc00980e7019e174c2ce896f126612047ad84591eda32644b4888f12ea1cfc015859b02ae05ec0e584a3012e00dc2b880f1018611ba00bc00101da001200ac0050022013402d805f07de047c403860f006d00460f98004801f1fb4002c1ff0006001c026805b000200e400783570b6e004408b8015002e00fc1e6800501ce3d8c3da896901fa2e5c3fa861500d2052a002c0390022045c00a8017001e00140e940178072001c02d8273001a033c1ab85b702ae0564160906d09de34dc4a683db07ba0e7c1d0893f0a523cd2002c001009600fc0028489135e087200ac1d3000200e400980e70022045c1f080070002003402d8039019e0d5c2db906d129a2edc00a8f8902950046003804d00b6003401c8001019e003c1ab85b7004e00cc76e815717e20834008801301ce174c7b18c3512e2114c4a18f350f6a12e407e805701bd004600080070066003c76e820d07d200ec01780270026010c19b808901ea07ac09f804f1f663c74018400f8006003402d80070072003c1ae83570b6e033c008811707aa15fc1c6897112d201ac4a1885104aa094400580a0802300e41398001000e013402d800d06ba003c0e980cf06ae16dc0198047002613fc07385d31ec625c44b4894308421bfc79a86290c2a094c12884bf0a520b8449a8397120205642938730801f000c026805b000e003401c835d06ae16dc067801303a6003c08b83d50afe0e344b48bc3172e214425c836d189e047c3078264801f00e407380010072001c139800d00b600cc02382170032036406e84890ad615d406783570b6e005449a814b02b205547c485db19b21dfa002c0010072088c01f40018166000c81480070072016c006800102ae004406081e903e6033c38c80bf000a045c00785930082004c07385d30fb23d6c4b8845312a204ec25b4011801a00e402d8005022e07a40f980db019e1c64318814a800300e40f48001205200440148175080e0082008c40500a10006814805b001a001c01c8005019e1c6405f81e9001e008c0738235007a00041ae4005800640a4059801103da00d400780e100a6001401c800d00b6001c0ab80bf019e036c39c816b03da07cc0a585cd12b230d42908453046100460068007007202fc06780db0e7207b40598039000e016c006827302d607cc01e8035058a008c1ae80e101ce05d42e9814b00b205544b48617084100360688007800600340c78039001a042c3db83571ede001a006c00d00c2011400e805b007203f40038017022e004c07385d30fb225cc495802d000e00440e98025003d007601c8061000e005c36d8045002638dc00e848101ba017465680fb0c1e21bc61f80de80c300e400380611f960d5a030c7ed03a600cc0038161008d01160f981ff03e6074c1f58006801b00e40304007800e40a2005c05b071a0d7a003c1ed001a205c0038637016612f400540118072091c0a580dd02be32ea006c003016600e40f6803d06ba00340079028801b00e402d827303da004406d80cf0296001c00980e703e617343ec8971128608144b9892b12de241c08b876701ba00340cd828d008a0efc06981e111fa1d241814023805216340114007a05207b400380b280d3164c01482b320de05d2000c0990001019e08c800080c70aec000405f976a000202ec0e30001014e284800080a33dd4000404b97ca000201fc14f000100ee1d98000806b2fdc000403386760002018c2f9000100be1d4800080530cf40004025867e0002006c235001a0692011c0010bc20bfc6198f7506a60c2a00fc161052d006e00080d70056038a00cc00106760c345d9857307e6269200bc001040e0cf41a740138f4e0002007c0cd0001003631b881700dd002e09a82fc800f000440c83f518be2fdc19280e100fe32aa001c7a50003003c00080070072137c0b8800b031e00e4000801301ce137c005810b0096045c001835703e6174c68280ab01ba) (q (ReplayFast.packedGroup 1 0x2600280010012003401c804d00b60044139800b019e004c07385d30b3a25c44a18f35098625bc4998f6d12a2338c1378b75052606ec4b48f5b08b2) (ReplayFast.packedGroup 0 0x18007000a00040048067031d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476674 : (runProg 6 (evenMask 217) (s2476674,get4 s2476674 0) p2476674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h58 h59 h64 h100 h122
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476674 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3259 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z3986,Z928,Z928⟩,Z1575,Z2371⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3437,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z4060,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1780 100),Z2485⟩,⟨⟨Z559,Z3696,Z559,Z559⟩,⟨Z1353,Z4145,Z1353,Z1353⟩,(R u7 Z1962 7),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u71 Z723 71),Z3901,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1479 u89 89) u125 125),Z2233,Z2894⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3305,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z973,Z4004,Z973,Z973⟩,(R Z1612 u64 64),Z2393⟩,⟨⟨Z427,Z3508,Z427,Z427⟩,⟨(R u71 Z1142 71),Z4079,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1837 100),(R Z2590 u113 113)⟩,⟨⟨Z583,Z3754,Z583,Z583⟩,⟨Z1382,Z4167,Z1382,Z1382⟩,Z2011,Z2768⟩,⟨⟨Z769,Z3926,Z769,Z769⟩,Z1497,(R u100 Z2264 100),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨Z188,Z3325,Z188,Z188⟩,⟨Z998,Z4023,Z998,Z998⟩,Z1639,Z2420⟩,⟨⟨Z473,Z3568,Z473,Z473⟩,⟨Z1181,Z4098,Z1181,Z1181⟩,Z1863,Z2651⟩,⟨⟨(R Z627 u69 69),Z3805,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,Z2130,Z2811⟩,⟨⟨(R u65 Z824 65),Z3950,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,(R (R Z2325 u105 105) u125 125),(R u59 Z3061 59)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3378,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4041,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1720 100),(R Z2456 u64 64)⟩,⟨⟨Z519,Z3619,Z519,Z519⟩,⟨Z1214,Z4126,Z1214,Z1214⟩,(R u6 Z1921 6),Z2682⟩,⟨⟨(R u70 Z673 70),Z3863,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1423,Z2170,(R Z2855 u117 117)⟩,⟨⟨Z873,Z3968,Z873,Z873⟩,Z1549,Z2346,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3291,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3990,Z935,Z935⟩,Z1581,Z2379⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3446,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z4064,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,Z2553⟩,⟨⟨Z564,Z3712,Z564,Z564⟩,⟨(R (R Z1370 u89 89) u123 123),Z4150,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1978 7),(R u53 Z2754 53)⟩,⟨⟨(R u71 Z730 71),Z3907,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1483,Z2242,Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3309,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,Z4010,Z978,Z978⟩,Z1617,Z2398⟩,⟨⟨Z434,Z3514,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1843 100),(R Z2617 u49 49)⟩,⟨⟨Z596,Z3760,Z596,Z596⟩,Z1387,(R Z2034 u36 36),Z2792⟩,⟨⟨Z777,Z3933,Z777,Z777⟩,Z1508,(R u100 Z2269 100),(R u122 Z2998 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3333,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4028,Z1002,Z1002⟩,(R (R Z1661 u41 41) u49 49),Z2425⟩,⟨⟨Z486,Z3589,Z486,Z486⟩,⟨Z1191,Z4113,Z1191,Z1191⟩,Z1880,Z2658⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1409,(R (R Z2141 u41 41) u58 58),(R u53 Z2819 53)⟩,⟨⟨Z847,Z3954,Z847,Z847⟩,Z1532,Z2330,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3385,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1060 6),Z4046,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1730 100),(R Z2461 u64 64)⟩,⟨⟨Z526,Z3635,Z526,Z526⟩,⟨(R (R Z1291 u25 25) u58 58),Z4131,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1935 70),(R u100 Z2687 100)⟩,⟨⟨Z686,Z3873,Z686,Z686⟩,Z1431,Z2214,Z2865⟩,⟨⟨Z892,Z3974,Z892,Z892⟩,Z1561,Z2357,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3295,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z3996,Z945,Z945⟩,Z1585,Z2383⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3469,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1110,Z4069,Z1110,Z1110⟩,(R u100 Z1828 100),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z570,Z3718,Z570,Z570⟩,⟨(R (R Z1374 u89 89) u123 123),Z4155,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1994 71),(R u53 Z2759 53)⟩,⟨⟨Z745,Z3912,Z745,Z745⟩,Z1487,Z2253,Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3314,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,Z4014,Z982,Z982⟩,Z1626,Z2411⟩,⟨⟨Z450,Z3524,Z450,Z450⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1848 100),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z609,Z3776,Z609,Z609⟩,Z1391,(R u100 Z2043 100),(R Z2801 u117 117)⟩,⟨⟨Z786,Z3938,Z786,Z786⟩,Z1512,Z2291,(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3341,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u53 Z1013 53),Z4032,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R (R Z1687 u105 105) u113 113),Z2433⟩,⟨⟨Z503,Z3596,Z503,Z503⟩,⟨Z1198,Z4117,Z1198,Z1198⟩,(R (R Z1902 u69 69) u117 117),Z2674⟩,⟨⟨(R u6 Z651 6),Z3829,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1413,(R u122 Z2155 122),Z2838⟩,⟨⟨Z856,Z3960,Z856,Z856⟩,Z1536,Z2334,Z3096⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3405,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4050,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2467⟩,⟨⟨Z545,Z3645,Z545,Z545⟩,⟨(R Z1295 u58 58),Z4136,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1944 70),Z2691⟩,⟨⟨(R u7 Z701 7),Z3877,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1454 u25 25) u61 61),(R Z2221 u123 123),(R Z2880 u64 64)⟩,⟨⟨Z897,Z3978,Z897,Z897⟩,Z1565,Z2361,(R u59 Z3229 59)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3299,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z4000,Z951,Z951⟩,Z1608,Z2388⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3483,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1124 7),Z4074,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1833 100),(R u122 Z2578 122)⟩,⟨⟨Z577,Z3735,Z577,Z577⟩,⟨Z1378,Z4163,Z1378,Z1378⟩,(R u71 Z2002 71),Z2764⟩,⟨⟨Z755,Z3920,Z755,Z755⟩,Z1492,(R u100 Z2257 100),(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨Z987,Z4018,Z987,Z987⟩,Z1635,Z2415⟩,⟨⟨Z463,Z3550,Z463,Z463⟩,⟨Z1172,Z4093,Z1172,Z1172⟩,Z1852,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z618,Z3783,Z618,Z618⟩,Z1395,Z2051,(R u53 Z2807 53)⟩,⟨⟨Z792,Z3946,Z792,Z792⟩,Z1518,Z2311,(R u59 (R u57 Z3013 57) 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4037,Z1032,Z1032⟩,Z1701,Z2444⟩,⟨⟨Z510,Z3613,Z510,Z510⟩,⟨Z1207,Z4122,Z1207,Z1207⟩,(R u6 Z1909 6),Z2678⟩,⟨⟨(R u70 Z664 70),Z3859,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,Z2161,Z2849⟩,⟨⟨Z866,Z3964,Z866,Z866⟩,Z1540,Z2340,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3425,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1079,Z4055,Z1079,Z1079⟩,(R u100 Z1774 100),Z2476⟩,⟨⟨Z553,Z3670,Z553,Z553⟩,⟨(R Z1316 u89 89),Z4140,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1950 70),(R u53 Z2703 53)⟩,⟨⟨(R u71 Z714 71),Z3881,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1475 u89 89),Z2226,(R Z2885 u64 64)⟩,⟨⟨Z903,Z3982,Z903,Z903⟩,Z1570,Z2366,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3260 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z3987,Z929,Z929⟩,Z1576,Z2376⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3439,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z4061,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,Z2486⟩,⟨⟨Z560,Z3707,Z560,Z560⟩,⟨Z1354,Z4146,Z1354,Z1354⟩,(R u7 Z1967 7),(R (R u53 (R Z2725 u49 49) 53) u61 61)⟩,⟨⟨(R u71 Z726 71),Z3902,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1480 u89 89) u125 125),Z2235,Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3306,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z975,Z4007,Z975,Z975⟩,(R Z1613 u64 64),Z2394⟩,⟨⟨Z428,Z3509,Z428,Z428⟩,⟨(R u71 Z1144 71),Z4080,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1838 100),Z2594⟩,⟨⟨Z584,Z3756,Z584,Z584⟩,Z1384,Z2019,Z2771⟩,⟨⟨Z771,Z3927,Z771,Z771⟩,Z1499,(R u100 Z2266 100),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3327,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z4024,Z999,Z999⟩,Z1640,Z2421⟩,⟨⟨Z474,Z3569,Z474,Z474⟩,⟨Z1184,Z4099,Z1184,Z1184⟩,(R u53 Z1866 53),Z2652⟩,⟨⟨(R Z628 u69 69),Z3806,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1406,Z2132,Z2813⟩,⟨⟨(R u65 Z830 65),Z3951,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,(R (R Z2327 u105 105) u125 125),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3380,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4042,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u100 Z1721 100),(R Z2458 u64 64)⟩,⟨⟨Z521,Z3620,Z521,Z521⟩,⟨Z1269,Z4128,Z1269,Z1269⟩,(R u6 Z1923 6),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z674 70),Z3864,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1424,(R u59 Z2189 59),(R Z2856 u117 117)⟩,⟨⟨Z875,Z3971,Z875,Z875⟩,Z1550,Z2348,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3292,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3993,Z937,Z937⟩,Z1582,Z2380⟩,⟨⟨Z368,Z3454,Z368,Z368⟩,⟨(R u70 Z1102 70),Z4066,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1798,Z2557⟩,⟨⟨Z567,Z3713,Z567,Z567⟩,⟨(R (R Z1371 u89 89) u123 123),Z4151,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1988 71),(R u53 Z2755 53)⟩,⟨⟨(R u71 Z732 71),Z3908,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1484,Z2250,Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3310,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z979,Z4011,Z979,Z979⟩,Z1623,Z2407⟩,⟨⟨Z437,Z3515,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4084,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1844 100),Z2626⟩,⟨⟨Z599,Z3762,Z599,Z599⟩,Z1388,(R Z2037 u36 36),Z2793⟩,⟨⟨Z778,Z3934,Z778,Z778⟩,Z1509,Z2272,(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3335,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4029,Z1003,Z1003⟩,(R u65 Z1670 65),Z2427⟩,⟨⟨Z495,Z3591,Z495,Z495⟩,⟨Z1193,Z4114,Z1193,Z1193⟩,Z1883,Z2660⟩,⟨⟨(R u6 Z642 6),Z3826,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1410,(R (R Z2142 u41 41) u58 58),(R u53 Z2820 53)⟩,⟨⟨Z849,Z3957,Z849,Z849⟩,Z1533,Z2331,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3386,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4047,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1731 100),Z2463⟩,⟨⟨Z527,Z3641,Z527,Z527⟩,⟨(R (R Z1292 u25 25) u58 58),Z4132,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1938 70),Z2688⟩,⟨⟨(R u7 Z688 7),Z3874,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2217 u105 105) u123 123),Z2869⟩,⟨⟨Z894,Z3975,Z894,Z894⟩,Z1562,Z2358,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3296,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z3997,Z947,Z947⟩,Z1586,Z2384⟩,⟨⟨(R u65 Z396 65),Z3470,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4070,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1829 100),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z574,Z3719,Z574,Z574⟩,⟨Z1375,Z4156,Z1375,Z1375⟩,(R u71 Z1997 71),(R u53 Z2760 53)⟩,⟨⟨Z746,Z3914,Z746,Z746⟩,Z1488,(R u100 Z2254 100),Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3315,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,Z4015,Z983,Z983⟩,Z1627,Z2412⟩,⟨⟨Z451,Z3530,Z451,Z451⟩,⟨Z1158,Z4089,Z1158,Z1158⟩,(R u100 Z1849 100),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z610,Z3778,Z610,Z610⟩,Z1392,Z2045,(R Z2803 u117 117)⟩,⟨⟨Z787,Z3943,Z787,Z787⟩,Z1513,(R (R Z2297 u41 41) u61 61),(R u59 (R u57 Z3010 57) 59)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3351,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u53 Z1019 53),Z4033,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1693,Z2434⟩,⟨⟨Z504,Z3602,Z504,Z504⟩,⟨Z1200,Z4119,Z1200,Z1200⟩,(R (R Z1903 u69 69) u117 117),Z2675⟩,⟨⟨(R u6 Z653 6),Z3830,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1414,(R u122 Z2157 122),Z2839⟩,⟨⟨Z858,Z3961,Z858,Z858⟩,Z1537,Z2335,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3410,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4052,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1768 u36 36),Z2469⟩,⟨⟨Z550,Z3661,Z550,Z550⟩,⟨Z1306,Z4137,Z1306,Z1306⟩,(R u70 Z1946 70),(R u100 Z2692 100)⟩,⟨⟨(R u7 Z704 7),Z3878,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,(R (R Z2222 u105 105) u123 123),(R Z2881 u64 64)⟩,⟨⟨Z898,Z3979,Z898,Z898⟩,Z1566,Z2362,(R u59 Z3230 59)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3300,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z4001,Z952,Z952⟩,(R Z1609 u64 64),Z2389⟩,⟨⟨Z421,Z3491,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4075,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1834 100),(R u122 Z2581 122)⟩,⟨⟨Z578,Z3737,Z578,Z578⟩,⟨Z1379,Z4164,Z1379,Z1379⟩,(R u71 Z2003 71),Z2765⟩,⟨⟨Z758,Z3922,Z758,Z758⟩,Z1493,(R u100 Z2258 100),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3319,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z992,Z4019,Z992,Z992⟩,Z1636,Z2416⟩,⟨⟨Z468,Z3563,Z468,Z468⟩,⟨Z1174,Z4094,Z1174,Z1174⟩,Z1854,Z2647⟩,⟨⟨Z619,Z3787,Z619,Z619⟩,Z1402,(R u100 Z2054 100),(R u53 Z2808 53)⟩,⟨⟨(R u1 Z798 1),Z3947,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1519,Z2317,(R u59 (R u57 Z3014 57) 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4038,Z1035,Z1035⟩,Z1710,Z2446⟩,⟨⟨Z512,Z3615,Z512,Z512⟩,⟨Z1210,Z4123,Z1210,Z1210⟩,(R u6 Z1912 6),(R u100 Z2679 100)⟩,⟨⟨(R u70 Z667 70),Z3860,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,(R u122 Z2162 122),Z2850⟩,⟨⟨Z868,Z3965,Z868,Z868⟩,Z1543,Z2341,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3432,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z4056,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1775 100),Z2480⟩,⟨⟨Z554,Z3674,Z554,Z554⟩,⟨Z1322,Z4141,Z1322,Z1322⟩,(R u70 Z1951 70),(R u53 Z2704 53)⟩,⟨⟨(R u71 Z717 71),Z3882,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),Z2227,Z2887⟩,⟨⟨Z919,Z3983,Z919,Z919⟩,Z1571,Z2367,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3262 u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z3988,Z931,Z931⟩,Z1578,Z2377⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3441,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z4062,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2487⟩,⟨⟨Z561,Z3708,Z561,Z561⟩,⟨Z1356,Z4147,Z1356,Z1356⟩,(R u7 Z1968 7),(R (R u53 (R Z2726 u49 49) 53) u61 61)⟩,⟨⟨(R u71 Z727 71),Z3904,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2236,Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3307,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z976,Z4008,Z976,Z976⟩,Z1615,Z2395⟩,⟨⟨Z431,Z3510,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4081,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1839 100),(R u59 Z2599 59)⟩,⟨⟨Z586,Z3758,Z586,Z586⟩,Z1385,Z2025,Z2790⟩,⟨⟨Z772,Z3928,Z772,Z772⟩,Z1500,(R u100 Z2267 100),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3328,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z4025,Z1000,Z1000⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨Z478,Z3570,Z478,Z478⟩,⟨Z1186,Z4100,Z1186,Z1186⟩,(R u53 Z1869 53),Z2654⟩,⟨⟨Z633,Z3808,Z633,Z633⟩,Z1407,(R (R Z2138 u41 41) u58 58),(R u53 Z2817 53)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3952,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1530,(R (R Z2328 u105 105) u125 125),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3382,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4044,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u100 Z1722 100),(R Z2459 u64 64)⟩,⟨⟨Z522,Z3627,Z522,Z522⟩,⟨Z1283,Z4129,Z1283,Z1283⟩,(R u6 Z1925 6),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z676 70),Z3866,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1427,(R Z2192 u41 41),(R Z2858 u117 117)⟩,⟨⟨Z882,Z3972,Z882,Z882⟩,Z1559,Z2351,(R u122 Z3196 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3293,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z3994,Z939,Z939⟩,Z1583,Z2381⟩,⟨⟨(R u1 Z370 1),Z3456,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),Z4067,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1826 100),Z2560⟩,⟨⟨Z568,Z3715,Z568,Z568⟩,⟨(R (R Z1372 u89 89) u123 123),Z4152,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1991 71),(R u53 Z2757 53)⟩,⟨⟨Z735,Z3909,Z735,Z735⟩,Z1485,(R u100 Z2251 100),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3311,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z4012,Z980,Z980⟩,Z1624,Z2409⟩,⟨⟨Z440,Z3517,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4086,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1846 100),Z2627⟩,⟨⟨(R Z601 u5 5),Z3763,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,(R u100 Z2038 100),Z2794⟩,⟨⟨Z781,Z3936,Z781,Z781⟩,Z1510,Z2276,(R u59 (R u57 Z3001 57) 59)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3337,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4030,Z1004,Z1004⟩,(R u65 Z1673 65),Z2430⟩,⟨⟨Z500,Z3593,Z500,Z500⟩,⟨Z1194,Z4115,Z1194,Z1194⟩,Z1889,Z2662⟩,⟨⟨(R u6 Z644 6),Z3827,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1411,(R Z2143 u58 58),(R u53 Z2821 53)⟩,⟨⟨Z850,Z3958,Z850,Z850⟩,Z1534,Z2332,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3388,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),Z4048,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1733 100),Z2464⟩,⟨⟨Z528,Z3642,Z528,Z528⟩,⟨(R (R Z1293 u25 25) u58 58),Z4133,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1940 70),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z694 7),Z3875,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2219 u105 105) u123 123),Z2871⟩,⟨⟨Z895,Z3976,Z895,Z895⟩,Z1563,Z2359,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3297,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z949,Z3998,Z949,Z949⟩,Z1587,Z2385⟩,⟨⟨(R u65 Z399 65),Z3472,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4071,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1830 100),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z575,Z3722,Z575,Z575⟩,⟨Z1376,Z4157,Z1376,Z1376⟩,(R u71 Z1999 71),(R u53 Z2761 53)⟩,⟨⟨Z749,Z3918,Z749,Z749⟩,Z1490,Z2255,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3316,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z984,Z4016,Z984,Z984⟩,Z1630,Z2413⟩,⟨⟨Z459,Z3531,Z459,Z459⟩,⟨Z1163,Z4091,Z1163,Z1163⟩,(R u100 Z1850 100),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z613,Z3780,Z613,Z613⟩,Z1393,(R u100 Z2048 100),(R Z2804 u117 117)⟩,⟨⟨Z789,Z3944,Z789,Z789⟩,Z1514,(R (R Z2299 u41 41) u61 61),(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3352,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u53 Z1022 53),Z4034,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1698,Z2435⟩,⟨⟨Z506,Z3610,Z506,Z506⟩,⟨Z1202,Z4120,Z1202,Z1202⟩,(R (R Z1904 u69 69) u117 117),(R u100 Z2676 100)⟩,⟨⟨Z656,Z3832,Z656,Z656⟩,Z1415,(R u122 Z2159 122),Z2840⟩,⟨⟨Z860,Z3962,Z860,Z860⟩,Z1538,Z2336,Z3158⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3422,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4053,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1769 u36 36),Z2470⟩,⟨⟨Z551,Z3663,Z551,Z551⟩,⟨(R u122 Z1308 122),Z4138,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u70 Z1947 70),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z706 7),Z3879,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,Z2223,(R Z2883 u64 64)⟩,⟨⟨Z899,Z3980,Z899,Z899⟩,Z1567,Z2363,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3302,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z964,Z4002,Z964,Z964⟩,(R Z1610 u64 64),Z2390⟩,⟨⟨Z424,Z3496,Z424,Z424⟩,⟨(R u7 Z1130 7),Z4076,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1835 100),Z2583⟩,⟨⟨Z579,Z3739,Z579,Z579⟩,⟨Z1380,Z4165,Z1380,Z1380⟩,(R u71 Z2004 71),Z2766⟩,⟨⟨Z760,Z3924,Z760,Z760⟩,Z1494,Z2259,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3320,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z994,Z4021,Z994,Z994⟩,Z1637,Z2418⟩,⟨⟨Z469,Z3564,Z469,Z469⟩,⟨Z1176,Z4095,Z1176,Z1176⟩,Z1857,Z2648⟩,⟨⟨Z622,Z3801,Z622,Z622⟩,Z1403,Z2061,(R u53 Z2809 53)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3948,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1522,(R (R Z2323 u105 105) u125 125),(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3375,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z4039,Z1041,Z1041⟩,(R Z1715 u36 36),Z2450⟩,⟨⟨Z513,Z3616,Z513,Z513⟩,⟨Z1212,Z4124,Z1212,Z1212⟩,(R u6 Z1918 6),Z2680⟩,⟨⟨(R u70 Z668 70),Z3861,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1420,(R u122 Z2163 122),(R Z2853 u117 117)⟩,⟨⟨Z870,Z3966,Z870,Z870⟩,Z1544,Z2342,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3433,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z4057,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1777 100),Z2482⟩,⟨⟨Z556,Z3689,Z556,Z556⟩,⟨(R u59 Z1329 59),Z4143,(R u59 Z1329 59),(R u59 Z1329 59)⟩,Z1952,(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩,⟨⟨(R u71 Z720 71),Z3897,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1477 u89 89) u125 125),Z2229,Z2890⟩,⟨⟨Z925,Z3984,Z925,Z925⟩,Z1572,Z2368,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3263 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z3989,Z933,Z933⟩,Z1579,Z2378⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3445,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),Z4063,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,Z2541⟩,⟨⟨Z563,Z3710,Z563,Z563⟩,⟨Z1365,Z4149,Z1365,Z1365⟩,(R u7 Z1974 7),Z2753⟩,⟨⟨(R u71 Z729 71),Z3906,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1482,Z2239,Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3308,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z977,Z4009,Z977,Z977⟩,Z1616,Z2396⟩,⟨⟨Z433,Z3512,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4082,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1841 100),(R u59 Z2611 59)⟩,⟨⟨Z590,Z3759,Z590,Z590⟩,Z1386,(R Z2033 u36 36),Z2791⟩,⟨⟨Z775,Z3932,Z775,Z775⟩,Z1506,Z2268,(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3331,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z4026,Z1001,Z1001⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨Z481,Z3575,Z481,Z481⟩,⟨Z1190,Z4101,Z1190,Z1190⟩,(R Z1874 u5 5),Z2656⟩,⟨⟨(R u6 Z635 6),Z3809,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1408,(R (R Z2140 u41 41) u58 58),(R u53 Z2818 53)⟩,⟨⟨Z845,Z3953,Z845,Z845⟩,Z1531,Z2329,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3384,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z4045,Z1057,Z1057⟩,Z1725,(R Z2460 u64 64)⟩,⟨⟨Z525,Z3632,Z525,Z525⟩,⟨Z1286,Z4130,Z1286,Z1286⟩,Z1926,Z2686⟩,⟨⟨(R u70 Z679 70),Z3868,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2203,Z2859⟩,⟨⟨Z884,Z3973,Z884,Z884⟩,Z1560,Z2356,(R u122 Z3197 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3294,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3995,Z942,Z942⟩,Z1584,Z2382⟩,⟨⟨(R u1 Z373 1),Z3462,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,Z4068,Z1105,Z1105⟩,(R u100 Z1827 100),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z569,Z3716,Z569,Z569⟩,⟨(R Z1373 u123 123),Z4154,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1993 71),(R u53 Z2758 53)⟩,⟨⟨Z739,Z3910,Z739,Z739⟩,Z1486,Z2252,Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3312,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z981,Z4013,Z981,Z981⟩,Z1625,Z2410⟩,⟨⟨Z448,Z3519,Z448,Z448⟩,⟨(R u71 Z1155 71),Z4087,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1847 100),Z2639⟩,⟨⟨(R Z602 u5 5),Z3775,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,(R u100 Z2042 100),(R Z2800 u117 117)⟩,⟨⟨Z784,Z3937,Z784,Z784⟩,Z1511,Z2278,(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3339,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1009,Z4031,Z1009,Z1009⟩,(R u65 Z1679 65),Z2432⟩,⟨⟨Z501,Z3595,Z501,Z501⟩,⟨Z1196,Z4116,Z1196,Z1196⟩,(R (R Z1901 u69 69) u117 117),Z2665⟩,⟨⟨(R u6 Z648 6),Z3828,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1412,Z2154,Z2837⟩,⟨⟨Z854,Z3959,Z854,Z854⟩,Z1535,Z2333,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3390,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4049,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1744,Z2465⟩,⟨⟨Z540,Z3644,Z540,Z540⟩,⟨(R (R Z1294 u25 25) u58 58),Z4134,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1941 70),(R u100 Z2690 100)⟩,⟨⟨(R u7 Z700 7),Z3876,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2220 u105 105) u123 123),Z2878⟩,⟨⟨Z896,Z3977,Z896,Z896⟩,Z1564,Z2360,(R u59 Z3228 59)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3298,Z35,Z35⟩,⟨Z950,Z3999,Z950,Z950⟩,Z1592,Z2386⟩,⟨⟨(R u65 Z405 65),Z3477,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4073,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1832 100),(R Z2567 u58 58)⟩,⟨⟨Z576,Z3733,Z576,Z576⟩,⟨Z1377,Z4162,Z1377,Z1377⟩,(R u71 Z2000 71),(R u53 Z2762 53)⟩,⟨⟨Z751,Z3919,Z751,Z751⟩,Z1491,Z2256,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,Z4017,Z986,Z986⟩,Z1634,Z2414⟩,⟨⟨Z460,Z3545,Z460,Z460⟩,⟨Z1170,Z4092,Z1170,Z1170⟩,(R u100 Z1851 100),(R Z2645 u123 123)⟩,⟨⟨Z616,Z3782,Z616,Z616⟩,Z1394,(R u100 Z2049 100),Z2806⟩,⟨⟨Z790,Z3945,Z790,Z790⟩,Z1516,Z2306,(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3353,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z4035,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1699,Z2442⟩,⟨⟨Z507,Z3611,Z507,Z507⟩,⟨Z1204,Z4121,Z1204,Z1204⟩,Z1905,Z2677⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,(R u122 Z2160 122),Z2841⟩,⟨⟨Z863,Z3963,Z863,Z863⟩,Z1539,Z2339,Z3178⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3424,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4054,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1773 100),Z2473⟩,⟨⟨Z552,Z3668,Z552,Z552⟩,⟨(R u122 Z1313 122),Z4139,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u70 Z1949 70),Z2695⟩,⟨⟨Z709,Z3880,Z709,Z709⟩,Z1468,Z2224,(R Z2884 u64 64)⟩,⟨⟨Z902,Z3981,Z902,Z902⟩,Z1569,Z2365,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3304,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z970,Z4003,Z970,Z970⟩,(R Z1611 u64 64),Z2392⟩,⟨⟨Z425,Z3501,Z425,Z425⟩,⟨(R u71 Z1139 71),Z4077,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1836 100),(R u122 Z2587 122)⟩,⟨⟨Z580,Z3746,Z580,Z580⟩,⟨Z1381,Z4166,Z1381,Z1381⟩,Z2005,Z2767⟩,⟨⟨Z761,Z3925,Z761,Z761⟩,Z1496,(R u100 Z2260 100),(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3321,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z995,Z4022,Z995,Z995⟩,Z1638,Z2419⟩,⟨⟨Z472,Z3566,Z472,Z472⟩,⟨Z1178,Z4096,Z1178,Z1178⟩,(R u53 Z1860 53),Z2649⟩,⟨⟨Z625,Z3803,Z625,Z625⟩,Z1404,Z2117,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z821 65),Z3949,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,(R Z2324 u105 105),Z3052⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3376,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4040,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R Z1716 u36 36),Z2453⟩,⟨⟨Z516,Z3617,Z516,Z516⟩,⟨Z1213,Z4125,Z1213,Z1213⟩,(R u6 Z1920 6),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z670 70),Z3862,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R Z2165 u105 105),(R Z2854 u117 117)⟩,⟨⟨Z872,Z3967,Z872,Z872⟩,Z1547,Z2345,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3434,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),Z4059,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1778 100),Z2483⟩,⟨⟨Z557,Z3690,Z557,Z557⟩,⟨(R Z1343 u25 25),Z4144,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1958,(R (R u53 (R Z2722 u49 49) 53) u61 61)⟩,⟨⟨(R u71 Z721 71),Z3898,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),Z2230,Z2893⟩,⟨⟨Z926,Z3985,Z926,Z926⟩,Z1573,Z2369,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476674 ok2476674)
