import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s1835076 : Store4 := (node (node (node (node (node (lf 548883) (lf 1581121) (lf 130857454854310) (lf 117657945423896)) (node (lf 963857191877664914) (lf 128106595147913) (lf 8892402629997261095088) (lf 963857191877664914)) (node (lf 1315106069726666786) (lf 120960776315028) (lf 3326211) (lf 1315106069726666786)) (node (lf 103916265447573) (lf 123160135106764) (lf 3473749) (lf 103916265447573))) (node (node (lf 1695919) (lf 5033730115) (lf 15638241481) (lf 105565196386356)) (node (lf 253979) (lf 6241755205) (lf 958517) (lf 253979)) (node (lf 3154485291) (lf 999917878962077846) (lf 3178773) (lf 3154485291)) (node (lf 104465886920854) (lf 14967038111) (lf 3490145) (lf 104465886920854))) (node (node (lf 46732801122323) (lf 55531042086981) (lf 7584194605) (lf 109964048269376)) (node (lf 2214846487) (lf 16040730831) (lf 1711438234930479164) (lf 2214846487)) (node (lf 3288719399) (lf 123709622509769) (lf 3375413) (lf 3288719399)) (node (lf 1414164371881738282) (lf 9445746397716005191840) (lf 3457387) (lf 1414164371881738282))) (node (node (lf 47830433718291) (lf 118211393167559) (lf 132507192058063) (lf 126458065109076)) (node (lf 123705863954585) (lf 5839167571) (lf 8657838145) (lf 123705863954585)) (node (lf 105564995961004) (lf 1558297154291384394) (lf 3375425) (lf 105564995961004)) (node (lf 105565801250972) (lf 107598678058756990325784612) (lf 3187075) (lf 105565801250972)))) (node (node (node (lf 1597603) (lf 96718788228420168508112928) (lf 1908841) (lf 131951596797976)) (node (lf 84628054252200188107210772) (lf 8560226109437932765320) (lf 958563) (lf 84628054252200188107210772)) (node (lf 125355869642914) (lf 103367511432038939215151174) (lf 3547567) (lf 125355869642914)) (node (lf 1499191) (lf 6510338135) (lf 3424599) (lf 1499191))) (node (node (lf 3422724115) (lf 97322144410151951708749891) (lf 7449894987) (lf 123157382692916)) (node (lf 4093911069) (lf 14832771277) (lf 7986798679) (lf 4093911069)) (node (lf 352291) (lf 48934106603593) (lf 3162391) (lf 352291)) (node (lf 35737953558553) (lf 53332287299617) (lf 3391845) (lf 35737953558553))) (node (node (lf 46732801187861) (lf 125908377215173) (lf 132507057823917) (lf 125357211287616)) (node (lf 14966595743) (lf 16040845519) (lf 14020102020550485573692) (lf 14966595743)) (node (lf 91277957943850287122169894) (lf 14564384921) (lf 3506485) (lf 91277957943850287122169894)) (node (lf 532541) (lf 827491) (lf 3441009) (lf 532541))) (node (node (lf 10256632915856673923090) (lf 127007486173379) (lf 16040911055) (lf 126458199326806)) (node (lf 1008911880453079196) (lf 712787) (lf 2105537) (lf 1008911880453079196)) (node (lf 434227) (lf 6510321749) (lf 3547567) (lf 434227)) (node (lf 4362592287) (lf 129757943210148) (lf 3416479) (lf 4362592287)))) (node (node (node (lf 147339658756124) (lf 141300197728417) (lf 62129454227529) (lf 1638472)) (node (lf 119307817394327) (lf 1663051) (lf 974931) (lf 119307817394327)) (node (lf 1324114368627269666) (lf 103367511432038939215052822) (lf 3244301) (lf 1324114368627269666)) (node (lf 93696104730989123407855638) (lf 53332690001951) (lf 3359067) (lf 93696104730989123407855638))) (node (node (lf 82814444134824463330082835) (lf 1613893) (lf 1941613) (lf 105565330604086)) (node (lf 12684861595) (lf 15906611405) (lf 17248755897) (lf 12684861595)) (node (lf 7315365933) (lf 48934106505241) (lf 3490077) (lf 7315365933)) (node (lf 12416639157) (lf 106390194929471083827036192) (lf 3359079) (lf 12416639157))) (node (node (lf 99516339626131) (lf 1630279) (lf 1957999) (lf 117661166649416)) (node (lf 1318945) (lf 62128917192777) (lf 17248936159) (lf 1318945)) (node (lf 12819226791) (lf 14564368537) (lf 3473719) (lf 12819226791)) (node (lf 4362575925) (lf 6913024067) (lf 3359091) (lf 4362575925))) (node (node (lf 100615985504407) (lf 1035941177416278210) (lf 111225898279995991999184976) (lf 131956428636256)) (node (lf 3422871587) (lf 679955) (lf 17248952513) (lf 3422871587)) (node (lf 3691405347) (lf 6510321749) (lf 3227973) (lf 3691405347)) (node (lf 106115691372719) (lf 108203214782563847118798886) (lf 3539325) (lf 106115691372719)))) (node (node (node (lf 13691617436) (lf 9445602264933327044768) (lf 16175145191) (lf 1867876)) (node (lf 7969822186296669536392) (lf 614467) (lf 679987) (lf 7969822186296669536392)) (node (lf 127005875364007) (lf 122609976533143) (lf 3211535) (lf 127005875364007)) (node (lf 105015642742935) (lf 123710025162911) (lf 3375457) (lf 105015642742935))) (node (node (lf 1220629) (lf 55531042021443) (lf 7315693613) (lf 123157516910646)) (node (lf 12684861589) (lf 5302214727) (lf 17181638840) (lf 12684861589)) (node (lf 15906218149) (lf 53332287234073) (lf 3178789) (lf 15906218149)) (node (lf 12416622745) (lf 141302345490641) (lf 3506535) (lf 12416622745))) (node (node (lf 810733705035423890) (lf 12027664488512367419458) (lf 62129856897103) (lf 131954818023496)) (node (lf 53328528777241) (lf 1008921229322191048) (lf 140753462083774) (lf 53328528777241)) (node (lf 62126769446959) (lf 8265118743802991411352) (lf 3391803) (lf 62126769446959)) (node (lf 106115557138605) (lf 1876069) (lf 3506547) (lf 106115557138605))) (node (node (lf 118208171532435) (lf 119310502125765) (lf 132507192074449) (lf 118208171532435)) (node (lf 1351717) (lf 102762974708232082422267924) (lf 3195139) (lf 1351717)) (node (lf 1482805) (lf 6241820749) (lf 3457357) (lf 1482805)) (node (lf 12953575583) (lf 131407277777063) (lf 100065759117336) (lf 12953575583))))) (node (node (node (node (lf 141841429446674) (lf 96718788228421268288241712) (lf 127558852591782) (lf 123155503644696)) (node (lf 963870386419851410) (lf 119311039013061) (lf 9445818464106941382832) (lf 963870386419851410)) (node (lf 125906229436579) (lf 118761551593620) (lf 3449251) (lf 125906229436579)) (node (lf 103366442524836) (lf 123160135106716) (lf 3490133) (lf 103366442524836))) (node (node (lf 13825851550) (lf 5033746499) (lf 16175145161) (lf 109963242962996)) (node (lf 221203) (lf 7315497029) (lf 7852564565) (lf 221203)) (node (lf 368683) (lf 122060220711062) (lf 3195157) (lf 368683)) (node (lf 1515577) (lf 1008928926440472734) (lf 3514795) (lf 1515577))) (node (node (lf 29139004497941) (lf 11953940561512800755778) (lf 7315693645) (lf 116561118134336)) (node (lf 86441664369572614550798358) (lf 13893198023) (lf 1711438234930348092) (lf 86441664369572614550798358)) (node (lf 7449485359) (lf 15101272279) (lf 3391797) (lf 7449485359)) (node (lf 1414164371881738266) (lf 9445746397716005126304) (lf 3285391) (lf 1414164371881738266))) (node (node (lf 47830836387863) (lf 127007486189767) (lf 132507192058031) (lf 131955623329876)) (node (lf 123708011454623) (lf 696403) (lf 70926084087873) (lf 123708011454623)) (node (lf 131953275027628) (lf 1558297154291384346) (lf 3408193) (lf 131953275027628)) (node (lf 1564735) (lf 130307766132901) (lf 3219847) (lf 1564735)))) (node (node (node (lf 13020446866) (lf 106115691421857) (lf 62129454243941) (lf 1474612)) (node (lf 88520954929301) (lf 8560262138234951729288) (lf 958547) (lf 88520954929301)) (node (lf 1368103) (lf 103366625961301253300994070) (lf 3383707) (lf 1368103)) (node (lf 30239992635415) (lf 6510338127) (lf 3473751) (lf 30239992635415))) (node (node (lf 1812127763) (lf 13356277955) (lf 7449698347) (lf 125356405981236)) (node (lf 4093878293) (lf 15906513101) (lf 7986798647) (lf 4093878293)) (node (lf 1417261) (lf 48934106603545) (lf 3211543) (lf 1417261)) (node (lf 35737953542169) (lf 106390194929471084095537232) (lf 3424613) (lf 35737953542169))) (node (node (lf 10182836931263069331474) (lf 125908377247941) (lf 131957302001868) (lf 126456722931776)) (node (lf 12819095703) (lf 1712209) (lf 2105583) (lf 12819095703)) (node (lf 11879702695) (lf 15101272277) (lf 3359031) (lf 11879702695)) (node (lf 499765) (lf 6778806339) (lf 3457393) (lf 499765))) (node (node (lf 10256777031044749778962) (lf 127008023044291) (lf 16040911023) (lf 131955757547606)) (node (lf 1335331) (lf 5839151171) (lf 17248952545) (lf 1335331)) (node (lf 3557187619) (lf 794717) (lf 3457347) (lf 3557187619)) (node (lf 35738356211743) (lf 127558718357668) (lf 3441021) (lf 35738356211743)))) (node (node (node (lf 1417373) (lf 7121298999747529801888) (lf 132506789404901) (lf 1736788)) (node (lf 101715094446217) (lf 5302231115) (lf 974899) (lf 101715094446217)) (node (lf 100617059360931) (lf 122610110881991) (lf 3260685) (lf 100617059360931)) (node (lf 93696104703966975552176150) (lf 6376054815) (lf 3391835) (lf 93696104703966975552176150))) (node (node (lf 10134659219) (lf 42336097181763) (lf 7584194661) (lf 109963377180726)) (node (lf 10805813397) (lf 8707854109071898132676) (lf 15638143161) (lf 10805813397)) (node (lf 11879686309) (lf 53332287332425) (lf 3408159) (lf 11879686309)) (node (lf 12953526455) (lf 106390194929469984315408416) (lf 3408231) (lf 12953526455))) (node (node (lf 117110136283283) (lf 56630687899719) (lf 7584211047) (lf 123158724870216)) (node (lf 35736342749209) (lf 123709085573325) (lf 1958111) (lf 35736342749209)) (node (lf 16040452263) (lf 15101272265) (lf 3506487) (lf 16040452263)) (node (lf 4362575917) (lf 6913024035) (lf 3391859) (lf 4362575917))) (node (node (lf 118208171548823) (lf 1646665) (lf 111225898279995991999184944) (lf 126459138850916)) (node (lf 3422904355) (lf 1744981) (lf 17248821441) (lf 3422904355)) (node (lf 3691405331) (lf 53332555767837) (lf 3342661) (lf 3691405331)) (node (lf 106115691372703) (lf 108203214755541699262988326) (lf 3383707) (lf 106115691372703)))) (node (node (node (lf 148439304618014) (lf 9445602263833815416992) (lf 132506789404873) (lf 1884262)) (node (lf 7969822190145161576584) (lf 5167996997) (lf 13651122103079349665842) (lf 7969822190145161576584)) (node (lf 100067236438178) (lf 122060287959238) (lf 3244303) (lf 100067236438178)) (node (lf 104465954168998) (lf 15101321423) (lf 3408225) (lf 104465954168998))) (node (node (lf 29138736029715) (lf 46734412161093) (lf 892973) (lf 125356540198966)) (node (lf 14832345237) (lf 7449731147) (lf 15571026104) (lf 14832345237)) (node (lf 8707709976289488486564) (lf 119311441764553) (lf 3162407) (lf 8707709976289488486564)) (node (lf 12953526425) (lf 141302345474209) (lf 3359083) (lf 12953526425))) (node (node (lf 954848893111279762) (lf 12027736546106405347394) (lf 62129856897071) (lf 117661971955796)) (node (lf 53330676293661) (lf 1080978823360118984) (lf 2105473) (lf 53330676293661)) (node (lf 62126769446957) (lf 6376104011) (lf 3440955) (lf 62126769446957)) (node (lf 106115557138589) (lf 59930162520133) (lf 3539315) (lf 106115557138589))) (node (node (lf 118209782145171) (lf 128106595147973) (lf 132507192074417) (lf 118209782145171)) (node (lf 55528357404707) (lf 102762974726246480931749908) (lf 3219847) (lf 55528357404707)) (node (lf 33538661834773) (lf 6241820701) (lf 3375445) (lf 33538661834773)) (node (lf 12819292335) (lf 128108608413863) (lf 105563317338136) (lf 12819292335))))) (node (node (node (node (lf 1335443) (lf 96718788228421268288241696) (lf 1071984270166769830) (lf 125354526933016)) (node (lf 1253401) (lf 128106595131529) (lf 9445818463007429755056) (lf 1253401)) (node (lf 125906229502117) (lf 990910679573102740) (lf 3482023) (lf 125906229502117)) (node (lf 103366442524820) (lf 123160135041180) (lf 3359063) (lf 103366442524820))) (node (node (lf 1543675923) (lf 6644359235) (lf 1080992019110461640) (lf 116560312827956)) (node (lf 87421711769747) (lf 100344827939109294114947140) (lf 7852564533) (lf 87421711769747)) (node (lf 3154468899) (lf 1777753) (lf 3227925) (lf 3154468899)) (node (lf 35737953558581) (lf 1843297) (lf 3539297) (lf 35737953558581))) (node (node (lf 46731190542357) (lf 117111747289283) (lf 7315693613) (lf 117660629778496)) (node (lf 10805829783) (lf 14966972615) (lf 1711438234393477180) (lf 10805829783)) (node (lf 3154468903) (lf 14564384969) (lf 3424565) (lf 3154468903)) (node (lf 1548349) (lf 9445746397715736690848) (lf 3375473) (lf 1548349))) (node (node (lf 47832447000599) (lf 127008023060679) (lf 16175194319) (lf 123159664394326)) (node (lf 864779649745649816) (lf 5704933443) (lf 2105585) (lf 864779649745649816)) (node (lf 131954281685166) (lf 1558296054108602394) (lf 3440961) (lf 131954281685166)) (node (lf 4362592311) (lf 128108474179749) (lf 3375485) (lf 4362592311)))) (node (node (node (lf 1245321) (lf 106115691389089) (lf 57731273498697) (lf 1490998)) (node (lf 101715094462613) (lf 8560262142083443769480) (lf 958515) (lf 101715094462613)) (node (lf 56628540137507) (lf 103367511432038939215151126) (lf 3178765) (lf 56628540137507)) (node (lf 93694038668630720082395158) (lf 6510338079) (lf 3490135) (lf 93694038668630720082395158))) (node (node (lf 3422773267) (lf 13624729795) (lf 1630363545496207434) (lf 126455917625396)) (node (lf 85837127663781805736280084) (lf 14832738501) (lf 7986667575) (lf 85837127663781805736280084)) (node (lf 3020251173) (lf 53332287348809) (lf 3277079) (lf 3020251173)) (node (lf 106115288719541) (lf 106390194929471084095537184) (lf 3457381) (lf 106115288719541))) (node (node (lf 10182981046451145187346) (lf 954875284611965122) (lf 131957302001836) (lf 131954281152576)) (node (lf 14966579351) (lf 62128917192783) (lf 2105567) (lf 14966579351)) (node (lf 12819243183) (lf 14564368585) (lf 3408183) (lf 12819243183)) (node (lf 499757) (lf 6778806307) (lf 3482023) (lf 499757))) (node (node (lf 100615582834835) (lf 127008023109831) (lf 1080995317645164718) (lf 125359358771296)) (node (lf 2617548835) (lf 5839151123) (lf 17248952513) (lf 2617548835)) (node (lf 3557187603) (lf 6510321693) (lf 3178821) (lf 3557187603)) (node (lf 4228309039) (lf 1892455) (lf 3473789) (lf 4228309039)))) (node (node (node (lf 1679517) (lf 9445602264933595545776) (lf 15638257893) (lf 1753174)) (node (lf 7969714099905612644488) (lf 630859) (lf 811091) (lf 7969714099905612644488)) (node (lf 127005338427555) (lf 122610110881943) (lf 3326221) (lf 127005338427555)) (node (lf 105015777091735) (lf 123710025162959) (lf 3440987) (lf 105015777091735))) (node (node (lf 10403094675) (lf 46734143692867) (lf 925805) (lf 116560447045686)) (node (lf 12684894365) (lf 5436465227) (lf 17181769944) (lf 12684894365)) (node (lf 15906250925) (lf 53332287332377) (lf 3178785) (lf 15906250925)) (node (lf 12416639129) (lf 123710025212065) (lf 3424615) (lf 12416639129))) (node (node (lf 117110136316053) (lf 56630687883331) (lf 7584211023) (lf 125357748158536)) (node (lf 53328528793625) (lf 123709085573321) (lf 1958079) (lf 53328528793625)) (node (lf 16040583343) (lf 15101272217) (lf 3522871) (lf 16040583343)) (node (lf 4094074925) (lf 811075) (lf 3424627) (lf 4094074925))) (node (node (lf 118209782161559) (lf 44535120453701) (lf 111225898279994892218925104) (lf 131956697071716)) (node (lf 11208532131) (lf 102762974726248130400632900) (lf 3162371) (lf 11208532131)) (node (lf 417827) (lf 6510321741) (lf 3162439) (lf 417827)) (node (lf 12953575607) (lf 108203214782563297027211302) (lf 1245208) (lf 12953575607)))) (node (node (node (lf 1433759) (lf 1597507) (lf 15638257865) (lf 1966192)) (node (lf 7969822190145161560200) (lf 5436448837) (lf 958565) (lf 7969822190145161560200)) (node (lf 126455515504802) (lf 122060287959190) (lf 3260687) (lf 126455515504802)) (node (lf 104465954168982) (lf 15101321375) (lf 3440993) (lf 104465954168982))) (node (node (lf 46730922074131) (lf 55530505183301) (lf 7584194661) (lf 126456051843126)) (node (lf 14832607389) (lf 14027448519) (lf 140753059381432) (lf 14832607389)) (node (lf 1433647) (lf 14564384981) (lf 3457327) (lf 1433647)) (node (lf 864792845495992472) (lf 9445746397716005191888) (lf 3391851) (lf 864792845495992472))) (node (node (lf 954862087519248530) (lf 118210990497987) (lf 7449927759) (lf 123159530176596)) (node (lf 53330676293657) (lf 1080987069898670284) (lf 8657969249) (lf 53330676293657)) (node (lf 1369129474381430828) (lf 6376022043) (lf 3522875) (lf 1369129474381430828)) (node (lf 105565801316524) (lf 107598678076773038304280644) (lf 3252619) (lf 105565801316524))) (node (node (lf 118209782210711) (lf 119311039013063) (lf 9445818464107210014928) (lf 118209782210711)) (node (lf 55528894275619) (lf 119311307415701) (lf 3227907) (lf 55528894275619)) (node (lf 93091568025198314593337380) (lf 123709890928845) (lf 3391829) (lf 93091568025198314593337380)) (node (lf 12819292319) (lf 131407143297191) (lf 109961363914776) (lf 12819292319))))) (node (node (node (node (lf 1597587) (lf 96718788228421268288176160) (lf 130857387475110) (lf 126454038577176)) (node (lf 18143619768341) (lf 8560262142083443769540) (lf 974965) (lf 18143619768341)) (node (lf 98967590576290) (lf 1761367) (lf 3514795) (lf 98967590576290)) (node (lf 101167217803412) (lf 1826911) (lf 3408215) (lf 101167217803412))) (node (node (lf 1812111379) (lf 6644392003) (lf 7315677259) (lf 117659824472116)) (node (lf 2214830107) (lf 14027432133) (lf 7852433461) (lf 2214830107)) (node (lf 385067) (lf 53332287348821) (lf 3277077) (lf 385067)) (node (lf 31339772813337) (lf 53332689952801) (lf 3375461) (lf 31339772813337))) (node (node (lf 46732801155093) (lf 125908377182403) (lf 132507057823949) (lf 123158187999296)) (node (lf 12819112095) (lf 16040714439) (lf 1711431637323710524) (lf 12819112095)) (node (lf 7449468967) (lf 119311441666201) (lf 3473717) (lf 7449468967)) (node (lf 4362575925) (lf 6913040483) (lf 3408241) (lf 4362575925))) (node (node (lf 47832447049751) (lf 118211393151171) (lf 16175194287) (lf 125358687682646)) (node (lf 1008894837821505688) (lf 5704933395) (lf 2105569) (lf 1008894837821505688)) (node (lf 3691421747) (lf 1810525) (lf 3522881) (lf 3691421747)) (node (lf 4362592303) (lf 129757943210180) (lf 3391869) (lf 4362592303)))) (node (node (node (lf 1638537) (lf 141300197744825) (lf 62129454243913) (lf 1572928)) (node (lf 101715631349911) (lf 8560262142083443753096) (lf 974947) (lf 101715631349911)) (node (lf 56628540203047) (lf 103367511405016791359471638) (lf 3195149) (lf 56628540203047)) (node (lf 93696104730989123407855654) (lf 53332690001999) (lf 3539287) (lf 93696104730989123407855654))) (node (node (lf 5570256915) (lf 111063963566275) (lf 1630363545496207402) (lf 131953475846196)) (node (lf 10537361557) (lf 15906480325) (lf 17248886969) (lf 10537361557)) (node (lf 3288703013) (lf 53332287348761) (lf 3522841) (lf 3288703013)) (node (lf 101717107974297) (lf 106390194929471084095471648) (lf 3506533) (lf 101717107974297))) (node (node (lf 117108257235091) (lf 1026932878649893058) (lf 131957301805228) (lf 116561655005256)) (node (lf 14966841503) (lf 62128917192781) (lf 2105535) (lf 14966841503)) (node (lf 16040468655) (lf 119311307448473) (lf 3424567) (lf 16040468655)) (node (lf 499741) (lf 843875) (lf 3506545) (lf 499741))) (node (node (lf 118207768879251) (lf 963883583378350274) (lf 1974385) (lf 126458870415456)) (node (lf 2885984291) (lf 680003) (lf 17248952545) (lf 2885984291)) (node (lf 450611) (lf 761941) (lf 3195205) (lf 450611)) (node (lf 4228309023) (lf 108203214782563847118798918) (lf 3506557) (lf 4228309023)))) (node (node (node (lf 1679533) (lf 9445602264933595545760) (lf 128108608659657) (lf 1835104)) (node (lf 7969822190145161576596) (lf 647243) (lf 811059) (lf 7969822190145161576596)) (node (lf 127005875298467) (lf 119311441649815) (lf 3162383) (lf 127005875298467)) (node (lf 101717107859607) (lf 15101321431) (lf 3490139) (lf 101717107859607))) (node (node (lf 84672462880915) (lf 55530236715075) (lf 893029) (lf 117659958689846)) (node (lf 14832378013) (lf 5436465223) (lf 17181769912) (lf 14832378013)) (node (lf 12684992677) (lf 48933972287513) (lf 3277089) (lf 12684992677)) (node (lf 12953526453) (lf 123710025179345) (lf 3457383) (lf 12953526453))) (node (node (lf 117110136348821) (lf 56630687948871) (lf 7584210991) (lf 126457259802696)) (node (lf 53330676293663) (lf 132506252353743) (lf 1827007) (lf 53330676293663)) (node (lf 62125695688749) (lf 14564270233) (lf 3359035) (lf 62125695688749)) (node (lf 4094074909) (lf 811043) (lf 3473779) (lf 4094074909))) (node (node (lf 100615985488019) (lf 48933166964805) (lf 132507192107241) (lf 131956831289446)) (node (lf 11476983971) (lf 102762974726248130400632852) (lf 3187075) (lf 11476983971)) (node (lf 417811) (lf 6510321693) (lf 3342663) (lf 417811)) (node (lf 12953575599) (lf 131407277777095) (lf 98966247473176) (lf 12953575599)))) (node (node (node (lf 1695903) (lf 4765294659) (lf 16175145189) (lf 100067638165556)) (node (lf 237595) (lf 6241787981) (lf 958549) (lf 237595)) (node (lf 1400875) (lf 118761685827734) (lf 3490067) (lf 1400875)) (node (lf 101167352037526) (lf 14967038159) (lf 3473761) (lf 101167352037526))) (node (node (lf 46731190509587) (lf 55531042054213) (lf 7584194637) (lf 131953610063926)) (node (lf 2214846491) (lf 14966989007) (lf 1711438234930479196) (lf 2214846491)) (node (lf 3288719403) (lf 119311441764505) (lf 3211569) (lf 3288719403)) (node (lf 4094058523) (lf 8302034753247350751392) (lf 3441003) (lf 4094058523))) (node (node (lf 1237015) (lf 127007083520195) (lf 16175194343) (lf 125358553464916)) (node (lf 10625612834976808796184) (lf 1080987069898670280) (lf 8657969217) (lf 10625612834976808796184)) (node (lf 132504104607919) (lf 6375956507) (lf 3350935) (lf 132504104607919)) (node (lf 105565801316508) (lf 107598678076773038304280612) (lf 3449251) (lf 105565801316508))) (node (node (lf 819742003801809042) (lf 128107132035271) (lf 9445818464107210014896) (lf 819742003801809042)) (node (lf 55528894341157) (lf 120960776315076) (lf 3260675) (lf 55528894341157)) (node (lf 93091568025198314593337364) (lf 123709890928797) (lf 3424597) (lf 93091568025198314593337364)) (node (lf 864796144030826654) (lf 130857454854342) (lf 116558433779736) (lf 864796144030826654))))))
set_option maxRecDepth 524288 in
private def p1835076 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1caa2f9c453085917a61e4843707b9178e1e483dc8bc310d421b86748bbf033404045dd8e66064a2edc60d035217d22ecc36b0cd9175e05d838505fd02ee18180bb05fd175603d819c8ba300142e845d38ea212fc21e862a8ba3014c2e6c187030a04dc08445c3869a168e20e84ba8b2f0d342c9c42109751646251869a8b1b0c9c391457986521cba2afc4df0d0500462af80108007157c001401b8b86006a280c5c30a0113fe2e184fe89fb177427e45258bba1492291c5e30a4514ee2f0853a8a531784294451d8bbe14722b5c5e90ba515a62f485928ab317a42ac45158be614522aec5f30b2114f62b4855c8a5f15a429740ad8b4602b2018c5a3006114ce2d185968a63168c2c642a58b9a0a92114c5cd045105262e681488937176c24d451f8bb2126a28ec5d5093514562e8849a8a27175c24d42a58af20a92114c56b0451052629e8148818714cc06140ad8a6202b2018c51f0061006e28e801a8023145400845118a220042280c5130021000e280800289ff13fc00144fd89fa000a3cfc2b100311a6e1e4869a8ed710f43b543e189460f82377c3c70ddd1c8e24f87228e5f128c3974683893a1a0a3c4c4dd0f111e3e256878e8e33127438c475189421d42352c4a10d491cf6210873c8f3b03740d582048f3709b4203479988fe0b0424245c18b9a17023cbc10b04a2100a2a2c5df0a8916f62f485bc8a2f145c00d4795886a13022e5c5cb0b9a167a29fc167095a01940d381930e660c4227dc5e70b0d13e627c800282bb057400884fb0a7d15c62ee85708adf178c2b7479384a20ffa3c8c36b097d171603285fe821b12ac08683d307e116c62e285b0889b11cc26084498bce171a223c449088d112e2258017089915d62f0857486ef045c0d040a98bd616741bb84c301520eb23c7c06506620c3a3c6c38f07620adc184478b89ca12d23c4c2d108a6103c21a84708f0f0c9c3924785830e060c05c805a8f070aac16c478189c21d6a2e9c5d309351dfe1d0839f00451df6199877b85c61ca23bcc3450ac102c605880188d3708fc34d83dd0a0a175a398c1f700451c5e25687170e621caa28bc5e10a2d1bbe1f786ef07b91dde24d873106111dd619e83008a5b006c034851d0b8614b21f0c2f50b5a0f823afc4a90ebd1dce21b84be8ee3102c1ee476f893e10f411f876d897e1b7c17a457f8bbe15fa3b5c49d09ba104425f87698a060f7a2d5c5df0b551d9e27484b88ecb13c436a476389e21b423b0c54f032115562b485548ebf0c241f7875d8b6e162a39ac32d0e691d6e0e884a109851ae62e685ca8b07160c35c817e8eb30f241ef451b8a36006a2d0c5a30b411d5e21a84be8d271a4c217475581ba1cac3a9c74f07591d460e584c28e9f16142cc45c58be617123a6c05501391d2e1d684c30e93179c2cd4747836a026a3a2c453079e0fba3a1c16702f91d0603a86fc8e7f0d24379473d868a12ea39dc3350e7303741d6473786661cd616883aa8a9f177c2a745b58bbe16d2399c58d0b46154a398c5870bd2174a397c4a905c2094c11f83090d1a0bd2395c4ad0e551cb625387108e5701941864729847e0bd2393c4dd097d1c9617082f48acf0b8417b45098a12159a391c2e106e20bdc36f84c68e4305bc0c845038a0616aa38fc1b103051c7616884708e3708f41ee4719886e130238bc16f093513e62f184f88a33146400d471582ce0642389c1c70409143628680108e230b84387c04705ed13de11f83dc85f30be41ee44f589ee13d214ac2530611077e091812906c60d8404f80a305320a5434441dd83be004c0ee470d85560a9c1f3470b88c6045420046f984da1be2384c00904d60ffc383c40308c6046a382c61d0c22104430c470388c6120a380c61b081a1842131c26307fd1bfe22f83fe8dfb0cfc18f46fb8836100237cc46107fd1bde21883e68deb04dc00c46f3837212e2378c1b9096d16262ef85888b0b17cc2c246ef8d46169a376c25307dd15f62be85e90b351bae11582708dd306c425d4447888e0062373c6e109851b9612483e68dc707d435f46e18a06151236fc5030afd1b761e383ee8db70f1c1f946d984ca0ffa36bc15100451b5620c84b48da706c425c46d1836e12e22a1c5e90a8516a62f485a88ac3108c25a454b8a9617cc2b046cf83620672366c1c90985179e2f485e68d970d0c364c4f309691b1e19e84ba8d8b0cf425c46c3836e12da360c34509691afe0d6819c8d7b0e5c18e45078a0e160a17cc2f90b5b16b42e685808d77160c35cc5a30a911ade2f4857c8d6b0dac2614557836612da285c50b0aad1ace0d984b88d63105425a46af869a12d2356c1b709e212da355c1fd03f6008a354c1b1033d1a9e27784b48d4b05a40e5817c8d4717cc2d846a1878e0f7a34fc4e706aa12e234ec1d900311a6e171849a8d330cf418e42af87d60fa4157844900311a5e1f583e9055e09320aac2c702a91a561e48433085d1a4e2f285bb8be616ea0aac15500451a462a885b78b9a16da087c10d021e19f633e80028a0b14142d6468f80ca0642346c5850a1615ea343c00301fe1a1a28cc5190a1f004427dc4fb0a1d1a2e22983f089eb13d4001468980061a1e00884f50bc21432342c5f30a951a0e21e81d109811a06132831a8cff12a41f7467d803613e42f185188cf7146400d45038a0617aa33cc075063d) (ReplayFast.packedGroup 6 0x216625288588d1b129c346481789c2205a400c819100117a624e85e8911f137c4664837879222da3d9c4a1106d1a1e25086868f5b12744574759894a1d62387c4a70e1d088e11187ac844f089c3d94773893a1dca33fc40f0cfd13de1e484f685cf127c44742c3894e0b9a116c2c3045923a63b7863284c7098c01148e7836a20ba472c16f0d01238e0e280390309238600281030f091d0e0d2874291bf1bc41ac48dd800a016246dc785118e001444e48158bd620542f748d9883e1ab246bc1cb1109130625081cb0981235627487b88e43079439048d3800a03d43c2419382ce064a468c49d047e0dc445e46fb88be1bea467c00700b11c461e383f086f706ac388422d845a09c21bcc37b098508ee24f837904760bd2175c15905d52336220815b08e5232e20a84b68def12fc11886f69193072426048c7830e00cc3c248c5886e0f7a45ec43d11791db621a849f0ed9081644c820491870dc43ab44f78946104427b48c1893e1e241b885c7117f179c3ab48bd87ba22ee28285ed097d1a3e2b5854d0d1d22e602a8300916f10cc216489d833e22740ce48b5800e016a396c32b0e5922ce24e84df089913de21984f691630cf417f471b82ea15aa221c49d08861c6a28cc40107fe097c08b800a86e7036c1b983ac85d7056c28c421f843e0baa1a7c34f012922be21e86a0915b04cc0b1468783a21322120c24104721a1a044c065011122a621188a891570d4c3de484d89e62132454c3530969229e03e81a0914b052c10c48a3818a0862388c3710e22126438748a185d20e24186485d84a62172392c3710e49227e3ae830e913b054408e489b82a6047244cc5e70ac5225e399830e8d1308d4344489586ce0ef2449c32b0e55224624f836f0985223e171836f05ed1d8627786d483d7017c3b04067895a059c0d281eb00ce0642389c1a503ca1c4a446c0c50105222e11c84fc8e230744250804706e205fc2a285eb0f01160e023832b0b061c42444c1bd0971221e27884230979221625086e10981220e08d8406906f075441b488186f212fa437c51d0fa9154e128886f0aa51aee17186ba90ff06ec34f487d80ce0c3243dc2530f1d1aee02386ba8fdf07a43f7487987121cd214fc29d053e1c921a3c3470639218e1c4886287b7179c25f86b70ad60f6c17a487781b20eca43ac34310e713cc368487187960f3427a486f8a621e3a33fc253079e19fa436c4ad0d1d21ae04e8099018a03a23a7c2e1052a1d3c39b48698afa0eb2433c24104721a22432c5150bc91a3619382e10e561a343874831906208123cfc1390f3d218e2718734852b12a414a467f88a619fa3acc0ff0eb121860dc885f80aa061242ec4a9061e1d741f9485b8aaa126a42cc5ab0a8a0f7c24b817c907720ec1ee468781fa1a1a222c49d03aa111426048578362066a35dc4a703960dbc0bf86bb05ed215627487ec82db00ec0b6817e90a708dc344480d89e22032345c3cf0d15214607c86a4909f0c7c16286ea909b0d2c359484b80660162297c52f0b1d212627986b2908f10f423848458bca15741b048438a7a17c2420c5070a3d20fe1e4851c907b09ec115824e872b0e641ca8022907714142894681879e15aa1a0c3410d0120e62b88510906f110426048358b1215fc3f880870acd20562bf85890b42159c40a87f090671d241d948318a121692035c02500d520be1ab8592905b0b4430846e18dc205fa175c2eb061120ae1b588298ea21d241d5482786d61d42412c33d1047105425d482185c20c2240fc41d0db1168e1ab85a28e8f01d41a48746903b0d1434045998aba166229bc36d0a6d1ebe1d683ab0182037c16787ae8f3b071c3ce4537813e0d8a00dc0df003614da40dc3b1053e0eb2089c1130335206620b86d8902f072406e8204902b021c1d648138d8a1852408c5590385203e2f785a107590bb601282ed0619203620f855690170cf41a886009013092417f402b85da00ac18642e785ce010417b48078b6e144a402c0dd0bed200e1e683cb09f10b9617282e709f1200627f826b0d2d1ffe0f880228f970d5c3e547fd86921f023fdc26d00451fe61a287bc8fef06ec0d985f88fdb06ec3f647f586ae1ef23f9c41f096d1fc6170830c8fdf071c06b82048fdb0d2425c47eb85ca0b9c27a47e98c921054325470f866a1c3a3f3c38700be1a6213bc33d096909d613b827507551f9619f87e380ea0c723f0c2ef0ad51f7e1f583e70272041a3eec70d05b11f6e03a819c8fb30bc417780a10cf91f5e20a841f0f920b4433b47d58ab616540ef81c08fa7046c3e8c00901ea1a5a3e7c74f0e691f363e6865d0652194a3e6c327065a193a3afc2530ebd1f2e21084b48f93105421086568f8f0b1c13744ff882a0ffa026c04d09fe149a3e2c419096d1f0e1a887c1836a12e23dfc0a30d111ee61a887b88f7b107425a47bb8cda0e24333425b8712185a001c243000615ca112c225056e0bdc17a804104ea0a7412d47b9837612e23dbc55d0b76077c21747b5836a12da3d9c3c7079a1eb22bac2bb0cf5096e121856d0aea13d41e9825a8f6306cc0ce47af8a0214da3d6c2b904b615de00185768f570e2431347a982de063a15fc2bf058a0a323d3c1e50392080a3d2c2cf059a14623d1c4370c751e8606480e68e5f0454203472388360ffa34dc6090c0e1e242fe46838662)) (q (ReplayFast.packedGroup 6 0x35c1d649c588b219ea4e1c86512cd073e18e81cf064525864b0863c9383196c32185ff131218d24dfc3490975176e2ed860e934f269c31745c58b8a196a4dec60d09560642207c611081e18724ddc4e9096d26e62f583cf0a3926de0818696936b06e441749b38a9626224d8c1b1096d26260b781a9131126be27384b4850f09441658286935b0d0c25a4495878e1862058c4e10c1d02be3d684950edd016e1ab84ba806b00d40c28187126e02c201ac035015e016a4d5c3c7047e21024d4c7010c31269e31084e30c51269603d889c93470d5c3e0484190820bd2403c8070dd91036254840c934305a4305499f836e1d9a4cec11d10ad266e4a285cc9333137c4644997920212fa4cac65d09ba198a4c9c16f0c65174602a81b906a217424c8c3550f811bce1aa86f2931f0d0c30a498d84e2032c4c5c00700fd233612988cc8483012412048f586e223d2489c16f039223240f289129167056422d88b2928f007c4a340b1826e02c24c4c1e510d9261e31c86350c3e1c3c2fc49858c560f1c316446d803e007423645f3879e17ca4c1c94d097e130c21e81c90c991ebe23381f709b11c46388865483170fcc0c585148e2319cc32f89730ccd11ce00f802108ca07fc26c406f80de002a0a0c5b70d72116c388814108e515de3d787f08483010412042598aee096248ec0b3016a06123f5c7eb123a13d2396c1690a29140e2bd872c888b001402d43798706140c22242b7856e0fba0ebc1d706f126060f9819c80db01b4005497f87a20fba4bec1cb02d2070227dc4fb0f0125ee1e4861892f3031415449778cba0b44327497586520cac2fe497385c20a524b4c62f0ce219ac33189690c7e1a343044693886a1a4c3ca496992d2198a38cc1d10f2917a62f485030e3125c624e861887e30fc4334496f8c3a25b626e861692d7192c0f2863c9277128430547cd8f9a194449d865a92d30dc43384967929e130a4b2c4bf086a1b343264963858a09c24b0c6690e56181a4afc633052a18f247ec6610cb6197447e864e92bb19340f2863e92b718d40f2864292b31d4431748f9928a0c7a446c16911f1174604e85d1111a02624abc7731299255621a863e92a3253c4a88750841f083410783c492a706bc0c34951908607024a7c1cb0392188201bc037001525363668648922b05a448a494b80a200da188c65b0c6a193c33085ff0622198a4a4c169038e070a4a3c02103fd2516019800a928713c4359405380a6002a4a0c07b001524fe46b862e927b08ac137493b8666199249cc0f90e3d24de00a801703c124d632481d10c55249e493861c862301941884933862609ba1e0c49d078124c60b7860c8b6316c43c4409b8c5a189c33f862280bb026404d80b300b924be1e783f0925b0f3c33041ad835a060a34dc69b0c0524ae129861092530f241e78672924f137c26e8646924b249449385ff065e1972493c3270656180a492c6650cb60cd43004923924612b42558668924718dc254863c8dff106437f4921801e02720f6c1ed03de19ea466c3cf11990be625182f8923f0b8c17a491d82ee14523b6c36f0ed9246e03c832292330c6c18e826d00e6008a3dfc055067d1ca604f87be892312442438728922f105c3ae47ff89b223ec0d084810d391cbe08c81a10ffe0c64397491583961304489c84303850cee1b4870e84c30cec1304059860602ec02c491184d6002a47dc07d02591ffe40b88fb025a1ffc005481783fa229a3ffc26b080d1e6e148822e83e707cc3ff4135890611f409a816089030e8403e83fd0645111e22384808f0b045c01184690f351bbe05a80e48d3b04643fd832286cb072440b85630bce1ad2084c78500b6004c0844145857a09ba096c4690ddd044611888b681db03b40a2812d02210b961b7836483b7076c34e411182220b94080490f867a0c6a486c34d08461e2a413c4e1104d242e0fd89098232066a3e3c4010f8e100a483c3c90e3210dc3494905893a1284315490385d20e2414a433f867e0c0a462c0b510bd0f061e488c485530f041e282a905b51a4625587450d22064205ec137017a078244cc899119108b620e822c9203112423848ff806601fa35ec15302350dfe1a186bc86fb0df41bf801891fb0cb414a4809836e06123cfc1b103091d76124880907ce0fac05d879e8623094c19884a90cfe1d7418848fb80f6068229dc00701010e9e209840084c3098418d42e58a7614e20e9c1d302b6080a144c2db077908b6143828906ae00320e7c345045904fe1a1831a815b0464200403f89ba0dc43b985ed0b821a542f2855d0d7217ac2d585ef086e0f2445b83df08e211cc11c80ef025a0b3409f87a50cf60b9427c80a3007e14dc0e783a701591bbe2358022881b08fc129840d0ddd23e60b7861e91ef0c9c1c483aa91eb0b84479c865097d23c60d481e5102d23be477866091db0f1c4764771878e1dc2477c62d0cde192c1bd860691db0fbc475c40b0c3923461b5836f0cb92336403874490d30cd406e88690e1d1cc60fc8730917b12ac30648af82a6008a400c07d06391c9e1b5872680e301c40114225892a08923d6c4dd115d0dee253837a8eb31054400443988161eb21c1c4390eb10e061c0801507050896244822487b7128c1ed48b3887a22ca45bc49d117922be20888d0906b0cac41a46bb82d21aea2c1c4a70b05) (ReplayFast.packedGroup 6 0x1ab419787070c62139422f84ad00ca1a5c45083ab0b0e0b2c2f3847d08621e42383c32f02a203741d6859b0bce1b3234bc59d0b12291a277ca470c09070609381c088c3192430288871299111e07a80328773122c24e830d0c0a019431d426f93ca0eb212fc6470c722624301415182a204260d88a1280671734019810882a3029420c86ad02a2284c272890d037209dc1b586470c72180c329866505d227543c782510dfd054646880a5883213bc4d880a5001213bc20c845f0802054408d40a5883213bc25a8353014a1ab437f814584de0514010825e868f0ba4171865a85f308fc17c407980f2117c1a3407989ca106403c810307d61c2c00486ad096a09e434b8277028a09bc12fc461026901e6272807908321ab44d884b5088e097c13483b906961f74381845f02690ff630086650e7219121dcc419129601e420c89b1088e097c37884b50e120d6408d83fd02a3054438183b909b11bee1b7864280f3106403c84e5136212d42238707069a0d4c37d4707828a09bc381811b13d51bee20c84e51362111c25a86f100f20d6413e870302361bea381c9f30e05111e383834680f3106400586f9149601e44f68023115e09944f980a509ca1e0a157c1c90989029627789ac80f3106437c82af0d5a007403c81611236292405288190fba111a525c4191297117c20040a5814a252a524c39906860c7248dc07907fa046c48d80cf0d9d016602c88fe92c712940bf484f867a213c34c4059803e0334375890e800f0c0c02c8033000e1a644b1831e948f0194256832f114128361a88a0c948b03d43e3456184a213fa1b6c4f10ac103661b680d894870b7432983370c052906140800e947f05ac1eb856a918b03341d1479985c6234417b4417882e0f9a141c2c105920f1204ec05703720d44462809c829f12141f38021029e0a0c23e448587ce1e64242828385061f7251ec1ab03a20dbc2c14a3b84a21e3a518c6310c9217ec0b78a30947323242f586190c2216ac27b4881887e2202513ca270cd528de19287bd0f9928d6271860e831b07940d2818c946712b43194a318c8a225e256886d0792216a2e2c65b0c6a17144e084ad112d17ce298830e8ab317cc46144138ab225221a3c41307fd0ac6039834682730f9c09c82b08def1bdc087438f84ae0e3c4104a2f81ba17f2516c4ad11e9239632084f70c9121f62f386cd11ca18c21c8c39110f928ae20a89ec94530c9c30a4a2182de2882513c4ad0c7d28961e48716944705bc256883a944312b43bb4a1f8362242a4f0c9e10cb9287621e862e943710f430e45f3886a17b42e085f29433072c31740d581aa1e92150c2a1053a0eaa36dc1a102161b6a50bc4ad0c2928564168470942713943e24a07940e1932508c471105a185a507c5eb0b6a186c476c4ab11d9113e0e8844e887316ac21c40e981d202cc05b8300941b013c1814a0b91e217d2504c49d0ccd281e304863f0ce219ac4d9c9b311e1281630784e10c2d280e33784e10c95280630e89ff88a6186a357c4210d5d1b8625086e08f6307d43d8424d84de27b2083c6970fbe041c00b824c821304242e648939126190a4fec43107ce17824fdc1b90b4527e648e80e893ef13c42ab49db93b612da162c2c505920ffa4fac22b0fbd27ce0a7814b08010ee61db83b9096927c6136813e82ab27b436b8155080127be31581670c7527b620188af07fd27ae20082c7080513262f0892909921da63b486188d3f06e434f49e9857a0f124acc3cf085d224e32286310bf60b8617088928ba700243ef413987d604e41f3444f82ce069437041f18ba625620afc4f10366067c01180b582be07c405a42b18562113a0cfc075036a067c3ed42dd85ba193c19a85fc85bb0ccc19c85fe851b0a3414582a705b9279e23882d10c2d279606e85f493c706e44df49e18cda19c427b8652881f103c30d49df8f121902475c8eb0c351c560d28714842b0694305419f8dae067a05ac219042a02d407346e18dc2130a4eec4b513b706ec1ac488b8afe147417a817302e2222a4bfc92b061d0abe0098105055d20ce47386068def12a412a897e86f70dec2fa468790661a1a1bac43f09c60b3c1ba847108921a1a06cc0d9075917760b3886480b706d402d432986e21adc2f386f70e490a7e03285dc804b0c9c1e983d1078e123c24481c906e2130c2f585ef0afe16242d087250ace0ca43f883ab004a0a7c00149d98c0a18ec4ebc72b13ab1ccc4c44177864e0dc4170849f0d9a17ac2f7857f0b1214742d087250ace087c0bb817506e60eb427a80dd13a71484025488781ba203a02dc42300b51e0e241847f8f0611fa3a1c1bb06ae221a026c1a50e8605fc07e804c93a3108c1ab878a85570aac16e49cf8c0613842fd49cd8c86138432e49cb89c2129a4a8c17912a1269600289a48e33137c38c472f83f61cba392c3270e4925ce23580ac85cb0b8c1724577864e15da01fc49f007d201e254880691eb127c47a436589c20d924a8c16912a11d3e199874e9167102c459414188160502397c46b0e5d248641789208ba724142e9440d894610320ebc4a103ad1c9624f87248ddb12a437641d389be074a47bc36911ed235e0b488d6918313744604329865225ca19dc2e30675240e1968902939304643fd47af89da1eba499c2c51265129e0b484a706e221943a849c78722))) (q (q (ReplayFast.packedGroup 6 0x1ee010801f00ea23840d7807b0016099c08e812d09fd06be03a801f11c21a7444e4075835e01d40fd877f06920c723dfc6510952195a3dac36b10f1197616e8a430cb91bd627486b28ba710842e946f18ca617f4319864106d60e76197839c8dcf248c4b0895f061a0a5403285fc8db3153c2c48615052a11fa33cc1e506c9175633886090c9a25741b245d18c72191c30189d70cc912f619a85f4877f05842ff864306ca1972125c3bf09620f0a122c5890e0d086e1b78612833f0dbc330414d8436085c0a688ac81330914117405d80ea06d400789a505460172041c0550372003c04e808301321744125885f0dea061a04cc19f0e7d020e04c81b906a21d340628a0d0f7e020a1ddc05512a50c66273836b0ce1041e20a87b50d6210543e583510de2041c3e8840285b30d5c20e84bc833f06e41a488b905b20eec3a6417d8dce05f2039c41d00e61b62067c1b506921f8c33c80cf0baa0c62067c3490cf209b43f180cf033d0dde1fd88568633244418c8376929b033c0aa4289883a0a223aac4e70ea9252e21a84a1132d21ae02a886a923b18e41c4863685130a2436c475b84d60ffa387c41f0f150b0604782a88477234411d875a857f0b740b0870f05ea0afc30242838cb2182431783370d7502ae0728283058202aa48dc0e5018e0aa247ec5f511f7182c0d5860e81cb0aa400a80e4913f190c2fd8641066e216a3cec79d0be91a2646886250d12253c44cc7491121221e32186470e1e17ea42dc6430bf61aec310484991821822422c6130d7617d236fc36906761b7c30284f70bf915f62be80c2906319cc2548666901f18b425486268bbf12940b4851e89a306740cd84d10bbd1db6040815309a3001408e440585d218521eac9290ad50e4e33382e907250c861e4862a85932234202861a85130d1420e8265103a0b241ea4073868a1fe420e826509a212ec19088fb025a01cc0de40b78c3a184430c85f50c2608fc19b876c802b0aa400a80b705111f8630e84db0ff2137430b834309be183c43a88550c16212421340b5803a02d23eec0c500891d6621b8618857f0afc2ff417b82f60ffa0d4c0dd03521d621cec389073903561d680d507551f6e00687a68f9f0e243a747a9868626ba3d3c1e906351e6600489b68f0707943064755868612e2242ca2f0c810e7627187548737094c44f4161893e184a0a7c36706c50146028800a826712140a783e90266058211ac39b0739041e3ef84b7037a1fd411a810704d224f23bdc41f13610d6e06180dd06b60ec2059c0b3042e086c0a681628eb320c4061439d873a008a2f9c5f30a3d174e1a6875c880727ac20187c7127a174a39cc41513b61ac20d0c0c7018a0682399c845097d0ade2058459056e11c2385c16f10b61ea2384ca430ef22492383c389061102661a881b900aa0262377c7cf12051b7e32c877d0ce91afe32286210c621a342fd46bd8cb2138c32046978b960eaa061c4e301851a2631785f70c52269c310862301870b4406145498b1215fc1a387cd0f3223f211dc6df05cd039e0d8889d003a032c4ce4045923a039a01ec49f05c60cdc17382f50476011401e86888a330dac422879089d70f443f0420b84161bba1eac31f07aa0c6a24ac4a3135511fe325863d1312181a137c4e90aad01de204847f0e0a146436c826303fa01dc0ce86cf036606d430784eb09b222ac1c384b5124e241424a834d0c2e17d41a388d10c2609bc434862689d7183c26d84e7120a125430b861504df17d41b5832f071213ac2f785a104dd13ae069893509851256335862f0c1219c4197838901ba0dac407875a890719b43dd846088ff10244b9447d8bd6162418541af835e1f6a231c4eb072e1362055c0ab0779117607a811a885b0b4426e836b132d109e1cb817909ce0d0c4f8813f096a12e415483f7037a083426c441385d2201a202c4950a390e4e33389d90c910afe11f85fc851b0cbc174875483d30afc146416d8c0a18042ff85f9047e128c51140d389ba127421e87908187037419c83b28077028406981e90726018c20980c2806305a417480a300c200ec0b680310a91064e399819286db0d341b6439586060ab43ba434184ca0ffc201834102a60e520a8c78302a204d21edc70313e6118c23f43d5863203344f64385836e215c35f82e5822e00ca151c1b90e8e1f6c06389f8852f22643d3423589fe05ee35e840282630ef41e280ab816e0392014c29708ba10b2000c5e70d6e0b8c44884bf05ea04c405582a30a1a140400885270ae608d4000804b02f60e141ea856a8003000401483db048508d635b82e305ea15a411a8385009600a4013856b084e0b921c2c6b7058628fc27a42d986a202743df88b9055a0e1213ec4ff04d6206420a875901ea041a0a5c0a50c2e052c1c38a130362029420c86ad09ca1e2c22f84d90dfe251c0aa801d026a09f43c1815185b2005c0b0414b88321ab403c80a502a2284c0dc814b080a255c3c5832509ca17ac2f7857f0b420eb41fe80dd0ef209dc32486410ef6190a202ca130372054403c84190c0a180434b84e50f1617ac3bc8277064a15fc2fe877b0bfd052e50981b90362054420c86ad08fa17e4272878b08be12b419282e90d2e17ac2f785890b420c241d582510596101409a814b09051a5e50981b900f218140a8877288fb284c0d881510832) (ReplayFast.packedGroup 6 0x5840b789230d01067e0b0819f0c960ede26f8756870b196426f8794807b263c1a1834b068e0d4c1aa83b7007a0e1430d809b82c212a42a9809b0c4a17dc2d486228aa7058425481690396154c32783cf086a0dbc28a879c8aa705842548553119916a621d85b28aa711bc20743d782460f5c27bc62d0cc21aec30343d782c223321c2c03d069605841a98355064a139c1c284b71196102430886190436140c3094385864a0c360d181d9908a182a0b1c40302a6008400e8115049a27d451541538fa6100a091c6230c9e1aec2fe403d931e00f4256834b06aa0d0c27381230c1a26c40d886cf1086105401941238246186a01ec123076e0d0c1a5834702c20d4c1aa81530b0e1adc2f38435007a195c2a983d70e3500f61a58161076e054c2c385e709ce0c941aa8353131e10d44cc86b706860d1c01e864f02c6190201ec1610bce10d44cc86b70b5200f41ec83c909ee15ac321816f070a18d201ec161086a266401e865f03b2190a01ec161086a266401e88e502c70dbc17381b711c6131a01ec161119610540d881b7088e17ec37d863104a2131c0b780650be607341eb803c82a7054c2f385a909ce0c941a5835506860d1c4c7830d02460edc0b08353086a26642d6863d0c6618d431884f702c516b61db843502a6179c35b834306960d1c091816106a60d540b7856b07ae16b42a986568b5b139c1a5835506a60d0c1a3898f076e048c192830d02a616a40b085e7086a26640b7856b079216b40db8163119619522d6c64b0c82190c2fd88e50fd21e3c12884468aa705843308607033e00f40e684c682c7139c36181b706aa058c465860482a70d540a985f483b306dc46541538a9a054c273832506960d541a18347131e0c3409183b708de05841a9861b02c61b0c4e081d9088e09443c7860c83b31c140ec863b131219220b1c4e7064a0d2c1aa8343068e263c1868161081210540b184d9070e1cac31a863b03b30dbc2814163882a12cc20484e7076e10d4091846f069605841a9846b08d2008c0b186130e3218c43f4816f0b21058e0718217043207640b1430d90ae06c4367805f118e0c3407a838700661364465889a82a70d4c3084123876e263c1a1834b068e0d4c1aa832509ce0fb425481530aa61b9c1c384d908a2048c2d9867f0c21048e2de86b702c20f3c21a8681085e05bc0ba81230c6617e431a803d86de00f22a9c4a902c2161c2c585b70cfe264c3404153931e12a41f683b706860d2c1a38355064a139c42b89b103621b3c085840900be231c07a811d02a613641c3830d0b1616dc34544478f3205ea1dbc98f06860d2c1a3835306aa0c9427383b7088e19dc24bc6590c12198c0b08675119610542d681a3092e0a0c4d881b70f3218fc4ae817b0aa621b233ac36f0cb219d438285028b5b18243318161119610540d1828313621e6431f8a2702f605bc03282510be5140e11f8437123e16b42f14447879e263c25483530cb20d54304834b0cc60d0c1a38161064a139c21d865907da161c2d98295070e1364228840f0dd910ee1b786b70bce1a040ba803d039a10ec26343b7888e186c273845f0e9a136420c83b70e05111e4c7834306960d4c1aa83ed09520f3c426898f06aa0d0c1a58347064a139c45181610c2617d410d84470e5a140a223c60b096e236c42b86cf083e111a451c1a3036206cc42d860b1342184c51e85f4909b0f3c254834702c224c428f85310c1a20062fa887b0c211f2e403861088531f2c3a843f386d60ba428c842911e50fbe30683ef109a27dc4a1833d016b106427881b3016a07d43d8819b09a2047426c808108f6228a1f7c60d09ca1f0a000c36f00010ac63bf82610562008a1ccc3991001051e1f9814707dd081610284c291170cf40da81b1000d220627887c30105218619e87628fff0d4436a47db837a1f12397c72f0efd06660cc840689f70ba41b584fb06111d560fa88568e9b08d426c45a3836a168a11dc0470475065627383970eaa1ffc0ca837e8d930d143fc826509e61f6a057c333015d0eee1a58760873b0d2c364421185d20e7209bc1b10b860d443e183bb10c2003c09b809d0e9a00641088936909306c40cd86a9019614ea421c1b1022e066c35480cb010120561a687bc8f9f1e4c184405d86920172372c3690f9d1a9e20f86a685570aac37247e386d61d4e1c4875312051f5e1c4836f09ba205406947d186a212ea1a0c345001a107413283410f4d000635b800105cd1f2e421897c83db0f5c21741c182de13f427c851b03da07023cec1610bca131a3bec4150fae19ba393c0c30c2d0136252804c8e33137c51c44a38946222a02ec0cf00b91a264938688831712ac0c54329893e0ca22a4c1610a9105de27081768dcf0c1c373417d894205f2384c4e30f390ade1e382b68353138c0d44559893e1562343c4e10d0d009627080248d3b0bcc384444f8942113a1c8c1610e4d00a61e78028871f128c3be4267864e0e3a0c6c169031906be24f8880825b12b41c8407f893e230a027c4a10e31002e027800a800b001403f4081800a020203dc8490c0501d603a83a1073e1b5c0ce8315099a1b4a03ac07b025a067403e8023115e242c26c873d09ca01d42fa8267035e186a133c75511a106be30e81af0eaa185a0d7c4db02c213a44b285ed0bde1ae42d089df01861842096c1fd0dad)) (q (ReplayFast.packedGroup 6 0x68408e80f701ea04ec1be861b033e1d6420681aa80cf032c01e80668197139c01e84b9135e010c269803108be11ac23483f90552008c0d080e101c606f2033c9af084a00c604d803d09ce019c43987bd0dea2234018861480cf026c30c803d09ce12e445487bd0346032c34f86d300cd032e30a89a10271026e1cb803d063a032c3d4841d09ce00f4021809b09720e5c228861908da178409f825104fe0ef41e28367011e04c443a86f5120a182c30681cb141e131a065c4e7007a010c3d4809b072e032c235846906fe25e401140cb89ce00f402187a9084a026e1cb846708ca11e401183c5018a0c72021c03d09ce010c439869f0da6026c065839709b204fc0468473063a02944c640fd931609c2065c04309ce00f4369860d0136010c273803d0972068c369869f10e6186405b80b9014a02341c380cb0c8217ec322833105d20f2424e87168197139c01e80430d3e186425c81a30c2a0ba424e85f503ca05bc44b40b982de248c334864b0c0e0ba44c4854d093a0f5205bc16f078e183c0f2849d0bea185417483848137139c01e804310e61b4c4d784b911521a7c04d86190346019a04dc4e7007a0e5c26c813f063a09fc065813080cf019c3c1860e80cf183c30a80670c3a127421e899880cf17ac2a7860d017217d2021c0430c36053c01e89af081202dc4d080430c32019c43f84250136118c491860b01fa18cc3d183ef0b22184a07ec9230c2a0f1c17485df0a622002033c0670c15023626c89471235019e30c814f09ce00f425c81a3135e02dc4d08043084a06f4046806708c60dfc0f1805f094a03f42a689bc81fb22f41ea408d89ce00f425c82e305d218541cb837f063611cc04686eb0606184a033c3c71246129420486150a3a144c2b585150c22156c28285b70a9a1504129880708861a94306814701fa03fc30781e500ce252404f87290a1e08dc2ba8228829f00f44d7842309ce12e40d18409016e268402180310c36183430e8615072e0c7426c805f03c60c6c1288690806300f44d7842309ce12e40d184090c3204e443f860b060e248c2f08929120a0ba428e85130b7e16dc30d85f50c1a18740e5838508a61a2c014803103de1bda09cc929120a053a05bc9a10086139c30c803d125224144d786b3132202dc0fd84d9070e0e5c30a81390846053e30582e90c3a186c25485150bca157c30741398c2a0ba448289290c3612a42fa851f0c220cc42988294816f08d43a681fd004604c416b82d50849010e4d08619016e00f427389af09721d84455840903461874308860d0d6626443078043032a1852021c60b038e17d42528433079200c44cc84df0bd622141bc85ab10b2010c2f1844301fa214a05bc619007a139c25c860b034600f44d783c90ec2187421984e71156184420484b90312129405b8615095a0ba42c885150a3e20ec30985a70a6608c411b823d07be0e0c07e87290272078c26c8387029e0bfa09cc4ad093614f41c289490bea06ec30740c7895a164205bc4e7115600f43b084b906fe0e5c4f882c1084d026e0fb81f9004608d401e82d7041e1d9a01ec34b0c26139c04d803d016e07dc11a81f9004611a40a981b703ea031c05285e1131e0d4c382834306960d1c0b08355064a04e401c8185030e071410581db01f211741698407078609441b384c70cea17ac0b685ab0b120f0432a878f0c7504e6063834b02c20d0c1a3832501360d4c0a982e70afe17ac2c085050af6161401e80b703ee07e40118469036e07d405285e1131e1c1433a836f02da131c0e2818301f211741e084070caa28ec31d40b78136054c0528353018e1c141a1834b02c20d5419280b70362210c2e680390272190432186490df6140a09cc1610c260b9c2bf85eb076e19d205cc16f10d902de192834306960d541a98347007a078c04d8153014a031c05b8251027202e44a381ff0dae11ac20340b78bb6058451885c50cea137c05b40b9807a0074259809b02a60d541a5815509aa101c22e8183030e02e4222415589aa220a09cc1e30bb60d1c0b08a31027213541ff41398bc2058412885c50e3219d2063c09b02a6029401e835306960d0c27388cb082a06c40db8447128e05544a6821b127a031c09c824a82a700f41aa834b064a054c0fa88fd03b1054e0a9809b007a078c1a1834b068e05841aa843b08be106450984010346042c20985f90c0218141e484ad0e15104e306803d02a622340f1834306960d1c209443b82a6223401e81e306860d2c1a3861d02da1834209c413034e182a209c61502c225ec1c2c4ad0d1d05b61a1834b068e0d4c1aa85fd0c0a0f24208843302d9054e04d803d06860d2c1a9835509ce232c0de841503ee054a10dc70d05b5026e1a1809b0c2906ae2fe86410c4605a40e381ab0b05067e0b086610c9e24b431281690825026e01e855303f607f401184e703ea0d0c1a5835306aa0c9404d82d708ca04d4204841f0c2618443ac892902c2186411f83dd0b5e141c10d891e81370d1c30981610136179c0cf84a90b5207241c283b7087618222d4c641087617ea04dc5870c3a186c254809b136206c421288e1113a017c4bf419f833e19da2a9c34306960d4c1aa85530b0e18341a386110bea21ec30d45538686248c1a5834702c20d4c1aa85530c6a18cc2fc843b0c790ede1b783b68aa7186c1a1834b068e) (ReplayFast.packedGroup 6 0x39430685a30bea0cbc06e83ad0b36179c069839101961862072c36b071210d426f84ad042217d44fd860b0942059c1f940cb869a245a05cc6510cb61dbc3334037806a185430b80e5019600dc30e8a01006a02e449383ed01ee18cc21a84ad071204c41f980fd02ce047c3e6413182c2128408fc0830c4503f61c484ad0f220fcc28c85eb02e605c42c48223061103de228861d140200dc05c809b124e032c07b836b10c603f42cd8487095a179c4aa879081fb0cb41c4836b10c616742c487ce81ef191c320836b0c620e241968879095a16742cd85890bce0c243b9825109fe1922072c4510c3a280401b80b9124e032c37880e50c2e0cb41c4836b0f6a1d5c2ce84870b121c1c2b083b881cb17ac2f7854f0b421ed412f40cb806a101205cc035006e02e430e89270c2e23440b080cb0c8a19041c487350e921d5a065c61111a2184c30a807f0e92218a05cc6110c2e026c04f80cb017217d2065c0370c1d02e619c861d05a2114404d8a01006a138c06e861507120ec42ce859b0b12179c174838907fe09441848487086a1e4204fc1b50fa100de01a809b006e01de27489dd137500de04d8a01009e00d430e803700ee185c0d98451080213fc0db80a5127a008422e83e908622234027809f0c021fdc2fb84ad0712137425083f2814b0fac07a87de813f06dc0d984e90d620c9422884ff0c2a1144200810b04a2183430583890a7d01de04d89ba809f06ec3e840378bea00d430e809b0c2e186430a8433012a09bc01b888d0c1a12941c484ad09ba0fca01bc4e9012a09bc25a8627064218a430f87ab064a0ba44828716806b026c01a8037002a280401a804f0376026c36481b7034619740ec404f813626ec01a403789d209da01aca010136114402780351196208c1a186c711a226fc40c861d09b6027a01ac04f013612ec500809b08a20d241a1881f009e1b1c01a809b096e136c0b0861d0bc2234434480f70196278436f8076806b2804027809b08a20ffc18b875b06920d0c19284010d8e234c01a80370072058446885e101960294309404f81ca280404d84510172013c13e84008197249c2bf85eb097d01de32e85ff0c8625dc06e8686809f013c00a892701721784500861d0136114400681bd00ee185c0658265068a07a440e40f791a2058445d40b9802a03944688161124e013c30e8a0108a203dc2f088bb017103de00a88d11032005404f40b981ca0054027861d14020d0405c89e081cb026c13b80e5099a1a62072ca0101361144200881f002a013c30e8197018f17d430786110c2e18340e4836b03ca06a204fc5f50c1e10d415785ef0b421c9c3084047808e0be2027c60f002a185c30e8435002a249c0dc84511402207c06784550346253c3c186110c1a182c1b582d10942013c4a88915040a0a5c2f685e5085604a405f80a3013e0bac28581c104660a92055c389051902560db89ba80170d44074800b0129026e0638201140210542f080ab0812005430e86110c32185c1e480d30f5a1374168836b0bda17bc309876b116e1ae42d088d5047a17d404d833910ed038e174868281c30d2c43940c7802a249c50084150bc202ac204861d018e185c065c9050c221864307860b06d61e441e487ad116e17bc30982310b42030c43185f50c2a033c19f860d0072113a063ca01082a02ac30b80b9801e184430c860f06d60f243d680d30c2617bc04e85a1018617d204ec1b906a2027443540ab8156187205bc0150dea06cc0fa84e9068a1364268819d00422312055c41d13fd029617182f6813711c423a812f02860572047c015124d02361248421069a0a3c14582bd055502261ed815080cf233c46e88f88087235c305403d91fe262c1278302802b139c01e80150d4e26bc25c84210086019c1bf808f0135019e00a84e70086264401e86a70c3a1bcc4d784210d62185430d888d0812019a021c4e7007a005435389af0842022404d80430dea21cc20486b10119026e1cb831b13d20aa2044c043007a005437a8873135e108420484e709721ac4353820d01c6022426c808d06360c7416380fc811b185430e888d00ce186a044c4e7007a005425c804301a21bd4439888d034626bc21084090d621a9c1c38397076a187404683010072185417480670cae181c31e8331011214bc395406788a6182c2508066811b248c30e888d068e0c4430a897507ad019e1e782e90f95010e00a803d135e108427386b10d4e010c1cb8067011a11b40554067872e005401e89af0842139c3538399027e039415e81308087139c01e80150d62186c3078015007a26bc21084e709721a9c30e86150c2217d433f825305d216cc2dc85e70a621e3c30681b1009e182a018c45b1389005e23f8614802b00f427386190086114404d803100ce21cc34f86d3135e12e420480b7014a11ac2348165046a178422580170792005200bc5e10c2618341a3849d02de005c32080c70c89005e38c85f50c2a0cac24b4015802a032c00b80b905b62252065c01906fa0ef415382fe8173127405c84c70392183a05cc5eb0bda16ac2e083df07ba03e41188303030204ec08f842e816f019c273803d0972068c369869f10e6026c30c860d016e02e2033c0310136010c2288619007a139c26989af0812032c033846708ca11dc23c847b00460ef41e280e101c60d9c44481dd0c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x46609481b102c2026c1a88325002a07ac08c8a1309ca26c405a841f059a0b4c14a829303b712742ec864909c203743a94119802a096c00a809b006e184419280ab0231063e26e82828233187430b84dd06d6063a04cc1eb02c2026c1a88129108606c414880950dc61d5408c841507f6076c04c899a825318441608129012a026c192801503d602ac109891d054e236420a8037050e18f2109c2c1025225c404a816101360d4419280150156122446c8415006e06b437682130b6a01942e4869a835b06b433b421389161224243839b0dd906b6337816506d60e240c7c435050504a60f586150c1e026c30681eb002a05841a88325024e07cc246848b039207940c7825f025217420c7c1e5039205841a885db064a1234245848706d60e243ea854f0b121b640c78309082a1e5a093c6330bfa194432989b30c81026e00a81eb02c2122c4cf81ad010607cc3878a070c2a1bc40f58161002a06b4041899f03e61c3c503808f006e02ac243809b0c0618e421a81268137267c0b08015035a020c0f581f30e1e023c503809b0c360aac3c4409b865a07ac0b08015035a020c4cf81f30e1e281c04780370156122c24384150d62026c265843107fe1c7412882450b9107ce1668a0905a60cb424e87bb072506b60d886d3099e067402f885702161ba44cf801503d60584007809d12e2105430886150156122c24481ad065a217430d41ad89161224301866f0662217208cc843021206c41488161101206b417e8053045e21241348119130207cc01188ad018a084a160c1eb0c290a3614686e7065a17f20f5c93b0582058419e81eb09b61b4404741eb8582058419e8015133e07ac30b861d0c360aac3c486108557171c2f384350c1e0dac15741eb85560b1c0b0833d133e176c160801512e21ac430b80c703d5016602c884e85a7127432a42cd893a19b2163c1610556020c49d42c192e2058415ec33d0e1d0aae0b0833d12e20aac20f86e912750ab635c8788855700540b0833d12e202ac243893b03621b4c41284cd121e094430886170c3a186c2d887448553128431142a7893a18ea152c05301ce14ea124c42104910a5e156883d00790a5624e860485271274339428f801e0272146c32f0dcd0a2e1a683250cca202c322865109c61c742e582d106b509861cf8260850f122c244875e824f0cc403282870c8e1c7409388a0850f26242a886b913cd09261248160849b008400e824c85070b4434b871c84ff0cbc2fa427d89de18ea093c6b90b15018e031808c815725c425084090156025430540ab82c2049c1a58a0502c2049c1a8833d06960d3419280ab081e128430586170812122c24386110c3a185413e87b5071226c42ce858909961f3a055c16109421394307860b06a20cf41a584091362185c2fa861501561832125c6070c7a02ae1b580aa813705841f383e9048e040c3e3817b01361172093c015081212ec0d184b509b61284093824b0c161ba40dc81b70c2e07ac308827d85a2183c2fa860d01ba0ce41b583b30b4a142447841eb89b6123424386090c9a18fc18c80ab0cd613340f288f1063a07ac2b2424b88121e2a093c409024d09261a68126847b149428841298a9a0d7c40841278eba0582030c1270252018211ac759097d08ce27681f509b101be037831c8317062c18742298bce0584468875684470ba4313415582aa19a210dc0151409084635e865281031aa442b81fd0101083e31c84e10c610836355819a841712dc25c83450849022e0458184840306ec16c41978376065a0ffc73f03621b1446d41e9844215bc21b824283bb106c38141d78c5e054c14141c18f5618a20d5c38910f228cc18441a9895a18d40d0c8e90c75067e3bf891881930d443f28747019203a20cbc4f10f8906561e3843d145905561e38666826705542f38133039612840ae4155802a05520c0c0150c2d05763ac84c682670054099815586d6185a099c5430bce072c25084c70ea210c426d8133119610540ca41338a8605540e585e70942131c218875109b604cc0c0815c8267005420f8133137606561f481a310a106062f38751002a0f3c0b24171832a19aa0aec5e70396128426384310ea2055400a815d0a8605a40b881530d4a03e41f4841f0301065626e8664830325540b284ab0ad60b8c1748995067a10d4335417186a20d241a389230ad505760e5815d002a179c250896d0f2905760ae880d0c39057600a861702ba183a0b6c4a90c9505762f3882682ab150c2f38155096a12ec26d81a309821a9421880f907d105562f384a10396055420f808f0f2a18720aac4e9096a107c0ae815482cb19bc26e867682bb00544b741558a86072c25081690ece068c0bf8039002a179c2618367060223420a9c60d034e17d20a7c2cd07160eaa0a3c5e703ad04fe110824282770f340ba851480e32424038819c82730f2c051872910060a4c33d41318c12193431f89890cd5047e3c3832704620eac143882081fb108436040f781a610e42f540cd80721e7a049c33d0eca2184003403d867a243c18f80cd0079018e21082490d8e024c19f406180c6018433e40e593f6020a023c337008d026e010893c806f005401a86150c2e026c30e8a01006a00dc07284dd04e60fb4307843509d209bc40a8a370c1a0ba40b080fc81cb00dc500861d09be185c21a838906d6) (ReplayFast.packedGroup 6 0x9bc109880f11f61aea066c1b50c3a13943f9402d85c60dc424f84dd11221d2c2f585e50bde15fc2ae85a105ee0bd41b08363029e0a8439b8027044202fc12180030ada145c22b81250d25006600481710c2e0dc400c86f5011e0334448802d0bde168430e873702c6057c04283350e7605b41fe415f82be12a4419865682c7185c1b8800900321bd404780cd112218742f585ab005a124c247849f106210f40e7880f02c605ac0be4163839e0024066802d10621bd430b8019011e224440785eb0b5615fc30e8163087a09040c141cf8c2e002400c86f5011e0334448861d005a20c421e85eb0b56123c24f81b10dd210241ef80f9030e00e40c1c58d0c2905ae1ef81a3081212ea0b1c43d093e1c943b88668819b002437a80190c2e03344a780f1838a072438f80f901ed033637a808f02e2185c1b8849f019a166c30e8737129e07240d885930c81033604780a78bce259201fc1c5011e05c4171861706e2127c30e8737007e0cec0e885fb11ce190201fc03f066a1cec17b80cd0c4100fe0af83270ace00e43cf862311ce17da016c01900121bd4047817105c6185c1b8849f05e622442f585e50bde15fc2c4855d0b420d8c30e8737007e029c28a802d02c603c40d885930f9a1524320874b00721cec06889210bf9058e1ec81710c2e0cec0b5815f064e1c9410f82a10005029e01f83d90032002437a808f112217bc2d0861702e20dc430e87370bd616242bf849f014e03c419d811f02bf18044738650823f0c9c410822511ed03c631386230842047a053c61706e200240b880190dea023c44885ef0b42187439b86e9079e1f2201fc0190c3a24a4004817105c6185c1b880190dea023c44885e50aba0d8c24f8515005a00fc0c4815f036228a41718371011e22442f2855d06c600b41b085ef0b4217ac2bf85ed093e1d2c17b82f5029e0a8405380bf007208840c380f901ee053417585210a2e13d422b81e701e1057e44885ef0b4217ac2c48371093e189c310862b0c5a0c9c3f887d7138e22cc133852c807f00240b882e30c2e0dc400c86f5011e22442f2855d06c60d842f785a10bd616242bf861d0e6e129c015c155064e208447b802b044e089200cc94300121394369894f02e2185c179878b0f8223f42118925113e13840c14009807e002437a801909ca1a74369811c8033002437a803f0032185c1b8849f05e6023c01981b10dd2236c20480f902be03de326864901ee192a019c60f0c2e0dc424f80330bd615fc1bd860a8067023c3c884c30f02287449a4009807e006430b8371093e0bcc1a2800909b6139427484b10e0a00cc46d80f900f6057e0e484c880f70dc43268649015e1902019c2f30066058c31040338bc201ea004c3450032002412c8019007e0d143ac800900f60bcc34481b104150026192803f00120e7c1d0831509ae057c367811c80130c9401f801900121ebc0fd80330239002600c834513521d644948325007e185c1b8849f00121194119811d03fe03e410d87690469047647e81ce80131aac01188a700fa0474191800904e10966212826e80f70b8c30b8371093e0bcc0bc82bf0afe17ac2638391143100fe3fe84e50c3a06d44df801909ca136c20482e30c2e0dc424f8037046a1d642f685e50b82157430c861b12b200fc1c681de8033006442a805c8033096430b807b04f2108439e801904de06c432685fb0c420cec2bf85eb00fd09e612c80370c2e127c20782790cee195c145c435085909e630b82590c3a078e460861080f7096430b837105e613840f181a30e7a0b740e488910bde168430d807b01ba0ecc416861c83c7185c0f184bd039d078e30b8259093e0bcc0d8873d00ea215c0f183650c3601ee03d85fc84b313943878213083e12dc3fe83250346073e17981d883070dc424f8183100a1d2a0c1c2e306e221a42fa414d85c617ac2f285ef0afe15742d082f706c61cec1b980270095016e2f585ef0afe16841c7873b0c46016c2fb410584f20292059c7d70c5501462fb86270c3e0ca42c382e0803f127c45f401989b6155c0474013836e232c25b88e11012060c00983e5029a04140288945008a1e8400c801f039e0b7c1f182b2802722d400980b282c718a431785f70c46189431583690afa0e3a023c63f0c3e18ec2fc86330c6a10441e48046829310541ce8162808f0b8c0234093867a13c4049829709690516424899a82271c4c2a58720821b12ac20585b30b8e1b7408682b704b102de05b81f509d200540a440ad84de139400a845f0dfe02b40a88269028900ce3fe81b10d9e1b140898032800b00144c5899a850f139400a841908be1be4044426389ca117c36a84d906261bfa12fc60b0266171c508425b8c1219c4335863f0c5e091652381330b0d08261758208845f14ec4a241eb80f225c40a541dd9192244c2f5835d0a39062e48082ae82e3096c30a4149934606cc13780b503360674236876c826b107413141298cce034c33541198836117c0ee813480b322c402c877480bb239c00780c900b903ce06e874a8043008400e83a281e303c4079814881b3126424686a30b0a062a055ca4507d1026e29b859901b102660b080990ba625c204cc93b013600540f580ab02c212242438129023219443328a09042600dc0b8866b05a210d4238828b0b921d5404c85b502160fc2109c4e50ef5)) (q (ReplayFast.packedGroup 6 0x25418688ca80d3002400c800d00420a1c2ed849f018e1752010c41d0ff20d1413284e50f4d006600c89fb00d201cc00c802100d313a4100402180321fd40b88617003210741ab878b0c3a137400489fb06e2127c26583ff12ce094430a85eb064e162441084ad0c19006600c82f300d21874272845f0832098c03b84d9058a00840a840698c2e0dc424f8069006713742378349033e00cc23584b508021d6c266811500dd01a630b84dd08de00241718371093e0bcc3e6806d00e2259403486150bd617bc08385890b42132c3c981aa80e306ec4dd406d85e61f3423780370c2e137400482e306e2127c20484150eb202e40d0842d02de19541e48a2c80d311bc30b84dd093e1d640344019899e006202dc4ad0652161c410403f8c220e3c30c4033882a00dc11a8449007d006600482e30c2e0dc424f82f30fea006430e803709ba00cc0dd885513761ce40b88a37046a10243ac80b9050606842f584ad0caa05bc41f40338c2e00243fa80190c3a137401b82e306e2127c4b285eb0bda17bc2c486b90b4200ca01fc4dd007d00ce26e87f509aa00cc01fc409082a016a019c7f5096a0ffc192834904a206ac30a401988be10640cb89470111002600484cd006500260048019019e05c40da82e30c2e0dc424f82f311960b6450980370e0a1d6430e842d072219542f283c90f6d00ce0048019036a00cc23486ab00e100ce00c81b50012185c24f803303ea00fc46582d914261d6430e808f00d31c6403d403f806607d40048019036a242c30b8371093e136c27289650bde168401f405b8eb2285201fc4db0032139430e86170012033c0b883710e6e07f409a86108067002400c80cf02e206d4171861706e2127c17984d909b6139427489650b4601c40ce819b0bd617943e681170afe157417a806d06c208c4134879a8033002400c872f004e00cc00f84e909b100ce17980090032009430b8027103e0b7408e402788d211ac0118481102d009650f877f004a1aac234801e804b06c4367885700ea0b9200fc6ab04da066419140198012185c1b8849f05e6007c00c802512ca052c4b34025803e2494270808f0212284c0d1885a80330bcc004801f05c6185c1b885eb0afe0064270808f110e0424310401985e6002400c801f83661bd41ac841d1375006630b837105e624940b885ef0b420eac16580090032187427284190f1604641ac40198c2e0dc42f785a105e624940b883fd07560b2c1d682e3093e17ac2bf82f705ea08c42c4800905a217d406e80870c820c2c128822c80130624171861706e2127c179800902e200641928125003e0d6405b802509b61394019803f0bd617b42f285ef0afe16242ae85a105ee0d8c1d683fd0c3a053c01380bf106a1fc429686070c0a10f40a0403f8066006401284e509b6002400f82f306b202dc30b8371093e260a019c019004a12c426d801f00120bcc01988e1007e22440e28185113a039c117403f87b2006401284e509b6002400f82f306b202dc1398125064a05c4171861706e2127c2f585e50bde15fc2ae85a105ee0bd41b08363075a0ff430e803f004e0a6c1108835005a000c1e9860680670f6400c802509b6002400f82f306b202dc1398125064a05c430b83710066127c4b340258012007c179801906b202dc1398125064a05c430b8371093e01a40d181b1004a0f64019805b0f02216a02dc62109c2259a019c2e306e2127c17985eb0bca15fc2ae82f705ea23bc1b08363004e0a6c11083cf000605d428e4025836200640d18009003e0bcc1ac80b7024a0c940b882e30c2e0dc424f803310b6185427b84e10d9a009424184a700b501a6004801f05e600641ac80b70c2e0dc424f84b7081210842118033011e236c07880f90991007e00c81b506ae007c03481c5039219040fa84e9042e02443d84069801200641ab801f0ca2195c0428125064a05c40c482e30c2e0dc424f82f3019a1374448874b0bd617b42f2857f0b1215242ae82f50fe2099c17683610536088406080690a5a14ac2b781e90282090a066c01906ae007c00486510cae0214092832502e20b8c30b8371093e0bcc0668655078e058c2c3882104aa05742f585e50a9214742ae813b05da05a429b87eb13a5007e00c8357064a00240b8861706e2127c179815f003e022c06687110b0e058e2f3815c81170dc426e88990e6d007e00c8357001205c430b837105e6071400f84db09ca13a430e87370b3a152401c879f129d007e0af800902e2185c1b8808b0c3a137439b801f0b35022e0e281b508de072c0e480cd0c9218ac0fa86e30116085a0afc125001205c4171861706e2127c1ec838f0af615fc2ae85eb06c605740df89290a29049600c83250012185c1b8849f024a20c40af816306ae1efc248857f0bd605720b1c15f00320c9400481710c2e0dc424f82f306b202dc0b184e10e96037430384a90c01057e004815f02da07140d881c902c607d427482170fba1b8a0afc01900120d5c3df801906ae071400481251062123c19282e30c2e0dc411f870103960f8449c880e824b123c00c8325001205c430b837105e60f6409284dd005a07140b58359010a057c39b859d0a9200e43cf816d8396203a0b5c617001205c400c8325091e0f64092802d084209bc0e4816382da1912092c019064a002417980cd06b209cc210861d02be) (ReplayFast.packedGroup 6 0xc2b685730a2e004422b8121088207b201fc49f076e183a015c49f014e166a00bc0210c2e187426e82f30056249401f861700120014000817102f20b8c00b402b805600fc24f861700120014000802102e2248c171837103720d5c41789830c2a17ac2f783270afe16242d08044805700fc30b8009000a000401081710c3a248c0bc86150056195c32581c9011500ae1b8874f0056190201fc6150002267c01f8357064a02542048617000a008430e80370c221b940d6403f8002267c19280950c2e002400280210c3a248c1798359084200fc24f8049008e181c3eb86728093127c31d87d70bf1011e0b781950c31011645082f7075a017c01c80d1012d00fe31b86690cce055400c402180021394010877902e2108c04a82f313a224940bc800500120b8c30b801786e2127c00b85eb005a191431885fb0e2e0f3c325402d89c21b3200bc92305e6153c2c480170c2a224c015c3cf02ed0086272800105e600ac010870f083e237a010c2f300561f340048005124605c401089290c1a0b8c24f861502de24ac3bb402b800a0024171861706e2127c01589290c1a05bc30d84ab0a2a15ec01f402b80022364272873f0012185c01685db093e008e2fa86790c1d0006305802300560024000885502a613a407e861705e60b740ec402b804200ac00482e30c2e0dc424f80418c1a059c30789b90f0100b6004860c8057001430d80091179008e0118005001224a40b4802b117a186a015c2e30c2e0dc424f851d0bd6072c0ae402380020c1c002800905c6185c1b8861f0c5a261431584ab003218bc2728779111a188c1998494803312ac1718371093e137406980af087a102c2f388f3116e05cc11c845302190006002800905c6185c1b8849f02e2248c00c80850002008c23784dd00560c9c016861f0c5a261431580d3087a065420585eb0bda179428c85890946050406c82b9025a146a016c4dd05c60dc401685eb0bca17bc2bf85890aba16841b08735094e0c9c41082c3044e047a016c4dd06e21e0406986730dca00b2015c9230c6e189c09481550bb9008e00080190012001449182e30c2e0dc424f861d004600ac31b86670c4e055432281670a2a1d0c2bd838f0ca100ae01180190c3a00040048005124605c4171861706e2127c193802b0082011448185790b0e27bc340404585c60dc424f863d0ce6059c11f83c91081010630887430c1d00ae316862b13a215e431140238032187400080850012001449182e30c2e0dc424f84e1008200ac31689d10046188a015c617064e13840048005124605c417183710f0213ec2f585e50bde15fc2c4855d0b421c941b0836304ea00ac4e54041924618dc313815502ce21943c040018c2a0004010c0050c3500063058617064e00640428009000a248c0b8800104a613ec01184dd0c3a107c038860e8003185c19383d9010a00241718371093e010430e89d1083e18cc03881670c8213843c080010bd6161c2cd857f004101061ec80850c2e0114016c4dd064e0b8c1b8849f005a1adc2f38569028e0bd43d981af06c2088441c8242805b137419382e306e2127c2c3859b005a0bdc2bf85eb01521ecc2bb402d89ba0c9c1b8859b075a161c45080c11042095402480410aee037c0ea8535005a0f4c27a404589ba0c9c1b882f30f02074411485eb005a161c2cd857f023d008e193849f120600042c340198c1617d417989250012054c35d40058012185c1b882f3003200140b88925008a008c30586bf09c208ec2fa4023808a00641798005124a05c400484e9008e008c4b4830d1425008e01180090eb2011400c82f3000a24940b882e30c2e0dc424f84dd072217ac2f7857f0b12168417a8987075608c4165822d04a20144300833b0c4d01462568706808f011c002801905e60d6425a4047808a008c00c82f3000a24940b8800905c6185c1b8849f083210744b4861509ba06840d480470d1a02ca023c4dd06e217f40578604808b001400c82f3008a02544cf841d06b10116011801905e60014492817100120b8c30b849f008a052c270820f139e19145128648808b008c00c82f3000a05c4004861706e2127c04782350bd617bc2c485a111261cec2fa4023882a008c04a8079011e00641798005124a05c400482e30c2e0dc424f804504620bd42bf85eb00fe1872022c08f05e624941b8849f07d627f408184bf02f617ac2f782510b12168444983fd0e76016c2fc4023882a00140b880190012185c179802309d21ac439c804509ba25a422f8723020a0e9a022c00500460bcc2748739082a00640b880090c2e0dc402880450afe17ac3a8404580a20f64179892505c60dc424f82f5130e0cec11881670c02105c19484ad0862161c2cd811f11e9008e1ec801905e6001449281710012185c1b8860b037a1afc3c081d1142613842f585ef12d218542bf85890b4200b4247811e8043047c28e4005800a1054036400580120064034806f09d2003401082f3008e1b0c0db800508d211ac1fb877f004607e419188c7018a22b410c4005836e267c274800d004201cc002877f074207dc2038045114900160db84e909b20c8c0fc800480e709b413589330e621362037c26303f207dc3fd86fe808f1d6430b82f305ba002424f803703ae1c14023842d0bfa188c0d3812280db01a427482f30032185c006802105ba))) (q (q (ReplayFast.packedGroup 6 0x156000800f1252060400a80710c260d3436986e909b6102421185e106d603c426285eb0b56186424e83df07ba03e4118871f126e175a029c161002a00044e686430d9a17bc2d081810bfe03744928171075900f6306803d030100ae00a81710c2206041b586ef0c39009602a835103721f4400a809d050a217c0c380bd0609003e015861500a60054032800f00f206c415180250e5e0cf4362831b099e0dda03cc053001e000400a8079013a184a03cc065082a01c64b8802280cb01944f181b10d8e0092032c9e30c1e176c032818106d6183401184870916026450585650ac6153c2b487210fce0d82011c1810bb6008c3064065800200544ad83be80a727ec02987f90682136c0f5405393f6000401581810cb6191430085c30196068c0d889710cf21832015c02b000900f62c4803c80570ba403081810712014c24384ad0c1a06c4084802b1046232c19284db0996133c27f86cf06d62594128805f08f900ae0308109006e06c42e181810712005404785e106d600ac2fa81c900e1018609b80e480a7060413f830700ca01e40d881091086170c2e68053043a17d430c8705006e0604307861d01ba0ba421984e3142a17242e385cf0b1216f42d088a10f1a018434a407980ca06041c483070726183403c881509b607ac01b85f505d2291c4eb85870c9a16f4040407983020e2418383930c1a0ba400a8079010607cc51285fa80f318340c08307010d01960c0830700f2032c032860d010f00f40c08389060e163c2c485550b3a04c4047836b0041019603c841503020e244d884cf0d9e017c45080650b0d020e27081ea81030ba41e4883701321c5a03fc419015901ee2e682a5113901de3548081028901d600a861700e7186c30a8389095201cc196825300ea13ec2fb407581ba0cb427087e280e70e2431185fd038e0cbc06e82a906d613843a54071865e03ca036c06d005e1874037c015005e103c01b843504bd01b6017808e80d300bc30e860f001e005415185f50c22186c1b580c3055a167a017c02f057a0012017c0010c26186c034802f060e06c4004860c805f00bc034c4e50d8900be183802f0c1a002430d402f843626a444582310c32253c2f440098c2a18442558009006e0cf400a802f09d2267c13b84090c2e187449d828a805f12ac0048015011e183c30b836b006e103c30e82d100d1002619e801502de062417984e50e1e1e2c362892900121d6420481a30c1e185c4b886110c3207940e484e10cf2008c1b5802d040a07742f48913010621bc2f580db046e00bc3058545009901a621a818a80cb187426e84350021016e2c3890280a3092c334404b807a185a004c7ed001101260558403049a046a023c6030ca619940328193006901163ff87da807f161c01ec5f5148e185201ac17101c61992015c6490c82191c326849d082210b200bc33d002e0c0c127822b007900861d583ad05a2121200dc107037a232a00cc6270dde188a00bc33d0729004e166829514120a4c0ed82d28023179c2b4836b0f22122c04c83608013024c02c40058c26000600a800080071054365814909e6155a000c00100421872000c021006e000430b8005093e10d40018657081e10b2001c61703c6000600b8001068a267c3078001002e0d140018617071a0e2c26e8021000a00241b8849f0392130c2f585b5002226d4210800d0f4e094401b861b086a13741718371093e156414c83cf0c1a12ac47983f502e6043a008c617002e0c1c00280090c32183430d83c70031000e30b84dd004200040bc8371093e00441928333066a267c001843d088210fc2fa8013076e260c4da864080270b8c2f585e50afe15741b083630a6e028c28085110a4e15c4025813f05f5000e0088617066a17d4171861706e20bcc1c885e50aba0d8c05080a30a6e17bc2d085ed0d7217ac2bf84dd093e146400883350666005c000817913c610240098035000600ac42383af08ea0bac0a1801a806b127c1b884dd00260a6c16782fb132e11d402581430a4a146a009c2b50576265a001c001002e278c20481b90c2e0bcc1c885ed0b8217ac2bf84dd02f200141718371093e000c17d804b0a42149c29185170a02055c0e6844d002600c432b402b8022185c1d484dd05c6127c28c82b5059e0dc417983910bca15741b180a1014614dc0008325133e00ac28687a510e2115c3db402b8c2e0bcc1c885eb0b560f642f8850909ba005c01080050012127c0e6802b01ee1a84175896b040d00ae09780350899004630b84dd002e0084000817905c60dc424f82f30022021442a89e30056102439b83ab029e0b3c01f83910a3217ac2f685e50b5615fc2e0855d05ee0bd41b185370442028c050804b00061484293887109ea140407d83de807f185c1b884dd07560b3c39b80010372005c42a8179093e10f422080130c820edc0a683730479004e41786188023185c26e801700420004002800905c60bcc1c08371093e00442748095133e00dc2048345007e022c14181c500261d6201fc6330cae05bc2558435079e23ca008c61709ba005c01082e306e2127c01587370756053c167803f0bd617b42f2857f0b82157417a836106c614dc05180a1000610f401a82e306e217942ae83630146127c2f5857f05ea14dc0088867079a1eda008c2e306e217942ae81cd03be241a001c2210486) (ReplayFast.packedGroup 6 0x17dc256829f0e5500060008613001623540038181074a0044009801f0c1a00643168669048a181a00cc00703020e9400588d50022004c00f860d001e09cc004801b1205004e0c084dd074a004c0b2401183020dac00383a502e2003c139800b11aa00ac00e801f0022004c16886ef0031007e00580b504dd0076003800f04e61834006800703020e940b8800b11aa003c13982e9051a006e0128586803320a43134013801e18bc335813300b500460c0836b001e18b433486770266166c43c400783020e9419e8307001e09cc00584e911aa1bd413b80070c1a0164204829700120d9c3be870f0c5a19dc0b280371295003e002800f0c221854005836d0c3a0d3400586f50c1a0db44cf888d09d21abc40a87670346186c2558929006e12d420489050c3210cc008823104f61dc441d831f0b4e0bc4177805f0d4616ec3428191125e00a40f7810e80230d3400584e9133e182c35786190dea18341b688d5102a186c2558037096a102405d830300ce094436e81330b65003e0c0800b001e18441a686f4801f002c46a8611069a002c1b6860d095a05bc1d28307001e174c4cf82e906d6096c48284dd03e217ac2c4851d148e09f41e38606801f002c2748814801b0024334400b800a002c0068013001e060400a861d0032007c01083d90196105400d840309b60294123817106d6012421880110b36184443c8627003a1912010c60f001e182c009800f0016003400a861d0302138c306821503ca22340e380210fde080c30a8171120a18640ad8159095a0ba450d836b1386244c39983cd027100860998562803f186c00cc00f0016003430681810956182c30a84a106d60ba4020400b800a183c006860d0032002c18383ed0011006630d803b00320f6419e83070d62136c00ec00d0c1a06940e381e5001e22340098181094204cc1b58679040a15342b1844f02fa10a430e80d703a603bc0768101031a14e4294806a803300ec005800f001a22343068013038e0694010861b0e0a241430c801d12c600e400c8016803b0604271800b0026151c35c80370866285200cc181067a002c18083670065002e144861b001e182c006860d095600141a28015001e007c36281bd05620074074813d0c1e0604009861d09c6021407e8277042a07941798019111a071c30c83c70046017c37e8251148209741a7800b007203ac0bf85470a8216dc285851511da070c22c87d880470f1c0e384ab03ca1c54089854d01b6150c2b584eb05e2013200fc00f001a183400282890c1e085400c8345111a004c0c0801509b6008c305894f06d61b8430e80630072186c30c830311d60f1c088401982c20034009800f002a006436381bd00c6241200cc00f08422412006c0010c260064006872f004e243c34c801f09b209b4135807d12821e144e4820d095e25ca006c61b001a09cc1f68019001e01b2006c0130302187451a802d00260fb4017861d091e003c309803d11fa00641a28013002a00f4006808d001e06041b58619081610f445b8231060600e4021402f8032004c0078015042200ba016c613001e0fb40168905129e004c0478019067a06041b586b50bd616d401882610d5600f430c861d078e102c45b823101760c0c033884b04a21b6a01ec019002a027c06482810e8100c600c8013001e00be0378658805b004c00c800f002a0174006808d00d90086009861c80330014010802f013e1f0c26d860f0c3600540b880130c3a006430a818106d600b42f2855d0bda1ae42f5840905d212a429b83630142028c01d81690a3a0f441e984fd09f200c41ba888f0a2100ee007860a803306041b5801502e2004c30e800f120a12844738018805f183c007860b030218541c4800f11fa00840098169038e01d417485d30c3617d430e8619120a12a406e832f0076138c1e385df0a3a1ddc04d85a10aca095c40d82088043004c0078181002a00842d188150196136c30e817106d607c430a85e505d2157429b860f001e182c007894f002607c42f885090c3217bc2d088fd030205a40be85f50e1203fc19781e701a9008601084150812004c01b800f002a187404785e104bd00860c0809f004200ae30a832d00e10086009800f0302005430e808f02e20dac010859b004b04cc30540138002184c00984e50832243413b807f002613940078044802700144868013067a0d44007818100e6183a009c18106d61394002890d001e253c3878905005e004c4918759098e17ac20282c88027003c0c0860f0f8601ca007c00f002600940024013800a003c00a828e801f01540078181005600bc00980b1007a0144325403d802a06040078055005600bc009860d0162248c1b5805302e20024174803d051a16542c38361013221f2009c00f00aa00ac017818106d6014c27280150362084c369807b00ee0c9407a80130e3e07140b1858700ae138450186411206191202bc02b04261d640078055135206041b58015005e139436983250026014c0d8807b00ee03d438f81c5098e17942ae81630b36061c02b81e1025603ac0b883fd08c20eac17485e9053a0d841b182210e5100ae007861b001e000402a861300ca060402a800f005601a430a402b811e0154183802a80e30cbc2fe406583020dac04780150c1a00241838389024e1bbc503405580aa01940d885970009019602a82490045)) (q (ReplayFast.packedGroup 4 0xdc00487050bc20dac0c7861c80170004003800b082a0252003c0070c3500360058001001a0012004c00500160004004800d867a267a004c00b000200140708170800f002c0008005036e001c2748812800f0c1c001800b00020014070800f02e206041b5861d09ba1bba001c00b0002236400382e900061862003c00b000a003c13980011102218407086ad016a18340db8a130019000e0058001036e284c30d849d0016001400782730002220443080e10d5a02d43068763064a05c40db8a1300120f1c1298a208003001400189050002002c00884db0f72001c0018015077610643b289f7064a18340b880170c1a003c0998587002600d430140138266004a00ac0150c3a25b40084013807e1832008c007000200441dd81710016000c20c89f70c1a1d94192890509e21ffc00980178c4e088c2fb83210e2d004e0088001001610644fb860d09e21ffc1dd80070266161c02540118c3a005400386150c16003c30b817105a2003c196882a800f000c00782730016000419e8765002a241446a86f50ece005c3ac80370e0a22340d180390fc2003c46b893f085a18a2001c00b09d2002c000841504ee155c3068a17001e09cc000800b0006105402782770d620c9446581a30aae183444684030216001c099803f008d001e31381c10446) (ReplayFast.packedGroup 0 0x58001000a001c030800d001e09cc0c0802b0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835076 : (runProg 6 (evenMask 217) (s1835076,get4 s1835076 0) p1835076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h20 h60 h63 h84 h123 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have u127 := (R (R (R Z4047 u20 20) u63 63) u84 84)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u29 := (R (R (R Z4034 u20 20) u84 84) u93 93)
  have u45 := (R (R (R Z4039 u20 20) u84 84) u109 109)
  have u53 := (R (R (R Z4043 u20 20) u84 84) u117 117)
  have u62 := (R (R (R Z4046 u20 20) u84 84) u126 126)
  have good : Claims4 f s1835076 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1587,(R (R Z2642 u113 113) u123 123),Z4022⟩,⟨(R Z522 u67 67),Z1835,Z2908,(R Z522 u67 67)⟩,⟨(R (R Z868 u2 2) u20 20),(R (R Z2166 u105 105) u122 122),Z3327,(R (R Z868 u2 2) u20 20)⟩,⟨Z1307,(R (R Z2376 u109 109) u126 126),Z3712,Z1307⟩⟩,⟨⟨(R u71 Z313 71),(R u1 Z1647 1),(R u124 Z2687 124),Z4050⟩,⟨(R u45 (R u29 Z596 29) 45),(R u6 Z1923 6),(R u62 (R u57 Z2953 57) 62),(R u45 (R u29 Z596 29) 45)⟩,⟨(R u53 Z1008 53),(R Z2221 u123 123),Z3412,(R u53 Z1008 53)⟩,⟨(R (R Z1374 u89 89) u123 123),(R u127 Z2427 127),Z3762,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z431,Z1710,(R u62 Z2768 62),Z4090⟩,⟨(R u7 Z691 7),(R u71 Z1994 71),(R u62 (R Z3180 u61 61) 62),(R u7 Z691 7)⟩,⟨(R u7 Z1116 7),Z2254,Z3563,(R u7 Z1116 7)⟩,⟨(R (R u29 Z1450 29) u61 61),Z2484,Z3806,(R (R u29 Z1450 29) u61 61)⟩⟩,⟨⟨Z478,Z1777,Z2838,Z4117⟩,⟨Z772,(R u57 Z2067 57),(R u62 Z3280 62),Z772⟩,⟨(R (R Z1210 u72 72) u84 84),(R (R u45 Z2297 45) u61 61),Z3614,(R (R Z1210 u72 72) u84 84)⟩,⟨(R (R Z1531 u93 93) u126 126),Z2565,Z3866,(R (R Z1531 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1613,Z2647,Z4028⟩,⟨Z550,Z1848,(R u57 Z2916 57),Z550⟩,⟨(R (R Z894 u66 66) u84 84),Z2191,Z3339,(R (R Z894 u66 66) u84 84)⟩,⟨Z1322,(R u45 Z2383 45),Z3719,Z1322⟩⟩,⟨⟨(R u1 Z376 1),Z1661,(R u53 Z2712 53),Z4055⟩,⟨(R u6 Z647 6),(R u70 Z1946 70),(R u57 Z3013 57),(R u6 Z647 6)⟩,⟨(R u53 (R u29 Z1022 29) 53),Z2225,Z3422,(R u53 (R u29 Z1022 29) 53)⟩,⟨Z1381,Z2453,Z3776,Z1381⟩⟩,⟨⟨Z440,Z1733,Z2792,Z4095⟩,⟨(R u71 Z721 71),(R u71 Z2004 71),(R u62 Z3184 62),(R u71 Z721 71)⟩,⟨Z1132,(R u124 Z2259 124),Z3569,Z1132⟩,⟨(R u62 (R u29 Z1485 29) 62),(R u57 (R u53 Z2493 53) 57),Z3828,(R u62 (R u29 Z1485 29) 62)⟩⟩,⟨⟨(R Z495 u3 3),Z1784,(R u127 Z2849 127),Z4126⟩,⟨(R Z789 u72 72),(R u57 (R u45 Z2076 45) 57),(R u127 (R u124 Z3297 124) 127),(R Z789 u72 72)⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u45 Z2330 45),Z3620,(R u57 (R u29 Z1223 29) 57)⟩,⟨(R u29 Z1537 29),(R (R Z2589 u113 113) u122 122),Z3875,(R u29 Z1537 29)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1629,Z2659,(R (R Z4036 u20 20) u84 84)⟩,⟨Z560,Z1852,(R u57 Z2921 57),Z560⟩,⟨(R (R Z921 u3 3) u20 20),Z2195,Z3375,(R (R Z921 u3 3) u20 20)⟩,⟨Z1345,Z2389,Z3733,Z1345⟩⟩,⟨⟨Z391,Z1693,Z2753,Z4064⟩,⟨(R u70 Z667 70),(R u70 Z1951 70),(R u124 Z3097 124),(R u70 Z667 70)⟩,⟨(R u6 Z1077 6),Z2232,Z3456,(R u6 Z1077 6)⟩,⟨(R u124 Z1405 124),Z2460,Z3784,(R u124 Z1405 124)⟩⟩,⟨⟨Z453,Z1746,Z2806,Z4103⟩,⟨Z739,Z2028,(R u127 Z3245 127),Z739⟩,⟨(R u71 Z1153 71),(R u124 Z2265 124),Z3577,(R u71 Z1153 71)⟩,⟨(R u62 Z1494 62),(R u57 Z2502 57),Z3833,(R u62 Z1494 62)⟩⟩,⟨⟨Z506,(R Z1795 u67 67),Z2880,Z4143⟩,⟨(R u1 Z806 1),(R u57 (R u45 Z2083 45) 57),(R u124 Z3308 124),(R u1 Z806 1)⟩,⟨(R u57 Z1231 57),(R u62 Z2341 62),Z3635,(R u57 Z1231 57)⟩,⟨Z1565,Z2616,Z3879,Z1565⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1638,(R u124 Z2678 124),(R (R Z4041 u20 20) u84 84)⟩,⟨Z577,(R u53 (R u45 Z1869 45) 53),(R u57 Z2928 57),Z577⟩,⟨Z942,Z2214,Z3384,Z942⟩,⟨Z1365,Z2415,Z3758,Z1365⟩⟩,⟨⟨Z421,Z1701,(R u53 Z2760 53),Z4069⟩,⟨(R u70 Z676 70),(R u7 Z1971 7),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u70 Z676 70)⟩,⟨(R u70 Z1102 70),Z2241,Z3488,(R u70 Z1102 70)⟩,⟨(R u124 Z1417 124),Z2469,Z3791,(R u124 Z1417 124)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1768 u3 3),Z2812,Z4109⟩,⟨Z752,(R Z2059 u72 72),(R u127 (R Z3262 u123 123) 127),Z752⟩,⟨Z1172,Z2271,Z3591,Z1172⟩,⟨Z1518,Z2541,Z3840,Z1518⟩⟩,⟨⟨Z513,Z1827,Z2891,Z513⟩,⟨Z845,Z2141,Z3319,Z845⟩,⟨Z1269,(R u62 Z2346 62),Z3675,Z1269⟩,⟨(R u127 Z1570 127),Z2627,Z4017,(R u127 Z1570 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1609,(R (R Z2644 u113 113) u123 123),Z4024⟩,⟨(R Z526 u67 67),Z1836,Z2910,(R Z526 u67 67)⟩,⟨Z880,(R (R Z2167 u105 105) u122 122),Z3333,Z880⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z2378 u109 109) u126 126),Z3713,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u1 Z1653 1),(R u124 Z2690 124),Z4051⟩,⟨(R u45 (R u29 Z599 29) 45),(R u6 Z1924 6),(R u57 Z2954 57),(R u45 (R u29 Z599 29) 45)⟩,⟨(R u53 (R u29 Z1013 29) 53),(R (R Z2222 u105 105) u123 123),Z3413,(R u53 (R u29 Z1013 29) 53)⟩,⟨Z1375,(R Z2430 u109 109),Z3763,Z1375⟩⟩,⟨⟨Z433,(R Z1716 u2 2),(R u62 Z2770 62),Z4091⟩,⟨Z709,(R u71 Z1997 71),(R u62 (R Z3181 u61 61) 62),Z709⟩,⟨(R u7 Z1120 7),(R u124 Z2255 124),Z3564,(R u7 Z1120 7)⟩,⟨(R (R u29 Z1451 29) u61 61),Z2485,Z3823,(R (R u29 Z1451 29) u61 61)⟩⟩,⟨⟨Z481,Z1778,Z2839,Z4119⟩,⟨Z775,(R u57 (R u45 Z2070 45) 57),Z3284,Z775⟩,⟨(R (R Z1212 u72 72) u84 84),(R (R u45 Z2299 45) u61 61),Z3615,(R (R Z1212 u72 72) u84 84)⟩,⟨Z1534,Z2580,Z3868,Z1534⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1616,Z2648,(R (R Z4032 u20 20) u84 84)⟩,⟨Z554,Z1849,(R u57 Z2917 57),Z554⟩,⟨Z898,Z2192,Z3341,Z898⟩,⟨Z1336,(R u45 Z2384 45),Z3721,Z1336⟩⟩,⟨⟨(R u1 Z379 1),(R u65 Z1670 65),(R u53 Z2716 53),Z4056⟩,⟨(R u6 Z650 6),(R u70 Z1947 70),(R u57 Z3014 57),(R u6 Z650 6)⟩,⟨Z1057,Z2227,Z3424,Z1057⟩,⟨Z1387,Z2456,Z3778,Z1387⟩⟩,⟨⟨(R Z442 u2 2),Z1736,(R (R Z2800 u117 117) u126 126),Z4096⟩,⟨(R u71 Z729 71),Z2011,(R u127 (R u125 Z3239 125) 127),(R u71 Z729 71)⟩,⟨(R u71 Z1142 71),(R u124 Z2261 124),Z3572,(R u71 Z1142 71)⟩,⟨(R u62 (R u29 Z1488 29) 62),(R u57 Z2496 57),Z3829,(R u62 (R u29 Z1488 29) 62)⟩⟩,⟨⟨(R Z496 u3 3),Z1786,(R u127 Z2850 127),Z4128⟩,⟨Z792,(R u57 Z2078 57),(R u127 Z3298 127),Z792⟩,⟨(R u57 Z1225 57),(R u62 (R u45 Z2332 45) 62),Z3627,(R u57 Z1225 57)⟩,⟨Z1540,(R (R Z2591 u113 113) u122 122),Z3876,Z1540⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1634,Z2674,(R (R Z4037 u20 20) u84 84)⟩,⟨Z567,(R u45 Z1854 45),(R u57 Z2922 57),Z567⟩,⟨Z935,Z2201,Z3376,Z935⟩,⟨Z1346,(R u45 Z2395 45),Z3735,Z1346⟩⟩,⟨⟨(R u65 Z396 65),Z1694,(R u53 Z2754 53),Z4065⟩,⟨(R u70 Z670 70),Z1952,(R u124 Z3098 124),(R u70 Z670 70)⟩,⟨(R u70 Z1095 70),Z2234,Z3462,(R u70 Z1095 70)⟩,⟨(R u124 Z1408 124),Z2461,Z3786,(R u124 Z1408 124)⟩⟩,⟨⟨Z457,Z1754,(R u53 Z2807 53),Z4105⟩,⟨Z745,Z2039,(R u127 (R u125 Z3251 125) 127),Z745⟩,⟨(R u71 Z1155 71),(R u124 Z2266 124),Z3578,(R u71 Z1155 71)⟩,⟨(R u62 Z1496 62),(R u57 Z2503 57),Z3835,(R u62 Z1496 62)⟩⟩,⟨⟨Z507,Z1799,Z2881,Z4147⟩,⟨(R u1 Z809 1),Z2117,(R u124 Z3309 124),(R u1 Z809 1)⟩,⟨(R u57 Z1232 57),Z2342,Z3641,(R u57 Z1232 57)⟩,⟨Z1566,Z2618,Z3881,Z1566⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1639,Z2679,(R (R Z4042 u20 20) u84 84)⟩,⟨Z578,(R u6 Z1912 6),(R (R u57 Z2929 57) u61 61),Z578⟩,⟨(R (R Z945 u67 67) u84 84),(R (R Z2217 u105 105) u123 123),Z3385,(R (R Z945 u67 67) u84 84)⟩,⟨(R (R Z1370 u89 89) u123 123),(R u127 Z2416 127),Z3759,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z424,Z1704,(R u62 (R u53 Z2762 53) 62),Z4070⟩,⟨(R u70 Z677 70),(R u7 Z1974 7),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u70 Z677 70)⟩,⟨Z1105,Z2251,Z3498,Z1105⟩,⟨(R u124 Z1420 124),Z2477,Z3801,(R u124 Z1420 124)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1769 u3 3),Z2813,Z4113⟩,⟨Z755,(R Z2060 u72 72),Z3264,Z755⟩,⟨Z1178,(R u45 Z2278 45),Z3593,Z1178⟩,⟨Z1519,Z2547,Z3841,Z1519⟩⟩,⟨⟨Z516,Z1828,Z2892,Z516⟩,⟨Z852,Z2142,Z3320,Z852⟩,⟨Z1275,(R u62 Z2348 62),Z3707,Z1275⟩,⟨(R u127 Z1578 127),Z2630,Z4019,(R u127 Z1578 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1610,(R Z2645 u123 123),Z4025⟩,⟨Z527,Z1841,Z2911,Z527⟩,⟨Z889,(R Z2169 u122 122),Z3335,Z889⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z2379 u109 109) u126 126),Z3716,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z370 1),(R u1 Z1656 1),(R Z2696 u84 84),Z4052⟩,⟨Z607,Z1926,(R u57 Z2955 57),Z607⟩,⟨(R u29 Z1015 29),Z2223,Z3415,(R u29 Z1015 29)⟩,⟨Z1376,Z2435,Z3764,Z1376⟩⟩,⟨⟨Z434,Z1724,(R u62 Z2771 62),Z4092⟩,⟨(R u71 Z717 71),(R u71 Z2002 71),(R u62 (R Z3182 u61 61) 62),(R u71 Z717 71)⟩,⟨(R u7 Z1122 7),(R u124 Z2257 124),Z3566,(R u7 Z1122 7)⟩,⟨Z1481,Z2486,Z3826,Z1481⟩⟩,⟨⟨Z484,Z1780,(R u127 Z2840 127),Z4124⟩,⟨(R Z786 u72 72),(R u57 Z2072 57),(R u127 (R u124 Z3295 124) 127),(R Z786 u72 72)⟩,⟨(R (R Z1214 u72 72) u84 84),(R (R u45 Z2301 45) u61 61),Z3616,(R (R Z1214 u72 72) u84 84)⟩,⟨(R u29 Z1535 29),Z2583,Z3873,(R u29 Z1535 29)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z1619,Z2650,(R (R Z4033 u20 20) u84 84)⟩,⟨Z556,Z1850,(R u57 Z2918 57),Z556⟩,⟨Z913,Z2193,Z3372,Z913⟩,⟨Z1343,(R u45 Z2386 45),Z3722,Z1343⟩⟩,⟨⟨(R u1 Z385 1),(R u65 Z1679 65),(R (R u53 Z2721 53) u61 61),Z4057⟩,⟨Z656,(R u70 Z1949 70),(R u57 Z3015 57),Z656⟩,⟨(R u6 Z1063 6),Z2228,Z3427,(R u6 Z1063 6)⟩,⟨Z1402,Z2458,Z3780,Z1402⟩⟩,⟨⟨(R Z443 u2 2),(R Z1741 u66 66),(R (R Z2801 u117 117) u126 126),Z4098⟩,⟨(R u71 Z730 71),Z2019,(R u127 (R u125 Z3240 125) 127),(R u71 Z730 71)⟩,⟨(R u71 Z1144 71),(R u124 Z2263 124),Z3574,(R u71 Z1144 71)⟩,⟨(R u62 (R u29 Z1490 29) 62),(R u57 Z2497 57),Z3830,(R u62 (R u29 Z1490 29) 62)⟩⟩,⟨⟨Z503,Z1789,(R Z2855 u117 117),Z4140⟩,⟨(R u1 Z795 1),(R u57 Z2080 57),(R u127 Z3299 127),(R u1 Z795 1)⟩,⟨(R u57 Z1226 57),(R u45 Z2333 45),Z3632,(R u57 Z1226 57)⟩,⟨(R u29 Z1545 29),Z2594,Z3877,(R u29 Z1545 29)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1635,(R u124 Z2675 124),(R (R Z4038 u20 20) u84 84)⟩,⟨Z575,(R u53 (R u45 Z1860 45) 53),(R u57 Z2926 57),Z575⟩,⟨Z937,Z2203,Z3380,Z937⟩,⟨Z1354,Z2413,Z3737,Z1354⟩⟩,⟨⟨(R u65 Z399 65),Z1695,(R u62 (R u53 Z2755 53) 62),Z4066⟩,⟨(R u70 Z673 70),(R u7 Z1962 7),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u70 Z673 70)⟩,⟨(R u70 Z1099 70),Z2236,Z3469,(R u70 Z1099 70)⟩,⟨(R u124 Z1411 124),Z2465,Z3787,(R u124 Z1411 124)⟩⟩,⟨⟨Z463,Z1760,(R u53 Z2809 53),Z4106⟩,⟨Z746,Z2042,(R u127 (R u125 Z3252 125) 127),Z746⟩,⟨(R u71 Z1156 71),(R u124 Z2268 124),Z3579,(R u71 Z1156 71)⟩,⟨(R u62 Z1499 62),(R u57 (R u53 Z2505 53) 57),Z3837,(R u62 Z1499 62)⟩⟩,⟨⟨Z510,Z1800,Z2885,Z4149⟩,⟨(R u65 Z821 65),Z2138,Z3317,(R u65 Z821 65)⟩,⟨(R u57 (R u29 Z1234 29) 57),(R u62 Z2343 62),Z3642,(R u57 (R u29 Z1234 29) 57)⟩,⟨(R u127 Z1567 127),Z2620,(R (R Z4015 u20 20) u84 84),(R u127 Z1567 127)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1640,(R u124 Z2681 124),(R (R Z4044 u20 20) u84 84)⟩,⟨Z579,(R u6 Z1918 6),(R u62 (R u57 Z2951 57) 62),Z579⟩,⟨(R (R Z947 u67 67) u84 84),(R (R Z2219 u105 105) u123 123),Z3386,(R (R Z947 u67 67) u84 84)⟩,⟨(R (R Z1371 u89 89) u123 123),(R u127 Z2418 127),Z3760,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z425,Z1705,(R u62 Z2764 62),Z4071⟩,⟨(R u70 Z679 70),(R u71 Z1991 71),(R u124 (R Z3103 u123 123) 124),(R u70 Z679 70)⟩,⟨Z1110,(R u124 Z2252 124),Z3540,Z1110⟩,⟨(R Z1422 u84 84),Z2482,Z3803,(R Z1422 u84 84)⟩⟩,⟨⟨(R Z472 u66 66),Z1774,(R u53 Z2818 53),Z4115⟩,⟨Z758,(R Z2061 u72 72),(R u62 Z3278 62),Z758⟩,⟨(R (R Z1184 u8 8) u20 20),(R u45 Z2289 45),Z3596,(R (R Z1184 u8 8) u20 20)⟩,⟨(R (R Z1529 u93 93) u126 126),Z2562,Z3854,(R (R Z1529 u93 93) u126 126)⟩⟩,⟨⟨Z519,Z1830,Z2906,Z519⟩,⟨Z854,Z2158,Z3321,Z854⟩,⟨Z1291,Z2366,Z3708,Z1291⟩,⟨(R u127 Z1579 127),Z2639,Z4020,(R u127 Z1579 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1611,(R (R Z2646 u113 113) u123 123),Z4026⟩,⟨Z528,Z1846,(R u57 Z2914 57),Z528⟩,⟨(R (R Z892 u66 66) u84 84),Z2170,Z3337,(R (R Z892 u66 66) u84 84)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2382,Z3718,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z373 1),(R u1 Z1659 1),(R u53 Z2706 53),Z4053⟩,⟨(R u6 Z635 6),(R u70 Z1944 70),(R u57 Z2956 57),(R u6 Z635 6)⟩,⟨(R u53 (R u29 Z1019 29) 53),Z2224,Z3417,(R u53 (R u29 Z1019 29) 53)⟩,⟨Z1378,Z2444,Z3775,Z1378⟩⟩,⟨⟨Z437,Z1727,Z2791,Z4094⟩,⟨(R u71 Z720 71),(R u71 Z2003 71),(R u62 (R Z3183 u61 61) 62),(R u71 Z720 71)⟩,⟨(R u7 Z1129 7),Z2258,Z3568,(R u7 Z1129 7)⟩,⟨(R u29 Z1482 29),(R u57 Z2490 57),Z3827,(R u29 Z1482 29)⟩⟩,⟨⟨Z493,Z1783,(R u127 Z2841 127),Z4125⟩,⟨(R Z787 u72 72),(R u57 Z2074 57),(R u127 (R u124 Z3296 124) 127),(R Z787 u72 72)⟩,⟨(R u57 Z1220 57),Z2329,Z3619,(R u57 Z1220 57)⟩,⟨(R u29 Z1536 29),(R (R Z2588 u113 113) u122 122),Z3874,(R u29 Z1536 29)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z1620,Z2653,(R (R Z4035 u20 20) u84 84)⟩,⟨Z559,Z1851,(R u57 Z2920 57),Z559⟩,⟨Z916,Z2194,Z3373,Z916⟩,⟨Z1344,Z2387,Z3724,Z1344⟩⟩,⟨⟨(R u1 Z386 1),(R (R Z1687 u105 105) u113 113),(R (R u53 Z2722 53) u61 61),Z4059⟩,⟨(R u70 Z664 70),(R u70 Z1950 70),(R u124 Z3096 124),(R u70 Z664 70)⟩,⟨(R u6 Z1069 6),Z2230,Z3439,(R u6 Z1069 6)⟩,⟨Z1404,Z2459,Z3782,Z1404⟩⟩,⟨⟨Z451,(R Z1742 u66 66),(R (R Z2803 u117 117) u126 126),Z4102⟩,⟨(R u71 Z732 71),Z2025,(R u127 (R u125 Z3241 125) 127),(R u71 Z732 71)⟩,⟨(R u71 Z1146 71),Z2264,Z3575,(R u71 Z1146 71)⟩,⟨(R u62 (R u29 Z1491 29) 62),(R u57 (R u53 Z2499 53) 57),Z3831,(R u62 (R u29 Z1491 29) 62)⟩⟩,⟨⟨Z504,(R Z1794 u67 67),Z2859,Z4141⟩,⟨(R u1 Z798 1),(R u57 (R u45 Z2081 45) 57),(R u124 Z3307 124),(R u1 Z798 1)⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u62 (R u45 Z2335 45) 62),Z3633,(R u57 (R u29 Z1229 29) 57)⟩,⟨(R u29 Z1546 29),Z2615,Z3878,(R u29 Z1546 29)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1636,Z2676,(R (R Z4040 u20 20) u84 84)⟩,⟨Z576,(R u53 (R u45 Z1866 45) 53),(R u57 Z2927 57),Z576⟩,⟨Z939,Z2205,Z3382,Z939⟩,⟨Z1356,(R u127 Z2414 127),Z3739,Z1356⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1696,(R u62 (R u53 Z2758 53) 62),Z4067⟩,⟨(R u70 Z674 70),(R u7 Z1965 7),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u70 Z674 70)⟩,⟨(R u70 Z1100 70),Z2238,Z3472,(R u70 Z1100 70)⟩,⟨(R u124 Z1414 124),Z2466,Z3789,(R u124 Z1414 124)⟩⟩,⟨⟨Z466,Z1763,(R u53 Z2810 53),Z4107⟩,⟨Z749,Z2045,(R u127 (R u125 Z3253 125) 127),Z749⟩,⟨Z1167,(R u124 Z2269 124),Z3589,Z1167⟩,⟨(R u62 Z1500 62),(R u57 (R u53 Z2506 53) 57),Z3839,(R u62 Z1500 62)⟩⟩,⟨⟨Z512,Z1801,Z2886,Z4154⟩,⟨(R u65 Z830 65),Z2140,Z3318,(R u65 Z830 65)⟩,⟨(R u57 (R u29 Z1235 29) 57),(R u62 Z2345 62),Z3651,(R u57 (R u29 Z1235 29) 57)⟩,⟨(R u127 Z1569 127),Z2626,Z4016,(R u127 Z1569 127)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u1 Z1644 1),(R u124 Z2684 124),Z4048⟩,⟨(R u45 (R u29 Z590 29) 45),(R u6 Z1920 6),(R u62 (R u57 Z2952 57) 62),(R u45 (R u29 Z590 29) 45)⟩,⟨Z1004,(R (R Z2220 u105 105) u123 123),Z3408,Z1004⟩,⟨(R (R Z1372 u89 89) u123 123),(R u127 Z2425 127),Z3761,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z428,Z1707,(R u62 Z2767 62),Z4073⟩,⟨(R u7 Z688 7),(R u71 Z1993 71),(R u62 (R Z3179 u61 61) 62),(R u7 Z688 7)⟩,⟨(R u7 Z1113 7),Z2253,Z3546,(R u7 Z1113 7)⟩,⟨(R u29 Z1434 29),Z2483,Z3805,(R u29 Z1434 29)⟩⟩,⟨⟨Z474,Z1775,(R u127 Z2837 127),Z4116⟩,⟨(R Z760 u8 8),(R Z2062 u72 72),(R u62 Z3279 62),(R Z760 u8 8)⟩,⟨Z1198,(R u45 Z2291 45),Z3613,Z1198⟩,⟨(R (R Z1530 u93 93) u126 126),Z2563,Z3861,(R (R Z1530 u93 93) u126 126)⟩⟩,⟨⟨(R Z521 u67 67),Z1831,Z2907,(R Z521 u67 67)⟩,⟨Z863,(R (R Z2164 u105 105) u122 122),Z3323,Z863⟩,⟨Z1292,Z2368,Z3710,Z1292⟩,⟨(R Z1581 u93 93),(R (R Z2641 u113 113) u123 123),Z4021,(R Z1581 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835076 ok1835076)
