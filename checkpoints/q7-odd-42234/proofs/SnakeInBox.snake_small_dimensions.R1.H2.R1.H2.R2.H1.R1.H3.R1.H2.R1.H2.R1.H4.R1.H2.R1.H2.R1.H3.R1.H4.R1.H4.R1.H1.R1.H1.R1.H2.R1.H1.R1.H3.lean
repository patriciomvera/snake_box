import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1095575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139104396091627) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 3211591) (lf 30239321546787) (lf 30239321546787)) (node (lf 96114251527134608856825886) (lf 117661166649416) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 53332287332425)) (node (node (lf 401425) (lf 141303419363537) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 3252619) (lf 3288703019) (lf 3288703019)) (node (lf 55530505183301) (lf 16912466044) (lf 55530505183301) (lf 55530505183301)) (lf 139103053766813)) (node (node (lf 84628054252200188107210772) (lf 14093889002892771967038) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1532083) (lf 10201653272) (lf 1532083) (lf 1532083)) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 10805829787) (lf 3260687) (lf 10805829787) (lf 10805829787)) (node (lf 16711622809) (lf 119856968712216) (lf 16711622809) (lf 16711622809)) (lf 16040845519) (lf 57731139051561))) (node (node (node (lf 1122437) (lf 9298240007368016167084) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 3424597) (lf 127005875298467) (lf 127005875298467)) (node (lf 70922862567473) (lf 16107044948) (lf 70922862567473) (lf 70922862567473)) (lf 136904298930377)) (node (node (lf 14161207443) (lf 1728691) (lf 14161207443) (lf 14161207443)) (node (lf 15906218149) (lf 3359103) (lf 15906218149) (lf 15906218149)) (lf 56630687899719) (lf 69825498701855)) (node (node (lf 7969822190145161576584) (lf 70926889590849) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12684927125) (lf 15435874311) (lf 12684927125) (lf 12684927125)) (lf 129207314784459) (lf 59930162274341)) (node (node (lf 53328528777241) (lf 3277083) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399648923) (lf 123156577386536) (lf 103916399648923) (lf 103916399648923)) (lf 132505178579145) (lf 132506789388489))) (node (node (node (lf 79791760533807327459983364) (lf 69826438291535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 3408225) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744801) (lf 128657491050586) (lf 141300197744801) (lf 141300197744801)) (lf 138003676373211)) (node (node (lf 47830433718291) (lf 140754200363224) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 12214255621) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 1008928926708908190)) (node (node (lf 120407194820755) (lf 141303956119745) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841239) (lf 12482723857) (lf 105015642841239) (lf 105015642841239)) (lf 7315497029) (lf 1062977070777794724)) (node (node (lf 8265006124671624773776) (lf 3326251) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11658900734477227884572) (lf 126456051843126) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 51132995510293) (lf 1630363545496281130))) (node (node (node (lf 918828892453732484) (lf 62129856946225) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 3391851) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 5033746499) (lf 138553766936676) (lf 5033746499) (lf 5033746499)) (lf 53332555817045)) (node (node (lf 100615985488019) (lf 141304224768221) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494649641645491191824) (lf 15301640197) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 99135754527523827993837576) (lf 123710025212113)) (node (node (lf 10805813397) (lf 3482023) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023577) (lf 15704662122) (lf 66524816023577) (lf 66524816023577)) (lf 6376005711) (lf 1071984270166999206)) (node (node (lf 8338730055520019054755) (lf 3277117) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16980091053) (lf 136351925076026) (lf 16980091053) (lf 16980091053)) (lf 999917878962176198) (lf 9224444022773874507946)))) (node (node (node (node (lf 1204359) (lf 130307900350669) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 3408201) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115691372719) (lf 126457259802696) (lf 106115691372719) (lf 106115691372719)) (lf 48933972287513)) (node (node (lf 1450129) (lf 141303419314353) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 3449251) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 1008927827197264028)) (node (node (lf 84122774184073) (lf 70927023841401) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282388643) (lf 12482723847) (lf 12282388643) (lf 12282388643)) (lf 8560262142083443753096) (lf 9445746396616225063072)) (node (node (lf 10671579287) (lf 3178773) (lf 10671579287) (lf 10671579287)) (node (lf 136901614182553) (lf 128653061865496) (lf 136901614182553) (lf 136901614182553)) (lf 62127843434569) (lf 66527500509225))) (node (node (node (lf 1105927) (lf 1957999) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 3424599) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 96718788228421268288241712) (lf 119861129461846) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1117015867454570696)) (node (node (lf 1220629) (lf 991317) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 3473791) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 69825364451359)) (node (node (lf 50031738724379) (lf 70926621089889) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366039732372) (lf 16107233392) (lf 103366039732372) (lf 103366039732372)) (lf 129207314768067) (lf 128108474425509)) (node (node (lf 87046200935750735069642768) (lf 3277089) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911211163) (lf 131952670539816) (lf 105015911211163) (lf 105015911211163)) (lf 8855378520966094717072) (lf 128108474212521))) (node (node (node (lf 7379382255801213173892) (lf 132507192058063) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 3514795) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197728433) (lf 14630764634) (lf 141300197728433) (lf 141300197728433)) (lf 121510733373595)) (node (node (lf 30238650327059) (lf 1153058409375531192) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040583343) (lf 12885426181) (lf 16040583343) (lf 16040583343)) (lf 8486466154191170060422) (lf 53332689952801)) (node (node (lf 981871590655615122) (lf 1157563659344150720) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828762948696850582) (lf 13422960712) (lf 828762948696850582) (lf 828762948696850582)) (lf 14832738507) (lf 1612349146718330918)) (node (node (lf 2617548835) (lf 3211569) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187741) (lf 138550679928886) (lf 106115557187741) (lf 106115557187741)) (lf 1761367) (lf 131407546245291))) (node (node (node (lf 1433745) (lf 62129722695729) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 3178861) (lf 129204227498147) (lf 129204227498147)) (node (lf 14161584323) (lf 136354877866086) (lf 14161584323) (lf 14161584323)) (lf 68725718605909)) (node (node (lf 6715326495144419672198) (lf 141304224653501) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849705) (lf 15704563818) (lf 132503030849705) (lf 132503030849705)) (lf 119310502125765) (lf 141302345490649)) (node (node (lf 14832345237) (lf 3178761) (lf 14832345237) (lf 14832345237)) (node (lf 12416639129) (lf 16644186232) (lf 12416639129) (lf 12416639129)) (lf 6375989319) (lf 1908841)) (node (node (lf 11342749859) (lf 3375425) (lf 11342749859) (lf 11342749859)) (node (lf 35738356244535) (lf 12885590080) (lf 35738356244535) (lf 35738356244535)) (lf 999917328870719638) (lf 62129722712141)))) (node (node (node (node (lf 1597587) (lf 139104396091621) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 3539273) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 864796144299327662) (lf 138551887888456) (lf 864796144299327662) (lf 864796144299327662)) (lf 66526963769369)) (node (node (lf 1812127763) (lf 9445818464107209818288) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 3187075) (lf 11879686315) (lf 11879686315)) (lf 1026932878448541828) (lf 1826911)) (node (node (lf 101715094462601) (lf 70927023808625) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685090995) (lf 688135) (lf 12685090995) (lf 12685090995)) (lf 58829979607107) (lf 15369789603)) (node (node (lf 14966579351) (lf 3375385) (lf 14966579351) (lf 14966579351)) (node (lf 33539064422427) (lf 10201579544) (lf 33539064422427) (lf 33539064422427)) (lf 62128917192781) (lf 128108608659625))) (node (node (node (lf 581639) (lf 69826572574823) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 3359067) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228420168508112928) (lf 128657222615126) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1794139)) (node (node (lf 86321931657363) (lf 1675407239156629588) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 1089543) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 123710025195727)) (node (node (lf 10404368998033204142098) (lf 141304224751857) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1396149973103861798) (lf 16912539772) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1053962173263995074) (lf 130307766132933)) (node (node (lf 123705863954585) (lf 3227941) (lf 123705863954585) (lf 123705863954585)) (node (lf 9224227824150620029082) (lf 102266795671606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14698602707) (lf 136904835670185))) (node (node (node (lf 1417361) (lf 1080995317913796814) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 3424613) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9445602264933595545776) (lf 131956428636256) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 120410684874907)) (node (node (lf 84022336846697872777953286) (lf 16846250203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416622121) (lf 688133) (lf 35737416622121) (lf 35737416622121)) (lf 48933166964805) (lf 53332287299617)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (node (lf 35737953558569) (lf 14362484822) (lf 35737953558569) (lf 35737953558569)) (lf 15906513101) (lf 128108608643271)) (node (node (lf 11476967587) (lf 3473719) (lf 11476967587) (lf 11476967587)) (node (lf 16980091067) (lf 12482936890) (lf 16980091067) (lf 16980091067)) (lf 1540279456911376406) (lf 131407411962059))) (node (node (node (lf 1695879) (lf 111225898279995991999184944) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 3375473) (lf 129205167055019) (lf 129205167055019)) (node (lf 15235342531) (lf 136355146301546) (lf 15235342531) (lf 15235342531)) (lf 53332555767837)) (node (node (lf 7896026205551422750854) (lf 1153060609606910140) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607917) (lf 16644087928) (lf 132504104607917) (lf 132504104607917)) (lf 119310502125705) (lf 123709890961617)) (node (node (lf 2214846491) (lf 3195149) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184567) (lf 1187966) (lf 136902151184567) (lf 136902151184567)) (lf 14027448519) (lf 66528037642343)) (node (node (lf 15369281699) (lf 3506497) (lf 15369281699) (lf 15369281699)) (node (lf 35738356211759) (lf 125357211287616) (lf 35738356211759) (lf 35738356211759)) (lf 66526426882133) (lf 68727060930661)))) (node (node (node (node (lf 73733) (lf 139104396091565) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 3211601) (lf 127005338443943) (lf 127005338443943)) (node (lf 860289795624386718) (lf 15033172052) (lf 860289795624386718) (lf 860289795624386718)) (lf 123709622509721)) (node (node (lf 12013707411) (lf 2056403) (lf 12013707411) (lf 12013707411)) (node (lf 11879686309) (lf 3416479) (lf 11879686309) (lf 11879686309)) (lf 47833655337027) (lf 53332690001999)) (node (node (lf 119309428007061) (lf 70927023743041) (lf 119309428007061) (lf 119309428007061)) (node (lf 12013838485) (lf 14630838362) (lf 12013838485) (lf 12013838485)) (lf 120410416455883) (lf 15772442819)) (node (node (lf 35736342749209) (lf 3490073) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414164371814563866) (lf 109962437656616) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123709085573325) (lf 136904835915977))) (node (node (node (lf 1630343) (lf 69826572574767) (lf 1630343) (lf 1630343)) (node (lf 89464347826474012186542088) (lf 3277149) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691389105) (lf 14362329174) (lf 106115691389105) (lf 106115691389105)) (lf 1558296054712582170)) (node (node (lf 702645114753925252) (lf 141303956185305) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879702695) (lf 10200743941) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 122610245099727)) (node (node (lf 102814874558611) (lf 141304224686273) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396149973036613654) (lf 11274616849) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 5436448837) (lf 1062977070778040516)) (node (node (lf 123708011454621) (lf 3424553) (lf 123708011454621) (lf 123708011454621)) (node (lf 1548349) (lf 117659958689846) (lf 1548349) (lf 1548349)) (lf 14698569875) (lf 1925227))) (node (node (node (lf 1679493) (lf 1076488969238724782) (lf 1679493) (lf 1679493)) (node (lf 32438613270563) (lf 3457383) (lf 32438613270563) (lf 32438613270563)) (node (lf 9445602263833815416992) (lf 126459138850916) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9224371956933029609626)) (node (node (lf 118207768879251) (lf 2072701) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 14630469637) (lf 62125695672361) (lf 62125695672361)) (lf 48933703852041) (lf 106390194929471084095471648)) (node (node (lf 10805813403) (lf 3326211) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136297) (lf 15301640209) (lf 66524279136297) (lf 66524279136297)) (lf 8707854109071898132676) (lf 128108608413863)) (node (node (lf 12013854883) (lf 3391803) (lf 12013854883) (lf 12013854883)) (node (lf 12953559197) (lf 125356808634426) (lf 12953559197) (lf 12953559197)) (lf 122610110881943) (lf 9224444023324234498218))) (node (node (node (lf 927837191354318982) (lf 111225898279994892218925104) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 3482023) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (lf 123709890977997)) (node (node (lf 31338296188951) (lf 69826438225983) (lf 31338296188951) (lf 31338296188951)) (node (lf 8855301943827497320592) (lf 1089662) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668906181) (lf 141302345474209)) (node (node (lf 4228112407) (lf 3326221) (lf 4228112407) (lf 4228112407)) (node (lf 12953526425) (lf 105563317338136) (lf 12953526425) (lf 12953526425)) (lf 14966972619) (lf 66527500754985)) (node (node (lf 15369347237) (lf 3178821) (lf 15369347237) (lf 15369347237)) (node (lf 69823216705591) (lf 136352327729216) (lf 69823216705591) (lf 69823216705591)) (lf 53332287348761) (lf 68727060930605))))) (node (node (node (node (node (lf 1204357) (lf 132507057873101) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 3227975) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115691405495) (lf 119860189937736) (lf 106115691405495) (lf 106115691405495)) (lf 66526963769429)) (node (node (lf 663569) (lf 141303419347177) (lf 663569) (lf 663569)) (node (lf 4094009387) (lf 3375481) (lf 4094009387) (lf 4094009387)) (lf 55531042054213) (lf 139103322218701)) (node (node (lf 84628054252196339615170568) (lf 14093889002892771967038) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1466531) (lf 11274616839) (lf 1466531) (lf 1466531)) (lf 8560226109437932765320) (lf 9445746397716005191840)) (node (node (lf 10805829783) (lf 3326223) (lf 10805829783) (lf 10805829783)) (node (lf 106115288604825) (lf 123155503644696) (lf 106115288604825) (lf 106115288604825)) (lf 8781650092566125297862) (lf 66528037642313))) (node (node (node (lf 1220741) (lf 8855504637150434525356) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 3473749) (lf 127005875364007) (lf 127005875364007)) (node (lf 35737953509409) (lf 16643981396) (lf 35737953509409) (lf 35737953509409)) (lf 123709622395033)) (node (node (lf 12013756563) (lf 137454121795762) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 3383707) (lf 15906349229) (lf 15906349229)) (lf 47834057990211) (lf 69825364451415)) (node (node (lf 7969822190145161560200) (lf 70926889525345) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103366442500260) (lf 15436144742) (lf 103366442500260) (lf 103366442500260)) (lf 120410416439491) (lf 13134568226422339960868)) (node (node (lf 53330676293661) (lf 3522847) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399583387) (lf 125355600674856) (lf 103916399583387) (lf 103916399583387)) (lf 132506252353741) (lf 132506789388457))) (node (node (node (lf 79791760605864921497911300) (lf 132507192090855) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 3440993) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115557171377) (lf 131956025983066) (lf 106115557171377) (lf 106115557171377)) (lf 122610379350171)) (node (node (lf 30238650343447) (lf 140754200363192) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 12214902838) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 1008928926440472734)) (node (node (lf 120409073901723) (lf 141303419248833) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 12483436602) (lf 105015642742935) (lf 105015642742935)) (lf 7315628109) (lf 1892455)) (node (node (lf 8265006124671624741008) (lf 3457325) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11658900736126696652828) (lf 128655075131446) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 6241820693) (lf 13355938164705535279146))) (node (node (node (lf 647199) (lf 62129856913489) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 3441003) (lf 102816082665643) (lf 102816082665643)) (node (lf 1450199766641705027) (lf 15301853284) (lf 1450199766641705027) (lf 1450199766641705027)) (lf 53332555817037)) (node (node (lf 118208171532435) (lf 141304224768189) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526761) (lf 15301910628) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877768) (lf 141302345490653)) (node (node (lf 12684894365) (lf 3514795) (lf 12684894365) (lf 12684894365)) (node (lf 66524279021593) (lf 16107044881) (lf 66524279021593) (lf 66524279021593)) (lf 7449747535) (lf 1044962122311188646)) (node (node (lf 1351717) (lf 3309885) (lf 1351717) (lf 1351717)) (node (lf 16980091037) (lf 138550948364346) (lf 16980091037) (lf 16980091037)) (lf 999917878962176150) (lf 1941613)))) (node (node (node (node (lf 1335431) (lf 130307900350637) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 3424585) (lf 56628003266595) (lf 56628003266595)) (node (lf 106115691372703) (lf 128656283091016) (lf 106115691372703) (lf 106115691372703)) (lf 66526426865689)) (node (node (lf 1712273) (lf 9445818464107210014928) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 3473785) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 1135030266232520860)) (node (node (lf 101715094462613) (lf 70927023841393) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388627) (lf 12483354682) (lf 12282388627) (lf 12282388627)) (lf 1663051) (lf 15504023779)) (node (node (lf 12819095707) (lf 3195157) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433495704) (lf 131951596797976) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 62128917192783) (lf 132506789404901))) (node (node (node (lf 73735) (lf 62129856929895) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 3473751) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 96718788228421268288241696) (lf 123159664394326) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1008925627905540248)) (node (node (lf 46730922074131) (lf 1024101) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 3506559) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 69825364418639)) (node (node (lf 50031738740763) (lf 70926621089857) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442385556) (lf 16643981319) (lf 103366442385556) (lf 103366442385556)) (lf 981897982156300482) (lf 130307497681093)) (node (node (lf 87046201075363972919820304) (lf 3391779) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 102816351084699) (lf 136350717116456) (lf 102816351084699) (lf 102816351084699)) (lf 8855446076609906966672) (lf 136905372803273))) (node (node (node (lf 7379454313395251101828) (lf 132507192058031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 3539297) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197728417) (lf 125359358771296) (lf 141300197728417) (lf 141300197728417)) (lf 122610245066907)) (node (node (lf 47830836371475) (lf 16980599019) (lf 47830836371475) (lf 47830836371475)) (node (lf 8781505959783715651750) (lf 12885991488) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489704943750) (lf 70925010329633)) (node (node (lf 981886983952621714) (lf 1157563658807279808) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855785096552431766) (lf 688145) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480331) (lf 1612345848116068390)) (node (node (lf 2886000675) (lf 3359031) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472891) (lf 12214845494) (lf 139101174472891) (lf 139101174472891)) (lf 52232775720983) (lf 130307900334251))) (node (node (node (lf 1695889) (lf 62129722499121) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 3309933) (lf 129205167038635) (lf 129205167038635)) (node (lf 15235326147) (lf 138553901154406) (lf 15235326147) (lf 15235326147)) (lf 51133398294557)) (node (node (lf 7895918115861830975622) (lf 141304224522429) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607919) (lf 16107044869) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147973) (lf 123710025179297)) (node (node (lf 14832607389) (lf 3211529) (lf 14832607389) (lf 14832607389)) (node (lf 16711622839) (lf 16912449553) (lf 16711622839) (lf 16711622839)) (lf 7449731143) (lf 62129454243941)) (node (node (lf 125905424130211) (lf 3408193) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738356244527) (lf 117660629778496) (lf 35738356244527) (lf 35738356244527)) (lf 1777753) (lf 62129722712109)))) (node (node (node (node (lf 1597603) (lf 132507057823949) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 3195211) (lf 100616656707747) (lf 100616656707747)) (node (lf 864796144299327646) (lf 13422805064) (lf 864796144299327646) (lf 864796144299327646)) (lf 66526426767385)) (node (node (lf 1234000593027235859) (lf 9445818464106941382832) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11611234469) (lf 3219847) (lf 11611234469) (lf 11611234469)) (lf 1026932878649892996) (lf 53332690034775)) (node (node (lf 88520954912905) (lf 70927023808609) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416606373) (lf 1106004) (lf 12416606373) (lf 12416606373)) (lf 12175256455500821782594) (lf 15772475619)) (node (node (lf 14966841503) (lf 3408153) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455803985946) (lf 100066832859176) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62128917192777) (lf 136905372803303))) (node (node (node (lf 1122439) (lf 62129856897103) (lf 1122439) (lf 1122439)) (node (lf 31339370061833) (lf 3391835) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691421881) (lf 131955757547606) (lf 106115691421881) (lf 106115691421881)) (lf 51133398212635)) (node (node (lf 10268876947) (lf 2039929) (lf 10268876947) (lf 10268876947)) (node (lf 7449600047) (lf 1187845) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 123710025195679)) (node (node (lf 87421711769747) (lf 141304224751841) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396149973103861782) (lf 1032199) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1679437) (lf 130307766132901)) (node (node (lf 123708011454623) (lf 3162407) (lf 123708011454623) (lf 123708011454623)) (node (lf 9224227824150619963546) (lf 105565330604086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14430134467) (lf 9150666052579048063144))) (node (node (node (lf 1679505) (lf 1080995317913796782) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 3359079) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9445602264933595545760) (lf 136354475212896) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 9224371956933029675210)) (node (node (lf 84023517438318590189256710) (lf 16846250171) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695688745) (lf 1089620) (lf 62125695688745) (lf 62125695688745)) (lf 40136939708425) (lf 70925010214945)) (node (node (lf 4093911069) (lf 3195139) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558553) (lf 14630920282) (lf 35737953558553) (lf 35737953558553)) (lf 14832738501) (lf 128108608643239)) (node (node (lf 12013838499) (lf 3506487) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021037) (lf 117660227125306) (lf 139100906021037) (lf 139100906021037)) (lf 12617996333166656798742) (lf 131407411962027))) (node (node (node (lf 1433759) (lf 111225344864161882050265136) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 3408241) (lf 129205167022243) (lf 129205167022243)) (node (lf 14161633475) (lf 138554169589866) (lf 14161633475) (lf 14161633475)) (lf 68725987057741)) (node (node (lf 1253401) (lf 1153060609606779068) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 16912449541) (lf 132504104607913) (lf 132504104607913)) (lf 128106595147913) (lf 141302345474265)) (node (node (lf 2214846487) (lf 3244301) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297257) (lf 92369177608216) (lf 136901614297257) (lf 136901614297257)) (lf 14966989007) (lf 62129454243913)) (node (node (lf 11611218085) (lf 3522881) (lf 11611218085) (lf 11611218085)) (node (lf 35738356211743) (lf 126456722931776) (lf 35738356211743) (lf 35738356211743)) (lf 48934106603545) (lf 62129722662989)))) (node (node (node (node (lf 172037) (lf 139104127590605) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 3342673) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581121) (lf 15301640276) (lf 1581121) (lf 1581121)) (lf 136903762043081)) (node (node (lf 14161191059) (lf 2056371) (lf 14161191059) (lf 14161191059)) (node (lf 12685025453) (lf 3441021) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 69825498701911)) (node (node (lf 6789122479188201341064) (lf 70927023611969) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685090981) (lf 15033491552) (lf 12685090981) (lf 12685090981)) (lf 129206509478091) (lf 15772442787)) (node (node (lf 53328528793625) (lf 3522841) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559979) (lf 11274977320) (lf 105016045559979) (lf 105016045559979)) (lf 132505178595529) (lf 136904835915945))) (node (node (node (lf 1122313) (lf 69826438324327) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 3342685) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691389089) (lf 123159932829786) (lf 106115691389089) (lf 106115691389089)) (lf 1558297154224209946)) (node (node (lf 1237015) (lf 141303956185273) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 10201636888) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 122610245099679)) (node (node (lf 120407060603027) (lf 141304224555201) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 11275477032) (lf 105015777091751) (lf 105015777091751)) (lf 6241787981) (lf 1062977070778040484)) (node (node (lf 123708011454617) (lf 3457321) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222026797) (lf 119858981978166) (lf 35738222026797) (lf 35738222026797)) (lf 981902380672499858) (lf 61030211084363))) (node (node (node (lf 1417373) (lf 1974385) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 3506535) (lf 58827831877675) (lf 58827831877675)) (node (lf 1597507) (lf 128658162139236) (lf 1597507) (lf 1597507)) (lf 9224362949183415074970)) (node (node (lf 100615985504407) (lf 8389500989) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446957) (lf 14630821978) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485877828) (lf 106390194929471083827036192)) (node (node (lf 10537361557) (lf 3350935) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136281) (lf 15302008932) (lf 66524279136281) (lf 66524279136281)) (lf 1695823) (lf 131407143526599)) (node (node (lf 15235080355) (lf 3440955) (lf 15235080355) (lf 15235080355)) (node (lf 16980123837) (lf 126456320278586) (lf 16980123837) (lf 16980123837)) (lf 119311441649815) (lf 8781713157805590528170))) (node (node (node (lf 1187857) (lf 141303419363565) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 3506545) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 46734143692867) (lf 16107159664) (lf 46734143692867) (lf 46734143692867)) (lf 139103322218715)) (node (node (lf 48930482233367) (lf 1720445434923434078) (lf 48930482233367) (lf 48930482233367)) (node (lf 8855301943827497287824) (lf 1187847) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119310502109321) (lf 123709622460577)) (node (node (lf 6375596055) (lf 3162383) (lf 6375596055) (lf 6375596055)) (node (lf 16711688377) (lf 109961363914776) (lf 16711688377) (lf 16711688377)) (lf 16040714443) (lf 57731273269289)) (node (node (lf 8412490009117514285188) (lf 3227973) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705583) (lf 138551351017536) (lf 69823216705583) (lf 69823216705583)) (lf 66526426882121) (lf 110016824868412175078228012))))) (node (node (node (node (node (lf 1335429) (lf 132507057873069) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 3342663) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691405487) (lf 123158724870216) (lf 106115691405487) (lf 106115691405487)) (lf 53332287332377)) (node (node (lf 1187977) (lf 132507057856689) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 3408249) (lf 7315234859) (lf 7315234859)) (lf 97926681115943859833552900) (lf 139103322218653)) (node (node (lf 84628054252200188107210760) (lf 1720444884026638398) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1466515) (lf 11275395112) (lf 1466515) (lf 1466515)) (lf 8560262138234951729288) (lf 9445746397716005126304)) (node (node (lf 12819112095) (lf 3391763) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184553) (lf 125354526933016) (lf 136902151184553) (lf 136902151184553)) (lf 1712209) (lf 66528037642281))) (node (node (node (lf 1351813) (lf 9298240007368015970476) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 3359063) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 70922862469153) (lf 16912449620) (lf 70922862469153) (lf 70922862469153)) (lf 136904298930329)) (node (node (lf 14161240211) (lf 1024121) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 3408255) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151012419) (lf 52232909938719)) (node (node (lf 1269787) (lf 70926889525313) (lf 1269787) (lf 1269787)) (node (lf 103366442500244) (lf 15704580202) (lf 103366442500244) (lf 103366442500244)) (lf 129206509461699) (lf 130307766132963)) (node (node (lf 53330676293657) (lf 3178785) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911276715) (lf 126455112319016) (lf 105015911276715) (lf 105015911276715)) (lf 132506252353737) (lf 136904835899593))) (node (node (node (lf 110512261243017) (lf 132507192090831) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 3473761) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115557171361) (lf 136354072559706) (lf 106115557171361) (lf 106115557171361)) (lf 121510733439179)) (node (node (lf 47830836387863) (lf 140754200232120) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 12482723845) (lf 12819226791) (lf 12819226791)) (lf 7896134315035445444742) (lf 1004422578034032798)) (node (node (lf 120409073868947) (lf 1157563659344281824) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552530086) (lf 12886089792) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027432139) (lf 61029808136231)) (node (node (lf 8265006124671490523280) (lf 3522863) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953559227) (lf 131953610063926) (lf 12953559227) (lf 12953559227)) (lf 5704818709) (lf 1630363545428901930))) (node (node (node (lf 9961593105864873607174) (lf 62129856716849) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 3457387) (lf 129204361732267) (lf 129204361732267)) (node (lf 13356277955) (lf 128658296356966) (lf 13356277955) (lf 13356277955)) (lf 68725987057755)) (node (node (lf 118209782145171) (lf 139105067180253) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783085) (lf 15435874309) (lf 106114751783085) (lf 106114751783085)) (lf 99135754527527676485861384) (lf 123710025212065)) (node (node (lf 14832378013) (lf 3547567) (lf 14832378013) (lf 14832378013)) (node (lf 12953526455) (lf 16107315312) (lf 12953526455) (lf 12953526455)) (lf 5302214727) (lf 1071984270166769830)) (node (node (lf 55528357437477) (lf 3277119) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401632412) (lf 12483280954) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 972895731106496662) (lf 62129722712165)))) (node (node (node (node (lf 1597575) (lf 139104127639757) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 3457353) (lf 56628540137507) (lf 56628540137507)) (node (lf 105015911309487) (lf 131954818023496) (lf 105015911309487) (lf 105015911309487)) (lf 66526963769417)) (node (node (lf 1204243) (lf 9445818464107210014896) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 3506553) (lf 7315365933) (lf 7315365933)) (lf 918844288368394372) (lf 1135028616763637916)) (node (node (lf 119307280507029) (lf 70927023841377) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824099) (lf 12886007872) (lf 12550824099) (lf 12550824099)) (lf 58829979623499) (lf 15772459235)) (node (node (lf 14966579355) (lf 3211543) (lf 14966579355) (lf 14966579355)) (node (lf 1531963) (lf 136349643374616) (lf 1531963) (lf 1531963)) (lf 53331750395977) (lf 136904835916005))) (node (node (node (lf 188423) (lf 69826572574827) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 3490135) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96718788228421268288176160) (lf 125358687682646) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1117015867454570648)) (node (node (lf 46731190542357) (lf 1024085) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 3539327) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 69825364418591)) (node (node (lf 50031738707987) (lf 70926620958785) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 16644104312) (lf 1499191) (lf 1499191)) (lf 1053955576194228418) (lf 130307497681061)) (node (node (lf 88521357631641) (lf 3178789) (lf 88521357631641) (lf 88521357631641)) (node (lf 7010609527555859234970) (lf 138549740404776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8855446076609906933904) (lf 136905372803241))) (node (node (node (lf 9887797121271134814212) (lf 131407411994831) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 3375461) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115288670369) (lf 126458870415456) (lf 106115288670369) (lf 106115288670369)) (lf 138003676356811)) (node (node (lf 47832446984211) (lf 16980599003) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 13422362629) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 53332555800657)) (node (node (lf 1286173) (lf 1157561459784024256) (lf 1286173) (lf 1286173)) (node (lf 855784546461073558) (lf 1187924) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027432133) (lf 13208364209916567142438)) (node (node (lf 1306066984232058915) (lf 3408183) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 12685107373) (lf 105565599039546) (lf 12685107373) (lf 12685107373)) (lf 1540282755513507910) (lf 138004616011979))) (node (node (node (lf 1302663) (lf 62129454063665) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 3342701) (lf 102816082649251) (lf 102816082649251)) (node (lf 13624729795) (lf 15436071014) (lf 13624729795) (lf 13624729795)) (lf 53332555767885)) (node (node (lf 7896026202252887867526) (lf 139104127525053) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106114751766697) (lf 16107217008) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013063) (lf 141302345490641)) (node (node (lf 8117414157133615939732) (lf 3227913) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719529) (lf 16912621692) (lf 106115288719529) (lf 106115288719529)) (lf 7449862223) (lf 57731273498697)) (node (node (lf 11611185315) (lf 3440961) (lf 11611185315) (lf 11611185315)) (node (lf 35738356244511) (lf 119859653066816) (lf 35738356244511) (lf 35738356244511)) (lf 53332287348821) (lf 68726792478821)))) (node (node (node (node (lf 873787397950718084) (lf 132507057823917) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 3244363) (lf 127004935774371) (lf 127004935774371)) (node (lf 864796144299262110) (lf 14362001492) (lf 864796144299262110) (lf 864796144299262110)) (lf 123709622509769)) (node (node (lf 10134659219) (lf 9445818463007429755056) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 3375485) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 69825498701915)) (node (node (lf 119307817394325) (lf 70927023808577) (lf 119307817394325) (lf 119307817394325)) (node (lf 12685041829) (lf 14362001415) (lf 12685041829) (lf 12685041829)) (lf 12175328513094859710530) (lf 15504007363)) (node (node (lf 8191210140627843104918) (lf 3424537) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1414164371881812010) (lf 102265856147496) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 101553310987325458780586000) (lf 132506789404873))) (node (node (node (lf 1237127) (lf 62129856897071) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582308) (lf 3440987) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691421857) (lf 136353804124246) (lf 106115691421857) (lf 106115691421857)) (lf 1558297154291458122)) (node (node (lf 10537312403) (lf 8121032793) (lf 10537312403) (lf 10537312403)) (node (lf 91277957943850287122169894) (lf 1089553) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007083520195) (lf 123710025162959)) (node (node (lf 102815008792731) (lf 141304224751809) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396146674501730326) (lf 1106046) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 5436448843) (lf 128108474179749)) (node (node (lf 106113677893785) (lf 3375401) (lf 106113677893785) (lf 106113677893785)) (node (lf 9224218816401005428890) (lf 109963377180726) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14430134419) (lf 8855486620552901755048))) (node (node (node (lf 1286277) (lf 1080995317913600174) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 3408231) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9445602264933595480224) (lf 138553498501216) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8191345281055680184474)) (node (node (lf 87421443301523) (lf 16846119099) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446959) (lf 14362001413) (lf 62126769446959) (lf 62126769446959)) (lf 48933703852103) (lf 106390194929471084095537232)) (node (node (lf 6241394717) (lf 3219847) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023607) (lf 15033171985) (lf 66524816023607) (lf 66524816023607)) (lf 15906480325) (lf 131407277777095)) (node (node (lf 15235063971) (lf 3522871) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021021) (lf 119859250413626) (lf 139100906021021) (lf 139100906021021)) (lf 119311441748119) (lf 129207851638955))) (node (node (node (lf 1695903) (lf 111225898279995991998988336) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 3441009) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15235375299) (lf 15704506474) (lf 15235375299) (lf 15235375299)) (lf 68725987057693)) (node (node (lf 18143619768341) (lf 1139548160517701820) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084346957107568115856) (lf 16912523388) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119311039013061) (lf 123709890961569)) (node (node (lf 4228128799) (lf 3260685) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297241) (lf 100065759117336) (lf 136901614297241) (lf 136901614297241)) (lf 16040730831) (lf 62129454243881)) (node (node (lf 125905692598437) (lf 3547567) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956087) (lf 128655746220096) (lf 69823350956087) (lf 69823350956087)) (lf 53332287348809) (lf 62129722662957)))) (node (node (node (node (lf 303109) (lf 139104127590573) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 3375445) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356162593) (lf 15435874388) (lf 35738356162593) (lf 35738356162593)) (lf 119311441666201)) (node (node (lf 10403111059) (lf 1859795) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 3506557) (lf 15906250925) (lf 15906250925)) (lf 47834058006599) (lf 53332690001951)) (node (node (lf 7969822190145161576596) (lf 70926889590897) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685090965) (lf 15301640199) (lf 12685090965) (lf 12685090965)) (lf 120410282221763) (lf 8634112179769926238370)) (node (node (lf 53330676293663) (lf 3195163) (lf 53330676293663) (lf 53330676293663)) (node (lf 105016045559963) (lf 117659019165736) (lf 105016045559963) (lf 105016045559963)) (lf 132506252353743) (lf 128108608430249))) (node (node (node (lf 40134926082057) (lf 61030076833871) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 3318163) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 141300197744825) (lf 125358956118106) (lf 141300197744825) (lf 141300197744825)) (lf 122610379350227)) (node (node (lf 17044108140563) (lf 141303956054201) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040468655) (lf 11274616837) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 1008928926708973774)) (node (node (lf 120409073885339) (lf 141303956250849) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091735) (lf 12214255633) (lf 105015777091735) (lf 105015777091735)) (lf 7315529805) (lf 1044961022799544484)) (node (node (lf 7084274890716363292816) (lf 3506473) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738222026781) (lf 123157516910646) (lf 35738222026781) (lf 35738222026781)) (lf 5973385285) (lf 59930564976683))) (node (node (node (lf 1679517) (lf 70926084202605) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 3539303) (lf 58827831894059) (lf 58827831894059)) (node (lf 4765294659) (lf 131956697071716) (lf 4765294659) (lf 4765294659)) (lf 9224371956382669815962)) (node (node (lf 118208171548823) (lf 14020102025498287898684) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 15033171973) (lf 62126769446953) (lf 62126769446953)) (lf 99135164195684672269221896) (lf 106390194929469984315408416)) (node (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (node (lf 35737953443865) (lf 15435874321) (lf 35737953443865) (lf 35737953443865)) (lf 5436465227) (lf 131407143297191)) (node (node (lf 12013887651) (lf 3506491) (lf 12013887651) (lf 12013887651)) (node (lf 139101174472877) (lf 128655343566906) (lf 139101174472877) (lf 139101174472877)) (lf 122609976631447) (lf 9224444023324234301610))) (node (node (node (lf 139273) (lf 132507192107217) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 3277173) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 55530236715075) (lf 138555109113976) (lf 55530236715075) (lf 55530236715075)) (lf 123709890977949)) (node (node (lf 48932092846103) (lf 1720445434923434046) (lf 48932092846103) (lf 48932092846103)) (node (lf 8855301943827363070096) (lf 1105937) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128106595131529) (lf 141302345441441)) (node (node (lf 6375858207) (lf 3211535) (lf 6375858207) (lf 6375858207)) (node (lf 12416524441) (lf 10201235480) (lf 12416524441) (lf 12416524441)) (lf 14966972615) (lf 62129454227529)) (node (node (lf 1368103) (lf 3260741) (lf 1368103) (lf 1368103)) (node (lf 69823216705567) (lf 12885934144) (lf 69823216705567) (lf 69823216705567)) (lf 48934106505241) (lf 110016824881924623227781164))))) (node (node (node (node (node (lf 1597573) (lf 139104127639781) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 3375433) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115691405471) (lf 125357748158536) (lf 106115691405471) (lf 106115691405471)) (lf 66526426865737)) (node (node (lf 1319057) (lf 141303419314385) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 3424633) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 1135030266232520908)) (node (node (lf 84628054252200188107194376) (lf 2105473) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12550856883) (lf 12214919222) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443769480) (lf 9445746397715736690848)) (node (node (lf 14966595743) (lf 3424531) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184537) (lf 126454038577176) (lf 136902151184537) (lf 136902151184537)) (lf 53331750412361) (lf 62129453998121))) (node (node (node (lf 1613957) (lf 9298240007367613317292) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 3408215) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96716463925156082222497824) (lf 1032276) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 136903761928345)) (node (node (lf 7748434236364146507923) (lf 991333) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 3441023) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 69825364451407)) (node (node (lf 32437673631771) (lf 70926889394241) (lf 32437673631771) (lf 32437673631771)) (node (lf 101167016476820) (lf 16107044871) (lf 101167016476820) (lf 101167016476820)) (lf 129207314800843) (lf 128108474425541)) (node (node (lf 87045020344130017658339344) (lf 3211553) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015911276699) (lf 128654135607336) (lf 105015911276699) (lf 105015911276699)) (lf 8265082710607389065360) (lf 136904835899561))) (node (node (node (lf 6198790635083801870468) (lf 132507192090799) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 3490145) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197728441) (lf 138553095848026) (lf 141300197728441) (lf 141300197728441)) (lf 121510733439131)) (node (node (lf 47832447000599) (lf 136904768684216) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 12483338298) (lf 16040452263) (lf 16040452263)) (lf 8486430125394151096454) (lf 1843297)) (node (node (lf 837756402579759250) (lf 1157563659344281792) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552530070) (lf 13422362641) (lf 855785096552530070) (lf 855785096552530070)) (lf 13758980293) (lf 1612349146718330950)) (node (node (lf 1335331) (lf 3178801) (lf 1335331) (lf 1335331)) (node (lf 106115557187757) (lf 136351656640566) (lf 106115557187757) (lf 106115557187757)) (lf 12544200349672429617172) (lf 131407546245323))) (node (node (node (lf 1302673) (lf 62129722695761) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 3506539) (lf 102815948431523) (lf 102815948431523)) (node (lf 13624713411) (lf 131956831289446) (lf 13624713411) (lf 13624713411)) (lf 53332555816989)) (node (node (lf 118209782210711) (lf 141304224653533) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751783081) (lf 15436128358) (lf 106114751783081) (lf 106114751783081)) (lf 114912455614661) (lf 123710025179345)) (node (node (lf 12684861589) (lf 3383707) (lf 12684861589) (lf 12684861589)) (node (lf 12416639145) (lf 16643981329) (lf 12416639145) (lf 12416639145)) (lf 7449731147) (lf 1071983720075411622)) (node (node (lf 10773348923200854310916) (lf 3350935) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (lf 999917878962077846) (lf 68727060930667)))) (node (node (node (node (lf 1335443) (lf 139104127639725) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 3490121) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015911309471) (lf 136352864600136) (lf 105015911309471) (lf 105015911309471)) (lf 53332287234073)) (node (node (lf 1543675923) (lf 8892402629997261095088) (lf 1543675923) (lf 1543675923)) (node (lf 90673421238059478307651620) (lf 3539321) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1026930679425286276) (lf 1135030266232406172)) (node (node (lf 101715631349911) (lf 70927023841345) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550824083) (lf 13422878792) (lf 12550824083) (lf 12550824083)) (lf 58829979639883) (lf 15369789635)) (node (node (lf 12819095703) (lf 3227927) (lf 12819095703) (lf 12819095703)) (node (lf 34638710399003) (lf 138548666662936) (lf 34638710399003) (lf 34638710399003)) (lf 62127843418185) (lf 128108608659657))) (node (node (node (lf 319495) (lf 62129856929839) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 3539287) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268019740704) (lf 126458199326806) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1117015867454455960)) (node (node (lf 10182728842672787832836) (lf 827477) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3154468903) (lf 1105925) (lf 3154468903) (lf 3154468903)) (lf 98531217821735768159698950) (lf 123710025195735)) (node (node (lf 10404224882845128286226) (lf 70926084087873) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772698647) (lf 16912449543) (lf 31339772698647) (lf 31339772698647)) (lf 1053962173398221003) (lf 125909316706469)) (node (node (lf 123705863954589) (lf 3195173) (lf 123705863954589) (lf 123705863954589)) (node (lf 9224227824150620029098) (lf 11275321384) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8855446076609772716176) (lf 132506789159081))) (node (node (node (lf 1286289) (lf 131407411994799) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 3391845) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7121298999747529801888) (lf 128657893703776) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 138003676356763)) (node (node (lf 47832447049751) (lf 16980598971) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695688749) (lf 13422862408) (lf 62125695688749) (lf 62125695688749)) (lf 44535120453701) (lf 53332555735073)) (node (node (lf 2214830107) (lf 3162371) (lf 2214830107) (lf 2214830107)) (node (lf 1515577) (lf 14362001425) (lf 1515577) (lf 1515577)) (lf 14832771277) (lf 1612349146650951718)) (node (node (lf 11208532131) (lf 3424567) (lf 11208532131) (lf 11208532131)) (node (lf 12685107357) (lf 109963645616186) (lf 12685107357) (lf 12685107357)) (lf 1540282755513507862) (lf 130307900137643))) (node (node (node (lf 1433735) (lf 111225898279995991999184976) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 3285391) (lf 129204361715875) (lf 129204361715875)) (node (lf 14161600707) (lf 131957099724906) (lf 14161600707) (lf 14161600707)) (lf 68725987057749)) (node (node (lf 7896026205551489900678) (lf 1153060609606910172) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030833321) (lf 16643981317) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906183) (lf 141302345490593)) (node (node (lf 1302559) (lf 3178765) (lf 1302559) (lf 1302559)) (node (lf 106115288719513) (lf 1032209) (lf 106115288719513) (lf 106115288719513)) (lf 14027448523) (lf 57731273498665)) (node (node (lf 125905692565667) (lf 3473729) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823350956091) (lf 123158187999296) (lf 69823350956091) (lf 69823350956091)) (lf 48934106603593) (lf 59930565189677)))) (node (node (node (node (lf 1089541) (lf 139104396091597) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 3342667) (lf 100617059377319) (lf 100617059377319)) (node (lf 864796144030826654) (lf 14630469716) (lf 864796144030826654) (lf 864796144030826654)) (lf 136904298930391)) (node (node (lf 10403094675) (lf 2056419) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 3391869) (lf 15906218155) (lf 15906218155)) (lf 43435608825923) (lf 53332690034719)) (node (node (lf 119307280490633) (lf 70927023743073) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685041813) (lf 14362402902) (lf 12685041813) (lf 12685041813)) (lf 113813212455107) (lf 15504007331)) (node (node (lf 1318945) (lf 3473689) (lf 1318945) (lf 1318945)) (node (lf 1414164371881811994) (lf 105564391079976) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 101553901350691461298487312) (lf 132506789404841))) (node (node (node (lf 1368199) (lf 69826572574799) (lf 1368199) (lf 1368199)) (node (lf 89464347790445215167578120) (lf 3490139) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197744829) (lf 138552827412566) (lf 141300197744829) (lf 141300197744829)) (lf 1558297154291458074)) (node (node (lf 10537345173) (lf 13872528070709319761976) (lf 10537345173) (lf 10537345173)) (node (lf 11879702699) (lf 1187973) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 123710025162911)) (node (node (lf 120407194837147) (lf 141304224686305) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 10201735192) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241755211) (lf 130307497435301)) (node (node (lf 123705863938201) (lf 3408169) (lf 123705863938201) (lf 123705863938201)) (node (lf 9224227823600260169882) (lf 12214501430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14698569923) (lf 9150666052579047833768))) (node (node (node (lf 1417349) (lf 1080995317645164718) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 3424615) (lf 1400875) (lf 1400875)) (node (lf 9445602264933327044768) (lf 15033417824) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9224371956933029675162)) (node (node (lf 100615582834835) (lf 1135045110511911098) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416605737) (lf 14362386518) (lf 35737416605737) (lf 35737416605737)) (lf 57729259986953) (lf 106390194929471084095537184)) (node (node (lf 4093878293) (lf 3227907) (lf 4093878293) (lf 4093878293)) (node (lf 31339772715033) (lf 15033573472) (lf 31339772715033) (lf 31339772715033)) (lf 15906611405) (lf 131407277777063)) (node (node (lf 11476983971) (lf 3359035) (lf 11476983971) (lf 11476983971)) (node (lf 12953559213) (lf 123157785346106) (lf 12953559213) (lf 12953559213)) (lf 122610110881991) (lf 9224444023324234498250))) (node (node (node (lf 1695919) (lf 111225898279995991730552880) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 3457393) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8338874188302428700867) (lf 136355548954736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 105181121517887267174711324)) (node (node (lf 13745439023113) (lf 1153060608667254972) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855234388183685070992) (lf 1032197) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107132035269) (lf 141302345474257)) (node (node (lf 2080595991) (lf 3293453) (lf 2080595991) (lf 2080595991)) (node (lf 12953526441) (lf 102264782405656) (lf 12953526441) (lf 12953526441)) (lf 13893198023) (lf 66527500755017)) (node (node (lf 15369314469) (lf 3391811) (lf 15369314469) (lf 15369314469)) (node (lf 69823350956063) (lf 131954281152576) (lf 69823350956063) (lf 69823350956063)) (lf 66526963769431) (lf 68727060930637)))) (node (node (node (node (lf 565253) (lf 9298240007368016167116) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 3391829) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738222010401) (lf 15704342612) (lf 35738222010401) (lf 35738222010401)) (lf 136903762043033)) (node (node (lf 12013723795) (lf 1859763) (lf 12013723795) (lf 12013723795)) (node (lf 12684992677) (lf 3539325) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 69825498701903)) (node (node (lf 7969822186296669536392) (lf 70926889590881) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416491669) (lf 15301927012) (lf 12416491669) (lf 12416491669)) (lf 129206375243971) (lf 1876069)) (node (node (lf 35736342732825) (lf 3244315) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399648939) (lf 119858042454056) (lf 103916399648939) (lf 103916399648939)) (lf 123709085556937) (lf 136905372803301))) (node (node (node (lf 79790579942186610048679940) (lf 61030076833839) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 3375457) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 126458467762266) (lf 141300197744817) (lf 141300197744817)) (lf 122610379350219)) (node (node (lf 30238247673875) (lf 136904835801273) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 11275378728) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 1008928926708973726)) (node (node (lf 102815008776339) (lf 141303956250817) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107859607) (lf 12215001142) (lf 101717107859607) (lf 101717107859607)) (lf 6241755205) (lf 1062975421309026468)) (node (node (lf 8264866511433774596240) (lf 3522857) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311931) (lf 125356540198966) (lf 68723839311931) (lf 68723839311931)) (lf 6241820741) (lf 1630363545496281162))) (node (node (node (lf 1679533) (lf 62129856946257) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 3359083) (lf 58827831861283) (lf 58827831861283)) (node (lf 5033730115) (lf 136354743648356) (lf 5033730115) (lf 5033730115)) (lf 1810525)) (node (node (lf 118209782161559) (lf 141304224768237) (lf 118209782161559) (lf 118209782161559)) (node (lf 91880723694654925561987088) (lf 15033475168) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754491495030974873608) (lf 123710025212121)) (node (node (lf 14832345243) (lf 3449251) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023593) (lf 15436226662) (lf 66524816023593) (lf 66524816023593)) (lf 5436465223) (lf 1071984270166999238)) (node (node (lf 15235113123) (lf 3522875) (lf 15235113123) (lf 15235113123)) (node (lf 139101174472861) (lf 131953878499386) (lf 139101174472861) (lf 139101174472861)) (lf 122609976533143) (lf 9224435015574619766954))) (node (node (node (lf 270353) (lf 141303419363561) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 3342709) (lf 1417261) (lf 1417261)) (node (lf 46734412161093) (lf 16644030584) (lf 46734412161093) (lf 46734412161093)) (lf 139103053766861)) (node (node (lf 48930482233353) (lf 1720445434923302974) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499315) (lf 1187975) (lf 1499315) (lf 1499315)) (lf 8560262142083443769540) (lf 9445746397716005191888)) (node (node (lf 86441664369572614550798358) (lf 3244303) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622825) (lf 117657945423896) (lf 16711622825) (lf 16711622825)) (lf 16040714439) (lf 62129454227497)) (node (node (lf 25841275035683) (lf 3342661) (lf 25841275035683) (lf 25841275035683)) (node (lf 69823216672799) (lf 13422461000) (lf 69823216672799) (lf 69823216672799)) (lf 66526426882073) (lf 132507057873125))))))
set_option maxRecDepth 524288 in
private def p1095575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bac2508de990621d1a698c2a103f534363b481fd04361ec45728acd149b12843a54237869e03cc5268a07136a007c00e801905fe340c6c181fd0812230c3b48d0d157a08dc6988ae50f321e343c98acd15c22bac272886b0e4534c655780170e8634c2686c769003e00646bd87b11a1a2b926a3cd4711f9379e34d88ff1542259c51f86d70cde2b426f2c8310ed61d226c7c4a10b9936262018d8e9b0b007c00e80191a060dac0fe88c30ed2362411c8d851599362e6c58d829bc72bdc6d2c69b11fd172e0638ac1017617ac2ff85f90bfa172c07e8aef15ba2b346c68ddf120e250449e8ac915d62bdc47f8aa112ce27a46d2842e9bc312ec3af4ddf87ce360a6eec8fb1bb734e451f4dd9858a01e26ebca211bab1b746e9c95f148537463c988c08ac7158c47d4d89803a00643b487b11b1136a600f80190ed236a4272859315d5373e1ed88f69b9b1abc2f14dab8c3636ac4604dcb86f62312527ca99149d369e6d38aee9b9320640304dc7951a266652489989ac3006c00c81071ac226426e2cad10c16181456e894115dd370e67d8a3e9b8323043d587991b6e2bac5728dbf906223f26dec7ab118135c64838d7111fe2b943488dbb8976179a6dcc83b0e9d36de553895f139e0cc26dac9cb1b672a8c4f44dab83fa33f46d54db192be2a1a6d2c2dd1b4936be3028ad09b5b2a1c54489ec9b531e4c3d68da915c936ae57287b11b53082455e4da78c162b426d2cabd1b471ec46a14da186622b022b6c8ff0ada23f26cfc8cd11e5367632f8656933b0fd4198497d8d2a0194098897d152626726cdc30707960ec26ccc7ad15d5365e1b8893511862acc00b83db05fe340c1918459039e090414c82f70f3e07ea6cac967154223fa6c9c3db06ca114a6c8c3d10761363e18383469b1b0dac4624d8b955e005c17f8d0306d60b144618ad1115e2b843c687a7044e003c0e78323064e0f8c05c4d179266345a6c4c2391579361e4dd842912c227ba6c2c4e1157a128410d8ae49b070bfc1b583469b0325844dd4d7f8d72149c32e4d7d903a01826bdc79b1af30e144614a9795322a5a6bbc3f515ed35d6385878d0ebd355e30b8d4d928223026a2c9351a2f2bcc42fc8ad15a11b2e00e80190662272c4b389b50d962af468b82388d970cc44e8896114b2272c4b38a4d140e007c00e80191aae1d246a28ac9070a1b2c3d887a70f5a2b345708aeb09ca217c3914d45834a351456e87a71a9a2b82652c373194935ce1b88aaf002e0bfc6818d63058a34c6113800f039e0c8c19383d9017133966728aa0994b086c3cd83491a6213046524d71920e24f447e883115d535be3c688c69a2f1da43ba877b15d62b3430d88c1127a24fc68b4d6d8c3623026b5c8cd0cad35a64898d678d2a23fa6b2c6910bc5358e17f8365068d35864b389cb0661357e35d85e89abb0bcc22c4d5b83fa02ec6a84d598a52197267fc61719fd355e3b48d4515920e1446188c7127e186c57587731599355640888949aa70f740304d5185fe0d9c1a44d4f926a23126a6c61711562bcc1bf8d4b926623126a4ca99143d1b2e00f8019118e230c30b861b127e2b745668af715d6164c41884e50d96351e69c8a069a8b069456e86171a870dfc4634d4186ee34fe0fb824c9a7b244441888b711fa34ee5418d3995462a8269bcaaf002e07dc191889f060a0c0c39e8487002934d644f83229a6707f46814d31955e005c697c30b06120052696cd03158134ae1b888c29a530dec46149d792ce275a693c3650691349649a8d2386e22312690c9631379347e3c688c09a3b13844b1c963141d346e40388cb11e1346625485cd0ada1d1a68bcac9034a2b7268ac5cd1a272414688ca2915122a9a687c37b127e230a365c8fd120a241c36588c10c2e2b72501ca811405343656684a109c1342e41d88fc9a1312543a34d0795de22a45684d0587b61162681c2ff06d60d22680c79319ff24f44604cfd89761e6430d8763113a179267dcaa314a533e62a9806099c715246714cf78e7a1cec2aa881500c133d639e873b0aaa1232676c57f19d933ce13987e099e31f943e04cef842a1e6c3b14a5f9546297a676c2c900f133ae0fe81e099d3152c32d4ce794a6339655189b499c7152c4774ce191420e8432b4cdf84c60eca66ec7111145336e06780cd19a933664e88cd794f2296266ac20d041e334e4a9800099a3078c39f4ccf828a195a666c4950b05332e0638332999308241984cc78b7216dc00a4cc58cfe0182661c3d519513306186830f002932fe3ec87e10546152c0304cbd8c3a17924b8c04d035225c454989a6997725f465cc04d12ab25544b84cb790561d224a7c94f000132d638c85290fbd32ce38c871b002932c6000804d129e2a444b74caf950632b655189ca9957294c3a34ca9901e20340304ca786020f141d84ca5913e324a651c3f911f9328625d85e0896312c464fc52308ed254e0328953152625f264ec0b30651326e4be806499332a8c5414c9788d6119c3eb4c958b6616d400a4c9384361d8a646c8a9183132266448c8d03ee2ecc648c35f1725323e60e877118413236644835906aa07dc5cb4c8b991630ac3068c00991717dc2fd8c0499130d3c1914c87990e322460a85f71831322630185f11855321e6118c350bda314a642c8a71152306a641c023012e056c0a3806700c1) (q (ReplayFast.packedGroup 6 0x287e673823894130e042f588c492c3217c07c8ab90176007c00c890712c22824313862511722b445668add115a22bc5798ae1126224d45758af71592164c34d8ad911fe26dc5508aa715ca259c4af870b140e273c27284dd0f0e125455e876303fa086c6d04a099412217c4b0890701f22ae405d89bb15a222b44578af315c224c449a87a50f1a2bac57b8d37159126ee1c088c692c32b442f68df88da703e455c8381118602ec313862515a22b3456e86d31b3125765518a248da7287c511895d12c21b4c4dd8ac09a3b007400c87751a61217e07c8ab9070202ec56a861f118a231c4838d1d10be2bcc4988933126a2bac57b8add15922b444578ae10f4a1e3469bcacd15ca2b644db4d3185ba08f268ecad501f22ae41c0861f118e231442f8af312662b745688601115e2b343d28ae093cb260453789e49a2f07dc3d1873a9a1b2064683c3e111e11b2e1f183e10d95260e250874692b71c3445145638ac2158a432c3771ab91b2e40b80608b970c041e2832281f303e4683423780ca256c4c140fb920610bc43286da81f302ec2e580c715821b2c1a780fb01f2343468e8ac9046e259c4628aa114a603cc00b8d831a060bfc461840915ee37ac68b8add10be2bcc1ed8d9706461bd40e788f70e6634c268bcd8315ee102c20483e705fe2acc3638da5121a2bcc1ed8d97064a05840df4d0d9a1a241c6c18d0307ce345c5648941126a2b745798de715ed345e0fe834f06ba2af410d8ae514120f9c45c890710be2bcc4988aeb15ee20c434d8da5136e2a845538acd12ce257c4f48a3f14ae2b4436d8749115e21b4570842d077234da686c34f118e1da44838aaf003e00646c18d0305fe0f9c1628d0d157a0d745648941127e10dc56e8af715d60c8c6d281cf1542089c4b38799140e37ea686c769003e00646d1879b159a34345724ca594a632565518a068d97172c0638ac1017603ec36580f315a2362c6fb49bb937628346c246cb8d96282668b8adc8d972b0436581a51a891b2e00c801b020e26444b38aa11b06241c1f38de28d9316c46e645cb95aa03ec05d85cb01f21b241a788c30ed232945648c950c362b34568861715ba03cc00f801b003238142e38a1f12ba2824272859315d61eb43c986ca994b2b441a7835d157a230c3d38d60992b0d3c46246c98d92185c30d8add15a22b346528ac906a632546ef8ac0994b241c00f801b126a24fc6b94c958d92185c56e8ad10c362b3457b835306ba2b0455e8ca5192a2b926b9caf315d619bc2c98d479bae171a64ac907136e2bac4988df6936f007c00c85930ee620c46a384e48d93241c00f801b0d922b244a0893515ba2bcc57b8ad10cde171c50f895d14821b5c34886951b5d1b2e55e83571ae62b02364cab3155e005c1a9835d15822af46c18d03042e084c64a85e50bc615f40c980788b972b5407d80bb0b961b2c30b861b15ba2b4456686c907ce26dc5648ad915ed26de6cc8a1f12ba26dc6ff4d99803e006c7034ad987ce3802364c6c915ed26de69486d3941226dc00f801d00321da46d4823909ca2af42c98d988d93185c56e8ad10c362b346cf8ac9003e006c00c86c91c12381436985c7143e257450484e50ed234a2364c61715ba2b4430d8acd1b3e2b2400f801b0032382470285c7143a287c4b3895d1542282447f86910d921a5426e8ad9092a16c42f44e09803e006c00c81071326257450f8e078b8e381632f866f0cc22bcc56c88cd1b4d367e6cf891b15ed1b2e2e586cb1b962b22365caf701f62b542e586cb07ea36345604d61915e2b82365cad1118a23044578ae106d60dfc3c68ac1157a2b9410486cb1ac1367e00f801b003206940838993132a25744af8a1f13da171c215865f0cde19841dc8af31b3e2b62701c465098d172e6a28af70b960f9c05d8e0187ea37fe6c18ac09bfb210447d45cb8b9635166a28ac88b97241c56a80fb0176007c00d80190b96185c30d8add15a22b340d28107132626544cb895d12be258450f8a43141a171c337866115e62b6449885b115d6164c36d84dd0d2212542f445cb8b962bda6fdcacd0b2613922e5cad501f602ec56889070b9637e656e89331bef22b45794df586d6231a2e5c01f003600640d281071322264c4b3895d1542287c2e3866115b216c42f1869111fd03f66ca899081f703ec2e580fc9b8b05141db4dc1902601826d3c3db11e535de6bb8a8e81fb03f46d34d77847235c64b289be81fb17ac07e8ac91b8a372a07ecd71158203f46bb49b9951226e26bbc5eb1b1903f66b88ac115aa03f407d80bb1bbe35da6d7cdf50bc535de6bb8af69b57064c16284149aef0bfc681836b0bd6231c3b481fd120e2abc00e8019002e37dc55e8239136a26e44b3895f154227b447f842b0d220ee42f18323039e32526b8cad51ae235dc57b85eb118236ac48c8aeb0f5636ba6d5c0fd017637046d58dae9b8317ac6e08daf959a18245684d7195aa03f407d80bb1aee2bdc48385eb003a00646fb8abd1b5e2b7449e8aeb05ba10bc4f489ed12ce257c55089b91ae208f43c38acc9bef17ac6a18da30f4e2b34570860f15ba24cc4558af29beb16c456c4df387b60c8a6f8c813112937be40888f09bdb205c6e44d1d869e007c00c835d157a340c10d88c315ca1da43d88acd1a1b34342508d1d14b537ae4618d7b0ed21ec43d68ae5159a) (ReplayFast.packedGroup 6 0x3b9674583329a0b0224043837b1a093b8e00780130b753b861998cdb066125fe4bf80649dbf1e2c39c4953800208144a94c999542326445b4edd8f1222da28ace6d0a293b6e4538b5a9db3376c36b4ed7902222426eac1a51ba92a1e0d2892d0dae2a1c45b4a479492291a76ac011028a396a769caff156e1f4c3e488a319823b464508529196a0eac32e4ecf834a39d436b8ecd92ba28fa765c83111f53b264378ec795423b165518a709d87215c3eb4ec186020ec275fc087010a037c75ec37502413aee41587469d3b24a42c9860d0da93a361dc87e311e13a1e05d85e49aab374c45149679d1a2d344b38d5516c939fe30f8d369cf3022c044889311ce223a725c08b011224c43c988929aab022c04488a916d224c44578b5b0f3e35524b3c053009e3a7434486410c7e3a1c2d88b5716e23a345a686910cbe392c59f8967169239e45b88b4d0d22186c75b8e7f16bd257e52b895f154e23ea73fc831122e23ec553895f14ae39fc04580850a0e231c24a83731d731d1c3ba8b3a92cf245c7548a3f12ce2a8445788fb16b620b45b0806900a2201c38687df11460c1c18482749c972dc45a686911c953abe3c688569c9739e47578b5f122e02240438eb716923aa451f89671542217c47f8b4507ce0fe449a8e4a9d6f022c0428eb389761e6430d85069d5f245c41888fb15422a9c4b3895f147e295c7548b491d6622a45b48eaf1d6b186c4634eb3922e20c447d8aa112ce28fc73c838106f62cdc5a286051d63069436b4eaf8ed21ec4756cb3b1d5708243a44ea98c023a8e2c986d49d3b2dc45a686910dbe1b8c74c8b69118a230474e8ea316bd3a9e48c83f51b6e217a752caa7139f2a244e74ea3869e363469b8dcb06fe2cfc59b8b4516760fd44578b5b0f4a1e7c5a48b65007a20c47418ce512093a865538e9f9512295a74ec8c11d371e3473e4e9991522d3274bc3f912093a5606f836f02413a4e418882d16be2d84748c7130fad3a3e0278ab701be039405c4e8d9d0e014c027868f0d5e1a32745ca2d1d1329244e94dd3801e004438e4a879ba62a1a743cb4d00d6019c36186c50cf63a164568b6c9d071da43c6879f16be2d941048e8185ba08ea73fc7a51cfb22bc5ad4e7b86e22d1273cc8a916d139de39c8b5a9ceb031c2e74e738a0e2d22738c2dd10e139be0ea88a29cdb20b447d4e6b8b72051a4b0c91b12c139a61d081469ccf0dcc1a44e65877223d2731c37f1185398611087629cbf014c02786889cbb233433d88f29cb714b432e4e5987de359a4f9caad085625964b289f29caf128472ac83b0e8d394e34d88fa9ca3069401e835d020d393e2c9886e9c9b24bc2c988789c9711541e58b429c9320ec3a44e4786ca1162722c363116d11f623e849909c1390e0638e4187d20cca71fc8cd0d8938f61818305002938ee4578b4c9c731e4c49888c29397272c55189909c6f2bec559807b015602b46584e358c362d242418b4c9c6723343294cbb99760192718c0c7066938be6fc8b569c5b02ac0814cab954632aa715c83b14110fce0ce83f3085d38a61bf825492df25bc02649518d221a543298b52929f25444a74e278a062d226bfc8d10b6235fa712c25b04be18dc31a8129025a14442868cb0997b226406f8cbc9c4724641f789009c43119c2a384909c3f073c19f83269be3168c6f84e1d813e03a26a9c3df1aa5386e2a8854d0e713866425821f0ec1385670a8e178d06206c4774e159afa23bc47886851aa5384e671852a9a5b130c6964e11826e1952707c553091938362d984c11c161d7c2f4884b1092039c03c4e0b802613043af876310960892704cc4b0c2e30b2703ce07180a185c6004e078c3618846154e058aa612426e6cdcd1c0a2e643bf8c069c0b1e1c3be8ba29c03212c4494dff810e022c5a88b570c2e1c1a6fdcc2d0ed630ba6e6cdcd18b9378e6eb881b103a378a6fccb65122e2dc26fbc769004a009c567877b0f022b9c5718deb8e161cf26f3cdd71032205c6f1ccc500c2377e1ef88f29baf23bc47883dd198937366068781175137266e48c090f022e926e4c76d0ede2e626d7c8cd18fe1a546224cc58d0233126d4c91718fd36861ed83249b3f12e43af4d9982ca155c6e44d97857a222a6c5c2130691361645083469ae729e45064d2d90921d7a68ec7e30e712b760fe876695b31a4c36b4acd87d207f41984ac987f23692508c29f00c128261fa88fc8da70e0446144dd8e261d7a197caef0da613741a780f9157202ec00f8019118623143b485eb0c4e189430f8ad1159a2b7456a88af15c21e7c3c68aeb15ca164c25084e5140e259c529874b03fa0cbc69649b783fa0d2226ec6d315de137448380bb15a222b44578af315c224c449989350f4a1e345758af715ba2b245668ae515b218044db44dd920e0d3c07c8ab90176007c00c88c70bd6189c312861f15a22b3456e8ad5115a22bc5798ae1126224d45758af71592164c56c89b70d3636945728aa10e16259c5038a3f14e2139426e86db0f0e12542118abd0ebe07dc41489bf0e751b4e3698aee937f1f8c43a49618d36217e1fa88fe8da703e455c801f00320e0442f8961141234dc31386250da62b445668add159222bc57088c30f4e1e7c3c68abd15d62b9468e8593094226fc26e89651421358634d8da51abb34442e64d45951228a269bc3811189))) (q (q (ReplayFast.packedGroup 6 0x2d942f68b5f16c220ac5b88df90d3623ec5508aa3147e32cc36b8b490c4e2cdc0d28f41168936fe72d8a0d941a2d32697c8ab16b61e7c6944cc785ba21e264ac7a50a12141c24384ca94a3022c0428aa715422a245518a29147e173475184951c4d07760ee8f1493ab2adc57f8e3c83bb34bc52889d5009e014c64a868f0e2637fc468896700d2014455b8aff00a6201c39c873b091a077400985b7196a3b4c13a4c959a5e29444ea87131bfe23440278ab715fe014c34788070e721cec0f88487198e3c620eec71311a21d8464a81dc9a5f37fc33d8e5a99832a245104cb396ca2dc46fc869b1d51275652889d494b30c1c45149d5969a2d844ea8a591d0932560e78cc694b31d446ff808b010a197c33d8b57169a23042f6890712622dc45b2882d0d3623ec5538aa115122a8c5148a3f0b9a3a8c24a8e7293ab27543858f1494a33a6c5a64a0f951229424eace5b169a2754506ceed1cf927563a88dff169a3a6c33d8b570bd62d84034806b16ca27544838b7110aa1a6c416875f11f6282e24a8d5c93ab1d446ff8b4d1d3619ec46685c9009e2adc57f88c3115e2d6c1c0862b13aa1cf439d848711da3c6445085b901720ca24eac31303e2331c45147519bfe396c5a88e9916d21d4430f88cd0b62282c4518aff12ce27542f4806705fe3872505cb5112ce3a645b48dff13aa1d4472d8b4d141a282c3878e7c941b2d343868e7c941716c446685e90c3e2d340338aff00d6014c79980e91e6a39f24eacb511d322da43a8861b169a2bfc03589d508e2131c3858e7c93ab396c6ff88cd16a216c44b388a313aa19741808f2893ab259c6ff8b510b62396c4668e9916d2228c5068b3f092a1d4430d8b490c3e2cdc2f5867b16ae0224043806900ce014455b8aff00d6014c32f846d0a5a131c660848d1cf22d0c5b2859313aa077447688e7100e2d6c6fc84191c6a1df422a84db168a375450549d58c362d245b2859315fe01ac23684c700a614b424a85eb10521d543e38b711bf21ce45ad8ca31c6a1df45508c9509b51d4674c8b690ea236345a889671bfe16c42f1875101ca396c46685e1141a228c74788eb13aa0cf4192499595122652506cf23141a34ba4eac067009e2adc57f806b00a6227c7968cb3075e051a3a8cb7112ce37fc5a88e9916d2396c33d8b571e7e16c42f084950bc62334043808500ce014455b8aff00a62cfc7a08b4507ea283c473893116ca2754463876914b2228c3a88f311e5e2d7c641cf371551296604f8e1d02460c041818c83002a2836236865c93ab2d945b88b3f01760d3c45d833313aa27d45568a0d1b7e2d7a506c9d513ea2ab47988495169a2adc0298eb709822d2424686010b2628343be8e76941b27444ea8a7913ea283455684db1e62120c73b4a0f967e259c6ff8b510b623a645b48e5b169a178c2f084951e822d141fa80bb0cf62d5c46288c1069e1da452c8e791d6e1e345b28b4916b6164c300848309b60ccc7448a0e94b31da41a78b3f092a02ec0338aff16be3d0c07483891676082419989d114f229643a68e4b1de93d0e5af8769092a02ec57f806b0022131c3d58b65066633646f44f41926a341279fc5b10bc2178c0338aff00d6241c46288c116e237e448d8dd10f562d142638371070e00440744cb39966228a79ec7d50cb93cee4568b4c9cb73a145a64cb3996611c472d4f399512282a796c06900a22adc57f8f2c9df727d44ea41dd91461f5c3ec852903ba3bea73ccdff119a16c44b3806900a22adc57f806b00a6130473c88a319823ca432e852d1002210c3ec81dd04e939e63a8875b1cf13cde66b87469e6b2adc57f80151a5e3372799c011013a396a798c8fd1e5f20c44168b5f0e262d82796c1df196609da795c1f704953ca6033804f1e4f028c0a34f2590622dc2697cab715fe34ba791c067009e0c1c18581469e431c2c78e4f1f8022130407485e89e3b0bfc4514f1b807a2cea78ccab715fe38f44514f17813a0ec26ffcdff1e2b38ec5ad4f138b9a1d1c788ccd714553c3e78389ee9e1b38943e04e4b8116022441488911c9620045af883b16c13c2e3b58de91d4223fa751c5f51d453a4e4148e929bff37fc02780530d193c161808f018e1a234c4514efd8f1a1d8277ac83116c937fe6ff8ef29daf07dc39d4ead9d9239b273dc08b01123b5a6ffcef51bfe2d4c4b3808b010e3bb45b28f0116c23bf43b487a50f1a1e9c5a48b5f167620ac7828b570b263c2c4628b650f4a2d242c987a716761e345af876916e237e434a88fb154e2aa45448a7914ae29dc7568877167e0b7473d4f0b920e24d45b88b450d2a23ec16e8f09955221dc783ca7914ed3c1649987069dfb37fc02780531df93c0e3b989829d5b1da43d38eac9e0301a4028806b00a6232c403870d0fb21f5c295801308e609d477fc30111453bd66ff8069009e01ac0298ef51d322da442b878d1dfb230449986889df7330413a4ef99d9a173277bc30511453bd66ff89670116021c02780530d1224dc3834eed9022022c04489311cbf1e7c44a4dff92ce397c36386f31dda37fc779ce9916d13bc638581f70f221cf2777c3ef11f93bb65a68e7d1d322da4029804f1cbe1a343108b490c4a2cdc37985eb16a634145a28b710d463b9c59f836b11861e7c3c68b6516be2464775c83109423ba66ae88fa9dcf031c1a98e7507ea) (ReplayFast.packedGroup 6 0x16e476a4de79272379a744c9231d113e0e3868fb09da3234476846cb90221b2a70fc3091c3d38ae48a8e2a9e7f233c4794e7787123e4270cc3091e7d366e1c48f8286df0dbc73b4d9186023642257c7171c310b864678d9a81a700b406941e781020b820d3c07f034d06ae03f81aa835301fc0d4401d803a079a068c02d01a108460178210895700c425544ad806212ba242c0310959007e00f84848b2b020c2ca4cef8e2e33ba020c019008100fe00c803e8b2f020c2cb40438032010a057c01b015d338644d8ce09d6b1e9475a4f93926a3e4a7eac37b0b953d5e1bb8f569c7b022c71e4ebf8c3e3afa701c0391c05383e0138e0e9c0b009c7024da9925236a270ec0351c3916b604585ac899700e426544c580721312264c0390991131e01c84c6891f009c247404b8066012a2d7c08b0b5d169e04585a68b57022c2d545a9811616a205cc02301710bde04482f685eb022417a42fb81120bea17ec08905f906f604381bc8387021c0e140478066011a0e2c087038901260198048837f021c0df4ced807233b2074c03501d103ae01a80ea81df00d407740ed806a03b2115c0370455089601b822481e300d4078448d804e123217cc08905f1070604381c0845300dc114422d806e08b2113c037044d32d64688cb48923009c2484493804e124a0fdc02503f53d960438f649443151c5104e21804e38827e9c7a7118d3f460f481f304ed3f3e38688090e753dde29386529eb7306c4538c2293930ddc7ad89c91eee35ea7accec711f927261bb89c905e63ddc5a68ad31eb230947e6c8cf0796366422c4f75836a1162550c88d0aea22524e4cf77184e2d345698c211392244448589171846309460c83851ee927261bb8c1d18423d6c7bb838513923e345ff49c99eee0e147628c1b13922d345698aa118323d646128f75919e0f2c7c988c511e63be437a829d08b12a867ba876b184e20c42c9886f14e22a8c5508fcc9eeb1f8c7ba8f93919e3e4a7e6cc271f970f9c47e4fc98a4e1c4c42687d69f8f39d45be4fc58bd230527e1c4650ec53f066ed86da94cb29e45324fbf83fa12543b14fbd870a3b127ddcd391cd93ee63e7865a9eef0ddc7bb4a61953229827dbc15908a53ed63088b7c9f67122c3a04fb190121f5c2a387389f5f06341d84d9991e236644794fad900620140304fab84d60eba4bdc97b00c93ea614b82769f4f154c39f4fa58a8e1cfa7d1c8a518490ace27184e508ba1212158c2b305620cc27d0c3ff1f3f1a8447f49c986ee27247ad4a3d83a20eba4bbc04d147a25da7cec6a30b993e6e45083b09f33199460b4f5991563d627cbc90b0b263b247294f9580763d76166825494ef29dc53c8a4493930e144e48ec518362b4c5a68f4d119e0f2c47888f308a2114c14e855702ca01824e4c3851eed25567ae86da85bf0b7c0268955139127ee54089fa9f270f2c4784f918f623e3e31388c89f1b1ec44614f8b8fca307a7bbcf771eb13e262c284950a0d3e1e0ec81d7075d3e1676388709f07011431381209f03031c5be4f7f9a2239d27bec83118393dee007830f013a3c5c1d688d304ed3de631388c69eef229c4558c23126a30927bac7f11849083610687489ee739b460f49e59132178a200c833106a01944f284009ee3152c4124f6f907623ea7b6c273075d3dae25985e49e2f0c3c78b4f69896617827b3c5b111453d960c08159037d06ce0d9814303293d6e7ad8c229ec71eb44614ec58f4e230a514ca891452173a529cec514a53d863d88eb49ebf1ec44634f5d8b0a141a7adc8a71eb3306c7abc1f70b953d5624587389ea70edc1d7815d197d3d461e2844e9b8301944bd8968904320546e0481f903e017c4104d55814a35527a7c8d10fb13d364558c249e97086c1a24a579512295c3a44f498efe39c27a3c3f9072d3d1665188fd1e870fbc5d94f3f84420d32772c05d00b6208a6d9c6530546057467180608827031c7728f348823104c0398410944b0d4c0d28e75085636cc5124f379d92328a730c7171cc13cd606385fd0ba13cc664188fc9e5f1d34796ca5715122a9c47e4f29820604040d28ba1007a3012791c4c50ae215fc4474f1987620eb446982c304ed3be6341868500c13bd634c86db0abe1732769c447086e0d126c2c37501be361409084f31da536160b081c1030e06146c285e29da717942f388a1068e36ac1a44e9b83261052744c59310561dcc3f3886e9cf30c9c1918167017139de20580db068d39ce5ee83bf17e933d667a8e4b804e1cf271ec5510b4d38d61a88e2787d20cc26ecc7ad1cc5375601b8dd89a0b186c6de4cb38f3e1d0264ac6570cb211cc296497b952225ea510c4670a591b2e57186ca83bb2d3473e8a211b7e1d446ff8e5b169a19ec5ab85ed03ba2d7c2e4808b010a2bfc035865f192a2d242508b7119661a6c77c4a5199b20cc2510c65f0ea2077472d8dff0cf62d5c5a68dbf1baa2d942f688cd00d22adc035805316e237e442b869b1a0a239c45c8e27154e2a845288a89154611e464b848d144228a451f85c70c4e173c36b80f5166d389e0ee8b5f1b7e2d944188dff1cb619ec5ab8e530ea134160ee8b5f1b7e2d945b888311bfe396c33d8b570ea21a6c035806910ae37e432f8b4d1baa233445788fb16b62a94403870d1a0a2a6447887d9168a27641dc83d104ae2d0c1f783949bab)) (q (ReplayFast.packedGroup 6 0x429e386873aa14b1c2c6ba84c119e9428e6db88fca143075c13a509f939a2a9419988ff1acb02ec6b2509d9bbe32a46eb509b8c4e422a4c7cbfd07d22f2a158c2210986420a069c3330562263c069509988f21cfa2b1c5630da9375e4668dd6a12f2cfc59b8ebf16a142562418722a127186c80c509190622fca847cae3100e2044574882d15d9423662e882d18b5422e3d288c09bbf23343408ddea0db0e1c83650898c4e4062843c61b0a11421638d82691e9d420e0068009006d4206386880b0e7d41fe01e84e4a0fb1c2c3c5873aa0f71fcc2c8886ea0f3031c5c74a3b809a28ec33b4db3919a23cc4778db30cad41de65488f0a0eb15e4510507384123a9a838c78f1bd541be421875e9337266c556506d8c3e2312835c78d0f3e31344188c50a0d319c43368cb8a0cf19b4828506597e21e345f950638cc23892830c5930c1e1b5282fc04d14d9417622e84aca0b7164c416886e89a32d745908cba899f134426786d4a0b307fc4bd505781be178a82ac2070406334a829c66320a3163436a504f83221b02826ce1b0b4d412e16e8428a093037c1a3504785ba2c32822c2091c91410e6378593181541063c6879f2052164c633503f948e1b5281ec9db146a40ee7128394a07320c46ee8ea8a06f05ac3445035a06a30642f78c04a06b17b42fa8bfea067344447d503192ca2ab2817c4a11e2540b63cf873aa0570fe466450298f1a1e946045027870e2322812c3f90665408e2bf84c4a04339d45e2501f90221ce280ec2d310ed0a3e1fe83fb197507960f283bb05ae096c147501b86ea2312658c12d196140663cc88c0a02f020c03f86da9e1b312c616869318792d4e5a9800d0012002c4fa49a385ba2c2a3f7c9a314be3c32147c7ef051d405646588ef11e60f7c654498f931e25fa809c1a7202325644d4500f80621594242800180022812805d00b201a30ec3518c2aa01b1a5434d8c28a017315c61c8693189136be6d78c5284cb09943ee50098ae615f428350079fda11c42f2500587d2400e1df84289ea709cc7a950018b22162c65d4fff914a29ba7fec0c70ba53fee16182c703c13fe610f87669fef3eb43eb4ff580ee15e47f9c7e1161e09d27f8c7950ebd3fbe2be857908ed3fb601c80350bc93fae5c58b871d122dea7f4c19101dd3f9e2b985ac9fcb15f42654fe380ea15f407485e49a5f3d0c6974fe187de0fe45d94f4391fe3f647a14fdf9fb22f147368bc29fbb20ac3df4fdb831a051a697cbcd10be2ec23f6cd2f18de1fb462e4e4b804a392a7ecc3f911fd3f5e2c9803d09c53f362c088571f6301cc3614f91804a008c1934f1f8e361afe18188a28d7b1afc03a86bc9dab01c403686c29c2b21fc44187d69c1b06440754e0b9c163834306861317053836602861116f5382e6298b8d0c1e303a6f4c7150ebd379e18188a303aa0c8a6c8c32506560c0c0fd4049810a012269ecd3d17260d4c5b94d3d86ba0d445ba4d2f8fce1fc462d4b359702031c5dd4b3181ca0d1a596c2f7053a0a443ec4b2980ba051a592c02500460caa591c039006e1d9a58fc327064a0a7c0fd4b1b8f32231a58cc3e906a210a258bc52908ed2c4e3d288c6961f1f5c14b87e0961b06941ae843096170fa41a88209066236d42144b0792723f32582c7151c192c0649d8e1495ff1c547054afd8ee234f257ac93f1a5d2b6e2d98f1e955f235476a4aa3919a379a54cc90d1ca52a4e3b58de8802b2bb400a4a9195ae2a4a544cad315212a065658a8894ff2b0c5404a7d95ea29fa53ccadf14f929be5788a7894932be45374a3795d22922519cacf146d28c655d8a32945b2b9c5184a1395c628b24fecabf142527de56389fc93eb2b6c4fb49e7919e3642170c40305c1277e55b89f480f32ad44f34033804200ca014cab10051012e00b89de8093008402540478042011a021c021009100ae03e802a807f01f401f404180fa010a015c02b008100fe015803e808700ac021400d801a01e2005c00b00f100260048078802b2ca400a4a93962e0052548cb1300292a26586801495032c1c00a4a7f9662005253ecb1b002929e6596801494df2cd400a4a49964a005251bcb0f002928ce580801494632c8c00a4a2d963e0052509cb05002927f6585801493ef2c6400a49f595fe00524f3cafd002901be037801480db01b400a40398072005201bc037002900ce0198014805300a400a49df955e0052038c071002900d601a8014809b279c026400193ce00024e0c9e713810196537806492b329bc4ac49d994de27f24abca8112ad26c654089b0931f2a044c7496d950225b24e2ca93142526be54989ae93172a4c4c549b3952226ca4baca8912e9118e54c8462839b2a640e640939532024a4e1ca99146526ae54c89d893472a8c51842b593ea0ad20bfc9f502fd266e4fa89de930f27d44cd4985949228da4c0ca4914590a3e53c828e916329f4458497994fe22c2231c9f708c50ad64e282b4851f270c14741cd935607320bfc9a302fd024e4c2809292eb261c049406593020192026c979009925ce4b9804c92b325d4026400192b200024abc957000133ce38d88d319e5100641884009ea7234c7a94e8386a23a0a706c00d1c19382e0068e0a99b700b466d4cd5805e3352646cc8d18a536660438d989e4700e47914d5581463552799c5b91e653c7e0068f1e9dab) (ReplayFast.packedGroup 6 0x3f8e0038003000a0e045188ad31fc62b7c302837b159606948c288bb0ed20bfc5618301158e0fa41bf89fd069e24bc16e9197085e2b9c4f68d1f0f323ce45718acf0b26120c83f4fe3a30a22ec003800500060e045698fe3002a465c57391999a3e45b28cbc37b1596001c002800306fe27f416e91850ed20bfc5618301158e0fa41c08a31069e082419889d11b02335c11d803d14661e945718de515f13f8e17f80591142001c68287931fc546168c28ad2a32b00f424189ed1e721392010c057004200948c9c25104aa0ae417c519187ea2be28c7c3891189463648c8af8a313082411a4fe39fc6178c2f08e1d00ea131a7f1c8a1000e000c7f186b7098e38742f24059800e00140018059230f2aec53e51838e0a22e43805179915629f2847c2dd16312aee4568ad280b32aec56b8007000a000c4998059211e23143128a3122f2461a8bdc4a11d7545e646285eb113623cc1dc88a1000e001400180c707b62b2c1a98301158e0fa457c917306661a8c34889cd13ea26ac32b81251e8d423e44d8abb1266016418888f295d317cc773405995762b4c56b8003000e001433d89f522da2b4c44f8027000e001402c8003004a42f439e87a50f1a1e7c4038769159e28b400a8ae90bde12844158f130d462be255dc89f004e001c0028003004a2aec8bd8a7d2306423c46288e723122b4a847cad715f2000c002800722f629f456f8ad30bd645e444f908f2309462e6c78ecd1d51460e56b8af900060014003917b14fa2aec44f8027004a2b4c8c188e723131cfc8b6518395a6227c8c18e4b917e392a8c3c2ff14fd461644f8e4b9c9645b28c1cadf15a617b48bc889f1182423e8b6800700b2009438f90bd0f4a423c56751818ec21d9c8bfc799098945f63c6873ca2f72aec02a805911b21a3a8bcc69b15f12aee003800500062b4c55d9177915a29f23f8c7f100292aee44d8abb126a369a55dc2ff15f22b5c56f8ad30bda2b0c34d8acb1dce2aec48d805500460084003800500060c041c08d2f154e2aac6a28a470b9e02ec08d819722ee1b5c33089f4a2ef226c45081c1030245bc32b508f8ed2001c002800315c6423c3c6902f145945d64268ff2a2e7031c19989d3130239d28b8d113085545be0c381c0a2db22bc571516b92361a6c697516987c223cc47b889b05420c8a8b3c92f1d454596405880900c1458e1dc8328a2c31744788874aa2bf12843bd803d0e96329665284e2883b082406384a10ef600f479a8a2b145e36044c38efb0476041420e8336a2bb1eac2845107894217f401e8f35220e138a8adc46f0ae2132a8acc3e107c6018267cc8f111de0f841f18cf8942323c4477873b02d628428abc5a50a0d455623284caa2a70ec414a83b6a2a30efc4d14261855e072c130514f9d820ed41608fa8a29b0b743c288769c4724647118ec71e91452e0c381bca2930dac6818345012a103c075514783ee202c4048323064e059c030514596ae002c0048a78a0df1c4c837514386d60d128a0c3790b9544fe0c480e8a27b1c5438b8a3682fb05f464d449989321742860c93f218144ee39987350ab13fce44d889f1fe544e6005800d006939ee035806910b239ea774c837093a3ba289bc9411a4544d634288f2a26723ec736883118c9422e4a0862121150f7680a868507b944c6041808110ed0fee1fd883911f935f640d8d7c87bf0f7c3868807004a009c39f512fa25e021c04589670e113a560dd86191d290f7680a907707ba3be2897c08701161c1a896cad716a244ac6145077919641da895c8cd1bc544a62ca804d14350f7e4658d1b07be2c0286ec70b21b9449e3c988c6a24b0d74866505d8c1e4172870c30921c127ee00f89fb12e5448e1ae81a5085d44861fc8afca23f16c430e9056a23b1fd4438511b84061d2288cc3ef2191445e25084daa22b25b44b9511392ca292a888d10709b53e9e3868fa7222142660f19098a2231c3439f873b10fe1e8464b848ca21f12642e650db9196436a032c065035144363138b12a2171fe414750bd8e761cfc3d2848c9bfb42f460b4c839082127c6418dfca2130b643fc8870a003020c800510792ba281a881c03d220544163cc8de09637189c58d4ebd81be187c75e5103a0fe138c23d84aca20323343eb88e70ca5328630d8ca0a1ff0fbc47f50fd833632ea87dcfdb0cb543e60248122a1c7438c32950f78ffe1ce287ac5b921e70c2c45150e98cce43a2808c6d70daa05cc0d38591202143c62fa90ef8b263a8c0aa86daa1db163c3f4886ea1d71c6c45150e9825218da29bc6370a6e18ea873c78720fd43960c680a6a1c7063432d49a9834e019603289a88a771b6c29d86d6a1c308741a244dd9862137461750df935627aa82ec03d09c6417427250dd8f1e378286dc80711e943668348c9aa1af201c39f50d58b62415a869c3fd07f6326a868c587093a138a867c1870d8543361f790cb877e43260d2842a9f3319bc7cc50c782ca048a862c00b13f9430e0058a6ea0a3291c36b46738ce64142047c08f0b9d43063cf8d2aa17f269c64d81a701f3161c36d401b8036006407c8102a17b2edc5be90b9182942ee04885cea17316c430f9056a16f23143d2862aa16b1aac6ae8dfca16741b45dc45638d3e158a858c0ad020d42be46688f311e2207466250ad8f2a3782855c69b0b9d42a6628882d189d)))) (q (q (q (ReplayFast.packedGroup 6 0x91c54488c300ad35e60018d27160e0f6c03788f322d2226c17b8323048e35e40fb916d14dd349e00183db00da00dc01a806f23a23cac479889b1a4e46e2795c003006e00d479591d705fe0d228ebc00307b63cac22c89df23ae41dc8e88b0700da01bc8dc88f11afa155c41182a1065602e408a8dcb230d475e8e883db23aa3cac22c51d587b610ec0b2816111e6474e44d8324a3a30f6c7958450a38722bc50951b9919e10628d7c165037d2c1e5838f2b86f6461a6ccc15f02912c1e00189df12720f6c0368037006a01bc58382f305e2366447b88f1119e226c7958a89064a114c0b480b9022a372c02b4d99800637b440881fb1b220c8c0b4889b11e52c1e001893907b62c1c22884591e5636646f6889b02c20c92795c8f111360d2420c456186ee3caa0bec56102f946ae4148831164628b28d2c32506520dfc0fd51998d3617b47735191900e46365099173915e2a228b6c8a71425435e21e89e687bb000c1ee4fa18d361b527c8c1bd0e090f7649d83dc9c970db41a54101818e04026fbc7ab15f318844604af18c424062573c7ad119101564698713109e015256fc18901d52b5e3518e6c95a71a4c2e64acf898e17a2335cc9b0cd632e2352c0c50d4905fe09583ed02fd1a9635285ce95872b0c1134acb8572115a563c2750fb12b0e16391c29577102c0754ab7817626da55ac1fd04a12ac635185ce93eb067465d497d81760f9c1a346cb8d4623fa2b6c6930b9d15a649a88c28933194c213c5810fad05ee15d82f8804b037c30c86c880473c442e84021858a089a001ce4b15e2000c0108023004a0dac1934027952e27aa00bc70d21ad001e74585d0800b21ac272400395a6001c002800300ae46945658ac32322001c002800302f600540108023004a0c9c1c08a3106fe27f419483b9004e17ac57391a51596005c54886170c362b4c56f8acf1bee0694497803d0b2610ac4f689f1132a3ce4523810723a2139200bd1a51596001c00280030042008c012832706fe27f40bd801505ba0e0451883290772009c2f58ae715862ad45588017018e0ccc4e889d3139e36044cc898113da109c0d2819915be18848d79173159e37dc01e84991e6a08ec0818569040208140558cd282f7001c00180050042008c0128327070228c401388bd065217ac57391a515962b0c55b8af907ea2aec53e83d102f62b5c8d5917315be1a8c8d789f50cf6233447788af0d9505ee0108023004a0ca40018005000e2aec53e83d1158e2b0c8d28acb07ea0c9c1c08a3106fe27f41dc80270bd62b9c55a8ab10c2e186c5698adf159e246c0d2803d223227b44f589e9132a273c4d58d39020a041c198817b072e15b447f80bf015a08144be4aed954e031c4e7833695c70f441944027a34a2b2c561919115ce009c0038003000a46945658ae3231a0052571caed15e246bc5738027120e2b8c8b64d018be639d2576cae7004e46948dc4ae780420d3c7c84027a34a2b2c0108023000e0014001802515ce273c4f68e4b15e20c9c194837f077227f421482dd004e2bb2571c79f1181009e0038003000a0084011802506522adc0138ad3115a22bc53e8ae30d9632ca573c007000a000c7d08d0115860cc40fe83330176469456580210046001c0028003004a0c9c1bf838113fa28c410480c715ce2a4467e8acf1bee2b4c8e99177126646628e9c03d0c1227c452389ed1e722654003800500062b7c0d28107115a29f486480150b2641fc8e8c5c10db943264988dd09a032b0c19891a5159600840118007000a000c0128e4b15e23404193832915be0e041dc90c9146134068d28acb158600840118007000a000c012832706520dfc1dc89fd0852082416e8ae71a022bb28b1d1630855473e5538960a39b081465d51cb894208244188f2ea3930b748e3c59310ed47161438428a22b445401f51c3857e1f628e0c2c9082d46fe13b83b48d571aac24e85cca37b20b447e51bb8f36231a8dccacb122a2be28dbccad147d46d649f87ab11910ffe112876682f70ffc199817b11fd46ce1ff80c3066546c634a88ff0c6e0f9c09283b0a34f25644f051a58006001400391a5234e29f28d5cac707f21a6c8d551af800e00140018a88a34b001c0028003234a3ffa219c32708660ca28d6cefb066946ae2fc9172a35332b419a51a58042008c01291a4a34f0084011802507b60ca28d2c37b064d468e1e283ae9f3f0af417b43fd87fa3e7a8d0c6931d45054e2178153085139963f18e64a33f20a44814ee98d563ba28cec69322cd465e10b84090695461e537910391522a22010c007000a000c0108fa194de392e4548ad2964b2a9c47f4057915229ba02ac2710fb100861808e4b164a00847d0805700aa24c449f83e49f4300847258ad3232e230a010c003000a001c7258b2500422a041ed9186957f185c02cc9411b9500867258b250602016402b805508360f940108adf01a7185c6a540219c96106c00380050006005456980d3157e00843d3916c81a70bfc5618e4b164a0c0457c8ac712320fa41dc805915a6172455a8ab106a20b742148b0b13da27ac4f48ae7139e3ce44d58d3906620ccc1cb8ca30ada3e841fd81fd01760244069897f19fa18145018acf1bee164c8814fe392c627c2725cfe315a6227c725519b8ebe46163b1884b04493f8e56991851fc62bb48cbc79f22d9) (ReplayFast.packedGroup 6 0x340c20b52478b6e228a356c0c50d5a173a906c36d1e9544be2dc814511aa195a698c03d06ba34c2188c3111d09347623c8d1c9cfb22842da8d7886230c444998ef29c7f14a4329431186223bca649c791192537fe23488a2862344bc5a686170c4a2cdc3108e3f0116021c6ff87050d22019c03586c51cba39f44668b7116922d444a8806900d63bb44038b6510aa2d84416920d24822d7c6ba84c5118616dc18888a2a41b1da43c6920d16bd38fe04580871bfe1c14897806700d63a645b486171c7e23ba922c3f5199537fe33d8dfea4870c9c04a8e78a0c719845a94edb88e2131a73dcb710d362d5a430c7e310c223d41dc842884870d34121834692a325447794dbf828a0ed257ac6350f7623ea506c5fb205d25466df8e3b16b61c2c5af870d16c225445a487a501160214387806b15ea186c26585030e56418c5b2882b0e5e07745a6862116ae189c59b8a0d112e02244568b6d11de23d45b888bd126a0ee447d8255168a2ab459d8965208d36fe57a8951169218845ab861b16a2014c0358e3b16b61c34387852d03ba227444b806900ce1a443498e7a92a32dc46df8b651db62d5c2c98e3b16b61c2c5af870d16c220ac3b9805300d61c3c2968af50bd60774506889715f601ec559895111f6320c5538aa915563a7c7838a4722f6392474490ed10de21dc36a86db16a22db43f187eb0552055430f88ef126a32e459b8b450332326a76dce3b16b61c2c5af870d16c236fc5b2882b0ee6014c035870f0a5a2bd42f581dd113a225c03480670c2e2d4492184a11e261ba43298edb16e1418e045808900d201ac83152438bd6077404580870c2e1c145a88691205d2bd657a8b4ca0c721644474f1590be3ae60d28ed895eb2bd473e4e4f88d6124257acaf503ba283444e889715f601ec0348067156601ac029870d0e1e2d8429688ad16da3bb449a893316ca2d145ab8b7112a239b45538aa515523a7c4d589c31e0e393c3f188f507720f445a183ef072e0e54092865b20c62d4a727c70b16be1c345b0882b141a3ae45a487731c9d3ae63858b5f0e1a2d84415808b010a1e942838da3092a3ae24a8c89d112e254273dc65316a538be0a2865a95eb077444b88c11e2a1c944778e5a941b225c4838af516da39ec5b481dd11de28344009243225e38ba921ca0d0e1a2d6c4838af516da225c73d8b6903ba23bc4008b650e262d7c3b58b6503ba241c045808716e237e44188b570c2e1884312870516a22d2459b8691241928364838af516da225c73d8b6903ba23bc045808700a2014c5b08a0d16ca208c385872516be23044158df916ae185c31086250e0a2d445a48b370d2249063b9920c941b2bd45b68e7b141a2da276dc6a316a539ee57a8b6d120e2dc44888b651db61c2c3868e7a95eb2dc4484890b121e2da45b28af5168948fe7c38224a47b0c7c39d523b92ba1aaa91cc12302420254078523787ce23fa719ce3316a548d628391550a113d4604480871ea148ce40484890fae15fc23b52318f5a48be1b988c2a45b0f44915c301075d48a63f287bea44f244447d522597622f948228bdc96170b745858bc3179620ac1f788fd155a25942145223869200841a3522182d2383c00880b8a1bf0fa458c90df0729487e46982730fbd485e193832302ce485a90ec3010646486e1e683cf00c148661818711064e0c8c39d873d02ce155490bc2a300c148561bf8381008d484e31580470a0548464c28aaaa41f0b2420c807510a948362fe902ea4171c4439f52098b7216dc53f52078aae05ac03052058ca6195446a818102b2051a901d201119e1a1477c8ded07a623c2900c8cf11e623bc1ea8deca3ff232c65483e311e547f63f4850d0f7d47ee10c8760a3f32cfc0058009001a29fa8fbc70f0e2229fa8fac92117f624546404921921224845fe51f3860a1c4c1818b2305fe0c047f9854b08ce11b43af8767044a3bc43cb8826a3e31d843af84b5044200e256ec3f919460cc44148adca3df028470651ed966e002c0068009146147ae2c8866d1f4147a60d186710dad479e45083450692063c075515b8a12456c28251e5999230ba8f1c4f91c1d4786193809b1cf133e616d8cba8007000c67c51598006456289cc003227135f60018d7ca2cb000c8b25077800641da8a3c003228d28460018a109b67000c6d950af800642ba84ec0032139375e0018dd68563000c15850838006420a80ac00320293d4e0018f5280df000c0374ed580063b527fbc0031fed01b6001806c806b000c01a4071800601c201bc003006d3fb60018fec8073000c01c4b2380062c8a803c003200d208600188209df3000c77c512b800644aa7d6c0031f5939e60018e789bdb000c6f64de38006378a580c0031601354e0018d529547000c5514cc58006331267bc00319ed01860018060997f000c65f4ca9800632a2661c0031985259e44d88a10cb6259c32e51df82d6057c1d951dd905640ba8edc6a311f547662a3852aa3af0a6c17c51d182ba051a81dc9ab138640ea8d5c27d054945a649b88ee9e570a4c13a4d27800646aa02bc057126a461a583c1690171015e0018b0707b601bc693805706ee0de417b805b053a0a64478889b1af302e419440578006349c58383db00de277c6bc8057113623c48c8829d0aae0bdc030882302d207dc1954057800601bc191829905ee)) (q (ReplayFast.packedGroup 6 0xc445ab8eed16ca2dc406381a50d3603ec85540679c762d6c0278b490f4a2bec59f831116ae2544045808500d2019c035861b0a12121c4ea8e5b12fa2d4c92d8b70968b013c5a48e3b16b60c445ab927716d22d342f6860516a22cdc1c08eb495f7013c5a48e3b16b62bec2f5927716d20dac5894b43929a23da57dc9671de525f64668f6692cf0bfc71d8b5b009e2d241888b570f4a38a41b58b4d11862cec75a910d120e2d4459b81a5156e259c5218a4b1a8a25944568b6d1dda2d945b882dd215625f48914ab7801e07c473c496786222d5c4a8806900ce01ac21186d70cde19845b68b53119a4972211c3111cf5077634a86d6811326544dc8105156e08e2027c04f1cb5021e1128762809f38ec5ad804f1dda3bca03dc4230db5014e25084db1956281a028c30d1145013e5b8831116ae021c5a28b65125e164c5a68601009e396c1888b5700d2019c03588cb119a2d845a9882d0111013e03d8053099a1234233846900220c445ab8b4d0c022dc40288087168a2d94497859312a201a4033806b1d2602245a98f3b16da07744518067009e39a44b341dd862223d447881dd1299022634a86611bba1b52028cef31e4a2d840288053104a1f8c1888b5716ca164c03d84cd1c762d6c034806b03ba2154246846908ca0222043c07b099a014c043848c93bf24d447742039bb63e82043c08700f611942348ef303ba38ec5ad831116ae01a4028806b00a61f8c1018f2516ca20945b088550b2602266ba8b5f0ee62d0a043cb4d1de6021c49a8e84810f38ec5ad8ef300f601a40358089010e277c42b878d1a51277e233801312a201a40288c970fb6234c13a408786222d5c779808916ca164c71d8b5b00f62d34300846508f201a403588551aea2d7c043877309b613942508b5120da3ef478d8b36810f2dc45b0831116ae37e45b28a071e7234e453a80871d122db2044ce3b16b6022c0448e5e8ea31a5433286d4810f0c445ab8b6125123d445a8407b9de60c445ab89511c762d6c03d873904062d942c9805100a63c944128b610fc61cf4043875116a22bec5af8773168607c44ef4b4396ca20ac1888b5700d2019c0358b711bf221bc5398a7114c234e43df8e6d0a161a4434a8e3295f7014402989511c762d6c03d873904063c944128b650fc61cf40f1808716a20c445ab8ef11e822cec5a2878705ba393453a89b90a822cdc559c61f1375150601e835d0479021e03d8e3b16b60c445ab8951010e2d7c39c87e304063c945b28b610b263bc459d878716ca0c445ab8b711bf220b47648f508463073c3b1408780f638ec5ad831116ae254439c87e304063c945b28b610b261dcc415917b1d3e29d45a1407b9c762d6c3b4808716a23a645b4879f0f4e1e345b28b3b16be2dc4250831116ae164c2fa8afb00f62acc48b869b106232ac51f8a71140e43bc36d887710de138c26d82d305ba0b642a0803d046232e43a690bf19ae05d455489029ea31a6c7364f259c762d6c4038e5a9d7f174c747cd111b49021e0438b651c762d6c3cf8ef29c6f0bfc06f83690691080e71d8b5b1022396a043c7691c762d6c74c8b690f4e1e3404389ed148629d45538202968737e44374203969a2d7c59d8e3b16b60c445ab806916862cfc84b82ff06d63afc74181f1044e488c1a28e8f07ce0c941dc8203168a24bc8254b4386222d5c5a686010b262d0c59b928b06ae0c445ab8afb00f62acc49782dd034a331c43b83f30dba0a34419883521b12d0e30f8d37120e2d0c5a282dd1e4a21da5a1c61f1a6e241c1c08b71106223f465183e71ea22d0a043ce9916d22d3471d8b5b0f4e2cec043909706a238da84bcb4d1676172484b835d1c6f2d14101cf411d09021e3b48e9916d238ec5ad87a70f1a172479c89cf137226541888b57169a18045af8b3b0b26021c59f909705fe0dac75f803d20fe11fc23d8e8303c607c411e823924460b6410180bb1c6e040a741c2ff1cf2490c0079222810f38ec5ad87a71676021c59b803d1d064a2e5a28f411cb5021e71d8b5b0f4e2cec3c68b5f0412021c04283810c3e048405d8334a51317243a88b7106222d5c0348067009e01ac0298b611cda1a543488b53119a16c46b5865311ea14b41e58011028d4a1e3cf8d0ea0b71e1c82d417d997205f2942c1e30e794a0e1df908ea50311b43294e299c762d6c3d38089010a38a293fc37d064d38a60fb8e28a4fb07dc93dc377064507660ec8224a4f30dac46151ada35a29728d3c1d103f537061e888f48783469c1e0403f9b8200fa93bc31116ae180c5a6527584260d12939c35f116d49c63d8850893bf16d42d989de8ceb19d416f526f9d42240a390c781007a0d740d282dd0b261b6c5218a4513723ce4783823d20fe1c84726526d8f5637d2146c289051a10c22a1c5430a7a1b7207cc69f01f125ae4b5802aa4d71a5447d526985fe450a933c8cf14b149962d88a58a15717b48555263839e07ea930c3510ede08243a48a5d1df6267292fca29154d497692e88a29eb320b47ac8f4894af082452b525d8b7216dc4ef525b92361a5442f525988da131a92bc5b51145495640088ee81f70fd448d8a2f1a8a25945218aa701f5473e6a291ce9ffb1a6c2fc8ccb1d163ff2188c3111699494e3518d8ea4a3215c7a7524f86ea231a67cc2d519f1493605d8d82a497105c0eb83b6a493) (ReplayFast.packedGroup 6 0x311463b8bf917c22f1c62983e90d2624bc512514b8e12452c37f52e5a3ce084c01b52e3919e228a970c7990ad14b7e49792de92bf20ec4af8e48a5bf0b7489152dd83d20c8a40bc8f311de205c8ac52db9c7640c492d50238ec2408c3b1426f84de002a96cc22104261eda96bc3b525ab062c0a452d387920f1c03052d18f1e2752967c8f5259b0f541e98060a407226444e8cf30fb2330c151854b104d471649b920285170a2c8e252cb86a208044ce52c9954a26ac7a3520798a61984622404f809e481a90ac04f2429485e0279216a43b013c90e5213809e484a8ffc04f23fd480e0279202a403013c9005219809e48621eec04f07b9000e0278002a2b3013c8ac4d7d809e35f28b2c04f22c941de027907687bf013c1ef5147809e451a508c04f142136ce0278db2a15f013c8574dd7809e375a158c04f0561405602790149ea7013c7a94ff7809e3fda005c04f001500260278008801b013c0064d85809e3612410c04f10413be60278ef8a257013c8954fad809e3eb2582c04f160937b60278dec9bc7013c6f14b01809e2c026a9c04f1aa52a8e0278aa2998b013c6624cf7809e33da023c04f008d010e027804299db013c6764061809e018265fc04f197d32a60278ca89987013c66152c7876a0ebc6ccc18b1b314b1662386cb19014b0e02780fb0012003400580390ec94b063498d8e86c30d842ff88b6a57f2334624412792e6049c4bf52bd80ba02e295dc70f0e2229ba95cc04f22b223c495bc2a10651430e027800d21854ad646887d6a567013c0fb8ed70e7a155490b52b198f60fd45fb52af99f63c42956cbbd04123132955c2dd047626e44f68dd4a5530fd41994f3190621dcc79847038e061c1c2a785a8a54f16d407452a5927a341290dc04f24354a8e0b583e4a5430a8c150832aa53f232c7c1529d816e0de46c8529b809e1e6428184ff0c4e011a94cc04f19521f6294bc04f0b6e0184662851d0ca54a5602788cf07aa0f4c1ce8061198a148432c50c5809e00348625293809e45644088f549de7013c1a487631de61d82948c15f1fe94a3e947891d123e3142947cc53124631da946c8a9178d3ebe0c98faea5170fd41fc8bfb1faa2f8a2c3c49f0b0e138a944c89f0ec637a4941c2c70449444688885d0a4ef0c2c0078d0306d6025458f526f8bea363a92ec90324b33a843a45245906249bc6f25241923248ce1fa8902a45b1f7c3eb82c304e9487e0768194931b013c0058009001a27da4c5c7d7243e1f72068c0d1015e262c4c6521f8e360b0413a51f5809e19fc340915920ed465e02791ff11dd45ae0b48324a2bf47d463e509d809e24d484e515d94b626042fa869b1b1d453634d8eea9e2308243bd874a95cf0e1449f8ae68ba712842fe8b611e22174a8a4c89f113a0644872513f8aee11b4295513d81ca0d3289cc1eb1ff5449638187050c2a16a27fac1891fe943460c990d0a2331e2c3b050ef8f1e1d82868c18b1ad5433609e83b48b1f163c24084daa197063c05350bf9e0e21c2828c1a520a1429612b87c0a143186c5a250978c2e1782841c08d129d419e41d9260a0ab013c3d585a50c4246d437f8387070a011c8ae850708ca3812808c5490a59403e2f686930da9401e32e865302be051a7fcc05b0d1d3fd604e81468edb1db43b58c0c9f93013c00491388edf1d1c3b7876b17513e667cc8c190cd230ea7d3c56f0a8a16aa7a8ce210cba194c0af85530d1d3d0610b83449e7f366c02281c102c2047a79dc373076e075c1134f2b8bda1dac25084830b2644446c74f25809e002c006800914f93c6e28285070a9a1242779c18f19d93bb602282529d6f0b1c07dc04f01f510762fe841c9d33106c8b54e7b8e3239ea749c353248937e63c68df8950f18445434b31922e3d42429c30b16612146027815b00c11a2e428807710a51a1e343805d0d15218680b901090bb21744304a258bf2289220ec351083928363ff8fa6805f00bc82a47778eee2832742c82b248139ee28b92329cd30c1c8a44e5f8bfa457a72dc91b224938ee48d91189c67249c8664e29924e432a4d4c07f135137e686e90a489a32b942684a8786c22a1a6eac92525051a962f986a49b3f24ac8a64cab8c02419a5b8c5f521a12db6230900e96d316047fa4b65913a401a5b0c77322f52d7e38b8ff896b7233c9164b578e36487a5a8c8d11f912d361b6919696930afc8504b458aee496259fc1d11e552cee04e913e966f1c4c89e4afb809e002c004800d14592b7e027800b0012003454049d59b3e25424b3c09d15bd25460278009001a002c59144239756086c6344311809e375207dc00b2105022e6128c81215630da042c375221901ae1e58f3e80d3215c3ec404f9de64a2c7148b3b009e2d144b38351167d013e779804f2515019e0548324809f3bcc5a28067154e36c40358e9f1a8a013c5a4896700d203ec59f8b5f010a186c3138b51166e108c73a4085968a259c59f8e29167608240278b490116021428384950e9503ee0348b5f1c520c4459d4069968a259c71d8b5b009e2d2475b8b5101f63cec8868b6d00d22cda188ce3b16b62d343ba8b651dda3a12035c04f169238ec5ad831116ae1da43d28b69125a22da033cef315f638ec5ad804f16922d340338b5101f644340358b3681f72d441c08b37169a01ae74280699c762d6c5a68b3f168a))) (q (q (ReplayFast.packedGroup 6 0x4dc64669370a2bf12841ab84129caf316c6168c591cae301a21cc43d08722242642cc85279e31f2642c90912263152490c92122bd1ebe62d883b18b11d663ac80130f5e1eac3cf848e8f5f1d6446a80130f5e1e843c5848d0a8e2d5c64286910d72370499893cb271e31f46088c370eee31ca998cc7f1cdf22a46134c858eb21ebc00987a1091a151c02e8735061a23540078659073a4f1a3d7c759061a235403b80130ed21244710848f00ba017c2a68b570f2a1ebc737889d27061ac42c0864b190a07446e083b5078a4f32642c581061a01dc00793c70d220c341cd81e103fa08ac20182f51122241c9988c8518e2257c6344e6f91aa196c1ce8e6ea6634cc463f4e6f861a003c73793c6a79f243462953cd85ea252444853cb98d24f264548c1ca78f01dc03a8323065202e48a08369082d4f16104895ea5bb0dfc96e53bd98224ef463c53c386fe0c8a9e0cc81186e1a6c62a5381a70230b29cccc4d0d3630ba967cc7b18661a6c6284759a59e2354009937b0f4a1cd4246875900ba151c35c86b116ae37049cc53bf894230c29d4d3a918714e8e6368bf3189a30bc5d28c65170e2cc49ced03125bd4e6634887a50f4e1e3438880770ed24e8c9ce85eb117e4eec9cc8c11277b320461b8c7318aa31ac9dad15d16c14e663b487a50f1a4eec9cc93b4a7774ee461953b58e220c3403b9377276a07841cd8322a77331ec6338c6f27564ede41d8f12a76b1e9c3c687a507ce1da40fe822b08064ec49d988ff154e2aac6a28a470b9a4ed4250895f18154ed63c68bf3189a3074814866f22cd4ece62b8c13184e31b4337918aa76331ec633895f18dd4e8e186800f01724e8c19453af982231e461b8c7318d63a145c753ad9fd62e229d5cc67094230329d4cc1318f631d46368e8517214e8e186839b03c208ac19d8e82a6f723549bd8dc127454e9e32d839d11ea4e969bd93a398c222bc61253a1a73231ec4868c50a733242c9cc539d80ee01d49ce939f9faa105a9cec4031296406a9cdcc57184e17b461c53999246315a9cbcc7b121e2fda967c8d5259e1ac49c29394a59f4b3c9cad38f272731f49c8c8a918494e3e452938d915a308a9c5cc21115231da3acd38b0e6a1c4418688d5002612343ac854716ae196434583a90eae07829c5c711061a23547b35389986a1a6c62953878e2e228a9c2c8f511de0f2c4a65383a59e4dc29c0c69b18954dfe191832906fa02e29b8d37b26e14df6492892317dd4dee45588ad18354de69bc937b16fa17e460c537b8bda17cc5c15379985630543028b7ea6ef22b460a52cf91aa4dd428c92cea6eb235432c839d11e94dce5da8bc517862f047448bbc8eb31cd4388830d11aa004c24685470a9a19642c183a909921d640f0528fa51e31e463e892918a94dc663e88a718c14dbe1ea8060a6db1acc0c28700a6d713d4693c54d09192cde6938831105a2cdc516536999aa0cc29b3c8ab14254d962ab92b49fef01842908ff6a6c70c0446a87d910063eb4866d21b21991f760c78189076d1f6e3ee88970fb54d860918fd300914d7e30185f118ae1abc61c4e3f91a216dc71f4ccf8b72333a9aec1f706ee0caa89aca6114a92c0649d913516014d6e44e870b0bca178c2be8edaa6b3081c41f8748a6af1adc35a82d780160b5a571c30115c524864908bf9121e31fa9aac06125e24bd22fbc6930bee17329a9c8a306060c1401c5351913e0c9a99ac70b042a4cd29a7c70b0ebe1d9c3c88224a69b16d407185e883d71c2c3c881eb19e934767838d7310de347426d534b83e60caa88ac1a3034a44529a4c70b0f221d82658c1291961412e495835f20954b4638592d0a68f2eb49a2cb8f18f23f5c62a5343806e0d329a0c30900d94cfe10b834ca65b4cb43df533d83be3ea299dc4c100714ce6305860716f54cde75b876299271c2c64953358f221d8a999c0e708160d32993c4c3081610249935331914e318a997ca470db548367f7852e86db086c1b687971de6483248ec91d18f54cb623c850b08ed42c64578c2685af00240068a4885170a2c16b823c833f067c858532b81ca16d42f4532988160c4417f836508123f241a4532780164c52992c5b50b662922991cbfd125631ea990c89311160a7417a531f803a26c44b9531d9042223a98dc5292459429685283aea6330bfc1b38f4aa62f066465d53158982130c0048038a627058c0de5311801a00240058a90a5e70bfc1b392f2a17f1f9c85f4dad8c221e146d692dea61f094c128829905f14c2e58380b900ba0584985530d87ca01740b1816b261716a438053098e2e1c5401a53079cf24c1605c805b03f5371e1b1803d116e371c0814d7786c600f46bb88b6a6070a6417b53018ae2131297fc1f1064d4bf60248629023d4bee0fc92170e7d36b66d688b68dfb012408f811b0dfa18a297ccc6d175e3bc463146d99bba1b6297bc305060629227b2c2b905ed23962ab88e5126a4bdc22a845102ca0e1c030829707660ebc7b28181061e19ec0a452f78aae239414e806102be477c1d882b7061a0bdc40082768eef20ec3bb52f5816e0c92979c21b06912226444888305494bc61ec83d700c14bbe32b8653027a14840304b49913222743f08b0f16914bb62db85b914594bae3698d370c4e1ed2974c37506e6011a7d5c8d307a63eaa973c36705fe485a512cc35171a) (ReplayFast.packedGroup 6 0x2fec62a8c7d175a2e3c6d68c78a8770bfc92183489fc710441f384790ed20cf41b38fe309f213ac2f24fe38c5e382c2f28495114a3f8aa15d42d082a01dc510875927f6194c466942a957331fc6388c0f186a31a468584a11d42395200dc01b15714d1e9a38c109fc72fe46078c53175631dc5c6803d25be3f8c270543998ea1f9c63d5437979a2f4c5d88bcf17b62e5420e8b76a86b307c60a8bb717fe30745be85d3184150ce2dc943194fa22b4544542f97d62f9c5f98b6117ed50b603a8a2127b550ae208916d082a01dc1628a210caa50ac04e8d03272950ae20a807714421954645889b0e6a051c0ae8328a85322a463f5427915a2f42a12c8ad184d508e45186570ca6028ca104e5f8412397aa10ca2108ce01c2a0fd33b0bc9507617f8326a8373a9448254198d7200340048feca82f039425e8038a82713ac9d347ed8fda43fa9d3c46509894e3e639883b18d54df69be8bf7124e31429bac37d06494db627b854d0b4d45b63ac8e21271e23549d29375282645b4499936ca2db4e3c71093a511aa4e9c3ac941722da0f2c47a516da6ea504c9ed894d0d6245b2a0bd38f1c424e949ba941311aa1d6449b936da82e16dc9b654179c42123c27c94170b6216e476a541791aa196c0a294159fda3b52a09c8d511dd0ffe3cd83fea823002400a540f8c0230aaa06c035244545b6006800922da430aa05c209196d4e9e9c788d51c421d649fd93a6a7f32fa41aa8bb6a71f38849ed93f9271e4e9420a89df1eb550264898c50a80f0bfc6d0540598f6315c4948c7ea807194ca00c5b70b7201c2594c00d00122ca424853f9a71e38843ac93fb0cb64e9403993f91eb61e646aa93ffa3a223d27adcf5b115e22a462f491d923a31fc4858c76887710f421d4c8b812e322a9fecc7917f624bc62a53fb8b6e16e4037443b88761c229d0d3a1190231e448b8c54a79b01cc03b93cd0bb21b0a9fcc48f0926004459453f789ee153424953f585760b2497884370a9a22429f9c05d00be0f929f8c4eb08ca123a9f7cc8118f224645fd53ed982231cc6358c3718f22e3c2e98bc8923b242448e45d3818e174a9f5c5d709894f5616e8bf0a79b102419e894b11894dee44b93d48fdb40c472d47b38fda4f3463047598eb2004c3d988d526f61c4439a93e90016050c0c9865514421484139848d0fb21e3c3d08856a7d30c3416293e784da07829bdd37b0f654f764859396a79b31cc3f28c78a6db23d41ce865aa51f2e8c62c8c5b177e342c87dcea12089400e60f8bb717d2306c6108c1d173620b493047b38026003c3d98897113a1c9c2488e2100ba43ec32947b38eb24f7427b84eb09f21da43d987350f1e1ea424587a50f424f3451088d127c6002c9b6819311a24f8c005818b031e0f9c2f38657190e228442b87d903ae400c20893d9251e4cc49f28aa71b624bc4191834f116e308c4568c7ca007321c0c783e708160d244a6834f11de4a3c99893e5154e2ab46d88965116e31dc5d58be117f231f416e9002a7cb23fc47e92cf10624e629f1c2c905821f629e6d3cd27c6064c005831105820784450889b0cb6057447a9394a7c7195409b800b06220b040f088a11136194a3d9c75927ba13ac27c8013092238849ed805d279a003c0058147059219549c7865b0b622d7c36187b300b210446c6893327491ece9d288ef126e07a43d94943928622429afd35f184d4f864b292dea7bf2e4c96f8b74a7bb004c247848d0e221cd402e8547279b4f349edc1930316195632a88990cb14f360058311279a0b049eac89b03c14f36007800b0622051c160865b11420782645c15b028d32166458c0f186a17d4629491f990a31fc48f8c80949b30e46368a4d18254dc66408c7312be31aa4a2cb6114a63a223acc75900ee01d400993710e221cd44a28519217a4f7420a538d8b6217827fbd2ad174125169b887350e221d6403b80750026003c20c841506124f544a2879f217a0dc402e805f028e3fdc34886b90d62160495a827903c207f41a1938d119a277a9c6c7a50f4e01243cf876906464ef49d093cd0bd64ec49c688ad2767307c4af8c1ca71b4ecc61c4ff7a7b619624a2c75926e201d403b8419082a1cd438883e71fee25142c092b5271a122c9eed39527b323346a988f4a7a74bc49e5c36506454e361848013091a4b649e94945a7aa01dc03a8013001e4f649ed8659028e017402d815d02b2123427c84f70f521c0417b88f5190e2514998845927960d3c9c68c7d15fa31e29c6cc8727162bf49c653db80ea004c007889911a21954345814700ba123427584f70b054f66009800f0b6219540a3805d091a4f5e27c84eb0bc14f5618487350e2201dc0098b510f1e088424693d383c2017c13c4ff780ea1d6403b8419061210549b887350e22004c00783e70ed21e843c58aa3091a017402f814727a6196434886b90d6216046438ff7266209e464288ff03c22a9c0fe8d452796257c6058d8f18614f4e03a800f00ba051c02f8077082a2a8c20c83090e222264468865504f21a4435881e103fa4f4c6408c7318d632144af53d3a7a6321463f891f923e315a9e9c8d1279e4f2c4af8c7127a322a460f53cf914a31fa9e6c43502422ada9b8c75900ee01d4009848f09f2106420a93711a4624d49d2538f919a4e929b8c75900ee01d420a9371272a4e0e47a843711dd)) (q (ReplayFast.packedGroup 6 0x104420c8de31aa610fc16082a4873b0c0c1828fec804b0d0439a82650aa6516c00885b708ce121c1ce865d11362334012946b0f1a1e9c2195397a72e4fba219c3e728c61a3c219841106d63a0c85c86252036241c9c8d3cd115a304461b8c6b18f24e446405467983e519c613546b873a1974a34c8cd27295196194832306d202e2012d45b0b6e119c1328011073a1974466889b0682121c23287350aa61da43d1878b0f3e519433e8025082210ce21992f101720de41914025a8ca004c01085b707ce248401285e9067a50ea490d3d3124236b2a33cd0b18395196347946382d205ac1944d2580ea3492a30c3672839517e6398c11186e31ac5b08c78a8bb4bc49ae545b86821cd439382650aa6383c85e87a1272a2334662867b28ae378c6a9843f087a0a9419182c1060609f2a2cc8a917a1515e4a68002a7a70bfc9e945f18c1617c45bf544f983e308460e8b9b176e335ca055431984230644978be8a7e30da4a0e53c78b0200328b6d2f106493dde7bb8c5512362fea7bbc90f121a2fba757c94b1b19349603b84188eb30e7432e443b80ea062c510865c868309942a98e2127e238147278493002216dc27c839d274a233433d865d03263d6c1a086c300ee105469284188683179445183411c3a104449a906c873b057c0c5814684cb0e74468826522da1c9c21d90db07a60f541cd80610a8e1f7a21dc39d11a245b439393e304ca1d647bb8193288e10ec3d28487230d10ee7bb819304ca0e74468916d0e4e4f8c3ac9441278e16040068eaf08753dde1ce88d122da1c9c9f1873504ca1d6471f8ccf1eee3e8c54480710a4242f445490c2a85b486c1945179a2f2284a8b6c265073a23443ac8e2127b638bc7bb916d278e1604006848f00e2461ca0cc7ab0f32215a9e3c8d1256a1f6c44e83a90cb545b61648c9700dd3dde46886530caa22741d487de8877002421d4eaf8f3e3aba132c39d11a2099439393e30eb23ddc0c98b69001a2ca43d28193289d3ffe2d894189eef0e7446882650e4e4f8c3ac8e3f1652122c7d18f772862456486d4f7791a216e47bb80089f47062c03685b90cad2ca6a208fa3091909961ce875904c9262e69c8fd884cb234471093db04ca2ca4a00865316d21604727805f13152ca671088d11652003432d8491113a3e8e02f922c84cb0b24132898a88773ffc53e439d8eb245b439a843b1f4650b4393839d0f1a1e9c3d294411c5e4f1c9cf545594fe29f45248a37002a27f4516890b28a7502ca28cea11a154f1e01088d5060e228c2db864f806a340a1cec75922da1cd421d8fa311aa50b432794472842461c2db800d0cb60e7409e83a7278d513e006944d8012461aa24c8d5199e50843294fa391aa01dc16082bb27f62884717865b00de0e7409e84891f45511e00485791c5d4e0e18388d5248d38be46a85b91c5d49965248a91146e28cc3bb8a2c9cbf2354932464f91aa333ca1086530b6e461a21dc64f087623349c1443b8c9e45b439a87270eb21da4a23843b0f3e1e343d387a51cbe1a44a16841900ee28849fd83e706f6512c978848900de0c1421980b328461abca12d435115a4fb2a11d3a1279e23fc5538aa91d3e3c1c9fa9373115a307c60e904517354fd66398bc918d641145d653cfa84a320272fd42d083201dc51093fb284524262f485e10c3e2cea21dc75922da193ca239449285a106403b8a2127f60b141648735279e24249fa84f909ee122c72f92f10d8610eca2553f5a7f60aec16287350f6e0ddc2b0944b00864bc4244806f060a02cc2194e5f8e6a13e427584871fda1794182809508652426348942d288e106403b8a210eb24fec164864f22da1cd41f387690f421e8c9fa944b06f210e42c2936d0d5e36b472f890918e6320461b8c6b0eee304272fcc0f18d22eac5e38c351cbe2e32484c9091cdd512e191832b1136322c32d53cf8d221c9c1f3878b0f1e1e443b3891d08ca4fac26285df0d924e4c9e788ff15523c1c4528c71181e2eac63b8c530fce416aa24d42d083201dc51093fb0e6a1c9ca11d4230caa226c6458432a44b2f6c9128b94a88f193c204916d0e6a1d649ca878d0f4e089c1b88d0305fe0c8c741941d086e043480d544590aa2542a21c5fb0be22ffaa09d413184d247648e8c8118fa244463c54418a8e119c24654178bc6505c9c6543f9fea1952a15d3d306ca151ca0e8c8b0ca947965dc91e517394f766288c4d189e2ef4a058ba0a1e74bc4194464fa85a45b439387590822105403b93fb1442193c46688f50cb6057487981469f470a94030464fa8561a44a168415058a10448b6873507ce193c3cf878d0f4a3e8ca1f5397a72e4f744928bfca87f340c1b5941d287604346c68907287a30946408c3718f2304463585ef1dd550f645693cca827304c2f78c38a79b309c5ff8c21182a30749c8c4a11e61477663a8c1318f630e48ee8c6c9f470b1420886af279a340a327c92128561d64a16841527f60aec16282c900ee10448b687350e4e0f9c3b4894928261d9c3278369283a02cc03784871b59251e4548fa28c9f1c9ca16841505920b1403b94130ece1b0c9fd84111e3a193c17f89210e6a0f9c3b4943b067a251c6d6cab91b5a4e424a3c4f909ee1e84243894700de452c7f1c0b5014d36b64528ab89293248420883e70d5e38dc9b68949112250ec1a783671fc6) (ReplayFast.packedGroup 6 0x52ae17f946106ce52542dc94c50486036c97254a58b621abc3294a8f9eb64e5446688f52a0e1c9c01295090f161e445478bab18ee0f6c46688f5077223bc4838bf905ba2f84a2094a50fbe2f1c12b90de951f54247ad87910f164e5446688ef11ea541c39380250ed22a3c9fcc3db12992a3e46688f5077223bc483893b151d2ca61f7904a951f2d44a20848d16525294a6487d700ba153400786b3105252ac2f58e6f151e22a49fc88b6951f2a0c5478d3912ca3d145ca8bdf179a2ec41fa904aaa133d6c9ca88cd11ea541c39395090f465362a86d15911e9542e87f909111f5542646688ef11ea541c39387b71c2a151c8ac550789164562a82d3f51d425232a42cc4d17ae52145f7550397ba31cc6278bf5174e396c5c4550185fe53fe8248e82a9fb53ac63f54fb8d361ddaa7ccbcf07de2f9aa7ac8ff29ea520aa7bc0fb1f920d2aa7ac83b29d153ce2f1857d098d528e3f388709fbf3f7ca518bdca92302a4194443397c2524421954f197ba39245ed54ef8b72411a4c7c98f17c953ae5f094eb1571357e2d88d5ea9db2f8c5eb866f17a153ae1f78bf8a9d32f6c1f78bf2a9c70644a7154e787ea2f32a72d38918fd538e0c48654a9c31acca708654a94739b45ef4a99a9463bbc5f18a9917ad53860c08704893323442938498a9bf0b94152512186b24482725c035006e392aa52cb5111a2510459494c90fbe0c2470c94a503221962213c8d10a4e109aa6ec69b17a542468488bf6a9b70bfc1b38322a9b32344a20848d16521f5c3ef94b900ba003c137807510ad535e0ae8f26a9ab234429386b10ca54efe6328c0b20864efc26d54d3985e39d45c354cf986239d45c4504791420d3407d94cf006d0a2643b828910dd17fe5be8b9b208e2fa22f8c5f1186a308c2f98b8c8be317c460a85ff16f9445e5da8bbd1772164c88b4fb782ba3edaa68cbb51b1e2f0288bcbb5222e2f02881d0c30016440aa67c8a1043a0d32937cc1d182a30649378bfea99b313c65b8c4c9ff722847fd93faa99702d48794b55a02e2d52a64d441165252e400554c797ee0fa45e254bda97a2eda9ead3d5174553161b39498a98725445af8b22a98314848ac54bf812a00d2a5ec3e917d152ee3378c4c84df23440a3826f0b021962a5cc7d705861f7aa5bcbd919462efaa5ad4b310622f147ec8bdea9672f6c7ec8bc0a963002479294af80164d9aa56c07310ad4d061859340a95719643808181028d52a65e683f51761266e4cd8394a94f179404a8fec84d31c6c13487dea94b06240a0834d03ae01b2a51cbfd17d6394c5f754a18bca228c072871b0069525632994950cb5527e6458328a93b30dc6358d8f1821526e6188c4f29063692a4cc347068a00d410e8fc8a92f0fe45db5495831a322aa49cc53171a1814611549187f22f1aa47cbe307f22f22a46cbe318d631cc5e4883b1945522e114827b059552265ec83ef17e1521e5f183ef17f5521641d8eeea9072f741f78bf4a90300240a3547f84ca23f4750947e84cb0994418882d18c951fe47e8aa91e0e21dc6338c0d130630ca132cc67107631ba012c02504ca4e0e23585b70eb3235477f43418d62160a132c2650aa60d043ac87270e6a42f23acce0504c90d0601288d504ca3d6c39a93950cf60d043ac802511aa16dc9e3843b1eb61cd41329395198a0f4ca3e846b15464e0c20b547d85820aec152547b82d234928dfc40d060e46fa9e3c46b08ce16dc46a87df27c6325c1d4865d03264f1aa3cc26b0fbd51de2c1800ca8eb30c434d8c4ea85b105c21dc19308753496180942c8eb309940128e051c1e1cd43d08d250eb151c646a93e304d6514e7a787df0a4e215a692c67b27291d6646a8340886731fc6388bab18d231dca298bc68683154c1809463243a1a3c001843d12990096132855306821c9c39a802511a24f8c21990bd0eb110ce468801308662da40c9800c8eb3009446883410e4e4f8c39a82650aa651c43228e0f256a1f7c3c787a110ae5004692826900c219f43ac54738c7e4ad42c08856a8e3009446883410e4e4f8ca3888d11e392a6654c8bd2a8e310e420c4de3920e247c6f189208eb30bfc9e99463129a1d62a2dcdb525bd4fbe191832b1b5b0c1405c44338b6e10ca3acd1f50d1d10e64518f1f060a01b2219c8d1002214a43ac402586821cd439382650aa6009431e86410326516c21c84331b5a1ac433e86e30dbe003403082c105760a946c692f1082136b60c986c31e3a3492370c9351bc510ce0c986410c7a1abc3708cc51e3a10ca490c9211286314448c8bee9287245c48d8bf69243315c63d892f17f91b86347816902d63c74195837b082110e61a0945b090e004c012819304ca190439a855327de10e43708cc50cf61b0c03b841504fa378c6a9843f05491b861f387690dc224746d646e187ce1da449081930822349420c86c305920aec370894288730d04a2d80250326099439a85530d72003416082bb08723314a37d159054951b6a02936d18ee245c629536d922a24445fb49499bb63aa221cc2650682516c2a980250d5e1a3c0b5816903261ae400682bb05924db418893ef090e18f439a832b12920ddc21c87b6a7df0d04a2d846504ca009439a87270aa64fbc0c986410c7a3c842088d2508324bc436182c105760a94a35c67d00c14fbe0c986b90622003416487668867))))) (q (q (q (ReplayFast.packedGroup 6 0x39e208cc32902320c8aa8ec05311aa3704a8e93a4aa53192c1db5067983a2e6c5f48c1f20ce2edaa93c1430d661952a8ec053004a09bc71788d51b820c04393873527fa1e7c3c687a5217a3f542a6951d1692252c6c695231145549691c8e78aa474f3c89085b1277a546ca8c88ad07ea2fa2888c4a12221548681a8e2f11aa2d5c3ef8a89146628b400a8a7d14f22a441d1866f0caa1a448c5551d9c5e23546e08b4911aa5294264868b06823f549cb8e2f06024f3ca8d951d2a320fd4945951f915a2fa2a8ecd8306d6538ca4c551ba79e09949e688fd115a2a9c74f945eaa332edc4568bc8a89f4fec13b53fd80a64f9e46a8dc1272949969f3800aa28349945374d7986020f148a08d78969323545ab807112d34ad4a5c885684df0c0446a85471c42486c39a83af1d8234940a2885104d6099ca104053a89e23342258e0500a623d41f191590a8e25a41f083b911de24d449989311176241c0128769091e1ec43cc8b4904de228ca4a93fd26a109be3cc87b129561da444e826f2a2f400c4579515a9124a3a5a4c9691b06450c05d8ff503fa498c32a865b2a021a447e68b492762544c13293b322662a9c6a28e9f0e9253348558c2eaa2742c463144df807a137aa88d4e301d53ec603b8fb0aa1f226c4b4550998d6318463c8bad17f62f24a83c83124c1540e7f58c80a9f7088c1a254d9a97e488aa27c44b274909be3cc87ab11a252e476187d7245a1f7c2dc941900ea09ba4efcbbf07f24a3a225c44b119a014c3d287a70f1a1e7c39a8727004a11e43b490bd1c1e510402e89df29b223bc47a8969120e24cc1dc897d206a513ca5593bf179e2f5c5ed922522ba2f4a9dfc2651e8a2a9c5568965222e319c5d28bf3211e2f0288bcf391d3e4f749df8e551c92445c9d58c32a22f3a7c79c911726fa08242508b9ca9572f946368c7b175e2ff44d18bcaa89f360c8a180bb1fea07f432a869123ba099447d8aa71a8a3a7c2e78749185d36de1ab83f91b6e328aa1fd4871e6150aea828c80a75f2fd45e18c6513462e9a761c8d1297212647614feb97ca31b463d8baf17fa45445e5444b80a61e943c6879f0e6a1c9c01290bd1c1e53642254e339282231437f83870d224eba225d44f113622642a6805f00ba1e94a208e0f0f4e1e343cf87350e3e1da4719837b06460c9c7f5844b117252ac05c80970caa1a44a158abf27424f3ca118fdf287e5412a15d42b0c5552ae059811508ae0bdc15b82b926f601baa15d4bb29c2322c32a86912849112e02c93a1279e5414225942b0d223f7ca11943f954e2aa474f8f07244a0fe49b9542ba87e178a225c05927424f3ca828049089602e404b86550d223f7ca11935f15520fe478393729fd70deca80942b1d0538ce02e8769272e4fcc68c8329064602cc04b834f11760dac45f914b0caa4f3c34895051a5e2a9c5548aad1d3e3c1c4b293dd244a4dcca818feb1c6641948228b96a89f017c02e87a52882383c39a944f29554ebe9d794351216303461985ef2775513e3d2944112d21e9c024878d0f3e1cd4393876906f6513c19394950b6216e405c942b089622e408a845705ee0adc15c81e127f5112e1bd8d37089648e4a718120a977189402c542b86f60c9c6c1836f01760434a1580590d224e849e793bd206a4eec9bb925f226552ae02e93f3289f25a468c83290b725252a07c2ff06d6507445193fd83aa2c7a9afcbcf17b64d7c5ef537d9816502c5cc535f97a62ddc5d885d317b949665f983e9178144869be93fca06b40d4600940f18293ed663c866f18a13c9ea5d8c6a9a330ca41918381017125a6450865b21c63c9a029c7691eb61c9c39a805323c64e54466867b1c1e13ac3c787a90f42378c4b48c7718fe31a44188bab17c219ec4668553000625349e98bc70412496465149698cf61a0466288cd0aa6000c1f0894d27a625a42d8839d29560c8c1a78379017202542f386b90d7618fc00494b91a321a449af8fdf154e3a7c4548fb527b9346645b8a8b1152513a4b4d3d3190e51644548c27183a30845cd9121176d00ae16e820906a20fa471a89d113a6273c6c08cd7130227b411d83f3224600ac68c874912d220d44bd54d7a4e62a3aa64cc53181e31fc6428c3529ca36946888d8ea9570e74879548191420e729fcc8311ddd4cfe4548be89c6b082471a52c9860a29ba8d4d1a914392a3e4548b9a80a73d6c9ca88cd11de23d4029878b27f23d6c0298a8f272a233447788f52a0e241c012893b0f221e2c1dc873525922f846388c7f18ee2eac5fc882d05ba0fbc7778aad12ca423c2148bc7069e0bfc1a3941d068a4b64a5f52c9a8b239bc4548c1f17d230845cd83ef105a412c8188eee80a72a3c7ad9395119a23bc47a9507120e00943b494ab2992314c63f8c71181e233439384790ed251042468c2300ba18040298aa329d616c432d90e329ae25f2029cc691076303c5f083b90ed21edc63b859300a630d42d8865b0ca6438c0928ff50d221ae4a6b9481267e39b49648bc6a99331fc48388cd127653aca2094a4a9572a3c7ad9395119a23bc47a94ab2a0e241c3b493f90f462a8c73788a917a22ffc5cd8c1917d20fbc1af860d1932519aa62cbeb17e653ec5f354ab951e3d6c9ca88cd11de23d4a838907004a24dc49d87b70d161cd4a20848d0a9a52942648341295622a45e894bd2799) (q (ReplayFast.packedGroup 6 0x9ec3218641004a4cfa2b9d3a50ac2044c13d863f0c821a442a980250e4e1e343d285731f9a3ec43eb902909194cfe02983a122a60c3c76a457382261e943d3878d0e4e158413d863f0c8218f43488553004a1da436f867d0d621acc37186e5091a01844b4800d00264774345953d154e3a7ca2f8573219e3634a8d88ad297a4892867c2e51a4611541148295059515ce3d395668ac3044c13d855309331e7c3d5849284df2f3c5cc8c09176a38d45f341138932009413d8641272a3314137956d0ae619ec34085531eb611ac23280110e6a121c08982e300064564a6f894c85c70b0c15f876682271cd43db945705c6354c15282bf26ba0ddc2b080b90226113a7edc8a918413edea0289112811126624c8f5a93eb0afcaaa449984f64e5433d85730c82515c24c857304f64e5433d8fb12ad600942a9826f0026119424389f504fa1cd466286410c7a354c15282ed0f6e3c849a749f5998a190c3208fb68ae709ec9ca867b0ae62a8caac45739eb61264012827b0c82190c9ca8cc504de15ccab68cdf054e09fc33d86910cbe1da4243878b15463f6c5778b2b16ce314c6118c7f18d2303c5fc94f50c02320c5558a47195647a44fa86d69fb71e2c9ca8aa30f4609bc2438499004a09ec3208643198a15ccab68cdf0cf61a443b48e6f29ea2a9c4548db117362ffc60c8be90c1a49ca66fc3d319bd15ce13d93950cf6331424c826f0c8619042a980251fb6241caac8d5305e211542b990ce9fb73f6c7ad520585fe51927edcc870d221da424387a30f162a8c7db9413150653f4a6b933e9f6f0f4c760449984de11ac009827b0c7e190434885530cbe009464b8cb5084e557441495692ada00340c38499245a016c14a82910d1e3edc7ad8c8d990e1da42438d1b1bc62534227834f266223ec5538aab1b62291c45b8c8d0daa31dc2c98c0e9f6f3854478449984d633149ca43a1861a099c1db427b804a09bc00880130b6e119c23593e709320e8413d86530caa512444d955f1f6e4e949d0846508ce004423c87690e6a121c3c687a709124f3c9ff949f026e538c68c8d5f1b060ee49de9035277e509a7dbc6531136512432a9205230613dc2a685a927ee01d439a93fe991724f4a704709828e322c8e8805b23490e8646688f50cb6438c45183a123a109ee9c195630d2209bc233846b09324f9c012956f00ee01cc13d86c3274a119c2db87690e6a121c3c687a709121c24719836b2a0138ce9e793a11fbe2a9c74f92251fc2508a384c37b25e2512a13dd3a50d5e55bc03b869108d6119c2db801300221da439a84870f1a1e9c24491dd0b5209ec48393971f6e196c44d87092a5638ca384c3711a46488c312951084f701dc2d487a700921abc34887690f1a4774039953d154e2ab474f896528be55c4a17827b11361c248a181fd29e20fbca1e4709aa561da49128fe1077e1c2445d86ef2a491c263848d37032e34f4215427b8d16196c7ed805b04f60bf41658f1d045155c67db865b11364bc41bd83229f6f25047ed8fb702b222fc384556f8d2255a4ab5956d205340a49d2556d8d721aec006502980261e9c3c68227274249a4814556b8b022152ab4c6b10d660032a17d42f17e9445e5de866f176d40a6235846500260ffc9e7953d154e2aac52393a50ed23a7c9ee8479090e40d488b8c67205230747938ea8aacb0c041e2837b2ac9559e23580130f1a122452c868b0452018413182cb053648aaab2c3af056e1142aa7d2d32a9e0182ab1d3e72ac62334ab24fb79f6e3f6aab2c93111dd12664688498924f3ddc6408c57124e2ff2ab1d55f27cd55864558bf0aabf1e7c9d25383a70609baaa2c8fb10765512aaec8d12971527e97893ff06520c8c09b837901714ffe8e8949ea7cf09bc23385b700224f9c9ca88cd0cb6438c9ff555b97fe183460c54139a722574a7a8c13187231b4a098d8e9c632edc7188b7ca9eb53d447d536d98ee24645fc5323a6da4c8aaacd55918fe2fe448d8c52aab3556448a891317dd556662b892d17f9555e25085ef1e25555615c82a4aaa7486c1d7555191fe551473692b0aa9f098ca6f554d978e0fd45fc554b97e2217c5df55498c0e3012aa3ca430dad22461aa8359172d15ce2b98581112155165fa885f178512662db90e3093252e400651dda8264772784cf0911f5395e6168c0718c6395c8ae8c4aaa87319463a8c0b1862313c1329541a2ba260aa9fcc4f18ae3fdc4af52518fbe0eac4514f6d861a3db21cfc30f073e01bc92843a387461f7a947c30d251d54f613288faaa772f0c1fa8bf4aa73050c1db5537861e228aa9ac30d270d3e16736882d1f0954ce2be85810ecd54c6451952f861a548a9d1cc6d18ce54849d1552d98da2ebc6098c3917962ff420e8b90a29b302c637914d189d548e037807100da5112958d2b1178954865f983f5178154769bb8c369f6b3ed461053fda9a22ee2947c273076d49965df8bf107ea4a3a8c3c3010e2e07a410a926484df014c18088d5004a09bc2a98e051c1e486c39a87a5075e3b04194814510a2099c8c3426f80a623546e0951d09f2123c137878d272909be02988d506020094137951d09f2123c3938f671c5e123402e87351af237049fe86290c561e7c45f8d192242548419388a3021a360ca9153fdaa3a13e4247873500a600941378e2f06024ff4a95c8bf0c4a) (ReplayFast.packedGroup 6 0x19726bcc025272a35e4386946aa46f0f4c6624d79a8de1ca4388870f113e35e49ca9237270a33141e990af129a015c2e58145087a454a91bc67b1b813656207840d001535e6998946f0e521c443879395238a2a8caac87a10ed235e495d814515c6279ca5f80b307ce18bc9ad8ab89af351bc394889f272a471455195590f421e8c3b48dc107a22b8c1918e4f069e22dc5418d391af21a44321923713cd35e6388870f113a55646bc8071028a02cc4f3865d07160f9c5a2932b1b2935e676d889d0cfe2abc6468d78a8df4e54012946ba8ae1cfa6cacd391b2a4e646859474a8cb0c341db82cb0286002a6dfc30f1b7d515e6e081f91989512e2db92b58a5211dc95a857f12d1333e5ab827303c2149c7a782c710ad18f618081450c7a333aa1ec4b308ed508e2db86570ca604f428e8060a82705146679153076219748d5816b2813152434744b1896201c29aac37926a9430e00490c2a80b22841db5391a3be1a3a9a7c84704e23d3a8d5c67928d52b3e0068fc9159d450629388452569271e9958c8c83cf25ec4e381e692a708044a950678a4600327fcc05f1ff1393eaad86032a91378e5d08c4f208a2ef26bcc70f0e224504548869b14f1357ea319464991b112c2f4463d8cba152490d85619d820ed4160827689334aec451873f0b6e07c4537444b8e1e1c4401a427b98d23954638402584f6154c13e856100490e7e1bd8b1e80a74e04631402b8b6e00340a1865c804b3d6c13d93950cf609f41cf805308ca1a0446685b70056119c32e8ff50022051c6af8c87030201cc03a8013198a154c32f80250ed21e2c6f18f21000645644a6934f1052215465a8291089e32341a794e5116e4cc4a2c8a831a7222a46518bb6873f3d6c13d9395198a0f4c33d868104fa154c39a878b0f1e42bc246894d002235e217dcc1318ae471c63d427d85f60e7c9c1802b04f6154c13e8493092216dc3d884991c42233432e867b0d02004472780250ed218f42258ff5028e01d44b48d83111222bc8338c2691135454631444b84f6154c13e84910b6e0bec4668e4f1dfd0e7e13e8f5a85f74e9413ec27b23560e7c225802b0b6e22243408467119a19742a9849927061e9c008814700e60bec0098075198a1cd4393896904fa51ba8d5c88904f6154c24c839f0896121c23285b700221cd401591ab280a226ca31939125e234629c8d39727224f3ca4388ad17d20fbc5e849f593ea089aa02c27b0aa600ac39a839f089616dc2338465090e222424c91ab0f4e004c0088727004a1da432e815f1fea051c030868f00ea01cc0c08969044e09f4a0289410e0622fc229829b08ad50169cb82fb054a0ee468194ab2a0a546c4568fe117a146ae84b85e10d1e22fc0b4816b065522261cf844b002209ec9ca868108ce16dc01588cd0cba051c03980750cf6331424380130e6a1c9c2a991ab28ae09ec9ca839f08961cd40098467198a004434085b70056233432e814700e622245068cb5052a23c2444c73504fa154c8ac888900054ffe8ac9464a35723345518d530f6e25a417691aaa7ef3f844c753e797ba2f945ed8bcd1c562ec2881d159023121fe5ce8c2f1d562ee2320c8d51142191c8a944f79832164c5ff439f91aa1cd4393802b04f6154c1cf87a5217a510400885b70cba057c1d0d21b060234621cfc64111aa1cd4393802b04f6154c0129395198a1a0433d83d3215e2534aa7910309d613dc243839f0d1621fc24388d5155e0e82881c8d5288212342d794790b6e1194345865d0b06050c006487f8b06191432481128743440c0a183a100d919063cf88d50e6a00ac13d85530f42510424685b708ca19740af814300c24e541e990af110e21fc3208888a77f2e6c1048bb6a7631a2c264858305ae002c57d914526220994aa08a32a19f349418082932aa50e7e46a947904d6192429383a122a60e7c1d94e3398161834627464184c651da31fc039006a179a089c65d0742454c1879420805709ec2a98113005615863c68799092500ae13d85530226126401580250c7a18fc727849309221ec42b0463f822600ac13d8553093218f401287270e6a1e9c2b090bc8c7b4e849c189208ac3004c483863f0c8219ec36f867d0d621b94ab4939700c225a434590ce8057044c13d86430c7e190431e86910aa600943b4856100561ae435d8e3309f213ac3d287b10f3217947278fc912d24ec49d2938312fa0bfc8b7951727654ec69d28cdf198938ce01586bb0d721abc089856104f6190c31f86410c7a1a442a9865f004a1da4249848d0e4e1cd43c687a7001a25a47198cc52706337c78e916f27624ece6368baf18ea2ff45e58be52816336471a53b1a2de55445538aab139e3a7c523826f27ba3aa499fcb9b183a2edc10493b2a2df2ea46338bc504124ec2719c7a70f1a1da4347816902d63bfc78e832b06f638ca814cc550b2630422b9d2d3076513f64ab812680571584089827b0c86190431e86910aa600943b48573198a1a0433d90291f62004c235933f0926133427c84fd0f621e64a3989e704fa4e0c8b782fb0006456445d88a3054a0c6417f812326f24e8ca9f951718f62dbc5998c3917fa2ebc5f2802b17954e0e49a8dd6a67f09ec2b9867b198a40a423580131f62158408986410aa61cd43c687a728e64cfc13e86e105f651ba99fc27b0ae6190c01289e6a053))) (q (q (ReplayFast.packedGroup 6 0x5a4a045549861a0ed2a9fc2c1076154de28586549cd7194c7358658aa573bec19b5145801a451222ad2d3080a1152125c37703e6092aa75cdd32a6d535e719950ca4eb38bc5444083861249d203ec08300fa2d3c25084e2a98b4b4c86854c1842e03ea98dc8d100261c6498d549f8e3214a458754698a422d5aa09c16900c1432e187941321960022a32c8d1219a14843ef543d91a21c642949141269e00aa866c301219a01829f4c8d1113a1914a3c53e786ba38ea9b6c8d126d94dbe2d888d1028a0c3ca098d7f076e1aec13880089ea71c6c1868f52a6db2d5c7b6852125a54ce61879412908321042548746a5f7103c20690c2a51b1c64294943ca4f70c0490d90d0a34f01fc040842ea18b002486251698abe1d1a89dd0d11f564dba868c8d107620ebc09e90d0a23f1a445f78bb316f21a6c88f8bea962f1c6458b50d184d60182277c0e509de4caa85fc8d1198a4bba719c5210ab1382e14991a69be72354a324127824e3d6a0c0c18102b305640de4d7997463aac5df4caf81760412642ceef05ba42fc5544b29a6722df43098bfe94df34e4a9e44d598ce3924637449980be4bea121d2e727e6536a093d469024e4cc2108c24314dd049e9ca8127120e44acaac916926464db2093c27d272a049c403870d0e7e084424c84d507b629be0fc8cc521b513564038c8504870a7c403870d03e24564290922c824f4e540938b29048631c424c8be1042231a409382650ed22fe41f78eef154e2aa45568e9f1e0e259472481fd05fe13543d481f7157251842d8950119ba354438794be89ab2fe463b939504fa1da43db8bab05ba21c443b87e30b0a32141dc9159085210b433f8559069e0d740cb88ef0a3a34245c6894d03e20c84311811d01ae29ba121c12709324e5413e82ff165213541b381f7064e536c1f191591afa19fc39f889d0e1e1c44a4a94bf0a32090c6a890d106212ca617f836507b60c8c3998a1583f2331447a44d5824e0bfc9ca876909aa2a9c5568db112ca2854392881b0e6625f490b834f06d217c445b4a15842212649ca8c85077222a45cd8c2117a22ca45f444d58932084413288a917a23bbc5f4443394c23c1c3df827b98de313c821886e824f08441328499272a09f43b484d518d231dc5f0843318e22f1c1fc87a91946303c55c8aa7154a2aa474f89ab14c23c1c13d8749041a43b424d849f041e049c3f18d7d1e6e1efc34085930a1626cea528c52824f07dc63b8b6716562bbc318873f113e4aec0468957142a144c3df87eb024e0e5c1dc927b19091356108826509324e5413e876913661ea40fb8caf0fc635f440d868107c642bc26a945d12760ddc0ad92171142195c3488fdf1fb62aa478388a90f8713dc43744d584ca1f0c5538e9f115230746108bd117fe2edc5f494bd0e8e3cdc1aa84d515f932be0fb873f113e32bc1bb8df2995f07dc39f87110e1e09943e18aa7154a273c74f89ab190a0ee44548c1d0e8e1d244548bd117fe2edc5f48b4b15a22a247a3849b093e0d54954808d02ee3352642c8f5215e19ec4a649b38422099424c876911522f445db8b9b183a26cc534cea11d5526ce1328ca3251a2eda448cbdf19462f123e1cf4527cd126610893951af21f8c40387251afa206c3998265027a1a041ea90af060248744f3914f076a0f9c21e93e904ae2534443800b0d621954285849918d231c4685853b0f85221e03a86b3192912661328499154a29843e193d0893351d424c953c8a77299455444998d220f9c7cd8d6a84234e5413e88111af20844386873f03f207c4662922d2982436a108d39522d220446bc8aa30f421e8c3b484991152307429d8c85042220ec60f42118ed21e8c3d08aa311220cb48b4881110b6236413e871f2a7e22dc1a794d71a1207e466288ef11ea221c8ac85332276142c1088ba706be2fd2108c9c7154e2a9474f8a610e921efc3e2828504ba097c3fe8a69136608441af94c517dd271ea7a8eef290a1a6c5f54891972a2f34a4f92728a7754ac29d883b174e2f0c5fa8e33112238d465788b68a773d145538e9f277e1d2224cd39522d220446bc8aa30f421e8c13e876915de2cac5b38c6917c22eac6078bf918e2314ca7583ef1076342c5538aab155a26e44e78e9f148e259471a827b1c92446c5e3849b03fa0bfc64294d7138e38dc24c834f0d222e34046803d1c7606944ab828b077a14ec4b94c859c163212a9fca8b1506335c69c8eef29ea2fbc348869b138e2faaa95d2251d424f9a8b4c8110cf645a2a92c70d0a524ad471f95178cba057c8b250d59d562eaa705c5eb0b62540470590d526b61c3c38880e5282953660fb870d228e1cfa684c2ff0e7e0c9c387871129b1271e2d895011a12271aa8ac7331012485aa78c733101245949789453816e0caa10ecac329e20874a2955118bd213be27785e2a1ab1abc705c5eb0b624e3486a85e3168a382c329865d0cfa3fd2a80c5b11e3953f69768ef71459286e9048ef714fd165e11b8a1b0b2d53c60eb8ac28b2f138427185390b2d537e61a85ef1845535e17f85b11e3a1c3c388872929b24d42a4fca831a722a2c66b8bcf17b62f7441d8e55130623ec24a8bd30d2216c44e38f1c84fb1cc413e5477a08a0824528c3f914a14ac647f88fb256220c4a90547584ca23f2a37d54d18fd51ae6088bff0cde30129c2c3a70a46) (ReplayFast.packedGroup 6 0x16c40db8127274a1e9c3d295d30ed23214739d3cf04ca4c2c55f9097272e125487d8e730fce3aec66b8e9f155229d47a295be9ce739cc5ee530ba742099487d930b284e1f9c13288ad261b2edc27b8f36a61722b460f50fb98de2ea45e290fb1121321609395f3274a1e9c3d295d306d60bfc85c87d5156e07e491180e51bfa32149e74dfda1720bfc1b585b1157e185ca0b930d26160c92642c127274a1e94a9287692ba6049c9d287a50f4e06dc1b595f304ca57c49d082ff21722adc91180e5006a1f540fc8729065a172413e8631115a30645e88c1f173637f427b8c85007a183c5f48ca5092a57d617f836b0b62178423b88b90a461474994806125e23da42294ca5994a1d1aaf9c1b7024e4e943d387a52ba61da4af98c79184a30dc6088c8118e6517c9de85ef0942296c4c085d1017657d45e495971e6a52ec5c755f586d60bfc9dc9223120e578455b55f3836e049c9d287a52ba61da4af993cf2be2242ca2555f3a79e54947cb95f112160bfc456951b17a2307c60a83e707de4ee4250914317d202ec0fe80590bd64582af8c8ad1841575655b92229f2f4f3c7f595431f2e54964568bfe9f2f1f9c13288ad18323e5c60a53b99a06360c0fe83e728a232da7f5d03518664b3c9dc41b7824e4e943d387a504fa574c3b4821d220e3fac7a78c79186e30445d68c811792459441884a10412523c3a6952b22ba2e3c0db8c54a20f1c3446885b12b9e549421c88a30c3e4d4c70e85e89fd7049cae993a5043a1e9c3d2827d1e9e202c8b28feb235638fc0db91072a5a4bdc1bd9514a20f049c3d2827d1e9e45940db821d0f4e441c48595d4abdf0decaf6c303156d441e5ef8c33175230349d58bc5171608241fc952a836f0e0431280b7036e4d827f5d3a52ba6049c13e8f4f0e664594404821d0f4e1e943b493a12baa31ec61c8c13175e315c5e58feb0b260dec9789107065602dc5c855d5824e08743d2944b915a525c9e64f4f8e1a234439f944b03f207c491685271e9e4fec77b806e9e9f215c7a753d79d3e260c60a528da06a2f7c6198c0d178a31441fc8d60843b1c3446887a704fa0dac17f8f1d2a2a16e42db873f043a07c432747d586d657523e8d4bf163d0e7e2418c1285331ed42d881270c36178425984b7073a54449eb88d12bae3c7c4519291251a08a4a5f87d10faa0e7c20882cb05fa0a6414d8328abd718846c655e985fe234410e8d032286063c9f18414924730644918c20ab170024ac555e798422e6c5db915117d1579634d87ecabc73a9419b552b9e6a031c1ab952b145d5786312901a8bfb17bc2fe8b7cabbf06ec31281212472063c22955dd839e00da6b0c4a11ac1576e4578bd0abb30bfc9949498ab9f16c4ae785e2abaf0dac78f82ff281e228c9118719297d526ea4d883b1531575685c8e82aba7557c0935497a92e2f42ae8c6170b621b24ae7c5e1168a4a42ae6cc0b1076304a3d7c7af18c5572e60f883b184d57264e78e9f2b91565e5f18c11175a2fecacb8bc8ab93260c13755c797d22ffc5db95971735571640d867f11dd4a4632992910cb94366300859318d220ac5b38b2b15de30d44c184a114b63a7c7898963148e29d434e869909c621dc8768289222a0b5486c86dc84d33314322880f04d1570e52f8a70ab83331447381f90e7d56fe5ed8bdf17ba20acadecbdf172a39c45e655b591ea35f439995b4ab77319cadccbf7178a38d45d455b798ca2fd45e18e35174d522e009948b20cd56d60ad8328ab67313c0d28b88a8c307dca305229985a30cc9148c2f105630caad7cc1b2b5e3072ad8c0750022148c0a3865cab5f20ac91455ad853e0574030528daa224a340718fc8a51b4a3401a9510ab5722746628645161d4ebe66288eb03e6536a739ce73275d56a62bf857b08ee01c2ad3d1650f8e19f409b86549e670274799865d0a92195aa8bce3f1ff2545aad2c2931969545e2948e3f2a2e4c6aac7c89f0e520c8a7a7c70d2b1e3d3aad1c527161d56862538cdaab3f06140c781208fe3002400587f1142556761bb81e9065545b61bb916ca6cb14849b2559b85da113aaccc05d0aae39aa5a3cb4718d1565e25095959c6a336478853398b724ce28a0c70d2281564e2a4865cab234efc1988bb6ab1f2cfc39f558d82e626a25a3ce35178d01f65ae807d168d562e005800d14255626ac18c06ab0f3fe431e557d97e2312c6168bbf2afa2e12ac2cbfb18aa2f2461b957d171d560e62c8d8f185956065ed8bd31b1e2f3aabfcc1d182a260c5ff557d834a0402abdc26b2af13cf644e81451e7a36faabccf4f113e0eda58bc5b7162d55de55389cf1d2527ce4f98d0a998732a434088cd198623ca308c55f2251182e308860b183155d61358dbe854b331447382ed08a1092e1bb83db0cfe33140f982ed04964f4c1918303045a0b1415f845111ce0a927dcc13d1f724332ab9c37707b6331434093ef83e64fbaa6ec93b1cb95216a6e94848997146428e84caaadf55bc47a557186020f446e0956fa6ea02dc654556787ce2d6aab1c5b105fe415c71b90490d721aec18851f5919a47d48cb555d8b0a21daaadd2f1089d4b962db85b925c9555613981e0a7f331e45fd93f917c53da60b0816306490e767b4839caaa719e42cf86feaa9f22ac61b4803900651a2aa6c1fb03aa0744a32488391e6220c47a54098cba)) (q (ReplayFast.packedGroup 6 0x586e0c281c2ac33390c5c14e29a97a2edc5f48b7d06a6306460a8be9176e2df47148db51c85409e4a08625204d390e1a98e42ac2f031c1049160ac2b0bcc1298255039e08b416382c511261bec22b56139bfa30728b5c65d1ff21524951916b0d1d57965f494bd2bca2edab08c773180d583e7a68c1aac1b186c59d85e29cb7396c5e855adabd60c9419393f32b59582e14f8060a937249ca4d51e785fe16e42db91e72bba39e2af5c09702b602e22c6c36b118e186caf545638712231a1fecbaf204a2e4a156c1a51fc227b45218aa71c7610bc2b186dd07fa3d141dd83bd055a163465d55eb85fe0c940b480b900224cac0728853098e340c16280750829396e6128c27297a2e6c5be8be92b2236d472d55e586a638a2aedcc25184e2e6c60a8b7d2bca2fa2ad7d5db17b1550e4578bbea93b1dec5d14659a782527214ccc4d125e2fca0dbc127036e233414c9543126619ec72e95c511de201c6be815d02c6325432c856f0e09550e0db88cd024e0a643d28feb2b9e22e4aa9552581ca488aa3fceeb09421a6c79883ef17dd3fae3d288cd0dc21e7c49087a704fa1da468495991fd64ecca429521174a31345f9904105ba51faa42c2651242550ca928aa72aa23d14a425599900e3d3aabfd5532b8223acac75553919a42bcae291589a131e9c13e88cd06d60bfcafd85b90b6e503417f81f1156e4bfc68480b71af9102e66286810cfe0dcc9c18d5305da0a9422c840b037d4fbe5ff8c1518324574abf4ff58c4e406a26acc271832246c5f44299836e049c3b494d71fea135414c87b127de541c72bd5fd27fe092c72b42998532541a7facff52a0f3074a70c8af18b1535e46689330cf6397447791590a961544a7095989caf395c49094d684970dfc4669383126a369cab9824b198a34dc08b92a0a7ff4ffc8fa909d120e24cc81a94d7180e318c9c08eeb1859535e8588831273a2f4c5e7954117ad4e76418939d1e894ffeafe9600a7df049c1bf87b1036e2334af395cf0cfe1a04662861f22b24fba972c93323e93fd6093829906fe1ec40db95fd0ed2541c7fa84d529ae4244499867b2bc24b946d95091a82e395c49090b121224ffcaa954d789aa0a647fa8127036e541c3d891f5120e24cc81a94d7180e318ca448c4b1ac230b2a6bc1b7024e47d449987b10ed242c4a6b955397a62f445e78bd71e571a6c79554d7a3ea24cc4839507106242449ffceef273b2a9c74f92eb915e55fa914c8cd29ad42464188be717d655045f744d5824e06dcafe84d518b93fd617f81270f6206dc46685b12b9e25f445c91f51b66374c33f8681198a07cc9ff44d5824e06dcafe88af18410a6609381b72bfa23343da829909aa580488f9229124242442d895110c364a442f0846d0aee14b402e867f1fea35aa914c9330c423974aa99158a23f57f44669383126a0dec6ef83db1b4e33149758dad85424a846d6832289ab0a6409381b72bfa1ed4a8389c7223e248408484d4a23f0bfc093836b036e57f43da88cd0b6225f43ea95112522075423a87d0938f24ccaf54109abfa505ca8387b50ed2582c9ce80f3138e544cafe92eb0f6a189c17f836b0ed23bbc5538aa51552351474f8a611e0e1d1c3a4849503fa340c05d8a2902122e6c5d090ab1739042605d876905ba39c443b87e30b0a00942808109064a23ac8ac85590a161f94ad792292156312a514cc1f186242ac62749c7865a2ff45f58be917de2fd488f89c70bda4ee455380bb14514e769ce960b97a62f945ec8b9517ae2f745e6869b05ba1f947c2539dac12582cb068c632912312c5c2939d1ddd583685883ef2c1a313c7acc7e51eb158361f78eef15522ab478389651ce24b7c3f28b88ac132fc48a1c8af17d1135609381b72a0e0bfc14c95fd0f6a1da45ef8c7b18422fdc63782651dde2a9c6a28e9f09aa39540fe84951a0649dc8a1818f2c1216c430d85e0ac1302ec61980eb21564bac4998c50aa0f0bfc1b588cd270624d46d38557242e0a846624299824e06dcafe829923ea427448388bb12665804af49091a1222f945ec8b951762541c5e65091ac0e1da484896092c172e6c4578ba2ac1358144578c272a0e2edab03cc4b18ae2e845de950717dd58166319381177e0824b01c3511d4d42465fe8beb17662e5c8488fe10d36082492e55e9a13a47d4afe88cd05fe575c44e85b90b6e57a48c8880d195223a490b8325039e02dc8f35601984257fe4578c5cabfb23344988d0d198a205aafdc7a706d6504478e41b7836e57e663595f7915a3072926c3e72499479643f8cd923c91c0e4a0862503760e1c3818075247157d620482f6abe733042e355e78b62195c3298b451211574e71f85b10ca6228c5a2871b0bd24cac01a55c998f220c464054ad98ba20c463141478cba2c3c051814700ea52b2adfc557104d549674f95c910fd1afe38886bea84f52dc631541784ca20ac63a54118e521c94684530b85fe01cc20582272285251660f894517fd45465d08bbd22a22fba6fed5e717a132160059410928b30644a28c14836f049c9d287a72ba61da40db95f3190a32046fe950527422afc9cb4dfd990a3204ae98c791062049c9d287a7175a1e946088c252be609f43b4836b05fe42e43ea8b8f156e1ca40fc803d0c12488c0728a7d1bfa4e8462a8593194a1254afa8bfb290e4e749fc4c85abe6) (ReplayFast.packedGroup 6 0x12542f088bd0c36010c13781f304a14fbe4578b84a6d7099460e8c1f1836400c3b587e51a86186c9864f2f91d61a0432f8933126a241c46688b32a2657c4797826526f24daca8b93eeabe30dac17f91e711460c946e980b8aa2f545cae8c8af1859545e7a28aab148e2a9c74f8d45139e545c5f795a1ac322ef2a8bc69b21563e8480b86d70b9a0cbc2c5948d034a39d45d9548d970e2dd45c2876b2b421d229f7d379183230545f48b7d183e1a6c75c8b30a6d731445fb8b8b259e3ae4777532d8c3e231a444c021036e535c93c80212aa606dc3698888a24322bc6315107983a309cae58c1b0eda4fba444c0211eba06dc731911f12423dc488388c10c3637344578888a1f731ec633826521f5441e7b893a31f0322bc5f88ba32c0a31727b8d003184d112649888cd215e204422488ef0e1e331414f829b19664dac44a4f5dabfa00822d3c8cd0cfe1a046628ded11e20a6c44a8aa10b4d3cbe5e88bd717a62f345f28b7723322ec2224c8cd2b8a2044508409f9f023052010c1b7274a00842d8809f212e185c6ab84951182231c2f18907127a0d3c05d836b06fe1124468870d2ba20e744514449aa0609942248f45154e273c812951888932f6c5e68bdf17622e541fa82090eea3cba04fc44906f6027a3eacc19121a309a04fcf5d129611247ae88bd120e48541b58021274a06dc04f87d517c62fec640948d1d4a590204fc5b111a2545c04f4e5b9cb630627aec44906fe0dac01081b71182186c7ae91211ee2441c635963d2855441e7ae912108920dfc1b588ad2c253dc6224836b004216c49d288d1220d3d7601093a5036e230430d844906fe0dacb1589270faa31ac739cc1128561dec5d647d588920dac1bf8381069e57dc0e9d5f1115a396a04fc5b10bc6234438687ff11461cec04f81d30c7d112601085b1274a06dc4638eb51186187c021890724323d7449f932d279e39cc6358c79182231cc3b9964505fe11249dc87d52a4a176c01a81f90896590c39c8f7108ed59168b5942a9ce757dc9968e732be322b460c532d80424e940db88c31eba24fc75a85b111a24f5c883d5172bce383c8834e7380424e940db88c31eba24fc90c88c70c3e3ad402185eb0b624f3c1328e7305fe1124911963d2a4a176c01a844b2be222b49965643a88212249788061064a056c0b48654a65b2df45ff8c1f173613dc3f38e8914ea29cc79c8a61265a41fa224c1f729b6112412a4e73918624fc463861f1d6a010c8b58e732c7b58f43bd8773175158f66068775173145ae90c81f704aa0944173822c9ebb00849d281b71186241c463861f1d6a010c2f585b1129658acb1e8be318d631545fd8c81171e30449c781a51dde2a9c4e7964105fe56b48b5889725661f547ae8bacac8331aca4d963f979238d45d6563d836e4e940108eb51186252cb158907118e187c021963b915a27cab1ccbbd1c6a2e827aec1e30ef60d7401e808893e72f4460e8c1917d22df46138c1f2b960efc1f78eef034a27cc556835d12ca2e6c2168ab783ee3d72010c1b700422adcb1bc9411a5158d62a58738ac67307460a8c2716fa2edca4b8bff17364efc250952a956f06dc9d2802106f6486455b93a12c6a31ac6128c55186e31e464093c12b9217b447d8eeb154e30446a2808b017658dc5e48d2b05fe58cc6c15637984a31542f68e75221a2e3ab1ac1b7274a008455b88ad1f8f0dec9d09219183a306460a8c2718421a6c41888fb154e35148f28bff1f8e546469582ff010a4de42e780bb1ac658ce911945f886e512e0fb94da9f8f443460a93791f8d4f5e468870d1e3948660f89218a3cb20c43b993d6956f06dc6878020887f10fc1294499985e30cc5ce877523c900869d281b7004212645f18c6b186e2fec6408ab72b924e5c7778aa7139e3a7ca1b8bc906d60bfc93c8ee123ce231cad686210de6195c468945ea86f390c71a8b8f175a18946a14ab797f630dc635893d156e49e49278c1100862f245c7949b083a2eb26cec6251b39126601093a5036e50dca25836b05fe49e477091e7118e56b431086f30caa195ca20889711a212647b88738a8974e940109437272e22b49e7944b183a37f4b18c6211b4550de0db893d156e49e49278043293650dcae3d2790086526c4568c1d2b8e3052a4dc1f706fe486412a825105d208b2927c62507022322770c625249d056638281590ca936761c488c8956f24f457c4021a74a36745f18c6b184a315461b8bfb0bda249c64093c1290e43fc6b08aa71822273c6a285cd094e12a40108ee1179100866ce8c5518d630dc6408bfb124e2f8c9e090ff154e351404580bb184a17b4a438d6118224e940db836b05fe02146c18d0323ce2adcad6802122d6225c9594ee196d62cbc5798ae91dc22e3c1a7910c9b3b57dc6ce9035124e526cb188bd117ae53b45e98be5179e2f7c34d918aa937367481a93a5036e58acb188bd717a62f9434d949b1a225602b18cd9d115a58be4939035183230545f48c2717fe58b61f78d60ac57234438687ff2c531ce439d944103f207c4916562783e233d2b12d4b9167e1f7a6cec1b7274a22b46ce516ba2d6195a6cecd9d2c47189c4dd4d9d924e309c60a8c1917a22fa41f78da51556291c34d93791c522df4aed836b05fe479c0d295ad25661b5c44b8d9cac430e04886561fa0021b72b0ec70f0e71)))) (q (q (q (ReplayFast.packedGroup 6 0x2b484e94d7124222242d891f505f63c7c55a95cf0bd6187c45e8e6b2bce197c66288eb11ce051c795922909962f445e68b77179e2f644fb81a50906164c182806689970084056909d036e3d74a6b892105f622242d888cd1e3e47d455a95cf117a39acaf38cc511d6239c0a38f2b2452197c265861f0bd64fdc8ae9016a4533134b038a7903e60c14191515dabce197cae788bd0c3e17ac8ae8bf318123164a7e8b870906164c44f81a500cf019c6a3515d8b6206dc4188f45154e2aac55689cf1d3e291c4b288af17e257c45c25017983a30645f48b7d09ee20c40d286dd1bb63bba795c021015a06dc7ae82fb2c0139ae8fa85b1119a0bfcaeb93af2ba52ad62d8861b0bc6231c94892151f4e388428441478b62233438c8e3f0a524c6c4be8681028d222601080ad119a06dc80b90912a0e3d7401080ad213a24842659017156a06dc466909123ea3cac444838122ba581417f95e91c7e55bc24788e922b20f8c91485211cd601d42d6515da13a248455a8f2b229a1dcc9ff514d980e1db49ce48899eba0084056909d1242132c80b8ab5036e233484888b311122f72795cbd117ae2f4c5e78f2b17b12ad681a8ab518cd424638688072c51405e0db9623036e008405682fb099642747ae88b326f258044448bdd17b62f5c5e98bcd16ee2ec4418869b1efe49025eed37912424fdc2c693e527322f045538d4529a522260db8021015a0bec8fa88cd06d60bfc8f395e9275e35ac32995eb0a424564192458d90624de47a28aa7139e2a4cae888311e8a2aac5238aa71a8a273c2c68b792c922eca2c6c9cf2b42351474f89cf10621a6c85590170b9a0cbc254948d1c86550a265c0ad004206dc613912105f72334386880704221cea056c1b7015a2acc05680f30b1a00844448933126a241c7ae81b709960dd446385eb0c4e00fc5ee82fb2a0d13464578c1c85f72ad417d84d097bb0bfc466921929a207dc91180d7006a112c2db8f1c85f7441cae88ab505f609947778aa71d3e45345b08c070ed6424255acc5117be30cc5fb962d181913465eb8bd317ba4ed45e742fb97de2faca17915d17cd00fe61c8c6d16662dbc63a8bfd18ae31ec609882b0ee612845b0859323ba329474f86990d3a29d417d82dd05aa00fa265c0ad0b1a00844448933126a241c7ae81b70702132c1328ab517b62b945908b5d183a31345f98c2f18ce53a49cc8c6517823d142f68aa7154a2aac6a289ab148e42ac2e691eb23d2033c06694e124324bb46b58125072e0e641dd825d04be128e4b984d10946255a55ac0ad07022ad48868ab5036e00847ae8889120e24d449980ad09960e042c694d103ee58f4a4254d1919a51fc32994410e7a1d0444f881b242d51fe44e85b719e94a363f18f552a193e561c091e5221a2ffa55ac1b700423d744448907126a24cc05684cb1f2a0e0455a4f9587023de494644cb870230e46368c7518ae4e6c63d882b2a26132c53a90a103ee588460987730942164c17d8f951949428663693b30eea2eba265c3811d3e2d848868c12815b163401088cd2c3202b42d88d6b0ca65834265809d08963c72265c5e3214217a2056d6190b1a008444489331eba06dc05688cd06d60bfc8f388c71ad6194c78e95eb1f4e507419281f70e5e456426592129a6b07dc91140ad804222244998f5d015a58445f240adac3216340108889126624d44838f5d27ee02b49f28aa7155a35144b2902128fe2fac6158b7f1a6a4b7c1dc8b9d03ee0dfcb21547f9eba00844448933120e24d49fb80ad27ca2a9c6a29021139e2a4c556896526f258642c681b728fe24cc49a8bb3177a2dd496f869b17265914a68547f9a8a273c4998935120e59245c3947f2c8d592672180c721562fbab23c93516f22dec71a8b732c8b07dc1bf96431f6723a47d99158ac870c8c19588a12c8357ac6b55021a6f230cc5c592cf204102b69bc8c39184e2bdc5998b9117fa315c63d8bcb034a390c1a989d3139e26644c08a4713da040473a842b085e170c056869d07760b54b0f56198b1a008446696190b6235ac32995eb2c1a0dac17f940f283a25f40f484750e3958362d8960d2bcd58662c68021119a58641b582ff23ce35ac32988a32bd611d438e81d5064d58660108889126624d44838f5d2a260994b088f45154e273c54988af17e22efc5c28e43185958469bc8bd717a62f7c5bb8bb117ba1a6c7bf8b309a6b2fac6158bb916fe0d4c71d4a93982a2fa45be8e43176d16360108889126624d44838f5d036e331447588e70b1a0e04b02932d152607e469a873a95272a4cad75605870223ac66293af05fe231c191832503da3cbe086922295270e04a89960104ca3d145538e9f152653841c095132c022ad67bc8ab50ed6584255ace5729092a4e60e8c1b220e400c6f281f3008a2ad22c6c8890042239c4758cc50cfe24cc7ae88cd036e16340fc873b0e82227444f870f27860c8c194848d008e22f4af5865d1f4e28842bb85068b1b222401088eb198a197c49989351eba06dc79785b10b1a2a4cad7536b915e2f62549c9072a2609949fb8f45154e273c74f960126d65384afb96050c0218145498b84ac0b57dcb029613915e2fc2b02c9071e8a2ab44b28aab148e2a9c74f89cf2be24fbaafbc8af189557c648381a525be1b742c98a931746301ca8bc61b1a852a4e6f28a9303fa) (ReplayFast.packedGroup 6 0x8142514a4d983a57f4084c8ad18d502c6010869101622f4c5e88bd7179a29340848bdf125e3ec45f28e9b1062360c05d9033215529365e98bd117ae17b45e68b41158a00843488bb102122f7c4978be510620fd44818aa71a8a3a7c8558e752b0217345bb84a9094e366c66d8b950eea1d222c6c7e529dd04265e895fd23a102c6010869101623a3c7d889211d3616340848c3917d630cc1b592691b060fbc87f883103fa06447e48aa7248a3a7c61687490ed21dcc3ba9279243230045ce894b280237ea084c0211f623a6c7478fcd12422f74526836b24d2360c113800f03b6075c70f8e0d016e04346c688c7129634248a08108949b3a3c0108fb11d362f74490869106e6020c9348d8303fa02ec0c88fc92802293462b8bef07de43fc9228aa7189635147e985eb0b9d293605d89210d2217b42e78a2b1a8a335c553950b115a32046fd8c130ee629326fdc8cd03223ec47e485791f1a366c9d789670cb52f764908bf718a231ec6c183ef1b4a02ec4f9caa71a8a42aa2c6c0b11d1e2484010869113e6163461c8beb18662ee49588aa7139e38d45ce824d1bf62f746cd8e568b1b02c474780210d2216347a68c5717de2ef46288ba11fee580a7a6c58d004202c474789f3202e248434885ed1e9a3fac17d8f8121424ac42fa90b5154e2aac55689cf1a8a3a7c523896504de56dc85585cd16aa0cbc25391d72c4245328ebcb97232e2eca8a6cd3d24a24f7a7c0cc7b2b723a949584f4d8b1a02c47478f808b1b02c474789f30b1a09361bf80211f623fac0fb9219045a09348eb82f906460a7444f8ed68b1b00840588e8f13e62484aff858d1cae1dcc8a68c128b1b366c2c6912093e73a3c0108691129627cc7a683810c4e23243d293a49f1b0dfc7c65525970a2efc7cace751d16390a747c0212bfa3ec474d89271f2a360c05d88ad186e315464094871d1e022a7cac9270d2227cc7a68d9b115a32045fd8bc9175a3d0c7528e349e9b405c49388ad186e315464085f5182127ce9bc88ad186e32045fd8bc91dce2e3a121d597186d02c6010869117d23ec426a8c2721fe2a9c05895fd184247945ff8e9b0486306c7f589f306d60bfc04292691b06486411381f7248527ce4e78f951525090e7d88e9b18422fa461383ef09aa1a44922824303fa49a2121cbe9184e0fbc610869109aa491438f90ff154e47945ff8bdd1b364efa058cbe9184e008434884d521fe2a9c61280b112963084b0791e517fe1e9493c8f951c5102c626a8c1900423d3460d879f04861c34b1587ff00ce1ce439d8ed70d86122c24381f103f2576c0c8818700da01841c0862701620472121c79f184a135460c952506d6231cb17910d2bb627cc0fb84fb048632caa92cc2517d2309c34884d521fe2a9c4e78e29176e38d45cd8d9b2c5d53be3b58f4914a63aaaa69c3850f622322a68c6ef24713c0e4188f02a99748bc54954b18c4216945738047246950461749410a91b224c71e888ca3a322b45f14d558cb635548e851b5870e189c8da544780120034a234d9b8c4e01143d890090d8606440c38d9aa90b0024006800b146551e61c48ec4a88f002c54454239056307a917c7b1245d1126498879f08922302a0bc5510b5550463d6888ca197233458042ad88360ab27dcc8d11f713dde46a90ca95333ddc54c440b8cf6102a390c60f0e41479e2d891e6a6c3003ca0b4fff8e4e50426e3c30f26c101fe35d8ffe803301fc00c46138c26371a6bbc7891aed23964728f92a5271e84949529d87b24a728f5c91723d54ed646a9422a6d3235499c528f860a4ed28cbc775281544f642d928e9c2f232c8cb4d53861644f2686c9371a1a3be440b4b0192762c0470b8d52a4a30ccc06780cd26d13ee67dc8060a19705148654d858c4e3612205c9350815358679095fa8beb17d46b0411391aa044a486c8d324a11fb648687ec92d323444b452ab86a24aaa390c92f0e41462e300918aa16b12a485a45a78cf6169aa0bc30b2a4950463859410a80f0d94aec42a5919655ba0f3c04f0549020604081e69abf0bfc6af5361913e54ba2b0c3010ac1445600694b08033006488a4dc78f12371a6bbc6131aed480e139920291db44349b048e591da239282dc91720b5415649f9054a573017c95c529d80b64a728f5c5ed23d5453e180914e8fe300343f853ff8d66569a9fbd5c12aa508464688210a7d71014ab244b1a80212c2015c8d50055433e02f90cea76b0174a654fa383263e8a9cec5b729dd07ae00981eaa5df234c977458f8efa163a944c01325111d464868750a01f19848074e99871a3a621cec8a107394bfe1b49562a5bb2344ad152c18bde363a94cc8d32ae909a64658268a52f232cad5528f8e86505a92ac8d328f1433646a90cc991b22746464cdf919e337a914d447225d47be18192dca3b3232c92a50ef8e1643ba89cc711227147562fa92c0a2bb233494b514191964a62853c44123a90ac611182b0a02f0e349fb4ffb919a57126dfc8d51b7d1b8646686e09edb234c7b64f5d91a64a3a795c89d1ff539ae1b294069b8315f49f54ab586064bfa444c8cf1b810f7e49d83de8bbb17748f7483f88ce4762027c2a3009d06de65c896f193606dc4a74835900e429a265c69d033a1b5a0dbc83504161d220a3c83f041e1d22056c69b1edd019e3ff9140804306dc01088cd1eba)) (q (ReplayFast.packedGroup 6 0x18ac87b81f703f21cbc023922312ce112c2b0863d24363f942d08502a1ef487484dc813091632ca32cc79f06d64864126870f113a0c0432c81f721ee488a32cd43310261e7c1b5921927e232cc05985531daa5122126c36b060223548a68a5921ea488c2db8034843b019c91988b301164b244a5821d049a426c9d18aed0cb230645f48c21183e2e6c612869b0fce1dd485bc2dd1f092bb65fe8c8118f631d45e58baf287244f4529c775232e294c73846599296093484d865917de2ef41fa8d3d15d9426e1bf909a8cb31a6caa88aa71a8a093432c509ba16e230a32cc69b26f2546432c8e7521362de2126c94b07023c9c9de88ad183a2514610421da4f21da43d2824c80cf48cc459808b25920c0446a870d043a50343cf8067215e1ffc9a7873b03e207e4a2b927b243601849e384171f5e01b42dc80b51eed515e24585210912154c7178a8114f229fc5248a33145a0fd42fa540d9166022c18092c9199e5032576cc571fee2e0c57693e4a86f22b45fd543387023e3a73dc70d11aa202429094b912d23b0ca398e7b0cba05145a4514d8f4e0dfc959509b8bda1a6c76788ad171d3e3e180921b243a0c940fc80b700c13c9e3d28f8e8cb317b44a58f270cde2fecae493c1229a2a9c6a28d010cb2426c5c7542d87023e3aa06c8d51e02395ca194ccf8e1a0c040f88273199e202c40490cc843b1c341b593d721ea395c8f3821d0f3e1ffc90c8ed7281908764a5821d0da54b2618088d52aa60f4492392c926ee239c33f8681198a515c68c921d0b7205146df88bb13ce098c9efd42d0e814dde1e888d5111235f440d881d027a43344f3914f04da105c0c9807519294b2692383d1060223541b58d0924320c8ca2b8d7d027a453a923c8d50e1a201ca2b873f004a1cea1d9c6490765471e3b991c6937f40d404293788d9f197c214842f07721b3c4df88f4a227444c36e5237a2a609da919c927089224821f8c3f105aa10ba8b5c59322d5169e2d39200a3cb0c1c1a251d197920214608516b99f221da8a6cc81278248ca8a5cc13010a2f2a88fc4a70e8d3f5e2508fd6a1ef035c22550af8f3e02c27fdc831184d3fae53b886e9e1f21c478784309f9b42bc7e3cffb259921ae155886b193605d436d4f978ce206860d086d69f030b6c3fa8e4c9ccf0c1c7334f7991aa23bc91b88f08ac7189c3d885629e9b14a40154f3b8a521f82781cff92b7d3a3e18383471e760d3272bc719248d388e3d58f789c3f002400694ae9bf714a4139806c919318843d288c89aab092c9d24b5d8bde3032565c37b128244dc17f9329068a1bac56594f68487090c5e895af1682474248fc3511339090e48f8b41048657e25a0c9332aa5090e9e780210d22090c9cb950b154e351474f8b4106d625545ae8d3525822b9269ac8ad18213186a20896896bb30546108f0317fd2d0612180210d224f3c9cb950b154e273c5a08b5d15c92f763d38ed696bb4e5ca858aa71a8a273c96088ad2a322fec60887a5286d2d066128a931bfa1894574c7a71a85090e01086b1127a1e7c927927915d2571c021949b04852ba649e86210b4a232490a923492ab1884589491faa0e0084348891f274a2334afe867b126623bc4798e171dca45642a8951304ca2ba44aa95d095d32334499867b11e645646718e1700421acc1b595e123ce35524aad017120a2a9c6a292c1115e301c3108d372295247e010869117d230546138c1b07de4e9446695fd0cf624cc4778c2123ea1f8c48c883122663c2c7118aa709422e6c4e78bff1cee532a045c08b18fe30d46348c2317c2321c4aa891f216a53940938c531eb64e5455183db05f631dc638953d1dd62a9c60789cf1a8a3a7c85580bb15d20bfc1b28323243234d2574cc690b9a129c5b38aef178e0fe473a919719b60cc45c68bab069e01148b5491f98fe314c48f8917154631da564c1f70f521cf490c92b3090e4b224aac08b17c230d45fc8c7f024e53946348c23190e556485a83ef299243fc55389cf1a8a173425389cb05fe125462990ab01762aac52388ad18fa3d6caa9894d10222b2450a871112aa0da49114955990e314c5c6862d008e06944aa4a159022233439d929314292b26aa988cd275e07dc7d988f493970fbc6118c6916ce2bbc5e38b4715d249445d58b8d069e01147ad822d83ee486411644a3900e084417d827d0e7d08b612a8251057208b214cc1a506a6390c4e5810081631c3487b408b811602c2066d24d11fd022e0458c1d04960422045c24b1642092c52693a100421a44066829918aa320463c95c911f62a9c6a28e9f011602ec6c18d0307ce07f4922874918c21dd4251945f17590a66456824b2c1e0a647e340cd849629349d080210d222b2461b8c2518aa2bcc5b58c8118f257245e4948f0bda23ec2fa90b5154e30446a28e9f011639d42e680cf019a2e3c2538cd51b361d243ba8bac95934ddc526824b274a22b412593a11832309c6108bb71f8e2b243d28aa723ca2ffa590d1d117a12b964568c36949b092c94393a484971b84125911e894749e414cc7690f4a0874126cf97277902c6010869101622c846268c1d15ca2d746178bdb17e617b45268c6705323ec46368e9b115a0fbc87f8c6b154e2aac55689cf1a8a291c4b290ab0b9a47ac8f480bb1b062f0406780cd115e31641268ba506a24b2c84783310776) (ReplayFast.packedGroup 6 0x362a886c3072172037c1ba90490d7236549114cc399863de27e8c035006e0d22576c61f0b6242e406f8e5f0d723b6c2f243b38766495201fcaed1fa230b401f824b2a9d434622c8407235d3f46576803f0dc25472576c03f1aaa00fc943803f06f622cc0458301078a0c947ea81f903e23d5c37088d527423f442b095eb15da307460c8c21183e2e6c10e8c270eea021434d93bf12bd2bb601f86e11166022c7ab8fd503e207e41bd8301078a0c947e888d50ac20514af588ad274231ac6128c5515e632049e08b6b18f231cc5d68a7d0bda3bac85a8aed0eea116c8e88cdb12bd3f461e2830111aa0f24868806110a2101c20281691fa2441e79288ad288d3f4629394010cb53dc61c3862a95db497c7b743c987922bb273dc13d22c92bb638688090a4239eca00896895cb0e1c88643c9901251a2033c70d11aa100c18383711cae43d46c48345006a3e1c9b683c922c900fe01f8c1500ce2b92213c1f72785019e01f8c151166022c96495d0807f019c01f95fd274900fe03393a500ce00fc459808b07a247bc5768921084e3dc2576c03f1166022c1e891ef084e1a2c4908067060223541b58de706460c948f381ed03a2073c66290cd16b60ed468188890a960f9c6ca864b017604342a88d9b118e160c7e88769092a17445158d4519ae2a9c5768c6d18f63aec63a4aed84ca4d8c9c0876f273100fe033803f2749211e5768c6c80a70c841da403f9242109c03388b301160c0446a83d1108e374c01f9275027a34647058b5b07ce366c9d88067084e248401f88b301160c044238dd307a2235493a813d1a32382c5ad83e71b3607ec15088890c86197c0a1871d08e211d4345836b2446103405d8fc90b0616140294d9b97d2306c6108c27183e3d645cd405392423f446cd88af00a53f4649085ed27362fbc6258c51189e3d645d04d9b8b9e351452186d52bed00fe2138067108e1c74459808b07a2248418088d506fe4f0c19281f3198a15849da95eb0d223ec46cd80f31fa240d401f8b5b04ca0f9c4818aa71a8a56244579106908f22cc0458301108e16e497148479166022c490842700ce211c9098f719ee24ec64579264a6cb3134b038c50a4cb316462e8c6317461dd4932536384ca240a93ac3010ac20ed402f805b1c160e82909c30111aa0dac52c92230b6e1f42423c8b301160f4418088d506fe4f0c19281f3198a3f942b088890aaa152c0a195eb0aa2211c32992131da9211e459808b028616dc9fd92ed0c960054509876b0ac64ec2401c30111aa1c6c139884726c621140058143076a200c90d4f3d828a227446a8f3d256a1972924c92711f548ce20780e11b05109e21395fd00ce4e9206ac0b301aa029a423c84704e24d8a7dcc37f0f624c3a213c0671166022c213889d0e321c6c7d193a49f57382c0fd829f1b7d3e8e18083d11f464a647d5803700de01b401a92489f473314444880d1f71109e459808b00ce109c7d193a49fd354246404fa384e6003c18088d507a22d6c8f783b5027a32a468c94712a99109e459808b060223543278fe924ea109c1918329070257ac1da8ec104d609c420b923300ea01b47d18857016a4d94030442791aa486c1e68521246645e42dc814519d219742138968a4eb22cc045830111aa49d40fd8e0b05420a7ca3883aea4eb22cc045830111aa0dfc0f9923322f216e40a28ce928ca49d421386c312d23ebc95ac521243533a641395bf19d149d60a285b90602235497793690cba0e6c2909413064948ce29485b71d86209cadf85551c7e438c909cfef0d853b0e2db85291d864ad4a5c94731ea13fa646a83010c9e0f447f48ae306460e04af592e31cae279c2dc93fb00da105a7f4c8d50602193c7f481fb054251c47d54fe987a20c0446a837f03e60c946629571111257ac4068fb913ce16dc9fd8fa3082d193e87a8e57006e193a529c8131ea91686388870f23ee005451b8a7d13fa2a042d08a2c928b01744a249618e761cf42aa83a1128b016c41246598b7216dc00a8a37241229f44fe94fd1502168641587e714a5087660e8c21128a3092084c70d060207c4aaa40679166022c964830111aa48cc033821d0f3e196408493790b42258444e870f0e223fa40a2863d22a620540fc8ff9079a3e8ca3e92289fd31c4438791f7149228c453e8a7915021a6c544866f1d9d18f618088d50c7a05147f48561063a029a4b0c30111aa43dc4b0801303e233dc02e9463079e04f48668ec104da105c03a852d27b5258687b89611fc943de02d81f919ed3f9690d88d500c204f42b045a18212019c10e879f1166022c96488d5243245dc02f8961113a1c3c463862b21ee122c2d081f724263f9431e803892c3204c39c896124e945de180921b243a0c940fc95eb0ac1258640991768213019c10e86590f3e22cc0458381286648644098109183a30645f48c27183e2edc4b08aa71d3e49d43a081f72c424efc5ff84a11b7149d62a384890aa649d2084c8b301164b2408488ad1901042610e88b301161e7c1c080670cb24b249198301118e58842f593bd021234d64568c5482131a6ca0681090d3634d45fa8b97278e2f9a69ac3f50bea34d2a06cbc317822e4c5da93c790761dec81753bd8f3e07dca4d811724fd45de39c85470912154c71791768cb31e7c459808b060223541b59219118e093444e870f0cb2))) (q (q (ReplayFast.packedGroup 6 0x180424185931e723c1c52386db09ca32ac7c0801881b31da42d88ac5292e306c6108bb709ee2f444188f370fc63c2c01284950bca2c5c06c8a88958b57fc3dc876910624dac7a18aa915563c1c52388af22622b845df8c070c02164c65591e91e6e0a2482f87fa842f2b1410b81db004200fc584861f0bb24e9417f836b2ba92c2610b8eae958b085c4a5833d2749085e01f85b1119a085c684861b1aa20bfc1b58e8319d225f49b0940f03aa4c12146cac516122e545bb877505ba39c496f81a50c0a3e5c43b828d07ef0fdc8004d518c364bfa684c03f03b6008435d86b91a121764384c7091a05342610b836b19d21ed44634ce986d634244634caf979e47245ca4217807e076c01086bb0d72085c53cc5d91aa21c261888d82861703ec987421786e6076c18588cd007e008435d8691124216c403f8fd3118e231410b95130ed20994a83953d154e3a7c3a384950bca039406f93af05fe50ec45181e90e3a1c2423a865a8edb0dcc7af430b919a00fc2d882130616575a1a5c37526590c2e466803f03b6008435d86b906e61db42ec94c106920d2c44f83090616105416082c91e7601ba3b6c373007e076c46680210b6201fc10b8f1f05fe354472b80e51fa1084e2d893d683b7248401f85b111aa33a40ed82130bd6187c30d93cf274a1db453c83010d7e228c2d08acf0d224ac45538aa915563a7c7838a47194a4fd49b9936d27ba4f3c65293f526e645bc9d68c0b034a307460f84f727793296b1e8c67174a1e1c6044c0ba2de4fd43379398959f235401f85b12b0e579a53cc1db274a252c1bf8ec48edb0c1c01f82130c36187c2f581db129633a42d88e5f0e1e1c4453c80e5067a0dac911433d86e63b12109c1db04264e9219ccb3b04f7197480886568427084c67481db12962354490803f0b62230446287690f4a1e9c1a793cf04f61a449b18aa715522ab474f8f0712ca4fd49ee937326da0fd418086bf1a6e228c9d6870f0e524d6c0d294bf22c509ee01f88c10f4a23542d885e10bc62d1432e8d371675084e75781db99d22354490803f0b624b24a7581db2a26084c01f861b2a0e187c2f5827b0d224d8c5558a470ed9084e4908ce9259200fc2d888d529d6076c30d95132a0e187c2f5868b060e499c1098dcd18162b3cb0986910d72176419c833d12be07f41a68d95081a3196ab6871c959f00fc2d882652a0e22bc5674c4f87ce342a605c3071b360f9c1e8940f171357ac1d84acf9b9a2fc46258c5d17462e14603803d034a0d742c991c9194a29d424a8995195e17a23b6c339228616344578c1918422df427b81a52779163662795b320861b6a19ccbf11896317462d8b85180e06942c993bc84f700fc30d861f0bd616c446a94eb2bce197c3408cc504f602e424a833884f716bc132827b228613443b687471b8616343b7c3f50a2516beaa18bb68b1b313cad990430db909ee1328c5917e231745df8c0707ea1dcc13d43398c3e17a4074818f219d084e2d8926706e61f0c109833908671ae435d85d901f6399a109c61b0bb63b6c2388e67042601c219cc3730f8616c493383070c3e186c02188d50bd2039c7e482610a3211d496680710426077c98783b5117219246d942618ca6160c33f85ae83b733a496488d5124200fc2d8826103b6163434886bb01d2179424a8a1724ca10cc1329363154e2aa474f8f070ede2fcc19c8c64942f2484a89826526c62a9c74f8d4313831da43a395068b1b16c42f18fa3167603a432e8d6b00ea40420edd2c919d21a2c01f858d03b601fc1b589c088d714142358f1a938310348f282bf16b51c863f188e921490cf66278c6f18162e243908ba685fb37346258c5d18b6301c5d18e6d1d8e47220edc5b124ce0c1c46a938d08e23fb40ed81df067a12dc6ca8df3075e0a6c17e433d8b62178c18388d50f6a484c46088c711d60cf41d7458d807e16c493392c919d224841b988c70ed21f0c03f938d092a11c47f6808307ce163460e8c270a26307a2c6c9210b1a448203fc6b90d76002c03f47c3860e10347a0458d84ca16c49c6849508e23fb404183e7115e09ea289d4511ca909ee62c8c5b1e5a3952130d2c919d2248401f8261183a2fa460d8c21184e307cae587e50ed609ec5db900307ea0e24a33932d15521ec478387c284f7443485c80df15da0dd435d8f3e84c333a4964803f04c2443413d443398da2ff463d8bcb175e31d489e858c8673319c5d287e51e9109ee49093b084c333a496488d5071a248401f85b10c620e2499687690f622bb489082652c260c041e88de726ea228c9e18fed16ca02dc0f9845b017633147f2915d111214cc34887e326c610cc5538aa51552273c5308f0704f61f04aa183f52bfe21c443782db0aba144c50b89c104c20ce2219c26526c62a942198aa894f3248451b8a79002a29245408a2d00e201bc0368a3114662b3c0d285930d224ef636d8ddb1edd4d8e9b1952126c63dbca9d53999d524df4604536d97e62e5c9e28bf4a16f2f0c5d98bc5216e2e4a93ac73911ea1224966525f8d0233146be81f50e753e8e2d885e10bc611b46bfcb3b0cb933a646a803f0b620c0478f8f011146395c7d1917926de051479e8d7f0d76497c00491c104e236fc90d83cd0a4233a43ed525f881a103c88a52138b6217845a28652a35f0c3c072840d081e03ec1a44d8b81be) (ReplayFast.packedGroup 6 0x77c18088a30e3a4e924c6c30111aa346409e83fc8e3b0e04180861b11aa16c438686bf0e1e0ce4a0a86b90d76051400483fd24360c6c84d44758e2201421fed53f0769077e01f81db0c3649b403d41db80f634d49e7807b1a6a0ff46dc803f03b6014c2d888d50602228c4938e5b159e077c348898d154e2aac74f8a472ac232346a841df807e16c446a94eb00a60c044518d352bce11247fc84750e3a07540ef8e79219a22f445f85570a9e36ce44a888b057a0bd223ac47508e210ca6a8cdb3180d2b3e72d870f0e222b3c348898d154e2aac74f8a471aa22fcc5d98be7172e1dec9b64d519b8632366e98c8d183a307c5cd8d51176d374e6268ba10ef6378a646c90d0cde374c36b81a52b662e1c6a88b74959f1c44387803f159e00e46464dc39466370c3488ace9cb731ac5fd8bad18224e3c6398bc90ef63aac1fa945087fb00fc03d8d3507fa4e926feceb911fd37ce95a87da9ba72e4c78a8b729b873014a358bb516f6243478a4db9807e01ec69a861f0702557c4634db3981257345cc92611769014e2d888d50602228c886836b26c23a0c0ea8fd10e1e503c70595eb00a535fe3878711151135463bd90449a6b24c47bc92010d0237b20edc03f00f61eb4a8b81da99d3039c7e44c619fda03a47b544338b62242432e41db83b601ec3d684332749169e18690ea886724c42d3407f86e61f0c03f83730f8610ca50dc9312461076e01f8d5103b52636aa2952111fd0ce62d885e10bc63e8c25b8338921b24345ff860516f52436300860f16f911262d885e10bc62d146bf43fd91aa16c438690af0ffe51049a7890d0cba196cab68e0e851b34d460c41db80f6112401f81db0f5a0364021949a842f07f485141db91aa16c418383731cbe1f0c38787111fa205140728853014e103c8d792290d72502203dc1db042e01ec6d9828d26ca0ff45f2898f18da2ff463d8bcb175e2e44a2d8e3487fb01ec10b828d1b66076c0108691124233a45538aad139e25947968df31bf90a3603d821703b62484146950318f6370c850428d80f636cc0238217007e076c01086bb0d721a444908ce9154e2aa45558aad139e3a7c7838a4712ca3cb46fe83fd0c363ad43d2834f1182252c17d828d1fc256dcac891d7054e12542898db90eea2dcc7fb858d8c0a069436d886d085d0a9e28385050a9a16aa146c83117a226345eb8bcd054e0a321fec21703b62484010869119d22a9c4e7807b04de329401f8db315523c1c55689651d3e37f4418858d069e286c1fe827d1ba6396c74387e31e9e318250dc1db00f636cc49080210d22085c6748aad12ca37f42c6834f10622a9c4e7826f194a00fc5548f070d7216c42eb88bd2aa6396c74387e3143631864569504943732944688f1f0e1a318450d4e87ab7a21bc2c9915118a90ff6418826f194a24842d888c112960bec9ee92252b6e471c72a91d705ba12541fe4dfd989a2fcca748ba525be2e1a2c6cdb3007e076c10b807b124200843488ce9154e273c5548f072bda09bc6528aab148e3a7c2d888310b1a09f46e9894b118a175c50d9505115a37f250dc8d10e1a2c5c7a788a314361f8c18295bd13fa38d45404dd384fa20c41378ca5124216c4aa9959911724f7491295b7238e39548eb82dd092a34f41fece8707f916366528921118e230c2f5894b05f616349ee91d70b261b6c8e481a516e536ce6d98dd3184e58848904dd39b6600fc30f807b042e076c0108691124233a455389cf1ba60e044638f0b1e5b56ec5ef4f0b99d22ab44b28aa7139e16c47858df3906237cc79688af1d5d3cb6a4b8c1b277e4912785cbf329d22e945e08bdb06a20b74812842f0176065c2f284f302413abe5f88bbf1c6a2e8a6f9cbcd172a2f649308bb09ba758846d9c03f0c3e01ec10b81db124236cca818c7b21420e0446387b51b871c342514db380f600fc6d987b5156536ce10b81db00f62484010869119d22a9c4e7826f15523c1c74f8ca500923f9c01f861f08221aec2d88d370702252c46388cd04fa1afcacc957f21f61a2c13293dd0b2621bc43b87e3059a23d4a8683e307c215640e0948b024652fc090407b807e01ec6a8c61b1b453426199902529cd33a6a5a8f432952240a2d7c7b101b30e24996407b842e01ec06c804313824e9206cc94b28f24e9203dc21700f62c2456281db00421a4410b807b01b217ac5849513124216bc4578c1d292e2fa46108b7d09ee20c448181a51f8116be62c94ad18ba16bc5c24b098086270250bcbe916fa0d4c5db49c18f4e0dfc11640d980f6085c01f81db00421aec34885b101b22ba450b84950bca03a470e8dd312f916362c68bf481b323340ed80d9158a076c46680d900f6008410b86911242544c4e08be918422df45db84f717fe2f440d28fd90c1e3f024e0c9c117e652cc6338c09170e069455586010b264cba4e0d5ff10624fbc30288af0b5f2fc460394b7034a164c7e040d98f4e424203dc1db0042085c3488921007e16c430f8389265a3f4c3b480d92a264d8c2d78265154e541c74f89c1092a179405d8b0900f657da584cc1b1842307c5e887e5261901ee49096132bfe09949b18aa71556291c5548f07139e4dac81288af180e18042c9807b238d036646688d9045e24842d88f1f2a260364562d5f718310366b04876901b2307462c94b318ce30245538aa91556)) (q (ReplayFast.packedGroup 6 0xf2403389411f7a01243818069114253141f38407080a4c448fc948515f643148af91ec8aa338fc897870d169239ec32a451d87921c3446a867d23564594135947124aa19242b944c9807e10fe33c867d23560eae0fc83a0868346ac97741b1807e074c9d2803f03a64e5c28e843f007e06c48d5851d03a64e5c46a93690c8211d42a28550836300fc0e9851d272e10fc2d4851d0d1606c401f81d303de228444e914d279e4e5c72d951f272e54641fa951a8547235432a9153076e510413681d10016482c28c882483df16dc26488a1225e235401f856f027a19441d5864f06821664030848d04ce07bc1d782a32415193e4509499208e0dd44b343ab8b6e50041d5456f914244bc46a803f0caa454c1db944f04da07440eb800b1d1e51fc8f2856f01d6043c8c145a9a25e147401f81d3272e235423a85a914b21514387864d87ce176651b8a33002a28b45488a4909421dcc28945a98a3a235423a912f007e074c9cb85518aa21c3c77f4551946e28cc00a8a2d15222a045248a7f09421dcc3b7454588ea0c1c52c870f08964d0a28ec03f03a62354386851d0cfa46ac8b293e924aa09aca3884750a4e1924294957926d201bc42b451d8e1a00fc8978e3f00d2147409e865122ca2d2228ec03f00d20f2471f912f0e1a06c432a8527088e49ec20b8ccf27f5111e45088d5088e365432744479eba0eae01a904680d338fc897870d11aa535432b92ef08ea3c041d5880b00de01a2125c73d05421ce20d8c03f03a606c49d2421384ca28220d8c03f03a6084c9cb81b10496111c21f814311aa4da407681950dea549c32b888728821474450854b00da0edc0e8920a888f0bcc667806d0b720c3c780443b85e6050c9b48f5d00d90bce03980751e99092e01f81d3042606c49cb824b05e610ec21fc3e72a3510ee0e98213028623549b485a101da06540d78759114216dc1db915300da46ac03081d12a4e152c7d242f3828601d446a87a711820bb437c867923562abc0fa80ed28fe065432e843b0a5a1c3c39e42ed82862354a938657110e510444e9634849701d40398857028623541e4824b035e06148b2957b00c106c601f81d3272e18940d8824b04fa012417683812b3d0bb601f862504fa06c40a181d311aa4da40ca85a10eb222848a991ab29c61c042a2888684fb0e247e9424b80ea01cc42b814311aa1c341e485a90e0219f48d5916504d651c4abc421382862354183840f076e454c9b491ab276a01b40eb926883a72354499867b1cba3de403583d5259a154467187050dfe549c31281bc80ff011424a82a6807f00fc12593a4807f01ec01f821300f601fc55181d32749079e4ef8bd883a701ec943807f80f6355403f81d3007e0084348807b0dc209f40f38c0a84fb01ec01f807f00421aec35c85b106e20bb49b094070e121c3c2ec85df1e3a231c326827d08ed0bb61b88fd31f7a1e9c30f85d900862d34a7b80fb087d074e01f807b213a074c9d2821386f63ad20e9c07b213a4e9403f803f14f2234401f85b10e1a228c0e9807b00fe008435d86b904260dec78f830505e609f47a791650e660f641958169292a14a4037841905d90bce01f807b00fe008484e88d10b621c3445182f3060a3c7c1bd86b9118e175c223806f0a522c5c4b484890e6e4bc419592212929111e35d86b9220d0bce1bd932d04fa53c47a7421380f600fc0f3c3851fa6187c58441d380f64274468803f00fe008435d86b90b620dc40e9821303ce575a109c8d1222a102442990e122f2395c38c85291d863c0ca87805d00b6209a0e9c213007d01fe01f82f30d761ae40e9824b00fe01ec9d2861b11aa16c475a847515ca1e9463088c1061e0514004840b888e0ff2179c03f03a6186c12582f300fe235403d840b0671074e03d807f03a6092c179871d0d22302c49f88d5007e16c465d8301078a0dec9f588a31bce319265dc07b00fe074c12582f30e3a1a449438c0ba74232949e7953d154e2aa45558e9f1e0e291c9ee93f526e6302c99f48e595c22c745ac8cba8e3b092c46a803f00fe579c7fc82f300f616c49d284750e3a1c3c291814526721974202854904ee4b4c6df471d8b621d622d3c5571049148e01c80350bd1102e57293a48797186c46a85b10bc2178c25b84b30b4e16c431f94bf26de10147bb42f384964e9401f85b11e090bb642b800d165a505445c84508497092c03d41d380f600fc0e98f572749079e1c2893f1ec5077e2ab873883b7235403a8073028601b401582770a9215ca0e9c385126a4e0c1e5806b20da33140f382ed21a101fe01f807f00a5020e49a88e500d501fe01f807b06e23624073840310a64794183904911aa16c403f87c3010603ec7258523097a1974329813d08161a3c2a785530aae160c58b868b127e0bcc3d6889480f7076c010869100f600fcafe871d03be4e943cf8a791566074c6268bf318da2e945c38bdb0fda31aa0e9c9271aa20d3c0e98c81159e3a946974d51808e1e7c4938eb52c7639ca646cbd72c722fba567cbe32c7e2fea53cc8d10b621e7c38687ff2c56228c39d861b06262c4a0efc71d00f657f401f87ad1a86077c1bf861b008608b49d2471d80f657f401f81db00421aec35c871d274a0bfc1b5879f2432231c2ec92228e3b1eb453c8d4283bf1eb406c41db80f6076c3d5803f0c3623542d88d35118e) (ReplayFast.packedGroup 6 0xeae01f81ef1282019c31094d311aa0c047ea83c506f64fac98188c908b20c9470581bb074357ac1da42e591aa0e820f7c03f00ce18840f7893d1b7907be01f844d0992147417281ef07564e5c10983c9915649921d5c8d5126619ec20641ef89921474172844d00ce00fc0f783cd128a0f2490d882507560a5c6df43c9807e019c22684c90a3a0b940f7845504264e5c3d283e70c42167c24584ff092a0f221e6c1ef272e1e9418088d50ba6227438885a12c4225540a2863d079a07e41fe93de88ab4e5c42343c984ca51d45538e9f115a30749df874e85cb00fc0d983c908aa176490d882700b64a6417245d991aa19e429095271c5e470420b8cf3058245e438c87e088ab0f2418088d508aa1c6c38c9179028a3cf435886b3222a47041608df307f90f2638683c908aa202c8d590cd04e21f3ca93841688ab23549f1947108aa519420b91ab0b7237eca93451d889a1474176856f87a24e9228ec4c9089a00fc03381ef272e14742b745d38e761ce40f881f909163f922d4c7c118dd16665fa8ba70ae71dd4738456f8f4a0c0446a803f2c4225542b7800f0b7205148a9863c8adf00fc0f7830111aa1684451865903e22582109d39718d6320463c8bfb175a2f2463982131d42465a28ec3c924f5132601f80670c42271c1b58b132749115646a93e328e2105c8d586b325dd113601f963100cd10fe5d98919178910765f58bb31a022de220cc70f0e2201c21ebc4b1090e01c21d0c30f1b8907be33d81ee85e708240acc8312145019e01f806702b229341214159807e019c49e88d502b20c047ea83c506f60c941d08403250e0f5c02195eb076a382c3d682f287af409c28e87ad00910e861e28ca708a606ecaf542e99b920ba460342cb84ae0b2a178c93d05e246ac382844d11850bce49e83852c2a2b9a0acc067007e47140ac93a485db0c0446a8ec1075e04f40a28e0b1a310ba6a4e8c5885cb0a841d0429185ea0a4414d83ae83eb46ac9da41b191aa098ca02865682c7168c378888682b300fc033893d0f3e06c40ac86b10d66058c0fa82ed05ca470415d82c11be2223440a90cc85cb2354172813d2bd6208486780610b46365c6f842e586023b041db921b056e37c20fac03f05d2019a0b1c067007e06c449e879f1b3a2c220acc1b100ce00fc8e2893d05ca056403b859d082e4da4174843f11aa1c140c081bd0cae058c7cd4159807e019c1728159036247140fa82e905da0bcc33c867d23562abc1d542f3927a44bc179898d03e207e41eb4263a25e09b413183d7a76a01ba179d21b079e168c7c842ed95be4c44a428afb23f247b420e90c485d31e7c49e924e83eb00fc0ac879f11aa24f46ce8043220e0ba46f881f50cfa04f464a41f585d21e7c4108061282207d475b824e82b324f485787ff288250f4707848d0b461bfc312815885cb1e7c01f91c5127a01d403988c105ca0bb442c867d0de2208444542e5a15e0bcc21d94411c1e4f6a0d8c0670f3e00fc49e927880cf00fc033802104861ac43598acb1aaa00fc121837b1282008435986b10d221b842b980432bda27040d893ed115a58ca0d8c8d10e1a06c417283d705764f8c22c81b922c90f5e386845308a206e415e82b722ca1f62172c41910ae2cb422841b18e1a234497883d70a4220249164067807e019c35886b30362250426486e50cf219ec8d5910705ca1152264c03f0362250403593a5007e06c44a080670d621acc26488d50ade15cc9f586b30d621a44ab4800900164c44a428afb23f247b400a85d3146d15ce81383870376189491c87a7009115be01f81b1128223541e492d306023f541bd8f5727d607e49818551864a01842a2c16108b114764a083872bbd13264a0913708060dc4375845723ca0ae4a7b41b1807e06c433d93a5007e06c403386790c861acc35888d509920c0490d83fd0011111e312918f0f6a23020d8c1b1274a00fc46a8933081b0f444794307986624645f542a3981a24645f3424d860e0dcc7338311068d06ce4998cc2836300fc0f780670d661a440d981b1284a0f241808ccf24f63c049fd8416836306cc01f81ef272e019c35986b111aa06c4126840d054638bc93c94411ac110362db85b90bba4e741f38d950bb10a8e18388a30e1e11d4206424d807e019c15181b30dd20dacaf68e83118e1ca4126440d8c9a1512151c373067a1ba47e941b18e1a06c20d9c03f00ce1acc312827d009206cc69b838129a107be46a89331f8e23ca0d9c6250d661ac446a901b06ea1bbc09080d708963f2452c840d21c24fea0d8c03f00ce1acc35888d5060e296487a8e570c96111a033c03f03a6019c9d2406984961ce42a5806080cf019c01f81b1128223547de804900d219e40d984030e060decaf69176836700fc03491ab0cfa19e40e99369075501a601f81b112823ef4652804900ce074c897806907ce101c20184050e0606ccaf781ee836744bc46a84750ca6419ca2a4069a25e00fc0d889411f7a3294033868b03a6235403481b308ea194c3ac850b0e1e47dc51b8a7d002a28b452489fd10561f9c82291350f7d06ce01f912f00921c0c07681b3194a22840f782a32bd60dec55a41ef8b6e4bb49048a8914662a444fe8a31094217bcb0b4069a25e235418383710a8a07bc8f28d890b6e01b40eb87dc80cf00fc0e993a5007e06c428e85510a4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169c9d2878d0e761ce424784650aa6371c01c92d3147901560d8802100a2020c9b4843b05c63c0c31e80550f321772171c08311aa1e3431e880922ca531409e91df11421f3c32e40838106098e49a8d7a8363014446a8021225e07bc0d886490c9e548c13181132749098e46a864f225e00843c683ab079a57747c383c90e7a122c96941ef80421c2c1c441b180a244bc46a802103de22842db82632a4606c43cc847510aa0b0c8d141b180a2044c13182e3103e07bc2db912f0b5a13140d842e3804207bc2db912f04c6014408983d684c707bc0288113225e008421d85d903bf16dc01093fb00722c8c0ef85d283df014489788d50042195c0a181ef288a54c413188d5276a0f1c91541ef91aa195c0a18051022644bc0108e3f25de0f1c7b6803700722c8c037876303bf50642d04113926a01aa028c8d50042077c0f785b10962044c9b48f031ea2124c1718b5100a10b8e01081ef0b62044c9b4849303be23547a884b11e060ecc028c0511ff2548c99d84770a921a3c8ef82e304ed0ece9b485b108760154130c00d0016148a089c02103de12c42d881df11aa19fc9668113098617842f4861b1e2e124c13041138cfe16c40898713155e124a089ccc50cfe16c446a83b324ce25f4557830d1b8e10cc99d81130992123a258c8d50b6244bc32b843309271c5438b85228867228c52c830d05db4cec48441ef91aa00840f782ed113e1c5438b8071028a4ce4897915319890bb60f7807700ea077c46a802105da1e6425c89d50aea124c21993690962004c6778e05253512c6a008f51096110ce24988d50865124e0f7802100ee01d4176879913aa15d425c81df11aa44bc327807119de4a6c248855511124e92176c1ef03be0bb49d282618042194403b807511aa19fc66284930c82228c186830f1b8e56a425f906704c119465a883b31e050bb60f788d50c9e0bb40ef93a48c9f01dc03a85b720ce194a176c1ef225e077c03883d123de0bb2326cbb9177a1a6c85b42fda7020bf2324d12f109a38fc7a980708c7b4da421d8055001a002c01c85d283df077c0f793a48bbb00342d0448f8ec61d7c1638854836323540108dc72a46123c451841910aa06c41318f2b027a19441d785592c1517667a9884f0015174e99b94c28b431314a61884f220d14764568f2483df077c01081ef09e31c4c1c4867f155e11221c4c021225e11220f7c3890cfe077c0f792cd05d913266628641076611dc3248cdf08e321541ff4455905a307a1d1d0a918ad0e26010912f074611c43cc8389114216dca91845508eb23543b0821f03ae54e4961447180420e8c8978759114216dc26295230832115642a826316b5106646a87672986075ca9c41ef83be00843cd81ef0832227438a87170e26115433f8e050b562abc01c80330a05115646a912f0ca6512401c80331f4e140a20cc1ef00421e6c46a8455198a190445183b31b8e12d420c8763043200aa1d9c67f259a331434088d5195209ac1d9445580421e6c89783a3071216dca9182150ec221540399186889b231c27882528713235445186531ad60e246e343a391aa1134450913b101a148447a83a30ca9113646a88a3217e338440788f483df077c01081ef0e261124557867f225d112638b8715231907be01088d503de10ce66286411dfd1066662846d0c921d7c66f8854881b30b463193810b990f2e6548ed083df1e6c46a912f03de16dc3298d6b071311b40a182438ec63adc3af41ef8f36131467781ee83bf2354010870b0f1a077c2d88e5f08ea228c187852326761d8c3af8433251208642bd852910a9077e010878d0486252c9b4870b11aa0e2418088a30b6e0f5c93d83cb0916077a1ebc78d0e1625840f89522879749ec24588091c3638ca1c4c0210f1a230c68f83810c55092e38584c5071233d2121c0210f1a1c2c46a824300ea01dc1d583cd049612e49688575081a0f2c94d912f09160f5c9668f86881b1c2c92f82152805092e03b870b04960f2c1e443cd8af615dc3af43cb91aa19fc66292cd0c82296491f43c991aa44bc32985b72bba51fa1d5c7610afe1d8a125c70b11aa07ac92f9401225e35ac329813d0a4e508403442438042090c923878d0e160eac662824b0c82121c6e392e287572354126813d1afa1ce447a848b2599090e010878d04860f2492383aa879300843c6870b11aa19fc662864114b24b8c125848d274e4a221d5c70b11aa44bc126813d1afa1cec39c9275274e0e26aee8762849b195464a85472c69090e010878d0e1623540f5925f225e07bc9da881d24e907be26280370ec507b632e8145074e1064451410f8f620e247764067807e3f241264053927a1eb46ce403f86e61f0a010c03f00ce1abc30b802103a62354029894120da44dc22483cb0671014e01f80670d5e008446a85b10c2e178c84b81d3021e4e5c18088a308e207b425b8da300a607bc7f483c911aa0c044518f1f1e7a45e20f7c8d511463c0479985a083db00fc3578021060223542d890970c2e484c5a286790cfa46ac32e921b028a34640f68038821f235435785b10c2e178c84b893d254a23140f78449021e1c1c2ce8edb1dfd07be46a86af0b62425c9528b450cba24f430b8e5f15da3b6c0c0859d0e0d019e01f806703de090c4a0837b119235520f7c03f00ce07bc1d591b50f5652c4358908b20a9) (q (ReplayFast.packedGroup 6 0x9c646a884f04e21f84172852900710ae63599569001210ca0ecc2bd05721d820e9c6e70dda23020c0c2bf05861d820b1c6df0dc62302076c02b11aa008403b95330afa16043af879b02c603b49718a5903b1058e03b807511aa2284a00864b0442492a076c021005616042be8d752749014613b8dbe805700ac0e9802100a21c2c9d240518056008402880ed0f2624f4424859d079a224c445829d23561c1437f86550c4a0bc40c040ed81da004c0078021005601440b181d307ae4e920fac4551841077e7188c1482c723541338527109a4b74a0091ab0ca5014601588d50042077c3c9893d03ea0144009830d095e002c0a1827b0b6223043108163098a1d8c0eb83b5076e0614382867924350146010805103bd07d649e879311aa210c83783a5068207d42d88388874b09ac40287d88713230431084c483bf00ac07681df03a64e940158013001e074c1eb8020849b0a4477f424ba11a318a0efc0210056077c3c681d32749077e010802b03a603b40ef8389274a00840e9824d04d206142d88013001e092c9ff862116ae1cec39c8645039e1c042738762871309cc18688d503a609341348143076a06142d8801319e61d7c3b092030c8a13140e78deb0c42139c380424d887617620efc38901db00ac0e9803580420ea41d3402b91aa008401a8d350056227438b871301da051489781df0cba3fe403b85190795077e46a814503be44ba015c021006a1e4c01583a5095e093403a83ab0442073c9cf424d880e008401a8793074a004c69a802b11aa09a40a187590b62110c26293a511aa294c12681f128f61a3a221c30d0f261d8c0e781d7076a0f3c67b93a487930f246124407874a200c01a43c998aa17b461b43a5804200d4028c793074900d646a8021006a01dc028889d0e2a1c5c3898071028a44bc32e854907923fe41e5c68f04ee05ac6df43c9806a2354028889d00421c5c38a8071028a19742bb857b0e1644bc2a48713113e01dc03a802b198a4b346df8fa905263e4c20b81ed05fb1e6c3a9927683db1d9419d832280a300d401081ed00a20bf41d480210756073c7ea43b3870e2c6a133c52704cd0e2618688d5270e008217ec05103da00d403b80750056008420b822107520eaa133c84d19e501460f6830d25c60144089864703dd014601581ed00420c34971805112fa00d403b807507ce248420b822107561e6c3c6879904ce366c89088af2119099ea8989211b36584c45782fc83df0c3446a867f198a4b3413383b483db00d403b802b00420ecc20181ed0af60f342bb83fe83db00ac01a9401004207bc0f688d50ca619747fc813d028a018403883c9091212fc23b41ed91aa008429381ed07110ece015803511aa500403b807514b2105a1c4cb510a4e3c0c32941efa802235402a92e3270a01c201ac8d5004200d444e8713071207bc0a281dfab262aba01ac0350042077c1d4c78d2749077e01581df002600d40108269080e252c3ac85b111820ea4175848f0ec2131427481cf1bd64e921d4c02104d2050c18688d504e60ed495a93db009e1f7a0efc021074e077c3ac85b70b72548a0efc035075216dc2dc85b100da077a1d4c0210f321e3401a802b0796050c0a283a9076638fc7818cb4879700843cc878d006a00ac46a865d0cae15242948f030d1e4f8c0b48f7700da0ece29185a0874f00841d2c759052316dc2dc843284d3090c1888ced0ec100d601080350e1613c201ac02b11aa008402a803500260c349c3897d00a20bac1488799098a530c3b3814304d10a460158021006a2354186938700a20bac3b0831102860a42175c2c910a90a46010802b006a0c3446a826983ae0f441da41db8f7e14ec47e4051861a235494a826904e623d41da813d195100d602a805103b622842db93fb006a548c01b806d213a330c20b88bb0691076e02a805111aa4b8c52c83a71ad6197434081db2a4611b423882c9058a1d9a0edc3a5213a0f2c8a0806d238101562dc830f25c5014646a84330b6e4b8c1d983a70d0219741e5846d091d00ae46a802100a21e4c69a936900aa16c42498d2d2a6a00aa02ac0511a6a4da4010879311aa03b402a807500ee21241d589d50ebe12fc2b88071061a08540eb8f87076e04f40ed893f1126110c46141db8f260a447918821274906c69e08c55186e2fec5e491cf0b9903b638a87170e1645e202acd3526d200843c988d500aa24fc076830d095e002c0a183b11a56230c1c38445243d03b649f8d3526d200843c981b1086616dc1d98ff903b6090c00684b505d6212ca4640559a6a4da4010879311aa00ac009830d095e11d4005884302860ec41db81d103ae1d8c262805500ba05ac64a4055a4d201541c080ed038a065202ace231cf100ae69a936900421e4c46a84330b6e0ecc02a846d00561974425813d0ec21a3c15c85570a9e223a219c03700721d8a1d9c8d50ca6195c0a1824308da00e20d8d36911aa10ec31e88431f5a2544591813d27f6356202ac0210f2623543b180370b6e3bfa028c02100a2020c46a9369071201542d88efe80ab2354010805101064da41c481b100aa0ecc9d243c987120084a0095231ea20f1e25f8c9e876701dc7fc878d07560ecc2d3873b0e72073c2a9827727210ece4268f531aea12fc591438980420b8e385844880ab01540108051010623549b481b11ff2) (ReplayFast.packedGroup 6 0x11143b486910f0a1e0c37c86af0d621acc45488b5184e2fa45db8c151dce2df4a238b9b17fe086402281f706fa094237cc94d2aa51b9e35c84bb091d111638588cd0d2211146388c7f178e51bc5fc8be1105a3f7c5538aa9155a273c6a28f0712ca554c4a686ef0dd21b8c36386af0d621acc61a8e93171a17ec4ce8333019e1b9c2e694df181e1bac5d58e711cca423a375c37d15911b9e5b38b2b092a1b945d582dd02a621dc2af86568dcb1c2c3c882428bf72fe45e3870b069e0d4491c8bab0f22011477893a70485111638588cd0d22554c4a686e30d5e1ac43598e6f1fbe2a9c55489cf1b623c1c9e888a917d22edc60a944717a20d5454988b70bf62ffc3c7928d0f1e20b47c28e71059a2a3c0fb84448dbf3d6c7e6894d0dc64dda1cfcc27073e318a347cbe9124a3082340c1f90e7519fe0068c848cf31e4476b406582e2053c032465da23e00ba32cc00d0012002c51b465785ba0814032842e8ca31c2c9a9464f8bd6406481a464b915a124a013cc2517a22edc6108b9b077e375401388dc85e3003417846498f36398a323d43717d11916a318d18800f30545e88bb7013e001c549464393021742320c70b0f161d7a31ecbf3181247245d2460b88f2171a301c60b16fa180c5c145ff991a31322eec74718391766181897c8a4f2ef4293833284c3002413045d381664d422d3c1f71f66536a2d0c2db0fd621c22c0d00110ed00c617f80308197032c4ba457d905e40721a3c21b269100c606d8346805b00c401685d1162914e643b88750ed21e1c3f18739181e1cec24581f90a710b663f582d910e115de38587911f863bc22b8c1a516f515be67c842e820304045be453f8e16446229cccc52a19149e5eb8bbd07d22fba291c35519211466876916a89ff469c67c8cb9077610a2278c5b708da401a267c78d0e16090a264c7130f360bf2258c807106a0ea439f449397a211d67148c2488e32dcc7ca8b9288d747a42c98cab238e127c1e486da859721c43e082cd05950e2660684cf0711115627b8c20889b30546108bff22f63072224cc4d183230149608c2a887710ec32e4445843201141274443809e4ada21dc57708da09ea080c1a506a6040220ecb8716ea502c5b9419b8336400220cd50d22b24ada205c53f0a721b52203c88f056f0adc59f44058fc63b5a1ffd04d111d0d1e1b4834687af26bc64d43cb8092046a1e4c19d19f10ede1be92b280d31c2c1e68a210e72251403443a98e6200921d3d155054d0e965f98b7917d62f9c5cb830d17650e163d888c0867717e43ba8fd6861b12841048357018e46b478842fd909e47ea178c4c504850bae10d83731de63d2a172c93311810b8ea8c8a93115a2fec61b8e43171d0b0e1e6846d04850afe97293a485734c1c58f427197a62f445d88d0116ed09b620e8be884cf1f8c39c87b2806f00e401b806f08661d943898854849b0cc45e241ef8cba194c0af95b083db0e0458d41c186fe11320b1cf690381050e60c85ff1841020e5f38b9927c22dea028c8d5004200ac04187150e2e1c4c0288143032607ba0a2c5df0bae099a088c70b113a12ec30d846b0bca231c088804680a3014401080830e1634d49d240518042020c38987170e2a227c46a816300a2100c1b894fb1fa20514178405182c60084041870b0e2e01443cd81ec80a3058c01080830e261c5c38a889f0056235402886b9049a00e42eb9315028a230420588c680a309b40b1802101061c4c38b8715113e00ac46a86c31f623b542be8581028a48a43b282f1044a0e146bd8569086e3fe4028426d82c60084041870b0e2e25046bd81ed85c63eac7ea416382c607b404180210e160bf422441ed8042020c3858449028a1c4c38b889f11aa07b41fe802101061c2c2b741ed882e0bc20b1c02101061c5c38a889f113a00ac46a816303da1d6c2be803925861b0c0a285df0bae0ff4133c0a7063a231a0f6c1630042020c38587130e2e1c5444f802b11aa093403b858100e21d940a2922905e2105c10d833b1f56230c4a588eb03d9058e01080830e261c5c38a802b0d5e1ac40b184c5049b093418882eb0ec9093612692c30eca01bc15f82e4849b55ac16182e500dd058e010802b0106074c0b1870b0e261c5c38a8621118e093401c8e2f20ea4854284424d8a0e13fc0198e211c5d020e010803501061e4c68741ef80e601b418782f081db3dc446140838056020c46a81930286329c01a4083806a00ac01080830eb216dc2dc85b101da3b5413386c281db192c45088d5004225040768d7b0f1a3f541e281139c160ed2076c6b104d2090c2ec86b104e20ae2041c0350056008407680830226100c2028643288a55ac0f7857d07fe0152076c021075200ac46a802100aa511413481810eb22284a9440358056235401080350f2634d402a80ed00260c34257800b0d76050c0c98faf076e075c3b184c52436294c9d241b1879206c20d9c5cd177103b646a8021006a1e4c12640558afa16043af40358056235401080ed006a01540d98013061a4e1c4be864b04da01cc0c98f5d10aa11d48bf84188367008401a805500561d642db85b12a4606cc76a43898b9a30ca01ac0ed005623540108759114216dc2d8864b006a09b40398193076e3d740eb8855230109b6005826d076e09a41648799098a2d7a1a0c6c32676090a178d237076d))) (q (q (ReplayFast.packedGroup 6 0x30143048b8289e713cc02443d3919e0f4a3acc8cf12660f4e47888ef07a63be23aac79b11851d4e3b48dcd0c4e37d238ece711d8e3d12381c24b284d087e32a8899112e384409d8951043e10ca296c3cd0a591c065138aa50b9e3f646d290ff01762f1c1f38d6317f11b962a98688881b2c946a288a708191b7e25a84870a051aee0308d7d1ea91ae644f88a108ed1ace6128c37188e198456c46b1982a17dc60b469d8b66179234cc1f71eb50b9e63b8c69196e31c2129d2f12b36018210cc21905ce094a332d2f1269601821f5c2d107d6448a32bc70b0f1e1ce22a1c625070231ec6b790a1203624cc9e744f597fa31ec61380b701522ebc62b8657266242c4631869909ea19943378c811afa150a34cc1ed010a4282332c38118ae2ff463d80b7175e01ec3c681ed1186252c1a08d7d08f2135a32bcc272852309c890805117fa02a45d7962109eb309c62b8c490cc2402c9cd8c3918f6304c27a916708f257cc52144f598f61e1c62b8c271892402c33083c723b90af62fd873900ee0af427a888a8bf71ce4550889509eb13d4826440b9262000a0abc1f103c6106c363807b18da1da43d2879f0e66304c63d89210b260b7461381570a86181c992840b0daa1b7434881a5172217ec30f9057136a2f2c1a8918888171e7c63d82dd08361b1c49087a518261da45218a4513723c1c2a091c9172220a489e861f1196102c3eb85e10bca15e482746078d8e30e4805918a8bf7106c363892118f64c9430f8c270a863aa434885e120ae12549578bca878f0b743c3892f0d8e1c2c3c68deb0e72078c3f18e4d14ea29ec4dc8a470a823aa45c88ab320150d06466807b0e161e346f593f703e20a444518ef71e424bdc944846d078e194c87183408a87309c363865f0cc2312495f955311ea253403d870b0f1a1cec0f883150522228a26bc22f0092055c6098c270d8e106ca1484d7119a01ec385878d0e7607c40fc8291198a228c18a88f489af1b1c49794290f0e164c26b8a43148a330479c8f070b8e41fc26d91c901522e4424a8829070235d455a8c6d094244f461c88cb0e1a187c99287d7024617942f0857903061b0226bc593125e1b1c75486dd2016065c0d28b9107023af430f8bcb024604846b78351015202ec63685c7041246a200cca231a9235cc52084e500321b72269c3db126a23c21f8c93311e223bc14cc68322b1055e6098c270bd6181c304860118fe2e4462b83811a9501065e58bfd17220d4c0d280c70d8e2dbc5998af72bfa31ec49085fb00a22f9472182991f2a27344e989cf01521a6434e8a4f1332260452389ed020a17441f892df085625fc64d8baf0772055c4b6837f09fe0104195854309ae134c0f181f70e46318a2fdc051131d15fe36385c91892402c3328ece89232ff436385c900a2309c2488c49201619847678907124e248446788110005129e38688cb100e4244205857f0eaa215c5a294b888171c343eb87d908da2d14a20873f03a24cec2da935287071c348b2873f03f207c4916854900c10d6ead2931a82ab1c2c45140cf819e2a9c737826519465162067d3c91d3e22a48cb8b9a80ff01fc48e80cf18fe31dc48b891918a62fe48658f5a819f01fc48e8907264644ac7ad407f8d22033c7ad815518e231fc5e38c7d18ee20b473690cb154e314c74f8c2300fe1da41ad8c870c0a180435d86b9171a303c861840b18d2465c5d582e707050d6e03f8c2318fe31dc3488c711cda2a9c74f8d4521962f1c2fd835a870718740228383054e094c24a81fd0e9d0d6e3b48c77181e1dcc3c38c6906b62eaa03fcc2318fe31dc3488c711cda2a9c74f90cb18a62f1c25385eb190e181430086b9171a303c205812718d2465c72a807f1755129e63f8c770d2231c47368aab148e2aa47838aa71d3e351486588cd105a2f1c2538c0f0bf70f6c2fd8c69232e2eac0fb83770646227c56445fb978e1a44385878f08163ec461a956b0b9a340424a8b8d0eca0de437592190449129e6298c770b263aa4437865f0fc60f6c47a44458d72175c24741559fb63d6c067815521964e520aad3951eb6033c45481550ed21e146478b9b06b70ddc2224155819e3d6c4548c270d22307c7368aab148e2aa47838aa71b6207d45a58ad1183218c40aa8bff06b622dc64386bb0d72102ca238127183a257c0fe93bf05ce35021adcbb7069e0d6c1ac8b7d173601143d4822d088b1c2c1ed88cd1de23d5c9ae925f256641d4450949488171c2c3c786e682eb05d40b9833282ab18342c98e9d10de1b6c0aa87e90fd628ea128c40b13f5033e34880cf024e3d6c1288c7118fe2f1c63e8c7718d24d8c5538d451d3e465c5d584450ee6303c37c86af0d6230d46118d01171a188c02292350dda554a222c69118fe4d8c5538e9f139e31c46348bf928de049c28986f90d5e19ec55c8c351082129c9bb89cb17c109467ed8f5b019e4e5412887712791094634886f90d5e22a4613826526c62a9c55489cf1d3e3c1c8988ad117d22edc60e8c1507ea0d5488f884124a1033e9c593931eb61c2c34888cd0dbe11141288b2b16ce308c6388c7f178e51bc5fc882d1fbe2a9c5528aa9155a273c6a28a611e0e2594aa9894d0dde1ba436386af0d621acc61a8d01171a17ec8518333019e1b945d582dd02a614e432b88670aba1efa372c70b0dd63bc49d386e484a3) (ReplayFast.packedGroup 6 0x54aa10fc6a30b9a289c5178d4513863bec5538637043e09a45db8669179109a61fa885f066e243c83c421f97f619a45f441338266060660992f9179630e45c8898f2a5504ce09981b103022ecc4878bc8836330dc4878bea830305044878b7917ce2f345cb90172a5505066088b8f175a521ca954133aa3a546409989db154e200c69788f902820cc47a389d3130217440638b79077e2e3a0a0cb77179e2f4ca958b948267273c6a2808716ee2f3c79a8bd2810f405c198401b8e161e4c2198305229a006c0439279118203540a0862109d2407c0994141a60213140718225075504ce3c9870b08660c148a6808724f2035424a88c3069e23042f586d3003643dc687862b14a6018427484b909da42bc6f5831b01c600249908133105205041ff80bb031e3dec9e7951915322a9c4e790251641050649388990b7215840a040e383b2380206ac70b230a1902043c01b0e161e4c2198305229a43dc6878931127a0354451809b0142038c41080610e72122c2a68181105e212442584c5010d06061828df506d618ac192819324660f92071c93d12621e4c385843301aa0c1445185b90ede006c80580a10136241c8a68d0f00ba038c3208763112603bc414884b10f6089439c836b2466360c4df848d064a0f9cb1083b9279e24045558aad148e259436b813f115a2fa40d28b7c827f2e3c5d68bfb27ce2f8a071c93d12621e4c385843301aa0c1445185b90d0e006c05280a10136241c8a68d0f092a038c09f875d0326070c9bc816d079e0604193836b0281064e1c081ed02c60f2a0c0c6870e16070c9bc816d063635bc31589d504460506249814119022ff462b8bcb187215fc5c84141915a06c2071c495127a24c43c9870b0866035418288a30b721dbc00d900b014a028404d8907229a01d403984c52c424de407182251bea0dac6c184e9064a0f9c32b83b90fc64f3c47f8aa7154a351454b85cd11ba30da071c93d2c424de4498876f0d0e402c483870b0f26343c3b08d0310f641f439c84e910b2449c18d816d032e546436b8a43147e351469c826d10be4f3a06ac93d1262006c385879308660c148a690f71a1e2264071807500e6050409983ff01aa02ec0c780e1044a1d843b18829108621ec26282770e720eb4274849310b2449c1a79519279e2a6455389cf1a8a40948558bd28283038c0398075113224c400d870b0f2610cc182914d21ee208403087390916151c262906f0ec60894919814111ad038e00d870b0f2610cc182914d21ee343c077813f01c62084030873909164e9c791807705e904fe3b083ab10960022077c6411092133a071c7930e1610cc05a805d113224c400d8305229a1d74071836b0702089407780770302029c09c813b0a56235c3ff87da81c71d7405a805d113224c43858305229a1e4c87b8d0f1ade0c9490d815d2546029c071962113aa03bc16294fa81c71c2c2628dc100ee0f3432a82f511ae1ffc791401b8f261c2c21983051a5a16d477b813f01c6090c00482691d6e12ec0ec818103261f8c40888210ffe204c05a852d19fe5234483801b117a176c192815d014d006e3c98cff016a12ec75b82b103fa2acc1828d0f224e0d3c2eb80bb1676177c1d688d7043e197ca8c93cf0c8e0fd419b89cd13a6273c54b899913da469c59086b7165e30445c78c55121a006c15646b7877e23721d6c3cf0759175e2da80a70bc604ec3604193911e223449e904c81c716d43c9870b1a5a0c148a690f71a1e01cc07182f511aa07141ff90dd209a4c7209fc7930e1610cc2da8d0f0ec21d8c414884b262a038c68181c507fe208439c813f08f2064a1ffc30502663f8a0e2c6b70c2e178a09fc70b0f261ce425d8d2d15660c148a690f71a1e41346d98931027e0ffc893413f81c60c1445e85d7091a01740e28195027e56b20c9c0e30e1616d477b8ab3060a0f9c20881930316233c01a85e3014e17ac30b89270ede0a3405493cf03bb23f45538aab1982291c2e38be9182e2df40d281dc91ab038c3ae822512124d3244ac70b0f261ce442588491dae43dc2328487091200343b1804900c208946fa836b05fe3da446a8895160a039c484c1931b05235606d88d4912730ac4498bbd06d638e414641ad81b606b446ac0b702352256243862a82830bfc07081411b06029c9ed80b50aa60182449c64118ae1e4c38588871742343c5f7876303fa212c414832d07ea0d4411281f1243241f41c088111706249c06395e311f9221e6ec887b1dad219e385879308ca1ce4408828c90b3230449e8df5177a231c1c08b831856315c1bd8bef07ea0d3c483882911fa2a9c4e78cca87ff5204385907d1a5a07c418f8433108e090c00484bb109607641ff48478b6a038c87285e2905f1d8444781d9044920964fc89ff12f601342b58288903f2ef434a8bba902b03a4402c1910bc1200e7a294a911f91fd64af948324b91f761bf88c48d9b031c2fc856c88833af422090488957281c4ae91d4859f07e403041a78e7222e447b41a18936127c66941738cce0682065c59321e21b6c0b989a9034e269c65c87f5059e21e2047c5930abe1b346a286670cc633c47ee81cb050211843198cb912e6400450089570956023c06547c3a40e308a3d9cc51189a3b2c62b4783983630f43308c4a8ee322842d995dd06451dbe7cc8c4718aa1984612475b921a)) (q (ReplayFast.packedGroup 6 0xdcc7e94295809e05ac38c873f0e76154c233802500c21a3414a88cb0fbd148e291860d116d14b63a38749093e126c0178c9b025a14dc65c44ab979612ac34a84f1a07e2aaa276cbb516ea2ef43078b931a7a13a43308bb689572f045e58917106249aa19dc4ab067513a616e87730b2600f40d286dd148629144dc8f391e0e3a042718745238d137e3518eea898b320434a8c46895f56cc5fa42c5858a2e3a249c3e71d8112465f78bbd1706390c5eb42c597f60b145e44413971e2eb462a8bfb1ca230421e5cbef17420f2c5c143cf97022fb45cf83cb86ba3ca2015c02b06d60c721d7c89d0b6e0a441109022875b2c7c04a82b8866f0bfc1b58fb11d3649a46c182210fa20044706402b80560dfc18ece3901e10bc688b8bc8858b32049e082c485c732043378c26858b55dc42f42b18ebe220428340e38e2a038a000c03d034a26544e78f39020a4b2c271907f20ba02fc22e800081c711948cd402b8cbe001c00d87931a1e0ac401580f1156657f471c90c91262044c8ec8783069e17ac30d8817112e34b407188f707720f846d9858502de19846248b8117da2f545cf8c031c761e048ca41e59e7241fa0b7cbe9176e2df46138bd125b6305a071c1810fc637b471e814d01c64c8441488af17d22b445a58b1109aa2edc5cd8c2717a2305c60f94471946198c0b78aa903b6428c0f2850f23990ac6003801b158908c64578c18835b00ac07890c90bd6006cafe87931566001c6879609158a06b40d282b109aa2edc6138231182d0ac6156891b22410ab615688af18790ab60d288af177e08c4631428d971e2fec5e48c251902311c0d2860504631a5476c925a838719bcaf28b7c8057006c01593a502270c0449888cf24020f444788ded28c6057c089402b800e006c3c98d0f005607b49bc80f12bfa402c0d681c318562fbc5de8f9517ad070e0d6900b26f2070c10f81b12c11087e61688af1829070e5e98bd117622f945e68bd5123606ce3308ece83633e545db81a51f2a2f2c5dd891b1d32198476c41ada7de2df2015c01b00560e0471c93a48057001c00d862b21924e92003c01b0f26343c49e924f19fe49e473188c1118617ac310834f0056004c38a919b092a03c48e295fd0302001c09a95d1035a304c5e58413172106b68cd84950d463e746a28aa7120a20a43b081fd044a06b42c280e2835b28ac5178d731df60cc45df8b93176a2dd43c0848309bd03c600d93a480571e4c49e88c10c42398c67f8d0f01e200ac0d68717046106b63c9801b127a49e47318d0f19fe230431080f1035906be1da83af03164702078c4c5260201dc078402b8f2624f47319279003600ac0d6d19b112e34349d24101976e3054613809f182e2ac4688814080571e4c49e88c31cc6493c00d8d0f001e0c0c38b875f0ec6212475b81fd005604049d24181931e405ca54414191fa241435181b0827f2cd46144135987a04ce4578c16820303f419483e122b2168c6d940fd863a00d605c816911ed00ae4148793127a230c1a788c10bd649e467f924f0036343c43e93a5238a37b434281af0e0a1a440158bfd179630e45c88f9517c900ae0158be9176e30547738b7c80574dac80b8905154e273c043954280371e4c385801b002607c483e80350c8221ec460802b0c4233d2015c0350c821e4c00d921906d61c2c00981f120fa21ec09988c10bd620443ff8829102614b467b8381069e0c0ca31873d229a343c4498927005604d405495eb01fa04043488655201904069248aa7132a351413688ad176e040460a40fd924e2f2494593c101fa561209ac3291a4a0ee42498803155a2594456813e8267341467a4035892a04cc49e803482671c2c3c9801b03e21cf400988c109d233d2078c849264100d600d81f120fa204c408879324320e041b5870b19ee0c0c25780131a1e241c43d853f03ae37e4385873d08f233d4968802b051a4de407880351a4a04d43b7900b01520eb41f388ff154e2aac66089951a8a291c2e381b304da040413440f189262c8417189cf154e22b49e08d2e80574de46408c57179630e45c884910c95006e385879300360044099893d005637d41b582ff05d603c46ba853f23e2130423284bf044618ac024873905e206b441040f1826624f400d887b112900ae00d82b10982006c15884651de204cc38587930e7221ec29f822500e607f44108deb12621254156893d0e3e343c3a180f1224e0d3c1c0831b063e3ec40e1821f005606043258bc9028230da10fd0350d0e4f3c0b68125043d0ac638587930c82221c06a40f1826624f43c9801b055a18ac45e90351262241c008870b1a1e3bc439c80d500922084409887b016e50cc29f822500e63ec407881930236226c0cb84f10ede402c43386d7147e34e469793ce855b121c25a8ef101a909a65bf8c2b1d622faa099c70b00361e4c731927901aa11bc46184651bd60c4c45187391042204418d90af097e11b425a8495118217ac57f86d321ee18ac0998761109621f417882b1279e09a415642b18cfa322a156cc47115a305a134c8290c62235c09a8f1907ce54743518d148267006c3c98e6324f2035425a86d311822bfc315870b118611946f587391042204418d831f092a0d3c2f5871f1a1e1d0c0fe822501c61bc437d816d024a04cc01a93cf043f547410f8bbb173e2fb46018b8107ea) (ReplayFast.packedGroup 6 0xe4019804b11f61da455382a71a8a189c33f91ed1cea47e201bc799006d012e101931105ae1a6c47d8aa71d3e080c988911f0d36002c004800d024201e40258fc901f623ec85a8aa71a8a173c3a48cdb0cdd00a610193110016002400680ef002a00a457d877305ae20c4aa040298016002400680ef005227f43cd803680530b5c031803d0016002400680ef002a00e42678a130efa164c1019311024201e402580290d362cdc06580f920fe12047298aa915563c1c523828910ee43c436d82d321f903e634d877d0b26281c6b98f391a72291453a890321e20a2483d887710de32e443540cba476281c5b840638016003400480ef002a00e42678a130efa164c1019311024201e402582d70d362cdc06580632476127451f8a71140e163c87880f923920a2480940cb84064c4434d800b001a00242748039099e03bc00a8b3711f6002c004800d01de0054509877d0b26080c988812100f2012c0148aa715522aac6a28f07148e4724144907b10de43c436a80cb0fe225645588a390ced13a60058009001a00e4130c4cf2385080e0058009001a03bc00a812100722a24101861b0c3e185ca4291ed228a164c33f91f90c2a1adc28e876909d2133c3cd8a13218a120c15c907f11420c04503826113ee34e416b86911fb113a628e800b0012003454484e913fa1e9c8e144e98406185c8a2800b001a0024544802116a6198433f91f915f6185430f91ed0c365214077801502420d5c2748adf0de2015c53e46f1801a080c30b800b001203bc30d8121002a4514a4285930c2a00845a982d7166e1a546ee87508a3b1adc30a867f23f2080c30b91450c3e47b430d9485001600340048a8901de005409086f115f600845a986610df643141ab84e90a3a2b7a37dc00b001a002454486b701de00cc185851d8ad2147235bc2030016002400688bf117a1bc435b8e6313f91bc6004800b001a03bc01b46b786f62b7c1a786150406185c8a2861f23da186ca42800b001a002454480ef002a048457d802120c613a230ac2030c2e4514005800d001203bc00a891705ad080e006800900163fb42d880391f92179c3608203157e2b7a101c00d0012002c7e480fb0cde080c006800900163fb42d880391f92179c3608a8905ca1472101c2d70012002c00680ef002a2cdc01c8fc90bce1a449208aa71d3e1da4101958b0f1a1e9c57d8eab2189080e0068009001645ca077c6ff0cfe47e4988800b001a002401c80330de2521430a86b715be451454480ef0c4e1bec8f640ef801600340048a89007200cc37894850c2a45143d586b715be19fc8fc81211e36141c077858500422d4c16b86611236080c92d46ff8de25214005800d001200e401986151f9203ec67e861b00421b042f346fba3320b5a378c00b001a002454491c3001600340048a89099a00e407786b70f3e00cc33f949b0a3a1e7c49888110dda12342a6805f1b651bb639c8741112e230c18d88f08d6f0034005800900ae3c94687879f26cd19fe7e480fb1a05185631086148cdf340c53f44e3939e27b421741218b8217ac005800d001200e40198fc901f62a2427193110bda17bc2f99145290a47b430a80150cde04840cb81bb0e123ee40f68adf23f2008486282dd16a60b5c1a886a312320fd442f9031085d19be0058009001a170454484e3262217cc35b463f8d463a9a30ac7ab22ad138e30a85c1001a17ac004800b09c6241c460863f26ae19fca4287ab002a2464337467f8012002c2f5800d0c7e4d5c2e084e3120e2314460860923da0e1c56f89190dda19fa271c00d0012002c2e084e30cfe185467f86ed8f3e470a271c00d0bd600240058fed0b6218fc36085eb0b82138c337c05915bd138e2e0866f09c6521430486b7870247b2271c00d0bd6002400585c11fda16c431f9357166e216c44c86911f922d9401c803301f633f457d885711f62aa478386b711821e943d88a13222a431470985730fc61f9427146b791761bb4283466f8bd6170446286151266147230ac00d0bd600240058fed0b6214522e0c00d0016513228ac6c10c7d138e3eb865884d7016c135914088272fec5e48be31a5e359472042f1924e31543b7828c858b30dc49382c485c718546dd41c39152323c408894680570a9c2ba850680031d0ca7682e31e7226542e482f1124e1e340158ab31296424c324946b121a00047da8593184a104c5c78bad0b82439a000c90d0cde2b445888be91842070c50b8b7d13e2069422a8b9b148e03e43c38000895b0bfc959447f8cc239fc849890d0c92216c6e687430b9222bc6038c63170a2e8c2c989170d2a00f48308a43148228fc79c89c31a7241fc271863508fe11ec2b284ad1402271428a468d85fe0dec9348d6304420eb20d6c31d00560dac0d6467d85fe0c0c70e933b100919a61c082ff1d7a41240c281628cc71c2c6ba864ba5061d8a323c89f112e486c6928851076a0ff43e5933c8613324c260821b0f221c2c1d583471aa610cc1848e19227233a2306c3db102224e447845df8aa6518c34444718c1a11c42ef85f3173630748398c208bbf2e1c2ef8b728c1b2e746179073186511c67738471170e177e8398b8a8baf2f2c61c8c2717222ff45f285b78be63e520ded23500ea402437f870702ca06f22bfceb5242a421a29fcc130c1e31ec6368baf06ba13a43308c268a6f)))) (q (q (q (ReplayFast.packedGroup 6 0x19349dd8aa71d3e4df44c1887e8267036c01f830107a2233c4738051258e19140e882930012055c0b48133064a1c3c45d82459bfe1ce20abc0090172018419291a50aa622ecb0e40db82ae014406d415787a2233c47888f30aae03ec180800f026641dc030914f012e4ae2099c05b02d2469206dc3d1119e23c4479855701f60c04963829700c219140b481d1234900fe18083d1119e0e04191832500a202dc05981210526018401f88f10aae23ca01fc30107a20e0419280b30646014405b812103a200241498061119e241c4998935007e036c099900b02ae01cc13b8ca90a3e1c643eb882911f60c041e88381064a02dc02880b302420c8c0e88293119e24d401f815700e609dc65480090e320184444855300ea24c428f87d710ae098445c873912662b1418083d107020c9405b80510166048419181d10526233c49a803f02ae01cc13b8ca900121c6403088890aa601d4498851f0fae215c13088b90e72197c4998133201604d4122960084c346ec6b78e0a82af0c040a483fd082e3b02004c07100de01b4004413386020e0419280b3016e014430f813300e201b428a4133860216cc4518b650e3203740a4856081b70c041e883810646014419280b7016604840e888cf01b6292499288a30e1e544a090c30107a2233c09040db87a2309c18080db126a2ff44998c5712620c041e88381064a02cc05b80510646233c27a8baf1952222496386890aa607447058a490e1e1ce43c68156807f24c449a893306020f441c08325016602dc0288323065a0b4c0e882931fa2018401f8c2718ae31245fe8c7b0cc2036c7058baf1afa1c3c244914b0e720f1c0ab40db884e448201fc30107a20e0419280b70646014405982d3052601840e88fd1126624d4130900b120e233c09980db1c1600fc13b871919520a9428f87d710520b5c76083e712050b5e6cc803102910b4e18083d1119e2d6c1da840f0291036e18083d107020c9405980b700a20c8c4678f8f084e07c40fc8d7d1fa2222438784890a921ce43c6922301b6052476091bf07ce467c3eb413387020f440288933126a0c041918325016609848058931120e02dc0548aa7155633046a28a4702663e3cb10842703e235f44df8fd111121c3c244865f0e721e34224926f2446171c05d83890b9e3aa4600413392662b14498960107020f440288933126a0c041918325016609848058133048a04d2099c93300a21e0c099893300a21e0c49882d30cc21d4c3be856317fd0b4e34a830107a20e0419280b3016e0c8c1018931126a24cc48382d70cbe198444487e3195207d460f82f305a6476c7c28aa905ba3c1c5cd886f0ac61152179c0510cc20c041e88381064a02dc32f88891952307c49881f50166080c49a8907119e496c1fa8aa51b3629848f7872125aa453a16bc69506020f441c08325016602dc1918051040624d44998907119e091442f82d70d960f9c8d88b5b13ce270c70581491482158c0188ea317690b5e16982d704c2087a16bc695115e552a130cab30c3e0e0413042d3870230545db861f156609863348e3701be092427987710bc909165558a47154a270c18083d107020c9405b8323126224d44998907119e18dc09283b507fa3b0470581d1052609dc15280610aa6153c13086d50b260b4c313824485a711544578c0684c30e042f58245206a2acc12082491c6e567c20b4245808a49c2101c9352c11048696b8b5a8227402415340fb86020f4446788f111e6346c6be881d02be518c0f88560800b0dec5f38b7917d218241bf8b97007a0dac5d9834f04da2fac5138a2b145e031c5278d811ae6261c08180a901f6233c1e8830115c6078c0028bf7022624c46f7400597ce1e1c11e823903fa08245f9812117e2120c002909482431e3438592e3204611bc3b140fb84da28bc77d8b7917662fac0638bcd204a175a07ccbcf18022dec5ff85b7176903be6be80cb8e66514a031c8cb09a5015e2a0909920fd012e0d2860f0db900e6559861f0cd238dc06f824509e6179a01bcf8b183500ce01e859680530d648154015905615ca006c0090b81002e77c88f680130b5c005800d001200a407780151232242c56f8a7d001a002c00480568053002c004800d01de00547e48029228a018c56f82d70e1247e41fa803314fa24cc01b8a13007219248628f590cb2232c8c883f0807300340058009006e284c0149145006629f44998fc90e1247e416b806315be03bc00a8afb009620c493087dd13f900de014914500160034004803314fa24cc16b806315be3f2438491f907ea080c9888b4116a61b2c55389cf1d2647b431283811e4e347c01b948480670b5c0318adf1f921c248fc83f50016002400680ef002a00e446c8033218a0d4470f80f90cc6032a07cce1f1f921c248fc806315be236401990c505ae0fd410193110016002400680ef002a1da43c687a515f6472ca42403380c603bc006800b001200cc1bf830b0f4e45e2065c2f315f5018e031802900b2451203ccab10d4640ca01bcafb04064c440058009001a03bc00a8121006d018e005800d001200e454482d704c2012e1019311001600340048029228a1884a4280ef002a048457d80378042137c5a94029805252140058009001a03bc00a82d7006e2bec41882030d8e0b5c004800b001a03bc0149485006e2bec988869b0242) (ReplayFast.packedGroup 6 0x80e21f880283672f2c49988c5069e23043b48bb5178206cc5df879f0f4e2f145c9883103aa2ec41bd8e7f176610fc5ba8f450e3a2a9c3f189b91d3e34c488d820307e2232c5e1420395822cf43dc8b0b077a0eec3f4931e83ab233c1e98d7d0d0a0f5447941b38e3e550a0d7c6a3276d055e3c38d811ae63a047df84e082671c3440388cb11de1ce42a98a108243185c17240db919623cc3429076813b508c6104067985a2fc4a928bd8807f428463d4009813a04cc1f380db0406019c3a180510012003c49889351266241c01f830107a2233c09095eb013602d404a83b507fa062c0ab80611952222432f85490a9e4b8c3e981af0366105c03a8faf269a178c30d8eda8367233c1e8803f01b6241c499893100120144033809d040604cc1f381210152026c04a800f2bd6062c05a8ca91112197c18083b502ae01842a4854f0e864b8c3e981af06d6340caeb832303fa09046a18f610bd62b14a8981b30d2a04d20d9c8ff154e2aac6608a47036631449228c4a83671b5436b8455034a171c5c2848316f506be180874320161af49bc821f036648cc681870903fa160c24a81d50b9a289c5158d451386335c553874f0e961ecc4318135236231ea04ec0670e860144004800f01b624c449a8933007e0c041e888cf084e011c04e81af07fa3b040c590db100e1c34780800f084e089c008809b01420c9468188bb117a105c39c8075074e383a0d7c051013a036c499803f26f2019c3a1900b07a20c042138047001224c449a89070272025c0528d7d064a22241b588bb117a197c344854f0aa61424780952d286a32949b193bb154e2aac6a28e9f148e11249cc93fc813b00fc1e88301084e011c0288009001e036c49985b525c63c040c58139013a025c6be832515c6222445d88bd0e5e1a242a7850926b5062e18083d1119e0ed42b0805b02ad019e028800901b624c449a8933120e00fc18083d1119e019c2da92e303161c2c7808bf3170e31b460e8c4d187e09940d286050cc21a5436b8a41147e270c69c863712060494249418b80ce0c0400485b525c6014400780db126600fc1e888cf024257ac05a83b502ae1584389950682af017c14b8689111104860288009001e036c499830107a2233c8d2805f00b61a2420c406780ce30bc10f803f16fe036c49a8beb00a230a44988c33126630ac8058009120e0c041e888cf084e1c2c5ce9379182a3bdc33080a504d23b0452583e727c1019e06d893300a2402c0048935120e00fc18083d1119e04840ab806717da2fcc3858ef7014a026c760832507ce0dac3658d1104d9019e46783d1060200fc0048121001e019c191832503f257ac04d8f010ac1019e46783d1060200fc06d8933126a0024028900b0242055c213808d0022003c4988907071a0dac45d81af00ce198c1f38651014a279a0abc90718ae31245fe8b9118da17e43858ef7184e026c33083251d9e0dac5e5412181b624cc0288009126200fc1e888cf040604cc1f381212a2504ce004800f06020f4446789e7012e433c8d24121a01602344838301071a019c1b583251cd207f40904067a6f2019c61d8b83177a3dfc365406780ce2e0460b9199177504be7ac92df170904861809379024230ec5c18c51189631343658aa7137235142e78e7501762ef41b592f306462e840f182dd0efe0d7411a412186020e340338b81182e30fc8cc8bbb06d60d0c9798323064a382c1d040678d962a9c5528aab155a35144e18a4712ca17342e780bb00ce2df4610809f183a4b7c5db92f31735019e8f48661201e132c31b86350dae157c0978461034a267c5c58a03233a1212004c0db126224d44998907007e0c041e888cf026622240288157040604841918325017257ac77283b507fa3b043dc87cb0f9209cc3e78e0b07ce00240c5840f00ce29642d9846f1cd21af42c181fd0482086c2c281d518da30fc60e84dd04c231320ead00b03aa544c1498c4318a23084130c2610d950a4e41892451206306c6258c3d04c32aac523900e83ab30cc61c92451859062e0288907082e3ebc0c7818b1172228c2d9846f1bd207520c5c2610316075610f81b3835e402c9bc829303aa2f2c6138c4903662e420eac1d504ed0a4e5c18bbd1efe1eca13bcc1718422edc04f883100f10756aa1919927dd06be5c381af18d9062e2d985e28243036c0ab80510266222449889351266241c01f830107a2233c1a7837f06d6485445d88bd02420ca468c80a92bd6017402d8ee5076a0ff432387c904e608944518761001216cc234915b031654b20d7cc2f183a2f048cc8c4c8317402c9589379154e26546a2957d115e49ba090c30107a2233c1508e0b03f62d6c1da81af0242004c0ea818b00ba3b9420b87e100ee14aa0abc0db06020f4413b8325117a055a13bc1331112207440383d10602109c02887e301b624c449a8933120e00fc46780a92bd60ed41fe8ec10ac2095c1f380130e2257b40f881d706d622ec39e841719ea337423c818f0b7633f40e881dd17fa31ec63a8baf227a1f04ae1801483bb099447e8aa51552298478387c10b3216a20e8cb8718da30fc60e8c4d04ca181433081dc82af00fc1e88301084e011c0998889100e01443f180db126224d44998907119e0c94571836b117607c439b872d0012228c2d9846f26f2402c3318505194a4e8c9d4826526c6)) (q (ReplayFast.packedGroup 6 0x3ac03685d50bb6008478e847711be142c3e6854b0a5e01dc46b822723ca0f9c9e795f9092622b4ae581db183d124e9c781db18e501ce17f836b244601cc0c7822724d1121690c82ff283a120c911810d2485120e3858deb0e76155490b44578f0e08bc4dc878d090622fc30f8b83007a115c5f7835d1a623a040f18e831fed115e30f8b830f1a08bc4e789b910b6100c5de8ff706ae08e40f18fd517ae0cc41fc8c568807187c45f95ed0f1a008445c82ff1ffe4d84741930b244601b40fc87350baa176c23b8d61037e100c9348f6508ad06fe7b481be88070bfc20193290812149428b930311ae45642a844838f1a133411780490f0e3a7c62b906b09060dec6e58485177a0bfc7ff8441092607f41a483451da64ca4191832503e21cd4a5f85b3097a3fbc2f044938f1a0dec9b08fff189a315c83594cd0e9a125474181f10e6a4c2c03685b308ee2c5c2f085250d811216626878714ad120e62b906b0f1a31343c38e9f13722fbc16e84831d562ef2241cbef0f1a133411780490cd20dac5c1854103c63a0a21ac8d304e655221eac4352625064640a85e480ab17c41ea823f054201542da85b300da228444c8f5b0f1e57b499a8e61071606449ca444391e21bdc47a419187b624ec6d388f1160e110c77c4055847e17c41ea85eb0bca17840c880551eb50a86301949280ab1c2c3c7805484870a840fd405580aa090a207c8a123c10f562f884bb047f2ca45c68c230c12303a0c1c23f0e2601bc1bb879b030647bc161840f07aa234c77f83011eae172c19282a101364af4413440f8e26152c89f840e87ab01bc1ea880927490f5611f818323de0b0c3cd8d29120e2504264806f06ee0f541ec8323228e0a8441343d981521dbc3cd88c70bd613243f182ff060a3fcc18c806d017220a402d88271de2121c23c804304aa0b341ec85c7143a288c69c8f07279e2244456902910e90f662f58c21182e3094613845518321d4453b887485871e6c264871300de014446882911dee228c03682c30a52438c2ab8b0707a9060e03783d9030510ce6318c4b0d2a30f2206cc0f0bde18044d98c3486db115436a423f80de05840c1d1652749058602e805b07b202dc9ae882680df098c1ed806f26ba3d6a037c06f04c602dc6be8f5a81d34cec3af95a9091d01be1ed83770306098c03785f108660f6c1bb80e925420cac9ae832523a639ac44f83011b4e155cab98ef90cca0594432845908a6091c11f83e70ec61254805816118fe31dc6298917082d05862f88fb7081a39ba074c43307b602e4583816123fe124c43287911dc901be1bb80e905fe086c97993191cd64c9c03780e504c24c2405c8767109a0db477240e98866098c1ed8377090a12743cb879d0f2203a431780db09063b942ab80b923a6369a24ec43307b60ddc2498557160e0cac192959d0cca227c99d81650ec608fc22c449387b60ddc8ff8da7112e226c8e992b301723b947b48864890b0f6c1bb8183860a0c8c131869881d30f6c1bb80e903060c8c0f4806d26761a720c1c8a10606507a074c3db06ee03a40c78183089e091c19188a10cf910fe04a8aba8867098c21987911eb510ce46f893907b60ddc219843f090a379c249889f05fe0c1420c933b091e01d402a8ada8927237c13181551eb512161bb889d114216d49598da11dca02e221fc807087d10ce1318433100e3d6a161c713001a0b0c8ba44338866237c49d8939120e098c1ed83770fc6120c242870b2565121677881f7113e0c0417f83050832121424393a7091d1216450889f0be201d41e68055097e401c3af86b92016105c4148487008609541668e6f1fbe2a9c5548d451e0e22a4810845510e9120e7728dad104510fe1318f5a8867098c40d8f5a8833227c18183052a4501c649a8d2880df4ca498c406d80da01c4037800c882f31fc5c68c45178e2f8461a86a31efe3f62207c7c70ebd0f561bb92a128ba45b4413884323e50f4e8028db5010d0f1e425884900190e9e388844b16c90e860338b850be630b21c4cbdb17e62f047218b86868f0dac1bd806686872b5c5558a470d462a944e190e914c226ac41683f907320d0c31987c4868721843f587c08617233446788cb169e2f4c6188c29186a34dc4838931126630cc8058c2b105a46f460a8aa5155619844e18a61148e38947548cf11802588461643098d46225c3658905123220a441d8c771fe231a2179c3692091085e44b90ad09761e5441482170ec50b5e5418d39150a270c57a42d39022345a152c1cf04490a5e8228cd900510a4e1be80450f5207dc1db9219045a37ac1828487086509861a383090436324c676818f069213049a0423586f20f6c22941b3976a2edc0108bbb046a2ef44a08bc1179620c43b9829304c2242c5e481b304062ee2149c6090bde42cc5ba4261976e00845dd8235177a2f2c5e084df177206cca8c42359796164c48b86610c0212aa101c6a32aad075649981d50f3e2044686889721ee1cec4618ef9063623da0eacb41177624cc5e58bc1178a04cc418908b06f62afc5da88c517721dcc2f586a3205d04ce5e58bc1178a20c449981d5176606041018aa71d3e08d40998bc3176e493c1308043176a27045b081b31a7a1262130c93315f108d649981d517962f045e2883104062a9c74f87690f4a2ed44c18bb9176e06ce26686170365) (ReplayFast.packedGroup 6 0x17ac4dd85fc832b1c4c0ca93a510121e345ee87390e762e6c23c848b0a8e12240f181f100da08540f28f832c4a52e4187884d001a408c91982a483cb006c6108bff0f0e1e3461288d111a6309c60b8bd1121607945f483bf05ba0fbc1ba8d6f11860adc4a54375869e0e042148b7d13da0c9e4dc8540856f185c3128c1516fa1b2c672854083cb0c1400d8c2117fe1e1c3c6837b1a5235bc19289410bd602cc27b849d16fa07945214215832a4e94389880917ba2e6c00d8c210f1a1ce42458bff0f0e11e439d8c250a662b445a58b1107720c6c6b788c30bd6241c10a88d111a6309c60b8bd127e6250460c876f09ee127434a8a43148228fc79c8a97138634e426d88dd21d223ec47f856b2215085640487130f1a1ce4244873b03e201b42a3848b17ba3e0cb1287df061e3bdc426839b274e02846c18662832b1c4c40681950f1a1ce42a38374832b232c406871300be0174004806307e22f445f48c1906ea142c2a4851f0a36148467188f5182e241c49883b90532309c61090ff07de2a9c5528aab155a0adc4e789ab148e2594092839504ae4504427800d0872228410a822b00da1af4050809b032a0c9c1a7836b02df0e040b7419598322f440fd831b25e646ec2088a930bd6065458d819709ee1b6a10ac8a118422fa4771821503c207a45cd814305ba2c6471b8bb6842b1d5c10a8ab302850dd6406806317d200245e888cb07e21c4c02f805d245a58943ef87d7001e0c0c68c825710520ee461384d507de266c47e42b7872e18ec4c289dc834f222c446859d107e0adc3ed403985fe0dd48248e371b5600e2076c9332bc1016649a80ed18ae2c0444b889b1a520dec1ed805906461cd439981f91df2069a076c3db0dc2312434986c70b9224d468d83ad18263ef45d780ed18da4754250877b1456477466b90c11e222f2a076c78d01da347a1d6c9350f4a34a21cfc1f107b607e447a865f198a1b54805838f845605521b6c76b106645a4437433786020ed2164ccd91d5509ee44c889d0fb215ec3ef422b8b6a16cc03641f38b9a17443498b3483b31c440f0822b070235ba03dc6c7008207643cd8d4300f618aa0ecc36b23ce3c84004940f066e5902088cbaf00122f945c886050d8e00ac020836b05fe015c46691e711463c849c3940f0e2a1c4c19b83ad2bd609ec6c1807500ee105202bcbfd05ba0694302885b0d8e2484624900b0dae290452589c312ca18dc586838f25bd010661c80090d8e0102015c85b0d8e015c609807b0f3207b430d84bb008e0444015875e80af015c0f98ab280af18042c984cd10b61b1c4908bfd00862e442648a43148a26e479c8f0722422ff442d878d0e16015c5d7867906fe07dc40e825503b20be202bc2dd0f0e331c3f18056855b216c363892117fa19245d782dd055a39fc849890d1722304c26485930f0e290c52289b91e723c1c698907f10ee078c1cf88291bf10ab600486c718724e6c1568c130f32422493c80418bae010480542ad8d8e4e6c61c885b12422ff426682c90c562e446c68d1f00820ab2164c6d303e71e3489041c18f0e2ff416e8c3910b61b1c49085930d2619848078a41148a270c7838877198e4f3c3f188290c6a142c3dd8c7511963a420c7c6070cc2312203dc7b106fe230c613893318ae24d41bf8f61187200242f6818f201601ec58d817b0081063e1bf8f61126a00243d885630bae169c890417b863a07b43d882ff25e64c6410d9243031e07cc20a817b059207043b242a3a9c2318c62e9039180d068e01089070cbe2c445a58ad1182e30845ff8c1b183a583c0048933126a0a645e88c1908aa2fa461388311906542c55486d91e0e06740d1851c853324cc2678c1884930db460c42318b921e6c3d687a700120dfc2f588b923ea385c118907702d20594195862b048e092408d845901760604490900b2a26173c68893e48463197c3cd87ad0f4e17241ed82311e1a312c60d8509180d08c63cd823109a21eb42e488af182e30845f482418d2613d209ac79b0f5a1e9c45c82410046385c14c80da804718942f5813518ba301c62c8b8518b62efc2508b61018e008a09ac0210c4a22bc2e48c27026a50d2120c79b0042189436387a711720dfc2f5832d05fe14bc921824107aa0a8c603452f8f3617243d388b905fe00843d6876906fe17ac6c1834907ce09049e191590d06385ca898265026a24145538d451d3e4bacac443d58b9210fc17f879b00421eb43d3876900120dfca1d92691a0607cc1f380bb031e3be420a80eb1c2e01dc04a86c5064a0f548c185850a4a14bc09ac6a3026914be636839f222114962e491dd0b9e099468942a38f361eb445c85c9001217ac6028c0d1812300c5da8c130c4a1a8c418843f054653e4922807903fa114605d8d02887f0bfc1bf83db1cd60c8c123824108a210fc681430f861e495a28ed07b22d514563dc900b185630e4600953d1bb6145228bcaa724b514566198beb125e3aa2284cc2d17e2317462c892f231513d65ff8c171832305481a919d1d9a363a279d25b184d13a660c865f1cee48bc25f8b7d26f22edc7678c1489bb4de476744cf8d2a309a264c92f0b26012a25fc7b11ad912f648294ad1a360992255c15f00c112766138c19182e11543a844938aaa226c90b87370571089e39c87e306d648640fb807305fe488c6fa9279120e))) (q (q (ReplayFast.packedGroup 6 0x24d45f4811f1266232c0d183c900122f441f79159126230845ff8c1b0efa1c4c22a8c19120e1f8c47384cf105211b45cd8cc714e234e487f8da50d22305471f85d90b620fca236c80f00121c4c465879b05fa47bc3af827505221f8477b846d2321133e7648eee88e700245e88933183224d45f489311842309c48388cb2a1a197c20388291dde0dd45558b9b148e1e6c0258fa11a862df430f8c14880f331438988cb252e527c84283f39dee01b21bad1c91d8e3bba0f4c11f1196068c1e4837503d10f26465878d001242420f4c299126224cc22a8bff183224d45f48c21184e241c60d877d001245645e890ff15522aac7838a470492197c47a87e31c9a21bc41b81e886eb0a6408f88cb034624c44998455183224d45f48c21184e241c5688b4b1622243481a80d91736012416e8ab30f1a306c004866917a2525c6978bb7154a2aa455683511d4e270c7838965040a43a41f98dcd10ee21e441b87f309fe326a06cc79b01b1068e498893308aa2ffc60c893517d2308461389070042307460b88310ee60a640ca88fb19062e6c5548aab1e0e291c8e3886f0fc607a42f5890d04fa068ca8641e988aa2ffc60c8c2115a22d2c58882490db6414c33383c8832b2ffc3bd8907126224d44998299184211545f482dd10623c2208fc37517fe047c465880d032a008460b8c1d0a662b445a58b110012018c1f88bd117d230640f48bb7297a101c5cd8c2709aa1a546978aa7154a2aa45558aad1d3e270c7838a4721d211cc4988c2108aa1dcc4188f3110ee0a24641820d093633e44b7819d02fe03244a7447386fe0fc44778dd9118a197c2f58248887345c4264440783d22edc08f880d11960fc460c806317d200245e881950042305c21c8c1c83d3047c40688cb07e2018c0048375032a008460b8c1d05fe11cc45181e917362ffc3bd82ff06d630645f48bd1184e13541f78e590bea2a9c60a803916fa2434207803d034a0d740f1808883d3017c08f880d119611cc00482ff11460f941b583f11832018c5f48bd106ea0654010914d1436306ca18840700da16ec0f48d8b081d11ce08f880d11960fc460c806317d200245e88375032a227438687190e36575c60d806d143650c4203cc210042305c60e8c270d2a0fbc9e6924501ca34ca1bac11f119620340ca8021182e30741ba889d0e1a306c004806307e22f445f484072bae0dac50d876d1f1a3d8461094310bd60a6410f8c2707de20c49228d5b00f1101e08f880d11960fc460c806317d200245e881950042305c60e8bb7080e0ed65db8be91c6a2e6c1bf8f610ac62a4a1bac195023e017402f82a906ea20340318be900122f4460d88cb0042305c60e83b52c4a152428f8ce311ea241c498829906360c546138c212a16231c45183ef154e186c31385bb248a273c05081fd1a062a4a1dac11f101a232c02e805f05520fc40ca8c1d00420ed47c6837f1ec2158c4838931043e4de42078c271e3a09da1dac195023e0dd440688cb07e230640318be900122f440108c17183a2e6c1da8bb7087338d4203c9cf154e13ca1dac36b1bea189c7414375901a232c1f88c1900122f44031805d00be0aa42668c1d0a661da43d887ab184250c41da95d707ca0dd43d8800900ba017c15488cb101a589470592630a36450493493e328310f96009847324590ed65f48b9b05ba2b445a58bb7277e52f471a8351134627444e783bb077a36044f68cb904764b7c4b543758f620084aeb836b283a3a0c04d8d850b750aa63d286ba823f4e94404870d023e122c3d28738823f4e94386880917ba2e6c61281950042305c60e8b1117fe1dec08f8fcf0f3e30841ba8c190ede11544918c2710621a5447d8c830db22a9c5528aa915563a7c4e18f07148e1d2431b91c9238e4184154814f02e226a21bad3a5032a1c344048bdd023e3f3c3cf8c210e7e12245ff8c27183a2e6c3bd8c250042305c418890b061e305455f861717d2520415b88fd154e3a7c3a481fd277e0dac71b8e82856f0f9c1fa951906d653fa08fd3a5032a307415b879f18423fec9d282b70f3e308439a81f103c6065460e870d10122f745cd8bff0ef630940108c17023e226444d88d3184e2f44485830f182a0ed41ea8abf17d20fbc798849508ee0dd21eac6870ab216b403b8575167e1f6a1dac195183a008460b8bff274a1c344048bdd17361dec08f8c27056e1e7c6108c2512160c3c60a88d3113622640f881e30a16147c5a2837518321dbc1d6c6950c6a484447d4375984a242c5e8805f00ba2afc30b83e517d2529c19283bf07de0b741ba430f93063a848ed411fa74a0adc3cf8c2103e2065460e870d10122f745cd8bff0ef601246128021182e2b0c187851f00da0c14451822b0142026c60a8d0313062edc52d830d13022df48ea8381023e189460c430f83e230743868bdd17361dec0108c172c4a3bfc1158c151306335c5548c271216476a15bd3a503e2065460e870d10122f745cd8bff0ef630940108c170e72386c2a3848900da08547c19625061e20a460a81e5184d085660e870d17ba2e6c5ff877b0042305c4698c2717a208540f28c1515662df415b85eb0c2e30643ea86950fda23ec5f48aab250e0e6e523849c856f231c4608df5069e0dec4838fe1176e4efc85141e589421a8c0f28f12842b309c469882910621f6c2038c2083cb) (ReplayFast.packedGroup 6 0x5fc09c87a50f1a243414f4139818a047c9d2809903f201840bf816f03e207dc60c813917a200041928f69016a0a54486829f1ade230c315933b0cc635d44a5884d1f3e4ca4227429f973630845ff878708aa0314612892300423074613849d10623faa14ac0c5274a07c403681f7008e2df45cd8c190e1a047c24382471d6a008460e8227182e08c69df8bb706ae077a09cc0c5274a02640fb811f03f201840bf804716fa30845cd81f118321c3402888d3182e1a1c09c806d044a08c41238c1d044e4efc5db835703be08ac77f41df976e2df460a81df1d161b32123c6df096a16ac2ba8d748463234c5be8c19018a4e943868231114616cc237862b1bea198a118cbff00a2305c4698b9b018a4e943868c1d06763bfc2d98c14844b031411893a482df047c06293a5013207e403081f10e1a30943f188db02de1ce40c4822500a2234c343813900da08c62348f00827305fc05a8139064a3b040b6837b2c3508960fc80610e1a07c439c818902fe248c61081f717362f44112848d00da02d4192836b06f62edc5f48e291346307425d8662844b2df423c8c2118320d6c2438bff08aa24343c3822520fd062644d8301060a48b4233806c82df2d2c0628c2518421fdc568811f274a02640fc8061029a1fe402689ff11b6248c0fb8b9b03c6306445587690f4a1e3422a804900423074343823106020bfc189830506322f445db93bf134605bc5f4814b836a05b408d8189029508c622a8bff169630843fb8ad1029a1fe402689ff183205fc5be890d007a0acc112cd73148a12720bfc38125e905be5ff8ad116fa24341ab803d047234841594099983203149d2870d184a047c0878c21124602640bf87e311b62f4439d873f217a1da43c68025183a0894191834f06d60dec0b74225818a4e943868bdd11360bfc64b8bb7277e20a43a48cd71552328c613410f8e1a1ffc8164099818a4e94612811f1842248c0bf8bd100020cac191809911360bfc181806d176e043c60e82252c4202dc5ff845500c245943b99081192e20a479b8c26844b30745db8c21018a4e943868b7d03462e6c9df8357184e20c4a4b90a283471e9c1168fd30e7a13ec021410f818a4e94610817f17a2000419183030656026403682ff1136228461289230e1a047c3c6873b1bd645942328467021e02dc331949507b105fe60c80c5274a047c0288fd511a650cc90e83011a4a1dbc5f48b7d2bd60d3c1b5837f07620ff421a8bb717360f9c11292df13da27c44e78a470666332426480bb013e30740b2ccfd17fd00061b5837b0001050e22c82bb05ed00066128be9077e2edc1c68923184230641bf83811736009c0a18e29134627b40008c1c821f197c0b4946306560bfc1bd837f004e2fa2062c11f119603140878c1b0012456470b8bd111e241dc06d87e310020594a31889f02fd0596062811f021e385c8ac907702ca05a446588f1101e078c0d1837b1b2211641238e6283470314465811f021e456447888011842306c8fa8e1700122f4483b80db101e068c5ff877d08aa05a43f18be9286208c45cd8d91198e0e0453a8b7d137234c2118c0c51196047c087915911e2200406d943117d2308460d91f51c2e00245e89077101e068c5ff877d183205a40a687e30cbe2b445a58b1106fe1d541928c1d1cc6231417f8231176e52f460a8e7f16fa285c2648a43148a283c4e78e9f1e0e1c8c1998e4d06da12040618cf8834730840b481e92862068a0f4c16906f63e346c841a3982e068c60e8c1917d207a425f8e7f0c362e6c6c88b7d1b1a0b741a781a5297a138c1da41e99832197c60b8c150d2613a46c8836b07022edc26e8b7c834730643cc90930c9e422493c8d29182a2df45db8be90d263e520bfcc21183205a4a31832b05fe0dec1bf8381176e52f45f4943117362df43bf82dd25be27b44f789cf1e0e2a4c71a8f491c9a3074414910517fd043e465870d100e346c477816b00c20a7c14a90bc818b241c49889351266309c6108be9034603144148831183a1c4c3cc91050ebe125460c8c150d3600240f68bd126f2357487f40c5834624cc60c893517d224c46108c27120e2b445a58b1103d21f8c6548807029a306c0048bd11dde2a9c5548aad139e3a7c783896508da3d240108c1d1736305c6f2876b06da0dfc14c81fd10e241ec7b082cd19f23054087819d02fe03145be41e9926a2fa4613890703d2101c0288bd107e63bba203c1e9184e241c60b829911f60fce5568965154a270c55389cf034624cc60c8931184224d4004840708da306c3b58c1c83d3068c4998c19126a2fa44988c21184e241c465811f15a22d2c58881e90b161644004950d17a2197c7778aa7154a2aa455689cf1d3e270c7838965080e306c2368021183a177460b829921d218dc1f9812d0256118467c911d036d11b66138be917a20fbc0f68b7d25be2e6c1bf817b1ec22a4a203c8cb023e543432f800903461c343d2883505f6589460b850b07e70a6431a41e9834624d45f489311842309c49989071196047c0f443c980a22f420f4cc19001254345e8865f1dde2aa45558f07148e21dc16e8b9b06fe3d8460a8fa10bd6368a0d1c933183224d45f489311842309c48388cb023e2ffc22a81a30792306c3be800917a207a460b83f32a1a11cc203890d206a20a406c837517350fce0f48c17184e)) (q (ReplayFast.packedGroup 6 0x1f9ca6d8d7f077202cc04a88dd16fa50ec6c18a9b153a2a7c0d281fd07ce3a7c5238965196e1b74436842c80a7009c29b85eb067a241c1b987a70042305c60e8001183e24c449f893d0ede309c5f48c1928c212b434a8d7f1ede02cc555905116f9009e5db87a706fe08b40fb8fd300a6010c0138099822e0caa029c37f1fa607dc3d3822d176e00847b0804509f630540d18741113e485c213881b077230940228b7d03ee0dfc3d38c171fa6398c4aa84fb120e30643b787410d9a1f8c5138a9711b9009e0fb837f0f4e010c013915910362f742e98d7e804f2acc60a8bff0042305c60e8001183e3094013805318321f5461391d51a2202b2013cab3182a2ffc0108c17183a000460f8c21013a08745b0902719ae309c5f48aa907ea0502000c11f018a4e94386802724364bc45f4800101320dfc5ee914d03ee1e9c9738fd31cc6013c3ff91651142226c39e8cf518420574a2084650cb6305c0808c1d0346189430f8c190ede090460a41018bd62f44a5e8d75129620a430b8625020102660008bff023e0314013921b17a24bc49d2870d173602643c6801b021e04e4a8c836b24f2120c0f18c2117d23094613894b03be3b845be4139818a047c01392f1184a4e9404c801b0d1e30845cd8be924362f4438683511baa27b44f489cf1a72389c0fe8efd10523bbc613410f8f1a0bfc18a83031bd633d423286628133008460b8c1d173600045ff80c5023e009c9788be924362f441dc93a5184a2b445a58b110132309c0878c210f3e33fc5598c1902722df2087c3ef121e1dec798883109363bbc5538aa515523a7c4d58f0722360e5c2b991090fee32c204cc00117fe2e6c60e877b182a008460b8c1d00022ffc062811f004e4bc45f4921b17a24e946128c27121e0fbc18785f5279a20a460c87ff215e1e7c49e81a7021d000608f80c5274a1c3401392f124362f4404c8b9b0f4a2fa4612962116fa052c60c80011d6a230c4a5801b0042309c80587ec8003047c062802724362f449d2870d0636043c39d87e30001052e062811f004e4bc45f493a50e1a486c5e88099173658845be835d0f4a30943108df51182309c0c08bb7120e24f461082dd1baa05640b7409986fe2f740fb92e705263d844aa8474804f03149d28027029602643108ae91736009c06293a5029602643d2862103a62f440288c1711a635345f48df5176e309c1fa8c25121e285c5be870d11823bfc49e8c2102b230740f281fd02123bf41158829182a55dc47e41e587ea428c31f8829220a30520accbb7277e05620e9c0270296026431080c5274a1e946a68be9184a0efc6fa838d176e285c3868c27121e230449e8c2113460b746ea816f983a0f4c4f481fd1a723bf441488028297009c06293a5184a047c1c0943317a2052c0bf82cf0645052e31283811ade307417f88c529763f4c5db93bf120e24f45f48b9b18420b741a883d281332ffc01380c5274a1c345be8043013230840a5830105fe2f440b7878d03a60dfc5ee81f703060bf412a880b05f1074e61380c5274a1e34181830500da0c045e882ff0e1a2e6c94481d308ca4a120b7cbb718422ffc9d28c25183a2704b1e93bf173600f418692ab182a2afc5f4414b818a4e942138b9b004e02646108b7d17fe1c34612814b00a2234c77f8c17184e242c0b781e303e208ac60a85fd09be30743c681e50d4617f43c38d311dce26d4a8c8d3906d61b2c19283e7171105be013809918420314612814b184e242c46993a50e1a3bfc19183291faa0dacaf5809b17d22edc21a806d07ea08ac112917d2799052e5e88c27004e02646108bff018a4e942138b9b0f0e2df408f81d303c605bc0a5848c83a7309448593a503a61e340ef81e5ac6e2fa20efc90b0f0e0d7416e83bf07de361c69841d38f0e008460e8c1710620c3c60a8abf17d234c46728eee82df0314612890b274a109c5cd870d06461cfc39e836b06f61f8c3c68be91efa1c720a5c013004e02646108bff018a4e942138b9b0f0e2df401e870d184a119423488a302960c8c1b5837b176e2fa495593bf183a1e34331414b91a2305ca208479013230840628c2512162ffc5cd878716fa00f49d2870d0e6e1cd40a586631aea37d493c88290bd6185c4a08c1517d2476c1ae81571551052e4688c1717fe03149d28c25183a085441881d303ca425c60a4099818a4e94386811f0ffe345c85780070f3e24f4087848d118649e42348cff06263c04b194027818a4e943868c25023e306404c81f903ee07c40308b9b004e1ffc857801b031200840bf8c1716fa052c2468225250e2f44613813917d1052e062811f274a02640fc80610e1a07c401387ff215e06240bf8b7d0036008460b8c1d03ee2e6c60c8c25090e01b405a8325069e0dac1bd93bf17d2077c1158f01184e2f4409cc6950fd9009e04c80c5274a04e41898305004e1e94b108294804f03149d2809903e204e4182831906260bfc1808c251246047c0fc806103ee306402480270f1a35bc33188c30bd6125499d8c150c56252c0da8c270236525c34d80bb1d7d009e06293a5013207dc024813906320c1418982ff060205bc61289231736047c0fc806103c6008460e86870ede4efc0138be9029630845ff8787176e30640628c2516fa24341ab803d04720e6c4de413982de047c06293a5013207e403081f71832) (ReplayFast.packedGroup 6 0x24145538aa51e723514530847d0d56173c3568cf10182097c12e8cd2815b0f9c3469496810f2cc4013cec720b5007e6118001183e216c613882d0046007c9d28037126a002455f8e7f04c6424c5e88c1917362ffc27b8dcd122e416c79b8a71176e34e47e5868c803f17246118001183e309c416841b00461d0c5a58b110f1a355c60c8917003e30941bd8ab30fce3ad45be8043121a2ffc27b802700a22f4402986a10d3e021c53a8a711e7234e465183fb2a3208dc1308a0517361e1c82e4087922e20b482d8875156e2e6a029c4f717fe1f9c60c8917105a216c5688b4b1cda2a945548aab14c23c1c52387c120b621d4124867304ba0a0433a4027984e306448b885b182e127434a8fbb147d007e6138c2300461e346ab8c19122e1c2c38f8001183e20b45688b4b162224d437085691af6424c8368d2b182e0d3c5cd8bff09ee2df44868bb70d2a1e1c7368aa7154a2aa455589cf1e7229847838d1d148e46cc83f91fd0afa05cc412845d003d008e6118087018a309c0568c19183a008c5cd802718421dd40108c170002307c48b869512be4efc1b881011d6a186c0298d8c8203000460e8027013a307c0118b9b184202b460c89170eea008460b86951cda2aa478382d912be4efc0fe8c150202014c4df8d03017601e2080c001183e245c34a8e6d154e3a7c420911f154a29848fe8aab148e35145688b4b1622348c7fa85eb16fa01e40b986ad018206da062cc23010e02b460c80270042305c0008bff018a308460e8c1f120e24d46128c271d121a545378a70818b308c60e8023004e30840008087015a0dec5cd8775183e230c46287b5018a32dc2268403277d03166118027004630740108c171842000404e8087015a306427b837b11861ed438f88c50bd62ffc5cd8775183e2b4452a8a5b1d3e29844b1898114ea47f48ea8e89182a41b45be803d0566276445840ad92820dec0568621118902b66138021182e2afc60a86a3004e308460e8001183e2ffc74294bb16f9021e61180271842008c5cd8c1d0002307c5f48087176e465c52e8efb0102309a043cc2300462e6c0138c2117d20b7460e8775000202740108c17183e309c48c808714ea2a9c00a94a31cda3bbc3f18c250d2a02b2043c02718422fa4613891900462e6c16e8c1d0eea000404e8021182e307c5688b111d3e4d640438d8d0bd6031460c86951cda3e145548aab155a1fac7838a4712ca04048e48b7d1fea2ffa080c695123206949de817307ee4b7a062c6210c2e1132056cc190eb22f42043c0231736009c6108be905ba309c48c8c1d0eea000460f8e9f196e07f40628ebb092a021c05640c5983a008c5cd802718421dd4000809d183e309493494a307ce29c469c9466815b009c0298c1d00462e6c6108775000202740108c17183e065414c8b130f4a39b49748aa90a0e3c1caae4087983a008c5cd802718421dd40008c1f1d3e4d646a28be9184e246416e809d0042305c5688b110bd6031460c894b0d2a06547368f850c4e186c5548aab0fd62df460a8f07148e05cc3568580804f008c0108c17183a000460f8027120e24c449f893d274a309cae58be918321dbc3cf86951ede2a9c55589cf148e02046fa836b05fe17ac90c86d72446069405d8b7d00f22acc60a408197362edc9df891e804f009c0118b9b183a000460f88c511820d3c3b4879f274a0dac004837b184e2edc9df8bd1208a336404340278046008460b8c1d0002307c056861f0c2e30640408c270d2a009c66b8aa91ede040426a90c106e24d8417f8e83039e0ae2013c0ad0c2e30640108c170102309c34a80231736009c5ff861f16fa00f460e877b0bd6000460f8e4903fa04045538995021e2fa41ae81a508a20412087c08f1a560dc49b082ff1cd60f6c9998b0711ee06fc442845882030004ae58c27120a0f9c934408180462e6c60e802717fe1dec0008c1f176e02048228c268103008c5cd80ad0c3e2df45db8357183a4efc0138bff007a185c60c877b0bd6216c5888a5b14ba258c6b88efb0b0e08ec11c8cc9066a0aac14381790102267461340ad8002307c0108c170bd630540118b9b183a009c5ff877b094206bc613408fa74a1e7c93c40278046008460b8c1d0c42189c30d87ab183249e45be82311735008e01393a500461eb44988e62804702b4013837f1836307401080011842014c01b876b184e008c08085eb011e3d8431382771829040601380530fb9008e6108919122e2fa460c8dcb0c42008c30b8c14815b309c01393a51436014c7c68d8d24f2307460d8c210ed6000401b808f1232245c5f48c19088e185c21f408f97fe000460e809d1842008460b8c1f061e305430b8c1908aa1a547564053983a306c610876b000200dc04e93a500122f440108c17183e2b445a58b11120e24d44998299184e2fa4a858c190fea3e141f784cf154e2a9416a851313862984678808f1c49009e0108c17183a000460f8ad116962c44013833d0a6e241c0298c21013a031460c80ad139224d45e88c250ede309c0fb87e70d2a536c3f783b9152a2372062c5eb120e188430b8bff184e137c60a40ad97d2000460e80531842009c60f80ad067a309c48383730f4e518425685a71afe2ffc04a8773277102b660c80531842009c29b85eb067a241c1b987a7183a00840008c1f184a1dbc0fb9461095a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x567c8dc410b9222229c1af82dd07de3bbc5538aa515522ab44dc8db114c23c1c4b288b723fa0b646cf815312e613644d8823d0476072400e40ff803e3084000894701e2309c48888cf17a2233460b88cb03ea307c44d889911663d6c018879117361e3c3b4870b0cbe1a0c77c81f90e7e0c8c1948e0f069e4884232837922060da408585e517d2305438e94430d460b5c45b40f1800222cc7ad80310f222e6c3c78769003e3084385894716022fa41af892b018a309c02988f50cf63be434286e30de6305c0fc873f1c1e00442348465240a17845db8c1507ea510c64c86ca818b23c4479881d1df100c60188b9b018300044a388b31eb61c2c33c806f17d2206c0fb92e7176e0d5400f8c21125645644038c1f1afa1f8c61381f507ea428c8de81fd154e2a944e78a6125521f0412b80c1018a15dc20c40c583ee1c2c1db81e1071e027a060c1f711364dec1948577015b02d403640318002251c4598f5b0e16028c77c801f18422b445a58b110f0a00c45f483df07b6432c580893b00d6307c60b889b11ee309c5e887e3103635f448881f526aa053402a8b7d06c622dc5428a8b150629847838d3923fa0b6443788fd1cda0fec0be40a3903a1a02018c01f0062309c029c001128e22cc7ad8807183e1f8c610892b0f0a07d47388a7314e2298469c87c11dde23f412b956717a100c600f8c2105ba0004495835f0f0a22cc7ad870b128e2b445a587390e7622240f18c2717a20fbc01190db11ea307c0fa88cd237a305c5538aa515522ab44dc8db114c23c1c4b2823d116e47f416c887702a610bc65c84d901fe25aa011c3ef18420004495894707724564825854713d627a44d58d39072a3bbc12b88290fb607d200fc00111663d6c38589470f16204416990f7003e24dc77c88f707b6456470d8db2803f000460c801f17d224b44a388b31eb61c2c1698b9b06be1e2c408873b03e2078c39c802300a62ffc7278edd150634e405186410ec620a41e381fd184e35dc47e8b7d07ce00c2051c001128e22cc7ad82d3173630644968bff06be393c76e8a831a722a2c6b9878905fe11e4408849508ca13840368e0f007a22245be8c2717a20da405980d71cb24bf44be8c1680a7000401182ff1832007c5f4892d11663d6c385878b128e204439d81f10e7243dc1698a15090e1aec9498c1700da02d41928c2706d21a5402a8b7d008e069402980371a8a290c55386d71cb2197c4448bd080a70bfc05a832506d23fc43b183c7067e0ffc11588990c5a0ac44784037892a12ec02940238002306400f8be9125a22cc7ad870b0f16251c408873b03e20b4c5cd8739176e03540718495004620bc4148c2707ea23f45538d451b6200dc5ff8a1509761ac2029c5f7182900de49687890a45008e2738d26803f306400088b31eb61c2c3c5894710221cec0f882d317361ce487b8939154618341ed80fb113623dc61385530d12244c9aa816916fa39ac1b18bb701aa038ca4b8495091a085c7fe8c148003308c0118001184203c46118023000230844988dd903590006613801f17d2008c6118001183e20b448c805315523c1c051878d0f36306c01b8f491735028e0568053155a25945548f07154e273c00f8be91232308c0008c1f105a008c06081211832028c60d8037001211b45ff84f70efa21ba051cc23015a008c06081211832014c5558a47003e2fa400080c501b22df4051951717fd028e0d2870b1232216c266860f0b2613240f586db0cbe08ac3488695182e23344be8d6b0ca6028ca2080e8818b308c05680230182048460c8053155a25945548f07154e273c00f8be91232000460f882d173603145db83f506a24aa485180bb03fa33f45ff810f8f0e4722062c34b1736048460c8be916fa4b7c1f7800917a1030660a80ad11b2014c55689651556291c5548f07154a298455389cf003e2fa448c8c230002307c416802315a22d2c588800901822f444998c190d3611b45ff903509ee3ba487886db033a14643be8787183625e45cd870b046e19e412e87e30f8102b60298aa91e0e2a9c4e7801f17d224646118001183e20b442d8023184a4e943f3870b0f1a02b460a80c502022df47498bb706d612b44aa8b9b17fe1e1c7384101870218946b740c5982a2fa44a580c18da649e45be8e93176d02b66118023274a1e340008c1f184a1f9c0298aa91e0e007c42d80ad0c2e186c60c894b17fe416c7318b9a815b308c01193a50f1a2acc0008c1f184a1f9c0298aa91e0e2a9c4e7801f17d224644168d431bea2e6c5db8a171ce20fd4199899d0f0e02ec0fe816480a7007c5f489191846000460f882d00463bbc73688fd17a20fd40288bb7182e1a8c34a8c151832185c00493a50f1a37d200fcc230046000460f8c27003e3054056878d00a62cc4b1b8c1880a7308c01180ad0f1a007c60a885b184e106c0008c1f1556291c06083b3070e409c81a85691832309434d849d00a60f22060cb7d154a29845538d451846008c056878d003e30540008c1f184e20b43a18ad106f634a46b78569128217ac6128c190c561f9c34d84cd0f821efc2e68e750b9e546405d80c11b122db412f8bd0815b007c60a8c230002307c613882d00462b445a58b11274a306c01b893500120dec1ed82631a52372c5e892e117361da42f58bff010e3064a6e8625182e2df4351803d015a) (ReplayFast.packedGroup 6 0x29b442d87fc80d700044598f5b0e1a307c6bf889d112e009c5f4801f183a251c02f805b03f20f84683950d06460ca4483834f015202cc04b809516fa309cae58037116a1de46478b9b126e536c1778c19176e06941fa8e2b21462a9c0fe8995049e00ec0834037920e307c01b8c191a1a19ec37186f31842305c2f18c1506c234ec56b40378cbe1b1c54386890d221a6c21d8fc4804f007c60e800111663d6c4a383db004e00c460c80370c1a23c447a8c21191e241c613806b0e1a35fc3888c1f011a030402f81f927a643cc1918bb7012e0ddc21e9153019d030660f801f183a20c432f8001128e2b445a58b11198a305c34a9227154e2a9474f89c314c2395431a863723fa11842b281250ac22f448748e250256027e3e087eb036d01ae00088b31eb6251c00f8c1d004e00dc3068c2107b623c46138831120e323c47a80311832028c76b8739198a2e6c2a98c1726aa1a545be82a1244e0d8c64c40378062306444b88cb119a233c0518ed70e721cec6138c1f182e2f445cd81f112261a543bc829712be2edc0fe83651cd60d2405480bb297e1224243935517fe184c5be403187b62c0449d889711ee028c77c40278002251c1ed801f183a22cc7ad87e3100e20446be81c3183e308404e802721962c0449d81b9182e233c613891102722a9c5548e9f1e0e32dc43881fd059a350472393be804f00044a388b31eb6207440d935516fa201c00f8c1d102202746108c1f038635f43f18c19054224a401381f70e6e2e6c1b188b715162a0c67d80471d761254783886f0b0a140c22a4027984224a460f83db27a643cc1919463176e056c1bb80cf21ae01aa00fc00111663d6c4a388a5003e30840188c19125203045f483db004e1f8c403806f103635f440e8c1f17361e140a0814915162a0c7838d39013e4d54023815d029605ac01b806d03e248649e990f328c6056c479843d184e279ca4b91bc806f1c2c6108c1912521f8c4038c1f00de2e6c3c283db103635f440e814915163c1c459814b008e2a0c4ae928f016a1cdc7358165006e12e460b93f7027601fc64a416582ca140a0b5c70b090e12d436f81658a0a505c31685751bc1052e0a58c1882bb01bc5cd8807183e1f8c3c7814b97fe416c613409f800222cc7ad8031003e308460c892901822fa44a383db004e01bc40d8d7d103a2e6c3c28149150632b469c870b06020bfc5e88bb706b2027c56e8c26813f00044598f5b006203045f4894707b6009c0378d7d0296015417f8bb7060a0c0c00f8c21183224a440d881d17361e140a48a8312ba125499d8c15013e17420a5c303060a01b417f8379036a02dc195873325124cec25a862921f105265cd88b302960de49aa80b706060bfc182832b176e01b43998359251222dc99d8c868283007c6108001128e03045f4802700de2e6c3c288b31eb6207440d8031183224a444d816526aa2a9c6d8814a804f007c61080010062306449488b31eb61c2c4a386791736050432b8bff02d605240ae88cb02ca309c0138c1e82d700044598f5b0282195c5ff894701822fa41ed801f184200c460c89290e162a0c5468d39148e059447a865f27ee309c74e8695182d059646588cd184e307c60b86951cd9057600f8c21000200c460c8929128e052446588cd02ba309c60f8c17140e1a547dd41498002007c6108031183224a44598f5b0e1619e45cd87850296251c0608be90282195c72788b706b22edc73580b3016e0bfc1b7873f03e213dc1ed88f51e424fdc1158c27073e05248058a3f05c234e41c18f7282bb00044598f5b0e16050439f81f1003e30840188c19125219e45cd87850296251c0608be90cae393c45b8359176e39ac059806d08b613dc5ff88a715a22d2c46588cd119e309c60f81f5182e2f443f586951cda2a945548aab13863c1c52390e910ee094411984e48283007c610800111663d6c385867917361e144a380c117d20f6c0188c191252050444d88cb119a309c60f8c170d2a39b45538db102960de46d08323016e02cc0fc81f100c20566244806c829722cc02a8e4516f90506385867917361e141ed8c19125222cc47888f50aa6309c0a0878f090e028c39d8061198a07c40b4815f182e01b47358695060a2edc9aa8da106b2015421e88b713ce2a0c4c58bd08283154c32f84790f0a30644948bff09ee393ca208e0f08d211947908bb706b222dc5458a8d1ae6291c83f8e9d1f422df43488695182a0de460b85e91f1e4a42060c0c1184d03c618280b50651030620d801f184200040188c19125222cc7ad870b128e253407d955317a2305c1f78e59154e2aa45568db11e0e2594078811f17361e44060411f92521e141af82dd1b3e22dc368842e81ff03ec46588071c2e346c001816b070503c6aa9882903ea232c40387d71c2e346c2a490368063007c610800111663d6c385894700621e445cd80f107720f441ed83e317a22fa44958c2707de412c4f589e9135634e41ca8eef04ae20a48a081f481e300044598f5b00621e445cd878f00922ffc3b4801f1842251c5688b4b01e2226c46588cd119e309c60f81f5182e2f44488810b17d224ec08f8139154e36c445b834f06461ccc07f88f6827300044a3893b11fa476c1f39497182a364c1b28e6b05e606e442980b8823f24ec45985eb00aa510c1bc81bb182a11642298e950576)) (q (ReplayFast.packedGroup 6 0x2e6c5f481270052305c4e785168047007c00088b31eb6251c0118769024e305c01b8c19184e1a54489802707a20f6c5e88be921fe2a9c6d8805318421e8c3d08b9b1c9e49ca029c01f000222cc0118127182e251c01383d117a2309c1ed8be907de0ee401b8c190d2a244c87f8aa513560e5c096812b072a2ab44b28aa71d3e1da460e8f5b15a22d2c588883120961d1c3a48b9b055e072c3d481a117fd009e01b8c190002309c489801f1166008c0938c170d2a1da460e8f5b128e014c610883111f62a9c5528e9f13861d24013803b129a042c5e88f57277e0b8409295b50cbe18da085c0011166014c01b89471eb6008c013803b129a106c00f8c1d0ed2309c61088311832244c0938c170d2a23ec5538e9f0e921d1c5558a47154a29844e189ab114a2b445a58b1121d2042c60f90db0cbe18dc31a8e9d025604b42b2846117fe00bc3d48b9a821720c48fe809d013e03f2013c01f183a008c3b48c2700a6308441880371832000448988b3024e305c34a88fb154e3a7c3a48747154a29844e189ab1eb6251c4528ad116962c4446588cf183e2f448fe90e9013a027c07e841b0216009ca258b9a81fb32e4869897713c60f0c1cb812b0135027e28784a50f8a18ec0e58cb0813b1fac12d87c0813725bc4bb828f12f6278c12e83c3072902068fe87470c6e18d4712812b025a1594288809e80a700dc60c8001184e244c00f88b30046049c60b86950ed230747ad894710221e8c3d08b9b17fe014c46588cf0216307c5e88be9052e1ddc4af8939176e30540fe88f706ca39ac71b9361160d014e0008037004622cc7ad87a11c9e2ffc3d18b9b1832309c489801f024e305c4a3860d11062fa432f835f1dba2a1454189c31a7239648d88bd0807723c44798d7d0e66518a01bc01f000222cc0118127182e1da460e8f5b128e2b445a58b11184e020401b83b907a20f6c5e88be907de245447e8aa7154a2ab474f89ab12ca1d243a38397072a04b409582af039606845ff87a90f422e6c8258c20806f309c011800111663d6c4a3809d02762fa401d94db173600dc4088052806f02740008023128e22cc7ad813b17d200ec191836916fa0ca46138915003e30740408769006e03ec47888f701fa2f4444b889900220254777873f23c6383c55384eb1b6217941b08c14806f0004011894711663d6c04e813b17d200ec194832306d257ac5be94db17360d3c00f8c1d0102309c3b4893718420524341868511c22c1c04d809511461c3401b414985ba000448a801f1166049c60b8769183a3d6c4a38ad116962c4444490db17a2307c1f78eef0a262a9c5528aa9155a3a7c5308f0712ca4d648fe8d9f0b42054c217855f262d00ee6138001122a251c00f8c1d01021da44598f5b03c607dc39981f90e6a2e6c77c835f111223dc86d8bd1126e307c1f78eef18421edc2898aa715522bf416e849513723c1c2f58877047a161401d8500827724ec1b2811f8646002e39981f9001502760008947003e30740408c2700461da44598f5b176e009c1ef8b01183e233c5e8829724fa2e6a040cc272b9620c44658d0d1841009e5db8be907ea000448a88b31eb632240118769003e307485188fd277e2a9c0fb87a91b620c8c45b837d1651008e00f8c1d000222cc7ad894715a22d2c0138be900461f8c40388111036070c60f809d184245644958c2700a62e6c0fb92e7242e2edc644837d16fa38ac1fa90a3154e144c0ed89cf08c2159419991b3017e3352035c0b70275008e0138be9003e307400088b31eb6251c03580a31dae1ce45cd87790046309c0678c1901822f441e888890cbe33142a98c1700c21a540b4815f150e0c944f38b7d07ce0da46b48ea5010103060008947003e30745f488b31eb63b5c5cd80a3019e042c613835f0ef21cec0f88739071a0fbc06082fb2122589452984870a5615ec03b8ac681832fa40008c27122a007c4598f5b128e0304a33950d154e122c6d88e4f116d042e613891506be1de445988cb119e307cae58bd107de3bbc14b8513154e2edc24a8db1116e0a846438cbd1c9d033e49b8ef91b6623dc2d191588047000400f8c1d11663d6c0358ed717361de439c89470146009c5f48ad1169630844958c271062008c46588cd119e307c60b8bd102160fbc7778bff0a262a9c5528aa9155a1aec6d88a611e0e25940a691fd0b42367c08f86108047309c5f48001128e22cc001894d1df2222447a802317a101ae013806b019e309a0a0c0b302770da419241398bbe23d2067c00111663d6c3868c1f113a225c5f4801f183a251c5688b4b1622245441d80cf1a1a3be46108c8f1112543447a88ef17a214cc1dc83ef1dde144c5528aa9155a26ac7838965072a0e5c2d0904b04be04945cd81f70e823ecc2a38bff0cb6126c6588c16819f007c60e800111663d6c3868c1f10762fa448a87111afe227444b8947114a229c5688b4b16220304444950d11ea23bc5e88533077225341f78eef10b62a9c55289cf13560e541cb825f04b604940268c171ad6196c2bc90750e8207dc190831b010245249b086c2809b04a4658804d0a2229b43fe81da8183306400f8c1d183e20ec5f48001122a251c45288a711662b445a58b110cbe331460b869511f62a944d589c314c218d431b850d024a062c5e883ef21d238941ca87c107720eec478804d129a) (ReplayFast.packedGroup 6 0x17a405d8103020a02ac212802f04750296354869110764d6472a911b092a06842f4812d015602ec049406b87de00044548c691076303c1018c3516562bbc5b38aa7154a26544e78e9f1356270c5a38e491caa07f424a849b093e38dc5c6823f06ba00f403586910d5217a40178091817638b2035c35d007a067c9ac806b005e14b409683bb04b60e4a035c1990256041c2e18636804700044548bf9119631c463f883b119a31141018c35119e2f8444b8daf2ab2314c3e18022809b00044548897004e232c6388c7f107623346228203186a233c5f082d31756241c49b89391b5e314c3e18bf9004743fc4af860100462aac0fe8e37148e3ac45c64029800222a400f88cf112e009c5f088cd188a232c6388c7f05a62eac5958aef16ce204439d81e30052241c49b89391b5e314c3e18bf921fe0fbc55289ab138618d431b8e2521d21434288850f02560e541dd8037996225bc82c81cc8053204400f88970e7607c40f1873921ee000445488cf004e2f844658c7118fe0b4c5d5889b00520f6c01888f71b5e314c2a9935500c22e340b48e6b23a62f1c1a783f9006e31a441d941b199100de5e380d501c612547078ffd097630d2014c0011152233c5f088cb18e231fc5d588cd11362fe406780371b660fbc6d7955918a61f0c63485850a9a014c47f915900c22f1c555806b148e015436a402785a6204494389310f3e230487b80cf0bf60af417a401f9022007c498879f08161bb200fc811000222a4013801f18d21c2c76f401f800222a400f81f103ee2eac013802918e218345fc81f903c634344088743009a4aec63f9559006e20ec66288f511120c6c5f0808b1dde4d8455389cf168d01363a180011152007c0f881f71756009c014860d1a1a078c4088739024e00de00088a917f231fcaac80368053183400088a917f23434629870d01fe02c4483878b024e1e8470a8c7f18d231143e18c0f0a16008c34a86010c6a28d44e18d45154a494c87f8c3517c208ac52c4027803e07e40fb800111521cd4397802918d201344218026809b000445488110c1a07e439a8c7f0006241c39781f717562fe40f88d0d18e201345e3946f00a6331447a950d062a122403685b902a9014e1a880011152314c5958aef16ce31143e1869524b62a9c55289cf13864b2c4ce83330c6a18dc1028177012214442878cd2809b00044548c7f08f2314c1968f21052211a41158c450f8601b461a94e5190e0234052818b17c239643808aa7155635244e18d45148e171c8748ab109961b5c07a80d08053000445488110c1a007c0fc8c7f0006241c39781f717562fe46868c5303e2078c3a1802305fe00a401b8cc512fa22240454037800222a4638883b18a62cac5778b67115e22b462287c30d2a3dbc55289ab138618d431b850d0a22143c092818b17c20fbc712812d02560e5401783bb039a0132014c72f0e6a07c40fc81f71022009c422802905f620fcb12402985fe0f4444492fb1e32154c25540278c1a204494f8c970fae54347078cc5107e01dc2cd82f5111d008e3a18c7f17f22f1ca37820906a2267485189cf10762a9c638925b188a491c251401f8c1a34344088001115241f400f84790816000c634890718fe009c5e3946f004623d432f8a0d18e220ec6858aa719823a7c014873b113e4aec19480a901660a842e340298ed21e8c86a40238c1a00044548811003e000c205802728de31fc483907d18d20ee41e8915911d62f8429984890a8e00a40118303060a01b2014c8a916562bbc5b388af115a1cec41a889d18e220ec6858aa513560e5c1ca812504be096c32d804d1889009e00088a91022007c205800318fe241c83e8c690c1a2fe468682ff0052303ca20802700461dec39d8bab0e221c3c95d94db28c20f44a5f80b317c218bc1f7935b299100a617f88110816000c63f890720fa31a423c8d0d0f423ecc243873b106a169c191832911ea04e43888c7106d202a4a5f865f198a0a842e389f5143a0d3469c8c4e804f0bfc00088a91022007c205800318fe241c83e8c690c1a2fe46868c532882008c39d88350e1e4aec6388e0f107623d444483b917c20fbc7778ab9154e2ab40728e9f12ca1d244db834f06d238ec5c64023800222a4408801f0816000c63f890720fa31a43068bf91a1a314c5958aef16ce049c3938e15188a1f0c09c8c710d2a0ee41e88f6f17c22a941f7903a803f204483e860d1a1a00044548cb30e82005c39f8c5318d21da409387a30f4231c495d8c451756303c63f95590d2a20ec187895f186a07f41048bc71c6e0394317935a8003309c000802306060c1403682ff176e0c045e888a1113e007c60e88b31eb6251c5688b4b292e009c6108c8f122220c447e8aa7154a2aa44e78e9f14c23c1c01487470e922e6c24a820f03ee014c39d873d106a1f8c6be8487183e21c40a68bff279a0274876803705bd014e00f8c1d0002008c17f8bb7004e323c61088310602525c48888fd154e3a7c3a4820f0e8e12545e889cf00522e6c5558a4715523c1c55289c3113622844598f5b128e2b445a581270f52305c5ff93cd006e2fa45808c191c9e115434a91c720a60a2487482de806f20c448888fd154e273c20d83551a122bf405d85eb0bc9009e000802305fe2edc1808bd11136227c00f8c1d11663d6c4a388111a1a0b4c30680c11832))) (q (q (ReplayFast.packedGroup 6 0xa4927927917162f142f98f9500e22fda014cc330ed21e343d28b5d2775007e63d893301fe00240908abf0c2e1da43c687a71b1a319c796826517520b245e2401b800222b40038c79115e31744548c770d8e006c00f86910012008446692cf0e161e344be85b10bb2028c17d83051942331407494410ca5007e621869518f5006e3638007000222b463c88a918ee00245ef88af18ba006c5c5860500521da43c687a50f4e319c0108ba918861984035801f126a03fc63d93bb18de23142018bc504120fe41ab904519b2093200fc01b000222bc0038c5d115231dc4568c7917161814014878d0042310c3308009003e2f7a035c7a5181a1e9c5d4803d0f1a319c3b4800917be2c9c5b18aeb069e22ec1bd836b01fe2fdc5e294c72b7231bc0d28209011d00a6000800700362e2c30288ad18f222a463b800917be2c9c5b18aeb115e31740148c0d004631bc0358c670042310c3308089069e0dec1b5837f17ee2f14a638ba9194a56e40d28209007a023e4e889d3139e3604523903d0476108436b40898ad2007e00f8c7a80d70004457800718ba22b463c88a918ee0024014802300362e2c30286c717be1c2c03595ed0ad2231c315822b18f6007c32f86611886233422295011ad63bdc176406b8002001c4548c77003600a46068b8b069e0dec1bf8ba9007a2fdc0d286050d8e22b463c88a918ee00245ef8c7b1242007c87f85c3154e265408340298002001c00d8b8b0c0a1b1c4568c79115231dc0048bdf115e317463d8029009a250c5fb801f21fe06943308aa71556310c6a28a47119a1b6c2c2806b242a0dac759902080d71c2caf68eb505223c74810404d86f64b82014c007000222a463b88ad18f2006c5c5860518f600245ef88af18ba319c0108c430cc200a400f8d4507b624d45539279097a0fe45e2402997161b1c0048bdf18f6007c1bd89351d6a49e4810401f92862fdc75c90fe80371b1c0038001115a31e44548c7700122f7c4578c5d0036241c49a8bf718f643fc55389cf1a8a007c5598c330bda173c2e680bb2c4212545598c330702486449a800927561c2c6b78d750ec6028c16382f90046123c03a84151b06198c33c81f704aa23a404c40239196424200fc78d0f4a1e9c6338c0d1e5a4b0401c8c328037000400388a918ee0e0436388ad18f200245ef8b6315d622bc62e955301fe39fc7938c4318de40d46198c0d0cc23b143698ba90ed21e3463393ab258240bc5138a2b107a270c66b86370c6a1d2c095812d0a2200ba003c001115e22a400d8c5f274a57f449880071896007c3d58d05043e3c34011942d1709008e2f688af1152317c4989279177e00245ec95fd187a03cc36683a1068e3514014831d154e318c3d78e96803f000445793a51152317cafe80070f06312c0048931180e180400f8dd90046187c6318433170a009c687837b07b6013447888f71136474c1918169160e1a24007805f03f501361ed8ded103222142a28d9080532004031402797e2522448d8dfc8047000445788a918be4e944988dd91746007c0038c4b180e1804afe878300122f6461e8b59163a2b8410f862b1e1a03cc1c086d3063a1da462c9583205e12845138a2b1a92270c66b86370c6a43a43a5812b025a159c103897b005e262422f80af0b8d007e00088af000e312c9d288a918be24c46c689311ba231645df800917b257f461e8dd91b962fc475789cf154e496c6314007800222bc9d288a918be00245ec95fd187a24c436380071a1a31644658dd918c61ebc6fb8c0705d2080c6168e091b1a35e466b8abf13a23aba00dc001115a22a400f8c7d00361e7c0118027127a4a9446485a50c42493c1bd92150379009e00088ad115231f43cf8d0f000222b40138023115231f400d80212c420bc2013c001115a315401188a918fa006c0108c470f3e43046fa9279010a2fec2f5861b120e2e3c61b93c1279e06943598a43147e351469c80cd1561008e00088ad115231f400d8c6b00421e7c6088023120e24f449f8c550ede4f3c30084c5004e0bfc014914d03ee536ca30870d0152059c63988211ede32cc55384792be500a61b5921905fe37d45fd8c6b175a1dec24281e3244602ec0148c370c3e2e3c0d2803d06ba0224aa34029894217d48b083e7290e07f48f24027a79e00044568bfb115231f4a8c828d07ea2acc2fa8c36804700044568c11115231f400d8c6b00421e7c04795190da62e3c02189c1175a0c3461b8cff250e0bc200fc811000222a400f88971132226c46588cd119e0b4c0138bab18fe31c46228be100521da43c587a118d2303c41d8203186a013401183db11ee00cc6d7806b0c5e02ac583800f012102ae7358da1178e0d3ca3b40a599b23322048cb0700220254a7994a680d71da444d8899112e0de419191d303f207c439a80b326aa01b42a48477092a1d1c66b8aa9120a0f9c1fc9049178d00ce1ed86831df207e4879873f06460de49104023800222a44658c7118fe31a441d88cd188a303c1018c35119e2f8444c8bf907de008c363806b1a16241434880330c32415c2f08bc7092a5652019c6a90d4e1a441f78001115220ec6078203186a2cac5778b67171a08fc1ae803d00664d6472a911b014a12540d08993012217a2019ca5b14ba258c055803304ba081c16882b4815729746b88a5b133200f41ae84950936) (ReplayFast.packedGroup 6 0x216c49082ff00020c8c192814101de07e40f8806d244602ec0868089114623d41f2865f29ea2a9c6a285cf0a2a28a2044c00710b6000445488cb29ea2a9c6a28e9f0b9e00b4ac0942f15aa0fbc185406b85fe0dac1ed89351a5639ac6918fbd06461e343d281f11e5e18aa02bc00710b6015c1c0806b07b624d403887a71a9e03bc478889b23a6046408a81f9028608d2035c06b00ae58840208005000e216c4908beb17de2f9c00085ed0d3600240c08da5154e35142e684951556291c1c08007115e3aa4775866117e641945f692192aa60264331406b808200240c08005000e216c490800100d600849f2900b154e2aac4e78d45148e02243d287a7206a4ff4224958104de3aa43308b9f1c6a30fa044c0050082001c42d8921001206049f28aa91e0e2a9c74f8d45139e0084805805707020224b1080230892099404781f728f209f4116811726a20cac4748bdc811f001c42d8ca504de18f4817887e81130e042f588c680d7015c1c08041000a0024003870b0f1a07b405186d3243240d401180990cc61254035869120162334662829125021942035c85b124234bc5538aa91a8a3c1c2e68c2b180230c45ce882d021d015e02080050012001c42d800111524de402b808f12420604035869b1b4a2a9c5558aad1a8a291c4b2802d215609b42e691eb23d22d54197849501121c2c3c68d750ec6028c0fe82c705f202bc7538b750d5a069477a856e815f1e341a78d3d1ade07dc778825509f618aa044c04100ae001c004800526f2023c035869b10b624840c08da5154e35142e6827104da273c0108389036212845ba8b7b01121e941bf81f71f1a3ecc0d1889f084d01ae0c0885b12422fbc2488bd700d6273c24a8aa727ca007c055c8291ae9023e02b800526f20104004800710b60dec1ed89350dc203fc805808f07462e0c5de8bd707f2344c73a408fa016106c9bc800710b6000445688a9122e3f7c5538aa5155635144d589c314c2291c01690ab03e609c48f58b55065e2cd424a866121d2403c36b858b032e114c9078d7504ca023c5e1809d01f9023e48b8e75299e38941a14057808200140048007000222b458a8b4f15aa30ac5e98bb9122e015c20d89350dc203fc896900b18621984736882d00f72a944d589c314c243a431a809d23fa143c07e405780122f4c02083f9000e0014615891716fe4de442d800117d6015c01093e5201630a45558661148e09a202bc00917a60fe4385878d00ae30c44658807106a0bec39c9625079a20fa02bc353034a245c41691bd21462ab40fe896525be10bc5ce82cd06fe34fa020cc39000a001c00080570e161e34020836b05fe0bac4df856918ae023c088865f0cc2312495f807a811f0bfc3c6870b05d62ebc1b58569065a02148a581c118924afc1d78f1c8083015c3c6870b000a001c000808f126a315c9cd80410702588490c8c1301322ebc33181c118924afc1a0829108ca194204cc70b03ee19e46be88e928a5023e02b878d000a0024aa986d31a52402c2eb406b970612445de89d3018e190a02ccee30d7d015e002800710b6000402b806b01fe002462b939b00b200fca3c804080d70084483893518ae4e6c636818f00825884609405780420014003885b00ae1e9c0fb833d0b4e20d40358c130ee631b202bc059065a00840028009000e0004047890717ca315c5d78c4918da063c330914b00ae2e42047c0050042001c42d80ff24f21da43d2806ba0164772002c009000e216c49980ff0036225c44d914d000a2ebc61c8c7500b2150c5fe8b9105ba0d740358c6d21421dd41b589c71d06304c0f18b61007a339c11e406b97fa0d7400085f3000e1e34578927918262f2c0c0803d018e332c4e889d302ae2664019c5c50205001600d88971136453449980ff0012001c42d8005173a2f4c618882d00661e345788d1f020249e469488c3180217ac5bf8beb060e0d3c3c3803d003e1c7455487e302ae11e43764033800e24cc07f8005186220b40048bd30036225c44d914d173a216c617877500662ee443f83f919ae126455491bd069e0c1c46183db023d00ce002801b112e226c8a68b9d000e30bc3ba893301fe30c4416800917a61b1c6c680ed24f20dac7418e0716fe00cc0f18beb003e00a66728d30800b006c44b889b229a24cc07f8009000e216c00287690f1a1e9401486a3006601ac46285eb0c4a57b4047922301761494a7494f9290612840d7408f803624cc03588c50c4a001401980290d461e943c688971136453407f8009000e216c0ea935f074a022669e847080d7001401980290d461e943c6801b112e226c8a6893301fe0024003885b069e0dac1c081d526be11c41d240338f4a006c44d889712660dec1ed83230e6600cc47b4029926603fc003885b000a1e3413287a50036226c5a0800900022f546018c41187e17bc2508b6114b6335c4c08aa90ba2007c5f683db297604ec09f401f92323bba002c01b126603fc5a08009000e493c93c82e51a52230c3108181069e17ac00286a317da2f54620813f177624648de8ea51c81001644b889b229a00240038005123203e447f8aa7139e35140038eeb0712173424a8d750ec6198c16382a5002633d200dc93307e203141f18d7c800f000445788ad1152001c63b8c5d18f200245ef801b18a22d044998c4301fe31ec00f8c330d46)) (q (ReplayFast.packedGroup 6 0x14009822b00ae008446686630982194202bc0050036004c115800102421d6c0048023005a22f4483837f069e001c01a870b0cc6130499d84c326a6520467a88df063e1ce442384790d82279405d804b17de2e0c6028ba10a4e00f40ab89d080970604003885b000200ec330802b0d2a55440448083155900b61bf800500360484004955301fe230430d802d0e1600d2020c6d71486290474f89c314c243a4040402d800a006c460861b002608ac07f955306fe0484004800710b600b40f18313063e248401a86630bb64cec053812500822fbc5c18c5717ae30145d08bbd07461e1c6988ce519450106003885b000200ec33082ad0d2a5544908863680772f546248bed180631045cf882d0f0e0dd201ac00710b624840008ca5010a4ecc13280350cc201ca016c0050036230430d801301fe554c1bf834f02420024003885b0e7633d439e881b08f211948ac8663194a00b402088f2805b001c42d8ca5010a000444d8329124206049d980a928ea00d40e88aa70cc2273c5dd8cc9173d004e00987112c4d006e0028009000e216c3b4878d0f4a1e9c00d80130e220c0c0f895ed069e22ec1bd836b117e03fc016889900fa06049d9813300ae2464a3a8aa7139e0ccc05d89e50bca1ad4263402d80760f8c6be80030e7d006e004800710b600b41a788bb06f60dac07f801b1242012a042c5ff19b24f72025c0010f4a1d6c3c680210f4e1da400380850302023c5818b39157a2e5c5c98ba116e62e9c5cf8b99105619842c9804b1486273c74f83331d760834048c147018602fc0d0408f8ed2001c04780571765023e16e808f041233244e889cf19ae27b465b84af085d023e2768bba810b1e9c3c68c4d17b62e1c8208bf3187e2e9492c81a525be1984889401b8f1a1e9c016836b045222ec07f88bf06f60d3c002822b0f4a1da4004800710b6006c099818108224ecc345889704ca015c48c9475213e2a9c5548a611372273c74f8f0704de0ccc91280bb2b6e07144f285e5083a1ad424a8e03001a1d1c1658ba50fc633446984057800e00044578bf520ca2e5c05291d6805b001406980050f1a00843d387a50ed20024003802d112e1c3438787250e523ffc9a894bf09a64d6c45c88ef0083197c8508035800e216c4908181010900b6002822b0f1a00843d387a50ed20024003885b00ae00d4451830500da023c0568907117201040c0802d0142024432f8085094e0642042c00710b600041329475154e2aa455589cf1d3e3c1c52385ff04de18f475480851d56207a050d159062a23a4050409186561ccc47a402d8456001c42d80a9062e024486d802d04ca51d405d8aa7155217944e78e9f1e0e12542ff87470c7902b618280af015a0c5c58388f2815b0cac05683e31afa23ba057c733062a23c2056c32b22b2013c050c4890e7d023e1ed89351b4e134c5838733065500d63d387a50f1a1da40028009000e226c465807d07b624d46d0832303c61ccc47b80350cbe02540478b9118da304c5d78bcb007a0d5c89e8eab0412287a047c00710b6023c48b8b83177a2f5c5d092ad27ba0d5c528408f800e216c132808f17062ef45eb8ba1255a36da047c021000e216c00081b3011e3f7c0448aa718123a7c9be408f8d221a542f48bd5187e310424a83f90a25022642d89491fbd02160038001174a2e7c5cc8695207101f6465878d00421e9c3d287690012001c42d800112420604020947504ca2a9c5548aab139e3a7c7838a470bfe09bc912863d2b6e471c20e91d705ba13243308b9e80af0014115878d00421e9c3d287690012001c42d82ff26c2488c7418f1d00da02ec39a88cb00ae363420185db124211dc285804104ca01f45f78bd7180a2e8400f8457154d01f6003885b04ca0004035807397aa2fb46018375173d01ae330869529ea484431a404192421e9c3d2878d008100d6190803480af232c3c680210f4e1e943b480050012001c42d8907126a22e44718325015200b4020cb911892315c29f8bfc805b00043ad800710b6099401686910bc2125402089971322335c69c874729d251d2020c3cb0d2a0f3a016c00710b60994000875b29ea2a9c5548aab132a3c1c52383cb079e18f433090390dae15c45f34005800a015c1b582ff005a57b4020878d0f4a1e9c7ff8073244618ac0758d8d0142025445188e30649010602b836b005a57b4002806b05fe0104003885b24f237d431585a7090a011c0fc8085055201741f1832500fa02d439b806d048e089a042c00710b624844df80010e161c3401082652446402c47d80bb154e2aac6a28a470b9e09a46158661185101f639c82a9090e02b2016c00500ae01ac1b5802d243201f405b80b31afa01b438780a30e721224030407d86d6486493c808505fe5184192804911d2238c03e92231b06046c0c2819280fb035c225824500d900b602b808500820014003885b00d624844df82ff06d6002400087690f1a1e9c010900b01122ad491180730176058c47688b901fe53d41328aa715522aac79c8d451d3e3c1c523807d089200b42e7942f0c7a2b54600846b0e8d022600480050082015c1b589bf00d602143c687a7004202241f18d7d22b2402c7ff8769000e216c490832101661cfc244806d00b2232c47194f504ca36345538aa9021a351474f8f071a0611240fe87490c7902268058fff000e) (ReplayFast.packedGroup 6 0x1c00088ad18d61dcc559822f005100ae00d8001000a22b4608800d15662e3c3048043002608ac003885b0e1600ec5d68787006a01449e79397005a0dac331802b0982185c357865119ea1b2446881f9167601a48d5865480771c2c1bf81f70cf2095414e8072806b0004456800500362fec0068ab3171e0d7460880070f0e08bc38580130456216c9e79397005a0daca8c866305e20fd42608617290233d40f18d31136a34e465691bd08263c04639402d918e230c30b894a8037000400288ad182200345598b8f0c12001c42d8abf18aa4e849e7801b18d600b43b784c520c2290c51f8f391a7223ec4148d751bf212540fb93470f0e2eb2016c005000222b46088abf001a006c635800710b600d45d68787005900d61bd80510e162acc0218013045607dc33c8ef1229a08641618cf51bf2510444d956b03de2152016c00d06f601440028001115a304455f801b18d61c2c0038c550b264f3c42d93a1118e2acc5c78609002608ac117802b05fe12149eb81f918e620b401688fd07ce360c429834501ce03a40368f65037e1224aad402d90b62a9c5548f391e0e41fc437847904cd00ae117822b1566216c331948f092a13049a28651140e234469c91bd18e5006e3a18021005900360028001115a30443b4878d0f4e003400d8029800222b45c78bad004231ac003885b279e57240168abf17f64e5c01587491d5607f4a8c926906d63a0c1f381e3005223f2015c00710b600044568c6b004200b455f9397279e335c554802b06024fe2016d3cf000e216c00088ad18aa1dbc9d080348057335c5548a5d1ae200044568c6b000e216cae493cf175a2fec9cb8d3111fa078c15b401b800200144568c11001a2e3c30487a7175a1e346358769000e216c61b830d094254641b582ff2bda488c05d802b0ba1003600088ad000a1e3463587691822001c42d800d186e17bc250801b005728ac66b95c91305006e00088ad0042311c7ce93ce801b1e9c024878d0042001400088ad18d61da460880071cfe241c006801b005654640168abf18aa1dbc9e78035898a40e2016c70d077239fc483861f07021e9c5d6878d18d62fec4d18be30602234c7809515045607c4139810903b20b1c3ec402b8c3e39fc1c087a70f1a0bfc75e80df1c6e110417995152446075c334959f06221bbc13d85e2803700044568c6b000e31cc00d802b279d006e00088ad000e39fc483885b00360f14109400d9cfe241c1c08001115a00143d38bad0f1a00846358769000e216c0068301064607c41158f0118e64f3c01595190426082455f9371098a3152015ce7f120e037c9dc400d8702563c73f89070f4e00143c680210ed2003446b801b26c238dc3b88f1c80370004456942a801b0e04ac78e7f120e187c3c68021000a00044568c6b1822001c42d800d00561cfc00d81f903e2226444d91d302fe4f3c059806100da147c1ea847712821254a1f402b8196459200dce7f120e187c1c087a700921e340108c6b18221cfc0fc81f12c4a08ac5a288a31e3a1784a4083190d22147c09180610dde06d462a876f159e46dc754400dab1e1cc439a94410646228444d8303290252e423285e50bc203745b4800c800b001c0048005005a00ac3b4878d0f4e006c0108049070239fc30f8907126a24cc3348035119600ec86d803f0dca0e0a01fc0b7218d00ee38688071196060442d83b922b252ac01d85470a3e005ca4081f10456021201dc7d70fbe20a412b8803154e2a9455489cf13563c1c2ff8395195e2f32015c02d000a001c42d8ab3008601c401f836b005607dca6d83e100e500ae0158021007e49e44838df505fe0dac0028071005a004c1158ab3000204843ad8009004612149b092230896089c05d8f1d08f2124c47191d3015200ec5538cc1132a171c1e58661079d00ee003885b00760e8c041403b800e000401d866100962ebc26b8bfc80971a54899402b807e49e44838df505fe0dac0028071005a004c1158ab3000204843ad80090046001c3858f2105d625f447188df23a61ce405484790096015c1f38d830bb652fc6f48829010600ec330926b0055020e5f78c57003e2f5a02bc00710b6015c62b83a311f9015e0038001007619846b3802a80972a9c5548cc10b8e012c330803a80972fbc5c18c0517420d7401e8156807f0014038802d002608ac55980430012001c42d80571186241c01f870b014601cc331804b098223349a9407383ee464a025c70b00460484003885b0096198c5f78b8318ae2f5c6028ba1177a0e8c26082dd0f0e328c67a8aa703c60c9a01fc005156600b403880430012008c0908021138200d2016c0050012001c42d87a52c423ad430d8121069e0dec90a836b06fe00b4483807300fa01d424a84b7096652040418085007e02ec2f186c1031a061c0478897074e45240a283ff063e35f409c8740811f1e9405193530552238c47088df247a05b2042c8cb12b500fe0c0800710b6000401f826528ea2a9c5558aad139e3a7c52389650bfe34245ba881f17822ecc2c6874681070604483800710b6227411581f1106a3ecc39d873d065200fc3f1847901520994a3a81d1154e077474f825719d61d3a03ac113054e17842f38075254d01f630d87a51d6612ec86e8575054d01ce75a836b0c3658843d280090042233417d870b0dce0ce202bc37f0036)))) (q (q (q (ReplayFast.packedGroup 6 0x4e944998001115e00245ec8b59163a2b84003885b01b6316c84691fd013a3e143f188f70cbe18dc712812b025232c447281ff056900ae0008005003a087c2f788af274a00245ec800710b60dec1ed8935005230f435184df18b2098c6e58ba3005618941ee8b85211a006c03c8bbf01760bfc3468d030646102411093030486116437a88f6805700044578ba3274a0f6c20d8007043e17bc77484cd163a312c31580f3253a00d483b8c5a805324d41ed80211bae537484e82630fc6312c62d8087174500762668005274a001c42d8001115e318c00e837b157e0f6c49a906d1896245c014847f187a23346eb8ddf11e636b4662401d800a00044578c630b924e94004800710b62fc4a4489190056312c7048933024236344628e7f0ed22efc1a7837f170a2e8c9ea80330d22535c61e86a90d4e007438188cb0077385c06d804f07e1007601e891916b22c745538aad1372273c4b28d3104764b2c145801d040a0f5a019c001115e00149d2802b189624cc73f8b850b923824462837f174600f41a78d8d177e04843b4800718c62fc448c800929122f645ac8b1d15c243fc7538aa7154a2ab410282011372273c4b28d311c8246cc847828b003a02ec05f83b9135a1b2406d897b129e30f462d850f08f6125c231402b800e001400088af18c62fc448c93a5001252242668bd910b61b1c2c98601005200ac61e88cd0b6200ec32f866d0ce200cc87f8aa915562ab47838a4712ca1b6c0d28b85156600e406c8769177e2e8c9ea8e4d06a221740874033800a4e944668007000222bc5f88919001252245ec8b59163a2b8442d86910d3e1a840198d6b19f223f40928aa5155226ac78383971cca21d201dc001115e00149d2800917b2318c5f880071232164c300802b187a16c442d84cd005252240168691006623f45548aab1e0e291c08784c9174603645c24033919a20a4846871323ea3c7c77b91010a5201b2016c4f121fd00ae72c86950cc213c2014c6c7004210cc3c182a28037031c1ab8e751d164092006c9f316610016003885b000222b4002800d099a1e9400d8bad00520e047938ab303da47444838c3718d600849e795c90eea311c53491da80530004456800500362eb400687a5000e00a475a861b069e0dec1b588c117f65464483802b279e0fd401680bb2552273c55388fd105220c486e8c6a805b0fd40038001115a00b44e78aa711fe23f4348883105c631aa016c3f5133a33240fe8cfd18d500ae00687a50052186c4608907000a3ad41b59519000222b41bd8bfb069e006c0238b8f175a001c42d8c5500fa01d430281a518d6008424a877504121dbc3a58a5514b629746a48a471ae23bec36e8e81066a161407b860b0afd00a60028001115a2e3c00687a5000e216c61b8029005600b44a59278805b000445682c480570004456800517f617cc00687a5000e216c3108df52a324f3c9cb80c707ea3a4c77389d3139e1a8c4c08aa7188e174447e8021092a02aa014c005000222b45c7800d06f657b40148941119100a60028001115a30dc003885b18aa4e849e08005001a0dec9e7841b000217cc456801b175a2cbc5b58af3000e00a4a8c82ff00562a9c5528aab1a8a26ac5308a470b9a173c3568f9723d6125405d92231b0636246ba932917c620a42ad884d18e6027404d402b801a1e940028007000222b46d28b3111f60f9c6398829106249a46c1870d18d6088c8f880e113a900a600085f3115a2cbc5b58007018e39d41ab8a2f1a8a3bec55390252366332c19a88fb080207f441490ef18d5006e00687a5000a001c00088ad06fe07dc7c685631fa6255475a8907171e17ac62a8c3700363d5c9e793c10052173c6a28aa71b4a2cc4a478c730e1a12b2014c0bb018e5464a6d84371b05006e7c6800710b6252a006c005000e216c006801b00521c2c015864906fe07dc8dd8ef119ea11946f4802d0202252c385914d060219e4778855506fe12b48dd818328ba0584907811504a500b632480430c56250401d402b80521c2c00088ad000a006c61b800d00263044003885b005600cc0288291007e2e3c016836b05fe37d49eb862b0de61ba403489412b5a195201fc005000222b460880070056241c00d8c370bde00cc9e78ee900a22f8c00680290e16004c1488bad165e216c079810118aa252c9e0841b006a31cc9eb95190cc6282c7ec40358b261e1c2f78b31154e2aa45558d451e0e291c2e7857d0db643c4ac640338056241c0148001000a22b4608801b186e17bc0068013000e311c019810118aa1dbc34991a1148628fc6a28d390b9a15b424a80bb0cc6360c1f392c4806700044568005188e00ac4838c11000e2eb43c38029003630dc2f7800d00262e3c016836b1bea121431581e312824f3c5fd8d31136a34e44ae92c5249a2ac2016c001115a2eb401e80070f0e17bca8c8663018e0d5c24a85d1145628bc6b9898700661382015c001115a00145d680290e16304400d8c370bde0034009800724f2230c3698d292a32198c1a78b8f17f612540638f35007a28ac5178157130e00ca014c001115a001400d8c37001a3044635802924f254643698b8f00860c344e08bac805300044568021188e31ac2f78007120e137c9e7401b801a001400088ad1822001c42d8ab30086006c0158029175a0dfc0fb822d04aa01cc14d94da8053) (ReplayFast.packedGroup 6 0x6a40ba8bc6801b00044548005272a3d6c051876907c207e413f8479000e31fc0048c71105a197c006889b11c20ca419180a9069e008c5d5800f06f22fe400f82dd154e0084af9400f800222a40028f5b03f24e541f0889b06520c8c0118bab0152226432f881d00b611e40048c7118fe2e3491080b90f1e121c27584f9001e02544fa94a7186a17c4351801b0b8e2f1c50e8365069a34e45fc83e70611008e3d4837d244100862f58005000222a40048c71000e31fc416801f154a29848fe8aad12ca2aa478389c3154e3a7c1f789190d8e2cac5778b6710ee10bc0a98585032e32e438389a70d22020431b8c690256015407981a8801b197c00088a9000a4e547ad80a307c207e440e805f08f2001c63f800918e220b45808d0717f2241c37986e307de007c5538aa51982273c4e18a6123fa00345d580210f1e13ac5a382ff1abe0ca40a0932b015217c42e34021800222a40028bab0cbe4e541f08f5b03f2017c13f8b2b15de2d9c246801108b611a42328d5f0bc22f1c61a92cb0d4632c431b400d8ed219e43d48ab9091a16cc23285e0801300044548005272a3d6c63f80070f72232c403870d01fe0f744838bf90012436c33d86f30dc63be43418c4504fe07e405190810ed200340118be100422eac33c87a918d2303c246820308d211942f08c3480474954135857b107d008600382dd000222a40028aef16ce22bc45683ef003e2a9455489ab1e0e39c443b853d0ff629ac4bb83bd02520e5a006c70d105220c45878c690f1e5102004c005000222a49ca83dd17f23d6c07f89070e1a232c63f800707720f441f18be107de00245c6800d17560b741ae842913d627a44d58d39072a3bbc12b8829197d003600088a9000a4e541e88be107de0ee47ad870d100e232c00381f70cf23b5c00b8c690f52008a004c005000222a49ca83dd17f23d6c63f83d117c20fbc07f88eb07c60ee4483870d100e232c0038009001a2f1c0108bab03ee0df404c801718d2008ea2088310fbe007c12b899a80430ee416e908f21be27a412b8d39197e20a4777400d800a3d6c9ca800111520f440038c7f01fe241c1ee8bf911d6002401183e10e1a201c465885b06d2003463486791e420f9400e822b00da02cc06b86fc803b1c3446581f125b212c471b8058801b0004454800506d20bfc7ad939507a2001c63f80ff120e0f745fc88eb0012008c6078be107de4564465885b0e863cc43db84950942536461a84891b16186411594a080130f445f083ef22b20f8c1f083b90e1a201c31186bb0916167c375878f002e15645d58c6903e20c6c190851f05ba268c418806d178e007c06b8aad023a25940cb842c800b00149d2802911960024499803a8013001400088af001a2fc400e8c07274a00245ec8007189624bc0158c59004230f43c18c63086639645538aab139e35145238027170a189c0168eaf0f6216bc022821f0bda3e747c4900e805b00044578005274a00240068c4b005600843c18007003a301c6318433004e2e1461e8bd917e224bc72c8aa5138618dc096812b154e3a7c62c885b295a2d6457080390ac61d4c10f8ba30e92210432e4027915e1814013402b800222bc0028c63000200144578c4b003a301c0f68b850c0a00a43898799274a232c0068bf10012001c42d802b06d60bfc6fa88a30c36479c9c08783004d00ae5c2879918962efc8cc8c2d0c3612ec6d1804700e900a60028001115e00345f8801d180e4e940048bd9000e216c62d8c6304962464a44801f155a25940168933189600a40f68b85025e18145d1837f1ec205ec015402d800e001400088af001a2fc46318919003a301c9d2885b005a271c3108af1070a4992016c005000222bc631800d003a301c9d2800900521e640f69019212649e42f5802ba702019a014c005000222bc625800710b6092c9d2800917b2316c0068bf118c6007c5528a61013a270c5538e9f155a522448c8b59163a2b8462c8021187a10cc3c191fd00d643a4712863712de144428780810f8204ac658897b10d2082c15a400d800222bc002801d180e4e94014800d18c500a649a83db202a018c83b880f03d100360028001115e4e9400e8c07009a316449a8009000e316c7c680711b961da4310861b1896087c48b800d03ce02ec9dc401d800a000445793a500122f64003885b099a007410f85ef0056241c0168bf106f60f6c63189170052312c61e86a300e2372ca5d8135170a2e8c3da801b177e0bfc735868d064610249818459214e1bd405c88f7001e090a016c02b000a001c00088af1232318a015c001000a22bc63184cd000a4e94004800710b60004457802b006630f401088cd005a24cca6b82bf07e219243488c5b0fc637349ea8f84805b00149d28001115e00cc61e88cd001200aca448bf1000e007410f85ef1dd22f645ac8b1d15c2312c9c085931b4a00b45538aa515522aac556866d0ce235144d58f07148e259488786db033a33e401a83bb083e239441c86ce806b0e5c1ca90bb0262267c4d0895704b22562019c001115e00149d2800900565224003801d043e17bc77484cd0c621a8c26f86cb18b22a9c5528aab155a35144e18a61148e443c0198c4b0f064682019c965000222bc00293a5001252245f88bd9000e216c4998649174637349ea80330772423c2148bbf06ba03b45c24033800a)) (q (ReplayFast.packedGroup 6 0x303c7788bab272a00b43b48d7d029a206c8ac881d1e72265463f86c716562bbc5b38007120e24640628bf9113643cc9e99355242e02a45e38b8d00aa0d3c812833123660814100803d017e041c0d589a512f6253c24b858908f6136a013c001115200147ad9395005a206c8ac8c7f000e31a40938c45004e241c48c80c517f2226c9e99217178e0d3c1bb8cc91755009e00293951eb635f43f18007000222a463f800918e220b468581db00362a92007c001115200149ca8f5b2576003c40d8d7d0e5a4564078400f800222a400293951eb631fc44b8b0117f20fbc0038919257602343858c690e1e1c4444f889d1d3e35144e7800d071a00246388aef16ce216c008851305ce1254013867b1df231140fc83e1001e341c19483230b7a117437980b3294e2e3461a84170d4a12a41b3802f1755009e00088a9000a4e547ad8c7f112e2c045fc83ef001231c400389190e1631a400680110a2620b400f8aa514c20274556896513564aec44f889d16562bbc5b3950d11ea14cc1dc8397072a049412f825d004e1d040938c45025604a4658896f094a25ea013c3b903ee0c845d580a705ba2d1c06b842906ba2e32008c7690eea1d040fb8baa801b001c00088a9000a4e547ad8c7f001231c44168b2b15de2d9c42d800d1df200ac00888970e164aec39580032a1a23d4634808d0066241c299848b07722a9c5528c0f1d3e26ac53087731e620b9c1cb8395013a126c24f81cb055e13f2008c001115200147ad93950056003477c800718fe0024638882d16562bbc5b388ad0022311401389db14c62a9c04e91fd003e241401986a71afa053407e402b98fe0fbc1fc802d17f22f1c01883db05fe0d9439b8322804f009c4e78005000222a40088c45272a003477c8479000e3d6c63f800918e220b442d802917f20f6c49d8b0111ee226c3f1881b1afa1cc439b832326aa1efc9e981b9069e0ddc5c68a65178e2eac55483311996332448281fd186a31a434883ab224900a600380011152001463f800918e220b45958aef16ce246400f81db154a1fac3f489c314c21f1412e80290c7618e435486a70cd500a600280011152002463880071eb631fc4168a610f8a097412f8b2b15de2d9c42d812b025232c44b7846312f612542ad84a5092e31a4607878f091d009e4e78005000222a40088c45000e4e547ad8c7f001231c44168b2b15de2d9c288850f0a1a009c01481e303ee1cd45d5803117f20fbc00f8aa51356298404e802b072a0e640a88035825600da015c007000222a40028c7f001231c4416801f154a298404e8aa91e0e26ac16e83ef1232143428785110d8e2cac5778b6704be1ef4658887110ea0e5c3c383bd225100a600280011152004462289cf004e0024638850d0a2233049ca800d1df211e40038f5b18fe20b45958aef16ce1cec3b4802900c2122c244802d00662a9455489ab14c23c1c04e802b04be1ef46588397077223dc47a89071276226c4388bf905ba0ef45d5896f21064dfa019c82d003e46f45fc89071b9d00ae00088a9000a2cac5778b67272a0e541cc802b077232c411f88f5038e226c64e806c805b31fc1f783f917f22f1c1ed82ff027500ae0008005272a0e541cc83b90c6623d42e3889b292100a64e78027000a0004454800918e2143428785111d3e33049ca800d1df211e40038c7f105a2cac5778b6700ba05341f1950d11ee226c49d832917f202a405b83ef003e2a944d58a61003602743de8399025604b431981b70b8e01546344027800a0004454800918e2143c288800d000e4e547ad8c7f105a2cac5778b670fc6206c6be873722b2006c552801f17f22c049e9889b178e0c8c9aa83f9069e0ddc5c6902506622eac8d980bf12a5006e0a68005000222a40048c710a1a143c288800718fe20b45958aef16ce270c530809d0f8225bc12f825d129e32c44bd86a90c6e170c04980bd01922e345e380b727e100460029395001a3be4003800111523d6c63f800918e220b43638aef16ce2334aa990cb0752241c5fc801f154e2a9455489cf14c23c1c04e80110fc635f447487370f7e0534285801b17560b7473885390f0e008629a855d2251006e00088a9000a4e5446694a5186a3d6c8658bf9001231fc003885b115a536c5e3807f1d26194c5c686eb28fd00460038001115200149ca8f5b18fe0024638882d21962fe400f8aad12ca2a944d58aa713720fbcaa98907075223340068ef90d8e2cac5b3950d11ea3b5c39d848b0a8e0ee45d581e3181e1034a528397072a0b743c38d31186a09742168ee900c9003623c8001115200149ca8f5b103a003c051800d004a3112007c001115200149ca83e11eb607e440e805f000e31fc0048c71105a225c44e889f0e221c3c95d8b012a1a341c19494bf01662fe432f86f30dc602a400f85e3154e17c4af9400d800222a4002939507c23d6c0fc881d00b6017c00380a3001a23dc47a893b11362fe400782dd17561ea49bf80110919003e0028001115200246388007272a3d6c63f882d07c2207400688f712762fe400f8aa514c247f4556896515523c1c4e18aa71d3e273c0fc88f511360c8c1a783ef0652241c051876900b6017c13f86c716562bbc5b3885b10ee10bc0a98cb9134e286400780b900221234266878f0b2a31a417386a7013e144a007c34f000222a400280f306d2) (ReplayFast.packedGroup 6 0x195c7548c0e801f001c0028001115200246298c7f122e002c9ca8f5b001e31c446588070e1a0844b128c450f86142c1d6400f800e001400088a90012314c63f891700162f847ad81f71756078c5958aef16ce4e5400788cd1b5e31143e188fb154a270c53090e90c6a389431b809d23fa14442878034801f1ee40038005000222a40048c5318fe245c0058be11eb607e49ca885b115a004420d83db001e003445082ff188a2f1c03f8cc507f2194c47a850b0fc6076a008c0011152001463f800918a62cac5778b67272a3d6c003885b17f225341f7801f2aa62a9462287c31356270c53086951c4a1f047468394801f001400088a90012002c7ad81f9272a106c1ed800d188a331447a872d001e25f49c4400f800a002400088a91eb607e49ca83db0016106c0068c45198a23d440d935505422e346be814d0fc6001c629891717c22cac5778b67115a39b45538aa5155635144d58a61148e02743df87c10a160974007866d20d225644f083c30022434c04d83970d5a049461a85b10cb50046002800905423d6c3968001115215942e68f671869003e36b819b0da900360038005000222a40048c53122e2f845958aef16ce22b4330869500f623ea005c0051eb6000445481f103f200246299395000e216c07d88cf07a20c0400588071036453c6388fe510a2049462287c3064a253463f843d0d2a20b43908637130a299a005c005272a3d6c07d8009000e216c4a680011152001c0028f5b272a002407d800b03f222246628c450cbe241c18083d1119e07dc5d581f118a631fc34a800d13ce15841f3843d11fe0c945538aab02d23a7c52380611d52154c2a48c0f0e721f5c3c78769105231a475582e1178d003600280011152002462993951112331462286950cbe3d6c07d8907119e001c092815f0c6e01844e18549154a23ec73688290fae31c2005c1f911123314622890707a2233c0fb8bab03e2314c385870d25761cbc6348c710ac2004404b800b1cd631fc5e386952789002e42d894c801300044548005272a3d6c0058be1001a00240fc872d1df22222004c00710b600044548005272a3d6c004800d0e161a2c95d870f0e2222740058be101f624ec5fc890706020f444678c7118fe03c41948d7d297e02cc04b888908862e344f3867b0d061bcc371801b188a14c42f191bd186a17c455386a31dce35145e38f9d199a4bea006c005000222a49ca8f5b00162f8407d893b17f2241c18083d1000e31fc0048c71105a2bbc5b388ad001a222433d8ef9188a09fc0fc80a30e7e0ca4191834f00462eac16e800f154a2ab4530896523fa006c21481530781006e18083d106520f9ca3789e7012e357a007c001115200149ca800b17c20f441808f5b001a222477c81f9064619ec622868501f624ec483800918e231fc00391bd15ae51bc61a83691cfa499a006c005272a00044548f5b00162f8407d890706020f44467800718fe0024638882d0fc6206c40e800d0e6e0ca442889e7066e0f9c12b91bd0a761f02006c005272a00044548f5b00162f8407d88e71afa24ec483830107a2233c0048c7118fe001c0068a65155246f41f3946f13ce04f4ada8c450e7a2b5c0f88c350456499a006c005272a3d6c6be814d000222a40058be101f6239c40e881b0fc624ec5fc890706020f44467800718fe0024638882d15de2d9c45687210f820f9c12b91bd219a0cdc5568c452b6a21444b291fd0e7a0c940fb834f17560b7421482830781002e0038001115200149ca8f5b18fe0024638882d001a003c4ed8a63154e027400f8bf907b624ec580889700161f8c6be87bf029a009a005c73900161cfa007c00d000e00044548005272a3d6c63f800918e220b43638b2b15de2d9c007801b0e721cfc3b4802d03c607dc0fc8bab1df200cc5528aa9155a26ac5308f0712ca02740108bf9123239c43f4802b07720ef447a8cb9119a311401487bd0a22143c1cc812b1962326c0ff81cc8053001400088a9272a006c7ad800d001e1cfc0fc8ef90d8e1ce401681f71756001c63f800918e200cc55289ab155a25944168a61013a00845fc891915523c1c3b48e710fd200ac1dc88f5119a31144e187c500520e442df86388057001c16e8001115200145778b67072e10a4216835d029e05c44b8402187b624ec47b401b801e3a7c00280011152002463893951eb631fc003885b0fc6206c6be881d22b2053400d81f7175600bc010802b120e24646348bf9232e06e45e38d932bea391a017c3e707de0fe45fc8bc7127606e46c9402b800222a40028f5b03ee2eac0f88733272a35f4342814d103645643f1800d000e31fc0048c71105a216c01089071232554c0628bf9188a22640dc802b154a241434886a3186a03a489280b500ee0eac73582a4805700149ca8f5b1afa05343f18007000222a463f800918e220b44d58a61013a009c3df4021800e0004454800518fe0024638882d0d8e2bbc5b391bd03b62a9455489ab14c23c1c04e80271ce20b743c3802110e9009e00280011152002463893951eb631fc5958aef16ce22b45fc893b22563114287850d01f9006e00293951eb635f43f1800f139e00340038001115231fc0048c71105a1cf43b4802d004e3bc45d5802b237a076c5528aa900363c1c6228e7121962fe2015c005000222a47ad800f001a1cf44e780270f1e))) (q (q (ReplayFast.packedGroup 6 0x303c00985930c0200443f1881b1afa03c495d806d0e7a119423c93d3001e00545d5400f87b6006c021800e802b2f1c1178787002a31a4415919714b63a7c4b18a7520fe21bc4398b8d120e0b341bc8f74802b192c3af40118e761d0444b870f1c1e23d2007c3db06ee536c191822d113e01bc39d40038016001400088a90012314c9ca8f5b000e216ca368bf90df231143e1800300220ee41e883e107c645646be801d171a00545d58367001e1d04039848b0085003e002800111523d6c9ca800305fe001c004800b10b61be43e1801107c635f41e883e122b20074629946d17f231141dc8b8d002a2eac1b3840f010a31c4a1d821b0846490c5f087690f52003c607862f0d22178c86c401d85fe0da49f880b325761cfc39d848b091201b496c801d03c20d141608278802b0b7430281a5161a27c452384c90dae303c3488693091630d439f8741113a13bc95d4011800222a4002800305fe0024003885b1eb64e5437c87c317f251b40058c5316562bbca6d832906462eac054834f06d20b745c682a1034a00845f0802325be10c41f583ed07760ef48008d470dba11e45228011002a3c1c3f18c6910f21da46f54023800222a4002800710b63d6c9ca80090006002c17f832906460da40108be105422e3405486f90f862fe462989ed13e2330452385c7099211e4607801520e231a200ac0051eb6002c00088a9272a00446be80f125761cf43b4814d0fc6005c6388bf90012314c00182ff06460da45c681a50542001ca6d8bab05ba0d3c42d86f90f863114a368b2b15de20ac00a800f1e1e29d453d869707763a7c52393592c3d0046002800111523d6c9ca800b002e31c400182ff06520c8c1b495eb29b60024003885b0df23114629873f0e82227438587110e1e1da463487b7297e062c5f0800f0d221a4ca888c34801f001c4158005000222a45fc800918a62e340d282a110b63d6c9ca86f90f863114a368b2b15de2d9c0204003800e216c0028f5b272a000445480090df2002c5e3800f1afa000c00c83290646008c00b873f0e8231c43858711257631a404b80b31056062c5c6838b00222f82011c5df168500666be889f11361cfc37288f4800700149ca8f5b001e35f400591590032000c44f8303060a056439f4019800a4e5400088a922b20f447ad800f1afa0024003885b0df21f0ca36800b18a6225c4658daf0e7e31fc044848b181d000e00088a9000a4e541e88be107723d6c0078d7d178e2fe4004800710b651b400580190e161c3495d802918d231c400189a310561d045d58011004e2e3200cc001115200140118c35178e2fe49ca83d117c20fa48ac85330772001c7ad80090016216c37c87c3001e35f4a368c530e7e1cec451847909161da41158c0f00562e3400c8bab05ba0d4486f908f04ae27b40f089cf159900660008005115200246298601000e164c42d8f5b272a1be43e18bf928da002c117927f0152171c50e8a230032275c78382db072a0a1443c402b834a0d4c21c4029800a00044548bf9272a0f445f083e907720024003885b1eb61be43e1946d0016314c385870d257631a4638882b13462eac0138b8d034a0d4c008842b1f6627c46078a470991009e059927e8047001400088a9178e2fe49ca83d117c20fa48ac83e107723d6c0078d7d000e216c00486f928da002c2e48a2500461c2c95d8c690166268c93f8baa804700147ad80011152001c42d939500121be400587c30b9201646298c450d262f84a368b2b15de2d9c39f848b0a8e303c9168ea918e240ec520400f800a3d6c9ca80070012216c0078021929a03ea00fc3e300b6201c86d801728c60c0c0c44011800a3d6c00088a90ed21ea40088c0e80370df4a294011800222a40048005000e216c7ad93950df21f0c5fc8c5316562bbc5b383530992290c4e78e9f1c8208340488746801f0004454800517c2003c7ad800b272a0f8c07892bb178e0024003885b0df21f0c6228bf928da314c5958aef16ce31fc4a6925b0d2a03fc552808918e2270c5308c0f105a38943d484050f81003e002800111522f1c003885b1eb64e5400486f917f2002c5d5800f016e2b8c63f894d0302014c07f8c70801f003c4148005000222a45fc800717560b747ad800b272a0f8c07892bb00ba2f1c004885b28da314c5c6838b2bda48740368be100220fa44f491228023001400088a9178e2fe41a8800710b63d6c9ca80090df231146298cad12ba2d1c71381fd21de1d9c6078495098218045698c34801f001400088a9178e2fe45d593950012001c42d8f5b0df21f0c622946d18a6003c607810f14e234e492d8c7e801f001400088a917f2001c5d582dd1eb6002c9ca83e301e24aec02e8bc70012216ca368c530c62003c61a8011171a0e2caf6840f1cf20cac036889b02d24874259848721b623d45f0847718e21f8c1f4850b22461efc52f89e880230f8c02e861d016e0ca4450839d290212cc2438477002e4832007c005000222a47ad800b272a0f8c07892bb17f20024003885b28da314c5958aef16ce17b43498ecf171a02dc571832917c20c0c0368487002e1cfc39e8c710fc61da43f78a711ce1002e00580051eb6000445481f103f200246299395000e31fc48b800f105220c44168c6918e21c2c4658807042258943ec8c450f86142c13a86950c6a01dc4e1883f1482) (ReplayFast.packedGroup 4 0x147ad93950022206c02e800f000222a400183db0016002462980070752122c2448e0f0f86006409c8c0f21b622246d78da9011231fa008c005272a000c1ed800b00123d6c009889f0022436c258801f0d11004600088a9000a004c1808be1060a226c4508bc7272a000c1ed8f5b000e216c4568c71002a1f8c6be801d002223cc63f8907105a0fe400d81db188a142c03f8137200d00760028f5b002a4e5440e8001115233146228c7f0037000c20d8007105a0032009c005272a000c1ed800b00123d6c879832306f257ac00e80130035007646588070e1a005c25881388037000c00088a9000a002c879939507b60c8c1bc95eb1eb631c400a87e31afa518c0084015801e000c20d8001115200149ca8f5b000e31fc416800d188a4f6401281270e164fda007c005272a0004454800307b6002c0048c531eb6001c42d88ad106a003c00a873b0e82225c44e889f0e164aec24588f1027243cc1918097012a4f4c21e807f13ce10ec2f4808a802b00044548007000a3d6c9ca800918a6002c001800f106a0f6c3f1881b1afa20749e980f125761cf4243806d06064864879946326aa57ac0088013a1ae03ea008c007000a00044548c71000631fc416800918a6245c5e3841b10b622b45f0800d07f231140ed807f2a6d003e41a8c7107b6)) (q (ReplayFast.packedGroup 1 0x3c0029395000222a400183db0836002c0048f5b000e004440d8013002e1cfc638889f0e161c4495d832918d2049c04b882b188a062c0068c7e8027) (ReplayFast.packedGroup 0 0xa4e54005800307b6000417f93ca8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095575 : (runProg 6 (evenMask 217) (s1095575,get4 s1095575 0) p1095575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  intro h58 h90 h106 h123 h127
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2781,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z3644,Z900,Z900⟩,⟨Z1558,Z4103,Z1558,Z1558⟩,Z2234⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2893,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z3854,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1705,(R Z4167 u127 127),Z1705,Z1705⟩,Z2365⟩,⟨⟨Z550,(R Z3235 u61 61),Z550,Z550⟩,⟨(R u121 (R u90 Z1249 90) 121),Z3944,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1847,Z2483⟩,⟨⟨(R u71 Z714 71),Z3386,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u90 Z1417 90),Z4023,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u71 Z2004 71),Z2663⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2801,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z3710,Z939,Z939⟩,⟨Z1602,(R Z4119 u106 106),Z1602,Z1602⟩,Z2266⟩,⟨⟨(R u65 Z409 65),(R u121 Z2944 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1102 70),Z3880,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1754,Z2392⟩,⟨⟨Z578,Z3277,Z578,Z578⟩,⟨(R u90 Z1312 90),Z3967,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1886,Z2560⟩,⟨⟨Z752,Z3446,Z752,Z752⟩,⟨Z1460,Z4040,Z1460,Z1460⟩,Z2049,Z2685⟩⟩,⟨⟨⟨Z163,Z2823,Z163,Z163⟩,⟨Z981,Z3759,Z981,Z981⟩,⟨Z1623,Z4135,Z1623,Z1623⟩,Z2305⟩,⟨⟨Z478,(R (R Z3099 u122 122) u123 123),Z478,Z478⟩,⟨(R u71 Z1150 71),Z3909,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,(R Z2432 u127 127)⟩,⟨⟨Z619,Z3309,Z619,Z619⟩,⟨Z1360,Z3987,Z1360,Z1360⟩,(R u6 Z1924 6),(R Z2593 u122 122)⟩,⟨⟨Z789,Z3525,Z789,Z789⟩,⟨(R Z1506 u26 26),Z4071,(R Z1506 u26 26),(R Z1506 u26 26)⟩,Z2135,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2863,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),Z3803,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R u1 Z1653 1),Z4151,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2330⟩,⟨⟨Z512,Z3187,Z512,Z512⟩,⟨Z1187,Z3925,Z1187,Z1187⟩,Z1823,Z2463⟩,⟨⟨(R u70 Z670 70),Z3335,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1394,Z4006,Z1394,Z1394⟩,(R u7 Z1967 7),(R Z2642 u123 123)⟩,⟨⟨Z840,Z3602,Z840,Z840⟩,⟨(R u90 Z1525 90),Z4087,(R u90 Z1525 90),(R u90 Z1525 90)⟩,(R Z2217 u123 123),Z2752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2785,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3653,Z907,Z907⟩,⟨Z1565,Z4107,Z1565,Z1565⟩,Z2238⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2903,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3861,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,(R Z2377 u106 106)⟩,⟨⟨Z555,Z3265,Z555,Z555⟩,⟨(R u121 Z1257 121),Z3951,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1851,Z2487⟩,⟨⟨(R u71 Z723 71),Z3412,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1421,Z4027,Z1421,Z1421⟩,Z2017,Z2667⟩⟩,⟨⟨⟨Z88,Z2806,Z88,Z88⟩,⟨Z948,Z3719,Z948,Z948⟩,⟨Z1609,Z4123,Z1609,Z1609⟩,(R Z2270 u106 106)⟩,⟨⟨Z421,(R u58 (R u57 Z2949 57) 58),Z421,Z421⟩,⟨(R u7 Z1116 7),Z3884,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2398⟩,⟨⟨Z590,Z3281,Z590,Z590⟩,⟨(R (R u90 Z1320 90) u122 122),Z3972,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,Z1895,Z2571⟩,⟨⟨Z761,Z3472,Z761,Z761⟩,⟨Z1468,Z4044,Z1468,Z1468⟩,Z2060,Z2689⟩⟩,⟨⟨⟨Z189,Z2838,Z189,Z189⟩,⟨Z993,Z3763,Z993,Z993⟩,⟨Z1628,(R Z4139 u127 127),Z1628,Z1628⟩,Z2311⟩,⟨⟨Z486,(R Z3104 u122 122),Z486,Z486⟩,⟨(R u71 Z1156 71),Z3913,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1796,Z2444⟩,⟨⟨(R Z628 u69 69),(R Z3313 u127 127),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1372 u123 123),Z3992,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1940 70),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u1 Z795 1),Z3546,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1510,Z4075,Z1510,Z1510⟩,Z2170,Z2730⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2872,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z3810,Z1037,Z1037⟩,⟨(R u65 Z1675 65),Z4155,(R u65 Z1675 65),(R u65 Z1675 65)⟩,Z2335⟩,⟨⟨Z521,Z3199,Z521,Z521⟩,⟨Z1196,Z3930,Z1196,Z1196⟩,Z1827,Z2467⟩,⟨⟨(R u70 Z677 70),Z3351,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u90 Z1404 90),Z4010,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u7 Z1976 7),Z2647⟩,⟨⟨(R u90 Z873 90),Z3614,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨Z1535,(R Z4091 u106 106),Z1535,Z1535⟩,(R Z2222 u123 123),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2790,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z3660,Z919,Z919⟩,⟨(R Z1582 u127 127),Z4111,(R Z1582 u127 127),(R Z1582 u127 127)⟩,Z2242⟩,⟨⟨(R u1 Z379 1),Z2909,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3866,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1744 u106 106),Z2382⟩,⟨⟨Z561,Z3269,Z561,Z561⟩,⟨(R u90 Z1296 90),(R Z3957 u106 106),(R u90 Z1296 90),(R u90 Z1296 90)⟩,Z1869,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z730 71),Z3432,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1436,(R Z4031 u127 127),Z1436,Z1436⟩,Z2025,Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2811,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z957,Z3733,Z957,Z957⟩,⟨Z1613,Z4127,Z1613,Z1613⟩,Z2276⟩,⟨⟨Z448,(R u58 (R Z2972 u26 26) 58),Z448,Z448⟩,⟨(R u7 Z1129 7),Z3897,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,Z2410⟩,⟨⟨(R Z602 u5 5),Z3301,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1344 u25 25) u59 59),Z3976,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R Z1903 u69 69),Z2579⟩,⟨⟨Z772,Z3491,Z772,Z772⟩,⟨Z1477,Z4063,Z1477,Z1477⟩,(R u121 Z2102 121),Z2693⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2853 u127 127),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z3778,Z1001,Z1001⟩,⟨Z1635,Z4143,Z1635,Z1635⟩,Z2320⟩,⟨⟨Z495,(R u121 Z3148 121),Z495,Z495⟩,⟨Z1168,(R Z3917 u106 106),Z1168,Z1168⟩,Z1801,Z2453⟩,⟨⟨(R u6 Z641 6),Z3318,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1380,Z3996,Z1380,Z1380⟩,(R u70 Z1947 70),Z2623⟩,⟨⟨(R u65 Z824 65),Z3577,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u90 Z1514 90),(R Z4079 u106 106),(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R (R Z2194 u41 41) u59 59),Z2738⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2881,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z3826,Z1045,Z1045⟩,⟨(R u65 Z1682 65),Z4159,(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2342⟩,⟨⟨Z526,(R Z3206 u122 122),Z526,Z526⟩,⟨Z1204,Z3934,Z1204,Z1204⟩,Z1834,Z2472⟩,⟨⟨(R u7 Z688 7),Z3373,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1408,(R Z4014 u127 127),Z1408,Z1408⟩,(R u71 Z1991 71),Z2652⟩,⟨⟨(R u90 Z880 90),Z3618,(R u90 Z880 90),(R u90 Z880 90)⟩,⟨Z1539,Z4095,Z1539,Z1539⟩,Z2226,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2794,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3690,Z931,Z931⟩,⟨(R Z1586 u127 127),(R Z4115 u106 106),(R Z1586 u127 127),(R Z1586 u127 127)⟩,Z2256⟩,⟨⟨(R u65 Z402 65),(R u121 Z2940 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1095 70),Z3875,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1748,Z2387⟩,⟨⟨Z569,Z3273,Z569,Z569⟩,⟨(R u90 Z1303 90),Z3962,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1880,(R u121 Z2531 121)⟩,⟨⟨Z745,Z3437,Z745,Z745⟩,⟨(R (R Z1454 u25 25) u61 61),Z4036,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2039,Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2815,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z975,Z3746,Z975,Z975⟩,⟨Z1618,(R Z4131 u127 127),Z1618,Z1618⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R Z469 u106 106),Z3095,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1142 71),Z3903,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,Z2419⟩,⟨⟨Z612,Z3305,Z612,Z612⟩,⟨(R (R Z1348 u25 25) u59 59),Z3981,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1918 6),(R Z2588 u122 122)⟩,⟨⟨Z781,Z3510,Z781,Z781⟩,⟨Z1481,Z4067,Z1481,Z1481⟩,(R u121 Z2109 121),Z2700⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z2858 u127 127),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1009,Z3789,Z1009,Z1009⟩,⟨Z1639,Z4147,Z1639,Z1639⟩,Z2326⟩,⟨⟨Z504,Z3158,Z504,Z504⟩,⟨Z1176,Z3921,Z1176,Z1176⟩,Z1817,Z2459⟩,⟨⟨(R u70 Z661 70),Z3327,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1384,Z4001,Z1384,Z1384⟩,Z1952,Z2630⟩,⟨⟨(R u65 Z832 65),Z3591,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u90 Z1519 90),Z4083,(R u90 Z1519 90),(R u90 Z1519 90)⟩,Z2203,Z2748⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2885,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),Z3830,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1693,Z4163,Z1693,Z1693⟩,Z2357⟩,⟨⟨Z533,Z3231,Z533,Z533⟩,⟨Z1213,(R Z3938 u127 127),Z1213,Z1213⟩,Z1839,Z2477⟩,⟨⟨(R u7 Z703 7),Z3380,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u90 Z1413 90),Z4019,(R u90 Z1413 90),(R u90 Z1413 90)⟩,(R u71 Z1999 71),Z2656⟩,⟨⟨(R u90 Z889 90),Z3632,(R u90 Z889 90),(R u90 Z889 90)⟩,⟨Z1547,Z4099,Z1547,Z1547⟩,Z2230,Z2768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z3645,Z902,Z902⟩,⟨Z1561,Z4104,Z1561,Z1561⟩,Z2235⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2896,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1065 6),Z3858,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1707,Z2369⟩,⟨⟨Z551,(R Z3236 u59 59),Z551,Z551⟩,⟨(R u121 (R u90 Z1251 90) 121),Z3945,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1848,Z2484⟩,⟨⟨(R u71 Z717 71),Z3390,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1418,Z4024,Z1418,Z1418⟩,Z2005,Z2664⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2802,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z3712,Z942,Z942⟩,⟨Z1604,(R Z4120 u106 106),Z1604,Z1604⟩,Z2267⟩,⟨⟨(R u65 Z411 65),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z3881,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1757,Z2394⟩,⟨⟨Z579,Z3278,Z579,Z579⟩,⟨(R (R u90 Z1317 90) u122 122),Z3968,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1889,(R Z2564 u49 49)⟩,⟨⟨Z755,Z3467,Z755,Z755⟩,⟨Z1462,Z4041,Z1462,Z1462⟩,Z2051,Z2686⟩⟩,⟨⟨⟨Z164,Z2833,Z164,Z164⟩,⟨Z986,Z3760,Z986,Z986⟩,⟨Z1624,Z4136,Z1624,Z1624⟩,Z2306⟩,⟨⟨Z480,(R (R Z3100 u122 122) u123 123),Z480,Z480⟩,⟨(R u71 Z1152 71),Z3910,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,(R Z2433 u127 127)⟩,⟨⟨Z622,Z3310,Z622,Z622⟩,⟨Z1365,Z3988,Z1365,Z1365⟩,(R u6 Z1925 6),Z2594⟩,⟨⟨Z790,Z3531,Z790,Z790⟩,⟨(R Z1507 u26 26),Z4072,(R Z1507 u26 26),(R Z1507 u26 26)⟩,(R u58 Z2136 58),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2865,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z3805,Z1032,Z1032⟩,⟨(R (R Z1661 u41 41) u49 49),(R Z4152 u127 127),(R (R Z1661 u41 41) u49 49),(R (R Z1661 u41 41) u49 49)⟩,Z2331⟩,⟨⟨Z513,Z3188,Z513,Z513⟩,⟨Z1190,Z3926,Z1190,Z1190⟩,Z1824,Z2464⟩,⟨⟨(R u70 Z673 70),Z3337,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1395,Z4007,Z1395,Z1395⟩,(R u7 Z1968 7),(R Z2644 u123 123)⟩,⟨⟨Z845,Z3603,Z845,Z845⟩,⟨(R u90 Z1526 90),Z4088,(R u90 Z1526 90),(R u90 Z1526 90)⟩,(R Z2219 u123 123),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z3654,Z911,Z911⟩,⟨Z1566,Z4108,Z1566,Z1566⟩,Z2239⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2906,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3862,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,(R Z2378 u106 106)⟩,⟨⟨Z556,Z3266,Z556,Z556⟩,⟨(R u121 Z1258 121),Z3952,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1852,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z726 71),Z3413,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1426,Z4028,Z1426,Z1426⟩,Z2019,Z2674⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2807,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z949,Z3721,Z949,Z949⟩,⟨Z1610,Z4124,Z1610,Z1610⟩,(R Z2271 u106 106)⟩,⟨⟨Z425,(R u58 (R u57 Z2951 57) 58),Z425,Z425⟩,⟨(R u7 Z1118 7),Z3885,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,Z2399⟩,⟨⟨Z596,Z3282,Z596,Z596⟩,⟨(R (R u90 Z1321 90) u122 122),Z3973,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R Z1900 u69 69),Z2573⟩,⟨⟨Z763,Z3479,Z763,Z763⟩,⟨Z1471,Z4045,Z1471,Z1471⟩,Z2061,Z2690⟩⟩,⟨⟨⟨Z190,Z2839,Z190,Z190⟩,⟨Z998,Z3764,Z998,Z998⟩,⟨Z1629,Z4140,Z1629,Z1629⟩,Z2315⟩,⟨⟨Z487,(R u121 Z3136 121),Z487,Z487⟩,⟨Z1158,Z3914,Z1158,Z1158⟩,Z1798,Z2445⟩,⟨⟨(R Z632 u69 69),(R Z3314 u127 127),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1373 u123 123),(R Z3993 u106 106),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1941 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u1 Z804 1),Z3572,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1511,(R Z4076 u127 127),Z1511,Z1511⟩,Z2177,Z2733⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2875,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,Z3816,Z1039,Z1039⟩,⟨(R u65 Z1676 65),Z4156,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2336⟩,⟨⟨Z522,Z3200,Z522,Z522⟩,⟨Z1198,Z3931,Z1198,Z1198⟩,Z1828,Z2468⟩,⟨⟨(R u70 Z679 70),Z3352,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u90 Z1405 90),Z4011,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u7 Z1977 7),Z2648⟩,⟨⟨Z875,Z3615,Z875,Z875⟩,⟨Z1536,Z4092,Z1536,Z1536⟩,Z2223,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2791,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3663,Z926,Z926⟩,⟨(R Z1583 u127 127),(R Z4112 u127 127),(R Z1583 u127 127),(R Z1583 u127 127)⟩,Z2243⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2910,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1089 70),Z3868,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1745 u106 106),Z2383⟩,⟨⟨Z564,Z3270,Z564,Z564⟩,⟨(R u90 Z1297 90),(R Z3958 u106 106),(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R Z1874 u5 5),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z732 71),Z3433,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1449 u25 25),Z4033,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2028,Z2678⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2812,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z968,Z3735,Z968,Z968⟩,⟨Z1614,Z4128,Z1614,Z1614⟩,Z2285⟩,⟨⟨(R u90 Z450 90),Z3052,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u7 Z1130 7),Z3900,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,Z2412⟩,⟨⟨Z607,Z3302,Z607,Z607⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z3977 u127 127),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1905,Z2580⟩,⟨⟨Z775,Z3498,Z775,Z775⟩,⟨Z1478,Z4064,Z1478,Z1478⟩,(R u121 Z2104 121),Z2695⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2854 u127 127),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z3784,Z1002,Z1002⟩,⟨Z1636,Z4144,Z1636,Z1636⟩,Z2323⟩,⟨⟨Z496,(R u121 Z3149 121),Z496,Z496⟩,⟨Z1170,(R Z3918 u106 106),Z1170,Z1170⟩,Z1803,Z2455⟩,⟨⟨(R u6 Z647 6),Z3319,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1381,Z3998,Z1381,Z1381⟩,(R u70 Z1949 70),Z2624⟩,⟨⟨(R u65 Z826 65),Z3578,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1516,Z4080,Z1516,Z1516⟩,(R Z2195 u59 59),Z2739⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2882,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z3827,Z1048,Z1048⟩,⟨(R u65 Z1684 65),Z4160,(R u65 Z1684 65),(R u65 Z1684 65)⟩,Z2343⟩,⟨⟨Z527,(R Z3207 u122 122),Z527,Z527⟩,⟨Z1207,Z3935,Z1207,Z1207⟩,Z1835,Z2473⟩,⟨⟨(R u7 Z691 7),Z3375,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1410,Z4015,Z1410,Z1410⟩,(R u71 Z1993 71),Z2653⟩,⟨⟨(R u90 Z882 90),Z3619,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨Z1540,Z4096,Z1540,Z1540⟩,Z2227,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2796,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z3696,Z933,Z933⟩,⟨Z1587,(R Z4116 u106 106),Z1587,Z1587⟩,Z2257⟩,⟨⟨(R u65 Z403 65),(R u121 Z2941 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1097 70),Z3876,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,Z2388⟩,⟨⟨Z574,Z3274,Z574,Z574⟩,⟨(R u90 Z1306 90),Z3964,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1881,(R u121 Z2532 121)⟩,⟨⟨Z746,Z3439,Z746,Z746⟩,⟨Z1456,(R Z4037 u106 106),Z1456,Z1456⟩,Z2043,Z2682⟩⟩,⟨⟨⟨Z141,Z2817,Z141,Z141⟩,⟨Z976,Z3749,Z976,Z976⟩,⟨Z1619,Z4132,Z1619,Z1619⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z474,Z3096,Z474,Z474⟩,⟨(R u71 Z1144 71),Z3904,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1780,Z2421⟩,⟨⟨Z613,Z3306,Z613,Z613⟩,⟨Z1353,Z3982,Z1353,Z1353⟩,(R u6 Z1920 6),(R Z2589 u122 122)⟩,⟨⟨Z784,Z3512,Z784,Z784⟩,⟨Z1483,Z4068,Z1483,Z1483⟩,(R Z2112 u106 106),Z2703⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2859,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z3791,Z1013,Z1013⟩,⟨Z1640,Z4148,Z1640,Z1640⟩,Z2327⟩,⟨⟨Z506,(R u58 Z3176 58),Z506,Z506⟩,⟨Z1178,Z3922,Z1178,Z1178⟩,Z1820,Z2460⟩,⟨⟨(R u70 Z664 70),Z3328,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1385,Z4002,Z1385,Z1385⟩,Z1958,Z2632⟩,⟨⟨(R u65 Z834 65),Z3593,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u90 Z1520 90),Z4084,(R u90 Z1520 90),(R u90 Z1520 90)⟩,Z2205,Z2749⟩⟩,⟨⟨⟨Z315,Z2887,Z315,Z315⟩,⟨(R Z1055 u69 69),Z3831,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1695,(R Z4164 u127 127),Z1695,Z1695⟩,Z2358⟩,⟨⟨Z534,(R (R Z3232 u59 59) u61 61),Z534,Z534⟩,⟨Z1214,Z3940,Z1214,Z1214⟩,Z1840,Z2479⟩,⟨⟨(R u7 Z704 7),Z3382,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u90 Z1414 90),Z4020,(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u71 Z2000 71),Z2657⟩,⟨⟨Z894,Z3635,Z894,Z894⟩,⟨Z1549,Z4100,Z1549,Z1549⟩,Z2231,Z2778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z3651,Z903,Z903⟩,⟨Z1562,Z4105,Z1562,Z1562⟩,Z2236⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2898,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),Z3859,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1718,Z2371⟩,⟨⟨Z552,(R (R Z3237 u59 59) u61 61),Z552,Z552⟩,⟨(R u121 (R u90 Z1252 90) 121),Z3946,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1849,Z2485⟩,⟨⟨(R u71 Z720 71),Z3403,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1419,Z4025,Z1419,Z1419⟩,Z2011,Z2665⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2803,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z3716,Z945,Z945⟩,⟨Z1607,(R Z4121 u106 106),Z1607,Z1607⟩,Z2268⟩,⟨⟨(R u65 Z412 65),(R u58 (R u57 Z2947 57) 58),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1105,Z3882,Z1105,Z1105⟩,Z1758,Z2395⟩,⟨⟨Z580,Z3279,Z580,Z580⟩,⟨(R (R u90 Z1318 90) u122 122),Z3970,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z1890,Z2568⟩,⟨⟨Z758,Z3469,Z758,Z758⟩,⟨Z1465,Z4042,Z1465,Z1465⟩,Z2054,Z2687⟩⟩,⟨⟨⟨Z187,Z2835,Z187,Z187⟩,⟨Z987,Z3761,Z987,Z987⟩,⟨Z1625,Z4137,Z1625,Z1625⟩,Z2307⟩,⟨⟨Z481,(R (R Z3101 u122 122) u123 123),Z481,Z481⟩,⟨(R u71 Z1153 71),Z3911,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1794,(R Z2434 u127 127)⟩,⟨⟨Z625,(R Z3311 u127 127),Z625,Z625⟩,⟨(R Z1370 u123 123),Z3990,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1935 70),Z2613⟩,⟨⟨Z791,Z3543,Z791,Z791⟩,⟨(R u90 Z1508 90),Z4073,(R u90 Z1508 90),(R u90 Z1508 90)⟩,(R u58 Z2137 58),(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2869,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3806,Z1034,Z1034⟩,⟨(R u65 Z1670 65),Z4153,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2332⟩,⟨⟨Z516,Z3192,Z516,Z516⟩,⟨Z1191,Z3927,Z1191,Z1191⟩,Z1825,Z2465⟩,⟨⟨(R u70 Z674 70),Z3339,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u90 Z1402 90),Z4008,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u7 Z1971 7),(R Z2645 u123 123)⟩,⟨⟨Z858,Z3610,Z858,Z858⟩,⟨Z1531,(R Z4089 u127 127),Z1531,Z1531⟩,(R Z2220 u123 123),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3656,Z913,Z913⟩,⟨Z1571,Z4109,Z1571,Z1571⟩,Z2240⟩,⟨⟨Z368,Z2907,Z368,Z368⟩,⟨(R u6 Z1077 6),Z3863,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1741 u106 106),(R Z2380 u106 106)⟩,⟨⟨Z557,Z3267,Z557,Z557⟩,⟨(R u121 Z1260 121),Z3954,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1860,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z727 71),Z3424,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1428,Z4029,Z1428,Z1428⟩,Z2022,Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2808,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z3722,Z950,Z950⟩,⟨Z1611,Z4125,Z1611,Z1611⟩,(R Z2272 u106 106)⟩,⟨⟨Z434,(R u58 (R u57 Z2952 57) 58),Z434,Z434⟩,⟨(R u7 Z1120 7),Z3886,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,Z2401⟩,⟨⟨Z599,Z3283,Z599,Z599⟩,⟨Z1322,Z3974,Z1322,Z1322⟩,(R Z1901 u69 69),Z2574⟩,⟨⟨Z766,Z3488,Z766,Z766⟩,⟨Z1475,Z4046,Z1475,Z1475⟩,Z2062,Z2691⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2844,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z3775,Z999,Z999⟩,⟨Z1630,Z4141,Z1630,Z1630⟩,Z2316⟩,⟨⟨Z490,(R u121 Z3137 121),Z490,Z490⟩,⟨Z1163,Z3915,Z1163,Z1163⟩,Z1799,Z2446⟩,⟨⟨Z633,(R Z3315 u127 127),Z633,Z633⟩,⟨(R Z1374 u123 123),(R Z3994 u106 106),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1944 70),(R Z2619 u59 59)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3574,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R u90 Z1512 90),Z4077,(R u90 Z1512 90),(R u90 Z1512 90)⟩,(R (R Z2191 u41 41) u59 59),Z2734⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2878,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z3817,Z1041,Z1041⟩,⟨(R u65 Z1679 65),(R Z4157 u127 127),(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2340⟩,⟨⟨Z524,Z3204,Z524,Z524⟩,⟨Z1200,Z3932,Z1200,Z1200⟩,Z1830,Z2469⟩,⟨⟨Z682,Z3353,Z682,Z682⟩,⟨Z1406,Z4012,Z1406,Z1406⟩,(R u7 Z1978 7),Z2650⟩,⟨⟨(R u90 Z876 90),Z3616,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨Z1537,Z4093,Z1537,Z1537⟩,Z2224,Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2792,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3665,Z928,Z928⟩,⟨(R Z1584 u127 127),(R Z4113 u106 106),(R Z1584 u127 127),(R Z1584 u127 127)⟩,Z2254⟩,⟨⟨(R u65 Z396 65),Z2911,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z3873,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2385⟩,⟨⟨Z566,Z3271,Z566,Z566⟩,⟨(R u90 Z1300 90),Z3959,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R Z1875 u5 5),(R u121 Z2528 121)⟩,⟨⟨Z735,Z3434,Z735,Z735⟩,⟨(R (R Z1450 u25 25) u61 61),Z4034,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2033,Z2679⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2813,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z3737,Z973,Z973⟩,⟨Z1616,Z4129,Z1616,Z1616⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u90 Z453 90),(R u58 Z3066 58),(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1132,Z3901,Z1132,Z1132⟩,Z1775,Z2413⟩,⟨⟨Z609,Z3303,Z609,Z609⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z3978 u127 127),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1909 6),Z2583⟩,⟨⟨Z777,Z3508,Z777,Z777⟩,⟨Z1479,Z4065,Z1479,Z1479⟩,(R u121 Z2106 121),Z2696⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2856 u127 127),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z3786,Z1003,Z1003⟩,⟨Z1637,Z4145,Z1637,Z1637⟩,Z2324⟩,⟨⟨Z501,(R u121 Z3150 121),Z501,Z501⟩,⟨Z1172,Z3919,Z1172,Z1172⟩,Z1804,Z2456⟩,⟨⟨(R u6 Z648 6),Z3320,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1382,Z3999,Z1382,Z1382⟩,(R u70 Z1950 70),Z2626⟩,⟨⟨(R u65 Z828 65),Z3579,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1517,Z4081,Z1517,Z1517⟩,Z2200,Z2745⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2883,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z3828,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u65 Z1685 65),(R Z4161 u127 127),(R u65 Z1685 65),(R u65 Z1685 65)⟩,Z2345⟩,⟨⟨Z528,(R Z3209 u122 122),Z528,Z528⟩,⟨Z1210,Z3936,Z1210,Z1210⟩,Z1836,Z2474⟩,⟨⟨(R u7 Z694 7),Z3376,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1411,Z4017,Z1411,Z1411⟩,(R u71 Z1994 71),Z2654⟩,⟨⟨Z884,Z3620,Z884,Z884⟩,⟨Z1541,Z4097,Z1541,Z1541⟩,Z2228,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2797,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3707,Z935,Z935⟩,⟨Z1595,(R Z4117 u106 106),Z1595,Z1595⟩,Z2258⟩,⟨⟨(R u65 Z405 65),(R u121 Z2942 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z3878,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1751,Z2389⟩,⟨⟨Z576,Z3275,Z576,Z576⟩,⟨(R u90 Z1307 90),Z3965,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1883,Z2537⟩,⟨⟨Z749,Z3443,Z749,Z749⟩,⟨Z1457,Z4038,Z1457,Z1457⟩,Z2045,Z2683⟩⟩,⟨⟨⟨Z161,Z2818,Z161,Z161⟩,⟨Z977,Z3756,Z977,Z977⟩,⟨Z1620,Z4133,Z1620,Z1620⟩,Z2303⟩,⟨⟨Z475,Z3097,Z475,Z475⟩,⟨(R u71 Z1146 71),Z3905,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,(R Z2429 u127 127)⟩,⟨⟨Z616,Z3307,Z616,Z616⟩,⟨Z1354,Z3985,Z1354,Z1354⟩,(R u6 Z1921 6),(R Z2591 u122 122)⟩,⟨⟨Z786,Z3514,Z786,Z786⟩,⟨Z1484,Z4069,Z1484,Z1484⟩,(R u58 Z2131 58),Z2710⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2861,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z3792,Z1019,Z1019⟩,⟨(R u1 Z1644 1),Z4149,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2328⟩,⟨⟨Z507,(R Z3182 u61 61),Z507,Z507⟩,⟨Z1181,Z3923,Z1181,Z1181⟩,Z1821,Z2461⟩,⟨⟨(R u70 Z667 70),Z3331,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1392,Z4003,Z1392,Z1392⟩,(R u7 Z1962 7),Z2639⟩,⟨⟨(R u65 Z835 65),Z3595,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1522,Z4085,Z1522,Z1522⟩,Z2209,Z2750⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z2888,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),Z3847,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1696,Z4165,Z1696,Z1696⟩,Z2359⟩,⟨⟨Z537,(R (R Z3233 u59 59) u61 61),Z537,Z537⟩,⟨Z1215,Z3941,Z1215,Z1215⟩,Z1841,Z2480⟩,⟨⟨(R u7 Z706 7),Z3384,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u90 Z1415 90),(R Z4021 u106 106),(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u71 Z2002 71),Z2659⟩,⟨⟨Z898,Z3637,Z898,Z898⟩,⟨Z1550,(R Z4101 u127 127),Z1550,Z1550⟩,Z2232,Z2779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z2784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3652,Z905,Z905⟩,⟨Z1563,Z4106,Z1563,Z1563⟩,Z2237⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2902,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),Z3860,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,(R Z2376 u106 106)⟩,⟨⟨Z553,Z3264,Z553,Z553⟩,⟨(R u121 Z1255 121),Z3950,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1850,Z2486⟩,⟨⟨(R u71 Z721 71),Z3405,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1420,Z4026,Z1420,Z1420⟩,Z2016,Z2666⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2805,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z3718,Z947,Z947⟩,⟨Z1608,(R (R Z4122 u106 106) u127 127),Z1608,Z1608⟩,Z2269⟩,⟨⟨Z417,(R u58 (R u57 Z2948 57) 58),Z417,Z417⟩,⟨Z1110,Z3883,Z1110,Z1110⟩,Z1760,Z2396⟩,⟨⟨Z583,Z3280,Z583,Z583⟩,⟨(R (R u90 Z1319 90) u122 122),Z3971,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1892,Z2570⟩,⟨⟨Z760,Z3470,Z760,Z760⟩,⟨Z1466,Z4043,Z1466,Z1466⟩,Z2059,Z2688⟩⟩,⟨⟨⟨Z188,Z2836,Z188,Z188⟩,⟨Z990,Z3762,Z990,Z990⟩,⟨Z1626,Z4138,Z1626,Z1626⟩,Z2309⟩,⟨⟨Z484,(R (R Z3102 u122 122) u123 123),Z484,Z484⟩,⟨(R u71 Z1155 71),Z3912,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1795,Z2435⟩,⟨⟨(R Z627 u69 69),(R Z3312 u127 127),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1371 u123 123),Z3991,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1938 70),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z792,Z3545,Z792,Z792⟩,⟨Z1509,Z4074,Z1509,Z1509⟩,(R Z2139 u41 41),Z2729⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2871,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z3808,Z1035,Z1035⟩,⟨(R u65 Z1673 65),Z4154,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2333⟩,⟨⟨Z519,Z3198,Z519,Z519⟩,⟨Z1194,Z3928,Z1194,Z1194⟩,Z1826,Z2466⟩,⟨⟨(R u70 Z676 70),Z3341,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u90 Z1403 90),Z4009,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u7 Z1974 7),(R Z2646 u123 123)⟩,⟨⟨(R Z870 u26 26),Z3613,(R Z870 u26 26),(R Z870 u26 26)⟩,⟨Z1534,Z4090,Z1534,Z1534⟩,(R Z2221 u123 123),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2788,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3658,Z916,Z916⟩,⟨Z1572,Z4110,Z1572,Z1572⟩,Z2241⟩,⟨⟨(R u1 Z370 1),Z2908,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1079,Z3864,Z1079,Z1079⟩,(R Z1743 u106 106),(R Z2381 u106 106)⟩,⟨⟨Z559,Z3268,Z559,Z559⟩,⟨(R u121 Z1261 121),Z3956,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1866,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z729 71),Z3425,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1431,Z4030,Z1431,Z1431⟩,Z2023,Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2810,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3724,Z951,Z951⟩,⟨Z1612,Z4126,Z1612,Z1612⟩,(R Z2275 u106 106)⟩,⟨⟨(R Z442 u26 26),(R u58 (R u57 Z2954 57) 58),(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u7 Z1122 7),Z3896,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1772,Z2409⟩,⟨⟨(R Z601 u5 5),Z3284,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1330,Z3975,Z1330,Z1330⟩,(R Z1902 u69 69),Z2577⟩,⟨⟨Z769,Z3489,Z769,Z769⟩,⟨Z1476,(R Z4047 u127 127),Z1476,Z1476⟩,Z2063,Z2692⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2845,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z3776,Z1000,Z1000⟩,⟨Z1634,Z4142,Z1634,Z1634⟩,Z2318⟩,⟨⟨Z493,(R u121 Z3138 121),Z493,Z493⟩,⟨Z1167,Z3916,Z1167,Z1167⟩,Z1800,Z2450⟩,⟨⟨(R u6 Z635 6),Z3317,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1375,Z3995,Z1375,Z1375⟩,(R u70 Z1946 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z821 65),Z3575,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u90 Z1513 90),Z4078,(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R (R Z2193 u41 41) u59 59),Z2736⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2880,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,Z3823,Z1043,Z1043⟩,⟨(R u65 Z1681 65),Z4158,(R u65 Z1681 65),(R u65 Z1681 65)⟩,Z2341⟩,⟨⟨Z525,(R Z3205 u122 122),Z525,Z525⟩,⟨Z1202,Z3933,Z1202,Z1202⟩,Z1833,Z2471⟩,⟨⟨Z686,Z3372,Z686,Z686⟩,⟨Z1407,(R Z4013 u127 127),Z1407,Z1407⟩,(R u71 Z1988 71),Z2651⟩,⟨⟨Z878,Z3617,Z878,Z878⟩,⟨Z1538,Z4094,Z1538,Z1538⟩,Z2225,Z2760⟩⟩⟩,⟨⟨⟨⟨Z35,Z2793,Z35,Z35⟩,⟨Z929,Z3670,Z929,Z929⟩,⟨(R Z1585 u127 127),(R Z4114 u106 106),(R Z1585 u127 127),(R Z1585 u127 127)⟩,Z2255⟩,⟨⟨(R u65 Z399 65),(R u121 Z2939 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z3874,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1747,Z2386⟩,⟨⟨Z568,Z3272,Z568,Z568⟩,⟨(R u90 Z1301 90),Z3960,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1879,(R u121 Z2529 121)⟩,⟨⟨Z739,Z3436,Z739,Z739⟩,⟨(R (R Z1451 u25 25) u61 61),Z4035,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2035,Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2814,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z3739,Z974,Z974⟩,⟨Z1617,Z4130,Z1617,Z1617⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u90 Z459 90),(R Z3077 u59 59),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u71 Z1139 71),Z3902,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,Z2415⟩,⟨⟨Z610,Z3304,Z610,Z610⟩,⟨(R Z1347 u59 59),Z3980,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1914 6),Z2586⟩,⟨⟨Z778,Z3509,Z778,Z778⟩,⟨Z1480,(R Z4066 u106 106),Z1480,Z1480⟩,(R u121 Z2107 121),Z2698⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z2857 u127 127),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z3787,Z1004,Z1004⟩,⟨Z1638,(R Z4146 u127 127),Z1638,Z1638⟩,Z2325⟩,⟨⟨Z503,(R Z3155 u127 127),Z503,Z503⟩,⟨Z1174,Z3920,Z1174,Z1174⟩,Z1809,Z2458⟩,⟨⟨(R u6 Z650 6),Z3321,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1383,Z4000,Z1383,Z1383⟩,(R u70 Z1951 70),Z2627⟩,⟨⟨(R u65 Z830 65),Z3589,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u90 Z1518 90),Z4082,(R u90 Z1518 90),(R u90 Z1518 90)⟩,Z2201,Z2747⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2884,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z3829,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1687,Z4162,Z1687,Z1687⟩,Z2354⟩,⟨⟨Z529,(R Z3210 u122 122),Z529,Z529⟩,⟨Z1212,(R Z3937 u127 127),Z1212,Z1212⟩,Z1837,Z2475⟩,⟨⟨(R u7 Z697 7),Z3378,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u90 Z1412 90),Z4018,(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u71 Z1997 71),Z2655⟩,⟨⟨(R u90 Z886 90),Z3623,(R u90 Z886 90),(R u90 Z886 90)⟩,⟨Z1544,Z4098,Z1544,Z1544⟩,Z2229,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2800,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3708,Z937,Z937⟩,⟨Z1599,(R Z4118 u106 106),Z1599,Z1599⟩,Z2259⟩,⟨⟨(R u65 Z408 65),(R u121 Z2943 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1100 70),Z3879,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,Z2390⟩,⟨⟨Z577,Z3276,Z577,Z577⟩,⟨(R u90 Z1309 90),Z3966,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1884,Z2541⟩,⟨⟨Z751,Z3445,Z751,Z751⟩,⟨Z1459,Z4039,Z1459,Z1459⟩,Z2048,Z2684⟩⟩,⟨⟨⟨Z162,Z2819,Z162,Z162⟩,⟨Z978,Z3758,Z978,Z978⟩,⟨Z1622,Z4134,Z1622,Z1622⟩,Z2304⟩,⟨⟨Z477,Z3098,Z477,Z477⟩,⟨(R u71 Z1148 71),Z3906,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,(R Z2431 u127 127)⟩,⟨⟨Z618,Z3308,Z618,Z618⟩,⟨Z1356,Z3986,Z1356,Z1356⟩,(R u6 Z1923 6),(R Z2592 u122 122)⟩,⟨⟨Z787,Z3515,Z787,Z787⟩,⟨Z1485,Z4070,Z1485,Z1485⟩,(R u58 Z2134 58),(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2862,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z3801,Z1022,Z1022⟩,⟨(R u1 Z1647 1),Z4150,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2329⟩,⟨⟨Z510,Z3186,Z510,Z510⟩,⟨Z1184,Z3924,Z1184,Z1184⟩,Z1822,Z2462⟩,⟨⟨(R u70 Z668 70),Z3333,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1393,Z4004,Z1393,Z1393⟩,(R u7 Z1965 7),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z837 65),Z3596,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1523,Z4086,Z1523,Z1523⟩,Z2214,Z2751⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z2890,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z3849,Z1057,Z1057⟩,⟨Z1704,(R Z4166 u127 127),Z1704,Z1704⟩,Z2363⟩,⟨⟨Z545,(R (R Z3234 u59 59) u61 61),Z545,Z545⟩,⟨(R u121 (R u90 Z1246 90) 121),Z3942,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1846,Z2482⟩,⟨⟨Z709,Z3385,Z709,Z709⟩,⟨(R u90 Z1416 90),Z4022,(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R u71 Z2003 71),Z2660⟩,⟨⟨Z899,Z3641,Z899,Z899⟩,⟨Z1553,(R Z4102 u106 106),Z1553,Z1553⟩,Z2233,Z2780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095575 ok1095575)
