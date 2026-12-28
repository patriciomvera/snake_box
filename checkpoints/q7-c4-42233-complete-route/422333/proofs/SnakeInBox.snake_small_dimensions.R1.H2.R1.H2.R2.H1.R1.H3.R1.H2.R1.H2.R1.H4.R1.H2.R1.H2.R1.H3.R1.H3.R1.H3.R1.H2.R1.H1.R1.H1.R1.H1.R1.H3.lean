import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1866923 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126456722931776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11437260579666835849238) (lf 123709890977949) (lf 141304358953183)) (node (node (lf 100065692762246) (lf 136355548954736) (lf 100065692762246) (lf 100065692762246)) (lf 103916399665309) (lf 1062975421309026468) (lf 3162383)) (node (lf 125905424130211) (lf 14161584323) (lf 1071985919098699946) (lf 12483338298)) (node (lf 12685025453) (lf 14966972619) (lf 111225898279995991999184944) (lf 15704342552))) (node (node (node (lf 1613957) (lf 17046683720) (lf 1613957) (lf 1613957)) (lf 35737953558569) (lf 9298167940976408625308) (lf 70927023841393)) (node (lf 10537361557) (lf 1564735) (lf 9076870068535266164902) (lf 3473719)) (node (lf 88859811084653856798556166) (lf 125908377247941) (lf 139104396091621) (lf 196615)) (node (lf 16040452267) (lf 14698569923) (lf 9445818463007429755056) (lf 138549740404776))) (node (node (node (lf 1695879) (lf 16643981398) (lf 1695879) (lf 1695879)) (lf 136902151184565) (lf 123710025113761) (lf 141304359002361)) (node (lf 10671579287) (lf 105015911309471) (lf 57731139051561) (lf 3359079)) (node (lf 89464347826477860678582280) (lf 129206509478091) (lf 69826572574823) (lf 15436144742)) (node (lf 132504104607917) (lf 8120967255) (lf 1693423836756508728) (lf 105565330604086))) (node (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (lf 855787295844221082) (lf 15772442787) (lf 141303956250817)) (node (lf 2617548835) (lf 106115691421881) (lf 1117024664621465768) (lf 3539321)) (node (lf 129205167038635) (lf 14027432133) (lf 131407411994799) (lf 15033171985)) (node (lf 1387141674337476644) (lf 122610379350219) (lf 1040443) (lf 12482953274)))) (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 135802505322663) (lf 139103053766861) (lf 141304358756543)) (node (node (lf 102814874558611) (lf 139654620758136) (lf 102814874558611) (lf 102814874558611)) (lf 106115557138605) (lf 1612349146718330918) (lf 3211553)) (node (lf 125905692598437) (lf 15235342531) (lf 68726792478821) (lf 1089622)) (node (lf 15906349229) (lf 16040845519) (lf 132507192074449) (lf 17046683672))) (node (node (node (lf 1368199) (lf 125358553464916) (lf 1368199) (lf 1368199)) (lf 66524279136297) (lf 123710025195679) (lf 70927023808609)) (node (lf 12684894365) (lf 69823350956087) (lf 66527500755045) (lf 3375425)) (node (lf 100617059377319) (lf 8412670172895966150788) (lf 139104396091565) (lf 12214919222)) (node (lf 8781505959783715651750) (lf 121510330785941) (lf 1859795) (lf 105565196386356))) (node (node (node (lf 927837191354318982) (lf 125358956118106) (lf 927837191354318982) (lf 927837191354318982)) (lf 1531963) (lf 1153045214564941984) (lf 141304358969585)) (node (lf 14966579351) (lf 140200551833775) (lf 136904835916005) (lf 3539303)) (node (lf 101716705222821) (lf 120410416439491) (lf 69826572574767) (lf 16644104312)) (node (lf 8855301943827497287824) (lf 8120885273) (lf 141303956185273) (lf 119858981978166))) (node (node (node (lf 99516339626131) (lf 136354743648356) (lf 99516339626131) (lf 99516339626131)) (lf 1548349) (lf 13134568226422339960868) (lf 9482770504547611443392)) (node (lf 15235063971) (lf 141300197744825) (lf 131407546245291) (lf 3416479)) (node (lf 129205167022243) (lf 15906480325) (lf 140203773452463) (lf 11274616856)) (node (lf 103915996995733) (lf 122610245066955) (lf 8389500989) (lf 126456320278586)))) (node (node (node (node (lf 1597587) (lf 14630469704) (lf 1597587) (lf 1597587)) (lf 9076626847213796245654) (lf 123709890928797) (lf 140203773386943)) (node (lf 120409073901723) (lf 139101174472861) (lf 131407277777095) (lf 3522857)) (node (lf 8412490009117514285188) (lf 1613893) (lf 139104396091627) (lf 15301910628)) (node (lf 7449468967) (lf 132506252353743) (lf 132507057660081) (lf 11274879016))) (node (node (node (lf 9887797121271134814212) (lf 138552693194836) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 66524279119913) (lf 140202699612319) (lf 70926889590897)) (node (lf 14832607389) (lf 106115691405495) (lf 62129454243913) (lf 3522881)) (node (lf 127005875298467) (lf 56630687883331) (lf 9298240007368016167084) (lf 589831)) (node (lf 97318524526761) (lf 117112082825364) (lf 17114800375) (lf 119858847760436))) (node (node (node (lf 1712273) (lf 138553095848026) (lf 1712273) (lf 1712273)) (lf 103916399648939) (lf 15504023779) (lf 141304358904001)) (node (lf 87046200935750735069642768) (lf 9371810785588751548574) (lf 136904835915945) (lf 3441009)) (node (lf 8560081976655523119240) (lf 981897982156300482) (lf 132507192090831) (lf 196625)) (node (lf 12148170899) (lf 8120868937) (lf 136905708339384) (lf 128655075131446))) (node (node (node (lf 810733704834072708) (lf 131956831289446) (lf 810733704834072708) (lf 810733704834072708)) (lf 35738221977629) (lf 130307497681093) (lf 3219847)) (node (lf 12013887651) (lf 141300197728441) (lf 131407411962059) (lf 3383707)) (node (lf 3288703013) (lf 5436465223) (lf 9372026984762365821102) (lf 12885426200)) (node (lf 846777897163571348) (lf 999920078253867162) (lf 140754468831452) (lf 138550948364346)))) (node (node (node (node (lf 565253) (lf 15704342600) (lf 565253) (lf 565253)) (lf 35737953558581) (lf 139103053717661) (lf 1153061708313116862)) (node (lf 1286173) (lf 9298023808194401697964) (lf 9076870068535266394310) (lf 3473717)) (node (lf 56628003282983) (lf 55531042086981) (lf 130307900350669) (lf 16644087928)) (node (lf 12819243183) (lf 1080987069898653840) (lf 9445818464107210014928) (lf 125355600674856))) (node (node (node (lf 918828892453732484) (lf 15301640278) (lf 918828892453732484) (lf 918828892453732484)) (lf 136901614297269) (lf 1843297) (lf 70926889525313)) (node (lf 6375596055) (lf 140200686117047) (lf 62129454227529) (lf 3391845)) (node (lf 8486322021408760414342) (lf 126457193447558) (lf 9298240007367613317292) (lf 14630838362)) (node (lf 132503030849705) (lf 5839167561) (lf 17114783927) (lf 131953475846196))) (node (node (node (lf 10403111059) (lf 128657893703776) (lf 10403111059) (lf 10403111059)) (lf 105015911276699) (lf 15772475619) (lf 141304224751809)) (node (lf 864779649745649808) (lf 96718788228421268288241712) (lf 136905372803241) (lf 3408249)) (node (lf 102816082665643) (lf 14027432139) (lf 140203907735759) (lf 12482723857)) (node (lf 12550824099) (lf 6510157849) (lf 1024091) (lf 139650191573046))) (node (node (node (lf 30238650327059) (lf 131957099724906) (lf 30238650327059) (lf 30238650327059)) (lf 106115557187757) (lf 130307497435301) (lf 3547567)) (node (lf 55528894308389) (lf 9445602264933327044768) (lf 1071986469458690250) (lf 11275378728)) (node (lf 11611234469) (lf 14027448523) (lf 70926084202605) (lf 14630469656)) (node (lf 1499191) (lf 1810525) (lf 139104060407996) (lf 12885606464))))) (node (node (node (node (node (lf 1204357) (lf 128655746220096) (lf 1204357) (lf 1204357)) (lf 105015777091763) (lf 121510733455565) (lf 141304358953151)) (node (node (lf 100066162565254) (lf 138554572243056) (lf 100066162565254) (lf 100066162565254)) (lf 139100906021045) (lf 1062977070777794724) (lf 3211535)) (node (lf 125905692565667) (lf 15235326147) (lf 1941613) (lf 12885991488)) (node (lf 15906250925) (lf 16040714443) (lf 111225898279994892218925104) (lf 16107044888))) (node (node (node (lf 319495) (lf 14227783764) (lf 319495) (lf 319495)) (lf 35737953558553) (lf 1826911) (lf 70927023841377)) (node (lf 12684861595) (lf 35738356244535) (lf 9076870067985174806694) (lf 3522871)) (node (lf 96218610196643) (lf 954875284410613892) (lf 132507057823949) (lf 1105944)) (node (lf 12819226791) (lf 14698569875) (lf 2023651) (lf 139649252048936))) (node (node (node (lf 1433759) (lf 16912449622) (lf 1433759) (lf 1433759)) (lf 136901614280873) (lf 123709890896033) (lf 141304359002353)) (node (lf 12819095707) (lf 140200551866551) (lf 66528037642281) (lf 3408231)) (node (lf 101716168335525) (lf 120410282221763) (lf 62129856897103) (lf 15704342535)) (node (lf 7084346957107568115856) (lf 6510272537) (lf 141303956300009) (lf 12214403126))) (node (node (node (lf 46732801122323) (lf 126459138850916) (lf 46732801122323) (lf 46732801122323)) (lf 855787295844155546) (lf 8634112179769926238370) (lf 141303956119745)) (node (lf 11208532131) (lf 141300197744829) (lf 1117024664621449384) (lf 3187075)) (node (lf 102816082649251) (lf 14832771277) (lf 140203773485263) (lf 15033573472)) (node (lf 1387141674337476628) (lf 122610379350171) (lf 876635) (lf 119859250413626)))) (node (node (node (node (lf 1335431) (lf 139650862661696) (lf 1335431) (lf 1335431)) (lf 7010591510958326464662) (lf 139103053766813) (lf 140204310388959)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 106115557138589) (lf 1612345848116068390) (lf 3211559)) (node (lf 125906229469349) (lf 14161633475) (lf 68727060930661) (lf 14630821978)) (node (lf 8707709976289488486564) (lf 8781650092566125297862) (lf 132507192074417) (lf 98967321215016))) (node (node (node (lf 1630343) (lf 128657088397396) (lf 1630343) (lf 1630343)) (lf 66524279136281) (lf 140202833862863) (lf 70927023743073)) (node (lf 14832378013) (lf 69823216705591) (lf 57731273498697) (lf 3408193)) (node (lf 127005338443943) (lf 1026937276964839556) (lf 139104127590605) (lf 12482723847)) (node (lf 1450033) (lf 121510330671253) (lf 1859763) (lf 12080185396))) (node (node (node (lf 270353) (lf 126458467762266) (lf 270353) (lf 270353)) (lf 105016045559987) (lf 9445746397716005126304) (lf 141304358969569)) (node (lf 14966841503) (lf 140200551833759) (lf 128108608659625) (lf 3285391)) (node (lf 128104984289445) (lf 129206509461699) (lf 69826438324327) (lf 16912449543)) (node (lf 12282405043) (lf 6510256201) (lf 140754200477928) (lf 123157516910646))) (node (node (node (lf 117108525670547) (lf 138553766936676) (lf 117108525670547) (lf 117108525670547)) (lf 35738222026805) (lf 1603338648727093284) (lf 9482761497348356702400)) (node (lf 11476983971) (lf 106115691323553) (lf 130307900334283) (lf 3441021)) (node (lf 837765199746654370) (lf 15906611405) (lf 9372026984762366017742) (lf 12080021528)) (node (lf 103916265447573) (lf 122610245066907) (lf 14020102025498287898684) (lf 128655343566906)))) (node (node (node (node (lf 1597603) (lf 15033172040) (lf 1597603) (lf 1597603)) (lf 9076653869361651826838) (lf 139103322218701) (lf 1153061708850118878)) (node (lf 120409073868947) (lf 139100905971885) (lf 131407277777063) (lf 3375413)) (node (lf 8412526037914533249156) (lf 55530505150531) (lf 132507057873101) (lf 15436128358)) (node (lf 7449600047) (lf 132506252353741) (lf 141303419314385) (lf 11274993704))) (node (node (node (lf 1417373) (lf 139652204838996) (lf 1417373) (lf 1417373)) (lf 35737953443865) (lf 1008928926708908190) (lf 70926889590881)) (node (lf 8117414157133615939732) (lf 106115691405487) (lf 62129454243881) (lf 3547567)) (node (lf 127005875364007) (lf 127007486173379) (lf 8855504637150434525356) (lf 1105992)) (node (lf 106114751783085) (lf 990909030104334484) (lf 16712130791) (lf 123157382692916))) (node (node (node (lf 10134659219) (lf 139652607492186) (lf 10134659219) (lf 10134659219)) (lf 103916399648923) (lf 15772459235) (lf 141304358772929)) (node (lf 123705863954589) (lf 9371810785588483047582) (lf 136905372803301) (lf 3457393)) (node (lf 8560118005452542083208) (lf 1053955576194228418) (lf 132507192090799) (lf 1187864)) (node (lf 12550856883) (lf 5704851481) (lf 140754200363192) (lf 131953610063926))) (node (node (node (lf 954848892909928580) (lf 136354877866086) (lf 954848892909928580) (lf 954848892909928580)) (lf 68723839311925) (lf 130307766132933) (lf 3416479)) (node (lf 8338730055520019054755) (lf 9445602264933595545776) (lf 131407411962027) (lf 3441023)) (node (lf 4094042157) (lf 6376005711) (lf 9372026984762097385646) (lf 589848)) (node (lf 828761849185206420) (lf 999920078253801626) (lf 140754468831420) (lf 139650460008506)))) (node (node (node (node (lf 1122437) (lf 16107044936) (lf 1122437) (lf 1122437)) (lf 31339772813353) (lf 9298167940976811344076) (lf 1148553160883421374)) (node (lf 2214830101) (lf 9298023808194401697948) (lf 9076870068535266394278) (lf 3522869)) (node (lf 56628540153895) (lf 117111747289283) (lf 130307900350637) (lf 16912523388)) (node (lf 16040468655) (lf 14698586323) (lf 9445818464107210014896) (lf 126455112319016))) (node (node (node (lf 9961593105864873607174) (lf 15435874390) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 136902151184567) (lf 123710025212113) (lf 70926889394241)) (node (lf 10805829787) (lf 140200686117039) (lf 62129454227497) (lf 3424613)) (node (lf 8486322024707362447494) (lf 126457663250566) (lf 1957999) (lf 15033171975)) (node (lf 132504104607919) (lf 8120885333) (lf 16577781943) (lf 138550545711156))) (node (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 105015911211163) (lf 15504007363) (lf 141304224686305)) (node (lf 1008894837821505680) (lf 96718788228421268288241696) (lf 1117024664621465828) (lf 3424633)) (node (lf 129204361732267) (lf 13758980293) (lf 140203907735727) (lf 589841)) (node (lf 12550824083) (lf 8120967193) (lf 1024059) (lf 105565599039546))) (node (node (node (lf 47832446984211) (lf 136355146301546) (lf 47832446984211) (lf 47832446984211)) (lf 106115557187741) (lf 1062977070778040516) (lf 3383707)) (node (lf 55528894341157) (lf 1597507) (lf 1071986469458690218) (lf 12080685108)) (node (lf 12684992683) (lf 14966989007) (lf 62129856946225) (lf 15033171992)) (node (lf 1396149973103861798) (lf 123709890978005) (lf 2089087) (lf 119859653066816))))) (node (node (node (node (node (lf 1335429) (lf 131954281152576) (lf 1335429) (lf 1335429)) (lf 101717107957927) (lf 139103053766869) (lf 141304358887647)) (node (node (lf 102815008792731) (lf 139654083887216) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021037) (lf 1892455) (lf 3260687)) (node (lf 125906229436579) (lf 13624729795) (lf 62129722712165) (lf 1089608)) (node (lf 12684992677) (lf 14966972615) (lf 132507192107241) (lf 16643981336))) (node (node (node (lf 1122439) (lf 119860995244116) (lf 1122439) (lf 1122439)) (lf 66524816023607) (lf 123710025195727) (lf 70927023841345)) (node (lf 14832345243) (lf 69823350956091) (lf 1908841) (lf 3178813)) (node (lf 100616656707747) (lf 1026932878448541828) (lf 132507057823917) (lf 11275395112)) (node (lf 16040452263) (lf 981901281160872082) (lf 2023635) (lf 100067638165556))) (node (node (node (lf 1695903) (lf 17046683734) (lf 1695903) (lf 1695903)) (lf 136902151184553) (lf 1153045214564942032) (lf 141304359002337)) (node (lf 14966579355) (lf 140200551866543) (lf 62129453998121) (lf 3424615)) (node (lf 128104447402149) (lf 129206375243971) (lf 62129856897071) (lf 15704580202)) (node (lf 8855234388183685070992) (lf 8120885321) (lf 141303956299961) (lf 116560447045686))) (node (node (node (lf 46732801155093) (lf 128658162139236) (lf 46732801155093) (lf 46732801155093)) (lf 846779546229620890) (lf 1603340847951945796) (lf 9482770506747171700928)) (node (lf 11476967587) (lf 106115691389105) (lf 1925227) (lf 3219847)) (node (lf 129204361715875) (lf 15906513101) (lf 140203773485231) (lf 15704342545)) (node (lf 1387139475112755220) (lf 121510733439131) (lf 876603) (lf 123157785346106)))) (node (node (node (node (lf 1597575) (lf 14227767368) (lf 1597575) (lf 1597575)) (lf 9076653869361651925158) (lf 123709890928845) (lf 140204310388927)) (node (lf 102815008776339) (lf 139101174472885) (lf 128108608643239) (lf 3309863)) (node (lf 125906229502117) (lf 15235375299) (lf 62129722662957) (lf 15033171973)) (node (lf 1433647) (lf 1712209) (lf 141303419347177) (lf 100066832859176))) (node (node (node (lf 40134926082057) (lf 131955623329876) (lf 40134926082057) (lf 40134926082057)) (lf 35737953542169) (lf 140202833862815) (lf 70927023743041)) (node (lf 12684861589) (lf 69823216672815) (lf 57731273498665) (lf 3440961)) (node (lf 100617059360931) (lf 1630279) (lf 139104127590573) (lf 12483354682)) (node (lf 62126769446959) (lf 120960574963908) (lf 1728691) (lf 116560312827956))) (node (node (node (lf 1319057) (lf 128657491050586) (lf 1319057) (lf 1319057)) (lf 105016045559979) (lf 1153045214564843680) (lf 141304358969537)) (node (lf 8191210140627843104918) (lf 7084410014100092207262) (lf 136905372803303) (lf 3375473)) (node (lf 128105521160357) (lf 129207314800843) (lf 132507192090855) (lf 16912539772)) (node (lf 12550840499) (lf 8120967253) (lf 1153058410315186360) (lf 125356540198966))) (node (node (node (lf 117110136283283) (lf 139653278580836) (lf 117110136283283) (lf 117110136283283)) (lf 68723839311931) (lf 128108474425541) (lf 3162371)) (node (lf 12013854883) (lf 106115557171377) (lf 130307900334251) (lf 3539325)) (node (lf 1053937981860438178) (lf 8707854109071898132676) (lf 9372026984762366017710) (lf 12214255640)) (node (lf 103915996881045) (lf 122610245001371) (lf 141304224653533) (lf 131953878499386)))) (node (node (node (node (lf 873787397950718084) (lf 15301640264) (lf 873787397950718084) (lf 873787397950718084)) (lf 9076653868811560468630) (lf 139103322218653) (lf 1153061708850118846)) (node (lf 837756402579759250) (lf 139100905971869) (lf 135805324288167) (lf 3391797)) (node (lf 8412526040113757855876) (lf 55531042021443) (lf 132507057873069) (lf 15704563818)) (node (lf 11879702699) (lf 1008921229322190992) (lf 141303419314353) (lf 119858042454056))) (node (node (node (lf 1679517) (lf 14630469718) (lf 1679517) (lf 1679517)) (lf 66524816023577) (lf 1144037465621381278) (lf 70926889590849)) (node (lf 2214846487) (lf 106115691405471) (lf 57731273269289) (lf 3318163)) (node (lf 6715398561535624495238) (lf 113263053914246) (lf 9298240007368015970476) (lf 14228185172)) (node (lf 132503030849709) (lf 120960574849172) (lf 16712130743) (lf 126455917625396))) (node (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 103916399583387) (lf 15369789635) (lf 141304224751857)) (node (lf 123708011454623) (lf 1581121) (lf 132506789388457) (lf 3482023)) (node (lf 8560118009301034123400) (lf 1679437) (lf 140203907735783) (lf 12080783412)) (node (lf 12282388643) (lf 8120868889) (lf 1040509) (lf 136351656640566))) (node (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 95509714830349899919622172) (lf 130307766132901) (lf 3449251)) (node (lf 1351717) (lf 9445602264933595545760) (lf 131407411765419) (lf 1187973)) (node (lf 4094009381) (lf 7449731143) (lf 9372022478413690945710) (lf 14227767320)) (node (lf 846776247694688404) (lf 990912328639266970) (lf 140754468700348) (lf 12885491776)))) (node (node (node (node (lf 1220741) (lf 16643981384) (lf 1220741) (lf 1220741)) (lf 31339772813337) (lf 8265136760400524181660) (lf 2105473)) (node (lf 4093878293) (lf 9298023808194401632412) (lf 8781695141208057757862) (lf 3359031)) (node (lf 56628540137507) (lf 125907840311491) (lf 139104127639757) (lf 17046741118)) (node (lf 11745452199) (lf 14295916739) (lf 9445818464107209818288) (lf 128654135607336))) (node (node (node (lf 1302663) (lf 15704342614) (lf 1302663) (lf 1302663)) (lf 136901614297257) (lf 141302345490653) (lf 70926621089857)) (node (lf 12819112095) (lf 140200686117023) (lf 66527500738633) (lf 3457381)) (node (lf 8486322024707295297670) (lf 113813212455107) (lf 62129856929895) (lf 15033491552)) (node (lf 106114751766697) (lf 5839167513) (lf 1144050661371723958) (lf 139650057355316))) (node (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 102816351084699) (lf 15504007331) (lf 141304224555201)) (node (lf 1008911880453079184) (lf 96718788228421268019740704) (lf 1080992019110461608) (lf 3449251)) (node (lf 102815948431523) (lf 14832738507) (lf 140203773485287) (lf 1187912)) (node (lf 6863008549520194945170) (lf 8120770585) (lf 1040491) (lf 12482838586))) (node (node (node (lf 47832447049751) (lf 138554169589866) (lf 47832447049751) (lf 47832447049751)) (lf 139101174472891) (lf 1062977070778040484) (lf 3178765)) (node (lf 95119098552483) (lf 13356277955) (lf 1071986469458493610) (lf 12214902838)) (node (lf 15906218155) (lf 16040730831) (lf 62129856913457) (lf 15301640216)) (node (lf 1396149973103861782) (lf 123709890977997) (lf 14093889002892771967038) (lf 123158187999296))))) (node (node (node (node (node (lf 1597573) (lf 136352327729216) (lf 1597573) (lf 1597573)) (lf 135802505339063) (lf 121510733455517) (lf 141304358887615)) (node (node (lf 120407194837147) (lf 138555109113976) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021021) (lf 1612349146718330950) (lf 3293455)) (node (lf 99517413531813) (lf 14161600707) (lf 68727060930667) (lf 14228168788)) (node (lf 15906218149) (lf 16040714439) (lf 141303419363561) (lf 16912449560))) (node (node (node (lf 1237127) (lf 123159530176596) (lf 1237127) (lf 1237127)) (lf 31339772715033) (lf 140202833862875) (lf 70927023808625)) (node (lf 10805813397) (lf 35738356211743) (lf 62129454243941) (lf 3277119)) (node (lf 127004935774371) (lf 1026937276495052932) (lf 139104396091597) (lf 12080701492)) (node (lf 16040583343) (lf 1744981) (lf 2023603) (lf 102266661453876))) (node (node (node (lf 1695919) (lf 123159932829786) (lf 1695919) (lf 1695919)) (lf 864792845495992488) (lf 1013431976714698912) (lf 141304359002305)) (node (lf 12819095703) (lf 140200551866527) (lf 132506789404901) (lf 3457383)) (node (lf 128104984289447) (lf 129207314784459) (lf 69826572574799) (lf 16107233392)) (node (lf 8855301943827497320592) (lf 5839069209) (lf 136905775456441) (lf 12214517814))) (node (node (node (lf 46732801187861) (lf 131956697071716) (lf 46732801187861) (lf 46732801187861)) (lf 855786745484361882) (lf 1603340847951945764) (lf 9482770506746634698944)) (node (lf 12013838499) (lf 106115691389089) (lf 131407546245323) (lf 3391869)) (node (lf 129205167055019) (lf 14832738501) (lf 140203773452495) (lf 16912449553)) (node (lf 101716973740197) (lf 121510733373595) (lf 745531) (lf 125356808634426)))) (node (node (node (node (lf 1335443) (lf 704584) (lf 1335443) (lf 1335443)) (lf 9076653869361651925142) (lf 139103322218709) (lf 140204310257855)) (node (lf 120407194820755) (lf 139101174472877) (lf 135805726957799) (lf 3375401)) (node (lf 6641602578041397330052) (lf 8338874188302428700867) (lf 132507057873125) (lf 15033475168)) (node (lf 7449485359) (lf 62128917192777) (lf 132507057856721) (lf 102265856147496))) (node (node (node (lf 79174032212100) (lf 136353669906516) (lf 79174032212100) (lf 79174032212100)) (lf 66524816023605) (lf 140202699612367) (lf 70927023611969)) (node (lf 14832345237) (lf 96114251527134608856825886) (lf 66528037642343) (lf 3473729)) (node (lf 127005338427555) (lf 56630687899719) (lf 9298240007368016167116) (lf 12886007872)) (node (lf 62126769446953) (lf 120960574963860) (lf 135255098540210) (lf 12080300084))) (node (node (node (lf 1450129) (lf 131956025983066) (lf 1450129) (lf 1450129)) (lf 105016045559963) (lf 1153045214430625952) (lf 141304358904033)) (node (lf 53330676293657) (lf 9371810785588751548590) (lf 132506789404841) (lf 3408241)) (node (lf 6789194545579406164104) (lf 129207314768067) (lf 140203907735787) (lf 17046757502)) (node (lf 12148170915) (lf 6510256153) (lf 140754200477880) (lf 126456051843126))) (node (node (node (lf 117110136348821) (lf 128658296356966) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860085) (lf 128108474425509) (lf 3195139)) (node (lf 15235080355) (lf 106115557171361) (lf 130307900137643) (lf 3359103)) (node (lf 1053944579064422562) (lf 1695823) (lf 8855513644349823500462) (lf 12482723864)) (node (lf 846777897163571364) (lf 999920078253867210) (lf 139104127525053) (lf 136351925076026)))) (node (node (node (node (lf 303109) (lf 15435874376) (lf 303109) (lf 303109)) (lf 1515577) (lf 139103053717709) (lf 1153061708849987774)) (node (lf 981871590655615122) (lf 7084401006900703232156) (lf 128108608413863) (lf 3424565)) (node (lf 1368103) (lf 55531042054213) (lf 139104127639781) (lf 16107217008)) (node (lf 11879702695) (lf 1080978823360118928) (lf 132506789224625) (lf 123156577386536))) (node (node (node (lf 1679533) (lf 15033172054) (lf 1679533) (lf 1679533)) (lf 106115288719541) (lf 1144036915530023070) (lf 70926889525345)) (node (lf 4228112407) (lf 140200686117051) (lf 66528037642341) (lf 3375461)) (node (lf 8486285992611741450374) (lf 1035941177349128326) (lf 9298226494919463764140) (lf 1106006)) (node (lf 106114751783081) (lf 6510272597) (lf 17114783975) (lf 128654940913716))) (node (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 105015911276715) (lf 15369789603) (lf 141304224751841)) (node (lf 123708011454621) (lf 35738356260913) (lf 136904835899561) (lf 3375481)) (node (lf 8560118009301034107016) (lf 5436448837) (lf 132507192058031) (lf 12215001142)) (node (lf 12282388627) (lf 8120967241) (lf 1024107) (lf 138550679928886))) (node (node (node (lf 47832447000599) (lf 139653412798566) (lf 47832447000599) (lf 47832447000599)) (lf 106115557187765) (lf 128108474179749) (lf 3482023)) (node (lf 55528894275619) (lf 9445602264933595480224) (lf 129207851638955) (lf 1089560)) (node (lf 11879686315) (lf 7449862223) (lf 1974385) (lf 704536)) (node (lf 846777897163456660) (lf 999919527894007962) (lf 1153060608667254972) (lf 116561118134336)))) (node (node (node (node (lf 1351813) (lf 16912449608) (lf 1351813) (lf 1351813)) (lf 66524279136309) (lf 9298167940976811344028) (lf 70927023841401)) (node (lf 10805813403) (lf 9298023808193998979228) (lf 9076843046387410583718) (lf 3424567)) (node (lf 56628540203047) (lf 125908377182403) (lf 139104127639725) (lf 1187975)) (node (lf 12819226795) (lf 14295916691) (lf 9445818464106941382832) (lf 131952670539816))) (node (node (node (lf 1433735) (lf 16107044950) (lf 1433735) (lf 1433735)) (lf 106115288703145) (lf 123710025212065) (lf 70926084087873)) (node (lf 14966595743) (lf 105015911309487) (lf 66527500738601) (lf 3539301)) (node (lf 89464347826477860678582308) (lf 120410416455883) (lf 69826572574827) (lf 15301927012)) (node (lf 132503030833321) (lf 6510272585) (lf 2039929) (lf 102266795671606))) (node (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855787295844221098) (lf 15772442819) (lf 141303956250849)) (node (lf 1008911880453062800) (lf 96718788228420168508112928) (lf 1117020816129425576) (lf 3473785)) (node (lf 129204227498147) (lf 15906480331) (lf 131407411994831) (lf 1187926)) (node (lf 1482805) (lf 122610379350227) (lf 1040475) (lf 116560715481146))) (node (node (node (lf 86871553228934) (lf 139653681234026) (lf 86871553228934) (lf 86871553228934)) (lf 103916399665325) (lf 1044961022799544484) (lf 3195149)) (node (lf 99517145063587) (lf 13624713411) (lf 1062978719843958954) (lf 12482723845)) (node (lf 11879686309) (lf 13893198023) (lf 111225898279995991999184976) (lf 15435874328)) (node (lf 1396146674501730326) (lf 139103322218715) (lf 141304358953199) (lf 125357211287616))))))
set_option maxRecDepth 524288 in
private def p1866923 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19cc0b481610e1e14ec27984e9031a153c2ae82c710b6215c13081d3039a076c2f987cb0f66005430e86470c821ff442e8219095e225c36b867b0d82121c196830f06ce00e420c83cc8ce719cc13085a70bf213a430d467384ae17d430185f909da16ba1a5c355010a059c0b481610696211c2ef85d910c2217c46a88d711a619cc30485f48ce702140b0816902ce0d2c42385d910be0d542ef886111aa235c27c851110b6145c42a850311a6098446481d3039a187432386410f961ecc3fe885d043212dc44a86d90ce61ae42328311075a0f3246bc4e90c0a17ca46ac5ab09da17cc304826091a713e42f688c904ae183c2d748c984c2169c30a434b8ec61cf438783f511a221842ea885f0696102c01c4355810a059c0b487630e7a1c3c12a835510c2232442f85d9108e02341fb88d1886210bc02448c986aa218404281610ec61c3c1438683119200e2467c5b708b216ba464c837115617c420b88c7904e0ee440948c38d82121c25285ca8cdb000407d866c86ab021412a816902c21d8c39e870f0baa177c42f8847050e00e41a5c40907ea02361d183a1002902163b1870f010a02342d485ab04ca0d2c1aa88610baa177c42f8847050e0a141fa867f881200e21aac34b010a02342d5826504ce16a43b1873d0e1e0b1c162818d009213f4341885f0bb2211c21783f68697021404685ab04ca099c3b1873d0e1e04ac43082c7058a01241a0834d0cfd023604287630e7a1c3c046886111860634280835504ca098c0ec81db069600521aac73d0ec6023443088c3031a140427d80850e1e1a0c1a2885f0bb2211c1a68049058a0d5413348c3811a218404287630e7a1c3c163826304ce16b40ec81db002a0d1427f868310be1764423843107ed1a0e14388a4868b1d8c387834f068a19fe42385d910be0a1c1428038811b02143b1873d0e1e17542ef885f108e02341a7812b04ca0d560ec81db002904ae2ea885f050e19fa046c4ff114a0a1c20582650b5a0fd2042c7630e7a1c3c04280a3011a024404988bd0136063443085d50cfe217c4528354813713ec280818906be00e2046c08501461d8c3878847011a176446140858ec61c3c04280930112211c2ef85d910c2217c45288ab0be502163b1873d0e1e22f40428091011604ac00a81d904be026c27d8501114a0d3442f80490baa2322042c8c710ba1c3c39e88bd108e177c2ec886110be021400a81d904be0a8404d82c3056e13ec3e587fd0a06144428b822510b6215431e84b7112a1b5c36c867b0ce61a7435c81fb0d06119a042c085012e029405088470bb2217c463885d0e1e1cf445e88cf04be026c1a58500919f16b40e981cd0bf217d43e587b30a06144428b861d043e216c42a84b7112a233636c86730d72119418883b31142209a042c8470bb2217c2ef8861118e2174387873d117a1d8c04282c7114a097c27d81d3039a14ec2a7855d0be61f2c3d9885b10ae187410f84af0b8220dc36b867b0d82121c465c32f1025231e387873d117a23342d381d904b2005409588471196177c2ec80c510c2231c42f412b8ec61cf43878091011622fc1a788a50a02217c2ea812a919b1c3c39e88bd0ec6097c061809b09f614041af834b002a232c045834d007201240c381a301e5232e42380970bbe1764052886110be19042fa434b8ec61cf41a7834b108e01242ef88c9858a218204dc0c30ec61cf438781a70092158c1c1886106aa17542ef885f108e022c452408d908e176442f85df10c20d543b1873d0e1e09a412780a304a609f414282830ffa00e43d9834506ba0d0404d808d018a005423084fb0a76153c2ae885b10ae231442e85b1118f190430b48c58c7a08bc25785c10dae1b6433d86730d821a5424481e10d07045c07a80f28137211c2ec885f0bbe21843b1873d0092025c2b2805d09f6114c22c85f110aa1874321864110b612a442e822f112a1b5c36c86db0cf619cc33a869d0d821a5435681e103c603e407d809b0f2d19fe3b1870f0baa177c42f8847050a0d1c01c43558ec61cf438784ff09fa117c23080150126023442385df02570634430409b8e1e1d8c42385d910be178c42c88a50bbe218439e809700b204ac04d84fd031b15942b18048813701841aa87630e7a1d84386835d06820d6c024856509f606a42d181ab0766085416c82df104e1f2c153809b00ca00c4068867f0dca1a22095c06106aa1d8c39e87610e761c3408b88c506ba0d041ad8049031a04ac09488570f9612240fd83b30a860a9c413803b00ce1a0c338c0310ce219fa462c4ff09fa116429d848910ad230e452885e918314f424448bf88be0d3c27f48bd88be118400a48bb800219b6018866d0dc619f245cc6d7116f1bc434e48b5896e119a459c5b10c82184a458c641079922be2ee8861115b17d4455c6411153223442e48a78d82121a452c51f0a3a00e2451c1cd04ee0982450c3171025227e0f787b2913b00ec33786e50d05226e33a86ea91330c0c17f84f8911b223441b4897895e170244ac4b70b81224e18f83b0912312bc25b885708a22152447c22f0f810f5e446883707ae203a446c3c1078a204a439c8690f8208bc3d24869843e08943d444a9895221a443984a7110112a62548863095e219a254c4a9096e21c21e6c88d079a208c1e08826879b0f341dd8836911b20bc42083b710b9) (ReplayFast.packedGroup 6 0xd7c0be803880eb01d442c85d710be17744308085115a04740d5808500ea21642ee88610bae217c2f188470ec61cf43878287050a00e404683f107e6169419f812b0c35023603a88590bae217c14387630e1e0a1401c827d0ffa023408e81ab010a177443085e3108e1cf412780930c3618642d185a50b6216dc32183ef10ba215c42d83430a7a0bec00a408d823a021403a88590bc6211c198808c823b01d442c85e3108e1774430873d0ec6234416281ab023a18542d888a886df14f442b434586be0fd20d5c08500ea21642ee88610bae217c2f188470ec61c3c0d586050bea0a1c14280390be20d7c1a285ad04a60fd21a2c07510b21774430873d0ec6178c42381ab11a215a442b855b10b6175c42f80850c0a18440d085f5050e1c3c14280390be214ac42a84a706d2140c14187b304fa1ff41348837034a10c4305853b04ce024c1f5888d10ba0dbc3e58219068a19ec46588c2868b1a4c0f1806107660d14413436f80fe08520d5c08500ea21642ee88610bae217c2f188470ec61cf40d5860702560e0c1f9824f0be90bee03a88590bae217c134828304aa23143d941ab810a01d442c85dd10c2175c42f85e3108e1d8c38781ab011a0a1c01c82fb0b4a17fc1f7834b86be17c2198c5ad04a60fc217dc07510b2177443085d710be22ac30b41ab80ea21642eb885f050a0236042807510b2175c457885e810b01d442c85dd10c2175c42f85e3108e1d8c39e870f0812102c01c8285010a169c046812b0356047430b41ab91a20f8c0ac826282570b1c1628048823b01d442c85d710be17744558860811b02140ed873d0e1e076400a85ad0b4e01d442c85e3108e175c42f84050bba2184217834907ee09644588616810b01d442c85d710be178c42384090ec61c3c2058039050a10142ee8861010a097c0be834a810b021403a88590bae217c2f1884708121d8c387840b00720a1420285dd10c21cf415b82c705860b143fe80490f962344046826507ca024c27982a10e7a1c3c0958015023a215c22e85ae823b175c42f82fb10aa177443081ab10b6129c08e42fb88ae16ba08ec5d710be177443081ab10b6141408e41ab8ab2190c309411d8bae217c2f1884708121d8c387840b00721774430811d0c3a17b4320864310ba216c2d78225112a14f407486db031619d40d586d10b0104761b785d710be178c42384090ec61c3c2058039080a209c2ee88610c2614ec2ac885b023a0c5423286b70cf61b042438331106d04ae1b782a10bae217c2f1884708121d8c387840b0072101441385dd10c20bec09586130a76159c2ac8857023a216a1c6c6b906831ba436c411d8be6140c296818710aa129c08e82170432227a08ec7610e761c341a083450cf61a740fe883700fa01ec08e43458d6e12ba1a0c1fb09120936350811f8daa1b1a08ec11d023e2274000412b8c3a181c320864310ba216c2d78891044a0c2422a845b0b820e2c42a88570db60e34282853d0cea1b442bf408d82ba096c04683f6810b01d442c85d710be178c42384090ec61c3c2058039050a10142ee88610e7a0f841f3826504c205f40ac82c70c0601241c188bc80eb01d4413812b09da218203ac67710be01d404281610ec61c3c126835d083200e2126c67710be04ac430808500ea13dc277816702d205843b1873d0e1e17e42f8834504a20954126827d050e005401c839f06820d6c2d780490766180402980df019904ae33b885f00ea02140b3816902c21d8c39e870f0bbe04ac423834f069a0d1c0468015009200e404981db08161af2276c3a709e61d8c042807502c21c3c33b885f09ea0a1c01c835d074e22c427644f58cee217c042807509de17e41d3867710be021403a84f509de059c0b087630e7a1c3c1ae8039014a180c45082c700920e0445ec8b10c252286042807509de19dc42f81610ec61c3c1ae8039014a180c1d384f51162185233bc075010a059c0b481610ec61cf438785d50bb22184423834f069a0d1c0468015009200e433b809303b60b1c05882608c07169c2f9860304c11af613080cb07e119de03a808502ce05a43b1873d0e1e17542ec8861108e0d3c46880150ce7024c1f844ed810a01d427a84ef02ce13b442f85f7049a04ac30a886089db1d8c39e85d50bb2218442388d10c2501d604281690e7a1c3c03a883709da00541cf88c68c8f19dc35e44ed906e0e7446344af914211921aac07703f9063608d81fa80eb02140b381610ec61cf43878075031a21842ea85df10be211c04880930116012445e88a5007213e4204838907dd063603a808502ce05843b1873d0e1e0d5442f85d9108e0244049808b11a2063445e803907de0dac27c4355810a01d412e83550ec61c3c25785f90bea233c28188a509da145c288861d0c8e190442b80a10b5e215442d87fd10ba12a42dc87cb044a233444b44af80ea02140b087630e1e029401c8417114a0d541a5c8b10be501d62578763010a0d541a583f7108e177c43085d910be19cc3878075114a17b420c861309e716c41e64075895e1cf43b1808506aa0d2c1fb88470bbe21842ec885f0ce6058438784f90be6168c2d58459117a187432386430c82186c42b87fd10b6217415082c30f96089444b86d70cf61a740fe807500be02bc01c8417079912be39e8763010a0d541a583f7108e177c43085d910be)) (q (ReplayFast.packedGroup 6 0x1c1c39a47038e061cba37ec6fd0e511c4e38d87448e1f1c3c39e47118e321d02385c71d0e7d1c0638a87388df71c1439946f98df61c9a37bc6f70e451bd6389872c8d6b1c4439246878df21c7a276c7010d6906ae3858686809316cc0d540258dea13b200dc01b0049003600680488017002c02440098012012200ac74700291cde39b80148e6b1cd400a472f8e5e0052394c72900291d163a680148e7b1cf400a47418e92005239fc74f00291ce63a280148e671ccc00a47278e4e0052391c72300291cb63a080148e4b1cfc00a471f8e4a005235ac72d00291a1e39c801489db1c7c00a403f807e005201ec03d002900ae0158014805300a400a404180820052013c027002900ee35a868700750bee23082fa855f150415744c1898213b202ec05b00b91ac61d186b08aaf18dc496439989ae22721cbc5bb12190e5625688fe824311742ab40d18b66227a025c04b01a1008e0118120835711740d5433b8cb2252a19cc24111a508fe11f89428043008447343378042239219ac02b06690c9e0158338864700ac19d41c980560cda0e2c021064d01460288398838701441ca407180a20e5a00ec01d00e101ce00e8072809f013c0e240df809e070a06cc04f0391013602680d881bb013406e402f809a037a012c025005d036e02680da823b00ac08e407f804e01fa041c027010502060138080827700a409d4135805204d20e3c0210645045602781c6803f007c08a4139805204e209ec029027904de014813686530084194432580420c92195c0210655044600f81108227007c089410f803e043a4a0c04d128124761ad891c8537008414d496b819e08b416d4969816210844b3c037053d25961a684fe92c70d3427c49618b360df42d0495f869a11642af84f8904720341df882292bb135c2e8495b89de0fd236ec1e10d2f1b7434b49598b6e18524abc5b10c292556062826092a7144c28a803892a3058412f46818d0200ea4a7c17d02d9064e0c9819103f525362d682608eeb166c1b2859e8cdf0f1c3ba40018cde0002468c8d104bd252e13e85f2929303b4075825e928f05b412f468582f2097a2a2c53b0c350abe2a1854500761a14157494582d2097a4a1c10b11a5250605d809f01b5035606a8091019924fe26b85cc8d9b15fc360c6cd0d8124f64118775078e2032480c823078a2032298c26704be028c04d45238a4a148a297c52f006e14c202ec05d120124ee25d88f4927300d4019853285a30e6c20285f511de0b3e1f7818901460d2c01c421385a2010c167420b8426169c10549378682078249ac419082e00e2499c413082a00e2498c035006e0a5a497c5b10c92172a496c38f0a7a12c4283857e925707cc0f780ad00e524a63f5826d100512be257802108fd249e11082a303f522f601488bc924b156c491c2c50c29248626984828d8f03e436388fe923f1d2402446e387e20fcc18583528d031b8c34046c78d8e078248ec2ff06a51a9e24386a708c9246e00e80ad0d51246600e802107651d7e1ff875e922f0b0c10a4583835e160a35dc6dd0d75245632685ce9227198436a46b389ee0fda351c6b30d45244627b8266921f016c04a490d88a222c60e585ae8d5f1b4c35746d58b6622c2237c46f0b5d1b4e36a86d29217141423343a5801e004c1d246b18022024c35846758dd619d434b81e300c20ec23afc40507991d7626c85ca8de31d7c3a983c70eb91b3637886cc921315cc27c4907839a0982482c53d090d240e03681f4920323dc2d748ff81f2119a47ec4c90ae523ee281846491f3046c244469f8dba1a7a362c6dd0d8913b607c81e10d8e13b247bc00f0022118a457c5b5115d23d60d78580914f0e8c04a438d871a119a44dc3ff0be91ac61a983f68cf319e435846e591361aea337c6e50cdd19f6197838f0afe1b3437888a6806319f401848f3862e1192478c06503c50a6e17f835b06510a6614d8033053123be1cd83f091db17d42f984190d5123261c988c88db70a4436d48eb86ca0d8423d45578aae04bc24d48e986d600e420a853691cf0d9c19148e586ce0ca246fc8df11ca1e4425d881491cb131425c879891bf237c43348e3852217d2470c5f10be60a3c33f48df903613043cf48dd91ba205c260879a91bb12ac25687908cff102c33f48db8336166246cc18500711b2e2a7808c8d4f13cc35b46858d0a1b2c35348d7865e121a46ac4530b5d234e0e6827703dd23462d584fa919b08e42e848cb8126099a291c52300711a4633c86909193148c2d046a98a4e1aa2463c89b0d2d23162a084869187159c30948bd83460122458c4cd0b9522be11c85ce8d4b1a5435542758d4a09d2374c2410b9d1a5637486948d731ba435c46a98a5200e234ec69d0de21aa2456c321007122ae2da81cb0472083a454c34d07ed22862968038913f134444ec2450b991b9e37486e6912309042e6488d916e1a4a377c39b0ddd1c361a783f68ddf0fec1f8469b8cf21a6a36dc28f00711b1e32386988d7b1bc437746a18db61b74368467b8476173233bc23b0b9d190e28b85f28c17090433085cc86830d0434a4603839616d411c82108bff197c2e544f584de0782279c6f10d8113b618b846a86970d741a544af88fe11f41b48322823b0e1c08e42fb82d214020d5c12709a2127a095c5b30b5d04760d38048811b16c43248612810b) (q (ReplayFast.packedGroup 6 0x13b253dc8ed146f195451b4a7982de062a53bc40f0cb617c253ac4a5093e1bd2539c0a705ed29c60528096926f087c49b85c094df11642db84a294db07c40fa8243022129ae1d786f7079e1c1a534c6fb0e2a0f1c37b428f80060a3a336c6450be1197613985ea862b0c6418a866c831f013422541198232063c244428f8cba0a3a533c4d90ba50f261e4871094cb11642b08a3894c7157430a4a61818201fa52fc64b0b9d29761f78a5b871213e252cc563085e186a52bc61b0b0e185a52ac1a3026d1b5632486d494a70a0c0fa43c987921bda0b8c17105b12946267849a949f059c1334a4d834e0b4a153c167058a099a03ec219054e01f40fe4a4b89a21742384c5cf0b96135c12347058c72142c2f540078dee0ef438a4005876e1c52001c007000a000c37b8709078e1c12524c5a30b95291e09a84a287bb0f7437b43c987921c52522c39b0765223644681e285cf0b9c2244a438b4a184a520c43107dd28fe1e186f6947b191430941ad84a205aa0c9c1ad0326160251dc4270c2d28e60b384fa946f1d043884a35855207ea25fc4bf01f20e361c685c087a30f4437d4a338cc61ba2518c32f120928be1de86f6945b0cd42514a2b856e193430b4a298a16005245dc319062a22ea513c38107e9289628d85190071288e01a80330a6d28861498295007123662f985f108fa02c446c4a1f850a0a1c49a803906d217c250ec2d1080a17d42f88285050e0da401c4789908a1e241e3882094370ee44104a198b4e0984133817b053d1b1e130817b04cd0abe25383950d8e046c35b827309e622dc24481ff03f602dc1574a1784da262a350c57f0d42170250ac90704ca067c4a74a13821611f21bdc0f906f5284649d86cf8d721b3a1bdc6bb08cd0bbe20785f10bea06241bd803906ca111422782ef017f02fc026437b815202b41bd4a0f8586097a3b1c76300160024387466d81ee19b24d3c459134d283611c820c94171b042c04a098ace186a503c45b08ba1c0236ec273045a1b72456c3af076202c445649738b5625ca40ec00b001a009a3c2c81d0ee61e141e28776903b2074420c3dd078e210240ec81d140b0f244074a03906228063c383d3103d27fe1d9882a93fb20741e9878493f70f441dd880e93f30e4c22249f7838216721a0c34103c523c611688f086f7195c20783b5089e11241bd836100e1261e17e832492170e6c1fd83ae897712ec07c890a851f261c20a828e93eb20641e8882a914314ac45049f3814e113a147c987135a0a3c49949f18b6613342e842338466033c16e49ef85fe27b61ad832493d727441d949e990c20f643c449e78bc2268a4f2c77b10260f1c41b49e386b60fd24f0c1c70901231e46381e293ab27541f749df8a1e11ea4eec3a303ae16ba4edc1d513b311842d749d793a20eba4eac0c507e9274e09984a293a3028402a801c939f145c2fc49cd86b2070a4e5c26d019e0b6a3aac7550012003400586f89393002c34349c780161c424e2c3470385270e1cd83ae93830c7c1d64291880a17c42fa839b05220b3a4dfc5b3094526f64b081c2937717d42f9852d0cfd26e6229847c8323202c15187d8831f063c0c8813e91c7102c47149b788c2057c27d49b5801a002401449b388a6146c24049b188a2131c23e49ab815a0eba148c2910db60d2c1b483f513560eca4d7c1e300c20eba167c5f50be20b3c1f8498d930e1024205898c935b22942f9491987022472168c4050bea17c40c4839b12320b444d480ad00720d2c1fa89ab80aa250a4d4c39b080a0eba4d3c54d0931269623f847b030e043a4c8c85f1322210a4d1c861108a0efc410498f8f66263c3d749a18992267e2d985ca933b16d42e5467b8b6a19ea155c2ab03f9266e1c383349333114426485b30931265e1ce831f061d265642a883907861df21e0c85f110e0f0442146778b6a19da4c9c4cd0b9926461df881e931f0efc3d5498d914a1b6c2f9498b835e1c6a4c4c6a303f526163f288278fbe0edc3f04823930a208c41349878be217d414888a4930b261441b83cf0eed26161de83b70ef5260e1db88348453260c11482310f49260e3c5821f0f1926062f085df0fc525fe0ad84fc92fb05a429840db817e036a4bdc1a1034a03ca4bcc12f094525de4a984f892eb011c1c089738a021c7c0b549718bb6175c3f5496f807a0104219496d8f061dfc2ab8772929717642eb884c854b0a9415587c09287031404a489d8a121192433c89d10f21424433492d871215cc0218434921b11840e785ae91ff010401e843491cf176c2ea87f291cb0e7422f85ae91a7032403f473f87ae1cfa462c45b09310dbe1b78858913f227c3c682230ed1227e11982210ed92276283850b10c91d3e3bc80770f911d361d880af07591d260e8839f0b5d1cce37884030e651d1e2ec85db0fc51d16027818302ee13ea3a0c70f07821c5239ac2ff06361cd2397c00f03a21cba39fc85d10820f0c3c2473d83ba009c014820a8e7300d404a4737805600a4251473589f21c7c29c471d81ca1c72399c3e1080e1c7c01c472f80da1cb60f981f1030a0442394c39b069e0d1c1f0832507591c9e3e181d503ae1bea392c45307360c7c391c34f061d1c7e27c817d0a011c760bc810e8e370a8c110811b03f61c6634e82d88d8f12b43634717894e231200ac71700291c5638487368e0f) (ReplayFast.packedGroup 6 0x2de0658954813b086c08d84ad01f211ac35b86bf09e622dc348869b0912122c0fd81ff023204fc0f081e506ea02dc0b982d7013a1a0413a41a58b4e16ac24f88c5034a04d2206c6f1081a104401c48478c5a0aa42fe4827904e222c2ec8852904f17542ef885088331bc414a88270a2e17bc39e851f014a02bc20c8415108e0734132816914da0f321c6c4b7071926163788009001a29a2423c6f1052a209c39e84150832211c4c2492b89fe13e40d0816a904f1bc442385f305060a5414988ff0fca24ac4134af18de2002c004800d09d92bbe27c8af509f9260e2d1860d09f1211e378829515de179c578829311fe211c495898310492bde378854f126613f430a8af588c22bce0cf816a95e31bc42f3829515de25f420a8847083220942f3898295df1bc4204840b135a25f214ac6f1052a17c2525c5b3149524562d8891494cf046c25a848a86ff09143308a66860b0dfc182835095db1bc41a380390802021c1f84aeb8ad2186a569c0c115a52ba6045826483270b2c1648754806300c40c9868095c3156430947ad95c21eb2063c0c700bd2b9e038844495c32b843d74ae58b3605dc06f44ab862e12aa571c54b0d452b861dc87aa95bf0c5c19784ab89561a9a56ec35d06a52b6e3f380f90f1d26ee3d487a704da26ea56cc3f707de029404a4ad78066108256ac7ed0a161f9a569c05901292b463d487a50ed61e9c11182a313952076378800910392b3e0b1825e959b02b414f4acb847a099c075813695930b24562426b857a0b1c404826b0fe12b1e2b18612958b159430a4953834e15ba446c88d06a9228e378800b001a0024389457b90861e1c1e3881e8af306942b6c6f112a506ae28581aa867b117c19e456b843a0d52250c6f1014200e224ec4a10939107e2b580470ad9106e20d8035083d0c562bc857a802f005c18a433d867a228a25fc231097d272e31d89ca8e6b0c0c39a4975871225d2518c4b1146125e622e8978950f11845434a5f8b62297a537c55d14dd283e0e98a0e932f16c43c4454988aa265a238c4710a9106b607881ac940f116450346f58de2002c004800d0de91c0e378800b001200343814a6180b22982561c6f1001200340058736917b1bc445e49538016254a560c27d0be923a6007810511d12afe0ec85ae957b16c42e54abb86160d4254bc1cb11d22a5c0078a548c17134c3054ab980ca08740f14ab78c76197255ac335093d2ace2db85ae956303b409a4aaf899216cc2e84aad81da04f2088c0e502212aae14185f8925f13644974aa98486173a070c0e108cd2a9e1da83af073a0c92506c1cb14191a8e11084ad0236122436486a314692a9628885f08e6b0c7c39a4aa38ae613ea550c5b90572185a54fc2d301d6099a54ec3a10b5d2a6e111806504e6223454d4673874619ca1bbc07303e90dce1b983770afd2a6e154835495330d3c1f74301860216ba54bc1f300a623a20e4c309039115ee281857b0bf209a416c4a9581260992549c27303c523ce1818328897312e44794a9181260fd2547c303064915261818436855b0ab42a485fc8943168c2504a8d8b7616ba451c519063a13e41c3830e846f0ac411b80a1114508de11b81f0951716d426c823d0b992a2614181cd04bd298e2db8a6293db22644f64a55842229541074a8782d213fa53fc1f303de02b453f4a85839a07bc541c27f050200e2540c1cf08ae07cc0f7847d08fe02b41b48a7f831200e237ec1d903b61bf253ec5a704c2099c058817b007123ce28288f294ef0dac058803894eb289c20a88ff0d5228de14285f2944f17d42f882870d510a5639e82950be91d5e15e861688d31d5c0058009001a1bf200cc019002e11a2512c06d00de025a3a9c39b144e23ba37bc7530016003400486f6944308640fd4a1f815a007250ec6f1125506360c681fb03fa046c03b877e93771e2c3da87a50f721ea43d387b30e3706bc31f871a831b063441d4003800628724dac003143d26b60018a20903b000c40e48a1800622824c6c003144925f600189ac91b3000c46c48ad800622b2177c00305dd0b3e00182ce92ef000c4dd496f80062632470c00311c1254e00189b48523000c1484935800625f201fc003007d24ce00189768e67000c399403d800600f2013c003004d010600180408053000c014402b800600aa39bc0030e6d24ae00189348a47000c29148ff800624ca298c0030a6123b6001895291d3000c49548a5800623b244bc00311d11aa600186a88db7000c36d467f800619fa042c003010900e600180388137000c04d473d80062292341c0030d050abe05880a504c506ae10d82ae804b009439e81ab0b5a0eb421bc36906490096001873d035616b402080250a422284295871500e20ebc21b80a7088e1bdc1e1870e886f000c02081ab0a2e14ac1a9802511421cf42d6803d075e028405683f50bea25bc32284368e7b1bec207828d8e1e0efc38a41ab8e2a1bec0d5840f077e1c3a0d5c5f10356195c0f4c70f147e1c520d5c5f90be20a34381861d035600540f48710835b05ec0d641e98006169c2d685ab005200ac1d781e90e7a1be434a822f0db2225c53a85c08e7b09a403081e90df208bc0f142f1800623fa146c003051a0b8c178827d0e7906ae53b81ab146e17c253dc0a3012906ae0018a77004a29ec00184050356009449a82850bce)))) (q (q (ReplayFast.packedGroup 6 0x49442e4b2791ce17843f849e78fde0f563ef83d50edd270e0d3819f09f52276311888a90bb004c0e281c708ae11dc01a835b10ba21de06580c307e52176007800b117a02540cf83f50b5a03ca3a9c2cb0592002a327c0a101290f064f387dd0fc20efc3f24147828e22241e0888a824b193c0928045001e1d4c04a80a113851ebe36085568e971ed43d787b714621eaa076c5b7094603b42d746b78b5e03cc2dc813a8c9f004c327833f038d193e599847708ae04940228013001e278401a80950c672d041f943c18c662182104c095006a071a092c04703b204941e087530736096c327845708ee135426380f30b5e082409d464f8782004c192835b0926193a1bac62310421e8c43f888b10da211443b87d9065e22741ba86b68c9f0e6c1f78425150e1d4c12785f915e918a6212873e8c4717542ee887c828f188c0a388868c47187c314885e892f193c22243c1824a004c1e084d303890f0659c81251666188c00981c706b62a1c1b08b27092e161c22283c08c4710bc2ac8496878306f41e04493885e2cb20a3c62310b904960ec8047024a124c3a9839b04b62d0c0a3845708ee135c59d85ae828f124c3a9824f0bf2051c3a58381084a2a1c57ac1bd13211d9e1218af48e97124c1cd801316520fba04ec86b0e961d9c43a87a10fae02743dd4b4388ba04aa249cb3309262d062128822967f21dc2ee886e92db25b43c04b3d90e20cbc40d4b3b8b6a2cde09d80f28c4b1894442862310b51896310863710c10f5e4428625100906f62ea85d710fd04960a381d9008a0f5c22b8477166e1d4c1cd832104b6093c04585af01e600e424a81251642062c0de84e0966f2cdc59cc42507992cde1eb849388ee115c0a381d90026071c24b835b150e0fcc20f825b092603ca1ebc01316522ccc1cd8147150e0fbc21283d710f6177444446698bf217c413e8668966b16f42d7414783b2011c00982c3085e051c2d88b3508ae11dc26484d70b5e04ec1cd80f3038e096c1ad83f2966b10bc0a385b103b22ccc1cd83ef0b5e0cfc5474b3380260712597c6390c6e1ff2595c6790d7d2c9e521833f14ee17e2521c3f3049e17e20a3c1d91656115c23b8a430ea60e6c190825b049e022c55984e101e600e40a3818a94872cac2178b2f1186004c0e3835b06c20fbc5218b2707992cc63e187d30fa21f3c2ab87ca965f10bc303849788ee115c0ec8013038e0d6c1b083f30716096c193849701e5230e2db88c2965710bc0098b2b165b0fbc1cd81c49657004c594c33f06492c9e0d38b05088e111405e86070016107c1a68a8687bb01041ee8634964b022c0568264923700e41a3891a9647073427d851311da2ba60ff8ae89643068c1694b1f83b6099a54cc3a115312c1e0058b0685270a4c29485f294a707345294b1d87361d4c48e83f4963710141cd89350be2145c45080a3015a1d4c1fa891d07652c662ce8599032a05dc26a80de962f157430d4a11897614145084b1585920b2c0064b1387621d3400e4a3d885628f2588c01b029d29462aa8a50961f09cc16d4b09960a2c22586c071089d18c63188884961706642ce4b0981960e240d38b07801200343854b058712032c0d3800a9607167c2cc818301bd2c061a7892a82ff0034004800b0e2904560aa815302fe045257fc03906420eb257ec13305920832576c42915d9250607680e702a1013e1b58659009e0bdc055803902fa098c12f89410176076c1ff8096809f0dac0c18039014a0abc130819503b2013c288816c85eb091417982f5037a02ac01c458d8b2a16340c5428985160a2401c46a58d4a0fc257dc39b11de1a961f7808b068e00e216cc2d90d4a07824a8c28512a108ae1158771044a1db2115c23504561f0205fc44f017e11123f1c5e50bc61f8a57cc63109861a82119c63f035e08ca57ac0ff03dd149e2fa85f10a4e25da579c77707b2203a569c04d089905960b2800a950b1694541c5690c290496098812509c1164e223859308912a0613280c3012d29fe2d6806f03e929f613d8279007129de1438285007128262fa85f1050e22824dac65b1369266e24d899b093d05d62d2842b141105c60ba817094eb057412f4a718c2a185c0d083890011289e12d8af28de31bc453b4a138de229f24e4c6f114fd271e3788a84936b1bc453a49ad8de2289a4c6c6f115010a3e378828e80071bc4001497d8de226d24bbc6f11359228637888a092df1bc44c649558de225f246cc6f111b122b637888ac85df1bc417742cf8de20b3a49ac6f112ed0b4637882d092671bc44b748e18de22382148c6f10521247e378893492371bc4499400b8de2002a004c6f100110036378800c8a471bc429148ff8de223fa298c6f10a6123b637888ec920b1bc448d48a58de2229244bc6f1112d1aa637886a88db71bc436d467f8de219fa042c6f10109006e378801a823b1bc408e40398de200e204dc6f101351cf6378873c8d071bc434148c584ca097c0618a708d371bc42b68009001a002c015849c8d231bc4203840300711a0637889ad0be6061c0fa46358de200344e344f38de210bc218891e895b18542bc821489171bc40858a1308fe0da453f437589e6299a16bc449089a0d8c0384275920a09340fe41ff8de22a0a0fbc189030e07da0f2c6f10e7a13ea0b9c6f1001a272209fc0a515a5046631886351009) (q (ReplayFast.packedGroup 6 0x27b60928329080a25c238dc7f110be1f5c404887511061c6c3d047418b5e1d043a482468e8300fc0e7824689e713cc006800b00121d024f1c3290736049447e801112570bfc10448fd824a0d9c192463583aa075c02046338c622474004820984120fda318c045018624741fb4329824a0c761b3832a841302940618094824b0494104831d0c6611b423b89c306520c7c1cd8b4d064218c431a8a9100821bec47984d3099201c42b984fb02c2095c01c8b59086a27cc1d746358c620e6c4e1867315f623bc0208161049e096427d818b11aa162c24785728c630e6c31886110c1e13ec12b85ae8c630e6c57d88ef02c2096427d860d11a90ca619480cb063a0824319846d13862a4447e8125170618d41c4800d0df618c447948fd8c6611b418e820906521844307863509f60fa412b88d486530c741048b83065121de0ff81f48c670c74319839b10ee17e41428287049e278c01c487791fa18cc18e8877125608245a689ef0c6a0e2458485d5114523f618e88770412184447e492b863a08240d388fd93de18d243bc88f0c670c741048125053621dc48183290c6618d41c48b548c6b13e427e85a904b60fd2319c1a7113200fa194c3ef07e616a412d84fe863b0ca418e831f024a2d34104846d138618cc4ba800915e218d42f0870a91e700241ee4635863a2d34104832908da270c092831f0c6625d400486fb084e1c541df87628c670e6c59788ee8c63134c47e431d84120ca423689c3024a18c40658975001a0c721ddc009077618d2318c209065211b40928a9906390f46061803d07460fc218ecb83063a071a194c631024a08241948b4d111e18cc008800907120f42319c12504120ca45a6839b13de0fd404a803500662a3c49543d193da0f4419246318412069c4f682e286530a6c43b82e306521ce41f78975071223cc1e8c03715dd0ca614d8633001a0fd419485a9063b00dc49542e3834e25fc5774209824a18c423b8b7904122cec17185f10bf2093c1428287049609f458e803906b60c744818a4307ea00a401386090b4a0b4c10885c913f90b8e0928631041211b4171831f07362c745c4809304b216bc307890085c70494318847704122cec5bc84a505c6134c26484d71706240c1e88901074200345a08b8892031c2c42ec5dd0e010f4648182c3056e21743818469001a228c37a81730e02005446081af0c7214f42838a0a85c70494318847704122cec5bc82e3152224041e84b898ce62dcc1f74b3b808e067c0cc8b51123a240c1fa803f049e022c18e8b3a952300241c0890293fb2e0c1e4890387462a42171c67316e60fbc1d083d0841308244b885f105c617e2417c1d11205187e4fe882e828f051c2128b07001a002430f88a287770f34212800d001205fc1dd8706967315c45614901967200321e8c71107a21c1a310c9fb12010ba6310888b110e189c44142e785d20b9a5c3c7f1170b17844454b8386b60bfc0e34b8180da01ac14c8b3b831600e2104c2090bc90f5e1eb8b3b0c72202a5bbc5e10fc12d8e40c83b910790826318846d024a08241cd8b630c122c6c4b84b6396ee16e45b14209841218242f8897096ff1f843ee8b7d878e1dba002c3a107461c1c002870e96f71fe43fa8801146220125bcc045123a21da104c12504122ddc1d083a316a200f41664b7787e20fbc061891d16eb011c16642098c6211b409282cb0b722d8c1d083a316e608241f94b638b5e0fc41f7805b16e518c63188b63163a093c2fc8b75056e06f25bac63116c6049458e809316e6093c2fc8259169a0c440de839b07de0a8425282c510ba109c307800d11461c0c38787010d6a142423286bf0cf216bc231874109e6133426886f7002a08cc0b94b73923a0bfc0204b71848a13725b7c1cb03e52b6e56d87a696db0f643bb4b6b865e1a9a5b4c819169e21625b3c91d07dd2d9617e833496c718c41cd8b1d01862cbe32783ae8c772cbc402863b10b52d8640a8839078e1df25abc3610385223e1cd89ef07dd18c614d8631111e17e41278b5696bf20645a7c3bf1079223e4478125169e06f2523c4d10b66291a5aec5b503a616ba5adc02714a9187e30f8710969f0a6c43b885d16a9230608d88c0911f18c414d8125058a2d445a783f48fab223c3ea8219100d223e434888e96b3170c2d74b5787ea0e840e2485d885e0fbc39cc3a107460102318c63101862172319c00d00121ce419446318c620a6c1f980cb038a18cc0064b55801a0712318c29b024a010c5a8885d07e917962f285e10bba1faa2f2c7f30bca21fa310c63111121884440464f80aa193a5a9c883101218fc42f497192e21fc42f2887c96a30e841d1803e969320cc599c82107722112312c6251116220c315885e90bb071419580110e710496092885d169a002c5a48b33024a21745a6800b058a2c745a7c24f0bf206f25a5c88b110618b44044b33824a21745a6800b033e069c599845709f62d2a318c61f0c612d3606580c311dd2d2e1cd800f163a193c1d7414d829a173a596c33512f1219e4338b2d10d52cce5998b4988c2270a599c04310ba004c0078b1d012a00d4192485d824a004c42e8b3308ae11dc5a4800b0122032c1f9891d068e071a5a4c1d903462d1e0b180f2968b0b14163800a967718841eb4b2d90fa1414441422b84561702594c5dd10c906f60de889c90bb) (ReplayFast.packedGroup 6 0x2dbc55584e1038e08fc01a83611736221c1e64ba3950e01045d0c4f913ea15ca5cdcb6f038e00d41b083cd02320a6c270823f084e2dce1f984470122013214dc1cd06b60a6c0ff847704be241c1708093094205840ae8b7296df2e6c58d8b6e973f00fc0208b9d807a1d025cac9fb14a92c6e3c2846d172a2e6c1cd8405163617e41908b5912ee0ebc056805700392e6e5ca878500422e662f88b978cae208a5cac337170d2e4e1cd84f3163a2474022864e970f239c5c34b9190061f44437898b0f3924264fa8a5d12110306060807e905b20b440d83b9107d0cde19b8b8c8c630e6c31843378f0a190416885f10be60d9c19b867f030a11b44f04b8f89e216ba5b7c39b13de0c941b386308dcb1b94232472d839608e45b785af01d21cb25c6c57b0bb62dfa5c5c3c70ef52df640d885b077e20fa5bcc3bf10752db61df8b6c96a72df43f04a3b8fea1fe41e38770940b249c411463b8c762d4a493c5b10c9628ea420c11b124d0f161e2884114092dde2b6881d041506460c887f2818303240604b5585521f6a060c0c107e52b562148ad507e52d3647986fa96332c6427d4b178bc217543f843dd87ba1bea56ac0bb089529761a68a5c900f05944034a5b869a296a487c0a3121d201e27d8579100e15ca568c579041529061f883f5085e2472310c5ad0b4a08542b68ad10051187e310861e811f10c4022811914ae169452083f106b624742a7808e95a316b42d2812d04292a362d6897b16a129ce0568a72877710bc1dd4869923a21a4217861894172b0c4bc873686830d042e049fb80a6009a4fac4f9034213fa4f6c9ed0a8217843f649ed8bc21fa23a0c7411145056e0ad89ed007d25fe2b2897e93db048c07940fd81fa03ca4f1c5eb0bb62b524dbc9b7137716dc58b49b788b2257c53184310c0a29bc2db84fb033a2b0a4b2c61b10d20fba47ec10703dd221e33280be90ef06dc17940c5911e2c7406283ae90d30e0c48e47778fb60aa43df475f93de2752318c4f3075d10ee230816509f5057e230815f09fd023e043808f087600e2279c3ef018a0fd221dc9b700790316062864e878b1ddc1e28772826704cc10a432990d21f543d242e593de0c941b383ee849706ec2ce422b885e10c4279418d884e1cfa092cad10f6504660928367031a046412583a105fe0c0c4b28631065211dc18f8b5d05ca10ec11582d3067606f22cbc81b107e16361e387828a7f16342a0853f10dd1636438854b10f108ae1158285037910ee01c840110450ca60c6824b12ca0e84318830305fe04640928329080a06f4172c3a113c616c44dd426b884a0e2a125c119031a04941b3824f05ca23f423684770992135c4f0839b0d22092c13542e5824a0d9c08c824f031a23f4236847709ae27841cd84050d2206f4125c2c5056e16c406c824b0b5d096e0e68876849f134c1924119824a1d7c1728a0b063e06341d089650c620c0c17f824f023206f2115c19f0332062a08cc3a1094a0b0c15b89e307ee0964559822b023220c44fd888684571ba411586df023e27b42eb89f4849f282c23b818d05ca0e844b2863105fa0bfc09283670e7e100401c843b07420fdc12d824f0316165c2c64a7987ee0294210496586060bfc1d084ff1386226412d83f701962592521c8830bae21e24f1c2c5085e00324ddc3f704b216ba4bac1d3151922060b084fe8b1b16340c58a430b160e2c006487b89aa0c92318c0cb0c6121de0ec81128f5313fc1a687418baa2c1a374c87b0bae221a170c1cd10ed09ae4e1816109f613fc12bc34d0ae5092e12b824b03150636092836713c611b423b82e11386063413589e10c6b0fec1e0426b802608244ba80cb0019086e5bb8844831b0b844f1846d138611dc092836714f2082444084d30992135c4f085b107360fec20384050d2216bc31a86e9031a0af43d48740831b0a8416689bb031a176c135871a831b1f943df87ed0f1e1f6c3b7821b031a1a7411949bb93761eea374c5b10c5e0b3432686e88c6b0b2c31a8b4b95e2176c4514a7987c2184427c488185c20494104873f07f600823a0c1dd121e22a4004463388da16dc4af84cb119e15745b28ab1094508261d082088c5f16bc48681d1007918ae2dc88b0841300441a7820885c30b842f2443d887a18ac42d862d0ff918ae315862f100910f643088850c7e202a21dc425087a10ec521800c8c1f100401c42e193c60b8418f8633084e208a170c12511020fec17083c085cb04944fe888085c30494440869113c60fec31980cb07be11dc23686090c1e10bc39f84d70b9e1d0415d82e105ca002c53c47418b5e080c0658741059924ae01f82cc877700fc1dd4633824a18cc00883a112550f5e1eb8b4a96831f7c59dc5e110652cbe3ef87dd07721f82585c0af016207d2319c12511020fec1e081251102101c4f1839b08da18c43198b0b0b6216bc48783f7123a0e0c02386130c9a0b32585c9fd02491d2e3a587b893db21f440f884310ea28c44414633859216e4319488180420492403c0f3007d046608c88810c72201a319c6330c6a16ba4f1c12513da278c06583e105c623f444c8965871200323d4c15f001611844b2426f84de09b43d44b0980be00f2577c5db0fcd27ce1b389f30655290e0d38b0a93e70e6c4f789f30649282e092832913fb0fec39f49f380220822330c66113ed))) (q (ReplayFast.packedGroup 6 0x464236847714ba06b426a822b04f60d6c53b818d04f60fb40f58a5d04a2099c0b08167007202b45cf824b152109460ed8251007e2a8a115c9cf078a06345d083ed045609820d6c47708da023c00f8b6f023206b44e78321078b07640b4894901e50c860c6814707da098413181db02ce00f41ee41ad88da023c00f836116de046419081ad04f60d6c1f68b8303d629dc115827b07da099c0b089ab007109ee1fa825509fd06b61b0846d14ba2dbc2a78431084e03f427d843b16ae00fc0d6816111aa246c300827b16310c8600384e083d707640f5424b8192017a07ec43103b6024c1538a90811f0d84172801f16de0d8435281610ce604642368477011e03f412f81d9079103f61f7834d07e20244352816109f615e4339833102b603f45a6408f96de007c1b086a502c211b427d8477000e023c0c5858b09c1023e00f8b6f06c20fbc1a683f101221a940b0846d09f615e423b84950ce6001c19883bb0e2600fc23684fb09c2153c3d4401f803e2dbc04783c50dd104b62ad86510495007e00f800709b5007e5b7812d003e023e4da873e803f001c2368477003e04b426a81bd16de0d840ec85af011e0c8421784270c022d5c335432183b20fbc247891d02ba011c35b412d96de0d84236801f03b216bc23b8007064206f433485f9050a123c2128429025a16f2247c3ef07e20d6c045803886531f44154880286432dbc1b0846d003e076423b8007000a0464520809106420fbc21789590016048c27043219482022c23681d90b5e16e4252835b10d200e430e815d04be09a4142827917061ba419485c10db21b7c34a811f135e1d2a00fc36116de2e2448c89030e021654114400796de0464003895f14ca007c0ec8169001600960488266803f001c00f845906c22dbc08c8321091e128c0e280250b5d123e22c85a7091e17e44a884f9050e0d6c01c44a383b616ba24ac36116de12543524321800e0c8400f849396de11ae4f781468643257c08c8335136d007e003845906c22dbc08c801f03b2247c24788d4803f0d840038b6f14ca11644ba8633098e257c00f89cf0cd20a1414386a5007210a41908a9102fe08c65178706803f0d840038b6f14ca11644ba863312be046400f814706b60fb411885a704c2099c0bd8039015a1d040648b0884632354115c1db173d051e4818b9e824f1754389401f96de19cc1e4400786c2001c5b7812705ca27bc4ea84a5000a133c0e28903023208ac0a38325006e007c0ec8629025d051e18887110df200fc35a868701f208c423586470dbe170430e814712fa17da115c9ef120616dc4bd84930aaa2d941158979007d049e003836116de04642658b1d0122024c342890109c60b94093873e82970e141c484a2824f049c22e81d9084a002c0978163029606a424785ae8d0b16dc4b2842f16ca165422e800b0ad2282a2cac427007e08aa265c007038904be22e8959025e002a114c5dd0e15001e1b08b6f000a046423684c70996001c58e8321011600e411481bd092b0a142fc43bb82ba03ca114c09312ea16dc559896504a6076421385f90e221bec39b80150d0e1c04389870f045214ec283838f15f1001e5b7836108da131c23b8b8312060fd44ea83ef077616542d78495037a17e412a80f3000d16562d381d90b8d0eee55981d907750d861cd81c507360e8c5b78b8306c22a1c00343618b2a0e6c5cc85a90b2a0e6c23b89e106c200dc01a8685064e2e0c2698b6f000a04644d88a05083e0e6c41185ad0b520a6c135800b12b2058c4a48267053e0fac3318444940b0e6c50249b18746221a342c4c9038905160a281a88b8f00fc020803d167116561cd861e800f001c38341eb82d2099a002cb6f0232073400281eb06ce0eac34881ff0d0a0b820f5c1eb16de00141cd85950b8e27bc1cd83af00da07a45558a870af6175c479cb5f00e9171e00281eb121601b408c892707362dbc2ca8aab13de2e7c5558a87037916560e6846d08ee0c842d785c7138d07ae39f800507360ebc036806f16de2aac08c89b103d62a144f7832505ca27541b083c9084a23cc0058595037602fa542c11916de001455581eb07360ebc4d8806d13de138c17289d5084a0f240e6845d01fe049c4ac41eb87360ebc4d8806d150a27bc26f801b05ca275421283c9039a03fc0058163024606e412f81eb029d2a1626d89b180da01bc0e6832103fe00e412f816102ba221e4438712800b0084002497b884e295c2d283ee800b00140e248f3839a1174005812f02c606a4133848f07d616ba335c00b12b225ec0cb859c825b002c0968958892f20ec3c987f9107a2b8c3e3429b812210a41f9400596de046414d846d000a134c264882312062aac4938ba3037905d649381bc800b11dc2368b6f02320a6c4818aab039a125c4d881c7006a0d845d28005079a11dc4d8866508da2dbc481844515aa10945b281750cd616bc24a89590df600fc4794959968e002a335c5a514162a3459c417593ea1d02002c5b7156605d433589590c2e2a1400285670862002a0bac5b71206109c0ba83f313762bac048800b1146221e2eb8700892f0f345b781cd02320a6c443890308ee071c01a849706c211b45b9842508520f24005816304ce03cc1f5812d16692dce4818ba516e5125e0e38361092e0f325d2c1cd04ee0dda24bc427092d2e6e2a7891a910f) (q (ReplayFast.packedGroup 6 0x9ee2d683e50d8d09ae01f856e849f11dc236801f027200141b389e117060e841fb80a5007222040de83ff104506c603982e0829f007c30f4117872209aa00fc139000a0fe408c8311094a0e6c2038691080a0fec0d8801f0b62001c52b861b0c3a172429d824f04f60cdc00882ff07ee137404a8045008615bc45f801b02ee05e40a7811713222bbc1eb85db0fd10f5e24486c30d721b9c23285e913c509ee0d88139000a0d9c127801f023216c430d853b14ae10141cd84a5062227bc54783f7031a219c13d85d71086207c43a8b6b10d509ee432881910de2dac41e424f803e06c42d8800507f60e6c18f827b16de076426541a9820e07ca00fc139000a093c20284070736007c5b7801105fe0c0c1fb8095008a06a200fc00507f6093c202811915ea1a4400f8161117d094651f817e849f123c00240fd85c207340bc80fc803f1014348801f0b5611843638093173d007e440816107ce0d3400f86c704a2098a09cc00506ce1e14127813906eb13241954139827204643c28927049e208a09cc00506ce093c195878508d600141b3824f04ba0dd408c846d08ee135c09c89e086eb1894263843c8273004c30e83e107fe1004212843f01d20f5c01c8ba1083e04e212ec4d30655093e2358785000a0d9c08c840507f6093c30e84c9099a0c9412e8624849f00141fd84050f0a11ac30e83670232124c2d885cf049e18ec1ef8b70849f0dd41274493800a0fec20284ce88d71e14002811908d6249c24a81190f0a11ac4938823092611ac1ef80050d2210c4217811907c60f841b383f909b60cdc006897f12e1136e36385ab11020c442528325001a0564131826910ce15ec5b086e50bd50f7e002869102321e1449385b107c60f7c13d831f16de007c265c1db03d1131e32c88e088d7001423583ff092b1014411446b800a0d9c24a832b09962bd426580050d22131c45f816108d5133e3488493125a133c26ac9910bae2da2263c00507c6046426344cf800a0f8444c84fd02c22dba265c495000a0d9c1fd832a892b1254411800507c6046418f8691098f2dbc00f86c703b60bc224ac785099211b4249800507c210940d4cba1037904e60d9867705ee04e40bd81a889271e1400283670232093c249864906e9124e002878509a60d9c195848f880a06f4002878509a60d9c19583fb0d22093c45f8161078111ae58b89a287bb1f743c888170f8621043fa43c58bb61f9212ec42f086205140064127833a049a0d8c9fd000903161bd86ea803f07640ae8266800b001400883a105fe0c0c3c280c5003e0fba062c5f90be20fd44ea8b5904a629ea00fc0c5000a0bfc181801f12e105d62da8a0c829b0e242b840e9884a10a400640c582ea001417f83a107ea022c4ea80c50f0a04641e2842f001a208c2d8830305fa0c7c18d85af0072094c12e825b036203a40c5860502990f265bd8802878b05d400282ff0606007c57a4175800a0bfc181801f023205d43c2425b82b213742d985af04a6096c0c5819b032e26fa1bac5b10791031600282ff06ea1e1426983a1002203141e243c9885e10c430a855b001903163c2800507420bfc181801f06ea134c06243c5865600d44a183f486eb1e141ba86550be10dd600282ff07420c0c3c28b5d13aa0f1400f84cd09b2134c18884a506e90f16217822b00190d861dc835b877a1dca198c81510520f4c3be41ad8b4e097a0a2c5b7150504be2dd89d2824f065c0c540fd83fe097a074c159028a062a00fc3a113aa29744fa800c800f16c430b4005800e0d845b7801f01fa00141f783f11712123c198891d04aa2d0c0c2804705ca11b426b812e800b03f400f800706c22dbc002891912060fd412980e90be2170c13d81c5143e26a2074cb6f01fa0d8400f891907ea094c04589d5000e00140938b43035a16c4217800b04f60d6c07480ef04560c9426e8037053e06dc1228b1086b716c42d7427b88da16ba115c5b10c9224920d6c01f037904be5ae8b36824f2464481888681fb007c1b08b6f023217e407e8b89091e076453a40fd9232240c4ea81bd085e221c0ec8acf0015023e2eb8712803f001c1b08b6f0232023c00f867307de0fc43528495066202440c280fd0b62185c30d84f116b103f61ad824f069a2dbc5cf8461025e201a00fc08f000e2dbc08c83c5003e0a1c14285f10072190432b835b12060bc200fc11916de0f1400f808f000e03f408c8b6f078a051c4f7811916de0f140038361000a11b42648a5d04f62e0c128835b07da099c46a8a7d02c2286405688ac803f023c003836116de134c4f781c507ea095427e854f0b0e000c00f408f800e0d845b780050232092c04785f9024e19cc1f783f10d4a00fc020808b02c223440d689270e1e007453541ad8ae613244f7412782322dbc1258007024e03f649380fd03d1049e08c8b6f0496049c235418d89fe09742d74127811e04645b7824b000e0d8423684c914ba24241f6826104c6076c0b38b9c811f04645b7824b000e17e400f85b10c92153c30a401f800e134c2494007800e06b426d811916de007c04783c506c20634115887b06b6240c1fa825509fa153c2c3870b0be2049a1e2ca8707da07aa190c5ab07da24420c6c08f003e2dbc08c824b045621ec1ad89030bf21c4c2ea818d0e15092e0ec89448457001c26f81ad811e007c003836116de) (ReplayFast.packedGroup 6 0x852043c087073603fc24983ad010e1a4407f8493021a26cc4b8415b8fda20fc3cf881b167a1f4c21d880481ff02ec043891b01fe1e14121815b035225c20adc39b02b506a63c285b1073624341218407035207cc389815f8bb613b207fc91b010e25c43c28243073602ec07f815b93de0b9400283ef063614e41d581f681ff1e14121839b0176101c0f981a9173e11840e780ff0ece0eb42018691051227240ad815f04ae0a720d4c4cf03a201b40d4869083e7138c04a832280cf072c2da85af012a0c3458a80671155021e5c387850b6202ec0f980871046249c325861312a628cc470408783e62e1c3c285b10662124c2298823124e192c30985650ac60c8c271846d059a021c31784810746223a236c5b10ca6002c004846c84d71e5c3e58a170ff907ce5c387850b620cc426b80bb0472072c0f988230c96184c54b88e904d611ba0f9c1cb0926114c263862b03e60e8c1d0810516b51426041805e8663280c19888230f0a02ec25288e70b62192c309853b0b2e142c48f85db0fc214243ee491f8bb61f7a434c00910d124762d8864d000e184c15d82bd0ac62bc248dc0bb09b919be3268aa0817725c43c286cb0cde208448d80bb13d1246e3c289710d962d24337c78512e21b2c59343b9877219ba48cc3b90fb91cb611c890d03961cb42d78a5508be27ea488c7e90bb621d2484c85716f2205a377cb2910d9164e2eb883c81770e6c1fd86ef0b2602ec1d7489991022262406c35b1019152e40c854b1041241643785d710e908c60bf800b001200341184901817a1132284c31716d512ae19785090955193e1cd8405059d14ae29584090be104fe32783b080cf0fbc09f83f6802f019c00b464f8c9e0fda1a9c38306a509ae1d183a10e7209aa47dc83b0a7a20fa470c04516e902560228011069202541fb42a385460d52468c587068e13e245fc92917210e1e1c38383061e01023abc045008615ba329c6530ead021e4b784e70802021a453c56312c5183e19b8aed07dd021e04383f289970e6c265851b136605e445f44cb869e2a64265860e911f041401e4887869a1c7a14ec09b02f60a72420c009001628a435a473f911e221a2ddc03506d61a1221dc841049a299a18ec2c7007a070e1d185ba82d7114c18e412d88a6153c287873f038613ec21d8b1913ee04b40b540bb8176193a44cc8ef148a030c327488791de193c5224595869a1652440c9f3111d21ee476831c90d3002c00686b4831b0f8c0c64829858a170401f46198b722b22184c309064d070e30c842f03851cfe01a80370e7d18662a786130c32168c4c1831d13891ace2d480930d66107a403c4fb0b56099a203c033080d1ea62d381f08e7f2e6c39f803889c70e842714763858e2d1400680090e0d1cfe2d1834715ed018e3048a2707ed005e03180168e4710141cd85f50be20a0c4bb836906be1c462798a448e171cf420586830be9096e1d7825b13a22c7237ec161083d1be604980408dd30d3c01f46e78116256c2e145958e3e165210fc21f03f91b960b480f28d6f1754418469f8b3a273427e435d8a260d721ddc1d907751a1e0ec82648bef163c2fb86a88cef067c130436d867e19dc1b6468587de229c1f946778b0a0e2a335c15904bd19a620288a5154a17c4354890501462c74522465181ae113a323c00d0ec50bde53e82b305ed18d647b84a28c67101412d46298bc20f52312c5e10f4d138653e84e08ae70e4c2b9427f84fe041c0e681ee8c1f004c22f8b008c03022c19b848f0bef02a4225435d868e2a1a063c1db06ba031c00444ff8b860d1c27f45eb88be0d3c18e8375049d17a604583f68b870734574803889bf0e4c26f45c188c2076448f45bb83b60d722cac69115f5162e0e681ff09c105ce004817286e30dc4243458792ee17e2270c26104be022c27045738a26001426f44e388be1c8a11bc28903960ac411b825f09c3058401c44df8a260d1c1fe836c803f129418888fb003d04460bc811084e309c416d44db8176027e04f804c899f01b452243dd808a10a437142e18d3e1b141ee88d705c1132e1fb80a512dd07ce0e5848103e6168c22a84571729131e23a851913911256244869113d5101e1cd806f080d124e239801e891f1a941f985ad09de099213cc27902fa097a244c69111dd11de2178ae088db1bec38a846b878e1bda21ec2850cfd108616082bf0015107e0ed8a94880f1a441d943df87420fc41f7808b068600e21aec0930ce61b1c13083f70d220cdc058835d08410f5e0e986fc86eb154c51c433787fa183a18ec34d0aa213e217fc3fb04b70e6c1d6418d8d8e1a420a7c03715ad04e64838265033e05b208cc185053d00160028367003e053c09c8375080a04640c6825b137625c212dc01f029e00141b383750c6a063600f814f0b6600141b383750736132454789ef02720fdc1928013080a1a444c384d1099a06345ae825b148e093c2b381bc849f0e84006809107ed053e00289fd0c3d007e00f814f063a00120a7c005029e0ffc00f8822829f053c1278b1b05fe0e8400f8139000a0d9c08c8337124e29e2093c127026d0cde00283670272007c1278b1b07420bfc0a7825d002211b41fb80a5012a01145d085e4854b0a940c842e18f2620ec47c87c6849f11dc236801f027200141b38119049e053c4f08927000e2e0c1d0864114f1))))) (q (q (q (ReplayFast.packedGroup 6 0x49a385c70b0879216e013802904212166088825e84fb0adc326827d1582102417ac2f5009d21061a6873907e920a62d8822b0c9211dc2c0817e903b202443e87d70f4214f418246b38a7e17f21aec1cd08c205a429c8b230aa2002c048826506ba07fa1a2c0930b521acc1a283f68a73154c0b38b22868b0d1c0ff41278a72049c1a2431d88620c7229ac035006614d23eac6cd0fe91b9622981cd020a1b923e9c32f14cd080634e82008917135c121848a8f7314642e1406388a60a9c3d782c702fe10bc453834d0ac6184c28d80628f5f0a9c52c876702fd15b61538a590ece1bd21ebc56d001a207423483d7122d018e17d85010e72018a3d6c2a714b21d9c38147838d8e05b23b8c5030a0e216422982a7114e1dc432347078b621e0c115864908ee160437b46af89a61c1a2c0c431058e185a16fc5810d5e0b7a3cfc641126a14ae2958a768ef716c4115864908ee1d2c2598431000d1b3629e838f146212c4366443d8be210f42f94771858e1d9a33ac1a90ece21a4153c67503b6024c1534767812207ac3b141a9858a2d14163800d03511d8e02184310ea60c723afc2c5058e1c0a3a9c34f049d19d62b281670cea117c1a785008e970b143b1473f829e049a38cc1db016e1b1c566805e8d6f16d40e9820f159608522f4c45f15390f3e1a685e910f50a561a78169007908761e784b2832f1adc4194153965e1eb409f842702a60ffc32b82950bc9054e0a985db1085054e1b0813f084e2cea085c10b043a055c0a9819702791c1e22989de8e0b090c4ae46c1885e10c4578855b8b620b242ad4305894e24ec36088f883bf2cbc1828823084e109438281df049a17920efc65707fe17c42fa818903be24c414b80a90e0e2c3238bc9970b951c4e2e585d30b6a091a383c65707fe17c428885e48e0b0c1441184270bb62e121afc1b906bd0f2e1e58818879f191c1e786f68df70aec56246e78b620aec2ad44b380120034259455b8c92156c30a461f8f86262c3c846018012003400586fa8a4f1bdc30c87808967002c383435f89b2166a182c13f0c3d0bbe32b82ee809f013c19d4293896623020b5c65b052623fc29340318aba16c43258613084e11642158615019622f44df8ac3033e14044e1835f0609006600c8030825b05ac09644858dce00e2063c093018d021e24280868437086410d45ef80661802256c5b9095904e60e6813881db1174076404f8bde013a340c0370d011bc60e68a148db7003442040fd806e03f235ac3ab17250f4606583d08d0b07644ac41a58026069233ac5651051194e21686528413082454c462b839e1d9a2fbc5b714a116ee2dc8afc8ad716dc57542a584920a92111c2d504450fce0ef87d484a7094c48742cf83121bc212bc517137105ae287816a827f007c1f988230cae0ffc16740a387fe04fc44d85f10312095c49880a3052d0b3e16784ed8b4a172a267c9bd0b41132e00f85ca896b132c25a84b10f3d132e40d84b30f2112be22988b0843b04144c6406580ca087444644a58bae21621f9c57b11ce1294411409f8896027c1f944a5803e11be3258abc866316942d183f107ee0cdc5c1852508f5088e19882230ed511b608284ae8877238430d43c188aa11ea1dec0bd01b90de64e5869d05450d4e2da82390b990a8e11182a28663086410e877084d709ac42d40a180aa0284039431b8b6a2332171c85510c21e5c3fe885915c61f2a145c28b015e1ea20fbc4b50f31007e00f81f7073610141d788ef075a0284002873d1725017602e8288853b091c2e7428980220e8c1a983f683ef1e1400f81f71046195c1ff889b0a5617c428b88a10147028c05486e307e60de422541f78f0a007c0fb88230cae0ffc44d85f10bee062412b8931052e14cc05180a907e6112c1a6807084af226c1ff88e30db60d2c1b28ad50d09093632c893283ef007c3c28823027f195c1ff889b0be225dc1af836515aa16ea05dc7f50ff20efc3fe401f9222007c4b840878f721ecc3d5874b0f5e1eda00fc785003e04fc0fb8087092602ec1cd85b108a616bc1cd83ad07621a4402b89b3020607720fbc01f092602ec17f89910f0a007c24980bb027e16c44b8839b08a6132c2d781d503ae057a05dc0bb0f0a007c09f84931046095c4b887850b62192c30984930ac60c8c27189270b62192c3098563034e07dc2d8865302fe002c126425792e216c43258613124e0b2c08e81a70ac6138c0bf8753049b002437b83bd0e0d086e38c8a20827f007c249813f05fe0f0209fcb41043624642f08a1a803f0cc412b89910662095c4ca82890f0a0cc400f8087027e0b8c2858257094a09342ed87bf0fba1e9c3f2832f071e0c6c3ed8219087614ec14e443b84e616c41cd861b11320fe44f986750e090c6e326891d000e1dbc3f582a100ee087413a424d8b62187431b80070c261f2c40987b3054214ec126877a827f0a243c28331003e095c05d866f0c7604fc171c5db0fc104fe2858257094a176c3ee87e5071e04fc14ec6cd11ad04fe2d8839b0a7614f430d87eb05920b2c5788881069a04fa144c33104ae02ec5be424d8ad6093446b401f866202ec144888310d6207c4458843065e1c5c36183bf0d72217c00f82fe85130cc412b85d51345095e1cd83fb05fe1d7c39f41f7859a07ce05e82d68353002435a412786d614e207fc12705c6) (ReplayFast.packedGroup 6 0x3bc1328401066e04440b086b106ed02160e689b50cbe021416981c30246063c2ce83fd08020cdc060c1870361021632f89010122073409189070d8e099c2ce8281066e021414d407f9046009c0dc80fd0cbe01fc06f85890182240416940c19046009c4da81b901fa037c2c4865f018208c41c18117813e100456940df8492034c0108027104626d40dc80df013903be048867305360f741f882950b5213ea06fc823136a197c0e980c104620e4408b859d01be0604019817701dd045e1c889b50182197c0e981c51446077c0c480ef809a099422383e707ca045c1848b5c80ff208c01389b50042034c0dc80fd0492197c0e181bf0b1204640c7833704f602742da81d316ba01fc10a80ef026d06fe4118027136a008406981b9049206fc04ec09d0baa20cc410880b10da1f643de87a304e6088426041df929e0214009800b038f0c9c08b41c58bde23b20dfc823136a070c32f85b503a60304091823100fe0e4410a818f0b3a04dc167894883731094214823081fb034c0108027104626d432f81b906a603f41698045012206fc2ba82c106ba07141e8803d09be0cdc0ff86fc837f0734581839303fe0994572817d066e123c29b40fd9046009c32f81b9039a034c01089b50386048c0df8119028e0e444b08551031e288c19b807301f906fe0e687750b3607fc2c585371446061c1bb41b981a6009c194882283671fdc40087f90fea2b7c3ff4155908620c443a886b15be207a091c0df02ee060412f4119808a0d642ba40d3804e208c32f84d9037e009c41189b50cbe2a2c26c80d3084a10a411881b90036008408c82a1149a2c840cf835f0eea05440c385cb0072169c045826504d206cc5a4411989b226d432f85cb037213642d3811906be1dd40ef85a71432099c0b38a2281a7208c013865f09b2006c54589b501a6010c0dc81c7048605540ab8b210246041c0e1803f066e0f7a0e3c02701a606e402188230cbe136400d8a8b004226d40e38a4d16420d7c3ba8151030e0cdc29b84ed0d49071e01380d31046197c26c801b136a172c0dc84d90b4e04641af8775038e077e0458039031219aa0e3c5a514260fc208cc043008e06842bc826704be0544045811881a7208c013865f09b2034c0dfc2430ba5034e41180270cbe136400d8a8b136a034c16981c70722063c2008337037e25840be818703120544556825e81a7009c411804501a602f40ef8575012213644da865f053e172c20083370b4e06fc2cd817d031209920efc823004e034c15080910cbe2a2c4da81df0b4a169c307816104ca09a44cb81b3866217540d943318f8e0d843e241df9046009c32f875c8367210c41887bb00ca1e1a069c0910cbe136454589b50386020406680d31432172a010c823004e197c26981b30042109421481df028e0cc41ad8a4d0332067c464859b0a4a170a1adc35b0116028429180fd00720e4c46d88c886b70734483826703fe065446443038b4e172a0efc027104626d40d980210036042c2148425038e077c3118b4883bf143c2298374804306cc01384d3104626d432f81df0042011c1c882d303860c0c0c783fd08020cdc291862112c2091c0bb8181035a1732181c39109a6197c0c78401066e148c0df8960831f112c26d804d07e202a44a640219046009c0ef8021036626d41818331028e063c1fe8401066e1ac4310418f8cbe19cc0c786a9020a04341ad41598ce6058c0ac835b87be00fa0c7c1ff05020e4c0c7433189a60ca632f87128607208c01084d30cbe006c08581c703722324181840101161b8a181c1b909a6148c01c835f021215e40a841c78e06228c0bf84b3160e11a437b8a9b0ea9008632f86af0a1e17ac01089f9038d077e26988230cbe024419885ca8367009c26988230cbe26720cbc303038d009e411802702a7077c0a94027904610842128429004e198c0cb843f07fa0ffc19b874103660bda0cbc823004e198c56081968643091443b414782fe11ac30040279046009c1ff8196804f0d945a480270baa2272013c42108460d945a480270a56208c32b85f10a0614fc49e8b6106b61bcc194814706422b7c400862d10e10d6e49e86bb16c620b425c835b101d0d9641186b7032d009e01381bd1046195c2fa85f1050e29dc1b280be864320fc31687f8828f206c31687f4804f074c2da8823084210942f486b710f6009c1908461028d1ade32b870a8a57208c0cb86570a5617d2013c823084210a421281d316ba27742f483eb004d188608681b08843208c21e8197832e1adc5004027804e10845cf402783d6009c310488f88fe061c23d429f81220a7c14d46b7832e17545994359858202440e181eb00790b0602180450ea50a7e223835907b90306048804303a60b0435b82670d8e070c130833707be030401e829501d60f740ba8035053d10f632b83ff113610f453b83650889013e32c804f15811aa60e68377011619da351c457157d19de33b82648a9716842cc819b01bd102e40a88170a961e4435187c2862f195421e89ad08161aa204ec83110d6207c18b809c911b07644ec42ab83fa0aac5aa460393da17843bb85fc8217135c121810a898b180c45e88aa896b12d4438879b098a205a445c4a510bd22060b682628d670fdc56e83f084430864110878a86531acc2ee832890f70afc16087408313062414f48618312)) (q (ReplayFast.packedGroup 6 0x842108025009e09340158081099204643a0824d0992046426885b302960e041c4895f110e04d42808745024e0ac40e9823b04aa02fa040c5b3019210d2015c021049a16cc212802b09920464118402b884a03440328085084a00ac074404f804a108401085b3037a013c04f82b105660f8c59c814d01a60e1452380c8804b108401085b3004a133406480cd00260764090800b0122032c04040cd804216cc2108025099a0324066854d134e0474068802b0d3503360128317037903261c283890931009621080210b6603f406680c9002607645a183eb022e010c06581eb0ae20cd401240c9804216cc06480cd084203bc1d085c70d6e0bc2077c0c9084203f4077811d8852208a077c42101de1adc21a40ef804210842d980cd0b5e171c21a865707fe226c53b825306860fd2064c0fd084200842d980c90b5a0e841f580ef022e010c065826703d603ac2b88a2c822f16cc005816304ce069c59640ef819203f407740c980420324081c1d91685032601080bd01fa108408184c9022e06f408c87410122032401e834f13aa1cfc27c80050922138a08bc0210206132407e8421037a045c08cca650ac2059c28083ed069e218404e411788521d02087c19d034226fa081c103004216cc33385ca819303240658718820f1e0c1334103804203f421085b30852019406880e9037a00ae2b081670a02009c1a7802a81d310a40748009018103f621080210b66011c0a583850712126426880fd0b5e2d7455840fd808e01142d6873907d604c454f408f811e281a077c3a1074600f406fcb510461035e4b486e3006a259a06ac34d0abe0bea069c1d9081219fc53b815d04c9034603288bd023a126a063c677018d03361d184a28103099c0758ab4805f020401780cc818300a4015849e817f2d6417940bd839a04aa027c04f0cb2034204fc659158102162e08561001500962d989bf141603ac0124065893e15e424c404989a216cc19a8049066a00a424f405d858e0b145a2875f07ae003443480090dea228c0b980150a1618e4182402190460084213813f087a16c432586130a76249c16382c5017e01743bd84770d9620a43008b45001a21a400486f5114612ac380405d90460084213813f087a02fc2d8864b0c2614ec49382c7058628ac03280c10ac60e0c1be8867013e06cc0aa83fd08020cdc416805d036203d4083808501a61aec36284670179034e31c86d111ea175c3ce40c1858e0b143008b450e96003443480090dea228c0bf80150a162b7a032c4270c260b1c032838306fa045a05fc8230042109c09f843d0b6228ac493864b018202fc23b8064818300844118427027e249c16382c50b6228ac3258613028e0e0c1be809f00fe0ff420083370746188205fc8230042109c05f813e80ff0fdc049825900fe16ba032c2c7058a0a843aa874b0ebe0f5c451817f00ca1bda05fc427087a249c16182c50b6228ac32586130b96135c249813b01420df42228337017e16a439c8103077502fe1c186a307ee024c03f838681430b1c16282a10eaa2d143af83d7001a002437a88a302e6005413981af023618e410d406584e6019204ec677083e076401f407f88aa115c020402783b6232a010c82302a6208c013802100fe073419c8277048207c404e80a104ca0dfc088409d84ee0ce43058105021a1694050833702720fd45c186ae80ff00840138823136a197c03f82b5056608c40dc8391037a15440e280bf072210942cf81c105d60cdc225407f804e208c4da809d01be01fa042c8dd01de205203fc0270042027403f8823008e26d419180850376197c3ba859f14fa0bdc22084430b9605640d6407f8376208c32f84d300fe23240d08a7d018102760138823136a02740dc8119046215440de40c18606097a05ec839102a218c3e687d30f3102760138823136a008404e80bd037902fe1c8865f0cc2001419b83df08960c9c06b836d007102f62b984e10b5616b40dc83cf06b208c204ec82300fe26d432f867b0372070c04e808101aa08c41c8859f0b32070419b853707be0cfc0e3409d83720d641188391038a166203fc8230cbe134c1bf807f072629f405e859b013a070438e810f03b2097a05ec39314fa14942918591066e035c0458a73016502762698921032e11f203fc59f0b32070429183370ca10086013882300fe02740e680210342069c12f81ff05020e4c1fe865f017d008641180270cbe0084069809d00fe26d405e8199033e03040de853906ba15cc22f81ff083e00fa060c7750b3607fc2e1841f0066030205ec0470646208c042882301fa07fc1c980bc81fb0734483825f0116024c0888376817b011c19188230cbe167c2cc8195036a02f45118337017d03be0fb8862813b01fc0138823136a027406fc5530379027603f80d3004e208c4da80210492027403f80470646034c0138823136a008432f8713010b06f40b38573017a09744038093010902f628988ed0656022c58f8084813b0afc04e40858b82138c01f407f81a600840138823136a197c0dc80fd00fe073445780850b1202f416981c3031e0ff420081ff10b206c205ec585000a16240228119064615d405e835d0ae6138c22381ff007a1bf419b40859046009c32f802101a601fc45781b901fa02141c983910b1e037c1698009001a002c583858b10b9037e0ff81cd0122) (q (ReplayFast.packedGroup 6 0xb4402e861714b2035202ec5b10c320b2c02e8613003e158c2e6800904062e3c56c405d859610bc5a54015804e16c407785810e160a9c00a892714b2191c3d783bf0c01005600a802701de1c2c2d88087012a017430985630141017621780a0802b16c4013839b01de2234153870b0b02021c04a81cd11ca235402e89270c2a29643d6856d0c7614ec1eb88a3001205cc33a86db060a005202ec2a70b02017430984270c7603e202ec53b0ac6017207cc2a1085e1d7c1eb86f702fe1bd4004864702e6227c0678077002a06bc08d820105b903be2d880ef084e132a077c5b1012a0a741688095010e18ec01385b10736243407786170c2a2964218856511461c0c37a800902e600345788469142e0052077c09511c20e6c01385b1121a0c8c07784530e4a1d24317892a81df021c2d884dd0b95021e49785b1004e1b2c213843108ee021c1158829019b18041df8646810f16c4013854f0c2a0a843658427086211dc33484e5012a0e6c096808705921cb4360852711461c0c323817310d2064c11689cb01f21b743564087804e1b2c2138431025a16c42a7861508ee02541cd8087033e066434f85150d2201fc1d640a38bb62adc3d3407f93de11c42804027812a16c41cd8027085e11dc00386130a760e0c1f783f70d220fec05182c300fe03bc07e89d1019903f6121827e81df193c482863b10ce032406f8883103a21aa06fc4b501be164a064c8050192200a06fc0df094a03a633e858c81bf206c3e18815060a1e42051c027085e16c426540278b62009c051856f0c2603562188146814715dc01385b10146160441480d50e0d03460fe869d161d021e2d8808d0c2a10c41664027810e009c2d88925014719a44b8409f88e20012043c39b07f60bfc2138b66804f010c2d880270c2a22f40cc82c9058a0a8406882d1012a16c41cd80870b5e015c06640878c7623dc2bd8b7f010e027c051836f117e141c29e88fb01921dfc3e7889f06f1021e00d863b09ae24fc0858151042e021c13780f509ea1a6434a86d3023e1aac1e4888b12d625b2066c5cb073626a41d880cd01b5035e18f8b1281a303445c640d389ae042c4a081dc804f069c0d0802709aa03461cd84050e4617d40018a1f0765009e01382d112e1021e04387b4819b0e6c2e584930761027e31d8b7f0af6028c45f8507019209b444f809e819320043fe87d50ff1028e0ad8870813f12d445f8507013e1dfc3cd8857100206bc06782de813f22fc25a826b05c21b442ab861f0fe90256326809f012a10bc46140958c9a027c05180d7012a02fe37b80e90c8d028e15d8144813f19342d8809f085e28ac265409f813e03f404a864d0b62002415d86fb14e2009c4b8409f812a19342d8839b013e10bc51580de813f03bc06680fd01ae027c04a864d0b62034c05182bb01a2185429d80bf007e115c26e80c8817f033432685b1012a027c07780d301460aec30b81c90c2a14ec06b80d101fa115405f80c991220322051c00b014503f6326827d0521028e32685b1001a118c1cc80a281df033406b80950c9a16c4230845f0df61c3c020825081d30f0c0bf40d787f6109c49382e714bd033604a864d0b620e6c2d780cd001e076406b800b085e037e309838315b1035e2d8864d012a033406b839b0b5e076416881cf001e027c15d86150336037c539801c81af1bec005842f158d03361cd85b10c9a025406685af00b6035c0ed82d100ae027c06fc5cb07360ec424980db8a5e001206bc6fb001210bc45440cd812a16c41cd80cd085e01041a48a2b15b103362d880950c9a034c06686fb0dee003438a80d5878e1802069c0950c9a16c433782b9047618544698ad0819b0334122891481a3091432685b105760c840db861705f202a406d40cd8b620e6c2d7809f012a193405182bb007e249c30b86150a760c8c05f889103ba09f4064831f134903262bd8597096a2d8443380c90f2e1e6c3ce87910f2618dc36640c98192021c06683950d9e2cc2064c0c9102d033647c80870d861ae41ca40c990de215c3da838f0c6e12ec367857e817f0e6c26e854909260f841d640a382e6003437b86f50ade11a400a87010526185408d82270d920a844c4409f812a19342d884770dce051a04ac64d08620af40034091866a0192042c657014500be1fb83ef014a0252015c0210b660094015804508620b1c0488581145626ec4938641038602140ec826104ce035c075828102ea00ba042c091058e10c40218045063a041c1d081cd07e2035c0a788808057009401085b300561334324822b08ee155434d402b8056009401085b30c9a0adc5158145124e10bc10e40818026002c19a856912f1013e162856a805700ac411403d8ace0ccc24c402b804a00842d980310c96109c4938613118610f4162853b168a1d2c3af88a3001a002438080150a0e18e401584d1099205cc0d4860112761b3c25c402b804a0084325899e804b0084210802508b6117422c802b0122032c01e402b904610842128021004a16ac0158093001219dc010802508b206f432b83ff14ee0d2c481402b88ba116c1148a06804b00840128913005500f6021803d03b6041a015c421023a1084010804f00560e841d1808105e2035421a408187d60e842d68021084a045c06f402b804a013c1268421004200ac04084c90232021406a800a810b) (ReplayFast.packedGroup 6 0x50c1d985f70a6a0072001c0150daa00a400d801f001200542d8839b0006009c01682e50022004c22d85af034a090c0ee4027803600a44f780150b6210bc2188b65004e18c2014c0150daa006c4f7801f002a16c41cd80030052013c172845b007a093a014c01f0036000c1cd8015020627bc2d8842f08622d9401389030051000e2e48005000614ba014c5b10b960194302845b00521272013c403080a2a3c297800500c9006e3198971002a16c400d864908ee13342aa8581005d006e1cd82ff075a0ec403083f9012a18cc31d8867003e085c00480150082090c4c880270bae006c3db40418206091c05e806d08b607a2017c9230d35007e00a8aaf003e005401785b10b9e174432080da807f159c21d402f8b6219244c9401f803e18cc4b8401f802a2abc00f85b10736173c1d68609031a076c0e68b12803f297c00a839b13e2292c319801f017a1cbc22d845d011d007e1cd83b100c20eb41fc8633012a18ec43380091626070c1508a43003e202442f87a110fa21ac3c387bb04662cac25d401f803e009e2eb8802803f227c4c7801b84e6027a004c0150b620e6c03b800908b2157446789dd16ba1cdc1a789730e3e18642ad86910c821cd438840098736005403b85b1003608e400484510992277406b80c08013006c00a839b001227bc00f8027085e2d9401784030c6100be1928a8f001a15a4097402793de16c401682e508b600bc58a85af0c2e08142e4849e803f27bc1cd801500ee07e42d88b5d08b62a3c1728403085e10c4481803f07ad002611c823d003e0e6c00a8077022616c431983ad07622c4c20189d103ae014c013842f086200241648132804f004404a839b0d660a24023808d02de03642978b80803f08e416181d3073618cc1d68b13031a070a00dc39b002a01dc2d8801b003e1144264839713ba03042e6831f134a0104031401f8736005400f85b1004e1ad44f885d11352036a013c39b002a007c013406785920512013c0150b620e6c2e883b100ce009c217843111a61314589407783aa2d0a033c0150b620e6c2e8874d0762009c58981cb00ce2d0c42d402783ae2774029848d0421007e2d882c316ba074c22e820f0b7629840834015802a19043258991004e07e400a864b0b620e6c05f89db003e12bc22985af13ba035c1468726803f0e6c2d88027017e276c00a864100ee1924325861d012a007c11e8239096a044c14c80a3085e10c430287290c620fe434884030e6616ac22f8a8f02be0ec4004805301fe140c050898f0bb619743f380c50f1d028e00a8641004e08e41cd85b113b608f40898649042e01dc30e809501460b9454c83f9019a032405040cd8bb61e9a064c27313c61bac34b81e10bb62b6a051c0a3012a0e6c2d880150c82009c03b82990c920ec458989d113ba0fdc27884eb09ee186c0c582c901b1007e05f839b0b62009c00a864100ee19242e884dd0082007a03bc1f905860a9c4468a590191018e031810902ae060c241406387361252020c42f086218245bb8129041608340eb88d2801b10bc218800c804f0054320864b004e2642016c2fd05c9009e1cd85b1004e00b435180150c82192c02082a700c601dc02e80cc808300543258909002a1924325802d0c3a009c3208b7d00821dc42838b5e8083034441b8041101d034644580d100822062068c6cd019f0f0c3b9409f918e197202ec39b019d00b601380150c921904325861d012a16c41cd802d00ba22343d686090c0e027c3af40cf885e158c04fc34d0b2a0fdc22f86f880ef01143b1402d804e005432486410c96187404a85b10736006c01680bf054e223409e809f00ea0a9c069822316da1dcc40787ab019e01dc06882a114b21d9c30040d38eda0f643e140c98ec60f5a04fc39b039a03f412185af0d22045404f83ac817f0054320864b111601042eb88188083175c5a7402d804e005432486410c9618742d8889f096a165c02080bf01a600b43bf885710761ed42b680cf00ee0a84068402d802a192425a82490c82192c30e85b1005a1cec3b088550f6606ac3cb402d819200b43b487930f321e443c580cf00ee142c068867d05421512016c249035e035401687310eb61eac0d5881481ab1d44390876b03561df2016c11b005a050434788b703f60f0c15087ae81a71f2c3e187a50f9a1e341c7850b06f61b442c140c9854e10bc06a40bf8bae02fa020c027002a19042d8839b039a16bc06482a7111a239418e8147085e0d1402040c9802a1924320864b01921dfc41d83c7102d032643385970c3a02fc29e80de817f1e0441e83c71031028e1cd84890d22275a043c3bf0ee5017640288030a0e0322013c0150c822e3200ac5b1004e005404382d100ba186411e85cd003e10bc2188b4a810f16c4013839b111a0a9c2c080870c26158c4c24087885e109c05f405d8b62132c2d88027085e10c402e86150aca051a02ec427012a16c400a843101ba0b4402e82990036009c1cd8611059a021c0cf819908a616bc39984fb0a02034c4b783ed00ae02ca043c0270c22025421882cd0b62067c02e842705a20e6c2e78729042e13f4281807f075a0ec41fc80611322021c050c5db0fb5021e04380a30789021e37586ed0d2e19e4549812480bb00542d88aa8802b009c2d8801503f2186402e8581058629641eb405d873616c401380150c32)))) (q (q (ReplayFast.packedGroup 6 0x16b4016832d090e1a9c36186b90d2a119c0f1801700c227fa040c2cf055e025c13140598c822b0419d82b706d60242024c0590042030c0698641003a0324426884b0f9214f402440598186034c32080810bc621bc415805910ca20f406b853b01aa00c42818adf1031035606a80c281af030c06986411166185416280bb01ab0edc03a4081873e18d4031ca09143a14b451b40498186034c0ed80630bc601243fd40638c822b0419d82b701010126061800f0bc61ec442580d30c820074064821901aa209404a8029809220d40148811054212c403140d58186178c42580d30c8203241d380591092141441a8adf102101660178822803b074c161801d0c2a0e243ab856f095a06845078267050e016404b40d3808221fc2f1885281a3068c09d40cd855218b416c4053804e0df4029403583e60b5c01a804c8193213c2f188788183178c428409580420bbc2e74021804226d404a8822804303045a980c10042179c0558834818b0efc5c540c1804220442f387dc81570f1c3bc401f82f6060400f40218156133432a86690041025632a8095114902fe408877907a62092055c0c10a22195405589ad017e16c42f240c38fc61fac2f3884c815703042948a1d0156144444b8822818319542f880c10826105c41140c1817e19542f885f3016200e453b818101820ffc4c089968183195426740bf8caa172a055c65509a6148405580bf0b4617342f885f301620604176803906ce0d8c49081490a9502fe29084d30caa11ec023c0470be102ae32a84d31492148432a84d30b4223ac46c403b8eb21cac01d403585ae00d40558ae681030dac16780808027004c22b846c817b23fc33640bb885602ea059c5b3048e1732044c3a50d4500a6320800700521852034c069011207c448380b304820ef205dc42d028d027604e867701e2028e0ed8a688143195c2f8409f894e150c1b8857e80870114021400180020c4c338409b857e293a04aca770caa105c4d6402987121d5c014409194fa196417a408184c209e4052803880d702041d789c100d629a2047ca990ce629a2046c3a10e1902160b486868103103457f407f8bc2179c4228003106901ce2ec883480a7014c222406d81c604d202bc5b10ca6192c37d8055828e10ac563402f805e228420a82870be9011e1b388d8806f0a3c32b803304d200f4023869307a61f7401b87f4808f23c455c87c0806f22dc1e987c30546203a019c5f5082a255200fc4fd01361674186839106a1005633684fb09fa104c22f83508023238430a83890c2d003e14181cd002a003c0088033003e0e7c0368a6d006e0c941d84043808e0b4a019c01f002a0a0c1cf806d105e043450e83ae802b005400fcb9700a9005600a8aab003e22840378a5308f20ed200fc01f002a2aac019805700aa020455585030caa190432c86570c3a01cc29983690c660eb402185a90b4a0e7404685c911be0c6c4cd87890dde2cfc29f8497081603a417140738e7a14740378aa680af0734141819d01d6253c536806f0e7900ce00f801515560a0c54481cd04ca030c019839d0736289421b83b480670eb41d783690941007e00a8aab00aa07341418037006605f4296801f010a17141cd8633151e16ba00ac0550caa190432c86570c3a073414185ed004a231400a8a1d01fa05840bc815d03de07d402b8a69047217242e283a9090616bc22d86ef167e2da41718041110a211441085050d99005600a80e502f229a403980af012207c422a85c90b8a0c0423d407394d201cc01c81f114da0d9c2e483c080ab0a0c2fa8055011e000c012c4050049015614185f30bea0dac03f81cd001e02444aa80390de201543404091806602bc536408f850617cc2fa836b00fe0734462817d143a00e400a80af01ca29b2042c1cd05060212046c1cd050607bc0f8872f022201bc042ca811511010e0e68283048618ac47e81f1003e01b4037851d0de2025c02180c302da2a22040c6590cae02ea03fc1cd050617cc2fa8643114214b40528b0b020a04e203bc80d101d00260a381d90012000c0b182c5050e025c1334065914214b428b8287128d00f601786830079018e197827480bb103c1d7405b854208ca02bc36703ea2c2c1d5841c80a702ac026404f83220a943bb40498e9e20d2020c5dd0bbe213201fc63d112900f62fa851f11fd00c632b802f8be617c414288fe805b16ac2d6830e805310cc0018434804f0df41c4844c803f07340f889c700de061c01c400b8bca000e0058785084e000c010802b006202144b8401d8b720b0c30b401b8b6e15a4309401596160dda002c51704ae0014240400d835e1e82005c8230007000c3c2400983b2002c0b18b4504bd001623980048007005404a85b10736002400184590aba003400e842f0862006c5618b65021e266403f84fa803b157422c85b1137600fc104833514de126407681a3148d006e001800d002a0e6c467855d08b216c421784310e66020456183b309e6015c374400d802a0e6c467855d08b216c444682a703b6017439b800d0ea5000e0048015012a16c41cd801f0006114426485af0036007418f8027007e1acc5b2809100b6127c02180491561009e2178431012100761cd888f08fe1a440f380e70766015c0ee401b8b620e6c00a84510b5e1324081879f017a076c060831f111e11fc23d89a50d22) (q (ReplayFast.packedGroup 6 0x1d1c3f880290f7e1f9c01982690fda10643d38001003f1fbc3b78095006e1f7a000c2190dfe1d643958439001e22541c686d90dae1b8407d86b9116e19e403e8355043e0b6c03d804b00021a2200bc7e70fda1e9c3ed87590e5616942d885b90b6e1fbc43984a90c7a22541c683410db21ae42328311002e0ecc3ef40158066000c2f880bd082a05ec00a81e50b4628f200ec0030a22153c552841511fe104c00f8032801f12f43ee400d8bc2260458b83ff0142279a002c5e10fda189c2fd85e513022c5c1cd8405003a1f94147800d0bf200942298005001e0172012c4050bf209a414787db07361f9c25b89a909e600ac1a3822f004900ae03084f306820d1c012c5870f4d003614787db0a0600343f384b70ede08d444a86d90d7211941888632803b178400e40238fca2c5c4c085bf0046196c33489e680470aa42fe82d500621e9c3f28b1713020ffc2fd85e5005e07e43f68603055a116401c87e7004a225436c86b900561b8433c84b70a8e0aa437f87590e56008c345868d00760c5403c80b504e2000201cc005139e03d413482d90afa24da011c541055212dc44a86d90dae1b8435c88b70cf228d418a80e1097e008a018c7e5162e26041ff85fb0bca00bc0fc86ff0eb21cac0b5828f0fda1f6c0278603108e116429d854711a2140c006873d0fce026425b8895071a1b6436f86d70dc21ae436988b70cf211941558a3502e20c4407084070fbe22ec18c8079003100be112828f0fb500ae28680fb116900a6322801b0c3202ec30b400188ce119407b8000804b21cc2fd804f0bc218943f687e70f7e225445c821e8043279457983c3010d004628b800d104e00440068517132201cc06280cf102500462d8864b005a004400dc61905960152008c01100ae192c2d887088023146c4b785170a1e00842d880110b5a072c0e681cf004a1c1402b801b082201aa00dca3b0af601dc1dc883f0c72006a012c011039e074453485ad12de208c037889280371f1c421883b0fc21e4c50b87f880230044010851903fe004c22985b10036092c01c401b8056146428780210022004c02881ff0036009422985b10b5e122c006896f0a2e034416382c50c121b940a38029083601a4534830706160e2a015c0210022004c28c81ff0036009422985b10916255c06886e50071006e2b2856309d2051c163825e802716c4325802d058e0b1402a4011804a114c24580210b6225bc28c850f002611d426385c916160904008801b0152029c0fa40118a32003422985af00222aec01880390c2a184c28080cb02c9004e0128453004216c42d7848b001a25bc28b850f005609040178039020a004c53f82690e8e1c6a018c4530aca13a409d8031007300a44114031820a03ca017c46f004100b632585b1000e18542b280ba805700842d885d080531d244728a68804b08e4263831a8043145c0068826803b0f6c3b7400d801a000c28b8b86801b0034014802a801b0084012896f0116000c28d85170a1e114c174802f066e10a4212814702ce00b41f4834f09ce007404e853101362c9413488bd001a221444487bd0fb200c42848a6880631a1407a8101126e130c3d1400d804200bc214842512de022c28d8337028e00b41a7801d02ce114c2738531117a146404e8a7d04d22c9404d83e9004a145c28785d511061eec3eb880907e6020c02f8a690d0a03d4080800d019900b60168b5107e900be01483cc805b07ac58282fa805325bc045851b07361a441fa834f09de00741328b25115900864b7808b0006146c2448421079a25bc0458021010a02c400185170a1e146c24484210a3229f4332802781521122010c96f0116023400e851b0a2e023c0108a69059e02bc1d180c6804b25bc045851b0a3207fc013808509de00941fb808d074629a2012c51b004e13a44b7808b0a3207fc04281cd0cee000c05b81470e720094420838511aa08fc11b828b161601b41208475093a16f2013c4530f7213fa012c453039a000c39c8a5b11aa14644b781ff0b16121405787a9040e010a010c08f0e720d341fb80a5012600e419e8a68803b0764051401b8892113c2158070801f02b40c281ed052d00260048003037a1794012800f00560e6c12d40098082030c069801d0042190400480c9003600a40a280bb00ea009c06180d3003a1904004801b0052051405d802d00e900a606180d3003a1904004801b058a02ec03a8029005b178c5af40298186034c00e86410012006c16280bb00ea00840648041004f213401384d10e2d006e00388c300360b1c0a340278f2a003c3d88027109212ec35f867900b21fec32085b10c7e1de4508853b00b61852013c0590c82003c2d884c900c6114404480b3134a074c03382c300ca011a00ec94b018221f2004c0d30186190400e80291056002401783cb00e9002600e80d30b620084061864100b200b40188939004e0022016c01d005220ac06a883c8053030c47980d30c8216c404a401d81a616c4320802d012a030c00785e30f62034c2d880210c8200743e480590ff6086406487c9109600842d88028805b178c05f4027858e0b140268147004e28f2004c5030186003c3db802101a6190400e87d100b2200c10c886f0eca1d0c02480c9000e18541c4853b0eae051c00481a114d2020450485f510ca24e41348a77094e025c1a5836904ce) (ReplayFast.packedGroup 4 0x5605d8034801f192c0a280bb000d00362f08b7e801716d400d802c800b134c2ff4001800a000400580c2800b1fc45c380030e8d000600080050fe6191400784190f4e00343f785f1081e007a006c00d081e0f52006c0050fe600043364005800226041ff80a10fde005432d800500190056000898107fe17c2000c28f0002003c3f98981002a1fbc32b82d1165d0056000800f0fe6144400283d4801f16e401440018fb61cf404c85170fce144428184390f7e005c00e87ef001e00bc00c8645004a0a8400a87e10c1a000200cc7ed0fb600fc36c86b908ca1b8433c86d7116e1af436f86d3071a1efc3ac872b0fe6013c0028023055605c43ef80b906e60c6400c40258a06145c3f3801d0fde003c3df802f0a221fb43ed803f0db21ae423286d7116e1b7c08f86d3002e0e3439e80990eb21cac20c87a701f600943f98a630fd21f8404f807d00320d5c350853b002900960028628803b005c39e80990a2e144428186570066106405687a7003a00b43f989811216007e3ef80370edd00763ed82a1042616c400087e0802f1f6c28f88ff0a221fb439e861d0c5a18f43f987ef005a00cc00a8611004d005600187470fe200cc134801d0fda10643d387db002a140c28b873d059e026405680170052185415087e1000218f400f40018006))) (q (ReplayFast.packedGroup 2 0x6000864b000615542b48567001e02ec0a3804503e5000e000864b08de000c00381a7002e15642c48901028d005e32585b10b9e11bc00084dd048a00d402280528007000405d85650011000632585b1002e2dfc00180190002204200cc07f0006179c05540178c2a184c16280ba800300242f380130001) (q (ReplayFast.packedGroup 1 0x1c0018008800f00040068788800b17543c440038cae00f2000c00100ae0022000c0010c9626842d880050012004c016800b0022114c47089c30029) (ReplayFast.packedGroup 0 0x3c280210006000400240038af6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866923 : (runProg 6 (evenMask 217) (s1866923,get4 s1866923 0) p1866923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  intro h44 h61 h76 h100 h107 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866923 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4096,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1347 u59 59),Z2359,Z3243⟩,⟨⟨(R (R Z524 u76 76) u107 107),Z4162,(R (R Z524 u76 76) u107 107),(R (R Z524 u76 76) u107 107)⟩,Z1513,(R Z2592 u122 122),Z3382⟩,⟨Z875,(R u65 Z1675 65),(R Z2752 u125 125),Z3912⟩,⟨(R u70 Z1097 70),(R u71 Z1999 71),Z2881,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4112 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1380,Z2381,Z3266⟩,⟨(R u70 Z664 70),Z1534,Z2645,Z3577⟩,⟨Z921,Z1736,Z2790,(R Z3943 u76 76)⟩,⟨(R u71 Z1152 71),(R u121 Z2107 121),Z2911,Z4046⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4129 u107 107),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1414,Z2470,Z3291⟩,⟨(R u71 Z723 71),Z1572,Z2663,Z3784⟩,⟨Z976,Z1881,Z2811,Z3968⟩,⟨Z1204,(R u44 Z2229 44),(R (R Z3074 u58 58) u59 59),Z4064⟩⟩,⟨⟨⟨Z421,Z4146,Z421,Z421⟩,(R Z1477 u125 125),(R u121 Z2532 121),Z3308⟩,⟨(R u1 Z795 1),Z1614,(R Z2698 u100 100),Z3864⟩,⟨Z1039,(R u70 Z1944 70),Z2845,Z3999⟩,⟨(R (R Z1291 u25 25) u58 58),Z2304,(R u61 (R u57 Z3118 57) 61),(R Z4080 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1366,Z2363,Z3247⟩,⟨⟨Z612,Z4166,Z612,Z612⟩,Z1518,(R (R Z2616 u49 49) u59 59),Z3470⟩,⟨Z884,(R u65 Z1682 65),Z2758,(R Z3920 u107 107)⟩,⟨(R u70 Z1103 70),(R u71 Z2004 71),Z2891,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4116,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1384,Z2412,Z3270⟩,⟨(R u70 Z673 70),Z1541,Z2649,Z3614⟩,⟨Z929,Z1744,Z2794,Z3950⟩,⟨Z1158,Z2150,(R u121 Z2942 121),Z4050⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4133,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1428,(R Z2484 u108 108),Z3295⟩,⟨(R u71 Z730 71),Z1578,Z2675,Z3792⟩,⟨Z988,Z1889,Z2815,Z3974⟩,⟨Z1214,(R u44 Z2233 44),Z3096,Z4068⟩⟩,⟨⟨⟨Z453,Z4150,Z453,Z453⟩,Z1481,(R Z2564 u49 49),Z3315⟩,⟨(R u65 Z828 65),Z1620,Z2730,Z3875⟩,⟨Z1048,(R u70 Z1950 70),Z2850,(R Z4015 u76 76)⟩,⟨Z1301,Z2313,(R u61 Z3167 61),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4104 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1372,Z2368,Z3257⟩,⟨Z622,Z1523,Z2626,Z3515⟩,⟨Z894,Z1693,Z2781,Z3926⟩,⟨(R u7 Z1129 7),Z2045,Z2901,(R Z4036 u100 100)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4121,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1390,Z2424,Z3275⟩,⟨(R u70 Z679 70),Z1561,Z2653,Z3619⟩,⟨Z939,Z1760,Z2801,(R Z3955 u100 100)⟩,⟨Z1190,(R (R Z2167 u108 108) u122 122),(R u121 Z3026 121),Z4054⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4138,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1459,(R u121 Z2516 121),Z3299⟩,⟨Z761,Z1583,Z2682,Z3828⟩,⟨Z1000,(R Z1900 u69 69),Z2835,(R Z3979 u76 76)⟩,⟨(R u121 Z1252 121),(R u44 Z2237 44),(R (R Z3102 u108 108) u122 122),Z4072⟩⟩,⟨⟨⟨(R Z468 u76 76),Z4154,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1493,Z2573,Z3320⟩,⟨(R u65 Z835 65),Z1626,Z2738,Z3881⟩,⟨(R u6 Z1069 6),(R u7 Z1965 7),Z2856,(R Z4019 u76 76)⟩,⟨(R Z1318 u122 122),(R Z2325 u125 125),(R (R Z3205 u122 122) u125 125),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4108 u100 100),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1376,Z2374,(R Z3261 u125 125)⟩,⟨Z633,Z1529,Z2641,Z3568⟩,⟨Z905,Z1710,Z2785,Z3934⟩,⟨(R u71 Z1144 71),(R Z2063 u100 100),Z2906,Z4041⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4125 u107 107),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1405,Z2435,Z3279⟩,⟨(R u7 Z704 7),Z1567,Z2659,Z3776⟩,⟨Z948,(R (R Z1796 u100 100) u107 107),Z2805,Z3962⟩,⟨Z1196,(R u44 Z2225 44),(R u121 Z3038 121),Z4059⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4142,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1466,(R u121 Z2525 121),Z3303⟩,⟨(R Z786 u76 76),Z1609,Z2691,Z3859⟩,⟨Z1032,(R u70 Z1935 70),Z2840,Z3987⟩,⟨(R u121 Z1260 121),(R u44 Z2241 44),(R u61 (R u57 Z3111 57) 61),Z4076⟩⟩,⟨⟨⟨Z486,Z4158,Z486,Z486⟩,Z1509,Z2586,Z3339⟩,⟨Z860,Z1638,(R Z2747 u125 125),Z3906⟩,⟨(R u70 Z1089 70),(R u71 Z1988 71),Z2861,(R Z4023 u76 76)⟩,⟨Z1322,Z2329,(R (R Z3209 u122 122) u125 125),(R Z4092 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4097,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1349,Z2360,Z3244⟩,⟨⟨(R (R Z525 u76 76) u107 107),Z4163,(R (R Z525 u76 76) u107 107),(R (R Z525 u76 76) u107 107)⟩,Z1514,(R Z2593 u122 122),Z3384⟩,⟨Z878,(R u65 Z1676 65),Z2753,Z3914⟩,⟨(R u70 Z1099 70),(R u71 Z2000 71),Z2885,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4113 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1381,Z2382,Z3267⟩,⟨(R u70 Z667 70),Z1535,Z2646,Z3579⟩,⟨Z925,(R Z1741 u100 100),Z2791,(R Z3944 u76 76)⟩,⟨(R u71 Z1153 71),(R u121 Z2109 121),(R u121 Z2936 121),Z4047⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4130 u107 107),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1416,Z2476,Z3292⟩,⟨(R u71 Z726 71),Z1573,Z2665,Z3786⟩,⟨Z979,Z1883,Z2812,Z3969⟩,⟨Z1210,(R u44 Z2230 44),Z3083,(R Z4065 u100 100)⟩⟩,⟨⟨⟨Z431,Z4147,Z431,Z431⟩,(R Z1478 u125 125),Z2537,Z3309⟩,⟨(R u65 Z821 65),Z1617,(R Z2699 u100 100),Z3866⟩,⟨Z1041,(R u70 Z1946 70),Z2846,Z4000⟩,⟨(R (R Z1292 u25 25) u58 58),Z2306,(R u61 (R u57 Z3122 57) 61),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4101,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1369,Z2365,Z3254⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,Z1519,(R (R Z2618 u49 49) u59 59),Z3500⟩,⟨Z886,(R u65 Z1684 65),Z2764,Z3922⟩,⟨Z1105,Z2005,Z2892,Z4032⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4118,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1385,Z2416,Z3272⟩,⟨(R u70 Z674 70),Z1547,Z2650,Z3615⟩,⟨Z931,(R Z1745 u100 100),Z2796,Z3951⟩,⟨Z1163,Z2161,(R u121 Z2943 121),(R Z4051 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4134,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1455,Z2485,Z3296⟩,⟨(R u71 Z732 71),Z1579,Z2677,Z3823⟩,⟨Z990,Z1890,Z2817,Z3975⟩,⟨(R u121 Z1246 121),(R u44 Z2234 44),(R (R Z3099 u108 108) u122 122),Z4069⟩⟩,⟨⟨⟨Z454,Z4151,Z454,Z454⟩,Z1482,(R (R Z2565 u49 49) u58 58),Z3316⟩,⟨(R u65 Z830 65),Z1621,Z2732,Z3876⟩,⟨(R Z1051 u69 69),(R u70 Z1951 70),Z2853,(R Z4016 u76 76)⟩,⟨Z1307,Z2315,(R Z3184 u58 58),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4105 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1373,Z2369,(R Z3258 u125 125)⟩,⟨Z625,Z1525,Z2627,Z3563⟩,⟨Z895,Z1699,Z2782,Z3928⟩,⟨(R u7 Z1130 7),Z2051,Z2902,(R Z4038 u107 107)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4122,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1392,(R Z2430 u107 107),Z3276⟩,⟨Z682,Z1562,Z2654,Z3620⟩,⟨Z942,Z1784,Z2802,(R Z3956 u100 100)⟩,⟨Z1191,(R Z2168 u122 122),(R u121 Z3027 121),Z4055⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4139,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1460,(R u121 Z2519 121),Z3300⟩,⟨Z769,Z1585,Z2684,Z3829⟩,⟨Z1001,(R Z1901 u69 69),Z2836,(R Z3980 u76 76)⟩,⟨(R u121 Z1255 121),(R u44 Z2238 44),(R (R Z3104 u108 108) u122 122),Z4073⟩⟩,⟨⟨⟨(R Z469 u76 76),Z4155,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1494,Z2579,Z3331⟩,⟨Z840,Z1635,Z2739,Z3883⟩,⟨(R u6 Z1071 6),(R u7 Z1967 7),Z2857,(R (R Z4020 u76 76) u100 100)⟩,⟨(R Z1319 u122 122),(R Z2326 u125 125),(R (R Z3206 u122 122) u125 125),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4109 u100 100),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1377,Z2376,(R Z3263 u125 125)⟩,⟨(R u6 Z644 6),Z1530,Z2642,Z3570⟩,⟨Z907,Z1724,Z2786,Z3936⟩,⟨(R u71 Z1146 71),(R u121 Z2096 121),Z2907,Z4042⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4126 u107 107),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1408,Z2463,Z3280⟩,⟨(R u71 Z714 71),Z1569,Z2660,Z3778⟩,⟨Z949,(R (R Z1797 u100 100) u107 107),Z2806,Z3963⟩,⟨Z1198,(R u44 Z2226 44),(R u121 Z3040 121),Z4061⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4143,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1468,(R u121 Z2528 121),Z3304⟩,⟨(R Z787 u76 76),Z1610,(R Z2694 u100 100),Z3860⟩,⟨Z1034,(R u70 Z1938 70),Z2841,(R Z3991 u100 100)⟩,⟨(R u121 Z1261 121),(R u44 Z2242 44),(R u61 (R u57 Z3112 57) 61),Z4077⟩⟩,⟨⟨⟨Z490,Z4159,Z490,Z490⟩,Z1510,(R Z2588 u122 122),Z3341⟩,⟨Z863,Z1640,(R Z2748 u125 125),Z3908⟩,⟨(R u70 Z1091 70),(R u71 Z1993 71),Z2863,(R Z4024 u76 76)⟩,⟨(R (R Z1344 u25 25) u59 59),Z2356,Z3211,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4098,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1350,Z2361,Z3245⟩,⟨⟨Z609,Z4164,Z609,Z609⟩,Z1516,Z2594,Z3386⟩,⟨Z880,(R u65 Z1679 65),Z2754,(R Z3916 u100 100)⟩,⟨(R u70 Z1100 70),(R u71 Z2002 71),Z2886,(R Z4029 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4114,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1382,Z2410,Z3268⟩,⟨(R u70 Z668 70),Z1538,Z2647,Z3598⟩,⟨Z926,(R Z1742 u100 100),Z2792,Z3946⟩,⟨(R u71 Z1155 71),(R Z2112 u107 107),(R u121 Z2937 121),Z4048⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4131 u107 107),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1419,(R Z2482 u108 108),Z3293⟩,⟨(R u71 Z727 71),Z1575,Z2666,Z3787⟩,⟨Z981,Z1884,Z2813,Z3970⟩,⟨Z1212,(R u44 Z2231 44),Z3085,Z4066⟩⟩,⟨⟨⟨Z437,Z4148,Z437,Z437⟩,(R Z1479 u125 125),(R (R Z2562 u49 49) u58 58),Z3312⟩,⟨(R u65 Z824 65),Z1618,Z2700,Z3868⟩,⟨Z1043,(R u70 Z1947 70),Z2847,Z4005⟩,⟨(R (R Z1293 u25 25) u58 58),Z2309,(R u61 (R u57 Z3123 57) 61),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4102 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1370,Z2366,Z3255⟩,⟨Z618,Z1520,Z2624,Z3505⟩,⟨Z889,(R u65 Z1685 65),Z2766,Z3923⟩,⟨Z1110,Z2011,Z2896,Z4033⟩⟩,⟨⟨⟨Z161,Z4119,Z161,Z161⟩,Z1387,Z2418,Z3273⟩,⟨(R u70 Z676 70),Z1552,Z2651,Z3616⟩,⟨Z935,Z1746,Z2797,Z3952⟩,⟨Z1172,(R (R Z2164 u108 108) u122 122),(R u121 Z2944 121),Z4052⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4135,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1456,(R Z2486 u108 108),Z3297⟩,⟨Z735,Z1581,Z2678,Z3826⟩,⟨Z992,Z1892,Z2833,Z3976⟩,⟨(R u121 Z1249 121),(R u44 Z2235 44),(R Z3100 u122 122),Z4070⟩⟩,⟨⟨⟨Z457,Z4152,Z457,Z457⟩,Z1485,Z2570,Z3317⟩,⟨(R u65 Z832 65),Z1624,Z2733,Z3879⟩,⟨(R Z1053 u69 69),Z1952,Z2854,(R Z4017 u76 76)⟩,⟨Z1312,Z2317,Z3198,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4106 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1374,Z2371,(R Z3259 u125 125)⟩,⟨(R Z627 u69 69),Z1526,Z2629,Z3564⟩,⟨Z897,Z1701,Z2783,Z3930⟩,⟨(R u71 Z1139 71),(R Z2059 u100 100),Z2903,Z4039⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4123 u107 107),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1394,(R Z2433 u107 107),Z3277⟩,⟨(R u7 Z691 7),Z1563,Z2657,Z3756⟩,⟨Z945,(R (R Z1794 u100 100) u107 107),Z2803,Z3958⟩,⟨Z1193,(R (R Z2169 u108 108) u122 122),(R u121 Z3029 121),Z4057⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4140,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1462,(R u121 Z2522 121),Z3301⟩,⟨Z775,Z1587,Z2686,Z3830⟩,⟨Z1002,Z1905,Z2837,Z3984⟩,⟨(R u121 Z1257 121),(R u44 Z2239 44),(R u61 (R u57 Z3106 57) 61),Z4074⟩⟩,⟨⟨⟨Z474,Z4156,Z474,Z474⟩,Z1505,Z2580,Z3333⟩,⟨Z845,Z1636,Z2742,Z3902⟩,⟨(R u6 Z1074 6),(R u7 Z1977 7),Z2858,(R Z4021 u76 76)⟩,⟨(R Z1320 u122 122),(R Z2327 u125 125),(R (R Z3207 u122 122) u125 125),(R Z4090 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4110 u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1378,Z2377,Z3264⟩,⟨(R u6 Z650 6),Z1531,Z2643,Z3572⟩,⟨Z913,Z1725,Z2787,Z3938⟩,⟨(R u71 Z1148 71),(R u121 Z2098 121),Z2909,Z4043⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4127 u107 107),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1410,Z2464,Z3282⟩,⟨(R u71 Z720 71),Z1570,Z2661,Z3780⟩,⟨Z950,Z1879,Z2807,Z3964⟩,⟨Z1200,(R u44 Z2227 44),(R Z3050 u107 107),Z4062⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4144,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1471,(R u121 Z2529 121),Z3306⟩,⟨(R Z790 u76 76),Z1612,(R Z2696 u100 100),Z3861⟩,⟨Z1035,(R u70 Z1940 70),Z2843,(R Z3992 u100 100)⟩,⟨Z1263,(R u44 Z2243 44),(R u61 (R u57 Z3116 57) 61),(R Z4078 u100 100)⟩⟩,⟨⟨⟨Z493,Z4160,Z493,Z493⟩,Z1511,(R Z2589 u122 122),Z3372⟩,⟨Z872,(R u65 Z1670 65),(R Z2750 u125 125),Z3910⟩,⟨(R u70 Z1093 70),(R u71 Z1994 71),Z2866,(R Z4025 u76 76)⟩,⟨(R (R Z1345 u25 25) u59 59),Z2357,(R Z3236 u59 59),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4099,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1355,Z2362,Z3246⟩,⟨⟨Z610,Z4165,Z610,Z610⟩,Z1517,(R (R Z2615 u49 49) u59 59),Z3388⟩,⟨Z882,(R u65 Z1681 65),Z2755,Z3918⟩,⟨(R u70 Z1102 70),(R u71 Z2003 71),Z2890,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4115,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1383,Z2411,Z3269⟩,⟨(R u70 Z670 70),Z1540,Z2648,Z3610⟩,⟨Z928,(R Z1743 u100 100),Z2793,Z3948⟩,⟨(R u71 Z1156 71),Z2117,(R u121 Z2938 121),Z4049⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4132,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1422 u76 76),(R Z2483 u108 108),Z3294⟩,⟨(R u71 Z729 71),Z1576,Z2674,Z3789⟩,⟨Z984,Z1886,Z2814,Z3972⟩,⟨Z1213,(R u44 Z2232 44),Z3087,(R Z4067 u107 107)⟩⟩,⟨⟨⟨Z440,Z4149,Z440,Z440⟩,(R Z1480 u125 125),(R (R Z2563 u49 49) u58 58),Z3314⟩,⟨(R u65 Z826 65),Z1619,Z2729,Z3874⟩,⟨Z1045,(R u70 Z1949 70),Z2849,Z4011⟩,⟨Z1297,Z2311,(R u61 (R u57 Z3124 57) 61),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4103 u100 100) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1371,Z2367,Z3256⟩,⟨Z619,Z1522,Z2625,Z3508⟩,⟨Z892,Z1687,Z2780,Z3924⟩,⟨(R u7 Z1120 7),Z2028,Z2897,Z4034⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4120,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1388,Z2422,Z3274⟩,⟨(R u70 Z677 70),Z1558,Z2652,Z3617⟩,⟨Z937,Z1754,Z2800,Z3954⟩,⟨Z1181,(R (R Z2166 u108 108) u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z4053 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4136,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1457,(R Z2487 u108 108),Z3298⟩,⟨Z758,Z1582,Z2680,Z3827⟩,⟨Z998,Z1895,Z2834,Z3978⟩,⟨(R u121 Z1251 121),(R u44 Z2236 44),(R (R Z3101 u108 108) u122 122),Z4071⟩⟩,⟨⟨⟨Z466,Z4153,Z466,Z466⟩,Z1488,Z2571,Z3319⟩,⟨(R u65 Z834 65),Z1625,Z2736,Z3880⟩,⟨(R Z1056 u69 69),Z1958,Z2855,(R Z4018 u76 76)⟩,⟨(R Z1317 u122 122),(R Z2323 u125 125),Z3204,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4107 u100 100),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1375,Z2372,(R Z3260 u125 125)⟩,⟨(R Z628 u69 69),Z1528,Z2630,Z3566⟩,⟨Z898,Z1707,Z2784,Z3932⟩,⟨(R u71 Z1142 71),(R Z2060 u100 100),Z2904,Z4040⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4124 u107 107),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1402,(R Z2434 u107 107),Z3278⟩,⟨(R u7 Z703 7),Z1564,Z2658,Z3775⟩,⟨Z947,(R Z1795 u100 100),Z2804,(R Z3960 u107 107)⟩,⟨Z1194,(R u44 Z2224 44),(R u121 Z3036 121),Z4058⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4141,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1465,(R u121 Z2523 121),Z3302⟩,⟨Z781,Z1589,Z2688,Z3858⟩,⟨Z1003,(R u6 Z1918 6),Z2839,Z3986⟩,⟨(R u121 Z1258 121),(R u44 Z2240 44),(R u61 (R u57 Z3110 57) 61),Z4075⟩⟩,⟨⟨⟨Z484,Z4157,Z484,Z484⟩,Z1508,Z2583,Z3335⟩,⟨Z854,Z1637,Z2745,(R Z3904 u76 76)⟩,⟨(R u70 Z1086 70),(R u7 Z1978 7),Z2859,(R (R Z4022 u76 76) u107 107)⟩,⟨(R Z1321 u122 122),(R Z2328 u125 125),(R Z3208 u125 125),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4111 u100 100),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1379,Z2378,Z3265⟩,⟨(R u70 Z661 70),Z1533,Z2644,Z3575⟩,⟨Z916,Z1727,Z2788,Z3942⟩,⟨(R u71 Z1150 71),(R u121 Z2100 121),Z2910,Z4044⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4128 u107 107),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1412,Z2465,Z3284⟩,⟨(R u71 Z721 71),Z1571,Z2662,Z3783⟩,⟨Z973,Z1880,Z2808,Z3966⟩,⟨Z1202,(R u44 Z2228 44),Z3052,Z4063⟩⟩,⟨⟨⟨Z417,Z4145,Z417,Z417⟩,(R Z1476 u125 125),(R u121 Z2531 121),Z3307⟩,⟨(R Z791 u76 76),Z1613,(R Z2697 u100 100),Z3862⟩,⟨Z1037,(R u70 Z1941 70),Z2844,(R Z3996 u107 107)⟩,⟨Z1269,Z2303,(R u61 (R u57 Z3117 57) 61),Z4079⟩⟩,⟨⟨⟨(R (R Z522 u76 76) u107 107),Z4161,(R (R Z522 u76 76) u107 107),(R (R Z522 u76 76) u107 107)⟩,Z1512,(R Z2591 u122 122),Z3373⟩,⟨Z873,(R u65 Z1673 65),(R Z2751 u125 125),Z3911⟩,⟨(R u70 Z1095 70),(R u71 Z1997 71),Z2880,(R Z4026 u76 76)⟩,⟨(R (R Z1346 u25 25) u59 59),Z2358,Z3242,Z4095⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866923 ok1866923)
