import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107044881) (lf 155655) (lf 155655)) (lf 3288719399) (lf 14698569923) (lf 17181909176)) (node (node (lf 1433759) (lf 126458065109076) (lf 1433759) (lf 1433759)) (lf 16711688377) (lf 139103053766869) (lf 3293453)) (node (lf 981871590655615122) (lf 5033746499) (lf 131407277777123) (lf 3514795)) (node (lf 125905692598437) (lf 58829979607107) (lf 139104396091565) (lf 15301640197))) (node (node (node (lf 303109) (lf 131951596797976) (lf 303109) (lf 303109)) (lf 106114751783081) (lf 122609976631447) (lf 140754468831420)) (node (node (lf 10403094675) (lf 136354072559706) (lf 10403094675) (lf 10403094675)) (lf 12617859226) (lf 122610245099727) (lf 3162407)) (node (lf 4228128799) (lf 97926090784102505085681668) (lf 128108608659625) (lf 3342701)) (node (lf 15503532199) (lf 13758980293) (lf 16175194343) (lf 11274616839))) (node (node (node (lf 110512261243017) (lf 109963242962996) (lf 110512261243017) (lf 110512261243017)) (lf 11363464596172608667668) (lf 696393) (lf 8658034801)) (node (node (lf 6641530511650192507012) (lf 138555109113976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685058221) (lf 7181492323) (lf 3473717)) (node (lf 725166411895472272) (lf 56630687948871) (lf 9150666052579048063144) (lf 3375481)) (node (lf 101716705222823) (lf 14027448523) (lf 132507192107241) (lf 15435874311))) (node (node (node (lf 1417373) (lf 12885770304) (lf 1417373) (lf 1417373)) (lf 35737953542185) (lf 121510733439131) (lf 3187075)) (node (lf 84122774184073) (lf 96718788228421268288241712) (lf 130307766132933) (lf 3211591)) (node (lf 55528088969251) (lf 12101424440460528091144) (lf 62129722712109) (lf 3383707)) (node (lf 3288703013) (lf 132505178579145) (lf 1007667) (lf 12885426193)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 5704818709) (lf 8389615707)) (node (node (lf 139273) (lf 138552693194836) (lf 139273) (lf 139273)) (lf 106115288703129) (lf 139103053717709) (lf 3244303)) (node (lf 6241624093) (lf 15235326147) (lf 131407277777063) (lf 3457381)) (node (lf 8412490009117514285188) (lf 120410282221763) (lf 1135039063399366828) (lf 868357))) (node (node (node (lf 1351813) (lf 105564391079976) (lf 1351813) (lf 1351813)) (lf 132504104607917) (lf 118211594469526) (lf 17181819102)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 35738221977645) (lf 14967038159) (lf 3424553)) (node (lf 10805829787) (lf 117111747322053) (lf 136904835915945) (lf 3408241)) (node (lf 15503581351) (lf 14832771277) (lf 16175194287) (lf 12885426183))) (node (node (node (lf 237585) (lf 125356405981236) (lf 237585) (lf 237585)) (lf 103915996881045) (lf 5704851481) (lf 17249050873)) (node (lf 47830836371475) (lf 16980091037) (lf 15369789603) (lf 3162431)) (node (lf 2885984291) (lf 127007083520195) (lf 9150666052578913616040) (lf 3473785)) (node (lf 6789194545579406164104) (lf 13893198023) (lf 141303419347177) (lf 16107044871))) (node (node (node (lf 253969) (lf 116561655005256) (lf 253969) (lf 253969)) (lf 66524279119913) (lf 990912328639266970) (lf 3260675)) (node (lf 720660063086346376) (lf 96718788228420168508112928) (lf 1062977070778040516) (lf 3162443)) (node (lf 55528894308389) (lf 114912455614601) (lf 68727060930661) (lf 11275378728)) (node (lf 11879686315) (lf 5839167571) (lf 13651140118577370775602) (lf 14227767313)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 120960574963908) (lf 14020102025499227553852)) (node (node (lf 1187977) (lf 14362165334) (lf 1187977) (lf 1187977)) (lf 136901614280857) (lf 1135028616763703452) (lf 3490073)) (node (lf 14832345243) (lf 14161633475) (lf 1071984270166999238) (lf 3424615)) (node (lf 56627600613411) (lf 119860593516738) (lf 1957999) (lf 16643981317))) (node (node (node (lf 319495) (lf 119858042454056) (lf 319495) (lf 319495)) (lf 3557187603) (lf 5839167561) (lf 1949918)) (node (node (lf 117108257235091) (lf 131956831289446) (lf 117108257235091) (lf 117108257235091)) (lf 68723570810925) (lf 6376005665) (lf 3195179)) (node (lf 14966579355) (lf 7822338331541218279556) (lf 136904835899593) (lf 3506545)) (node (lf 26940786647049) (lf 15906611405) (lf 1974385) (lf 14227767303))) (node (node (node (lf 368669) (lf 136351522422836) (lf 368669) (lf 368669)) (lf 101167217803412) (lf 991257) (lf 17249018049)) (node (lf 118208171548823) (lf 139101174472877) (lf 1876069) (lf 3408193)) (node (lf 11476967587) (lf 118211393151171) (lf 109411845445267746617638954) (lf 3219847)) (node (lf 1400875) (lf 16040714439) (lf 9445818464107209818288) (lf 16912449543))) (node (node (node (lf 647175) (lf 126457259802696) (lf 647175) (lf 647175)) (lf 66524816023577) (lf 8389369947) (lf 3482023)) (node (lf 1269787) (lf 1153027620096901296) (lf 1062977070777794724) (lf 3473751)) (node (lf 88255274414894044026257412) (lf 936859236700815496) (lf 68727060930605) (lf 12885991488)) (node (lf 11879686309) (lf 6107586579) (lf 8121147479) (lf 14630469649)))) (node (node (node (node (lf 1597587) (lf 119856968712216) (lf 1597587) (lf 1597587)) (lf 62126769446957) (lf 990909030104334484) (lf 141304224653501)) (node (node (lf 1204243) (lf 125358956118106) (lf 1204243) (lf 1204243)) (lf 9150449853405299277976) (lf 6376087639) (lf 3178789)) (node (lf 12684861589) (lf 55531042021443) (lf 1071983720075411622) (lf 3391851)) (node (lf 11342766243) (lf 6241755205) (lf 62129856897071) (lf 139271))) (node (node (node (lf 1368199) (lf 131952670539816) (lf 1368199) (lf 1368199)) (lf 33538661834789) (lf 712729) (lf 70926889590849)) (node (node (lf 99516339658901) (lf 16643981418) (lf 99516339658901) (lf 99516339658901)) (lf 12953559221) (lf 1859683) (lf 3277107)) (node (lf 4362346525) (lf 8412670172896167501956) (lf 136905372803241) (lf 3424627)) (node (lf 10920724719606218145800) (lf 6375989323) (lf 13577312605488510795824) (lf 14630469639))) (node (node (node (lf 1417361) (lf 117660629778496) (lf 1417361) (lf 1417361)) (lf 12349390998) (lf 104576584825608357357961242) (lf 141304224686273)) (node (lf 14429708439) (lf 9298023808193998979228) (lf 130307766132963) (lf 3178821)) (node (lf 15235113123) (lf 7896134315035445444742) (lf 1941613) (lf 3441021)) (node (lf 11745452195) (lf 7583965263) (lf 974947) (lf 11274616849))) (node (node (node (lf 1695889) (lf 138551887888456) (lf 1695889) (lf 1695889)) (lf 12416622745) (lf 8389369941) (lf 3178765)) (node (lf 14698127515) (lf 9445602263833815416992) (lf 13208400242012121219110) (lf 3318163)) (node (lf 99517413499043) (lf 1044949476249731208) (lf 139104396091621) (lf 14362001413)) (node (lf 15906218149) (lf 14295916691) (lf 1693423836756623416) (lf 15435874321))))) (node (node (node (node (node (lf 286727) (lf 16107315312) (lf 286727) (lf 286727)) (lf 3154468903) (lf 14698569875) (lf 16712007864)) (node (node (lf 1695903) (lf 14227947604) (lf 1695903) (lf 1695903)) (lf 12416524441) (lf 121510733455517) (lf 3326221)) (node (lf 1286173) (lf 13356277955) (lf 128108608643271) (lf 3375461)) (node (lf 125906229469349) (lf 12175256455500821782594) (lf 139104127590605) (lf 15301910628))) (node (node (node (lf 565253) (lf 136349643374616) (lf 565253) (lf 565253)) (lf 132503030849705) (lf 122609976533143) (lf 140754468700348)) (node (node (lf 10403111059) (lf 138553095848026) (lf 10403111059) (lf 10403111059)) (lf 12617859226) (lf 14967070935) (lf 3211559)) (node (lf 4228112411) (lf 117111478853827) (lf 136905372803303) (lf 3285391)) (node (lf 11745419427) (lf 14832738507) (lf 132507192058063) (lf 11275395112))) (node (node (node (lf 6198790635083801870468) (lf 116560312827956) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103916265447589) (lf 991317) (lf 70926621089857)) (node (lf 7822122132367603810436) (lf 12685058205) (lf 6913024067) (lf 3522869)) (node (lf 864779649745649808) (lf 98530627489893313900199942) (lf 8855486620552901755048) (lf 3408249)) (node (lf 128105521160359) (lf 14027448519) (lf 141303419363565) (lf 15436144742))) (node (node (node (lf 1679517) (lf 131954281152576) (lf 1679517) (lf 1679517)) (lf 35737953542169) (lf 999920078253867210) (lf 3195139)) (node (lf 101715094462613) (lf 96718788228421268288241696) (lf 130307766132901) (lf 3227975)) (node (lf 55528894275619) (lf 114912455614661) (lf 68726792478821) (lf 57349)) (node (lf 4094042157) (lf 941365585509941392) (lf 811091) (lf 12886089792)))) (node (node (node (node (lf 1204357) (lf 16912621692) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 121510330785989) (lf 8255266907)) (node (node (lf 270353) (lf 119861129461846) (lf 270353) (lf 270353)) (lf 136902151184565) (lf 139103053717661) (lf 3293455)) (node (lf 85837127663781805736280084) (lf 13624729795) (lf 131407143526567) (lf 3539301)) (node (lf 8412526040113556504708) (lf 120410416439491) (lf 1080994217999302828) (lf 1089642))) (node (node (node (lf 1613957) (lf 109962437656616) (lf 1613957) (lf 1613957)) (lf 7084346957107568115856) (lf 122060220711062) (lf 2097390)) (node (node (lf 29139004497941) (lf 136354743648356) (lf 29139004497941) (lf 29139004497941)) (lf 35738221977629) (lf 14967038111) (lf 3457321)) (node (lf 10805829783) (lf 125907840344261) (lf 128108608430249) (lf 3441009)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 16040911055) (lf 12886007872))) (node (node (node (lf 368657) (lf 126455917625396) (lf 368657) (lf 368657)) (lf 846777897163456660) (lf 8120868889) (lf 17249050865)) (node (lf 10268893331) (lf 106115557138605) (lf 15504007363) (lf 3309887)) (node (lf 3422855203) (lf 118211393167559) (lf 61030211084363) (lf 3506553)) (node (lf 8560081976655523119240) (lf 14966972619) (lf 9445818464107210014928) (lf 16107233392))) (node (node (node (lf 385041) (lf 117661166649416) (lf 385041) (lf 385041)) (lf 66524279119897) (lf 999919527894007962) (lf 3326211)) (node (lf 828746454143238280) (lf 106115557171377) (lf 1062977070778040484) (lf 3195211)) (node (lf 55528894341157) (lf 128107132035269) (lf 62129722662989) (lf 12080021509)) (node (lf 11611234469) (lf 6107603027) (lf 1859795) (lf 14228267092)))) (node (node (node (node (lf 1335431) (lf 109961363914776) (lf 1335431) (lf 1335431)) (lf 1071953480082866342) (lf 990909030104334484) (lf 14020102025499227422780)) (node (node (lf 1319057) (lf 131955757547606) (lf 1319057) (lf 1319057)) (lf 136902151184553) (lf 1135028616763637916) (lf 3277083)) (node (lf 10805813397) (lf 15235375299) (lf 1071984270166999206) (lf 3457383)) (node (lf 56628003282983) (lf 1679437) (lf 62129856929895) (lf 16644087928))) (node (node (node (lf 581639) (lf 125355600674856) (lf 581639) (lf 581639)) (lf 1378130076700524562) (lf 8120885333) (lf 2105473)) (node (node (lf 99516339626131) (lf 136354877866086) (lf 99516339626131) (lf 99516339626131)) (lf 68723570810909) (lf 6241787937) (lf 3309867)) (node (lf 14966579351) (lf 8412634141899923931268) (lf 136904835899561) (lf 3539313)) (node (lf 10920724719606218145828) (lf 8707854109071898132676) (lf 62129856716849) (lf 14228185172))) (node (node (node (lf 630829) (lf 138550545711156) (lf 630829) (lf 630829)) (lf 103366241058964) (lf 8120770585) (lf 17248952513)) (node (lf 14429659287) (lf 139101174472861) (lf 1603340847750594628) (lf 3440961)) (node (lf 15235063971) (lf 127007486173379) (lf 109412288176133265261412394) (lf 3375485)) (node (lf 1342097980676988962) (lf 16040845519) (lf 9445818464106941382832) (lf 16912539772))) (node (node (node (lf 9961593105864873607174) (lf 13422641224) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 66524279021593) (lf 6241869853) (lf 3547567)) (node (lf 50029725442067) (lf 1153027620096901280) (lf 1892455) (lf 3359067)) (node (lf 95119098552483) (lf 8560226109437932765320) (lf 68726792429645) (lf 13422362629)) (node (lf 12685025453) (lf 14430150867) (lf 7986798679) (lf 14630920282)))) (node (node (node (node (lf 1597603) (lf 125354526933016) (lf 1597603) (lf 1597603)) (lf 62126769446953) (lf 120960574849172) (lf 141304224522429)) (node (node (lf 5570207763) (lf 126458467762266) (lf 5570207763) (lf 5570207763)) (lf 12684976283) (lf 6376087631) (lf 3227941)) (node (lf 14832345237) (lf 55530505183301) (lf 132506789404901) (lf 3441003)) (node (lf 127004935774371) (lf 7315497029) (lf 61030076833871) (lf 1187975))) (node (node (node (lf 1630343) (lf 136350717116456) (lf 1630343) (lf 1630343)) (lf 11363464596172608782372) (lf 8120885321) (lf 8658067569)) (node (node (lf 117108525703317) (lf 16912449642) (lf 117108525703317) (lf 117108525703317)) (lf 12953559213) (lf 6913040483) (lf 3375413)) (node (lf 4362346521) (lf 1630279) (lf 132506789159081) (lf 3473779)) (node (lf 10920724719606218129416) (lf 7449731147) (lf 111225898279995991998988336) (lf 14630838362))) (node (node (node (lf 1679505) (lf 119859653066816) (lf 1679505) (lf 1679505)) (lf 12349390998) (lf 104576584816600607743361050) (lf 141303956250817)) (node (lf 7895918115861830975622) (lf 174826577051678) (lf 128108474425541) (lf 3227973)) (node (lf 1017906985415508131) (lf 8486430125394151096454) (lf 62129722712165) (lf 3473789)) (node (lf 95669055742114) (lf 7583965261) (lf 974931) (lf 11275477032))) (node (node (node (lf 1302663) (lf 117661971955796) (lf 1302663) (lf 1302663)) (lf 16711622837) (lf 8389369933) (lf 3195149)) (node (lf 10671579283) (lf 1597507) (lf 13208364209366475784230) (lf 3408225)) (node (lf 125905692565667) (lf 1663051) (lf 132507057823949) (lf 14362386518)) (node (lf 15906349229) (lf 14698602707) (lf 141303956185273) (lf 15436226662))))) (node (node (node (node (node (lf 548871) (lf 16643981329) (lf 548871) (lf 548871)) (lf 4228243499) (lf 8043744303020015894674) (lf 140754200363192)) (node (node (lf 1695919) (lf 131955623329876) (lf 1695919) (lf 1695919)) (lf 16711622825) (lf 139103053766861) (lf 3162383)) (node (lf 1946378261) (lf 13624713411) (lf 128108608643239) (lf 3391845)) (node (lf 125906229502117) (lf 12175328513094859710530) (lf 139104127590573) (lf 15435874309))) (node (node (node (lf 1122437) (lf 138548666662936) (lf 1122437) (lf 1122437)) (lf 132504104607919) (lf 122060220809414) (lf 139104060407996)) (node (node (lf 14161207443) (lf 126459138850916) (lf 14161207443) (lf 14161207443)) (lf 1392794) (lf 14967070927) (lf 3227943)) (node (lf 6375858207) (lf 125907571876035) (lf 132506789404873) (lf 3342703)) (node (lf 127005338427555) (lf 15906480331) (lf 132507192058031) (lf 12080021511))) (node (node (node (lf 7379382255801213173892) (lf 117659824472116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103916265447573) (lf 696345) (lf 8658034753)) (node (lf 7822230220957683957892) (lf 16980091061) (lf 15504023779) (lf 3277117)) (node (lf 864779649745617040) (lf 113812943986883) (lf 9150634525732254580904) (lf 3424633)) (node (lf 128104447385737) (lf 14966989007) (lf 141303419363561) (lf 868359))) (node (node (node (lf 1679533) (lf 136352327729216) (lf 1679533) (lf 1679533)) (lf 66524816023605) (lf 999920078253867162) (lf 3219847)) (node (lf 101715094462601) (lf 96718788228421268288176160) (lf 128108474179749) (lf 3342663)) (node (lf 29140078370853) (lf 128106595147973) (lf 68726792478797) (lf 1187973)) (node (lf 4094009381) (lf 1080978823360118928) (lf 811059) (lf 13422362641)))) (node (node (node (node (lf 1335429) (lf 92369177608216) (lf 1335429) (lf 1335429)) (lf 11745452199) (lf 121510330785941) (lf 2072701)) (node (node (lf 401425) (lf 125358687682646) (lf 401425) (lf 401425)) (lf 101716973658265) (lf 1135028616763703500) (lf 3326223)) (node (lf 10537361557) (lf 14161600707) (lf 127008828350631) (lf 3359079)) (node (lf 8412526040113757855876) (lf 113263389532354) (lf 1135039063399170220) (lf 16107044869))) (node (node (node (lf 73735) (lf 116559507521576) (lf 73735) (lf 73735)) (lf 8855301943827497320592) (lf 999917328870719638) (lf 2097374)) (node (node (lf 46732801155093) (lf 138553766936676) (lf 46732801155093) (lf 46732801155093)) (lf 68723839311925) (lf 1004422578034032798) (lf 3522857)) (node (lf 14966595743) (lf 125908377215173) (lf 136905372803301) (lf 3457393)) (node (lf 1384489) (lf 14832738501) (lf 16040911023) (lf 13422362631))) (node (node (node (lf 630801) (lf 12080463924) (lf 630801) (lf 630801)) (lf 103366442524836) (lf 991305) (lf 17249050817)) (node (lf 118207768879251) (lf 106115557138589) (lf 15504007331) (lf 3326271)) (node (lf 2886000675) (lf 127007486189767) (lf 109412288176133265261609034) (lf 3539321)) (node (lf 8560118005452542083208) (lf 16040714443) (lf 9445818464107210014896) (lf 16643981319))) (node (node (node (lf 647185) (lf 119860189937736) (lf 647185) (lf 647185)) (lf 35737953443865) (lf 1810525) (lf 3350935)) (node (lf 828750302635278472) (lf 141300197728441) (lf 1044961022799544484) (lf 3244363)) (node (lf 88253503491431971867082756) (lf 128106595131529) (lf 62129722662957) (lf 12080685108)) (node (lf 12684992683) (lf 6107619411) (lf 1851602) (lf 14362001425)))) (node (node (node (node (lf 1597575) (lf 116558433779736) (lf 1597575) (lf 1597575)) (lf 62126769446959) (lf 120960574963860) (lf 14020102025498287898684)) (node (node (lf 1450129) (lf 136353804124246) (lf 1450129) (lf 1450129)) (lf 136902151184537) (lf 1135028616360984732) (lf 3440925)) (node (lf 12684894365) (lf 8338874188302428700867) (lf 1044962122311188646) (lf 3539303)) (node (lf 10846892702916925472774) (lf 5167996997) (lf 62129856929839) (lf 16912449541))) (node (node (node (lf 1122439) (lf 126455112319016) (lf 1122439) (lf 1122439)) (lf 1482805) (lf 712777) (lf 70926889590897)) (node (node (lf 117108525670547) (lf 138553901154406) (lf 117108525670547) (lf 117108525670547)) (lf 11658630518499183001628) (lf 663585) (lf 3211569)) (node (lf 1318945) (lf 8412670170696942895236) (lf 128108474212521) (lf 3359091)) (node (lf 10920688686960707141640) (lf 6376005711) (lf 13577380161132323242064) (lf 14362001415))) (node (node (node (lf 9887797121271134814212) (lf 109964048269376) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1507494) (lf 1794139) (lf 141304224751857)) (node (lf 10671546515) (lf 139100905971885) (lf 1603340847750594596) (lf 3473729)) (node (lf 11476983971) (lf 127008023044291) (lf 109412288167125515646877738) (lf 3391869)) (node (lf 11745468587) (lf 8781650092566125297862) (lf 9445818463007429755056) (lf 10200743953))) (node (node (node (lf 1302673) (lf 131954818023496) (lf 1302673) (lf 1302673)) (lf 12953526453) (lf 51133398294605) (lf 3383707)) (node (lf 1270031589472165906) (lf 1153027620096835744) (lf 65428391780423) (lf 3391835)) (node (lf 99517145063587) (lf 1044945627757707400) (lf 68726792429613) (lf 13422862408)) (node (lf 15906250925) (lf 14698586323) (lf 1684412239321022550) (lf 15301640209)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 91880723694654925561987088) (lf 1761367) (lf 139104127525053)) (node (node (lf 3422773267) (lf 14630600794) (lf 3422773267) (lf 3422773267)) (lf 1540266) (lf 6376087583) (lf 3309861)) (node (lf 14832607389) (lf 55531042054213) (lf 136904835916005) (lf 3457387)) (node (lf 11745435815) (lf 7315628109) (lf 61030076833839) (lf 10200743943))) (node (node (node (lf 1122313) (lf 138549740404776) (lf 1122313) (lf 1122313)) (lf 11363464596172608782356) (lf 5839069209) (lf 70926889525313)) (node (node (lf 117110136316053) (lf 136355548954736) (lf 117110136316053) (lf 117110136316053)) (lf 12953559197) (lf 7181475939) (lf 3391797)) (node (lf 106113677910173) (lf 56630687899719) (lf 136904835670185) (lf 3162487)) (node (lf 97318121824421) (lf 6375989319) (lf 13577380161132323012656) (lf 15301640199))) (node (node (node (lf 1286277) (lf 125357211287616) (lf 1286277) (lf 1286277)) (lf 1360022) (lf 122610379350227) (lf 1157563659344281792)) (node (lf 1253401) (lf 1581121) (lf 130307497681093) (lf 3293509)) (node (lf 1351717) (lf 8486466157489704943750) (lf 68727060930667) (lf 3506557)) (node (lf 3288703019) (lf 7583965257) (lf 974899) (lf 12080021521))) (node (node (node (lf 1433735) (lf 119860995244116) (lf 1433735) (lf 1433735)) (lf 12953526441) (lf 8389369885) (lf 3244301)) (node (lf 14698143899) (lf 4765294659) (lf 13208400238163494748198) (lf 3473761)) (node (lf 125906229436579) (lf 58829979623499) (lf 132507057823917) (lf 14630469637)) (node (lf 1433647) (lf 14430134467) (lf 17181909224) (lf 868369))))) (node (node (node (node (node (lf 548883) (lf 16644186232) (lf 548883) (lf 548883)) (lf 11879702699) (lf 1744981) (lf 8389615723)) (node (node (lf 927837191354318982) (lf 136353669906516) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711622809) (lf 139103053766813) (lf 3211535)) (node (lf 4093911069) (lf 14161584323) (lf 131407277777095) (lf 3424613)) (node (lf 6641602578041397330052) (lf 120410416455883) (lf 1135039063399366860) (lf 15436128358))) (node (node (node (lf 1220741) (lf 98967321215016) (lf 1220741) (lf 1220741)) (lf 106114751766697) (lf 122060220809366) (lf 17248936159)) (node (node (lf 14161240211) (lf 15301689444) (lf 14161240211) (lf 14161240211)) (lf 1548349) (lf 14967070879) (lf 3408169)) (node (lf 86441664369572614550798358) (lf 125908377182403) (lf 136904835915977) (lf 3375473)) (node (lf 15503515811) (lf 14027432133) (lf 16175194319) (lf 12080701492))) (node (node (node (lf 7379454313395251101828) (lf 119858847760436) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716973625493) (lf 8120868937) (lf 8657969217)) (node (lf 1237015) (lf 16980091053) (lf 15369789635) (lf 3309885)) (node (lf 2617548835) (lf 118210990497987) (lf 9150666052579047833768) (lf 3449251)) (node (lf 128105521160329) (lf 16040730831) (lf 141303419363537) (lf 1106026))) (node (node (node (lf 918828892453732484) (lf 138551351017536) (lf 918828892453732484) (lf 918828892453732484)) (lf 31339638497305) (lf 999920078253801626) (lf 3227907)) (node (lf 101715094446217) (lf 96718788228421268019740704) (lf 130307497435301) (lf 3424585)) (node (lf 55528357437477) (lf 110514274869385) (lf 68726792478765) (lf 10201636888)) (node (lf 7315234853) (lf 1728595) (lf 679987) (lf 13422960712)))) (node (node (node (node (lf 1597573) (lf 98966247473176) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 121510330671253) (lf 14020102025499227553884)) (node (node (lf 663569) (lf 126458199326806) (lf 663569) (lf 663569)) (lf 136901614280873) (lf 995415378645057692) (lf 3424537)) (node (lf 12684861595) (lf 15235342531) (lf 131407143297191) (lf 3408231)) (node (lf 1368103) (lf 119860593524939) (lf 1135037413527748780) (lf 16107217008))) (node (node (node (lf 188423) (lf 117659019165736) (lf 188423) (lf 188423)) (lf 3557187619) (lf 712789) (lf 17181819102)) (node (node (lf 46732801187861) (lf 15435907174) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311901) (lf 6376104017) (lf 3162411)) (node (lf 10671579287) (lf 125908377247941) (lf 132506789388489) (lf 3482023)) (node (lf 26940786663461) (lf 15906480325) (lf 1080995317645164718) (lf 13422878792))) (node (node (node (lf 368645) (lf 131953475846196) (lf 368645) (lf 368645)) (lf 103366442524820) (lf 598041) (lf 17249018097)) (node (lf 10671562903) (lf 139101174472885) (lf 1035953273856082082) (lf 3350935)) (node (lf 11208532131) (lf 127008023060679) (lf 109412288176133265261609002) (lf 3187075)) (node (lf 8560118009301034123400) (lf 14966972615) (lf 8892402629997261095088) (lf 16644104312))) (node (node (node (lf 253959) (lf 125357748158536) (lf 253959) (lf 253959)) (lf 66524816023593) (lf 6241869909) (lf 3449251)) (node (lf 828750302635262088) (lf 869298094524989600) (lf 1062975421309026468) (lf 3342667)) (node (lf 88255274378863047984037892) (lf 1044949476249747652) (lf 68727060930637) (lf 12885426181)) (node (lf 15906218155) (lf 6107586627) (lf 8121147495) (lf 14362484822)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 62125695672361) (lf 117112082825364) (lf 141304224653533)) (node (node (lf 1712273) (lf 138552827412566) (lf 1712273) (lf 1712273)) (lf 136901614182553) (lf 1826911) (lf 3490079)) (node (lf 14832378013) (lf 1613893) (lf 1071984270166769830) (lf 3359083)) (node (lf 96218610196643) (lf 7315497035) (lf 62129856897103) (lf 16912523388))) (node (node (node (lf 1237127) (lf 11275157544) (lf 1237127) (lf 1237127)) (lf 31339638579237) (lf 991319) (lf 8658067577)) (node (node (lf 117110136283283) (lf 16107044970) (lf 117110136283283) (lf 117110136283283)) (lf 11658900736126696652828) (lf 12987084340327048937504) (lf 3244337)) (node (lf 4362346527) (lf 8412670172895966150788) (lf 136905372803273) (lf 3391859)) (node (lf 10920724715757726105608) (lf 5302214727) (lf 13577380161132323242032) (lf 14362402902))) (node (node (node (lf 1286289) (lf 116561118134336) (lf 1286289) (lf 1286289)) (lf 1507478) (lf 104576584825608357357961290) (lf 141304224751809)) (node (lf 14429642899) (lf 139100905971869) (lf 1603336999258325028) (lf 3522881)) (node (lf 15235080355) (lf 127008023109831) (lf 109412288176132714901618730) (lf 3416479)) (node (lf 11611234467) (lf 1712209) (lf 1007735) (lf 10201735192))) (node (node (node (lf 1433745) (lf 136352864600136) (lf 1433745) (lf 1433745)) (lf 12416622761) (lf 68725718605909) (lf 3227913)) (node (lf 10671595675) (lf 1153027619828400288) (lf 13208400242012121219142) (lf 3440987)) (node (lf 125905424130211) (lf 1044949476249747592) (lf 110016824868412175078228012) (lf 14228168788)) (node (lf 12684992677) (lf 14295916739) (lf 2039929) (lf 15302008932)))) (node (node (node (node (lf 73733) (lf 10201415704) (lf 73733) (lf 73733)) (lf 132503030849709) (lf 103367511432038389123694614) (lf 140754468831452)) (node (node (lf 10134659219) (lf 131956025983066) (lf 10134659219) (lf 10134659219)) (lf 1540250) (lf 52232909938719) (lf 3326245)) (node (lf 1302559) (lf 55531042086981) (lf 128108608659657) (lf 3506539)) (node (lf 127005338443943) (lf 14027432139) (lf 13503516619794991923246) (lf 10201653272))) (node (node (node (lf 79791760533807327459983364) (lf 105565196386356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11363446580124630417428) (lf 8120885273) (lf 8658067521)) (node (node (lf 117110136348821) (lf 138554572243056) (lf 117110136348821) (lf 117110136348821)) (lf 16980123837) (lf 6778806307) (lf 3424565)) (node (lf 106113677910169) (lf 56630687883331) (lf 9150666052579048063176) (lf 3252619)) (node (lf 101716168335525) (lf 7449862223) (lf 13577380161132188794928) (lf 15301927012))) (node (node (node (lf 1679493) (lf 126456722931776) (lf 1679493) (lf 1679493)) (lf 1515577) (lf 122610379350171) (lf 3162371)) (node (lf 84626873552489231146975240) (lf 35738356260913) (lf 125909316706469) (lf 3342661)) (node (lf 29139809902627) (lf 1646665) (lf 62129722712141) (lf 3539325)) (node (lf 3020251173) (lf 114912858317001) (lf 1007715) (lf 12080783412))) (node (node (node (lf 1695879) (lf 125358553464916) (lf 1695879) (lf 1695879)) (lf 12953526425) (lf 121510733455565) (lf 3260685)) (node (lf 14698111123) (lf 5033730115) (lf 13208400242012120989734) (lf 3490145)) (node (lf 99517413531813) (lf 58829979639883) (lf 139104396091597) (lf 14630821978)) (node (lf 3288719403) (lf 14430134419) (lf 140754200363192) (lf 1187946))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c1ee87f70c921804323821b144e1cb433886fd096e04ec5034a278b7e285e2ad87fe941b164c3ff49e7858a0a72468c0930122097c1388a168c3b015c02d84a30926282404b80950c96187446889eb0baa174451385910b4228344f387fa9443034c48f49e78ffe13043f183f300ee01d402c80571442201c29685370a7218043fb89e70fb5288626083f308a21f5c22687e70a761f6c13785f90e8219d438684f706762332468c05700b6128c249864b1442201c46885ef12ae1fea514c0bd0fad23465108807012602444688a1b88a2285a468c25f00ae016c25184930af21fdc51088070c961ffc25e861d012e02445148a1b11a216443fd85f90e8219d438684f706760ddc516c44d0fcd288602b805b0946124c3258a2a8c3b015c02d84a30926192c5048a21144e18745168a2b100d28b604a80930c8a0bd43f14a2b8bfa28a62e0862a944f192c25183f3012e025403b807500b2015c2ea85d10b421fec2f788070a5a17b45098a269443015c02d84a30926192c3ff8a0907e601dc03a8059141a1f8c32288070c0217f429b85390a4614b43ed87fb0fee130431585910b8227ac4f3ca210fbe05a44f386750e1a13dc19d842901ae17b4513c101054a28960ac81da93cf1aec38184d713ce288e18b84169443016c3b282450bda105c1848332943f284c2f64a1d82d22452506c4a300ae016c249864b012a024c5064a0980b6015c50484a3091d286e04b80950ba6185c2e74a19812e02441a7852706ed1c463a38710942f1f5c50ac0d301d9284e00b8019099d2846187830906e524063cd876509962402507c4c50bd9283615f82f49417086c0dc4a098fde10bc3f54a07850e1f5a502c07500ae029c0804a0383b60a92500c21b0b6d27fe31d860e93fb193c31649ab812a024414289aa93f70c242f649f98fc60bde14082f693ef0a043f149f58c9e200a4f9c8f709a927c60d3851893df069c28a49ed871a11aa4f5c64b0c4127a6325861e8daf133c2f646738ce61b5a4f3c2a70152097c12282410fbd19be3ac866f0e0e13524f2c27b0fbd278e14287da93c30f7431d85be919f233c38342f7812a024c32882f693bf0a9c4eec27b0499276e1ee85b493b3086c4ebc64707ba16fa17cc27505f12756303863913a1274e13c825093a3158c30849cf858a094a4e6c2c50c45272e153824c9393192430f49c78c3e202a4e2c097012a15642b185d50cb2202a4e1c4bd1383156c26946638ea2198a33dc67b00e526fe0f281e105d126f615f86209377120425648e5867a0f742da87270ec217cc47249b9894618c24dbc6450fc524762c8862a91a3025c04a864b123919e633c80548e8b23443a24661863a134a32fc6610cbd26d615686390c251ba63a786e893670c141d0833693630fd423249af8cb226b416889518afe25424d6c6230c42122c2c049ab8342073a168c2d305a126a61d583a709d1269e2d281a50a25269613e825493470eb419849a1875a0cda477c4c509d9121e24388ee933f0b3c127499d869a14424cdc27f04ad26662928512932f125c3164995833209624c9c1a704b126460fb8066931f0a1c300498d89b617b24c5c941048126261488600930f24643814985818e2572346c2b9049919b6039866d0d19260e15f862293030c0c1ad497f84f6180a4bec0ff054915ee2bd806692f70b3c31146ad8ce61ab2354c7470d5125d64ba861292f3008c010893692ef0cb427445818afe16024bac8cf0d7d25ce25d84fc92e31c14353496f869e14424b6c27b0c011af63ab86bc8e0b1d5c38245818b02019a348c7010d2125ae19684ec92d319bc3a249678e8a1d1c36949438a7a250a4b2c2a7053d258e15f829e92c30b1414f495f865e019a4aec27b04ad1aae33886aa92b71614033495984fa096a4abc5a10c5525560d0825c92a709f412b49518912187a4a7c613129b1d0c4a5c7570ea925261428256928f09d412b4935926a1aaa361c6730d850b461688066928b195c3004943851e180a4a0c7090d8124fe48c8740927b1d143a3872a9277128c216493988e2184a49bc4bb09ad24d639787488d4b1cfc35249338cae24c614085fe925f063c12e492d8c9a187a495c2810c0124a61a7891e924f0cb41bc49258a3a17f2491c28b0cb617fa371c73f0dc524862368456923f0fcc214491d8b42174a47ac8f50d79246e13d825892331d843864917863a135a48ac4bb09a9244e1f9842683ff07fc0e949118dd21d3c36c490f89da13ac1d7857d00cd243627684eb075e0cc2485c5ad07a2021a484c4bd0ab6153a483c4bd0ac61532482c7530e2f1d8438b49038c9e18a2480c4cd00390e961d281ef00cd23fe0ea82a091fb13242f648fb8b4e23e6325862891ef1c1447ac7570e851c4e397871291ab235400448f3895618c2478c0ff08c91c26338870891df121403346878c9218b233dc68700aa1996332867a91db164c27c465f8cbe0022475c00900aa197c3a7867891d3075c14e48e78c9218aa472c70d09ed238e0eb82c70539238615c829e91bf15a446ec2ad0c21236e1a7842491b317cc27b4345868a235e1c5831491ab01cc33187510d0d234e343807291a3183c467c66f0eb1066e0cd8514919b034c21448cb8bde17e2464c1a10a29231e05e8416918b10dc226886a9187230c221843710f5230e443842f1129) (q (ReplayFast.packedGroup 6 0x1b3636786cc8d3f1b3c34f40738df201ca335c7230cd519a639186688ccf1cfc333469b8e7e1a6a33bc73f0ced1b263a886ea8d631d4435845f58e9e17d235cc74f0d911abe3a786ae8d431d3c35045e98e8e17a234bc7570e6d1a563ab86f48d071d84341468b8ec21bca093c701024d17d639e85f48bd31ce42f446838e6a17a233fc73b0bd108ce35c8232824f1a5c093410b8d2a042a039c68b00e5015634180548cfb19f402a466b8cfe0152004c66b001119a633480088ccf199c0044a6b8ad229aa4c3c4bb130d1d1631a874493db100c4f64a9189762a42546c63b1525269e13f8a8c921713344d343438076242a10ec08d043905c6010817082db00840b6416f804205ba0cac03103290c860198342807f008c190401f803e00fa483c607120d2af62988602935707ac55e422d812a08b24c0c03b1301268e01589a2934314a44d543e5805626821aec03b06b90d6601d835886b700ec1ad433580560cd2023c035008d0f8e04b83e28457025c1f240c1804e0302061c0270185031601380c483ff0254115414581260512021c0350085011601a804483bb07740ff41418126050206dc03701b50cc60158330831b00a40c641438126050a0d5c03903550cde0158336866700ac199433980560ce20c5c029031506260148188830f00a40c34abf804e2afa53bc3a114ed26ce01589b295a714cc301422d83d208b2568c11d092a2b3e03282d88e5f0d5c28c471d8e5e1c72566c04101dd1afe3a386be8e331d5c38c4acb82620a7a342c68500e52b260f781da958f11f415986128d03015437c8680958b181c561c55d0c212aae238887c8dbb2aac2da46638cc6002235ac6f90db9199610e80550cca1ad236dc73f0db52b06153829c957f028408680c4957b05440c54abb82aa0a7255cc609156f11c43074755854e1d5c3aa8610956b07ac14e4ab38a6617fa558c7eb0f6609f412b8255033a2acc55888868e4f16d4386c7270e192ac63288ab0956709f412b85f71186034c2288814956318ac31683d30266021a557c3ed10f92ab62db8aab8c222aa64a587288b1315642df457b8afa15ea2c3c58700ca1622553c0a7143d2a9630389089547181c4414aa18342095254fc1a704b92a7603180610b1527be26689ee9537083c0ed4a99891612240334a9785da095254ac64f0bf92a4e1ee85930aba16d2548c5ef0bf224fc27e4a8f84a2093408c80c2951b033c12b490d921a00ac2764a8b8c7e294a39bc7370bd12a260bb84ea94ff193c4ab4a2b850a17fa47dc8fb0c9e28ac53f8a878b5218aa47dc4a911f52a16013802b082d2a0e29684f095030fcc20a4a2b8c9e187451589e88b8317042fe4a7f94fe00dc01c825c94ff021c53ec4ab0c5925060b48941143929ee3e78086862311942338311071929e625d84bd115d1a163a786849283250411d4a77860a0e324c3c4f7130e134a53ac02702321602539c6330c5929c63ff8a6f8c0e158c3074a6d843616fa4fcc5b7043627e2383c747062e1c1c2694a6b8c7619bc3074a698e8e1c1a347c7470d1d299e31f89f894cb194430046e78e8e1b9a512c07700b22892531c64b0c59298626385ec94bf0fec2f64a5d94121ffa52dc0a3053d29662c8863094af158c3ff4a558a62249a529c2ad0c25294632486288e5b1cbc3964a4f8c9217f2526c07700f213142d74a4b8fde29261f985ec948f15e404b80950caa291629685d494870fcc2124a418ab62902202c01700361012520c4bd09a91a263448072947f03c414f4a3b8af227aa33ac64d0c59187630e86750c591bfe38086fe946b0fcc46d4a098c0e157430749bb87ea17b233ac67500b6015c4dd864b092612541fa829d00ee01640ed81590bd927de482854e937719d430e807700ea016402b8631053a0a7c4dd8101002e076a4ddc46101fe26ec2f646758c36187403c805b00b2015c33a82d90ca6125424983f50c6217b44dd89ed803203fc4f649bb80f201dc48085ae8ceb015c02d861b092a124c1fa82b910160a9c319861d08da18c42f685911376201c32e85a10ffe181c30987530cea1c34504827913ed28263fd85ef097209540c784f8937701e403b864f04f6095428585ae8c3b282430e87ef146a201c4dd8a1908721f5a4ddca3b137601d402c805705b20a7c22f8101002e01dc02c8a3d83b60a7250cc09301220a4450c4a3b946a28e617b8806946f15743ff4a319462202a51ac61d146710dc3f74927812e02444934a318c0e1ffa517c637100d26ee30e8a0900f201d44dd47458bf215a43a247278ec21c9a50cc0bd01dd281e04980910ce3034c14380ec8c3b28241f9846d0126024402d80570946124c30e8a070ce21f5c06980e9016203b414388070bde28643fd46718ce2289e2288806943716bc3154a078c3a015c02d84a3092611b43388807140e024c0488a1a943324042f64a07941211b430e880300ae016c25184930ce2201c22687e70c820fcc04b809104be281c2fc87410cea1c3450c8a27123e0dc406b832d0bda24042a04a2790060cec1a787fb0ffe288e2c984c109ed286614189f6940f18742368a0900ae016c25184930ce2201c04b809301220de41bb840f084603a44fbc4510fad19c6324860113c619c4324862b00f201dc2d746718c9217f43008803092e286428e867113ed1bf60548a228ce3) (ReplayFast.packedGroup 6 0x3c006800b0e76003c006800b150a1dd43bd802b004a1e4a015c00f001a002c3ba802b0f25009621c8767050e00925f2c64b0c552f8e30885df09a92f8609780da97bf04bc0804bdd855205ac1204bdb892e18c25ecca9b05390ace06c825c81570acc055824097af14243154bd58cae260a5e9c6510bfd01762d48630804f0cec548402580ba009c012812a805724ac32b802a97a30f341c64bcf8a32108c3184bcd8c6217143164bcb88861cd25e4c65312ad2f1e12b81ab0102036a4a2c28112891d5625c84f9053a1d543874bc5842206aa5e1c21b055a2ab25e0c611177f252c3684bbd8ca618aa4dec64d13792eee2c985b6977309dc128447788ee18243094bb784360f742de41658552059411d415f82ca057a057c2ab015d2ed6294860296d3083c1524a6b8c7a15a430a405f82d229aa015c05d0056009c02f841716d20fd42494b4d85622d325d9c48117630fd420c4a8587e62a125d7c3bb0d8b0bfc1c142b58cd61b1415a47418d061d025d6c2bf05392eae12f81c8820f0b9c08382e09753067412d4ba782d227ce4f985f8974b0a5c3004ba3843606ca58fc027004a2c7a46cc33d09822362095c0ef01d604ac0a14b3b86ea2cec1bc4ba18ca21ce25cfc6510c592e7629e860297371a0c3a943cb879611a25ccc12d028523662c988d8972f018c030858e91ab0c341e1835c86830cfc1a088d4972b0b5416b80669323188430f84eb023a26425c9c29f03da0a925c8c5b5127a17e2101c203029a074a5c7c18309d52e3610d85bc97170ab4130816917092e265008b878e0a1ca25c2ca690d7e2e0e26a8b818bca08ea5bfc27b04f21dc25bec395007d2d765ae84d296f7063c12a4b79897e08bc34b4b7784f609525bac2890d192dce2548b718b5618c25b7c65115c12db626584cd0e45257e20a8417023a257a476c4c111d92dae0098015006d2da6013802b08352d9e2148981879e26025b2c453087a22525b1c3eb08b12d8604f80c091eb23d411e4b5f86ca0c0c1994a4182d229025aec7090cfd2d6e01680310f7a05a40db4b59811e02342de495b8b06256a5abcb0b02d21fd25aac4c10d2d15d6262857496a709a4130886496a30fcc58e4b4f8a46180a5a6c5710c212d2e28e84ea96930c141d083329653147c5944135826a1bfc25b4b4787e610425a2c3f5090210525a1c3f509022c725a0c4eb09de14c41984b3f865a105a4e8c08f13a12cf6293896e96770f0c1154b3995022cb44d84b319662118a59bc4b909f12cd620185ec9667146c262857909d52cc60988468965f2be440e4b2d821a028406045758a3e25ba0b3c57502cd2cae3ef8011002a004c37c4aab88f22aaa594c4c512ed2c9e196879987e6105a1c2c27f15e900261c286ef00aa1e640044b2580261cd2591c7a915c21e72590c32d09e12c7e06980ea963b0cb4208415f82be23aa58dc32708212c661fd8af8962f12f44264b158c4618842c28486962714944b74b11898a2ba41aa890c961f0d3c2144b0d834e0d5c5834b0b811202340dd4a078fae281c3f74b098a6217f2057c0af04792c1e00a801100710e5e2a783970aad2c16262851b09d52c0e2b583db0b692c061e58a7695ff0fc43334afd8ff21f0433d46fd8e0a1af426b86fd047d2bee1f98af981a6109a57bc4ed09d207e40c349a993520f8a57ac0d304ad2bce10d875095e322dc1ee887295db14742968aed07ba22c2577c42f086a21a2576c51d0a6221c2575c3d106b12ba6262851d0a212b9e1fb832706292b9626284e895c7149c2fe47f3911a126444c422d8fe60054008801304592b8614a860095bf0a1c2ff4add908e12644224adb95b609bc132882695b720a4134883e95b311c44504ad7895212ac00a4ad5878a0f3c1bb4a938f760c3c21449d187b60f6433d49ab9122224c44786070b26153a46fc13102011f4e09681408f9f15ec03387cb865e13ba3e3c20f0422056a3e1c1a50a311efe29285108f7700ec01b84288f6f04ec25b47b38c12181c44e47af88e222723d5c5930a991e9e53c856309a51e8e39186eb0f3f12f426947878f0e22dc2b188a88f3704cc06d47978f2e113422888128f2f208c22788768f1f0c8c1b847718eee1dc23c5c4cb0a21011e04880468f0f15742b488a68f07105c08d84108eff035c12b4777886e114440b4775886e1cf23b8c8950872208a3b6c845086e21423b4c03b007214623a7c1510e9d1d96128824f03ee06223b0c5270c051d5e130816904751d4609d826d05d11d3e0f5818682cf059c48a47478c7a237a39fc60713a100763c7801c8e7b1dec3a3473b8eee1cfa39cc7710e791cde3cb873a8e6b1e4c39c47238f161cda380c7750e691be63b687228deb1d9c38046f38f0e1be2375c7830de91b3e3b486f2845b1dfc37542078eca1b3a01ac025006900a601489aa810f081c1164047804a011a021c025008501160128044803f0224016801e802b005404340138026021a008c011010d00763e5801c8e8f1edc00e473f8f66007239ec7ab00391cee3e9801c8e731f3c00e47378f8e007239ac7af00391c8e3d3801c8e031e7c00e46f98f86007237ac7bf00391bce3d1801c8dd71eec00e46cf8f36007203ec07d003901ee03d801c807700ec00e40398072007201ac035003901fe03f801c806f00dc00e40558d9e0152004c6cf0011))) (q (ReplayFast.packedGroup 6 0x305600c80c098271af41204a05897613e2103c07507ea0fe41fb8a05040e0a940aa825504ba0a1c06d4c1187ea08b2606c563097a1cfc603c4d5054e05741264bab829e06225b5c26f0bf11f7e185835a812702a411e80bd0fbd015e049809100ae03bc076809f01892a3e10a8b6a945315c410c85b6942f055415248f1880623c24e2c17d04a5240600685ec877f030c12943b5876a0efc2da48c98a422322468c21b05d1174e128809f151d00360068c070fd5140e187835a86bb296427c418b861e0d72006c18b0019070e12e81c304ad062e2f58a170c3a105402d8c11145e062c40385ef0be21fec3f78901013e24a2006c7ff00b6285c6088a2f062e1fdc04b8091181a1fbc514837706760d3c3fd800d1006164c2ad8986801b285c3fb818b100e016c6088a2f012e02441bb834f0ff60cec18b800d0972140c38787130e0a1d2426985f9138a23443f145038a06202c25c8097012a13dc2c8864b0ba528a660687ef0ffe17ac50b861d082a016c6088a2f06120c5c0c58807001a0d9448f809f1202081c0a98157175614ec3ed8c130e121d242fc826904e628a43ef4c1398220c5c50b87f70a06202c30e84b909a615644f44bab942e1fdc0c58807001a025404888030a822eac47b4c118c3a17ac2084c0f968e0d7250bca170316201c22689270fcd30360c58437100d285e26d818b100e17ac30e8a168a0718742814a2581fe0a8a281c18b100e140c21b844308a21fbc3f58afb0fad27d62b184d48b1f15a440145038c1a016402d8503144a27d43f3858f012e024429784dd06f1289602c805b0b19140e2818a24980f062c516c443100d28960c588070bd6285e20889e293f31fec54687fe93eb062c2e0c44d100d140e03b807500f21704251822d0a06200c4fa818b145a201a4fac4710c120c5c0c58807001a12e44c587f709b6249e49389e388861faa4c5c569144a134a281c5c100ea01dc03c84a3045a11c43048309062e003402d850309b61fdc19985250ffe158c51287a68b83062c51988068a07025c04a85cf0c4e17520c5c61d0bd6025c04a809100ee01d402c807900b6140c3f58411082a0c2405489e3100627d43fb83330b82133448085270ec21ffc05b837704be2cac0c5850d180e072c3ed8a4102d2262a2e0c9f50fee278c40187fb00b617ac30e85030fd610441848333062e170400687ff0ab6164c32886490fc6202c30387a70e121c143ad87290e8e28043ef89430fb527d62f5861d0a061fac2088309082a01e426284c9163a0d6c10387e70162027c3eb8429087a1fba4f1c64f0b81272e5df82e28a0717044fa89e30fee170400684b9142e140c3f3831d09a61c243ad87ff0c92202c23c8a088a07285c02d840713c630343fb85c1012e02441bc83710bf614f428187db0ff61924405847913961ca450689f89397003425c87051296135450e861502ba272a606c309066d285e4f18a170fed278e2e089e313e9302e07f846893c71ffc606880b0aba17046058603098a1fec2c9800d08f228243ad872d13c627e600689f8981b19242e04c0b981619244054c0b8a621f9c26287fb0ffe003460449cb93961f7a604ca8d08f21ca44a58a0893cb0f7418e85b5170e134a2e0c5fd0c3a17ac02d85c1100614b429b87e7145e2792512c7090eb6183a2e0c5fd0c3a17ac2e0853109b61f9c4f2c411136f11043f545c18c0227943fb89b70b82202c300825f144a278a517c309066528962b4800d097205a426a870b0e121b0c3ad8a250fc60ab446e85e10475289604a809305e926de2e0860100b2015c13d82f705b117062d885fd0c3a016402d861f09b2162a006c00d00b2016c3198a2f1016187430f8a250b1500363198a2f101626dc403861d0c3e17040064a4d86122a12512ca4d0c5526de4db8a2f101628945d64a3994721f8a517ca67145d301e02c84cd00ee076c56046698bda0fe410342338cd208ca602c0bd0829300e601810d11c1300e13a824e9803156c2a6472584a2093408c872497ff0b04161806697fb1324128824d09d613b408c83af0e4b07ec033466d8cda1c92556c63d15592fee14e82a5021e237a330c55b0cc12fe626484ee97ef0ec408e806695ff0fbc57f4b13869e24a458985170f160334266803897eb0b1c3104bf38c46187c1648580970329a435f8b8109ad04f632d8bf305e604f40334bf38cb60bc611482f097e319345f7c5ad0c552fb605e824e91ef17e447b89c287970fd41e589b0814b02943cd4beb8fae004c00a80110de923561bc88d506e92fa608c80c097cf164c4264bcb8c5a1e6c12e4b958a6614e402c805b0b152dae10c867a8017002c5ca4b1f80162daa4adc00b12b52646005899092bf002c4af4b1580162c52586c00b16192c1e0058b068f9f002c3e7407d801601f203dc00b00f500de005803680ff002c03f4039801600e23ddc00b0f7500ee005803a8ed3002c3b44a9380162a4a54cc00b153115ee005857a951f002c54749ad801626b22c0c00b0b0126be00589ae85a3002c16844878016121a1d2c00b0749243e005890e80cf002c0334a85875e0cca3c9c32f08311dee2b489148ecf093c129828f031100ae1568614804b002c01c803704b9003e0b1822f047d0036319862a8017003c006800b004a2f2c012800f001a002c222842f0ece1cf41438b1e804b) (q (ReplayFast.packedGroup 6 0x97257ec5ad0c612b9e28d85129527147c2894a7186961092535c3d90b6918a62d3862894cf04dc4e84a5d8352144a52dc1f70539295e140825494ab0c7419e8986949b288c4264a4b9736183a523c061092929160068011163d28e625d84d2946f213c5f3884a86d30d9c1b483b294670e8c1c64a3183b20a721e0c39f08d6118c08883a909290e7e1e0839f045528b64d9846b08c604441d684949453067412a414582860514089804101d5289e08c82d894370a141528155035527fe1ba8377074e0cda4fcc88d10b2224c41782ad0ad209844a049e38422015e0068056939b158c448499d801a12ac56b8013002200924c1caab13fd19b631d866c900714744014491801a0434033448d891a018c24849278ad22ab2405c63d17850d060198340900f09a45d348038aea2c423c2c78515f91fde31e8a288fdf12f4600416584c205923f5c64317191f9e2f58a928cc312f433047c3899a1f0a3f1c27d17511f7e17f8b7c8fb7131c57343c987921f7a26ec4dd14991f5e1ba83c306f119a6006801300220054379461d801a004c00880150e71081e4ce8076815b028c5f04091853e09740978a5b01b501e60e88ac080ef0034008801500261da203ac83b034222ca02cc287050620bc2f8883a80af004c583400d80ae1fdc02c87e7001a14c4103405b830e13ba006c7e300f201dc03a805b165600341328263100e260c3eb400d8fde201c048880b0c921f8c02b87f70122202c3f78807148e200c323807900ee01d402d8b2b00b21f9c52a87eb13061f5c056861d001a17fc3118285054e1f6c120821b0d7a19a23f7c0590fce015c49387f68cd31b443a8400d80ae1fdc02c87e7001a0574276832d0fd619a43f788068cd3260c33447ef80ae1fdc02c87e7001a0574276832d13c5024604885590fde1fac22287d7145a260e02c87e700ae1fdc3ffc28715791f8e51c87e31306202c048855913c61fbe02c87e700ae1fdc00689768fc71f8c02b87f700b21f9c2978803144e015c3fb80590fce147c297807700f2193450d45c1865a106204bc27504a9016e02c87e700ae1fdc02d8807012b09ec55e405b88a2273202cc05913f21134403864f012901663ff880300b2025c40585c10c3a272202cc5c100b2016c2c6864900ae1fdc3f784e10bf9025e2ae8090812b015c3fb8097012a29124dbc2910c051fbe4db84350fdd260e4c187e2944f202c51b80909433034c13c8258941b034c12e4a07802e03024fcc0570fee15642bc89f8936f18745a389b68ba7174c12b49f98122202a334c4450fad024604887eb088a10bc33449c785b22aec12a46698cd2281c40346698122278a049c63f0055024633488070122015c3fb8a550fce024c02b87f7134314cc3fd428d817a0a34128490184ee09323fdc2970c05024604888070cd3289c480458f8a3a180a048c0570fee29543f387db0122024e22787d68123015c3fb8091100614b454a409180f201dc03a8a191656015c3fb8a550fce18741ee809116de1f8a048c63b055a0984536872b0e521afc4a588dd0056178433480930829015e03b807500f202443eb82070b1e271c324865110161f8c02b8a1916561fec3ac8a310ff61d6c3968207138e1924405864f100602443eb82970c0614f429489f90fcd1fee03c807700ea02443eb820700ae286459589c70ca21f8c324880b0c66163c00689a10055015e10380910fae1fac02b82910c061fec3ed853d08821f9a3fdc207138e192440587eb08f218cc3fd87090eb629c23fdc20700ae271c324880b0c66193c40180910fae0a443f584790ca21f8c2c787fb0e52252c3078a6b0bbe301a3fdc207138e19443f1864f1006086c324880b0c6602443eb82910c06163c4f08a010fce149c50687fa80af081c4e3864910161fac23c86330ca21f8c2c780910fae01dc03a80791656015c01582970eb228c65c587da938f081c048898f0fad163e30e85590b1e295c4e3458f840e1924327858f1015289e1f98a32831305440c449cd8fae110c21b861d0fd61fbc05e8a80934319a42f6493b87f624ea17bc2ad02d22e2c3ac8be311ba1c242eb87490bf108b60cc8254840f201c0068443086e292c3f540918122081c405845114ce201a048c2071016295c04887090eb60bdc116860e85ef28c4103c61d1342188c16289a101221144403870b0c3a187c31182f7054e1b0c03b807500f22cac1038169139a1f6a103c00d048202b42f687eb07e6081a4e6cb95134326843248a2693430244384875b1016114440386330c9e200c00685ed14ba19a603b807500f211e42388c110fd5024630e89cd10161ffc2b189a10cd21fec25d8097012201e422787e71832134c18b8c0f06e108b603b807500f211e423887eb045a0fd44804c1f850a180260ec28f0c01273630e8451100e192430f89cd0ab219a43fd807700ea01e45958a1d0fb62e561428b950bfd273630e864913990bde324825f0bfe0bdc3f1826d172a1f6a4bdc64d12f5260e30e864d13051a86350819498370b1431246698cd2268622287ea8cd3113c3f3861d1342069c006866918330fdc60bc323082119b618e8479131512fe25f814709a9167e336859e9343289c0068999100601dc03a807905ee268429387e30fb6144c323821b0b221ffc2ad85b70e5629a412a827b14822caa4ccc5a11331) (ReplayFast.packedGroup 6 0x112e0ce825c80b317c42f78059111e3064225881c985706745834059834209742f88c6718d606842958c2b00b216b462a80cf18dd01660d08c670a5630ac2f88c6b035a145c2898349099a1cf46368c55187e0164637c44b102d31b606a825c985716ac6154c6b8a5606841a789ef18b531a6319864112ae224a633c5f10e5e111c4354c65879e18c262fc0cf04b51cbe62f81a105661cbc2d684cd0a3209742118afc98c70d5401d4c6181b230f262fc1a118b70acc12e8b07187a312462d803698bb112c2238812919313144644c5b86aa146262cc7d305e9315e06b83ff0859310e34d867c979f12ac06c8081153e143c618842d07fe01ea501cbcf188603642558a030bde17dc3cb842708560d3c4b5472f834e133400985ab0e5d315600a801100261cf2629c64510b12f3e5e7825d140617bc6298c510bee06a402b84a90ee1314e5e7825704ee09744a38c5303522dc402b4c538bee314c31686310cba169c4f14c538c6208440d5815513cd2f3e50185ef179e3146228881c989f18c42d485a7163d31364f18630988f09dc5144bcf9886035c61e8c4718922f3a625caab0c25312626684cb006d311e62180d703522dcc58f4c4588d229dc20c4c4394061dda620c17d04a130fe0d48254987b16ac2d68a4498632b5c1fe842c940717bc2f8827904aa095c57a80cf0196223c0d481a700ae16ac31884a518620b041618101140530c614e829f020201840ed4bdf82220a7a575ca870c56169c52242cd859a0b2c033496b888610dc085888092730a1c142804291bf14f414286028f9709540cc80388aff26b42bf87ca8f9f14dc54a47cb8c42187c244800a8e8305dc276457f8afe002a346c51315d61452271c17905aa094a1aec5ef09821d0216bc4e305aa0b5c3e5410b86ba042a271c8df12b6102a1aec3f306ba1904449435d87e618cc31b8c35112d042e27183f30216223434687430d2a0fe41fb873d07ea222c1f387cf06ba23a4033829d053e0764078811101ee224461880130c16225c2d38631092e11c422c48df817e094a1aec2a707e6042c44684e30f9e1a343a487130e86252c1fc83f707ea222c2f5835d0592225c304893886bb1cf42bd806702f607b44488b0502b60a94447818f11be17bc260835c8f9f0fcc1fc83f70e7a0fd42f5806300ca1f3c0a7815104ba2f7c15244e387ea0fcc346874309c6225c4458893129625aa15ec2bd0576019a4b5c89108e22822271c3f31126042c446868d0e9a19cc3a4872d07f20fdc39e83f50bd625ac5d68859187a053c0bb817b105e2a6410d84e30c4a0a9c1648751102e0a9412e80cf0201138e2ac84e30b6e22442c885930a26223a61ec96b0816256c164829c881717ac277832f081630ee3128c3985920b1c03349d98c46187c164895a92d70fcc1fc83f70e7a17ac0a881d702aa224454c87cb0592189431185590c9a21644b585910b26223c28985210a3e20bc4ec886a92d70fcc2f585b50b6e0f7410d886b105e14d44b54c3386fa19ea3e5c5eb00ce256c3e5410b87e630cc44b810b186f192c61acc31135a0b1c54c410b87e6224c0858c2d8ab62242085c3f3112630b46198897175a216434687490e5a25a41fa888b0f6a1de41fc829d054a0a9c16482c701e2019c46f8101153218c408f85910b6a16dc1ee8219042a21ac4e88329027211cc08580a9083530ce616868d0e86252c1f9889115821cfa616c68d0e86252c1f983f51116224461688970ac62ae2616c3f307ea222c1fc83f70e7a224430581d703a21a343a18719153230c44498c2d121130c63258bf2985b0fcc1fc83f70e7a1a340aa87430e0a1644616882f04aa18c412e82830f3530b61f983f907ee1cf4448815503b216442f586310c56192c44985931482223c4228c2f12c204c403b49f7897a1cfc2b189f68d1b1a342fb83f307f20fdc39e83f50bf217bc4478a9f034e30b46178a45019e1dc2617c5eb0b5618c41e78518985b07645fd8afc8d1b097c1f983f907ee1cf4346884504d208b4417468d84be0fcc1fc83f70e7a095412f814f03321a34417826f10b1238e4718066827b18ac316820f07a60042006c00d02792fde0068bf68e4b00343924bf3801a2fca5fec00d17f9002e006800a963f003458f495b801a256a4c8c00d1321257e006895e962b003458a4b0d801a2c323e7c00d0f9d004e0068012802300340084015801a005256bc00d15ad2a660068a988af700342bd4a75801a29d24d6c00d135916060068580935f00344d742d1801a0b42243c00d090d0d0e0068342874b00341d2490f801a243a021c00d00850116006804480cf00340334c2b869a145a614c00d00ae004400a80130076145a50ac2831429309e006848308fe019a612c11517d9308e321826511951d063a088ca93eb12f44fa47578bba1d5a610c2a5021e040260cc28315e9304626684cb0e69303e006800b0c4207e41294b25801a00545924a7b801a12942538a7a980f003460384ab09520042603c00d095612a40098ad70e6930060068a990b192e3e0068183171e13b41d7872497ff00345ff4be783f607e41254be388f229ba5f0c65d178718ac4f1825c974f2aa42da4b9b8cba18b25cac6370c7622f25c6c6350c72218a5bec29d041e18c2595c47f08d12c46006832d163a13a42768783076207e40334b0781ae)))) (q (q (ReplayFast.packedGroup 6 0x20ca3b4c0770f861da247ac8f50bf1338604f803682e705cc0e44cdf963e067412a825d0506326228cc5ad033e146266ec63119b2118a66dc17f049933661e68a7699af10a404f87ba99ab097412a82790149334e12b8255006e068c5224cd1902e10ec4094b1f80222c7c02b825c999f208c2228886999b2d2419983ad08c5174611285d0999712942538cb4999311ac0888494998f28d449484a11489331666288c10c8a219a662c6370c7e219263fc4a318fd330e303855d0b26202a660c86b1122223c6048892997f094c1268cbd84f2030a65dc11b023a094a642cc85109d32e645e864710c932de442864710ad2e3665b8b8d117a18f44324cb790ce230432188be996b29ec659c0151963004c0088774995f10dc44b4cad991232b232bc65715c132b6382894b0c1e2702655cbff04a532a64788ca108c5302e2018c0a860b0e841828330993b109c64e8c7e994f10042018ca58e7610bc39e4ca3909e212c420884d1812210a650ca77060a01fa64fc65b1255327606b83510075326e1b2835986060d6264cc0a301b5325e31d863f10c53256200840300fd324e45f864710cd270645688bb138222fa648c7870c21323e1b283030669323642e82ad1091322e10d885c99131e1c64488ac82b707640ad4c899176156c45f4c87918a21dc21a8894938722b445f89c311751c363868a8c990b212c422884d11b22102062c0eb01da044c0624c83898213e263dc05918f62252640c8830982220263fc3fb084931f613a824c98f701642f988b298f311e443f4c7789ae1e9c4268169106d0a261448bec87ab12942d383d494f329e445384c1114931d6446889313862242639cc73085e10e440a4c7390f631b62228816972b2e5445f8641118131a646e860f08f2215a1eac46307ea0cdc19a83a706ca0f52628c3a7066131160858b1c97f7097c12c4be582320a8a5a2c12f054906de0b48261036d24fe02c8a05127e17e2589c52f12ed2c1e2f584c50852109c1e785028b3b064c2ce84f887970fd41e58a7708d1299e24083f5162a187c4ad810f02320f2c6224a03875a0b324e6c10b18091fe6212842706ae034452246cb8d960b6a3bbc0bd0f311d5e53382e68def131429085128be328d449484ab095229122edc5251625152e325857e80b317c42a587570bb616845de88590dee0164446851b0bee2314461810b162101662f88a030eae21142ed854b0b422ef442c8059105e31a4315864b112e09a44e682f68def17c45018757108a0164417854b098a223444885db0b4231a4134877705ee1bda3bbc5630def2f9444b45db960e18c43ab85f11126176c37b8c2d11191bde2a584c5160e1bdc28f8513034e1fe237bc7571189176e24b85f10eae1bdc2ed88968def31443ac85f10eae152c634877717f5176e2f88a030eae211402c882f0a9617dc46188c502162cbc446816904d217742ec84d50e161b0c11d82a7047e02a462886f70bb6175c5a28415111611b451fca3f08b131462f880590eae20bc2a58a03108a17dc2ec8a69118a230c0858b2f111a05a426a4bfb8bae184455c82a711162b2c2528c548eef183458387570a9617dc315865d0eee09fc61f4b078eae17c42a585ad0b56315458389a70eed2cbe262851f16212c1e2f887570a9616b42d58c55112622442c88059105e31a450188450bee2164462896b111a1fe40d38a9f04aa033c14c496b9482156c5c447f98a96131428f87f8925b04c41528acb03db07b40ed47f98eae016450185f715ee0cb446147578a961cbe28786c1895217bc313899d0d7706a412e8c5b08461f0a2f7c62b0a1e12a42d6899c8a1f17bc62b86310a1e2c1a2f7c63115fa318454f8c631862167e01c825c8a97152c2f785f10b3e223a334c6530c59167e228896b165d152e50185ef109617c444785db0bae125c25584a9094619a444d854b116a18dc2388451103a034c1c2885f14a61d4c345845901e231c4152454b8bde17c444784a90956152c326862b13c6167c62842d3925a188c169895a8b3f034c13f825a8a9701642f788350be2223c25484ab0cd2128c44d8a03109609a42ec885f08a220740698c730a9611b423788810216247c397841106b60c5c1968757114a1b040b4870909ad152e2f78a03109617c444784a9095619a442f8451103a034c6398059106a30ac458821b0c8a07f4251889b092e09a43fc87c10bb6175c5fd84431102247c1ad8c6d0da21ca417082e90eae048425a86bb0fd629b434584570a960eec2cf4c73854e0a74638c20d04b91d5e2ee875698db128c44d84970bba176c2eb86bd0d2a116407889650eaf08f43ab80a9164e2292615c5a917c92fee2f7872f08862202397c5f10bde223c228881d01a6247c1a3844d10e10d9e184841080b317bc2f880590e5e223c440810b18da0d9c25584a9094619a461586f30bda05645fd436798da17c42f780590e5e2204085888f14062bec638887114e2109421380d901ae19a462686f30bda18c4637815304160d9c1b281ca98e317bc39785f1111e01644408afb08a62072636c72f0bde17c44478059110231b46284c6f882e1e0c0604c6d81a62bec1418ad797522b5a62fc28318bd1cbe2f8872f034231b463784cb0e7a17dc12e80cb0ee131be02c872f0be221ec08585ec98db016439785f110f6042c633c4cd0bd9) (q (ReplayFast.packedGroup 6 0x141c57e8045066e0eb44f6830507ca290c1fa846b01fa2cc219bc07b08ba18c466c85ab15fa011428f83050922268a182c401002a03f4235407b88ba0cdc343807b060a01141d68b5f08cd0cde02283ad00f60c1419b840108ba28b21b2c865055a2142182c4e509b601ec22e8045075a0d942988b410c5a0c14200864919910d960228365090e26342308b9289070f74434436580f6120c1b28466890701ec22e8045075a0c14198840119910db664184ff067a21ca03dc07b08ba01141d6849116be290c31686510bf6309c207848307ea1f1c1b68b9301fa050c0778c9904ad01ee0228481184e11741d68ac316be28c429f8323172603fc03d81d7053a0af45cd4b3199662c92561c32d064e33446434a3188ba2f324fdc4c109f927262268872938f00ec01b842a8673147429383389367191c430493b857a0a82405c82d110621fc42b896b10851f1e51785ec88bb01143e3848708ba117c25284a71016005247fc64110c5202e16388fe8f8f01141d687c7092a047422f829e8f8f1be402247c397161d6222ec045075a117437c898d066d1be622f8b93184d0f560eb82a4877f0a2c126436b911211144124197889a21a2060c84302d220b2022c045080227ea022c0450c6618b40cb80450c66187c1df83171602302c59884a50946030400986cf1256324a060c7230e6e1cf431d836b003901161df804501820f544788463195226344d984150bda2fa40ab80e287ab065c4e480c1077e2c0423480f918160a9c0cb804507aa26342f681570df20cdc03282d90f47194449546f9882a038c5f446cf8c9e2a1a1eacb0118160c5c39186f900fe1cdc30384a30e7a0dac00e83d51922157446787a28183065c1df80450c4a030465488e90741030618b8b01181611a459880f9094a128c06085459462004a060c7230df21cdc39e860706d600742ae83d50dd61e8c25e898b0e1211e43ad873b11ba1ce45b780c108290f56391801d0aba181c03e851d0a661bcc2d786cf0b2618ac4058ba086d714b429b85230c9e1bac38086f30c56158c19e85f30b22261a19acadb0bf1065e3e187c7077e33a407e893b066a14ec5a483d5002616a40ec81970446084a19ac93b077e33a407e87c30f8e0cd4022854506ca0dac63f89c7094a2b0c6158012958733a407c8ccb0b52076414e85d105b2087c0d182128ba316a432985d0938f0efc66e493b877e1f1c19a85410a7e0d9463f8ce901fa33742528cde8f870efc6548b01181601f42518cca8743118c23283a101f2019a3b4c0fd05490cd61df87c7066a149466685251692302c1ea85a10946326c66587c300f90cd63e383bf066a0f2c07e80ff062e337425184a5193624ec26680130b5a1da219ac7c7077e011418b8337066a26cc64780650a56302c5988463031a271a55ac4cd02b6069400949c7894a24ec266815b0a121da249dc735007200dc375801d0e4601645fd864111ed1f1e4c683bf877e0fd449d83350a7a14dc19b806500c62ad402289c9031a0fd420183fb0bd61f1c652493b877e27242f583bf07ea13945a0806500c62ad4022893b0a5a13942f587c78f8e17ec32889c68f8f18b431584a50f8e16ba55ac51d0a4e0cd249dc40300492346303885f11621bd61568ac2877f0fd41fd88c2865722dc43088d1106d01161958045075a103c6138bff156a32aa022c32b07ea011420a8c05016e0efc2938c670e02113c37a43bf86560fd420a8045131a24ec5a48ccd07ea105405b84a5077d24ee05f898d06522ffc033829d0bda075c26747e785720a220e4c85d0ac62182022c32b07ea105405f80b7008a283c0e48b49166217b42668c4918221f9c03e807f196507261948bff00ce0a7414f81d703aa03f439a807f198e32ca022c32b07ea105405b8c0518f20cac1fa8c05082a02fc05b849119420e8419480450a8a2cc449d83d5039132865ff8067053a075c63cc73508a21bd249dc3f5131a14fc1b2832900f62ffc4748066839305d400981d9032e088c14e8245039112461fa898c86570cac1d683e517fe139414f8253049a32ec07f8cbc865712446058c1b062e0cac19b8335191e018c49d85370a7a149c63c8c7f194931e665382a7057229e46448c9318f2134c38487050eb61ca4650883d116a22fc45d8867195b164c5004ca7853a054467a4ca18e7e185423c888298f3324c53c8c89114a22b4454883310ba229c63c86070b26086c6568cf896eb1e9c467873e92770cac647846798fe230a03dc735006e01f403f807b127632c2195c32b0a3a14c46688aee877f257413d846719a50cae27284db0922302c60d832b160a147c1988063077e2dd20adc15b00252dd62f68cf30cba18ac3168bef194e16ac2538012877f0ae45ba83be86571244605832b19a2230a195c4e506562ffc14f80f9197d12461d089b317fe139414e829f195603fc24881d7194133f6670825699f709ec12885ed02a61d9267cc7290b6d324e64b8c9295df2bbc67bc86b088221ea671cce3112d33d6129824d0522030a679cc7f0a0e26e2668cc7f13720f441ad40e384aa038c12e4b6599a22d9421f886a84b7015c522825a99e30f3c1ad4cef8aba16da676c0a3006d119e099812f08cd33ae4f1825a99d3119423484a514ed339e40a882d15e6215a672c1a304b9338e23c887a9887310c0b64c8b9916) (ReplayFast.packedGroup 6 0x19243108623153a121c24281ef144a33d2124c249054531b63278d06940b018c030858c93471c9c42a44838906268c43d885914aa225c636852d0c9e2b7c5024c6d8c7e33043ff8c6c99cf2bbc3ff8c7299bb1ffc40e4c698b2622ea5c4cb9303b52cde1568af2962b0a145694a058b62111450244c38be60cfc2614401850a0954200818f166d281641086cf0c9e28c448c8bea934710bc44089a31a2e120c4d18a0510852a8e156864705d21b4436a894b0e5a00ac25785ba880317b41428400940b2954551885711120ab4323843510d228144168a010e6619cc3ff8ce6954722242ae8882940b10d4502886894ab192458a8cdd187128166848c7293472214367864f1462346448cc4a70c5923665c48a1c89072a8c69086491346156453c8483114e2294446885d1152164c2f986470e4e21bc65b883314021cac3888d2509f11c9e2c983dd0e4e2362241cc69154619244d185591a42120c67b885f10b2218c43085f30b2629544148a410e0624645028d25831e263c5e58d0394262cd252ac85f10c621842c98a55196e215267bc48314f2192467b888f112622443238d1d073a21ac5158d0299ef10bc2414cb78c9228aa405c2150b6d120e3248881110a32dc441859319ee202c39585b51456120a4d1c61f1346188267bc71110f6220c46c859310d228ac4054aa3954631a6422842f10852a8e5518897085e2222551cd21154631a4217888c98d334845518c69085e223a634cc931a4a15a467b875918d2181c23c802b10c133de2b48a69143a11142178cf7105e205c693c53d0ff5349621788929547220442b887f110a2a8c2b4887b0be61d1c3ac8711171620b41428255031e23b44414a1b84ae286c12e4d238a6e180a690c6cf0c9e28c44fe84a7163d29ee3298669150e29ea68fc6cf148a015c48d4ba985062ea268cc011002a346268ec5931a1d346e008801500261c0268cc0130e75345e2c98882945714f451543ab875608aa626c63f10ad300e2b6816b12291bd606c8c4c85ef098417b463d8c7a1bd2161c2c31805079e32381e68e1b13cc3864be7806a2f9a5c8c05917210db62f9836c866b016419a46f58c0e1bd264ecc95193923d602c88f48d7716b435d49f380b227ca496c0811259303e0328c0e933b12a44ce4345992a0d122cec4c10b3927de30389f6981318ec60448f780b223da403c059100d1d1602c87449a2b09e457a47cb87e61f2a1a8c5eb06a127c626689f098b30fcc5384a93898a2a4a4e6c41d139930061d88c0096570fd45954b6b80b22daa586c1a9161917d602c85f48bf301642fc4bf78992316247fc48119310ee632288fe872b0e541dc499f84ea267a5b2c5f716c91b161ca86c4814b108405244b183f62fda0f3c1e103ce26fc25885be9a27022c04682e897d3109c5f484249a23218442a8d0f8ab627925fec17d17f9343635687329a170a4455e4d09852e2af2683c27b0bfd030e050810d018534161d883a90ba9340e446884510b220bc4b588909a03212467fc55b109912162428487001632160fc86208e1b213c4208c850e1a213252ac5f314a933e64498885086221d2679c28b14c92f9e01d807f17cd2e9e5d3860e8dd700443754ce9829e00e2606c7051296303266ec583090a187a66dc637112d331e5d78cc68ddf033c12e469f8dde1a7c0b64927842a16644934cc9807e0f6c2df4c598b0a05ec2774bb98276207a0c1c18317710e76447859311250e661cc839c97c7212425d884a862b0f441e6831500fd2ebe04180810b5d1eae26087aa94df16bc31844db8806136a1d1c3a308d51f9e15c87e718b10426382894b0e3204223d3c87b17c6225a0f2c1e5179a12942538aeb17851bae00980150dd5079666484a319b6230a084c60714de1e9c39f856313ea008c1cc82a70212079414e867903a21ba42a78baf0aa9336e2e4804519a70fd437c841099931714318453f80c214fa663c4a70c5d32fe0668036997b1c4c3968599140a08042db4cb388a2203a5f3c22b06e1280e5f38c2680f70fd460280bd118e01ec61349b19362309a3e5c777180a280c14444018802100c3e54ca782260454127407b97ce01ea652c0f9053d32860ea829c94eb12044d6861f0b0229d408783cb1761304e609874299330fd420849b18582336a0ddc0fd172626c200fc01f0375323e22887d498f3002c3124c5d88861fa21cec39d09a5315e019803109f906260f5818898570c7c2b984d287730ee43624c1186020e0a5fdc16913e913fe38c894b14de13fc4834be981ae0d1c01d4ba198ba2054229886896bf02dc5d84b4190e2276c4584af1916e2bc42da40cb819600da598c8c3118e1dc2261c4c309ed231e1fa88c68a7f0fd405f853e9363309c4d84b2580c22e4c16080ff197d2b0e2518c8694b70e346054a4781f20b62518c4a50c51268e1638486931b0a9410987c781fa004a29fcc2708310e26200846508c603e41c4806689ff11b41bd846289b703fc4788b93053e11ac613811d07461252248c3f5184e10421a2c34500fd119e0088b2488c3296c0c342b18562184a1a8cc5706a10e2e1c5801488bb019452341978886065a1a8c33708590ce61fd846b01fe075c0ea803b06a20c12150c1f705410cde26384c9006d011602283ad00f60cdc28e852706720fd43e3433780f611743188cd90b56))) (q (ReplayFast.packedGroup 6 0x2f12015c4010c9200ac43c8153886a225a015c15300550c4e130880c84b70f744d141538802192409e83f506a203fc26d829f094a1be40a983cb16bd00ae09e84010c66193c1cf864907ea32242c383130ed20a1c301845d0a860114208846d00561d643ad87110e5a096c31882550b22063c5788b4106da224c546886a862704f420086330c9e0e7c32483f500721174189828504b618c450f8baf01b6095a12dc4a5094e28a412d4313855a32241ce83130f021cfc46e881f106e1784131894086271d643ad8b8b0e5a20e44158835151a20da01cc3f504f617b45098b7702ae00e41898bc7033a00544d88462802b12942538014934722c45368834873b32341ce490d94d21dea46bc011002a00d2089c1430226045c20a476987ea301405e829114060a4446380450c050e7e43188610aba0e7a24ac3f5163a0cb4588847f031608ac1b7440188021294316439f90c60e7c4304401892a100226ec4dd00891256315898f09291c361938c6e892b02044f1820f12fa18b42518bca88bb1c34425439f90be268c42c413d88ba0e7c328813d12f9117622e84a5173d11765b7839f0ca22e7c14084a30c561e6c675439f8ca22462198c90d15ee061c032833086230e7c04184a701fa24645cf864908060a7c152831102aa2dda201c0fd14490e7e084839f0a46193c3678a310b4230a21cfc1090ed211741cf801901fe100c4be829f094a04f458f8649187e09ec24a445d899a2a7c0d38c3d04aa144c2fd862a873f1da4084839f08ba129458f8c3f0bf62fba1cfc76902120e7c2528b1f0b5a01f40d484cb0a251da60848651173e2fbc2528b1e8e7721e439cc44f10491bae1488760834b133400985ad034918762d6807d06921e2a22ec1090a4e1474201845d0bd61da4577445d8806042457e845d002a01dc68c861d0dd6346c00e85910c8e1c8c25e8d0e88bb04242d58c9500fe235c5288a2c8807042457e8017080603fc478801108d616ac1c38a5108b90f965548a6c873f042452a84b90bd6132c2628b6d003a1ce401d8039006a1cec03e807f0dd6191c28b85911a1e1c041cf83e506e60ea41154a5593fa0d4c57e801486a716ac1a98510948f196c4984495892a2b4452d4995898a17ac1a789950852180c0728042944b02044ff490b9216004a502c3cf07a614424ffcb89054927b652f88ac874703fc1d188f086232b44188849580c62b3a22ec45d092a076c08e8a2487470e8c4f649fd807200ec28a48d786a6235a12cc015002609623b4c4cb099a09620d2c513034a05543b48c28873f23c42318ca9007600d41cf837293cb0a14550466f8a2a278c28845d7991229e430a866f07390c561e688fd08d603fc2eb8314931b0a1451441f3931a0a7415281f3148d2526250829c91b313042a748d1916a22b445f886710a6236441e4789898e132403e47819096234445745d7898e132403f459f940a1282281c25d078302b415241ff83fe07a40f9829c87133284033436b91e207640ea838900f9054e2f68351098e03fc605838d1726054a1a8c8fd0bda131c19b859e83f313b40fc84e882a7018c16c410982120fec251815318fe0d2c1a3862d0c92193c1e083511372136c4f1825911fa28b41b5439d9912175c454436b8906237c12a80430bf60de20a9c10909462e7c4fe815286a32ebc47941538212128c3c08c9306a20fec31885ed073a164425c894902a60dac28183cd19121e24651846314ae2b444ff82ad053a07444fb45038a0631fa4a4c10909460a144a4822d1452036464e8a448f13279443f478189461a1a1a8c10907f623f452a84a30bda136c1a884c7007519ee3c487c50ffa19ea2eac7810f7a1fd433d45cb8762163212cc03b006e10b2111c223033a073a124c5d50b96082c0ff415387f617b4241827b0efe174c0a98259098e33ec0c480c304912ee62b1884c964b2c94434844510252c96220844f10292ace1bb8375074e08aa556c8551812218254ec285156528ce2358a3308c9297e45d885310ce22fc4b5883c94af215c688886293ff22bc42688b711b220da4cac375061227fa3d3cd01109d1d560fb818c8d3f0fec21283c908c512860fd82d8890b034c4ca4483850e2bd212cc037007209621cec3fb1632034c52f84a10a0610a2084c109073a196c3678a310803246458f439d82121944663862d0c5612944f18a56821311542418235021221ec44788590eaa224c2008647111a12ec448848519120e7467188970f4e181c5d387590eb6262c1ed83d914d21cb438e83190ef628043fb87ab12120e0c0a4869e8eab1b3c3278a3112323152200c1090906295444b887b10b218fc6608d0b18e5042624181090c9e28c448c8d1e8213339c53c848308aa12146498c89080210bc44087e910ae21fc4428883111220b42c98a0102121ca2195c86117720caa2ebc8a510ba20cc45688a70436181c2c98aac8803120c1478401045a175a200c483051e339c2428c93110221fc4428883111217cc2c98c0d0e1e10022ebc48319ce121453c87550bae17cc45288b1116a19b44a188708eab120c673848519261d524f2ca9d11511d56623875503b607ac5924755851e09540c7895d090a322453c82a5168a337c05684a5192a18c42f685911a4e33e454e89e510e221cc43c86070ea92a7645288ad10de30244534485858a) (q (ReplayFast.packedGroup 6 0xa72185c8c702f50bbe00e802b146a2cc201ac077003a00d41968c9909020af624a801d065a0fd431885ed062a16bc26d87888417181c25e8a0913161d6c38e820b120d075e01588c1117a0fd457e86310b2216ac23380fd08ca11ac236837b14122414483404581fa2e4a01ac3b90902161c6138077003a00ac1fa82bd0646011401a85ed0c5a133c0ab865d03ae140a01ac01d07ea2bf43188cd90b5611ac3e38034857b0d441dc8077003a00ac1fa8417057a0bbc31885af07a20f1c1d042ef80ee18c410880e2857b0074240847f184e00ac1fa86310b5608ac1a980fd123211ac519865d06161e3c49d82bd027e039c0f482ee877301dc1fa846308ca18c466c83b9165a104a1dcc3f500ee119407e863108c60f344f18cd907710f26303854d120a32421a9cafd0686004c46b837080ef1be403b433592b6306a03bc077003a0fd458e40f986a6154a03bc02b00ee22e445588bd097a334c18b80f908da12044608607131503e66698b01003a0ca41918317005601dc45c83cb1156129c2528c0b01f21cd40338545054e30e40fb88c1156a2dd203bc4a7094a128c03b80151961082e3ef89110d8901de00e8077094e12941fa85ad066a082c191832916020f2437c846887932a9c1c6c07d17fe1512105c6f9066a128c015801d00ee189c14d84a70a7e231c10584a516be1e6c3f38be0866b1be403b820f12fa01dc2d68a79003a189c14d84a7094a128c64c831706460ca41e5807d0a8a0a9c15e838d0e86337c19a438d99121c144a584d313860e3445388a90c7a21721dcc0e308250a6e240861f0c460a6c0fd858a80ef1be403b43a186de0dc40208540871312e42f643578a82010c1b94077894e129458f807706ae0af4652838886af0d5c00e438d909a213c562885286af0ca4032849080ef00ac03b82bb8cba18aa03bc077003a189461c82c70652124203bc587094e129400e807705360e3461c8c0b0a8a01f214dc32911fd01de19188fe803b0ee453983b900ee00ac1fa801d10ee22e4459829b1182181c15d8a7b117a0f742c9855d151a1ca438c87ab06f6118c2368ba6867306142be84f085770aec14d83b907420ce403b83f508c6119447883c901fa313c21642bb803a00ac03b829b06ae0ee415d83398716309a15dc01d005601dc14d835707720fd423280fd00ba119c2d3863085370ee403b802b09021a7c643417b87ea1204231846501f20a6c31889e719b22cb45d9401d82f6007422f8c27077201dc1fa82bb084a0f2419c829c874300ac5cd417b803a309c0bd83b9071718c45c983878b52169c07e8b1e82f700ac00e84810a010076015801d03ca0fd41dc846508c603e464c83f5169232a41d0857b099205ec275401d89ba01dc1fa83b908c60f24232801d085a04bc28c8a44803b01dc1c384dd07ea0ee4231846511e203f41c5801d002614661e68630874b256c033862503ee13aa1c3c3b909ba0fd4232846301f203f414d829d18720e1c62a843b1a350a6e14d83a50c4913761dc80850102137422f89b90c5a278c1078503952e0a7226ec4dd0772017226ec02b09ba140632e83b90c59137604283f50772118c53b88fe88bf00ac643401d8e46007439e87010de61cdc2ae872686af22e445e88c10aba0d5a1dcc02b15850e761dc8cb886b3129c25280150026133a1abc877112a22e445e8727116501de1ab807686a7177c2a84305917e22ec3f788ac8377192c53a407780ee06ea0d2c0b7054501de37c84a7094a069418285a107ea0d4c03b84dd08210d4e1fa8a870b920114208430583760fd450784a5034a00ac2a483051936011426e8a850a320052182c4a7094a2c7c01583f517de1044613847f0902117c0ea893b0cb906961fa8501141e2d2418284a5094e069448583590b4219bc614878b145e01f407f8b2a860b2bf46668b4906a60c120d2c501005612942538b01034a0d6433784cb098a0e74605807d1995140666981ba86a7132c1a941bb95fa18c42d581bb163d12561fa8a0e88bb22e445585631181100615688f4873f22f445488b7109e20e425e8806807305a4428402b807200ac29387cf07ea319c1cf8b71006b0fd41d18401064600d401d8ab288030fd4208847f17ce08ac1a4836e873f0fd40158c670072149c2fe84a5094e189c614861d01fe1be41e58410807300e401583578946290c1aa835707ea319c1d187ba873b11fc2408a2f0b0e0114337436d833e145a171c13905c50a8e65582c103d60a8a01cc3f50056319c01c828704f60db4262851d166a1c344fe436d80720db45a483f50056319c2f684cb145e333423f84a5094e302c03e8b1e86db09ec143835187ea23fc2088c6f0df2136a01cc3f500560d44015858f00710d462f684cd04ae30fc09ec0ad13fd00e601583f5131e2d3c30186490b0e0114208802b07ea17b437c85010c6100ae09e83f5080218cc324864f0056128c58c891301ae036401c8a7117d2237c37a8a4511fa26e45bb820f14f232242c88b3918de0a74468846d062e0a9c1ce86150eb229a463b40398056128c52183f50bda0c3c668402b8802193c0158039157a14c419689390fae125201cc02b07ea0d441438039064617b4267815902ae140a1a8c4010c9e19242c3802b11be0fd4301804508221be41a840399a060fd401c8c6e86a318c42f6825502ae) (ReplayFast.packedGroup 6 0xde06a80368493195430f8621187219542ff80651a0a12241d482eb094609221fac3f50c3d0e36293834f11b60f4c1c6454995c60d3c3138c6108551516328862a8a7f20dc2b18832863b0c7440a4519859e31f2281cc7103b514060088adc89ff063c5bb44f78992061a05cc0b904f2093a1c4c3890c4902ce059802489c70d8c62844df880a23f226ec29f0186093a26dc62d0c562ebc26bc3d30535130e1e78133163d0e6e26f84188633006c00b8ce90a1213aa160c26102d212ec38286bd143a135c5ee823f07360c642f085e70bba0b02259c4ab141d12be3ac84ad92d217e2255c3ff07fa0092253c9711745129661c865512a106be601856d035d128e1888353091912562028c66816b02d40124491898a23bc27583af0e4905066538140890f0fe41fb80250bd601fe196807e88ff0c8c1b7438d88520e34212443d96ca2254411843d10ed11f61f98a0e83e707cc667446b898a147c234ca050cdd0a5614a860488cf16942d18b1e88cb004444544638ca224c222fca8b177e2cda209c89308722082009c4a909560d3c0098b1e8807004442d414580822be40698a15025a05121fdc3dd0c7611c45d343f5875a26421e6cd1711090ec654c840d09c5046e324811a863b0c74409421784f6093a08dc217058a188431183b1079a005c08d8067053e0284607411b80c2046c3b34217858a188431183b1079a0a740f78a9900ce085c08d81510ecd0fa61a78527146a0f8656a8ab2879b0b14310862317be256a186c68d061a1452179c64905160b3c4bd82f30c922622179c2f30c5a045c3e943cb8c7615a455c43c990de156c43943b98c162d521d1c95b0b0a0b2451e4057948a015c4ac43a18af227a21c6c423026619ba1c5c29115e90e261d682531976103c247438786fe166c2a6437b929e17e21b9c0110fe10db61f980ef0ed21ddc60283ad09250cc657483550aea131428e8803029e06fc198436b80c2124a1abc89708e2222a111c357044621ea1acc8991146158c44e435784462aba0a1c52318d904a65c98a27053d045608a812902850d4e3248c1e86a330e414f434587e62d9c489409f87e6105c637809f0032244c67884288673190c2fc433581a6031218ac32d163a106c2f580a909da0c2e0ae824085df05a42b48b8483c30ea42f58b1c835f24542db84bf03c206bc62142df9556228c237888885831af434b8b79048208c432f82ab0cf10ad645b82b5057b19244c742b5856a17cc45886eb05650ad645f847109a2322430584bd046a0fb424c878d0f920ad441c898f0c662ae452587590ea629a434584d509a6115c22c816105fe027411942b59a4e0ace21a8874854704cc14dc011095909662548424848b22f445988ed1171088e1f583e91115087e4d0804701df02fc1488c2501dd077635981d2803b1abc0ee401180220c4400e4217997633d2105cbcf056500ee2be85ce8057131428d8510803b007401d802b07f618c41e8842483e71144221881481fb0344213403b80560fec01d801d0746096407e8403003628ca0f5c059190622ea083c1070ead07960f581da83c708642b085b68377068437b407d8ac2085c2db403b80220c4401d801d0376225400888870102021431889e304ba034c222882280bb1314573403b803a017401d8081010a007400888c3137218b44f1820f0a06197201dc4430022007403e8afd007619d402c81bb10f622044418c811086215c44283fb1846164c3a4871309ee0cec21241d7921e060403341bb883a00aa03ec2c5062a3284243403b8b5223e200fc21b003d00760088311003900d65c389d680570044461401d8022128c46140138a560db2008c013184e00441c58034802b07c42e7401387ea00442328035070e18c4008c02b006a079400984a5094e00446698b01181600d4613821f003a0cb42d48d030352145c109836303de173a009c4a7094a128c0158cb5003a004c194832300fa129c252838c802701f425384a5006a0074015853f0376005402b80130076235c0eb81e506e60f84033833907ea0d642f641d78b42149428b41bb8df201f45d888c709461e6c12b825d048a068e106829c80fb129c25284a3005632d401a85a9177a334c00e832300fa00d42d484a5037607640d181f2834b0a0c020822282f71f745ab87d8824f15a442740ff9152206c4198c8b0ea2217203fc5350e8100d600e802b006a18cc5ca8a67053501de28f84c503f101165d78630806b01dc00e8035008a0cb429f807f057903260be8bf880ff120419a4045806a01dc01583f50712011445c88bd1156032418b807f118205ec303846d131503260158045117222ac45e855b100a1f343c883f5006a0e2411a8077003a0d7c2038455061623040eb86071166164c27f870f0e5216dc2da8b0307b2082c236847d095e12cc2318465168e0dec078889518f61eac1e484c311da1c6c38f81e3040229a433e89d1056a12fc33380c905be049a022c03500ee00740228323065205ec613840f054632ac07f8179138e1dd20bdc01d06520c8c1fa835108c501fe1fa8481180a05ea022c03506a6309c23f807f008a03fc0d2407f858223a2022c03506a6309c1608ca1008a00ac03b82ef003a231c1b5834500fe0c3c31883c706ae05fe0bf890086d711445f54353805600d45a38b3086a32f44318431586d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2fb204fc9cb0c2500de21a814106be00dc233809f066a066c57c89811199066e22786f8813f10d40a0848308ce10d40a0835f006e1be404f819a88cf1e1c17ac64f12d904d6306813508ce1172124c44904920a8c0988a1a826b04d422682f0844b02c407541358f0e19a4306801106b211c42cd87870ca614942ac84970ac60f5c21b8141133a08942d485cd0a7600341bd85f9054e1d2c09a82f48ac71e1c2ac85d1133a10dc0a045258c1a119c31b845c88cf327c3c344498d9e168c53e8b1e8337112417c40378f0e29fc306819b028200dc21d845c8337119c3608630806f0bc4292803703360504337860d086e1172292c2f10336050430686f90a4a10fc22e45258f9e1e1a233c5a10f0d00de0cd87870a4a00dc1a6834908ce1be421c814088cf033c48580ca806f1e1c29289ef08ce00dc2d0878a88cf1e1c29289ef08ce145c3c581a919da27fa0cdc7870a4a0d3c4f7856301b2066a2b1c7870a4a0d3c4f784ab085114fe01b825c88d30a6c57e437b8c1a003431b837a8337119c1aa80d6819b066c214842501a20334234419b8bd6066c25542c38ace158c2ea400d85860032165c329082d0506448856311190036165800d028214fc114826916de117217cc8830ac621fa178c8730ac621ba165c141001a322441e82c310a609a422e865b15c10b0e0a08c890ca6322412f800d0282251c4d382551a2a0b0c2d38bbc8587278c151862e828300346448141107a219c137826108ba214c32789888283097c29f814110ba09bc22e86010c9e32220a0c53f001a097c644856310c209bc130845d04522d3c691814110e503be05e80ef025505064578a7916ee34540c788910be60cf427e870f0e0a05040ae8bab03ee245c5f688828283224411d843111050036178853f0df209b40e482f10df214fc133822904e6117412f8c8905860194165800d02810b0e178853f0df2099c1618229977221220a0c65b059608a40a082f885e3209441e826d10ce3224139845d0cb6099c429825f0dee0b2c17846f7907a2094133885304da219c161c2b90dee14fc16186f9903e158c40d46f7907a2094161c27308ba2ddc5d589dc84eb0b0c13a825711c21bd637a812f002d1bd6676812f00311bce0bc82528dd7121c58846c5834e0952359cb0d04b91a7e0a7818689ef035c58343ab865a0eac115897709e2019427b41e186f20dd41e183ab045607844bb468d971e060c5fe856d898e009216bc7c311b90aa616b817d016d09f62b682a902d62e0a02bca87177a09f431685a704ae04cc02b4145850605122ebc8a510e222d433688808b1f02dc2f641af87ba22fa029c053035d10ae30685d6820f191c08340a38022028a022c1310089100631c8400882712f468e438789820e1a07dc0fb14490ffe3238bb687f312ac66b410187ee2c6a05bc3f70201009605b802481f703ec01240d781ae0092058c0b10049029e053802482030fe401240a18142009204cc0990049006600c8100802f005c08040db802e036a19bc3ff04ae1dfc19b85ec87ff0ffc12b434b869610aa1ffc4ab07fe004406c825502aa308455d407b80f6104a2b9c07b10410d16425885f15da024c55489a286172aa44f042bd8eb21aa450542b58c4a13c4153830a82cf12640b342b38b221512082c2870c0501ee082888500f6110443a40c581a60a1c023877f07160312082c105050e01ec2c782b311260fcc0698af9119a1e0c1e7835b14ca2b5c5cc80470ce10ace03d82b2847702f44e9410580f6163c08282b311250416069834480f72dbc46f807b109e0af43ff88a9050e20e4431858f1162325c08281678022227a082c16904c20ab440087c90f1a18242388a5304761d643a985e7045e08c453486bf17162e043458167048215cc082849915ea224a082c45908ae041417f88ea80f71ffc45482870b1e25fc68a889300f60ad444f466f850e095a03dc07b02110af615e88be8b1f163c1438adf17ae09522c7c011113e108c44986330ca2192443188bf0c1211c414382550b1e06844548839056a213c52987870f8519566328510871b149c587838d019b0334624423b92ea08ea2a4c54912dd108e14380d30846264c2554423850e2be4466877f18c6108c54f4629850e1d8230ec34f132a27bc255838c803b007436c45a5817a04aa26fc29717690e361c6896e86ab0d543c543a38022166c06a861d0b4a137c44e89e50745137e2cd86490c3a182c251889115c610d443943a39062046c42383a31132251442d86490c8e24744b543a38946192408d851d0c2a131426f8af717de0e8c1fa40358436156c01a8a408b371ecc2cd88ba8c3b035432480a28c2b276454c858517e9028e316862b07a62ebc2d78bc3041e0a7415282c901460402302c64710e62edc41b43358afa12ac1438335090a011a19ac3f307fe0a1c19a45ff84c21d1c15682ef0eb106360c6875519090c4e2e488110626203a2e4c5c904ce098c41445c9907e09b441345a5913e182c45b45a3895218a22cdc60b11451606222881087f718241fd457d87e62c922b0c4451111154e5568862894719242f7437f86fe30ca06ac8fb01aa14dc2518aee8aa322942f9888c8963212c2f98844894b04cc57544a38caa12944d640d58caa03545f942eb962e2122124cb1f053616a448140d58492160408884b1053d) (q (ReplayFast.packedGroup 6 0xcc61d48370861724343ac4185817a06120d8c28f15a504f609e89e50361087e17c8a92840f02140408468827b06c410f8591026a18a402180130c62081c266830b05460214009813c8617097428683e0840f16442898a5d040e069c49642f9965e0cb405b814f11dd096e2ae830a843f004c09a8105043e204c21c886a843f04d40828013089e10d440b419f8aba2ada02fc4ed029e2bda009c013050204d45e98013826a180c0d8859104b6004c2f58b3d0af9004e0cf81b1026a164413d8013098a0cc42894013833e096c0d8859100be2c9400988da80bf0e8c12d83cd0022324c13d8c89043e06c425c81350086017c1a783e111b5067e12d81b1026a16441aa8a49098a13340cf8517069e0be467086c112250be61f98a81066a105a0cfc4cd098a0fcc286842507f226745408417033e0eb402183e90665096e21181b0843f06c421184b90b220e8c13d821f11ce22ea10fc81f136600443d78524836316440d888e7090106c62c8821f0a8a06c210fc4b90b2618ec0088543026a16441d1854508b61494082881e836322bc0d8881d05f210e444741b1843e06c414b8562843f04d44db8a36836320d425c88af0aba0d1431d80110a860e8c52985ff0eb606c439687ff04b6087a17cc4b90b2604d422f87fb103a0be41478b9d089e087a17cc1350ff6207425c8011113618ec17c445f826a041425c8593106a0d1431d80110a860e8c40e856304f6117c51b4563826a180a2a1c7af08e2164c44d452994a618f43d742f988e20be2292c84d10c2294c131852885f312e409a83a3088a113c17c86030a4a097c426886114a614a63ae875f0dfe19cc2a142f9826a164443482f912de0d3c2f5899500261092292c0dd0b22149451b8841146a004c29445258972164c504875f0ce614922a1c591055a04ec17485b30c62125c25b4525826a180c25c85910a4a0a141a28b37106912e609a8591074615cc008889f11ce22fc238845b109e01ec2a28c9710c6294c3ac875d14d21bfc22288850c060fcc14289390c6217b424b84b90f6e113c1eb887506f20eac18b8c8909a622a222dc13512fd03d634980f508b514a602183e88a4b0d541f98c6701ae03ec3598428879b1644473434590c621842c9885e85f30f34440421f8ace21d209ac59111ce04d20d8c8a5114e164c4544135802216442a2821f0a3a322429481b1192604d445b88bb114e21cc41b889d068a218209acc93043e1474644852903620e8c29282f900bf017c415844f086a2034211882e80bf017c2a18563026a11c444c8035108d150e42d847110cd017e2a1885d10ce20fc25e805e8a87086c2a18563915a21e401a88528a8704d4185c30b14110be610f851d036214a402383a305f220f44158833097a19b441682b3089e203217ccc931912011c17c887908822224159873a87cb113c40c42f9808e0be442a844110ae0acc227881085f3086c17c83e5089e21b443783cb0eb21d7c534867313ea1d440ae89de87cb206c40c8813068b0f2c1ee83e485f3011c159842315dd0ace14880ee843f06c424085630ace150c299804700220acc64982f9115e226c2ae8471089e0d142b6821f10390be602383a30b2621843d7844f103e0be4426821f0882220a17cc83704362a2c15682610eb61d7c396867305d204e409b82f8843f0a4410f85a48adb110444045438362158c2a180110ada0a4e1498a648adb29e42b384810746325c22785710b26229c40f82970f5e19b44c583cd062e10d42b688908ae312042b38c97089e29e41d188a51136207414b85d708e2262c18b8435111e15b63cc848501a62bec56b80b08acf21c42c988728ac706c4292c573089e21d20d8c5250a4e1204008889f08e214f441c8531116e15cc4548c890b220e8c2a28c9310c6183c16b813b04da1d643af884f14d21a3c339827b13ea0574128824d01520a9c3a881b1130a037a292c5311912149c2408a790a7a149445388af106e004444e83cb0eb21d7c534867309aa28740ae884d0f462774153863b0a7a20dc430821b0ea2207c11d8883085e345444845258a62149c240853d0b26229441a801111360f2c3ac8a6917f627d451b815d0a4e004444d8531114a0f2c3af86730c7614f441a89dd054e14944478cf310be086c3a88d15103914962178881047610e440e4481916a31a445f447f8a3a2b92094cb2d02510616128818512be093a201c49908050eae196853106f20dd41e183aa873726ec188438d8a4e25bc2f5838c817f02fc16aca9905aa0e6a235c4c90ad90e6e54c818504a62a640c2848b12b6103c1cd43898c2a02fc54c84810c2e06141c48253073713bc5fb856c817f0aa460d895b0b0602fc655839b0bd90ac623882b080b701942c1805a87832c3c068846b08490dee222857285f320dc10d88730c0a27842cb85990ade15c433d42f1821a1bd2114c0a70dad07262ae8cac834b0f045e1414187a60a8a09ac86f1056215416b8840806f00dc17887870c1a00343e7845c801b114437c847f0c1a04d40e48639034a00343a1894b00220d642cd8471086e2a2c1bd814104520a9c4e68777053e0eb40888492834b00dc17887870a76114422184370df20be40a0810b034a03f64ce8c5901fa2c7a23fc44305f1003600685f888cf0d1c23f40378c1a00dc226845c866b0eb4517419b84f2) (ReplayFast.packedGroup 6 0x200431d80b30fea031c3998673157a097c14087e101df0ab468940c7895a2002059c06900d6012c0368049009a00543c2808d011e05a42b4877b170e16fa02fc05f193e1f8202fc1ad05ba017c3ee80c704be09b43ea8d230fca011c07787e91a2a02ca063c05f0fba18fc00a81ad018e344c15389dd16ee053c0d181aa818f017c36986a90d1e1f74046808901162c2c0dc815d031e09ec48d8251018e02a406f87d51a4602f450c87e50fd202ce21887ec80bf1ff415682610c7e344c368894b0da61b9c35f86a90c1a01a4035804b00da012402680150f0a0224047860708a61564161852d14a6017c3f28b0b02ba13ac54184c709920c5c1b0833d09ee1fb202fc46d0a5a0c5408482de802b017c404801501662014145815d035a050c3ee8269097218cc0c6414380be20240598805051605740a1864508bd050e25c826f04e61f843ea8519133d017e025804d00d201ac0368049002a1754145815d0cf6023404489f50e161ab402f40b380960134034806b00da012400a85d505160574059804b00da0134035804900d219ec046808f16161a9c35487050e5627d440480d5100204f42ad85b88167012c036804d00d60124034867b002a1754145815d011a023c12f81f90a46200409e855b0b721cac53489f51012192430040158516057400a88050a3a02cc400813d02862c2c0fcc25f0c05050e046808f0d521cac2de8633124902ce00a88050a3a2a5200ac43b0516005405984c5097902ce28f84c502ba050c402851505f21fa42a480b28287200428f84c50c82023404485150a22063c2c881b51a1a2d6200ac34f002a1fa4059c42f0fd9005600a88010a3e0a2c262808d011e0cb459481f90ab230040598805027a2b8c3b08b1d0c66097c20d80b70b76091c0a8872b0fba1afc560831481672ca42ac801510020a2c0ae808d011e02cc354872b0c8216fa059c08d0112017e58581b504be2dea00ac3490a3e0a2c26281ad016620140a1821f0b42144c02f814f09ce138c00a8186843f147c571821f0b862ca2059cc5d165215ec262832d0692147c14581ad1332053c57b80b3016e105a145c04b00da0134035804900d219ec14587dd059e20141cd8809092211a43fa44bd8b421efa02ec5a100b91246134816917f625c45854469809601b4026806b009201a433d82cf100a0a2c3ee8269073620241de880108d21d242fc863917921f82234c4c5009601b4026806b009201a433d82cf100a0a2c3ee8269073620241de8801011a022435581b9031e11344cc87e4877b0234047855d0c6a0ef21cdc2cf100a0a2c3ee8269073611a4400804b00da0134035804900d219ec1df851f08771f9421d8a0e87370e6c400846984d2012c036804d00d60124034867b166617540b484bd09722c2c31986a70e0a13542ac8621057e145a1cdc269009601b4026806b009201a433d839b077f01b40358069009a012402585d516ae25c4520439b898a190427642cf809601b4026806b009201a433d839b1012035440083bf0ab2156c16787f4877f0e6c40480d5027a200414587dd08d20e6c40480d510020efc32389330fc111a6025806d009a01ac02480690cf60234047851d0b7212442ea43bf8736202406a880105161f74025806d009a01ac02480690cf614343958a6914821fd428e8a4e87370e8c14587dd009601b4026806b009201a433d83bf08a61f841cd8523148d0e6e1d184530fc211a4025806d009a01ac02480690cf602340478801027a16ec395872914d2252c520819f0fea1fc4262839a89232e1c52044698c7611a2229c2ad04c218fc5e08d12877f01b40358069009a01242ac82c3059f13145a5428b88a6201416783bf04a2094c12f828b054e1f8468986d50e5a14921dfc453100a0b3c0d684910faa010c1df85430516180c1b685270fc9150e0a188010a1a1ccc33987e104da277c68943bf88a6046c40242cf8a86200431d8809059e191c3f042cf859e0efa2a1c0d50a46248c404863f0fc114962868143100114362d884ad827a2d62248c453100a0e8c025806d009a01ac02480690cf6023404782910ec202f45a7824d0fca1fa4400813d054e12b440482cf0fc2191c2de872b14d219843fa851d092112b6047855d0c761b72234cbc91001114e229826f08bf12bc3f04453895a114c3f2850d08d21fb405484af0fc2117c28cc0bd18b9117e2fb808901161f540f9892916d6031c3a5869101bd114e223845308bd143628686371011143632285190fc112b6256850d1012094c16785178c8a1f82286c6330c6a255c40044ad8a1a202412982a7059e1f8468984ad0da51436025806d009a01ac02480690cf6181c2fc87431296094c153873f0c222b143fa8559160a2002257c44308a210dc3f484af0fa913b6046808f097217e40ae874909d61cb42c443bd877a17e225cc5f9126a2c2a257c7cb0fd90db6220844f086a1fa43ea836d0fd91206321833912ce344a234c43f0866117e3f480bd0fa910ee223843b02161fa222dc4bb11190fe631b88a087d318ec44f43e1895e183a1e6c323182a105a198c0b70eee2d1c20b878300860094033834706610ef649e85be85ef0c841db83bd08ad0ade2b482f6803f1a0433e86c70cee007c15b4355925a18b21a2c0b1082d0cd6504889086170c2c1e54333817a2fb420b832917fd))) (q (ReplayFast.packedGroup 6 0x433140958002199a046c0010cbd01ce000801511a501c600080150d1101be00a80010d0901ae000801500e501a600a868080ab005402a4057802a19e2024c40310b1004e0008232801b22ac4fa88b88007003455c400180061f340098001006710dc085400180021ed400184370f99000600187cd006600043e0801315f61aec024403186321452009c0130f6a000439787c0805b14ac1a780cc802710bc3d8400380021f0400987ad0a4e000c3da810508721e72009c003086a1ed2001c0130f3a00043e0800315c601a2009c00108461f02001c649000600b43d080110f72004c46f87ac80271f4402b87bd0ad216c400983fa805b00b432887a8805b015c3de87d10ad218cc00087c1006200b410d80110f722ae43ac875b0d521cb45058a0113c209b42c887ad071a1e7202bc0010f82108c3ce851d098a152403440038c9e1f22000c0010006263c3ce8057161201a622787ac80af000c000806b0f6a015c4c7879d0bba17643de80950f42023412f827b0f4a05a45ad84450d4e1ec41f986fc80af015c0018001006200b462b870f0e2a1c14356806f0f7a01c404a87a100d22d6c0db82670f520a543ce409580060a14046c00300021802038c0030f4a00044b6406f8e2a1ab40018001006200b42fe86010a5a14cc12f87c90f42282c14087a8800701ac3da806f0f3a0e14037879d0f9a01ac3da87a90006099468a87a480071ea43e6805900060222037c4510f9900be4ce862c800b0a0c2424001800a00043d2802f0f9a01ac3da84430f621f2c019c4510f3900260968a0a800b1ea400087a5005e1f3403587b5001200bc3e680590c660012004c2710119000601787cd00b218cc00087a904ca00162fc80038e921c4c02b8c56800300cc00a80110f7219343e8860908e2194c3e4802f0f9a01643198071000a000c03780010ec61d0c3a4894b0d2a1c4c55c82b1033e2b1c62b856f001219ac2f180f4806700bc3e6863300d61ed42fc845104d21e7460c87a0805f00bc3de84bb00d61ed401880330022192432787b90fa21f241e587590e22004c27d402f8c6600c4016802f0f4202543d280110c92193c32887b90fa21f243d4860908e2098415e8a52812b02cc3ce844f012a1eb2059c06b07161ed2046cd150f3900be03587b50a661fec3ce83530fa200b401780110ca21ee43d4860908e204ec04687a51516098c3ac868f088a037c22787b101522c9c3d6408d851e0cda036cb2103022a62035c0110f720fb42f98031005e00cc24c841f0de21c4c02b84fc80d301a43e487bd006200b43d081b716b6287413387a90ad21e7432b87d080d31ef4018802d0a721e840db8b5b04ce1ea432d8b2280af13043e2404d8992131c1a2404b913e03544504049933a1fe200ac0b3100a00543ec828502f61f84059880500ae00543ec808d00da01ac034804d0092012c3018353173a14cc29c88090fca1754400856906e6275c5548ab882f702cc402801505261f6202bc0b3100a015c40480d51002191c4a287e080af18cc00a87d90c7e18ec3f08057100105d6255834f078105ce2c98b9082e30cb42438782828717ac255814f09d5044e2f5830c81df0b5420c832f0016094a063c487163902ce00a87d9086e1fb460c8c8e812f267426b408f851a05d405b408b844e05ca02fc227033205ca00ac05f100a022c3f0826f002a022632285f8802b023c02f880501161f8413780151002022440481ad0e921d34355867302f615e44f582a70c8a344a047c05f100a005440080891012192c2bf8c5c811702244048015100226bc3f4805f08862012044c05f100a18dc02f8805011217e4134826f08be1f72044c05f100a023404487490d56022c3ee808f04de09cc3f087d5128e025c069818f0fda06d4219815d04761fa2047c08b0fba1d24355805f100a023404481b9031e031c12a408b8e9a19cc3a486ab002a200402f8805011a022413481b9031e097407787e10ca61294316401580be20140598809002a1f74134808a802b017c4028235002a117a045c3bd0ff9005602f88050166202431a806900d6012c0368049009a00543c2808d0112022c047826f119612e43a4874d0e5a1aac3398a6d03720b9c2b4819102e20b6c35c8698816701a4035804b00da012402680150f0a017c402808d011e190405987e10c9a044c3ee826911961d24396891d0b79044e02f84af100902ce02f88050c821834059811300be2014137812d8d561d242fc41138fba017c402826f1616057402f880504de1204153824d018f09e464740b380be2014137806900d6012c0368049009a00543c2808d0116023c61187490e9a12e4396867302d216f453682e70b2615dc16d86cd0e41017e05987e500be11043f4405f818e06b405980470fca017c40484350fda195c084c3f315f619c40968112818f031c059c06900d6012c0368049009a017c40480d51002192405986470fc2195c17987d50fba099c58483bf0cf502ce02f880901aa04f402f88090c92035440081ad16b21cac3548b09131e1f544b687a30b9205ea02fc0b30fba18340d6810906e611c4304818d00be200431d806900d6012c0368049009a023c55e85d50ad2050c5d3418d816609ec3ee414380be04f2084c7e5008e0db2059c0b30fca042421a87ec8213120c05980c78fca113c3ea40b380be) (q (ReplayFast.packedGroup 6 0x42c462832d163a061420b87830eda09a42fc874301162d0c54c8bf7022e02c2045c94b08da022a06ec95b01170cd444b405f8bee1dc4067899b001e224c41785f71186042c3b888c510b209bc02f832d165e2c7444784170f0611b405480bd0eda308c3a1894b0116225c20085e11369022e05e8a9912b62fdc05884c705e613ba02fc8590bee1dc44498641001e20bc461810b118a223402f876d16fe0cca02fcb6b004f1d0c3828a41112100565b587490d561d0c35e870504de17dc3b880dd118a0d7c46180a9017a1db415b816904fa08fc12085e5055600542b58806801f23141af85f70ee2230c1418041004e14ec29585351126223c4468641001e047c0678c5f01da03ac0c78199027e02f405888590eda0bec132893f1522165c2cc82cf0641003e04585f71186042c20b808b118a009c29a888d0a76224c320852b003e223c0828011111606b42fb88c302161de41af87710886016405e876d001e0b7402f889706ae18242b483cb06161d144c587590eb605ac0b182370bd21cb465e80df07de0fc435b808d043a1b64664405f80820a0c2088a99022e017c1a241178032258a007c0a9111a224c320888b06be21641328c230e861d2438286bd0e321cb400781171472224408dc60b0b261eac46c85b7003a1f7a08bcc2d1125022e46280270a76224c3208535111a04142fb877100820a0c461831706520c8c0338117017a02c43b681990116216413288f71121045e14180eb0256017c0654027820a17dc4618771118a009c08d41058bee1dc446280410506230c05d810501d6045c20d8323045a032a08dc0410506046c58f819d039e0884071812a804f17dc3b888c500820a0c46180cf12aa317c07680eb111e062c0c78199027e02f444680b110b2314c3b6832304ca009c1ba411b80820a0c08d80670fae0c8c0e68199019608920e6c1cd03e2073a08dc32907be0de2082c2831599024e02588a100f3110c43e404b80f2228c44e81e1113e041444c804b1062024c42d8647027a25ac08d8846812701e404988a280f3078444f8105113215a41f4804b1062227409e8079108e092c42d8a010e5209ec606424b80f233cc423407983c204f444e889f020a22641f4804b1062290438187090e2e1d6c5528079158907860258831020a226406a88a305ea211c64f885b0c7e0e8c1ac82d6838b193c22441138c9e0426124862c812717dc171404b93ca044c0258cb710d9012e44d8093022617dc0828899021221f4025885b0c8e104c44e40938226024c2368bd48227042416f80928213042440c87fb0a72227c082889909be226c25d8297038a2e94319809308da19244518569022623944ed888b0e561c1c5a34113821220643fd85390279042660f8109108e0a3c22781c48213042421c888a8213024c2368353168e2a0445183170152279444d81e1020a22642b48a390e161c2432886c30eb6216c3a38263055a178411e409381262e9440c8a2b0211024e32780930c92228a049c0931136137c40c844f0521024e44f8105113215a408988470ca2216c049875b0e5a092c148c8df10d9092e44f8a8d113907165ce886c8227044c43e828f128621b460e829106a60fcc3018651089e20641598777017a30140e283ad0926047412542919116250c12dc43510d90786327889e8227111440c8d27088221b2082c2e7020a194442d410585ce193c0828847022621b42988d0b04b6010c148832d03c10a46089886d020a211c68582f91031096e08288470226250c4364113820a211c089829107c9044e173864f113e19240828847036220c410d863311460b7c12d889c820b0e8c16e81051116031440c811305f3111443e411385ba031440c823505ce193c58a804307560426227886c818b1ffc58a804702120312082c42f10fa041419682f9098a1474089410585ce193c44f8649114618cc17c851d08fe04142ac881911ba1d7c3398b3713ca20c217cc42f10fa1074173864f027a0be44368531157a24e40c542f985ce193c44f83dd0c92228c15686330dba157444e42f38e9e1182173c62d05ce131428e8a050c5617bc26b82a3153e0d52173c89b113a24ac42d8a9d106218ac1e98249113e028c5d788a313c6330c5bb8846849318ac1e986cf04910b8e4a288a085b70214040829a85a301c43528194859f1b8c03842c3854a08344ff42c181ae095a0c5c32d06ea0de41e1818b11aa2c42148c291030904e63748056800304e409b80008403192c30a412d840204b2036c53500d905c629a8b5100db05c44ad806c838f0c3c23381c70f1d0af61d880b6856312a462c429588d617b2149c06506d50a360128414830b02f40c28c41016d059e0b388928227044c2f6428b8836105c54c8bf7016d044e05b83f3034e044a01dc061007607c4487427384ee1a32136c451104909462978b20849b0a7414f80ad04ba2aec1068ac8848f0ca45a3423b890e1702119c81b087e2232113c0370c1d087e460873f115507e647e80fa8373034c5d48c06836f166440540f38dca1b84601816300aa03cc05941b585560b8a0d1c48915320b442c28620803f116c4474015802a007a000c01500020dfa029c01500a5057e00a800102bd06360008015058105ee00a8c42820f0004083412d802a199207ac001002a2a3a06fc00115fd033600a83408167) (ReplayFast.packedGroup 6 0x3ae170812105d101ae03586ca818b106405482b4813b256c05d828a812b0df423a8456800b051400284aa805f04a420a802f082d022e0c08b20805f0eb4075849280470254376401f950e00ba009c013003e108c203862915dd007e009801f0d82004c287801f880e31ca009c0c5013a004c2208023088a007c2f98cdd10e1008e06281130116325c008804b013a11dc1bd875914d2004c2ec85510ad2135409380c5013a004c2a880f30c1a022c008804b0c1200541f584790226325c23b87530d1611640788b9305b2040c258875914d20dec084831f00461774203816b00ae2bbc21785f511be27e2093c0c50226022c64b80110096027423b837b002615442b4875b0e5a101c4bf8aef085e237c42c882f026a2802079c479018a0054089808b192e0044025809d08ee18241f580f30ea504262b4842f1472223a04ec0c50116044c00a80110096182423c82a7013a0424646829f01e22d8c345807b0ea60f2a084c011030903ce3458a3e8027004c062809d88821114217801f902e1ffc435401382260dec53c801100961824062801507d611e4089808b192e11dc3a9868b08b21a0c04e801f08ae1d645348407085e2bbc4478779111a237c0ce8569147220bc0b082ff0025007e008804b018a0054089808b192e08d403d81090c120fac23c84770ea61a2c22c84570eb21c445348255031e1104217801f111e1de4446897318560c2c18080f305ed04261438285024d022e14086510115031608987a3090603140088479080e325c0a088df024e09ec08485d2824f0044025812710c6217442f883f105205a418541278626325c008804b08f2049c3ac875f0ce60dec0a982ad088a03fc177880c82a711144074127992e182455c86131516049c64641418906101c592410982ba061421540c582122dbc06241098212050429884630b010506089813d0022012c0a088b110e222bc2ae83fa8283042408987a30aa504260898109088a2c544078573103a2034661881e8257193c31689570491042613d833681eb24dc204818c8003042407a80010ffe20940958603050a24e413d83ab0ac104fe4128439112d04ae3e78000821303d4301828501ea17f43288a95027a04244bf89ec821318cc07a812b08c60424649412b8c662b8c00040f58f46000429388b50a6214dc45f853d107a219c649812b112e17cc45d8c8901ea32b4395871109fe23b2095c0010a6e324c4338527116a14c445684bb117e14f441e88bb191203d4656872b0e6629a433984d502ba27741538af31a2a209207acc93027a27b2000c87902a6071443c80010e71037e008859a808f16b42fe899d0a0e290a000c00116de219a000c87901ea21e40a98047116a21e416e81af018a22ec260813d074622fc323801100961e544568c890b6a1cac394873114d21c6437f83051212270448a831703be2d1c2368afb092e267425b81fd0001011e45f82dd10f2037c26f812b107a011c45682b310a600d445d412b90f211f40a940f58882222206fc889088221e2066c2db0c61012626383fd0bd9005600a8497173d00564cb864f02ce004402584710282012400a81790436265c327813d025628243ad872d19dd0056008804b09320052055c10f0de9005606680110096126c24e89970c9e224c3bc89e5002a1fcc09f8609009204ac09e81410aba2ae43ac875b0d7e1cb438e8a8d0f5621ac1be8d27102e02ac0d88500815704ec1318aa3015603d2066c9970c9e224c0a0855d0022279400a87f30a6605044cb864f027a012c24d849d112604fc304804902560334294898304e61402066c779035a18243ad875f0e5a1c7433987ab11b20524546837d03be21ac0b78d270d321a7440b806f00d204ec10a8205055e0b9200ac9e5027e06b4008804b0c12265c3278049025612ec00a807b0a0215a43a382ad0eb21d6c3a9892714d21c443968a390ef625e41da8163019a127403880730dc6037c0db813f05a204f427d41b78c120bf4059832104620fec27a8682819b1c441f6849f0be617a41688231019a13f20cec30b112506161538217053e0bc44ae40158022012c24c823513ca04fc25d84d1035a004402589970c9e0124095860d092e224c24e849b002a15a4185875b0e5a1c740db80710d3606140b681491355061652c87f6827f04fc4474179827e20ba0a0c891027f1264008804a825718cc4cb4117865e1042082c28b015217ac20684ef0c3e18940ae8633054e03b660985f881d704745ef40e789160d14070c48911c503761968b13009b17ac026408b8c5a095c0a0862a80bf1bd412b40278bd61052007c437001d005644b888d11260f2c232400f8bee230c0858771118a003c075876d002a009c1968b2f0a5e105c0c580e701c2095a013c82f186e2234134889719b617e43a1870517f6224200ac8930c82003c417802710b209bc2fb88c511861dc408580eb0bf21d0c4a5805f0ef203b420b878308220054236888d01ba022c5a18a9917ee02c400c84c709de1d3c15040ed91261904007882f004e216413785f7118a230c2fc87430e0a0c5c1968c7481d730145bf8185017a2fb44e98765082e04740bc832900cd009e2fb88c302161dc446280270eda0a2405e82cb0599009e075888d1126003c417864104d2009c2fc40eb8bee1dc413f805f11261904007882f1186)))) (q (q (ReplayFast.packedGroup 6 0x1c440008013162a21fc2b4828513ca220425d8a39062e012c2f9887b173a3064434844f0639012e142825713ca220412a818f131a13e427e8591067618c44ce82a315de0f1429e836e805b149c4f2861c8047035432480a2800f001c44f80bd029a228a003c0791132008c423808f0e861af4382804b114201a442d82650c8a1df413e889d11ee0c5c04980eb000e015436f83170096228405e88a308861134228800f10fa00fc40c8b4702fa0bec07340078046211c04787430e0a2904418804b114201a442d82650c8a23dc3a586ff0e921cb400385df16060f6c1cc831b0b261edc436800f005a226a075c023108e023c3a186bd00962284034885b04ca001c2f082ab015e08f443e80a902fa105a049c06910b6012c45086450046211c04787490e5a01e444c889d0ab6038c00385df0e861c1426a816304ca23dc35e827d0e3203ac5ed80930b221abc37481d3072a03e2075c0791132012c450806910b619140118847011e1d24396889d0ab60ed424b80e3000e177c3a1870509aa058c13288f70d7a09f438c80730d621b240e9839514b203e2071c5951015024e03c889900962284034885b0046211c132808f0e861c1435e827d0e9a19cc3a4872d0c8a1df40928bdb036a1644581805680f302f4451804b114222740b3889b012604b403c883101d6038c44f40eb8096228402c8023108e023c3a487130b3a1d0c35e806910b6001c2f081650e9a19cc396864504ca1df42c988ed04361fac0c7810707b201ac12e80eb0dea259203cc89d02ce226c02588a100f2024c05e88a302fa054c31281171871054e05e88a3009622840368160825b02f445182c917be1892049c0bd1146008c423808f0e921c4c39687430e32012c450806910b6099432280590efa15644ad85790206227c5118593012605cc47681e307b6015c35786e90406304407c40238096228403c80bd0046228a077c41901de0cbc2738c78817b1ecc00340938b2e29aa047c04b114201a442d82650111001e0a98007108e023c44c80bd114604b43a1894b00962284034885b0c8a017c1538bff0c2611b416f809302fa1e4a09accbf123d04b602588a100d2216c3228180817b001c423808f1132012c45082c5071201e205cc04919d9023e02588a1011e01e202fc2790172017c14f408f89a205f405e8359113a001c42388a3011e012c450806910b619140c083e10e8611b4382879f062e024c20c40bd800e211c011c04b11420b140cd80228127012c45080bd0047114440c400782f2024c451806910b6012c450864504ca016444e84c1000e026c44f88cb0b26156c2af87430e92226438c8713144623b40c7802306ba0f9c12e88fd0bda04d42638ced01ae03f65c989ff15360332011c77d045e08c412e813503a2155c1db830100460e0a003c06910b6012c450864504ca1df40038231025a227c04dc64b14c6007c079862a800f01a442d804b11421914132877d029a227c465835d0b2605cc09687430e920f6c1ec800701361c6439688f50f56078c15580fc829b012c45080e38c96007c4458c3701c504b626080591196164c0b987430e920f6c1ec87190e261eac2a78a2311da0c041c1814d0045024e44e806910b6012c4508645030201a442d804b114219143a1894b14a6024c1568193113211b4096419380962284034885b0c8a27544a6818080d305e403488a303261934315862d133a083c5d6419380d2228c0c98659057e298c3158acb09ad064e03488a309e6193426d41918c9a068c32682d2825b012c450844d086e3114436406980d2227c0ce8653177a03cc316406980d206b402588a104ea211c04783f911961d24389872d0e86252c16e80590efa22743d988ed0b2606bc6778b4d158e04b2034c04b114209d4423808f07f2232c3a4872d0e861c644a5877d106206c40c88193113a1ecc2c981af0aba01f446c8ac700d207720d8c04b1142023c1fc88cb0e921c4c02c88ed113906be23d856507c106763298669031b2a1c4ce418588da104416f41818096228404785f882fb012c01988a082f3059c44d40e1891603820b7c10f002d059e02588a102ce1b04007416b8c96255a0b3c04b11422bf431885ab163e082c0074127831e24fa058c0b7182e049a045c5350115009605880250531048605b8c170241051613c89610186273a09cc29d015702ac15240fd82720e0a047c04b1142023c418826f10b603f415c80fd00962284047883104de051442d408f80962284047807882a7054c40c408f809622840478161889a21b2047c0fd04be054c40c808f0665054e0258451114103f612f804b1142211c132826904d620c440c81530096216c4508161045a02dc00780d30fc603f20b0caf504b6222a0a9c04b114209ac40c825f15ea222c43e804b086622820a2c04b1142110c228887d051220620a0c5350dd504d614e82a505921bd2016c02d1031038e219887c80ef13142f68487065a01dc28f88ef026a1a7c262899901c60cb403b851f098a25dc600841a81c7121c19680770a3e23bc09a869f01c6147c243832d11de04d43a780b7140e2cb45f24135865a02dc0be88ee80ff132403f4127816e104420a8329016a019a090c0b7051902ee0808415082202c405d832f09920e92084c39d0c66007c662862b14c603ce2d384d7054604c44968a1704b9) (q (ReplayFast.packedGroup 6 0xeca001ca7900b217e43a1874912961c4c27c8003116902ae54f84ab014f02dc03cc0011185012603c825d00922aec14e829f041a2b2402380ab035613142f684ef060e029a055c00100f209740248abb053a083456481db00ca01840f480ab008e0a7c12b81a103860a0c4a9804509e213ac0348b1f0bd60f4c1e8842d18e60cb421e40ab84ba03ac0e181d70bd6131c0fc8b1f0b4e18c4050c3c50b9d012603c825d0092055410681ec809301e412b825d01ca02ac0fd858d075e012454f81a1020203e447740498002004407282a5008a02f408780190142029c05581fb0b1a0ebc2e58559054e01e412b825f0092037c20c80f1171a128430882770eb6039c39688b9117a22cc41d81c910c903c60558011017a0a940878019014e03c4072807904ae09744a982ed133603f407f81a481e313642f640ab81ca01e405580f10203095c12e85090c560bb403440f1800201e407280ab03860a9412b825d0022011405e81ab010a03c2055c00101ca0a94087807904ae097400880ab0896068413b828312a6066402282d900d2006458f83d307a2029c2168c73011610f2055c0e5054a01e412e80fd01fe02ac02289e3053618c2055c00100f2097407f80e504ae2a7c0d48b1f125a02ac31640ff8022020c04280bd035616ac262865481fb0a9412e801101fe02f407e808516e606aa07fc045041623ca07ec00104ae03c60558bc281cb0a94087807904ba15ec07280f101fa26745e68143084d03f603c80e5021e15ec12b825d002202140408ce5042208240d48019095603e407e852f06b610a207ec5cf09e20e9c1f18363085103e612182f281e3097407880eb01ef084406640f1854a097400884c9029e02f40988bcd09d503ae0d585a10056146c31883cf125a30a2072c00104ae0974225828303321dc44ce84ab084d01e6008813900f20044072820f0c620b6c06b842114c1039e06f85f90e86252c62540e593fe076c03086f480f3004406a81d900f103565a280bc81270a7c06189c480f3132403c80d31492023e00081f280f30044016825500f218c431680010ee2230c643827f01ca01dc0c585c50cb901e60008011005a0954099899d163e135c06d827f01ca01a4643852f15a9012600080111182023c0498631009202f40ec899d195d0126024825d0586012412e80930c62023c45d801101e201e4106829d021e006405380a10002230412e81a9116a02140c7849700b20b6c214833b06b627ec59f870f0d2a004400380df11120b7c5b140798092095c049862b0c62023c58f83cf078a035414e810f05da01a4015857b00f103560498631011e2c7c1e280490c5600440ed8ac900c201e400c80a7141d012600880230002230400880e7053e33b437a811100920352073c0110272083412a81d5012618ac3188a9701ce0b6413c80a50bda131c06b82da81cf0004460811d01ce032c06980d582020352073c00104da230206ac89708662222049c08f012603540738b6913fd039e00886f500c2043c5ec40d580021644460825d04ae063c4f1825f07a616ac31688b50c6607ac38987491195024e0478011017a0554049825c817b0a740b782a481270004008802d04aa023c1078b1f0b4e0f4c316809301b609fc32e409380022304069826c811f00040088081011e04cc09781390c6218b44ff829f008e05640168a970cba170c2e284ea811f09740478631125a04c450b408f84ba0204041808f01f6055c54f814f02aa16bc152813101ee2f34487408f8002095c12e80810036131c496862d011e1684284809309d22b2414e80ab85da1972049c00111820c941938879088e2222047c083003624b4316825704ba02042d781ab0b862f3414181bf027e13c41818c3080f700042c888c10c5a095c12e863304be049a03cc00104ae09740d58953038607042e7865c80d3000415d4055879221d2025c011000d011e0a881e4800300440008285131a08b412b802393fe1bd4009c061021e28f2000c0130046000402388e70d0e2a641e9892d058e328458f40478002008c3d18293008e04740258b7712ba1bd41614047853a0a7c08886f50a050006011812b0f46004c07082930002011c025829f008a044400b404b823a0b62023cb77005a2572011c013008e163c011804b01ae0c245a3404b816e012c1b38cec809703f41524023802602dc01187a312ba095c143802e808f008c0958001008e09746728abb1436043c0228016808f008c09587a3002600b412a8b77050e04a40238a8101b5011e5d781330c6100b60aa80ab15750006095813d000e000430487a31926004c54f84cd034e319c524825516ee30bc03d82a304be0a1c09c862d012207440a885fb054e167c2758037192200543ad86d10e3a0cac48480fe8047004c32488e70d0e008c02385ab09ae0a8c54f892c802b252c55c4013809601540008013105a0c443d182df10ae313401680150256221200ac0150622088c0098883000e18242ae819f0eb61d4c396868b195a116444080f1040e01a44ff402d80261e8c62688571106012c4168311000e18240e28885027a15740cf875b0e5a0ffc6568869005a220202ac02300aa01a4324862b0d0e24b426b40698622125202ac4a30045012e1a982851542044c0008013162a21fc44285691562324c18880070c120b7c307875914d2) (ReplayFast.packedGroup 6 0x179c2f0801f00e201cc36d86b10886012422b855503ce074a024c44d0fbd007e03186450bf21d34339874b0dfe179c2f285e10ed604dc24e844d137e12dc22c801f0246041a01bc037001100f623e80cc802b002400a884f006f16840318443089a033407f88430bb6210200ac0630012005442484c5089a210428f8108802b0f64025849b0bce17942f0800d00c603cc41f86450bf21d0c3a487050d2a1cb467f89f30b7e29b42da814b04320eec22b83990029007e10d82150432179c2f0806306721d0c34a87050c8627cc269814b062e05b434c869d00de1ad424e8443019a210c3ef8921168d0056239810c8013018c004800d107e012c426860b007a007c4298639006e00541f0401f80c6002401e800d107e0124325801f001d0126031884b10922f8c02c884f146e1e9c19c8643127e27cc3a18749028e1c143968cbd009e28040b686a10d310106325818d14c500f600680f100c5002600480490af20372004c06300121134420400980c6003c0638063001a20fc42786430082010c413803d01e600240c78a0c8083010407f40c780c6003441f884f0c86049c07980c70bf2018c427884b00b21d24396871302520f5c1b8833b149904a64138063001a20fc4278a370fd5031e031853516760de41d480c70249049e031832d024b110c421401d8c16288c4c3870f0e221c1438c872b09aa153448485b70fbe052400e410980c6033422181091085037603180ff0886113406e4051886e2112006c0030c9a18ac31683d312c600340988b1e809f0144027405f8552017a04ac60b0129047e22a8492823b1154247401788aa005a08bc4550809044e22a838e822311541c8405392c6000a027c04f00a503be1fb83cc8027004c03c405f85aa03ba008c01100bd02561f58094821f02dc1a240218042057a086c02102f5042e20e8c4482130fcc58841018912091a07fccb300c503f64e4808481e703c413280f301f7113442a40f98c1a000a079c0f104ca09ac4088adb000a003a078c00f15b620fc1388c19101d037642180dd1081035e26384c901ad00060008108804b000401240eb800206e2073c00104890396000839c81bf000422e40db800231ea06cc001190d01d6000807481ab00045a940cd80021db205ec0010f2d02ae0008770814b000414c40a1800220ea04fc0010f21025e0008864810b000445c4083800222f2040c001118101ee000887680d7000444a40698002221a031c00110a100e60008822805f00042a3402d800222ca011c001115500660008540802b11c44294013800207cc0028196800f000438889690bf20912001c0490022000c040800704ba339410681a9053a0a94114810f0031001e001800d0c66012400880df027208340ec825504be004c06b80d3095617b41848007030a17e43a1894b044e09b2003c0010092000c008813903b208340098c5b14f212ac2f680d70612083c31880d3092e09540ea81d1001a18cc00380df118222e422e88b310462b6455c80150eb61bec38e854f0b2622f45de8865088a1edc44383d70f2e00bc0e383308027000c0088139041e0332006c081010a00443158bc3041e04e2001c003001a18ac3168133012d00360008063053e0a9c0018011004603540ac85ed00260744016804901be18cc03488c11156117441d806b0c2216443ac863114d226740068cd5007101a60088003004600b412a8063053e18cc15380d502b217b400981d1009201a413c80a50c6216440418b1f01b201ec20240838002010c0418c2f0b4e0f441e380db0a820fcc1bb8ba080d300040088003004600b412a8063053e0bb406a81590bda004c14c80d3001d018e0088003004600b412a825f01aa05642f6801303a20544024812f0dea04440ad8063021a30bc65580690c6218ac4ce80a50c66101413f841b062e003c00088c1117222ac1b28b7480d300040248011000e037c2c883d30b4e18b46448633073e039453c85f90e861c642a78837114e201c4264013802601a414f4013845a0a0c052862d0c6618c42c88011005a269406a815903a2054402482a700260364202806b00f7042c03d843f104901ee119843f13ee207a035c001118222e44fb88aa802700040094069800208b414180a50c5a18c4008802d134a03540ac8151025e004e0ad85a70cb9000e024801104ba000c0d0819913fe01a4022822900260062034c04904ae09dc4a9825d033201ac0e081c300d224b44ce80f301420a6a035cb9715922522034c00112a6331412b828304ee09740d0825f0092004400386310b22169c58f811f00d600dc55c875912d217e41b2806880d722b403d88b480d300046628011000e037c46088b911561174459886515b2208c30889f702761d6c04f871d040a0e1c035400384ba012400880030b0e01a40aa80bd054a04c431885c30c5901a602480030b0e2e5c12b825d03562b242d08bc9053a18c4250899d16fd000e000825d000617b40ab81ab0a0a132c28580fb0c6230a44ce83c5015601a44cd877081cb000406f88c1117222ac41d8851033e233c5fd40ab979207fc2e740038002095c12f825d031e01240088007015606ac53c801b02aa2aec05e82a5054e020c0228131072218c431685910b8e18cc00188c1117222ac459883b043e1d645ba8a690e220c5c27c8bfb18f621441f98bff091a))) (q (ReplayFast.packedGroup 6 0x1d2435e87130062288c24480e1067610dc43580bd04b204d408987da806330dc31282a718720cbc20c80c5015200bc01c84c7099233840e14029986e0024025844d0ab201643b9887110ea21cc61185670c1613040b987430e920f6c38c872d0e26078c00e88ec804f006c0198a0e803b15644ad854f0206080c35780568037009c1af801d07e630dc0058009080e00c404b806b007e00741f98207009600c40428c370106008c04b8027016e038400d800b001200d41a68111163e069c54f82550986033c0978b450c6218b404880a506a200a404385070c320da40e5403593e227bc2c8852b12d60282018c0330039005e025825d02aa2aec15282c9008a005a013c01d003f0fcc06c401d803a007c013807b186e020c0118097003a002c0048085006a0284018802a804f0074013801f820230e461b804d003d009e00580f3186e002402584070bf21d0c3a487050e321cb4013805b14f203f4226887500aa21c401b84d502c6046a02dc44d10dd009e397801d80160364007809700d6016c1af8c370012101c01384f30be6007202dc00f186e01ac04b80d906be002c004840700b600fe06d801d804600b425d804b07da020c0068085003a182c19f803f077219fc5ae870f0e521c2438e80e7097e046a01fc085010600b42c9896b0096182c00684bb013e08bc118808d01661b64351803f0e1e1ca407380e3032900fe38287190f3e014401f405b986e020c01180970016002410380850bda133426589ff19da255412e80a1031e05a42538a40804f002412f826100ea095200cc41101760cbc2708c3a80170b140cd80bf0a96009c0058a9909120af400c400b817e152c005802680872a640708091194206aa013c19b017900662f680ab033605fc02182b10e5e08ac00c8b3b1422103c37984ce8017188c312824d020229242c58027024207bc0fa800b02ae189c109899c809b0ac4650899d0be229ba01cc4ef02ba03b201bc87110de015451c402b8072113c03d401f8b16007a00eca7900460214006802d0b260072005c3f3084e10941a38ce1020200ac524800b02b20a72015c3f3084e10941a38ce100c2012c5b080d1002e0f5200fc0671532105408c8624802b0504001806d00fe08ec26380b512b60132006c559003e008c015800d0102005401b807b009b0094045807f00da02c2012c32d0322016c03880250036131c2c7402583220094154804c804b064447e802500be1064052848904ae02b41a84025804a33f202dc32d00960fcc06188fd0f06016c05280ef0581016e5108347021d00de00f8023002a00dc1af80d8806f0d7c52480d7160d00c60758afa802b01a400a844100f500560188085002a00ac041855f00f201a40478021809611bc1f58085005a020c2c984c10c16034c01d8497133a03ac68a8ce50142018c255842906760d1c12e8099031e0e1401b84fb012e1c3c38a821b0d7a1a5435680af08ae06cc1c080208077034c037834b19ca29ba015c01f0056008c1008002805703e4040804100f1005600f8023098a156400a805b0a362c1402e85a109d200ac01d83c3018d00ee01d85cf037a1a7a02dc015003e008c2ac800d01020194262855909de022402585ed0e5e029c08b805b030e01840fb811d0c49029e39784c50bda15640c8807100990196262804b00ca13942f680a70e5e102c08b40a7898a17b425980a680cb022426284eb07ea1934262804b0bda01940a789ef0d8a144c1a186ef014901960c380b700ca018408e83a48113131429080890376068446484e9060614fc1a14015846a0052063c363135102262648a8880e701ec0708435016e01ac2f680d3160d01461c98051072d012605f82c509b900c603980310092007c011808907e6031c00185ed01ae095c0528171160d031e039808907e600c400f8023018e0a540c140c78096156405e80c387e60cb45a380c90f060b541988065023d0226018808e80e700c4055404d816e102c0a78177014a0952018c01f004615640188069009a000c038c04b00e217b405b840b01c2053c0a8862504ba0a9416480cf002d01c626284c70992032c12b825d050603dc0d5404d87e62bec069899d04ba0834001829d0bda30e4197804c8063012400f80230ab2101c220807900f600c4003c44100f6101c03c800101a600140038d1500c5001e050802d012e177404280f901aa0204020825d0106063c10d859301ce001c38a86d30e561ab42de81b3096a08e4174406f89562be2018c4c50a3e05d42ba834f006101460e88c39053901260248002809f023c05e8b51015501262ac89bc807b0b144f389610186093c1298277031100de12f826715ea00e200fc4d1006e037c325801f186a01a200fc4d101be00dc217804100d50056001801502d6007c01bc0850106156c011401f8e5e003a00ac0090e5e000c50782a900f10036042855d01050026004804910820034031883f0c8a00543a18b6b019a31ac4134015807a002400a806300b2012c42682eb0c161a5c1f6872f10890056006806301e620fc00f80150e85007e0448062802b00dc00a800d00c603cc41f804b007a007a024c44d00c500f60318125007a002200fc84d109e018c32288491a0223dc18b801f08da11bc4218b4700a1007e03186450bf21d2439680e30e9a19cc38285e509aa052c47b87190d2a) (q (ReplayFast.packedGroup 4 0xa742f68429054a186461c861b098e2afc08a811106d203a2000c0110016004c03c804100d2110403d8079011e0004011809701061cbc01680090e520014050821b001900260168069088201ec03c808f012e027c0048705000a003c050400d801a2eec04240138022002c079808f00f20054009804101a603942fc87490d56110c43f80c1105a22144978ba28033002c39780788023006400582c500220a7414f8093009205140238b7d041a0b6c05c825c8033002c1628011007900562218856801f05a407a400b801630dc072400b8036002c00a80250b0a00a454c804e8017002c042800d00f6006c1008083001e00b4393802b00d60fcc0398018801f006c00f8a0e8017002c079800f003600bc013886300ee217c46587490e5a21842c98015105201f4389805914460cec476818f0982012c30587430e321dbc12a8051014a00745108070805f003c07d4027874228ec2bc8a9903ee0942007c01b004e0cb4005800901e6003c082800f0036009c00a80770c2a00bc54c861b006201c40214031986e0132017cb1d0035003e00d80270c2a185c085800e80530cb404e4027986e002c079801b004e00a401885eb016e102c07081770c4a00bc61c832f09d100c6005801b01e6009c0148c370012012c02c844d10e221d44398c230e86) (ReplayFast.packedGroup 2 0x1809b0002193405180010cea193431583d317e22c7c09880528003026c00080970106002c047807900d2110403d80050142086c397802d01ca012c042803b000e003424b80210e521a5404a400180020044025800b011e01e40cb801901a600ec051801704ba267425484ab041a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h48 h52 h58 h91 h93 h117 h122 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u7 Z1116 7),(R u121 Z2107 121),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z311 71),Z4117,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u91 Z1408 91),Z2361,Z3378⟩,⟨(R Z628 u69 69),(R u1 Z1653 1),Z2621,Z3763⟩,⟨Z884,Z1869,Z2794,Z3925⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4028,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1194,Z2209,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z399 65),Z4137,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R (R u93 Z1478 93) u95 95) u125 125),Z2419,Z3498⟩,⟨(R u7 Z694 7),Z1715,Z2677,Z3817⟩,⟨(R u91 Z933 91),(R u70 Z1938 70),(R u127 Z2837 127),Z3945⟩⟩,⟨⟨⟨Z187,Z4051,Z187,Z187⟩,(R Z1295 u58 58),(R u48 (R u44 Z2234 44) 48),(R u48 Z3281 48)⟩,⟨⟨Z468,Z4165,Z468,Z468⟩,(R u93 Z1512 93),(R u57 Z2499 57),Z3568⟩,⟨(R Z787 u112 112),Z1763,Z2695,Z3858⟩,⟨Z982,(R u71 Z1988 71),Z2886,Z3967⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4097 u117 117),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1386,Z2309,Z3318⟩,⟨Z555,Z1609,Z2579,Z3644⟩,⟨Z849,(R Z1822 u52 52),Z2757,Z3881⟩,⟨(R u6 Z1069 6),Z2049,(R u57 Z2925 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4011,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1142 71),(R u44 Z2132 44),(R u57 Z3111 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4121,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1413,Z2372,Z3385⟩,⟨(R u6 Z653 6),(R u65 Z1676 65),Z2627,Z3780⟩,⟨Z894,Z1883,(R Z2801 u117 117),(R Z3929 u117 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4035,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1204,(R (R Z2220 u108 108) u123 123),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z421,Z4149,Z421,Z421⟩,Z1492,(R u127 Z2425 127),Z3510⟩,⟨(R u71 Z714 71),Z1730,Z2682,Z3827⟩,⟨(R u91 Z942 91),(R u70 Z1946 70),(R u127 Z2841 127),Z3953⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4056,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1312,(R u44 Z2238 44),(R u127 Z3291 127)⟩,⟨Z487,(R u93 Z1517 93),(R u121 Z2523 121),Z3606⟩,⟨(R u1 Z798 1),Z1775,Z2699,Z3862⟩,⟨Z998,(R u71 Z1997 71),Z2896,Z3971⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4102,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1390,(R Z2327 u125 125),Z3323⟩,⟨(R Z575 u108 108),Z1613,(R Z2588 u122 122),Z3661⟩,⟨Z860,Z1832,Z2764,Z3906⟩,⟨(R u70 Z1086 70),(R u57 Z2067 57),(R (R u57 Z2929 57) u58 58),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4019,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1155 71),(R (R Z2164 u108 108) u122 122),(R Z3180 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4127 u117 117),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1417,(R Z2378 u112 112),Z3437⟩,⟨(R u70 Z668 70),(R u65 Z1684 65),(R Z2641 u123 123),Z3787⟩,⟨Z902,(R (R Z1904 u69 69) u117 117),Z2806,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4039,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1226 57),(R u44 Z2225 44),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z451,Z4154,Z451,Z451⟩,Z1499,(R u48 Z2444 48),Z3519⟩,⟨(R u71 Z727 71),Z1741,Z2687,Z3831⟩,⟨Z963,(R u70 Z1951 70),Z2859,Z3957⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4060,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1319 u89 89) u122 122),(R u48 (R u44 Z2242 44) 48),(R u127 Z3297 127)⟩,⟨Z507,Z1522,Z2541,Z3615⟩,⟨(R u65 Z824 65),Z1783,Z2723,Z3868⟩,⟨Z1004,(R u71 Z2003 71),Z2909,Z3975⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4107,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1394,(R u48 Z2332 48),Z3335⟩,⟨Z580,(R Z1635 u95 95),(R Z2593 u122 122),Z3721⟩,⟨Z870,(R Z1847 u108 108),Z2768,Z3914⟩,⟨(R u70 Z1095 70),(R u57 Z2083 57),(R u57 Z3002 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1178,(R Z2168 u122 122),Z3199⟩,⟨⟨Z368,Z4133,Z368,Z368⟩,Z1427,(R u48 Z2383 48),Z3488⟩,⟨(R u70 Z676 70),Z1701,(R Z2646 u123 123),Z3803⟩,⟨(R u91 Z926 91),(R u6 Z1923 6),Z2813,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4044,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1274,(R u48 (R u44 Z2230 44) 48),Z3277⟩,⟨⟨Z459,(R Z4159 u117 117),Z459,Z459⟩,(R u93 Z1508 93),Z2488,Z3559⟩,⟨(R u48 Z755 48),Z1745,Z2691,Z3837⟩,⟨(R Z976 u52 52),(R u7 Z1973 7),(R Z2882 u52 52),Z3961⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4092,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2299,Z3305⟩,⟨(R u91 Z519 91),Z1533,Z2568,Z3632⟩,⟨(R u65 Z837 65),Z1794,Z2753,Z3876⟩,⟨(R u93 Z1041 93),(R u48 Z2019 48),(R u57 Z2920 57),Z3981⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4111,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u91 Z1404 91),(R u48 Z2341 48),Z3372⟩,⟨(R u93 Z616 93),Z1639,(R Z2616 u52 52),Z3756⟩,⟨Z876,(R Z1851 u108 108),Z2790,Z3919⟩,⟨(R u70 Z1102 70),(R u121 Z2100 121),(R (R Z3074 u52 52) u58 58),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4008,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u7 Z1122 7),(R u121 Z2109 121),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z312 71),(R Z4118 u117 117),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u91 Z1409 91),Z2362,Z3380⟩,⟨Z633,(R u65 Z1670 65),Z2623,Z3775⟩,⟨Z886,(R Z1874 u5 5),Z2796,Z3926⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4029,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1196,Z2214,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z405 65),Z4138,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u93 (R Z1479 u89 89) 93) u125 125),(R u127 Z2420 127),Z3500⟩,⟨(R u7 Z700 7),Z1721,Z2678,Z3823⟩,⟨(R u91 Z935 91),(R u70 Z1940 70),Z2838,Z3946⟩⟩,⟨⟨⟨Z188,Z4052,Z188,Z188⟩,Z1306,(R u48 (R u44 Z2235 44) 48),Z3282⟩,⟨Z469,(R u93 Z1513 93),(R u57 Z2502 57),Z3570⟩,⟨(R Z789 u112 112),Z1768,Z2696,Z3859⟩,⟨Z986,(R u71 Z1991 71),Z2887,Z3968⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4098,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1387,(R Z2323 u125 125),Z3319⟩,⟨Z556,Z1610,Z2580,Z3645⟩,⟨Z854,Z1826,Z2758,Z3895⟩,⟨(R u6 Z1071 6),(R Z2059 u112 112),(R u57 Z2926 57),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1146 71),Z2148,(R u57 Z3122 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4123,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1414,Z2374,Z3388⟩,⟨Z656,(R u65 Z1679 65),Z2633,Z3783⟩,⟨Z896,Z1889,(R Z2802 u117 117),(R Z3930 u117 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4036,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1210,(R (R Z2221 u108 108) u123 123),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z433,Z4150,Z433,Z433⟩,Z1493,(R u127 Z2427 127),Z3512⟩,⟨(R u71 Z717 71),Z1731,Z2683,Z3828⟩,⟨Z947,(R u70 Z1947 70),(R u127 Z2849 127),Z3954⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4057,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1316 u89 89),(R u44 Z2239 44),(R u127 Z3292 127)⟩,⟨(R u91 Z503 91),Z1518,(R u121 Z2528 121),Z3611⟩,⟨(R u1 Z800 1),Z1777,Z2703,Z3863⟩,⟨Z1000,(R u71 Z1999 71),Z2906,Z3972⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4103,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1391,(R Z2328 u125 125),Z3327⟩,⟨(R Z577 u108 108),Z1624,(R Z2589 u122 122),Z3663⟩,⟨Z863,Z1837,Z2765,Z3907⟩,⟨(R u70 Z1089 70),(R u57 Z2070 57),(R u121 Z2942 121),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1158 u95 95),(R Z2165 u108 108),(R Z3181 u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4128,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1419,(R Z2379 u112 112),Z3446⟩,⟨(R u70 Z670 70),(R u65 Z1685 65),(R Z2642 u123 123),Z3789⟩,⟨Z905,Z1905,Z2807,Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4041,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1237 u27 27) u29 29),(R u44 Z2226 44),Z3264⟩,⟨⟨Z453,Z4155,Z453,Z453⟩,Z1500,(R u48 Z2450 48),Z3524⟩,⟨(R u71 Z730 71),Z1742,Z2688,Z3832⟩,⟨(R Z973 u52 52),Z1952,Z2869,Z3958⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4061,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1320 u89 89) u122 122),(R u44 Z2243 44),(R u127 Z3299 127)⟩,⟨(R u91 Z510 91),Z1523,(R (R Z2562 u52 52) u58 58),Z3616⟩,⟨(R u65 Z828 65),Z1784,Z2724,Z3873⟩,⟨(R (R Z1025 u5 5) u29 29),(R u71 Z2004 71),Z2910,Z3976⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4108 u117 117),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1395,(R u48 Z2333 48),Z3339⟩,⟨Z587,(R Z1636 u95 95),Z2594,Z3733⟩,⟨Z872,Z1848,Z2770,Z3915⟩,⟨(R u70 Z1097 70),(R u121 Z2093 121),(R u57 Z3013 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4025,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1181,(R (R Z2169 u108 108) u122 122),Z3200⟩,⟨⟨(R u1 Z377 1),Z4134,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u93 Z1462 93),(R u48 Z2384 48),Z3491⟩,⟨(R u70 Z677 70),Z1705,Z2674,Z3805⟩,⟨Z928,(R u6 Z1924 6),Z2818,Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4045,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1291 u58 58),(R u44 Z2231 44),(R u48 Z3278 48)⟩,⟨⟨Z460,(R Z4160 u117 117),Z460,Z460⟩,(R u93 Z1509 93),(R u57 Z2490 57),Z3563⟩,⟨(R u48 Z758 48),Z1746,Z2692,Z3839⟩,⟨(R Z977 u52 52),(R u7 Z1974 7),Z2883,Z3962⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4093,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R (R u91 Z1373 91) u95 95) u123 123),Z2301,Z3308⟩,⟨Z522,(R (R (R Z1560 u27 27) u29 29) u63 63),Z2570,Z3635⟩,⟨(R Z840 u89 89),Z1795,Z2754,Z3877⟩,⟨(R (R Z1053 u69 69) u117 117),(R u48 Z2025 48),(R u57 Z2921 57),Z3982⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4113,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u91 Z1405 91),(R u48 Z2343 48),Z3373⟩,⟨(R u93 Z618 93),Z1640,(R Z2617 u52 52),Z3759⟩,⟨Z878,Z1852,Z2791,Z3920⟩,⟨(R u70 Z1103 70),(R u121 Z2102 121),Z3096,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4009,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u7 Z1124 7),Z2112,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u71 Z313 71),Z4119,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u91 Z1410 91),Z2363,Z3382⟩,⟨(R u6 Z638 6),(R u65 Z1673 65),Z2624,Z3776⟩,⟨Z889,(R Z1875 u5 5),Z2797,Z3927⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4030,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1198,(R (R Z2217 u108 108) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z409 65),Z4147,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),(R u127 Z2422 127),Z3501⟩,⟨(R u7 Z706 7),Z1722,Z2679,Z3825⟩,⟨Z937,(R u70 Z1941 70),Z2839,Z3947⟩⟩,⟨⟨⟨Z189,Z4053,Z189,Z189⟩,Z1307,(R u48 (R u44 Z2236 44) 48),(R u48 Z3283 48)⟩,⟨Z472,(R u93 Z1514 93),(R u121 Z2516 121),Z3602⟩,⟨(R Z790 u112 112),Z1773,Z2697,Z3860⟩,⟨Z993,(R u71 Z1993 71),Z2890,(R Z3969 u117 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4099,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1388,(R Z2325 u125 125),Z3320⟩,⟨Z561,Z1611,Z2583,Z3651⟩,⟨Z856,Z1828,Z2761,Z3902⟩,⟨(R u6 Z1074 6),(R Z2061 u112 112),(R u57 Z2927 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4015,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1148 71),Z2150,Z3158⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4125,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1415,(R Z2376 u112 112),Z3390⟩,⟨(R u70 Z664 70),(R u65 Z1681 65),Z2636,Z3784⟩,⟨Z897,(R (R Z1901 u69 69) u117 117),(R Z2803 u117 117),Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4037,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1213,(R Z2222 u123 123),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z437,Z4151,Z437,Z437⟩,Z1494,(R Z2430 u112 112),Z3515⟩,⟨(R u71 Z721 71),Z1733,Z2684,Z3829⟩,⟨Z951,(R u70 Z1949 70),(R u127 Z2850 127),Z3955⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4058 u117 117),(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1317 u89 89) u122 122),(R u48 (R u44 Z2240 44) 48),(R u127 Z3294 127)⟩,⟨Z504,Z1519,(R u121 Z2529 121),Z3612⟩,⟨(R u1 Z804 1),Z1778,Z2721,Z3864⟩,⟨Z1001,(R u71 Z2000 71),Z2907,Z3973⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4104,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1392,Z2329,Z3328⟩,⟨(R Z578 u108 108),Z1626,(R Z2591 u122 122),Z3665⟩,⟨Z866,Z1841,Z2766,Z3908⟩,⟨(R u70 Z1091 70),(R u57 Z2076 57),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4021,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1172,(R (R Z2166 u108 108) u122 122),(R Z3184 u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4129,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1420,(R Z2381 u112 112),Z3454⟩,⟨(R u70 Z673 70),Z1687,(R Z2644 u123 123),Z3792⟩,⟨(R Z919 u27 27),(R u6 Z1912 6),Z2810,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1269,(R u48 (R u44 Z2228 44) 48),Z3275⟩,⟨⟨Z454,Z4156,Z454,Z454⟩,(R Z1502 u29 29),(R u48 (R u44 Z2453 44) 48),Z3546⟩,⟨Z739,Z1743,Z2689,Z3833⟩,⟨(R Z974 u52 52),(R u7 Z1967 7),(R Z2880 u52 52),Z3959⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4090,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z2276,Z3301⟩,⟨(R u91 Z512 91),Z1525,(R (R Z2563 u52 52) u58 58),Z3617⟩,⟨(R u65 Z830 65),Z1786,Z2725,Z3874⟩,⟨(R u93 Z1032 93),Z2005,Z2911,Z3979⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4109,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u91 Z1402 91),Z2334,Z3341⟩,⟨(R (R Z601 u5 5) u29 29),(R Z1637 u95 95),Z2611,Z3735⟩,⟨Z873,(R Z1849 u108 108),Z2771,Z3916⟩,⟨(R u70 Z1099 70),(R u121 Z2096 121),(R (R Z3024 u27 27) u63 63),Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4026,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1184,Z2170,Z3204⟩,⟨⟨(R u1 Z385 1),(R Z4135 u117 117),(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),(R u48 Z2386 48),Z3495⟩,⟨(R u70 Z679 70),Z1707,Z2675,Z3806⟩,⟨(R u91 Z929 91),(R u6 Z1925 6),Z2819,Z3943⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,(R Z1292 u58 58),(R u44 Z2232 44),Z3279⟩,⟨⟨Z463,Z4162,Z463,Z463⟩,(R u93 Z1510 93),(R u57 Z2493 57),Z3564⟩,⟨Z768,Z1754,Z2693,Z3850⟩,⟨Z978,(R u7 Z1976 7),(R Z2884 u52 52),Z3965⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4095,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),Z2303,(R Z3316 u112 112)⟩,⟨Z527,Z1587,Z2573,Z3639⟩,⟨Z845,Z1798,Z2755,Z3878⟩,⟨(R u6 Z1060 6),(R u48 Z2028 48),(R u57 Z2922 57),Z3983⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4114,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u91 Z1406 91),(R u48 Z2345 48),Z3375⟩,⟨(R u93 Z622 93),(R u1 Z1644 1),(R Z2618 u52 52),Z3761⟩,⟨Z880,Z1860,Z2792,Z3921⟩,⟨Z1110,(R u121 Z2104 121),(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4005 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4010,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1139 71),Z2117,(R u57 Z3110 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4120,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u91 Z1411 91),Z2365,Z3384⟩,⟨(R u6 Z647 6),(R u65 Z1675 65),Z2626,Z3778⟩,⟨Z892,Z1880,(R Z2800 u117 117),Z3928⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4032,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1200,(R (R Z2219 u108 108) u123 123),(R u127 Z3245 127)⟩,⟨⟨(R u65 Z412 65),(R Z4148 u117 117),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1481,(R u127 Z2424 127),Z3509⟩,⟨Z709,Z1727,Z2681,Z3826⟩,⟨(R u91 Z939 91),(R u70 Z1944 70),(R u127 Z2840 127),Z3948⟩⟩,⟨⟨⟨Z190,Z4054,Z190,Z190⟩,Z1309,(R u44 Z2237 44),(R u48 Z3284 48)⟩,⟨Z474,(R u93 Z1516 93),(R u121 Z2522 121),Z3603⟩,⟨(R u1 Z795 1),Z1774,Z2698,Z3861⟩,⟨Z997,(R u71 Z1994 71),Z2893,(R Z3970 u117 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4100,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1389,(R Z2326 u125 125),Z3321⟩,⟨Z567,Z1612,Z2586,Z3654⟩,⟨Z858,Z1829,Z2762,Z3904⟩,⟨(R u6 Z1076 6),Z2064,(R u57 Z2928 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1152 71),Z2161,(R Z3179 u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4126,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1416,(R Z2377 u112 112),Z3434⟩,⟨(R u70 Z667 70),(R u65 Z1682 65),Z2639,Z3786⟩,⟨Z898,(R (R Z1902 u69 69) u117 117),(R Z2804 u117 117),Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4038,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1225 57),(R u48 (R u44 Z2224 44) 48),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z440,(R Z4153 u117 117),Z440,Z440⟩,Z1497,(R u48 Z2437 48),Z3517⟩,⟨(R u71 Z723 71),Z1736,Z2685,Z3830⟩,⟨Z952,(R u70 Z1950 70),(R Z2855 u117 117),Z3956⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4059,(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R Z1318 u89 89) u122 122),(R u48 (R u44 Z2241 44) 48),(R u127 Z3295 127)⟩,⟨(R u91 Z506 91),Z1520,(R Z2537 u117 117),Z3613⟩,⟨(R u65 Z821 65),Z1780,Z2722,Z3866⟩,⟨Z1002,(R u71 Z2002 71),Z2908,Z3974⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4106,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1393,(R u48 Z2330 48),Z3333⟩,⟨(R Z579 u108 108),(R Z1634 u95 95),(R Z2592 u122 122),Z3670⟩,⟨Z868,(R Z1846 u108 108),Z2767,Z3913⟩,⟨(R u70 Z1093 70),(R u57 Z2081 57),(R u57 Z3001 57),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1176,(R (R Z2167 u108 108) u122 122),Z3198⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4130,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1421,Z2382,Z3465⟩,⟨(R u70 Z674 70),Z1693,(R Z2645 u123 123),Z3801⟩,⟨Z925,(R u6 Z1915 6),Z2812,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4043 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1271,(R u48 (R u44 Z2229 44) 48),(R u48 Z3276 48)⟩,⟨⟨Z457,(R Z4158 u117 117),Z457,Z457⟩,(R Z1505 u29 29),(R u48 Z2459 48),Z3547⟩,⟨(R u48 Z749 48),Z1744,Z2690,Z3835⟩,⟨(R Z975 u52 52),(R u7 Z1971 7),(R Z2881 u52 52),Z3960⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4091,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z2297,Z3303⟩,⟨(R u91 Z516 91),Z1526,(R (R Z2565 u52 52) u58 58),Z3619⟩,⟨(R u65 Z834 65),Z1789,Z2726,Z3875⟩,⟨(R u93 Z1035 93),Z2011,(R u57 Z2919 57),Z3980⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4110,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u91 Z1403 91),Z2335,Z3353⟩,⟨(R u93 Z609 93),(R Z1638 u95 95),(R Z2615 u52 52),Z3737⟩,⟨Z875,(R Z1850 u108 108),Z2778,Z3918⟩,⟨(R u70 Z1100 70),(R u121 Z2098 121),Z3052,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4027 u117 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1193,Z2196,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u65 Z396 65),Z4136,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z2395,Z3496⟩,⟨Z686,Z1710,Z2676,Z3808⟩,⟨Z931,(R u70 Z1935 70),(R Z2832 u63 63),Z3944⟩⟩,⟨⟨⟨Z163,Z4050,Z163,Z163⟩,(R Z1293 u58 58),(R u44 Z2233 44),(R u48 Z3280 48)⟩,⟨⟨Z466,Z4163,Z466,Z466⟩,(R u93 Z1511 93),(R u57 Z2497 57),Z3566⟩,⟨Z771,Z1760,Z2694,Z3854⟩,⟨Z979,(R u7 Z1978 7),(R Z2885 u52 52),Z3966⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4096,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1375,Z2306,Z3317⟩,⟨Z548,Z1589,Z2577,Z3641⟩,⟨Z847,Z1799,Z2756,Z3879⟩,⟨(R u6 Z1063 6),Z2038,(R u57 Z2923 57),Z3984⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4116,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u91 Z1407 91),Z2360,Z3376⟩,⟨(R u93 Z625 93),(R u1 Z1647 1),(R Z2619 u52 52),Z3762⟩,⟨Z882,Z1866,Z2793,Z3922⟩,⟨(R u7 Z1113 7),(R u121 Z2106 121),(R (R Z3100 u122 122) u123 123),(R Z4006 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
